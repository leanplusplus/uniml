/-
  Copyright (c) 2026 Alex Newman. All rights reserved.
  SPDX-License-Identifier: AGPL-3.0-or-later
-/
import Mini.Lang

/-! # Bare-metal runtime, libc, panic, IO, and platform shims in `Mini`

Target-specific `uniml` shims (`rt/bare/libc.c`, `rt/panic.c`, `rt/io.c`,
`boot/efi/hw.c` timing/pause/cmdline, and `rt/bare/platform.c`) expressed directly
as a `Mini.Program` so `lean-silicon compile-mini` compiles them straight to native
x86-64 ELF64 object code with zero C and zero `uniml`-specific code inside `lean-silicon`. -/

namespace Mini.Shims

open Mini

private def cstrStmt (varName text : String) : Stmt :=
  .outside (some varName) s!"mini_cstr(\"{text}\")"

private def printLit (varName text : String) : List Stmt :=
  [cstrStmt varName text, .call none "rt_print" [.var varName]]

private def panicLitFn (name msg : String) (retTy : String := "void") (params : List (String × String) := []) : Function :=
  { name
    parameters := params.map Prod.fst
    seen := some { result := retTy, parameters := params.map Prod.snd }
    body := [
      cstrStmt "m" msg,
      .call none "lean_internal_panic" [.var "m"],
      .outside none "mini_trap()"
    ] ++ (if retTy == "void" then [] else [.give 0])
  }

def program : Program := {
  about := "uniml bare-metal libc, panic, IO, timing, and platform shims"
  preamble := ""
  globals := []
  arrays := []
  others := [
    ("boot_serial_write",     { result := "void", parameters := ["char const *", "size_t"] }),
    ("boot_halt",             { result := "void", parameters := ["int"] }),
    ("lean_mk_string",        { result := "lean_object *", parameters := ["char const *"] }),
    ("lean_mk_io_user_error", { result := "lean_object *", parameters := ["lean_object *"] }),
    ("lean_alloc_ctor",       { result := "lean_object *", parameters := ["unsigned", "unsigned", "unsigned"] }),
    ("lean_alloc_sarray",     { result := "lean_object *", parameters := ["unsigned", "size_t", "size_t"] }),
    ("lean_dec_ref",          { result := "void", parameters := ["lean_object *"] }),
    ("lean_int64_of_big_int", { result := "int64_t", parameters := ["lean_object *"] })
  ]
  functions := [
    -- Internal helper: wrap C string as `IO.Result.error (IO.Error.userError (String.mk cmsg))`
    { name := "io_user_error"
      parameters := ["cmsg"]
      seen := none
      body := [
        .callOther (some "lstr") "lean_mk_string" [.var "cmsg"],
        .callOther (some "err") "lean_mk_io_user_error" [.var "lstr"],
        .callOther (some "res") "lean_alloc_ctor" [1, 1, 0],
        .store (.var "res" + 8) (.var "err"),
        .give (.var "res")
      ]
    },

    -- === narrow signed big-int conversions (for native Init stdlib) ===
    { name := "lean_int8_of_big_int"
      parameters := ["a"]
      seen := some { result := "uint8_t", parameters := ["lean_object *"] }
      body := [
        .callOther (some "v") "lean_int64_of_big_int" [.var "a"],
        .give (Expr.and (.var "v") 0xFF)
      ]
    },
    { name := "lean_int16_of_big_int"
      parameters := ["a"]
      seen := some { result := "uint16_t", parameters := ["lean_object *"] }
      body := [
        .callOther (some "v") "lean_int64_of_big_int" [.var "a"],
        .give (Expr.and (.var "v") 0xFFFF)
      ]
    },
    { name := "lean_int32_of_big_int"
      parameters := ["a"]
      seen := some { result := "uint32_t", parameters := ["lean_object *"] }
      body := [
        .callOther (some "v") "lean_int64_of_big_int" [.var "a"],
        .give (Expr.and (.var "v") 0xFFFFFFFF)
      ]
    },

    -- === rt/bare/libc.c ===
    { name := "memcpy"
      parameters := ["to", "from", "count"]
      seen := some { result := "void *", parameters := ["void *", "void const *", "size_t"] }
      body := [
        .set "i" 0,
        .loop (Expr.le 8 (.var "count" - .var "i")) [
          .store (.var "to" + .var "i") (.load (.var "from" + .var "i")),
          .set "i" (.var "i" + 8)
        ],
        .loop (Expr.lt (.var "i") (.var "count")) [
          .storePart 1 (.var "to" + .var "i") (.part 1 (.var "from" + .var "i")),
          .set "i" (.var "i" + 1)
        ],
        .give (.var "to")
      ]
    },

    { name := "memmove"
      parameters := ["to", "from", "count"]
      seen := some { result := "void *", parameters := ["void *", "void const *", "size_t"] }
      body := [
        .branch (Expr.or (Expr.le (.var "to") (.var "from")) (Expr.le (.var "from" + .var "count") (.var "to")))
          [ .call none "memcpy" [.var "to", .var "from", .var "count"] ]
          [ .set "i" (.var "count"),
            .loop (Expr.lt 0 (.var "i")) [
              .set "i" (.var "i" - 1),
              .storePart 1 (.var "to" + .var "i") (.part 1 (.var "from" + .var "i"))
            ] ],
        .give (.var "to")
      ]
    },

    { name := "memset"
      parameters := ["to", "byte", "count"]
      seen := some { result := "void *", parameters := ["void *", "int", "size_t"] }
      body := [
        .set "b" (Expr.and (.var "byte") 0xFF),
        .set "rep" (.var "b" * 0x0101010101010101),
        .set "i" 0,
        .loop (Expr.le 8 (.var "count" - .var "i")) [
          .store (.var "to" + .var "i") (.var "rep"),
          .set "i" (.var "i" + 8)
        ],
        .loop (Expr.lt (.var "i") (.var "count")) [
          .storePart 1 (.var "to" + .var "i") (.var "b"),
          .set "i" (.var "i" + 1)
        ],
        .give (.var "to")
      ]
    },

    { name := "memcmp"
      parameters := ["left", "right", "count"]
      seen := some { result := "int", parameters := ["void const *", "void const *", "size_t"] }
      body := [
        .set "i" 0,
        .loop (Expr.lt (.var "i") (.var "count")) [
          .set "bl" (.part 1 (.var "left" + .var "i")),
          .set "br" (.part 1 (.var "right" + .var "i")),
          .branch (Expr.ne (.var "bl") (.var "br"))
            [ .branch (Expr.lt (.var "bl") (.var "br"))
                [ .give (.lit 0xFFFFFFFFFFFFFFFF) ]
                [ .give 1 ] ]
            [],
          .set "i" (.var "i" + 1)
        ],
        .give 0
      ]
    },

    { name := "strlen"
      parameters := ["text"]
      seen := some { result := "size_t", parameters := ["char const *"] }
      body := [
        .set "n" 0,
        .loop (Expr.ne (.part 1 (.var "text" + .var "n")) 0) [
          .set "n" (.var "n" + 1)
        ],
        .give (.var "n")
      ]
    },

    -- === rt/panic.c ===
    { name := "rt_print_bytes"
      parameters := ["bytes", "length"]
      seen := some { result := "void", parameters := ["char const *", "size_t"] }
      body := [
        .call none "silo_plat_console" [.var "bytes", .var "length"]
      ]
    },

    { name := "rt_print"
      parameters := ["text"]
      seen := some { result := "void", parameters := ["char const *"] }
      body := [
        .call (some "len") "strlen" [.var "text"],
        .call none "silo_plat_console" [.var "text", .var "len"]
      ]
    },

    { name := "rt_print_size"
      parameters := ["number"]
      seen := some { result := "void", parameters := ["size_t"] }
      body := [
        .outside (some "buf") "mini_stack_alloc(24)",
        .set "at" 23,
        .set "n" (.var "number"),
        .set "q" (.var "n" / 10),
        .set "rem" (.var "n" - .var "q" * 10),
        .storePart 1 (.var "buf" + .var "at") (48 + .var "rem"),
        .set "n" (.var "q"),
        .loop (Expr.ne (.var "n") 0) [
          .set "at" (.var "at" - 1),
          .set "q" (.var "n" / 10),
          .set "rem" (.var "n" - .var "q" * 10),
          .storePart 1 (.var "buf" + .var "at") (48 + .var "rem"),
          .set "n" (.var "q")
        ],
        .call none "silo_plat_console" [.var "buf" + .var "at", 24 - .var "at"]
      ]
    },

    { name := "rt_stop"
      parameters := ["why"]
      seen := some { result := "void", parameters := ["char const *"] }
      body :=
        printLit "p0" "silo runtime: " ++
        [.call none "rt_print" [.var "why"]] ++
        printLit "nl" "\\n" ++
        [.call none "silo_plat_halt" [70],
         .outside none "mini_trap()"]
    },

    { name := "lean_notify_assert"
      parameters := ["file", "line", "condition"]
      seen := some { result := "void", parameters := ["char const *", "int", "char const *"] }
      body :=
        printLit "s0" "silo runtime: assertion failed: " ++
        [.call none "rt_print" [.var "condition"]] ++
        printLit "s1" " (" ++
        [.call none "rt_print" [.var "file"]] ++
        printLit "s2" ":" ++
        [.call none "rt_print_size" [.var "line"]] ++
        printLit "s3" ")\\n" ++
        [.call none "silo_plat_halt" [70],
         .outside none "mini_trap()"]
    },

    { name := "lean_internal_panic"
      parameters := ["msg"]
      seen := some { result := "void", parameters := ["char const *"] }
      body :=
        printLit "p0" "INTERNAL PANIC: " ++
        [.call none "rt_print" [.var "msg"]] ++
        printLit "nl" "\\n" ++
        [.call none "silo_plat_halt" [1],
         .outside none "mini_trap()"]
    },

    panicLitFn "lean_internal_panic_out_of_memory" "out of memory",
    panicLitFn "lean_internal_panic_unreachable"   "unreachable code has been reached",
    panicLitFn "lean_internal_panic_rc_overflow"   "reference counter overflowed",
    panicLitFn "lean_internal_panic_overflow"      "integer overflow in runtime computation",

    { name := "lean_panic_fn"
      parameters := ["default_val", "msg"]
      seen := some { result := "lean_object *", parameters := ["lean_object *", "lean_object *"] }
      body := [
        .set "sz" (.load (.var "msg" + 8)),
        .call none "rt_print_bytes" [.var "msg" + 32, .var "sz" - 1]
      ] ++ printLit "nl" "\\n" ++ [
        .call none "silo_plat_halt" [1],
        .outside none "mini_trap()",
        .give 0
      ]
    },

    { name := "lean_panic_fn_borrowed"
      parameters := ["default_val", "msg"]
      seen := some { result := "lean_object *", parameters := ["lean_object *", "lean_object *"] }
      body := [
        .call (some "r") "lean_panic_fn" [.var "default_val", .var "msg"],
        .give (.var "r")
      ]
    },

    panicLitFn "lean_array_get_borrowed_panic" "index out of bounds" "lean_object *" [("def_val", "lean_object *")],
    panicLitFn "lean_byte_array_get_panic"     "index out of bounds" "uint8_t"       [],
    panicLitFn "lean_byte_array_set_panic"     "index out of bounds" "lean_object *" [("a", "lean_object *")],

    -- === rt/io.c ===
    { name := "lean_initialize_runtime_module", parameters := [], seen := some { result := "void", parameters := [] }, body := [] },
    { name := "lean_setup_args"
      parameters := ["argc", "argv"]
      seen := some { result := "char **", parameters := ["int", "char **"] }
      body := [.give (.var "argv")]
    },
    { name := "lean_io_mark_end_initialization", parameters := [], seen := some { result := "void", parameters := [] }, body := [] },
    { name := "lean_init_task_manager",          parameters := [], seen := some { result := "void", parameters := [] }, body := [] },
    { name := "lean_finalize_task_manager",      parameters := [], seen := some { result := "void", parameters := [] }, body := [] },

    { name := "lean_run_main"
      parameters := ["main_fn", "argc", "argv"]
      seen := some { result := "lean_object *", parameters := ["void *", "int", "char **"] }
      body := [
        .outside (some "r") "mini_call(main_fn, argc, argv)",
        .give (.var "r")
      ]
    },

    { name := "lean_io_result_show_error"
      parameters := ["result"]
      seen := some { result := "void", parameters := ["lean_object *"] }
      body := [
        .set "err" (.load (.var "result" + 8))
      ] ++ printLit "s0" "uncaught exception: " ++ [
        .set "printed" 0,
        .branch (Expr.eq (Expr.and (.var "err") 1) 0) [
          .set "tag" (.part 1 (.var "err" + 7)),
          .set "nobjs" (.part 1 (.var "err" + 6)),
          .branch (Expr.and (Expr.eq (.var "tag") 18) (Expr.eq (.var "nobjs") 1)) [
            .set "text" (.load (.var "err" + 8)),
            .branch (Expr.eq (Expr.and (.var "text") 1) 0) [
              .set "tTag" (.part 1 (.var "text" + 7)),
              .branch (Expr.eq (.var "tTag") 249) [
                .set "sz" (.load (.var "text" + 8)),
                .call none "rt_print_bytes" [.var "text" + 32, .var "sz" - 1],
                .set "printed" 1
              ] []
            ] []
          ] []
        ] [],
        .branch (Expr.eq (.var "printed") 0) (
          printLit "s1" "an IO error of kind " ++ [
            .set "tagVal" 0,
            .branch (Expr.eq (Expr.and (.var "err") 1) 0)
              [ .set "tagVal" (.part 1 (.var "err" + 7)) ]
              [ .set "tagVal" (Expr.shr (.var "err") 1) ],
            .call none "rt_print_size" [.var "tagVal"]
          ]) []
      ] ++ printLit "nl" "\\n"
    },

    { name := "lean_io_get_random_bytes"
      parameters := ["count"]
      seen := some { result := "lean_object *", parameters := ["size_t"] }
      body := [
        .call (some "r") "silo_plat_random" [.var "count"],
        .give (.var "r")
      ]
    },

    { name := "lean_system_platform_nbits"
      parameters := ["unit"]
      seen := some { result := "lean_object *", parameters := ["lean_object *"] }
      body := [.give 129] -- lean_box(64) = (64 << 1) | 1
    },
    { name := "lean_system_platform_windows",    parameters := ["unit"], seen := some { result := "uint8_t", parameters := ["lean_object *"] }, body := [.give 0] },
    { name := "lean_system_platform_osx",        parameters := ["unit"], seen := some { result := "uint8_t", parameters := ["lean_object *"] }, body := [.give 0] },
    { name := "lean_system_platform_linux",      parameters := ["unit"], seen := some { result := "uint8_t", parameters := ["lean_object *"] }, body := [.give 0] },
    { name := "lean_system_platform_emscripten", parameters := ["unit"], seen := some { result := "uint8_t", parameters := ["lean_object *"] }, body := [.give 0] },

    { name := "lean_get_githash"
      parameters := ["unit"]
      seen := some { result := "lean_object *", parameters := ["lean_object *"] }
      body := [
        cstrStmt "s" "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        .callOther (some "r") "lean_mk_string" [.var "s"],
        .give (.var "r")
      ]
    },

    -- === boot/efi/hw.c pure HW timing / pause / cmdline ===
    { name := "silo_hw_command_line"
      parameters := []
      seen := some { result := "lean_object *", parameters := [] }
      body := [
        .callOther (some "r") "lean_alloc_sarray" [1, 0, 0],
        .give (.var "r")
      ]
    },
    { name := "silo_hw_ticks"
      parameters := []
      seen := some { result := "uint64_t", parameters := [] }
      body := [
        .outside (some "t") "mini_hw_ticks()",
        .give (.var "t")
      ]
    },
    { name := "silo_hw_pause"
      parameters := []
      seen := some { result := "lean_object *", parameters := [] }
      body := [
        .outside none "mini_hw_pause()",
        .give 1 -- lean_box(0)
      ]
    },

    -- === rt/bare/platform.c ===
    { name := "silo_plat_heap"
      parameters := ["size"]
      seen := some { result := "void *", parameters := ["size_t *"] }
      body := [
        .outside (some "sz_addr") "mini_extern_addr(boot_heap_size)",
        .store (.var "size") (.load (.var "sz_addr")),
        .outside (some "st_addr") "mini_extern_addr(boot_heap_start)",
        .give (.load (.var "st_addr"))
      ]
    },

    { name := "silo_plat_console"
      parameters := ["bytes", "length"]
      seen := some { result := "void", parameters := ["char const *", "size_t"] }
      body := [
        .callOther none "boot_serial_write" [.var "bytes", .var "length"]
      ]
    },

    { name := "silo_plat_halt"
      parameters := ["code"]
      seen := some { result := "void", parameters := ["int"] }
      body := [
        .callOther none "boot_halt" [.var "code"],
        .outside none "mini_trap()"
      ]
    },

    { name := "silo_plat_read"
      parameters := ["max"]
      seen := some { result := "lean_object *", parameters := ["size_t"] }
      body := [
        .callOther (some "empty") "lean_alloc_sarray" [1, 0, 0],
        .callOther (some "ok") "lean_alloc_ctor" [0, 1, 0],
        .store (.var "ok" + 8) (.var "empty"),
        .give (.var "ok")
      ]
    },

    { name := "silo_plat_write"
      parameters := ["bytes"]
      seen := some { result := "lean_object *", parameters := ["lean_object *"] }
      body := [
        .set "sz" (.load (.var "bytes" + 8)),
        .callOther none "boot_serial_write" [.var "bytes" + 24, .var "sz"],
        .callOther (some "ok") "lean_alloc_ctor" [0, 1, 0],
        .store (.var "ok" + 8) 1,
        .give (.var "ok")
      ]
    },

    { name := "silo_plat_random"
      parameters := ["count"]
      seen := some { result := "lean_object *", parameters := ["size_t"] }
      body := [
        .outside (some "has_rng") "mini_hw_has_rdrand()",
        .branch (Expr.eq (.var "has_rng") 0) [
          cstrStmt "m" "this processor has no random number generator",
          .call (some "e") "io_user_error" [.var "m"],
          .give (.var "e")
        ] [],
        .callOther (some "bytes") "lean_alloc_sarray" [1, .var "count", .var "count"],
        .set "at" (.var "bytes" + 24),
        .outside (some "word_ptr") "mini_stack_alloc(8)",
        .set "done" 0,
        .loop (Expr.lt (.var "done") (.var "count")) [
          .set "attempt" 0,
          .set "ok" 0,
          .loop (Expr.and (Expr.lt (.var "attempt") 16) (Expr.eq (.var "ok") 0)) [
            .outside (some "cf") "mini_hw_rdrand_try(word_ptr)",
            .set "ok" (.var "cf"),
            .set "attempt" (.var "attempt" + 1)
          ],
          .branch (Expr.eq (.var "ok") 0) [
            .callOther none "lean_dec_ref" [.var "bytes"],
            cstrStmt "m2" "the processor's random number generator gave nothing",
            .call (some "e2") "io_user_error" [.var "m2"],
            .give (.var "e2")
          ] [],
          .set "word" (.load (.var "word_ptr")),
          .set "i" 0,
          .loop (Expr.and (Expr.lt (.var "i") 8) (Expr.lt (.var "done") (.var "count"))) [
            .storePart 1 (.var "at" + .var "done") (Expr.shr (.var "word") (Expr.shl (.var "i") 3)),
            .set "i" (.var "i" + 1),
            .set "done" (.var "done" + 1)
          ]
        ],
        .callOther (some "ok_res") "lean_alloc_ctor" [0, 1, 0],
        .store (.var "ok_res" + 8) (.var "bytes"),
        .give (.var "ok_res")
      ]
    }
  ]
}

end Mini.Shims
