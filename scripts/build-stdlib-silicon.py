#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Compile the exact transitive closure of Lean/Std/Init stdlib modules needed by a Lean
application directly from the Lean toolchain's .lean sources into a native static archive
(`libLeanStdSilicon.a`), eliminating prebuilt libLean.a / libStd.a / libInit.a with zero C
and zero Clang.

Supports both:
  - Apple ARM64 Mach-O (`arm64-apple-ios`, `arm64-apple-iossim`, `arm64-apple-maccatalyst`)
  - Bare-metal / Linux x86-64 ELF64 (`x86_64-unknown-none-elf`, `x86_64-unknown-linux-gnu`)

Usage (flag mode):
  build_lean_stdlib_silicon.py --target <triple> --app-dir <dir> --inputs <a_or_o...> \
    --out <out.a> --lean-silicon <bin> --toolchain <prefix> \
    [--libs-dir <prebuilt_libs_dir>] [--pkgs Lean,Std,Init] [--function-sections] \
    [--ar <llvm-ar>] [--strict]

Usage (legacy positional mode used by LeanNative ios_lean_sources.sh):
  build_lean_stdlib_silicon.py <app_dir> <app_lib.a> <out_std.a> <platform> <lean_silicon> <toolchain> <strict>
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

PLAT_IDS = {"ios": 2, "maccatalyst": 6, "iossim": 7}


def target_spec(target_str):
    t = target_str.lower()
    if t in PLAT_IDS:
        return {"arch": "arm64", "fmt": "macho64", "platform": t, "sym_prefix": "_"}
    if "arm64" in t or "aarch64" in t:
        if "maccatalyst" in t or "macabi" in t:
            return {"arch": "arm64", "fmt": "macho64", "platform": "maccatalyst", "sym_prefix": "_"}
        if "iossim" in t or "simulator" in t:
            return {"arch": "arm64", "fmt": "macho64", "platform": "iossim", "sym_prefix": "_"}
        if "ios" in t or "iphoneos" in t:
            return {"arch": "arm64", "fmt": "macho64", "platform": "ios", "sym_prefix": "_"}
        if "macos" in t or "darwin" in t:
            return {"arch": "arm64", "fmt": "macho64", "platform": "macos", "sym_prefix": "_"}
        return {"arch": "arm64", "fmt": "elf64", "platform": None, "sym_prefix": ""}
    if "x86_64" in t or "x86-64" in t:
        return {"arch": "x86_64", "fmt": "elf64", "platform": None, "sym_prefix": ""}
    raise ValueError(f"unsupported target: {target_str}")


def nm_cmd(spec):
    if spec["fmt"] == "macho64":
        return ["nm", "-arch", spec["arch"]]
    return ["nm"]


def parse_archive_members(ar_path, spec):
    out = subprocess.check_output(nm_cmd(spec) + [ar_path], text=True, stderr=subprocess.DEVNULL)
    members = []
    cur = None
    defs, undefs = set(), set()
    for line in out.splitlines():
        if not line:
            continue
        if line.endswith(":"):
            if cur is not None:
                members.append((cur, defs, undefs))
            cur = line[:-1]
            defs, undefs = set(), set()
            continue
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            undefs.add(parts[1])
        elif len(parts) >= 3 and parts[1] in ("T", "D", "S", "B", "C", "R", "W", "V"):
            defs.add(parts[2])
    if cur is not None:
        members.append((cur, defs, undefs))
    return members


def nm_defs_undefs(paths, spec, count_defs=False):
    if isinstance(paths, str):
        paths = [paths]
    out = subprocess.check_output(nm_cmd(spec) + list(paths), text=True, stderr=subprocess.DEVNULL)
    defs = Counter() if count_defs else set()
    undefs = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0] == "U":
            undefs.add(parts[1])
        elif len(parts) >= 3 and parts[1] in ("T", "D", "S", "B", "C", "R", "W", "V"):
            if count_defs:
                defs[parts[2]] += 1
            else:
                defs.add(parts[2])
    return defs, undefs


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_version_h(toolchain):
    ver_h = open(os.path.join(toolchain, "include/lean/version.h")).read()
    def get_int(macro, default):
        m = re.search(rf"#define\s+{macro}\s+(\d+)", ver_h)
        return int(m.group(1)) if m else default
    def get_str(macro, default):
        m = re.search(rf'#define\s+{macro}\s+"([^"]*)"', ver_h)
        return m.group(1) if m else default
    lean_h_path = os.path.join(toolchain, "include/lean/lean.h")
    lean_h = open(lean_h_path).read() if os.path.isfile(lean_h_path) else ""
    has_exported_big_shiftl = bool(re.search(r"LEAN_EXPORT\s+.*\blean_nat_big_shiftl\s*\(", lean_h))
    return {
        "major": get_int("LEAN_VERSION_MAJOR", 4),
        "minor": get_int("LEAN_VERSION_MINOR", 35),
        "patch": get_int("LEAN_VERSION_PATCH", 0),
        "is_release": get_int("LEAN_VERSION_IS_RELEASE", 1) != 0,
        "special": get_str("LEAN_SPECIAL_VERSION_DESC", ""),
        "target": get_str("LEAN_PLATFORM_TARGET", "arm64-apple-darwin"),
        "has_exported_big_shiftl": has_exported_big_shiftl,
    }


def write_lean_std_inlines_src(out_path, ver):
    """Generate pure-Lean implementations of lean.h static inline helpers whose parameters are
    exclusively unboxed scalars or owned lean_obj_arg values (never borrowed b_lean_obj_arg)."""
    def lean_str(s):
        return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'

    lines = [
        "-- Auto-generated pure-Lean implementations of lean.h static inline helpers.",
        "namespace LeanStdInlines",
        "",
        '@[export lean_int_neg_succ_of_nat] def leanIntNegSuccOfNat (a : Nat) : Int := Int.neg (Int.ofNat (a + 1))',
        f'@[export lean_version_get_major] def leanVersionGetMajor (_ : Unit) : Nat := {ver["major"]}',
        f'@[export lean_version_get_minor] def leanVersionGetMinor (_ : Unit) : Nat := {ver["minor"]}',
        f'@[export lean_version_get_patch] def leanVersionGetPatch (_ : Unit) : Nat := {ver["patch"]}',
        f'@[export lean_version_get_is_release] def leanVersionGetIsRelease (_ : Unit) : Bool := {"true" if ver["is_release"] else "false"}',
        f'@[export lean_version_get_special_desc] def leanVersionGetSpecialDesc (_ : Unit) : String := {lean_str(ver["special"])}',
        '@[export lean_internal_is_stage0] def leanInternalIsStage0 (_ : Unit) : Bool := false',
        f'@[export lean_system_platform_target] def leanSystemPlatformTarget (_ : Unit) : String := {lean_str(ver["target"])}',
        '@[export lean_void_mk] def leanVoidMk (_ : Nat) : Unit := ()',
        '@[export lean_float_array_set_panic] def leanFloatArraySetPanic (a : FloatArray) : FloatArray := a',
        "",
    ]

    for nm, uty in [("uint8", "UInt8"), ("uint16", "UInt16"), ("uint32", "UInt32"), ("uint64", "UInt64"), ("usize", "USize")]:
        lines += [
            f"partial def {nm}Log2Loop (x res : {uty}) : {uty} :=",
            f"  if x >= 2 then {nm}Log2Loop (x >>> 1) (res + 1) else res",
            f"@[export lean_{nm}_log2] def lean_{nm}_log2 (a : {uty}) : {uty} := {nm}Log2Loop a 0",
            "",
        ]

    widths = [
        ("int8",  "UInt8",  8,  "0x80",               "0x7"),
        ("int16", "UInt16", 16, "0x8000",             "0xF"),
        ("int32", "UInt32", 32, "0x80000000",         "0x1F"),
        ("int64", "UInt64", 64, "0x8000000000000000", "0x3F"),
        ("isize", "USize",  64, "0x8000000000000000", "0x3F"),
    ]
    to_fn = {"UInt8": "toUInt8", "UInt16": "toUInt16", "UInt32": "toUInt32", "UInt64": "toUInt64", "USize": "toUSize"}

    for pfx, uty, bits, sbit, smask in widths:
        to_int_sym = "lean_int64_to_int_sint" if pfx == "int64" else f"lean_{pfx}_to_int"
        all_ones = hex((1 << bits) - 1)
        lines += [
            f"@[export lean_bool_to_{pfx}] def leanBoolTo_{pfx} (a : Bool) : {uty} := if a then 1 else 0",
            f"@[export {to_int_sym}] def lean_{pfx}_to_int (a : {uty}) : Int :=",
            f"  if a < {sbit} then Int.ofNat a.toNat else Int.neg (Int.ofNat (0 - a).toNat)",
            f"@[export lean_{pfx}_neg] def lean_{pfx}_neg (a : {uty}) : {uty} := 0 - a",
            f"@[export lean_{pfx}_add] def lean_{pfx}_add (a b : {uty}) : {uty} := a + b",
            f"@[export lean_{pfx}_sub] def lean_{pfx}_sub (a b : {uty}) : {uty} := a - b",
            f"@[export lean_{pfx}_mul] def lean_{pfx}_mul (a b : {uty}) : {uty} := a * b",
            f"@[export lean_{pfx}_land] def lean_{pfx}_land (a b : {uty}) : {uty} := a &&& b",
            f"@[export lean_{pfx}_lor] def lean_{pfx}_lor (a b : {uty}) : {uty} := a ||| b",
            f"@[export lean_{pfx}_xor] def lean_{pfx}_xor (a b : {uty}) : {uty} := a ^^^ b",
            f"@[export lean_{pfx}_complement] def lean_{pfx}_complement (a : {uty}) : {uty} := ~~~a",
            f"@[export lean_{pfx}_abs] def lean_{pfx}_abs (a : {uty}) : {uty} := if a >= {sbit} then 0 - a else a",
            f"@[export lean_{pfx}_dec_eq] def lean_{pfx}_dec_eq (a b : {uty}) : Bool := a == b",
            f"@[export lean_{pfx}_dec_lt] def lean_{pfx}_dec_lt (a b : {uty}) : Bool := (a ^^^ {sbit}) < (b ^^^ {sbit})",
            f"@[export lean_{pfx}_dec_le] def lean_{pfx}_dec_le (a b : {uty}) : Bool := (a ^^^ {sbit}) <= (b ^^^ {sbit})",
            f"@[export lean_{pfx}_div] def lean_{pfx}_div (a b : {uty}) : {uty} :=",
            f"  if b == 0 then 0",
            f"  else if a == {sbit} && b == {all_ones} then {sbit}",
            f"  else",
            f"    let negA := a >= {sbit}",
            f"    let negB := b >= {sbit}",
            f"    let ua := if negA then 0 - a else a",
            f"    let ub := if negB then 0 - b else b",
            f"    let q := ua / ub",
            f"    if negA != negB then 0 - q else q",
            f"@[export lean_{pfx}_mod] def lean_{pfx}_mod (a b : {uty}) : {uty} :=",
            f"  if b == 0 then a",
            f"  else if a == {sbit} && b == {all_ones} then 0",
            f"  else",
            f"    let negA := a >= {sbit}",
            f"    let negB := b >= {sbit}",
            f"    let ua := if negA then 0 - a else a",
            f"    let ub := if negB then 0 - b else b",
            f"    let r := ua % ub",
            f"    if negA then 0 - r else r",
            f"@[export lean_{pfx}_shift_left] def lean_{pfx}_shift_left (a b : {uty}) : {uty} :=",
            f"  a <<< (b &&& {smask})",
            f"@[export lean_{pfx}_shift_right] def lean_{pfx}_shift_right (a b : {uty}) : {uty} :=",
            f"  let s := b &&& {smask}",
            f"  if s == 0 then a",
            f"  else if a < {sbit} then a >>> s",
            f"  else (a >>> s) ||| (~~~(({all_ones} : {uty}) >>> s))",
        ]
        for dpfx, duty, dbits, _, _ in widths:
            if dpfx == pfx:
                continue
            if dbits > bits:
                hm = hex(((1 << dbits) - 1) ^ ((1 << bits) - 1))
                lines.append(
                    f"@[export lean_{pfx}_to_{dpfx}] def lean_{pfx}_to_{dpfx} (a : {uty}) : {duty} := "
                    f"if a >= {sbit} then a.{to_fn[duty]} ||| {hm} else a.{to_fn[duty]}"
                )
            else:
                lines.append(
                    f"@[export lean_{pfx}_to_{dpfx}] def lean_{pfx}_to_{dpfx} (a : {uty}) : {duty} := a.{to_fn[duty]}"
                )
        lines.append("")

    lines.append("end LeanStdInlines")
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")


def emit_low_inlines_macho_arm64(out_path, plat_id, minos_maj=17, minos_min=0, emit_nat_big_shiftl=True):
    """Emit a self-contained ARM64 Mach-O object file containing the borrowed-object and
    pointer-level lean.h inline helpers (zero C, zero Clang)."""
    RET             = 0xD65F03C0
    FMOV_D0_XZR     = 0x9E6703E0  # fmov d0, xzr
    AND_X0_X0_1     = 0x92400000  # and x0, x0, #1
    AND_X8_X0_X1    = 0x8A010008  # and x8, x0, x1
    LDR_W8_X0_0     = 0xB9400008  # ldr w8, [x0, #0]
    CMP_W8_1        = 0x7100051F  # cmp w8, #1
    CSET_W0_EQ      = 0x1A9F17E0  # cset w0, eq
    ADD_X8_X0_32    = 0x91008008  # add x8, x0, #32
    LDRB_W0_X8_X1   = 0x38616900  # ldrb w0, [x8, x1]
    STP_FP_LR_PRE   = 0xA9BF7BFD  # stp x29, x30, [sp, #-16]!
    MOV_FP_SP       = 0x910003FD  # mov x29, sp
    LDR_X1_X0_16    = 0xF9400801  # ldr x1, [x0, #16]
    LDR_X8_X0_8     = 0xF9400408  # ldr x8, [x0, #8]
    SUB_X8_X8_1     = 0xD1000508  # sub x8, x8, #1
    BL_0            = 0x94000000  # bl <reloc>
    B_0             = 0x14000000  # b <reloc>
    LDP_FP_LR_PST   = 0xA8C17BFD  # ldp x29, x30, [sp], #16
    LDRB_W8_X0_6    = 0x39401808  # ldrb w8, [x0, #6]
    ORR_W8_W8_80    = 0x32190108  # orr w8, w8, #0x80
    STRB_W8_X0_6    = 0x39001808  # strb w8, [x0, #6]
    TST_W8_80       = 0x7219011F  # tst w8, #0x80
    MOV_X0_X1       = 0xAA0103E0  # mov x0, x1
    MOV_X0_1        = 0xD2800020  # mov x0, #1
    MOV_X1_3        = 0xD2800061  # mov x1, #3
    CMP_X0_1        = 0xF100041F  # cmp x0, #1
    CMP_X1_1        = 0xF100043F  # cmp x1, #1
    SUB_X0_X0_2     = 0xD1000800  # sub x0, x0, #2
    LSR_X0_X0_1     = 0xD341FC00  # lsr x0, x0, #1
    LSR_X1_X1_1     = 0xD341FC21  # lsr x1, x1, #1
    LSL_X0_X0_1     = 0xD37FF800  # lsl x0, x0, #1
    ORR_X0_X0_1     = 0xB2400000  # orr x0, x0, #1
    CMP_X1_X8       = 0xEB08003F  # cmp x1, x8
    CSET_W0_HS      = 0x1A9F37E0  # cset w0, hs
    UDIV_X0_X0_X1   = 0x9AC10800  # udiv x0, x0, x1
    SDIV_X0_X8_X9   = 0x9AC90D00  # sdiv x0, x8, x9
    SXTW_X8_W0      = 0x93407C08  # sxtw x8, w0
    CMP_X0_X8       = 0xEB08001F  # cmp x0, x8
    UBFX_X0_X0_0_32 = 0xD3407C00  # ubfx x0, x0, #0, #32
    UBFX_X0_X0_1_8  = 0xD3412000  # ubfx x0, x0, #1, #8
    UBFX_X0_X0_1_16 = 0xD3414000  # ubfx x0, x0, #1, #16
    UBFX_X0_X0_1_32 = 0xD3418000  # ubfx x0, x0, #1, #32
    SBFX_X0_X0_1_32 = 0x93418000  # sbfx x0, x0, #1, #32
    SBFX_X8_X0_1_32 = 0x93418008  # sbfx x8, x0, #1, #32
    SBFX_X9_X1_1_32 = 0x93418029  # sbfx x9, x1, #1, #32

    def B_EQ(imm): return 0x54000000 | ((imm & 0x7FFFF) << 5) | 0x0
    def B_NE(imm): return 0x54000000 | ((imm & 0x7FFFF) << 5) | 0x1
    def B_REL(imm): return 0x14000000 | (imm & 0x3FFFFFF)
    def TBZ(rt, bit, imm):
        return (((bit >> 5) & 1) << 31) | 0x36000000 | ((bit & 0x1F) << 19) | ((imm & 0x3FFF) << 5) | (rt & 0x1F)
    def CBZ_X(rt, imm): return 0xB4000000 | ((imm & 0x7FFFF) << 5) | (rt & 0x1F)

    code, syms, relocs = [], [], []

    def add_fn(name, insns, fn_relocs=()):
        base_off = len(code) * 4
        syms.append((name, base_off))
        for insn_idx, sym in fn_relocs:
            relocs.append((base_off + insn_idx * 4, sym))
        code.extend(insns)

    add_fn("_lean_float_array_get_panic", [FMOV_D0_XZR, RET])
    add_fn("_lean_ptr_addr", [RET])
    add_fn("_lean_is_scalar", [AND_X0_X0_1, RET])
    add_fn("_lean_is_exclusive_obj", [LDR_W8_X0_0, CMP_W8_1, CSET_W0_EQ, RET])
    add_fn("_lean_string_uget_byte_fast", [ADD_X8_X0_32, LDRB_W0_X8_X1, RET])

    sarray_mark_idx = len(code)
    add_fn("_lean_sarray_mark_linear", [
        LDR_W8_X0_0, CMP_W8_1, B_EQ(6),
        STP_FP_LR_PRE, MOV_FP_SP, LDR_X1_X0_16, BL_0, LDP_FP_LR_PST,
        LDRB_W8_X0_6, ORR_W8_W8_80, STRB_W8_X0_6, RET,
    ], fn_relocs=[(6, "_lean_copy_sarray_nonlinear")])

    prop_sa_idx = len(code)
    add_fn("_lean_sarray_propagate_mark", [
        LDRB_W8_X0_6, TST_W8_80, MOV_X0_X1, B_EQ(2),
        B_REL(sarray_mark_idx - (prop_sa_idx + 4)), RET,
    ])

    string_mark_idx = len(code)
    add_fn("_lean_string_mark_linear", [
        LDR_W8_X0_0, CMP_W8_1, B_EQ(6),
        STP_FP_LR_PRE, MOV_FP_SP, LDR_X1_X0_16, BL_0, LDP_FP_LR_PST,
        LDRB_W8_X0_6, ORR_W8_W8_80, STRB_W8_X0_6, RET,
    ], fn_relocs=[(6, "_lean_copy_string_nonlinear")])

    prop_str_idx = len(code)
    add_fn("_lean_string_propagate_mark", [
        LDRB_W8_X0_6, TST_W8_80, MOV_X0_X1, B_EQ(2),
        B_REL(string_mark_idx - (prop_str_idx + 4)), RET,
    ])

    for pfx, nat_ins, int_ins, big_sym in [
        ("int8",  UBFX_X0_X0_1_8,  UBFX_X0_X0_1_8,  "_lean_int8_of_big_int"),
        ("int16", UBFX_X0_X0_1_16, UBFX_X0_X0_1_16, "_lean_int16_of_big_int"),
        ("int32", UBFX_X0_X0_1_32, UBFX_X0_X0_1_32, "_lean_int32_of_big_int"),
        ("int64", LSR_X0_X0_1,     SBFX_X0_X0_1_32, "_lean_int64_of_big_int"),
        ("isize", LSR_X0_X0_1,     SBFX_X0_X0_1_32, "_lean_isize_of_big_int"),
    ]:
        add_fn(f"_lean_{pfx}_of_nat", [TBZ(0, 0, 3), nat_ins, RET, B_0], fn_relocs=[(3, big_sym)])
        add_fn(f"_lean_{pfx}_of_int", [TBZ(0, 0, 3), int_ins, RET, B_0], fn_relocs=[(3, big_sym)])

    if emit_nat_big_shiftl:
        add_fn("_lean_nat_big_shiftl", [B_0], fn_relocs=[(0, "_lean_nat_shiftl")])
    add_fn("_lean_runtime_hold", [MOV_X0_1, RET])

    add_fn("_lean_string_utf8_at_end", [
        TBZ(1, 0, 7), LSR_X1_X1_1, LDR_X8_X0_8, SUB_X8_X8_1,
        CMP_X1_X8, CSET_W0_HS, RET, MOV_X0_1, RET,
    ])

    add_fn("_lean_nat_pred", [
        TBZ(0, 0, 5), CMP_X0_1, B_EQ(2), SUB_X0_X0_2, RET,
        MOV_X1_3, B_0,
    ], fn_relocs=[(6, "_lean_nat_big_sub")])

    add_fn("_lean_nat_div_exact", [
        AND_X8_X0_X1, TBZ(8, 0, 11), CMP_X1_1, B_EQ(7),
        LSR_X0_X0_1, LSR_X1_X1_1, UDIV_X0_X0_X1, LSL_X0_X0_1, ORR_X0_X0_1, RET,
        MOV_X0_1, RET, B_0,
    ], fn_relocs=[(12, "_lean_nat_big_div_exact")])

    add_fn("_lean_int_div_exact", [
        AND_X8_X0_X1, TBZ(8, 0, 15), SBFX_X8_X0_1_32, SBFX_X9_X1_1_32,
        CBZ_X(9, 9), SDIV_X0_X8_X9, SXTW_X8_W0, CMP_X0_X8, B_NE(7),
        UBFX_X0_X0_0_32, LSL_X0_X0_1, ORR_X0_X0_1, RET,
        MOV_X0_1, RET, B_0, B_0,
    ], fn_relocs=[(15, "_lean_big_int64_to_int"), (16, "_lean_int_big_div_exact")])

    text_bytes = struct.pack(f"<{len(code)}I", *code)
    ext_names = sorted({sym for _, sym in relocs})
    all_syms = [(n, 0x0F, 1, a) for n, a in syms] + [(n, 0x01, 0, 0) for n in ext_names]
    sym_idx = {n: i for i, (n, _, _, _) in enumerate(all_syms)}

    strtab = bytearray(b"\x00")
    sym_strx = []
    for n, _, _, _ in all_syms:
        sym_strx.append(len(strtab))
        strtab.extend(n.encode("ascii") + b"\x00")
    while len(strtab) % 4 != 0:
        strtab.append(0)

    sizeofcmds = 152 + 24 + 24 + 80
    text_off = (32 + sizeofcmds + 7) & ~7
    reloc_off = text_off + len(text_bytes)
    reloc_bytes = bytearray()
    for r_addr, sym in relocs:
        r_info = (sym_idx[sym] & 0xFFFFFF) | (1 << 24) | (2 << 25) | (1 << 27) | (2 << 28)
        reloc_bytes.extend(struct.pack("<iI", r_addr, r_info))
    symoff = (reloc_off + len(reloc_bytes) + 7) & ~7
    sym_bytes = bytearray()
    for i, (_, n_type, n_sect, n_val) in enumerate(all_syms):
        sym_bytes.extend(struct.pack("<IBBHQ", sym_strx[i], n_type, n_sect, 0, n_val))
    stroff = symoff + len(sym_bytes)

    minos = (minos_maj << 16) | (minos_min << 8)
    out = bytearray()
    out.extend(struct.pack("<IIIIIIII", 0xFEEDFACF, 0x0100000C, 0, 1, 4, sizeofcmds, 0x2000, 0))
    out.extend(struct.pack("<II16sQQQQIIII", 0x19, 152, b"", 0, len(text_bytes), text_off, len(text_bytes), 7, 7, 1, 0))
    out.extend(struct.pack("<16s16sQQIIIIIIII", b"__text", b"__TEXT", 0, len(text_bytes), text_off, 2, reloc_off, len(relocs), 0x80000400, 0, 0, 0))
    out.extend(struct.pack("<IIIIII", 0x32, 24, plat_id, minos, minos, 0))
    out.extend(struct.pack("<IIIIII", 0x02, 24, symoff, len(all_syms), stroff, len(strtab)))
    out.extend(struct.pack("<20I", 0x0B, 80, 0, 0, 0, len(syms), len(syms), len(ext_names), *([0] * 12)))
    out.extend(b"\x00" * (text_off - len(out)))
    out.extend(text_bytes)
    out.extend(reloc_bytes)
    out.extend(b"\x00" * (symoff - len(out)))
    out.extend(sym_bytes)
    out.extend(strtab)
    with open(out_path, "wb") as f:
        f.write(out)


def emit_low_inlines_elf64_x86_64(out_path, emit_nat_big_shiftl=True):
    """Emit a self-contained x86-64 ELF64 relocatable object with per-function `.text.<sym>`
    sections (compatible with `ld.lld --gc-sections`, `-pie`, `-mno-red-zone`, zero Clang)."""
    funcs = []  # list of (name, bytes, [(reloc_off, target_sym)])

    def add_fn(name, code_bytes, fn_relocs=()):
        funcs.append((name, bytes(code_bytes), list(fn_relocs)))

    # 1. lean_float_array_get_panic(): xorpd xmm0, xmm0; ret
    add_fn("lean_float_array_get_panic", b"\x66\x0f\x57\xc0\xc3")
    # 2. lean_ptr_addr(rdi): mov rax, rdi; ret
    add_fn("lean_ptr_addr", b"\x48\x89\xf8\xc3")
    # 3. lean_is_scalar(rdi): mov eax, edi; and eax, 1; ret
    add_fn("lean_is_scalar", b"\x89\xf8\x83\xe0\x01\xc3")
    # 4. lean_is_exclusive_obj(rdi): cmp dword ptr [rdi], 1; sete al; movzx eax, al; ret
    add_fn("lean_is_exclusive_obj", b"\x83\x3f\x01\x0f\x94\xc0\x0f\xb6\xc0\xc3")
    # 5. lean_string_uget_byte_fast(rdi, rsi): movzx eax, byte ptr [rdi + rsi + 32]; ret
    add_fn("lean_string_uget_byte_fast", b"\x0f\xb6\x44\x37\x20\xc3")

    # 6-9. mark_linear / propagate_mark for sarray & string
    for kind, copy_sym in [("sarray", "lean_copy_sarray_nonlinear"), ("string", "lean_copy_string_nonlinear")]:
        # mov rax, rdi; cmp dword [rdi], 1; je +11; push rbx; mov rsi, [rdi+16]; call copy_sym; pop rbx; or byte [rax+6], 0x80; ret
        c = bytearray(b"\x48\x89\xf8\x83\x3f\x01\x74\x0b\x53\x48\x8b\x77\x10\xe8\x00\x00\x00\x00\x5b\x80\x48\x06\x80\xc3")
        add_fn(f"lean_{kind}_mark_linear", c, [(14, copy_sym)])
        # test byte [rdi+6], 0x80; mov rax, rsi; je +8; mov rdi, rsi; jmp lean_<kind>_mark_linear; ret
        p = bytearray(b"\xf6\x47\x06\x80\x48\x89\xf0\x74\x08\x48\x89\xf7\xe9\x00\x00\x00\x00\xc3")
        add_fn(f"lean_{kind}_propagate_mark", p, [(13, f"lean_{kind}_mark_linear")])

    # 10-19. borrowed lean_int{8,16,32,64,isize}_of_{nat,int}(rdi)
    def mk_of_small(scalar_seq, big_sym):
        # test dil, 1; je +len(scalar_seq); <scalar_seq>; jmp big_sym
        b = bytearray(b"\x40\xf6\xc7\x01\x74") + bytes([len(scalar_seq)]) + scalar_seq + b"\xe9\x00\x00\x00\x00"
        return b, [(6 + len(scalar_seq) + 1, big_sym)]

    for pfx, nat_seq, int_seq, big_sym in [
        ("int8",  b"\x48\x89\xf8\x48\xd1\xe8\x0f\xb6\xc0\xc3", b"\x48\x89\xf8\x48\xd1\xe8\x0f\xb6\xc0\xc3", "lean_int8_of_big_int"),
        ("int16", b"\x48\x89\xf8\x48\xd1\xe8\x0f\xb7\xc0\xc3", b"\x48\x89\xf8\x48\xd1\xe8\x0f\xb7\xc0\xc3", "lean_int16_of_big_int"),
        ("int32", b"\x48\x89\xf8\x48\xd1\xe8\x89\xc0\xc3",     b"\x48\x89\xf8\x48\xd1\xe8\x89\xc0\xc3",     "lean_int32_of_big_int"),
        ("int64", b"\x48\x89\xf8\x48\xd1\xe8\xc3",             b"\x48\x89\xf8\x48\xd1\xe8\x48\x63\xc0\xc3", "lean_int64_of_big_int"),
        ("isize", b"\x48\x89\xf8\x48\xd1\xe8\xc3",             b"\x48\x89\xf8\x48\xd1\xe8\x48\x63\xc0\xc3", "lean_isize_of_big_int"),
    ]:
        b, r = mk_of_small(nat_seq, big_sym)
        add_fn(f"lean_{pfx}_of_nat", b, r)
        b, r = mk_of_small(int_seq, big_sym)
        add_fn(f"lean_{pfx}_of_int", b, r)

    # 20. Optional lean_nat_big_shiftl -> lean_nat_shiftl (Lean 4.35 only; 4.38 exports lean_nat_big_shiftl)
    if emit_nat_big_shiftl:
        add_fn("lean_nat_big_shiftl", b"\xe9\x00\x00\x00\x00", [(1, "lean_nat_shiftl")])

    # 21. lean_runtime_hold(rdi): mov eax, 1; ret
    add_fn("lean_runtime_hold", b"\xb8\x01\x00\x00\x00\xc3")
    # 21b. lean_byte_array_dec_lt(rdi, rsi): tail-jump to lean_byte_array_lt
    add_fn("lean_byte_array_dec_lt", b"\xe9\x00\x00\x00\x00", [(1, "lean_byte_array_lt")])

    # 22. lean_string_utf8_at_end(rdi=s, rsi=i)
    body_at_end = (
        b"\x48\x89\xf1"      # mov rcx, rsi
        b"\x48\xd1\xe9"      # shr rcx, 1
        b"\x48\x8b\x57\x08"  # mov rdx, [rdi + 8]
        b"\x48\x83\xea\x01"  # sub rdx, 1
        b"\x48\x39\xd1"      # cmp rcx, rdx
        b"\x0f\x93\xc0"      # setae al
    )
    add_fn("lean_string_utf8_at_end",
           b"\xb8\x01\x00\x00\x00\x40\xf6\xc6\x01\x74" + bytes([len(body_at_end)]) + body_at_end + b"\xc3")

    # 23. lean_nat_pred(rdi=n)
    scalar_pred = b"\x48\x89\xf8\x48\x83\xf8\x01\x74\x04\x48\x83\xe8\x02\xc3"
    pred_bytes = b"\x40\xf6\xc7\x01\x74" + bytes([len(scalar_pred)]) + scalar_pred + b"\xbe\x03\x00\x00\x00\xe9\x00\x00\x00\x00"
    add_fn("lean_nat_pred", pred_bytes, [(len(pred_bytes) - 4, "lean_nat_big_sub")])

    # 24. lean_nat_div_exact(rdi=a1, rsi=a2)
    nat_div_body = (
        b"\x48\x89\xf8"          # mov rax, rdi
        b"\x48\xd1\xe8"          # shr rax, 1
        b"\x48\x89\xf1"          # mov rcx, rsi
        b"\x48\xd1\xe9"          # shr rcx, 1
        b"\x31\xd2"              # xor edx, edx
        b"\x48\xf7\xf1"          # div rcx
        b"\x48\x8d\x44\x00\x01"  # lea rax, [rax + rax + 1]
        b"\xc3"                  # ret
    )
    nat_ret_zero = b"\xb8\x01\x00\x00\x00\xc3"
    nat_scalar = b"\x48\x83\xfe\x01\x74" + bytes([len(nat_div_body)]) + nat_div_body + nat_ret_zero
    nat_div_bytes = b"\x48\x89\xf8\x48\x21\xf0\xa8\x01\x74" + bytes([len(nat_scalar)]) + nat_scalar + b"\xe9\x00\x00\x00\x00"
    add_fn("lean_nat_div_exact", nat_div_bytes, [(len(nat_div_bytes) - 4, "lean_nat_big_div_exact")])

    # 25. lean_int_div_exact(rdi=a1, rsi=a2)
    int_ret_zero = b"\xb8\x01\x00\x00\x00\xc3"
    int_box_ret = b"\x89\xc0\x48\x8d\x44\x00\x01\xc3"  # mov eax, eax; lea rax, [rax+rax+1]; ret
    int_big_res = b"\x48\x89\xc7\xe9\x00\x00\x00\x00"  # mov rdi, rax; jmp lean_big_int64_to_int
    int_div_core = (
        b"\x48\x99"          # cqo
        b"\x48\xf7\xf9"      # idiv rcx
        b"\x48\x63\xd0"      # movsxd rdx, eax
        b"\x48\x39\xd0"      # cmp rax, rdx
        b"\x75" + bytes([len(int_box_ret) + len(int_ret_zero)]) +  # jne .big_res
        int_box_ret
    )
    int_scalar_pre = (
        b"\x48\x89\xf8\x48\xd1\xe8\x48\x63\xc0"  # mov rax, rdi; shr rax, 1; movsxd rax, eax
        b"\x48\x89\xf1\x48\xd1\xe9\x48\x63\xc9"  # mov rcx, rsi; shr rcx, 1; movsxd rcx, ecx
        b"\x48\x85\xc9"                          # test rcx, rcx
        b"\x74" + bytes([len(int_div_core)])     # je .ret_zero
    )
    int_scalar = int_scalar_pre + int_div_core + int_ret_zero + int_big_res
    int_div_bytes = b"\x48\x89\xf8\x48\x21\xf0\xa8\x01\x74" + bytes([len(int_scalar)]) + int_scalar + b"\xe9\x00\x00\x00\x00"
    big_res_reloc_off = len(int_div_bytes) - 5 - 4  # inside int_big_res before final jmp
    big_div_reloc_off = len(int_div_bytes) - 4
    add_fn("lean_int_div_exact", int_div_bytes, [
        (big_res_reloc_off, "lean_big_int64_to_int"),
        (big_div_reloc_off, "lean_int_big_div_exact"),
    ])

    # Build ELF64 object with per-function .text.<name> and .rela.text.<name> sections!
    # Section layout:
    #   0: NULL
    #   1..N: .text.<name>
    #   N+1..N+R: .rela.text.<name> (only for funcs with relocs)
    #   symtab, strtab, shstrtab, .note.GNU-stack
    shstrtab = bytearray(b"\x00")
    def add_shstr(s):
        off = len(shstrtab)
        shstrtab.extend(s.encode("ascii") + b"\x00")
        return off

    strtab = bytearray(b"\x00")
    def add_str(s):
        off = len(strtab)
        strtab.extend(s.encode("ascii") + b"\x00")
        return off

    def_names = {n for n, _, _ in funcs}
    ext_names = sorted({sym for _, _, rs in funcs for _, sym in rs if sym not in def_names})

    # Symbol table: [0] NULL, then all defined global funcs, then extern UND symbols
    sym_entries = [(0, 0, 0, 0, 0, 0)]  # (st_name, st_info, st_other, st_shndx, st_value, st_size)
    sym_idx = {}
    for i, (name, code_bytes, _) in enumerate(funcs):
        sec_idx = i + 1
        sym_idx[name] = len(sym_entries)
        # STB_GLOBAL (1) << 4 | STT_FUNC (2) = 0x12
        sym_entries.append((add_str(name), 0x12, 0, sec_idx, 0, len(code_bytes)))
    for name in ext_names:
        sym_idx[name] = len(sym_entries)
        # STB_GLOBAL (1) << 4 | STT_NOTYPE (0) = 0x10, SHN_UNDEF = 0
        sym_entries.append((add_str(name), 0x10, 0, 0, 0, 0))

    # Build section payloads
    sections = []  # (sh_name, sh_type, sh_flags, sh_addr, sh_link, sh_info, sh_addralign, sh_entsize, data)
    # 0: NULL
    sections.append((0, 0, 0, 0, 0, 0, 0, 0, b""))
    # 1..N: .text.<name>
    for name, code_bytes, _ in funcs:
        sections.append((add_shstr(f".text.{name}"), 1, 0x6, 0, 0, 0, 16, 0, code_bytes))

    # Placeholder index for symtab/strtab/shstrtab/note
    rela_funcs = [(i + 1, name, rs) for i, (name, _, rs) in enumerate(funcs) if rs]
    symtab_idx = 1 + len(funcs) + len(rela_funcs)
    strtab_idx = symtab_idx + 1
    shstrtab_idx = strtab_idx + 1
    gnu_stack_idx = shstrtab_idx + 1

    # .rela.text.<name>
    for target_sec_idx, name, rs in rela_funcs:
        rdata = bytearray()
        for r_off, sym in rs:
            # R_X86_64_PLT32 = 4, addend = -4
            r_info = (sym_idx[sym] << 32) | 4
            rdata.extend(struct.pack("<QQq", r_off, r_info, -4))
        sections.append((add_shstr(f".rela.text.{name}"), 4, 0x40, 0, symtab_idx, target_sec_idx, 8, 24, bytes(rdata)))

    symtab_bytes = bytearray()
    for st_name, st_info, st_other, st_shndx, st_val, st_sz in sym_entries:
        symtab_bytes.extend(struct.pack("<IBBHQQ", st_name, st_info, st_other, st_shndx, st_val, st_sz))

    # symtab (sh_info = first non-local symbol = 1)
    sections.append((add_shstr(".symtab"), 2, 0, 0, strtab_idx, 1, 8, 24, bytes(symtab_bytes)))
    sections.append((add_shstr(".strtab"), 3, 0, 0, 0, 0, 1, 0, bytes(strtab)))
    shstr_name = add_shstr(".shstrtab")
    gnu_name = add_shstr(".note.GNU-stack")
    sections.append((shstr_name, 3, 0, 0, 0, 0, 1, 0, bytes(shstrtab)))
    sections.append((gnu_name, 1, 0, 0, 0, 0, 1, 0, b""))

    # Lay out file: ELF64 header (64B) + section data + section headers
    buf = bytearray(64)
    sec_offsets = []
    for sh_name, sh_type, sh_flags, sh_addr, sh_link, sh_info, sh_align, sh_entsize, data in sections:
        if sh_type == 0:
            sec_offsets.append(0)
            continue
        if sh_align > 1:
            pad = (-len(buf)) % sh_align
            buf.extend(b"\x00" * pad)
        sec_offsets.append(len(buf))
        buf.extend(data)

    pad = (-len(buf)) % 8
    buf.extend(b"\x00" * pad)
    e_shoff = len(buf)
    for (sh_name, sh_type, sh_flags, sh_addr, sh_link, sh_info, sh_align, sh_entsize, data), off in zip(sections, sec_offsets):
        buf.extend(struct.pack(
            "<IIQQQQIIQQ",
            sh_name, sh_type, sh_flags, sh_addr, off, len(data), sh_link, sh_info, sh_align, sh_entsize,
        ))

    # Patch ELF64 header (ET_REL=1, EM_X86_64=62)
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
        1, 62, 1, 0, 0, e_shoff, 0, 64, 0, 0, 64, len(sections), shstrtab_idx,
    )
    buf[:64] = ehdr
    with open(out_path, "wb") as f:
        f.write(buf)


def build_sym_to_mod_map(toolchain, pkgs):
    src_root = os.path.join(toolchain, "src/lean")
    sym_to_mod = {}
    for top in pkgs:
        top_file = os.path.join(src_root, top + ".lean")
        if os.path.isfile(top_file):
            sym_to_mod[top] = top
        top_dir = os.path.join(src_root, top)
        if os.path.isdir(top_dir):
            for root, _, files in os.walk(top_dir):
                for fn in files:
                    if fn.endswith(".lean"):
                        rel = os.path.relpath(os.path.join(root, fn), src_root)[:-5]
                        mod = rel.replace(os.sep, ".")
                        sym_to_mod[mod.replace(".", "_")] = mod
    return sym_to_mod


def compute_stdlib_closure(input_paths, toolchain, libs_dir, pkgs, spec):
    pfx = spec["sym_prefix"]
    init_pfx = pfx + "initialize_"
    rt_init_pfx = pfx + "runtime_initialize_"

    app_defs, app_undefs = nm_defs_undefs(input_paths, spec)
    app_ext = app_undefs - app_defs

    libs = []
    for pkg in pkgs:
        p = os.path.join(libs_dir, f"lib{pkg}.a")
        if os.path.isfile(p):
            libs.append((pkg, p))

    all_mems = {}
    sym_to_loc = {}
    for pkg, path in libs:
        mems = parse_archive_members(path, spec)
        all_mems[pkg] = mems
        for idx, (_, defs, _) in enumerate(mems):
            for s in defs:
                if s not in sym_to_loc:
                    sym_to_loc[s] = (pkg, idx)

    seeds = set(app_ext)
    # Include libleanrt.a callbacks into Init/Std/Lean when libleanrt.a is present (hosted Darwin/Linux)
    rt_path = os.path.join(libs_dir, "libleanrt.a")
    if os.path.isfile(rt_path):
        _, rt_undefs = nm_defs_undefs([rt_path], spec)
        seeds |= (rt_undefs & set(sym_to_loc.keys()))

    needed = set()
    q = list(seeds)
    seen = set(seeds)
    while q:
        s = q.pop()
        loc = sym_to_loc.get(s)
        if loc is not None and loc not in needed:
            needed.add(loc)
            pkg, idx = loc
            for us in all_mems[pkg][idx][2]:
                if us not in seen:
                    seen.add(us)
                    q.append(us)

    sym_to_mod = build_sym_to_mod_map(toolchain, pkgs)
    mods_by_pkg = {pkg: [] for pkg in pkgs}
    for pkg, idx in sorted(needed):
        _, defs, _ = all_mems[pkg][idx]
        inits = [s[len(init_pfx):] for s in defs if s.startswith(init_pfx)]
        if not inits:
            inits = [s[len(rt_init_pfx):] for s in defs if s.startswith(rt_init_pfx)]
        if not inits:
            continue
        mod = sym_to_mod.get(inits[0])
        if mod is None:
            raise RuntimeError(f"cannot map initializer {inits[0]} to toolchain .lean source")
        mods_by_pkg[pkg].append(mod)

    all_mods = []
    for pkg in pkgs:
        all_mods.extend(mods_by_pkg[pkg])
    return all_mods, mods_by_pkg, sym_to_loc


def find_elf_ar(explicit_ar, toolchain):
    if explicit_ar:
        return explicit_ar
    candidates = [
        os.path.join(os.environ.get("SILO_LLVM_BIN", ""), "llvm-ar"),
        os.path.join(toolchain, "bin", "llvm-ar"),
        os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/llvm-ar"),
        shutil.which("llvm-ar") or "",
        shutil.which("ar") or "",
    ]
    for c in candidates:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise RuntimeError("cannot find llvm-ar or ar for ELF64 archiving")


def parse_args(argv):
    # Backwards-compatible positional invocation from ios_lean_sources.sh:
    # <app_dir> <app_lib.a> <out_std.a> <platform> <lean_silicon> <toolchain> <strict>
    if len(argv) == 7 and not any(a.startswith("--") for a in argv):
        app_dir, app_lib_a, out_std_a, platform, silicon, toolchain, strict_s = argv
        return argparse.Namespace(
            target=platform,
            app_dir=app_dir,
            inputs=[app_lib_a],
            out=out_std_a,
            lean_silicon=silicon,
            toolchain=toolchain,
            libs_dir=os.path.join(toolchain, "lib/lean"),
            pkgs="Lean,Std,Init",
            function_sections=False,
            strict=(strict_s == "1"),
            ar=None,
            minos="17.0",
        )
    p = argparse.ArgumentParser(description="Compile Lean stdlib closure natively via lean-silicon.")
    p.add_argument("--target", required=True, help="Target triple or Apple platform (ios|iossim|maccatalyst|x86_64-unknown-none-elf)")
    p.add_argument("--app-dir", required=True, help="Lake package directory")
    p.add_argument("--inputs", nargs="+", required=True, help="Input .a or .o files whose undefined symbols seed the closure")
    p.add_argument("--out", required=True, help="Output static archive path")
    p.add_argument("--lean-silicon", required=True, help="Path to lean-silicon binary")
    p.add_argument("--toolchain", required=True, help="Host Lean toolchain prefix containing src/lean/")
    p.add_argument("--libs-dir", default=None, help="Directory with prebuilt lib{Lean,Std,Init}.a for closure tracing (default: <toolchain>/lib/lean)")
    p.add_argument("--pkgs", default="Lean,Std,Init", help="Comma-separated stdlib packages to replace")
    p.add_argument("--function-sections", action="store_true", help="Pass --function-sections to lean-silicon (ELF64 --gc-sections)")
    p.add_argument("--strict", action="store_true", help="Fail if any stdlib symbol remains unresolved")
    p.add_argument("--ar", default=None, help="Explicit llvm-ar/ar path for ELF64")
    p.add_argument("--minos", default="17.0", help="Apple Mach-O minos version (default: 17.0)")
    args = p.parse_args(argv)
    if args.libs_dir is None:
        args.libs_dir = os.path.join(args.toolchain, "lib/lean")
    return args


def main():
    args = parse_args(sys.argv[1:])
    spec = target_spec(args.target)
    pkgs = [p.strip() for p in args.pkgs.split(",") if p.strip()]

    t0 = time.time()
    all_mods, mods_by_pkg, sym_to_loc = compute_stdlib_closure(args.inputs, args.toolchain, args.libs_dir, pkgs, spec)
    mod_hash = hashlib.sha256("\n".join(sorted(all_mods)).encode()).hexdigest()
    silicon_hash = sha256_file(args.lean_silicon)
    script_hash = sha256_file(os.path.abspath(__file__))
    fs_tag = "fs1" if args.function_sections else "fs0"
    stamp = f"v2|{args.target}|{args.minos}|{fs_tag}|{args.toolchain}|{silicon_hash[:16]}|{script_hash[:16]}|{mod_hash[:16]}"
    cache_key = hashlib.sha256(stamp.encode()).hexdigest()[:24]

    pkg_summary = ", ".join(f"{p}={len(mods_by_pkg[p])}" for p in pkgs)
    out_dir = os.path.dirname(os.path.abspath(args.out))
    stamp_path = os.path.join(out_dir, ".stdlib-silicon.stamp")
    if os.path.isfile(args.out) and os.path.isfile(stamp_path) and open(stamp_path).read().strip() == stamp:
        sz_mb = os.path.getsize(args.out) / (1024 * 1024)
        print(f"build_lean_stdlib_silicon: cached {args.out} ({sz_mb:.2f} MB; {pkg_summary})")
        return

    cache_root = os.environ.get(
        "LEAN_SILICON_STDLIB_CACHE",
        os.path.expanduser("~/Library/Caches/lean-silicon-stdlib"),
    )
    safe_target = re.sub(r"[^a-zA-Z0-9._-]", "_", args.target)
    cached_a = os.path.join(cache_root, f"{safe_target}-{cache_key}", "libLeanStdSilicon.a") if cache_root else ""
    if cached_a and os.path.isfile(cached_a):
        os.makedirs(out_dir, exist_ok=True)
        tmp_dst = args.out + ".tmp"
        shutil.copyfile(cached_a, tmp_dst)
        os.replace(tmp_dst, args.out)
        open(stamp_path, "w").write(stamp + "\n")
        sz_mb = os.path.getsize(args.out) / (1024 * 1024)
        print(f"build_lean_stdlib_silicon: cache hit -> {args.out} ({sz_mb:.2f} MB; {pkg_summary})")
        return

    env_txt = subprocess.check_output(["lake", "env", "env"], cwd=args.app_dir, text=True)
    env = dict(line.split("=", 1) for line in env_txt.splitlines() if "=" in line)
    src_root = os.path.join(args.toolchain, "src/lean")
    ver = parse_version_h(args.toolchain)
    jobs = int(os.environ.get("LEAN_SILICON_JOBS", "10"))

    base_flags = [args.lean_silicon, "--arch", spec["arch"], "--format", spec["fmt"]]
    if spec["platform"]:
        base_flags += ["--platform", spec["platform"], "--minos", args.minos]
    if args.function_sections and spec["fmt"] == "elf64":
        base_flags += ["--function-sections"]

    with tempfile.TemporaryDirectory(prefix="lean-stdlib-silicon-") as tmp:
        setup_dir = os.path.join(tmp, "setups")
        obj_dir = os.path.join(tmp, "objs")
        os.makedirs(setup_dir)
        os.makedirs(obj_dir)

        def compile_one(mod):
            src = os.path.join(src_root, mod.replace(".", "/") + ".lean")
            obj = os.path.join(obj_dir, mod.replace(".", "_") + ".o")
            if not os.path.isfile(src):
                return (mod, False, obj, f"missing source {src}")
            head = open(src, "r", errors="replace").read(600)
            is_mod = any(l.strip() == "module" for l in head.splitlines()[:25])
            for async_opt in (True, False):
                setup_p = os.path.join(setup_dir, f"{mod}_{int(async_opt)}.setup.json")
                with open(setup_p, "w") as sf:
                    json.dump({
                        "name": mod,
                        "isModule": is_mod,
                        "importArts": {},
                        "dynlibs": [],
                        "plugins": [],
                        "options": {"Elab.async": async_opt},
                    }, sf)
                r = subprocess.run(
                    base_flags + ["--no-main", "--quiet", "--setup", setup_p, "compile-file", src, obj],
                    cwd=args.app_dir, env=env, capture_output=True, text=True,
                )
                if r.returncode == 0:
                    return (mod, True, obj, "")
                last_err = " | ".join((r.stdout + "\n" + r.stderr).strip().splitlines()[-3:])
            return (mod, False, obj, last_err)

        with ThreadPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(compile_one, all_mods))

        failures = [(m, e) for m, ok, _, e in results if not ok]
        if failures:
            msg = "\n".join(f"  {m}: {e}" for m, e in failures[:20])
            sys.exit(f"build_lean_stdlib_silicon: {len(failures)}/{len(all_mods)} modules failed:\n{msg}")

        objs = [obj for _, _, obj, _ in results]

        # Compile pure-Lean lean.h inline wrappers
        inlines_lean = os.path.join(tmp, "LeanStdInlines.lean")
        inlines_obj = os.path.join(obj_dir, "LeanStdInlines.o")
        write_lean_std_inlines_src(inlines_lean, ver)
        r = subprocess.run(
            base_flags + ["--no-init", "--no-main", "--quiet", "--mod-name", "LeanStdInlines", "compile-file", inlines_lean, inlines_obj],
            cwd=args.app_dir, env=env, capture_output=True, text=True,
        )
        if r.returncode != 0:
            sys.exit(f"build_lean_stdlib_silicon: LeanStdInlines compile failed:\n{r.stdout}\n{r.stderr}")
        objs.append(inlines_obj)

        # Emit pure native low-level borrowed/pointer helpers (zero Clang)
        low_obj = os.path.join(obj_dir, "LeanStdLowInlines.o")
        emit_shiftl = not ver["has_exported_big_shiftl"]
        if spec["fmt"] == "macho64" and spec["arch"] == "arm64":
            maj, min_v = (int(x) for x in args.minos.split(".")[:2])
            emit_low_inlines_macho_arm64(low_obj, PLAT_IDS[spec["platform"]], maj, min_v, emit_nat_big_shiftl=emit_shiftl)
        elif spec["fmt"] == "elf64" and spec["arch"] == "x86_64":
            emit_low_inlines_elf64_x86_64(low_obj, emit_nat_big_shiftl=emit_shiftl)
        else:
            raise RuntimeError(f"unsupported low-inlines target: {spec}")
        objs.append(low_obj)

        tmp_a = os.path.join(tmp, "libLeanStdSilicon.a")
        if spec["fmt"] == "macho64":
            subprocess.run(["libtool", "-static", "-o", tmp_a, *objs], check=True)
        else:
            ar_bin = find_elf_ar(args.ar, args.toolchain)
            subprocess.run([ar_bin, "rcs", tmp_a, *objs], check=True)

        # Self-verify: 0 duplicate globals, 0 remaining undefs in replaced stdlib archives
        app_defs, app_undefs = nm_defs_undefs(args.inputs, spec)
        std_defs_cnt, std_undefs = nm_defs_undefs([tmp_a], spec, count_defs=True)
        dups = [s for s, c in std_defs_cnt.items() if c > 1]
        overlap = sorted(app_defs & set(std_defs_cnt.keys()))
        if dups or overlap:
            sys.exit(f"build_lean_stdlib_silicon: symbol collision! dups={dups[:10]} overlap={overlap[:10]}")

        comb_defs = app_defs | set(std_defs_cnt.keys())
        comb_undefs = (app_undefs | std_undefs) - comb_defs
        remaining_stdlib = sorted(comb_undefs & set(sym_to_loc.keys()))
        if remaining_stdlib and args.strict:
            sys.exit(
                f"build_lean_stdlib_silicon: --strict: {len(remaining_stdlib)} unresolved "
                f"stdlib symbols remain: {remaining_stdlib[:20]}"
            )

        os.makedirs(out_dir, exist_ok=True)
        tmp_dst = args.out + ".tmp"
        shutil.copyfile(tmp_a, tmp_dst)
        os.replace(tmp_dst, args.out)
        open(stamp_path, "w").write(stamp + "\n")

        if cached_a:
            try:
                os.makedirs(os.path.dirname(cached_a), exist_ok=True)
                c_tmp = cached_a + f".{os.getpid()}.tmp"
                shutil.copyfile(args.out, c_tmp)
                os.replace(c_tmp, cached_a)
            except OSError:
                pass

    dt = time.time() - t0
    sz_mb = os.path.getsize(args.out) / (1024 * 1024)
    print(
        f"build_lean_stdlib_silicon: compiled {len(all_mods)} stdlib modules ({pkg_summary}) "
        f"+ inline helpers [{args.target}] -> {args.out} ({sz_mb:.2f} MB) in {dt:.1f}s "
        f"(remaining stdlib undefs: {len(remaining_stdlib)})"
    )


if __name__ == "__main__":
    main()
