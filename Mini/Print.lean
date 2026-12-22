import Mini.Lang

/-! # Printing a program as C

Every value is a `uint64_t`. Memory is read and written through two helpers that copy eight bytes, which a
compiler turns into one instruction and which, unlike a cast pointer, C lets alias anything. A function is
`static` under its own name with `mini_` in front; one that C is to see gets a second, thin function under
its real name that converts the types at the edge and nothing else. -/

namespace Mini

def Op.c : Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .shl => "<<" | .shr => ">>" | .and => "&" | .or => "|" | .xor => "^"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="

def Op.compares : Op → Bool
  | .eq | .ne | .lt | .le => true
  | _ => false

def Expr.c : Expr → String
  | .lit value => s!"{value.toNat}ull"
  | .var name => name
  | .global name => name
  | .item array i => s!"{array}[{i.c}]"
  | .load address => s!"mini_load({address.c})"
  | .part bytes address => s!"mini_load{8 * bytes}({address.c})"
  | .op o a b => if o.compares then s!"(uint64_t)({a.c} {o.c} {b.c})" else s!"({a.c} {o.c} {b.c})"

def pad (depth : Nat) : String := "".pushn ' ' (4 * depth)

mutual
  def Stmt.c (others : List (String × Seen)) (depth : Nat) : Stmt → String
    | .set name value => s!"{pad depth}{name} = {value.c};\n"
    | .setGlobal name value => s!"{pad depth}{name} = {value.c};\n"
    | .setItem array i value => s!"{pad depth}{array}[{i.c}] = {value.c};\n"
    | .store address value => s!"{pad depth}mini_store({address.c}, {value.c});\n"
    | .storePart bytes address value => s!"{pad depth}mini_store{8 * bytes}({address.c}, {value.c});\n"
    | .branch condition yes [] => s!"{pad depth}if ({condition.c}) \{\n{block others (depth + 1) yes}{pad depth}}\n"
    | .branch condition yes no =>
      s!"{pad depth}if ({condition.c}) \{\n{block others (depth + 1) yes}{pad depth}} else \{\n{block others (depth + 1) no}{pad depth}}\n"
    | .loop condition body => s!"{pad depth}while ({condition.c}) \{\n{block others (depth + 1) body}{pad depth}}\n"
    | .call result function arguments =>
      let call := s!"mini_{function}({", ".intercalate (arguments.map Expr.c)})"
      match result with
      | some name => s!"{pad depth}{name} = {call};\n"
      | none => s!"{pad depth}{call};\n"
    | .callOther result function arguments =>
      let types := match others.find? (·.1 == function) with
        | some (_, seen) => seen.parameters
        | none => []
      let passed := ", ".intercalate ((arguments.zip types).map fun (argument, type) => s!"({type}){argument.c}")
      match result with
      | some name => s!"{pad depth}{name} = (uint64_t){function}({passed});\n"
      | none => s!"{pad depth}{function}({passed});\n"
    | .outside result c =>
      match result with
      | some name => s!"{pad depth}{name} = (uint64_t)({c});\n"
      | none => s!"{pad depth}{c};\n"
    | .hide name => s!"{pad depth}__asm__ volatile(\"\" : \"+r\"({name}));\n"
    | .keep address => s!"{pad depth}__asm__ volatile(\"\" : : \"r\"({address.c}) : \"memory\");\n"
    | .stop why => s!"{pad depth}rt_stop({repr why});\n"
    | .give value => s!"{pad depth}return {value.c};\n"
  def block (others : List (String × Seen)) (depth : Nat) : List Stmt → String
    | [] => ""
    | s :: rest => s.c others depth ++ block others depth rest
end

mutual
  /-- The locals a statement assigns, in the order they first appear. -/
  def Stmt.assigned : Stmt → List String
    | .set name _ => [name]
    | .branch _ yes no => assignedIn yes ++ assignedIn no
    | .loop _ body => assignedIn body
    | .call (some name) _ _ => [name]
    | .callOther (some name) _ _ => [name]
    | .outside (some name) _ => [name]
    | _ => []
  def assignedIn : List Stmt → List String
    | [] => []
    | s :: rest => s.assigned ++ assignedIn rest
end

def Function.signature (f : Function) : String :=
  let parameters := if f.parameters.isEmpty then "void" else ", ".intercalate (f.parameters.map (s!"uint64_t {·}"))
  s!"static uint64_t mini_{f.name}({parameters})"

def comment (text : String) : String := if text.isEmpty then "" else s!"/* {text} */\n"

def Function.c (others : List (String × Seen)) (f : Function) : String :=
  let locals := (assignedIn f.body).eraseDups.filter (!f.parameters.contains ·)
  let declared := String.join (locals.map (s!"    uint64_t {·} = 0;\n"))
  -- A function whose last statement gives its result needs nothing after it; any other gives zero.
  let last := match f.body.getLast? with
    | some (.give _) => ""
    | _ => "    return 0;\n"
  let inside := s!"{comment f.about}{f.signature} \{\n{declared}{block others 1 f.body}{last}}\n"
  match f.seen with
  | none => inside
  | some seen =>
    let named := f.parameters.zip seen.parameters
    let parameters := if named.isEmpty then "void" else ", ".intercalate (named.map fun (name, type) => s!"{type} {name}")
    let passed := ", ".intercalate (f.parameters.map (s!"(uint64_t){·}"))
    let call := s!"mini_{f.name}({passed})"
    let body := if seen.result == "void" then s!"    {call};\n" else s!"    return ({seen.result}){call};\n"
    s!"{inside}\n{seen.result} {f.name}({parameters}) \{\n{body}}\n"

def Program.c (p : Program) (source : String) : String :=
  let globals := String.join (p.globals.map (s!"static uint64_t {·};\n"))
  let arrays := String.join (p.arrays.map fun (name, size) => s!"static uint64_t {name}[{size}];\n")
  let declarations := String.join (p.functions.map (s!"{·.signature};\n"))
  let functions := "\n".intercalate (p.functions.map (Function.c p.others))
  let parts := String.join ([8, 16, 32].map fun bits =>
    s!"__attribute__((unused)) static inline uint64_t mini_load{bits}(uint64_t address) \{\n    uint{bits}_t part;\n    __builtin_memcpy(&part, (void const *)address, sizeof part);\n    return part;\n}\n\n__attribute__((unused)) static inline void mini_store{bits}(uint64_t address, uint64_t word) \{\n    uint{bits}_t part = (uint{bits}_t)word;\n    __builtin_memcpy((void *)address, &part, sizeof part);\n}\n\n")
  s!"/*\n{p.about}\n\nThis file is printed from {source} by `mini-print` when the runtime is built. Change that, not this.\n*/\n{p.preamble}\n__attribute__((unused)) static inline uint64_t mini_load(uint64_t address) \{\n    uint64_t word;\n    __builtin_memcpy(&word, (void const *)address, sizeof word);\n    return word;\n}\n\n__attribute__((unused)) static inline void mini_store(uint64_t address, uint64_t word) \{\n    __builtin_memcpy((void *)address, &word, sizeof word);\n}\n\n{parts}{globals}{arrays}\n{declarations}\n{functions}"

/-! # Printing a program as JSON (for direct lowering in `lean-silicon`) -/

private def jsonHexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

private def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"'  => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | _ =>
      let n := c.toNat
      if n < 0x20 then
        out := out ++ "\\u00" ++ String.ofList [jsonHexDigit (n / 16), jsonHexDigit (n % 16)]
      else
        out := out.push c
  return out.push '"'

private def jsonArr (items : List String) : String :=
  "[" ++ ",".intercalate items ++ "]"

private def jsonOptStr : Option String → String
  | none => "null"
  | some s => jsonEscape s

def Op.json : Op → String
  | .add => "\"add\"" | .sub => "\"sub\"" | .mul => "\"mul\"" | .div => "\"div\""
  | .shl => "\"shl\"" | .shr => "\"shr\"" | .and => "\"and\"" | .or => "\"or\"" | .xor => "\"xor\""
  | .eq  => "\"eq\""  | .ne  => "\"ne\""  | .lt  => "\"lt\""  | .le => "\"le\""

def Expr.json : Expr → String
  | .lit value => s!"\{\"k\":\"lit\",\"v\":{jsonEscape (toString value.toNat)}}"
  | .var name => s!"\{\"k\":\"var\",\"name\":{jsonEscape name}}"
  | .global name => s!"\{\"k\":\"global\",\"name\":{jsonEscape name}}"
  | .item array i => s!"\{\"k\":\"item\",\"array\":{jsonEscape array},\"i\":{i.json}}"
  | .load address => s!"\{\"k\":\"load\",\"addr\":{address.json}}"
  | .part bytes address => s!"\{\"k\":\"part\",\"bytes\":{bytes},\"addr\":{address.json}}"
  | .op o a b => s!"\{\"k\":\"op\",\"o\":{o.json},\"a\":{a.json},\"b\":{b.json}}"

mutual
  def Stmt.json : Stmt → String
    | .set name value =>
      s!"\{\"k\":\"set\",\"name\":{jsonEscape name},\"val\":{value.json}}"
    | .setGlobal name value =>
      s!"\{\"k\":\"setGlobal\",\"name\":{jsonEscape name},\"val\":{value.json}}"
    | .setItem array i value =>
      s!"\{\"k\":\"setItem\",\"array\":{jsonEscape array},\"i\":{i.json},\"val\":{value.json}}"
    | .store address value =>
      s!"\{\"k\":\"store\",\"addr\":{address.json},\"val\":{value.json}}"
    | .storePart bytes address value =>
      s!"\{\"k\":\"storePart\",\"bytes\":{bytes},\"addr\":{address.json},\"val\":{value.json}}"
    | .branch condition yes no =>
      s!"\{\"k\":\"branch\",\"cond\":{condition.json},\"yes\":{stmtsJson yes},\"no\":{stmtsJson no}}"
    | .loop condition body =>
      s!"\{\"k\":\"loop\",\"cond\":{condition.json},\"body\":{stmtsJson body}}"
    | .call result function arguments =>
      s!"\{\"k\":\"call\",\"res\":{jsonOptStr result},\"fn\":{jsonEscape function},\"args\":{jsonArr (arguments.map Expr.json)}}"
    | .callOther result function arguments =>
      s!"\{\"k\":\"callOther\",\"res\":{jsonOptStr result},\"fn\":{jsonEscape function},\"args\":{jsonArr (arguments.map Expr.json)}}"
    | .outside result c =>
      s!"\{\"k\":\"outside\",\"res\":{jsonOptStr result},\"c\":{jsonEscape c}}"
    | .hide name =>
      s!"\{\"k\":\"hide\",\"name\":{jsonEscape name}}"
    | .keep address =>
      s!"\{\"k\":\"keep\",\"addr\":{address.json}}"
    | .stop why =>
      s!"\{\"k\":\"stop\",\"why\":{jsonEscape why}}"
    | .give value =>
      s!"\{\"k\":\"give\",\"val\":{value.json}}"

  def stmtsJson : List Stmt → String
    | xs => "[" ++ ",".intercalate (stmtsJsonList xs) ++ "]"

  def stmtsJsonList : List Stmt → List String
    | [] => []
    | s :: rest => s.json :: stmtsJsonList rest
end

def Seen.json (s : Seen) : String :=
  s!"\{\"result\":{jsonEscape s.result},\"parameters\":{jsonArr (s.parameters.map jsonEscape)}}"

def Function.json (f : Function) : String :=
  let seenStr := match f.seen with | none => "null" | some s => s.json
  s!"\{\"name\":{jsonEscape f.name},\"parameters\":{jsonArr (f.parameters.map jsonEscape)},\"body\":{stmtsJson f.body},\"seen\":{seenStr}}"

def Program.json (p : Program) (source : String) (isSecret : Bool := false) : String :=
  let globalsStr := jsonArr (p.globals.map jsonEscape)
  let arraysStr := jsonArr (p.arrays.map fun (n, sz) => s!"[{jsonEscape n},{sz}]")
  let othersStr := jsonArr (p.others.map fun (n, s) => s!"[{jsonEscape n},{s.json}]")
  let funcsStr := jsonArr (p.functions.map Function.json)
  s!"\{\"source\":{jsonEscape source},\"secret\":{if isSecret then "true" else "false"},\"globals\":{globalsStr},\"arrays\":{arraysStr},\"others\":{othersStr},\"functions\":{funcsStr}}\n"

end Mini
