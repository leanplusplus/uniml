import Mini.Print
import Mini.Alloc
import Mini.Free
import Mini.Number
import Mini.Array
import Mini.Small
import Mini.Hash
import Mini.String
import Mini.Map
import Mini.Secret
import Mini.Shims

/-! Prints the C or JSON that the programs in `Mini/` stand for: `mini-print [--json] alloc | free | number | array | small | hash | string | secret | map | shims`. -/

private def lookupProgram (name : String) : Option (Mini.Program × String × Bool) :=
  match name with
  | "alloc"  => some (Mini.Alloc.program,  "Mini/Alloc.lean",  false)
  | "free"   => some (Mini.Free.program,   "Mini/Free.lean",   false)
  | "number" => some (Mini.Number.program, "Mini/Number.lean", false)
  | "array"  => some (Mini.Array.program,  "Mini/Array.lean",  false)
  | "small"  => some (Mini.Small.program,  "Mini/Small.lean",  false)
  | "hash"   => some (Mini.Hash.program,   "Mini/Hash.lean",   false)
  | "string" => some (Mini.Str.program,    "Mini/String.lean", false)
  | "secret" => some (Mini.Secret.program, "Mini/Secret.lean", true)
  | "map"    => some (Mini.Map.program,    "Mini/Map.lean",    false)
  | "shims"  => some (Mini.Shims.program,  "Mini/Shims.lean",  false)
  | _ => none

def main (arguments : List String) : IO UInt32 := do
  let (asJson, part?) := match arguments with
    | ["--json", p] | [p, "--json"] => (true, some p)
    | [p] => (false, some p)
    | _ => (false, none)
  match part?.bind lookupProgram with
  | some (prog, src, isSecret) =>
    if asJson then
      IO.print (prog.json src isSecret)
    else
      IO.print (prog.c src)
    return 0
  | none =>
    IO.eprintln "usage: mini-print [--json] alloc | free | number | array | small | hash | string | secret | map | shims"
    return 2
