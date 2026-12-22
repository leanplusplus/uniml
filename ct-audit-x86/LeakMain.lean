import LeakImpl
import LeakSpec

def main : IO UInt32 := do
  let a : SiloCtLeak.PlainFe := ⟨1, 2, 3, 4⟩
  let b : SiloCtLeak.PlainFe := ⟨1, 2, 3, 5⟩
  let r := SiloCtLeak.silo_ct_same_leak a b
  return if r == 0 then 0 else 1
