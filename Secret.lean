import Init.Data.CT

/-! # Comparing and choosing in time that does not depend on secrets

For code that holds a secret:
- `Secret.equal` compares byte arrays without stopping at the first difference (`Mini/Secret.lean`).
- `Secret.select` preserves the legacy `Bool` interface backed by `silo_secret_select`.
- `Secret.selectBit`, `Secret.selectMask`, and `Secret.ctEq4` are native `@[secret]` functions using
  `CT.barrier64` / `CT.mask64` / `CT.select64` / `CT.isZero64`, checked by the compiler and
  post-link x86-64 ELF64 `lean-bincheck sail-audit`. -/

namespace Secret

@[extern "silo_secret_equal"]
private opaque equalBytes (a b : @& ByteArray) (size : USize) : Bool

/-- Whether `a` and `b` are equal, in time that depends only on their lengths. -/
def equal (a b : ByteArray) : Bool :=
  a.size == b.size && equalBytes a b a.size.toUSize

/-- `x` if `c`, otherwise `y`, without a branch on `c` (legacy `Bool` wrapper). -/
@[extern "silo_secret_select"]
opaque select (c : Bool) (x y : UInt64) : UInt64

/-- `x` if `bit != 0`, otherwise `y`, without a branch. -/
@[secret, inline]
def selectBit (bit x y : UInt64) : UInt64 :=
  CT.select64 (CT.mask64 bit) x y

/-- `x` if `mask = 0xffff_ffff_ffff_ffff`, otherwise `y` when `mask = 0`, without a branch. -/
@[secret, inline]
def selectMask (mask x y : UInt64) : UInt64 :=
  CT.select64 mask x y

/-- Constant-time equality on four 64-bit words (32 bytes); returns `1` if equal, `0` otherwise. -/
@[secret]
def ctEq4 (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : UInt64 :=
  CT.isZero64 ((a0 ^^^ b0) ||| (a1 ^^^ b1) ||| (a2 ^^^ b2) ||| (a3 ^^^ b3))

end Secret
