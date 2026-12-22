/-
A program for the card's compute engine, as it is kept in the image.

These are not written in Lean and not compiled by anything in this repository. They are compiled on
a build machine by Mesa's compiler for NVIDIA cards (`abi := .nak`) or offline with `nvcc -arch=sm_90a
-cubin` (`abi := .cuda paramOffset`), and what it encodes is kept here as numbers, so the image's
measurement covers them. `Uniml/Gpu/Programs.lean` is the list.
-/

namespace Uniml.Gpu

/-- Constant-buffer ABI expected by a compiled compute program. -/
inductive Abi where
  /-- Mesa NAK / NVK ABI: `c[0x0]` is zeroed launch constants, `c[0x1]` is `(addr, size)` descriptors. -/
  | nak
  /-- CUDA `sm_90a` ABI: `c[0x0]` carries `blockDim`/`gridDim` at `0x00..0x17` and contiguous 64-bit
  pointer arguments starting at `paramOffset` (e.g. `0x210` on CUDA 13). Optional `.nv.constant2`
  lives in `c[0x2]`. -/
  | cuda (paramOffset : Nat := 0x210)
  deriving Inhabited, BEq

structure Program where
  /-- The encoded instructions, four words each. -/
  words : Array UInt32
  /-- How many registers a thread of it uses. -/
  registers : Nat
  /-- Threads to a group (X, Y, Z). -/
  group : Nat
  groupY : Nat := 1
  groupZ : Nat := 1
  /-- How many of the card's branch/sync barriers it uses. A job that says too few goes wrong
  without a fault. -/
  barriers : Nat := 0
  /-- CTA shared memory in bytes (including any compiler-reserved header reported by `.nv.shared.*`). -/
  sharedBytes : Nat := 0
  /-- Constant-buffer layout (`nak` by default for full backwards compatibility). -/
  abi : Abi := .nak
  /-- Optional constant bank 2 (`.nv.constant2.*`) contents for CUDA kernels. -/
  const2 : Array UInt32 := #[]
  deriving Inhabited

end Uniml.Gpu
