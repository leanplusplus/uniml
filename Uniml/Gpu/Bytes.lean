import Fast.Bytes

/-! # Numbers in bytes, least significant first

What the card, its firmware and the firmware's files all use. A read past the end gives zero and a
write past the end does nothing, so nothing here can stop the machine; whoever reads bytes that came
from outside checks their length first and says what was wrong.

Delegates multi-byte reads and writes directly to `Fast`'s single-bounds-check `uget`/`uset` helpers
so `set64`/`set32`/`set16` mutate exclusively-owned `ByteArray`s in place with one check instead of
chained `set!` calls. -/

namespace Uniml.Gpu

/-- `n` bytes of nothing. -/
def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

@[inline] def get8 (b : @& ByteArray) (i : Nat) : UInt8 := Fast.byte b i

@[inline] def get16 (b : @& ByteArray) (i : Nat) : UInt32 :=
  (Fast.load16LE b i.toUSize).toUInt32

@[inline] def get32 (b : @& ByteArray) (i : Nat) : UInt32 :=
  Fast.load32LE b i.toUSize

@[inline] def get64 (b : @& ByteArray) (i : Nat) : UInt64 :=
  Fast.load64LE b i.toUSize

@[inline] def set8 (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  Fast.store8 b i.toUSize v

@[inline] def set16 (b : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  Fast.store16LE b i.toUSize v.toUInt16

@[inline] def set32 (b : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  Fast.store32LE b i.toUSize v

@[inline] def set64 (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  Fast.store b i.toUSize v

def push32 (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def push64 (b : ByteArray) (v : UInt64) : ByteArray := push32 (push32 b v.toUInt32) (v >>> 32).toUInt32

/-- `n` rounded up to a multiple of `to`, a power of two. -/
def roundUp (n to : Nat) : Nat := (n + to - 1) / to * to

/-- A number in sixteens, `digits` wide at least. -/
def hex (n : Nat) (digits : Nat := 8) : String :=
  let shown := Nat.toDigits 16 n
  String.ofList (List.replicate (digits - shown.length) '0' ++ shown)

end Uniml.Gpu
