/-! # Numbers in bytes, least significant first

What the card, its firmware and the firmware's files all use. A read past the end gives zero and a
write past the end does nothing, so nothing here can stop the machine; whoever reads bytes that came
from outside checks their length first and says what was wrong. -/

namespace Uniml.Gpu

/-- `n` bytes of nothing. -/
def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def get8 (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def get16 (b : ByteArray) (i : Nat) : UInt32 :=
  (get8 b i).toUInt32 ||| (get8 b (i + 1)).toUInt32 <<< 8

def get32 (b : ByteArray) (i : Nat) : UInt32 :=
  get16 b i ||| get16 b (i + 2) <<< 16

def get64 (b : ByteArray) (i : Nat) : UInt64 :=
  (get32 b i).toUInt64 ||| (get32 b (i + 4)).toUInt64 <<< 32

def set8 (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray := if i < b.size then b.set! i v else b

def set16 (b : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  set8 (set8 b i v.toUInt8) (i + 1) (v >>> 8).toUInt8

def set32 (b : ByteArray) (i : Nat) (v : UInt32) : ByteArray :=
  set16 (set16 b i v) (i + 2) (v >>> 16)

def set64 (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  set32 (set32 b i v.toUInt32) (i + 4) (v >>> 32).toUInt32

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
