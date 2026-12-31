namespace Kernel.Net.Internet

structure Config where
  mac : ByteArray
  ipv4 : ByteArray := ⟨#[10, 0, 2, 15]⟩
  ipv6 : ByteArray := ⟨#[0xfe, 0xc0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x15]⟩

/-- The peer's IP and the next hop that delivered its packet. For a routed peer the latter is the router. -/
structure Peer where
  mac : ByteArray
  ip : ByteArray
  deriving BEq, Inhabited

/-- Shared big-endian wire integer helpers across `Internet`, `Fragment`, `Dns`, and `Tcp`. -/
@[inline] def be16 (n : Nat) : ByteArray :=
  ByteArray.emptyWithCapacity 2 |>.push (n >>> 8).toUInt8 |>.push n.toUInt8

@[inline] def read16BE (b : @& ByteArray) (i : Nat) : UInt16 :=
  if h : i + 1 < b.size then (b[i].toUInt16 <<< 8) ||| b[i + 1].toUInt16 else 0

@[inline] def read32BE (b : @& ByteArray) (i : Nat) : UInt32 :=
  ((read16BE b i).toUInt32 <<< 16) ||| (read16BE b (i + 2)).toUInt32

@[inline] def get16 (b : @& ByteArray) (i : Nat) : Nat :=
  (read16BE b i).toNat

@[inline] def put16 (b : ByteArray) (i n : Nat) : ByteArray :=
  (b.set! i (n >>> 8).toUInt8).set! (i + 1) n.toUInt8

@[inline] def push16BE (b : ByteArray) (v : UInt16) : ByteArray :=
  b.push (v >>> 8).toUInt8 |>.push v.toUInt8

@[inline] def push32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  push16BE (push16BE b (v >>> 16).toUInt16) v.toUInt16

end Kernel.Net.Internet
