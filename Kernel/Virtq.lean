import Init.Data.MutByteSlice

/-! # A virtqueue's memory, as bytes

A virtio device and its driver pass buffers through a queue made of three tables in shared memory: the
descriptors (which buffers there are), the available ring (which ones the driver has offered) and the used
ring (which ones the device has finished with, and how many bytes it wrote). This file is where each field
of those tables lives and how it is spelt, both as pure functions and in-place over `MutByteSlice`.
`Kernel/Virtio.lean`, `Kernel/Net/VirtioNet.lean`, and `Uniml/VirtioBlk.lean` do the reading and writing.

The layout is virtio's split virtqueue, little-endian throughout. -/

namespace Kernel.Virtq

/-- `value` as `width` little-endian bytes (zero `List` allocation). -/
def le (value width : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity width
  let mut i : Nat := 0
  while i < width do
    out := out.push (value >>> (8 * i)).toUInt8
    i := i + 1
  return out

/-- The `width` little-endian bytes at `offset`, or 0 if `b` is too short to hold them. -/
def readLE (b : @& ByteArray) (offset width : Nat) : Nat := Id.run do
  if offset + width > b.size then return 0
  let mut acc : Nat := 0
  let mut i : Nat := 0
  while i < width do
    acc := acc ||| (b[offset + i]!.toNat <<< (8 * i))
    i := i + 1
  return acc

/-- Descriptor flags: another descriptor follows in the chain; the device may write to this buffer. -/
def flagNext : Nat := 1
def flagWrite : Nat := 2

/-- Writes one 16-byte split-virtqueue descriptor in place into `s` at byte offset `off`. -/
@[inline] def writeDescriptor (s : @& MutByteSlice) (off : UInt32)
    (address : UInt64) (length : UInt32) (flags next : UInt16) : BaseIO Unit := do
  s.setU64LE off address
  s.setU32LE (off + 8) length
  s.setU16LE (off + 12) flags
  s.setU16LE (off + 14) next

/-- One descriptor as a 16-byte `ByteArray`: address (8 B), length (4 B), flags (2 B), next (2 B). -/
def descriptor (address : UInt64) (length : Nat) (flags next : Nat) : ByteArray :=
  let l := length.toUInt32
  let f := flags.toUInt16
  let n := next.toUInt16
  ((((((((((((((((ByteArray.emptyWithCapacity 16)
    |>.push address.toUInt8)
    |>.push (address >>> 8).toUInt8)
    |>.push (address >>> 16).toUInt8)
    |>.push (address >>> 24).toUInt8)
    |>.push (address >>> 32).toUInt8)
    |>.push (address >>> 40).toUInt8)
    |>.push (address >>> 48).toUInt8)
    |>.push (address >>> 56).toUInt8)
    |>.push l.toUInt8)
    |>.push (l >>> 8).toUInt8)
    |>.push (l >>> 16).toUInt8)
    |>.push (l >>> 24).toUInt8)
    |>.push f.toUInt8)
    |>.push (f >>> 8).toUInt8)
    |>.push n.toUInt8)
    |>.push (n >>> 8).toUInt8

def descriptorSize : Nat := 16

/-- Where the three tables of a queue of `size` entries go in one block of memory, and how large it is.
The used ring starts on a 4-byte boundary. -/
structure Layout where
  size : Nat
  descriptors : Nat
  available : Nat
  used : Nat
  bytes : Nat
  deriving Repr, Inhabited

def Layout.of (size : Nat) : Layout :=
  let available := descriptorSize * size
  let used := (available + 6 + 2 * size + 3) / 4 * 4
  { size, descriptors := 0, available, used, bytes := used + 6 + 8 * size }

/-- In the available ring: the index the driver will write next (free-running, 16 bits), and its slots. -/
def Layout.availableIndex (l : Layout) : Nat := l.available + 2
def Layout.availableSlot (l : Layout) (i : Nat) : Nat := l.available + 4 + 2 * (i % l.size)

/-- In the used ring: the index the device will write next, and its slots (descriptor id, bytes written). -/
def Layout.usedIndex (l : Layout) : Nat := l.used + 2
def Layout.usedSlot (l : Layout) (i : Nat) : Nat := l.used + 4 + 8 * (i % l.size)

end Kernel.Virtq
