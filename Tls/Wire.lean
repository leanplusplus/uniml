import Fast.Bytes
import Init.Data.ByteSpan

/-! Reading and writing what goes on a wire: numbers of a fixed width most significant byte first, runs of
bytes with their length before them, and a zero-copy `ByteSpan` cursor over a borrowed `ByteArray` that
advances as fields are read without allocating sub-arrays. A read that would run past the end gives nothing. -/

namespace Tls

/-- A name with its capital letters made small. -/
def lower (name : @& ByteArray) : ByteArray :=
  ByteArray.mk (name.data.map fun c => if c ≥ 0x41 && c ≤ 0x5a then c + 0x20 else c)

def u16 (n : Nat) : ByteArray := ByteArray.mk #[(n >>> 8).toUInt8, n.toUInt8]
def u24 (n : Nat) : ByteArray := ByteArray.mk #[(n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

/-- `b` with its length before it, in one, two or three bytes. -/
def framed8 (b : ByteArray) : ByteArray := ByteArray.mk #[b.size.toUInt8] ++ b
def framed16 (b : ByteArray) : ByteArray := u16 b.size ++ b
def framed24 (b : ByteArray) : ByteArray := u24 b.size ++ b

/-- A zero-copy view `[off, off + len)` into a borrowed `ByteArray`. -/
abbrev Cursor := ByteSpan

namespace Cursor

@[inline] def of (b : @& ByteArray) : Cursor := ByteSpan.whole b

/-- Whether everything in this view has been read. -/
@[inline] def done (c : @& Cursor) : Bool := c.isEmpty

/-- Splits off the next `n` bytes as a zero-copy `ByteSpan`, unboxed with zero heap allocation. -/
@[inline] def take (c : @& Cursor) (n : USize) : Option (ByteSpan × Cursor) :=
  c.take? n

private partial def readBELoop (b : @& ByteArray) (c : @& Cursor) (i width acc : USize) : USize :=
  if i < width then
    readBELoop b c (i + 1) width ((acc <<< 8) ||| (ByteSpan.getU8 b c i).toUSize)
  else
    acc

/-- A big-endian number of `width` bytes read directly from `b` with zero `ByteArray` allocation. -/
def number (b : @& ByteArray) (c : @& Cursor) (width : USize) : Option (USize × Cursor) :=
  if width ≤ c.len then
    let newOff := c.off + width
    if newOff < c.off then
      none
    else
      let acc := readBELoop b c 0 width 0
      some (acc, { off := newOff, len := c.len - width })
  else
    none

/-- A length-prefixed run of bytes (`width`-byte big-endian length) as a zero-copy `ByteSpan`. -/
def framed (b : @& ByteArray) (c : @& Cursor) (width : USize) : Option (ByteSpan × Cursor) :=
  if width ≤ c.len then
    let afterLen := c.off + width
    if afterLen < c.off then
      none
    else
      let rem := c.len - width
      let n := readBELoop b c 0 width 0
      if n ≤ rem then
        let newOff := afterLen + n
        if newOff < afterLen then
          none
        else
          some ({ off := afterLen, len := n }, { off := newOff, len := rem - n })
      else
        none
  else
    none

end Cursor
end Tls
