/-! # The rules of UTF-8

What makes bytes a character and a character bytes. `Mini/String.lean` knows where a string's bytes are and how
many there are; it hands the bytes in question here, as numbers, and is told what they mean.

Like the rest of `Runtime`, this is called before any module has been initialised, so it has no constant that
is built at start-up; `compiler.unboxScalars` lowers `read : ... → Option UInt32` and
`write : UInt32 → UInt32 × UInt8` to pure register structs with zero heap allocation, and `readWord` /
`writeWord` expose the single-`uint64_t` C ABI consumed by `Mini/String.lean`. -/

set_option compiler.extract_closed false

namespace Runtime.Utf8

/-- The six bits a continuation byte carries. -/
@[inline] def six (b : UInt8) : UInt32 := b.toUInt32 &&& 0x3F

@[inline] def continues (b : UInt8) : Bool := b &&& 0xC0 == 0x80

/-- How many bytes a well-formed character takes whose first four bytes are these, `available` of them
really there: one to four, or zero if what is there is not a well-formed character. No overlong forms, no
surrogates, nothing above U+10FFFF, nothing cut short. -/
@[export rt_utf8_strict]
def strict (b0 b1 b2 b3 : UInt8) (available : USize) : UInt8 :=
  if b0 < 0x80 then 1
  else if b0 &&& 0xE0 == 0xC0 then
    let value := ((b0.toUInt32 &&& 0x1F) <<< 6) ||| six b1
    if available > 1 && continues b1 && value ≥ 0x80 then 2 else 0
  else if b0 &&& 0xF0 == 0xE0 then
    let value := ((b0.toUInt32 &&& 0x0F) <<< 12) ||| (six b1 <<< 6) ||| six b2
    if available > 2 && continues b1 && continues b2 && value ≥ 0x800 && !(value ≥ 0xD800 && value ≤ 0xDFFF)
    then 3 else 0
  else if b0 &&& 0xF8 == 0xF0 then
    let value := ((b0.toUInt32 &&& 0x07) <<< 18) ||| (six b1 <<< 12) ||| (six b2 <<< 6) ||| six b3
    if available > 3 && continues b1 && continues b2 && continues b3 && value ≥ 0x10000 && value ≤ 0x10FFFF
    then 4 else 0
  else 0

/-- `String.get`'s reading of the bytes at a position, `available` of them really there: `some c` if Lean
says a character starts there, or `none` if not. The rules are Lean's, case for case: it does not look at
whether the later bytes are continuation bytes. Unboxed by `compiler.unboxScalars` (`0` allocations). -/
def read (b0 b1 b2 b3 : UInt8) (available : USize) : Option UInt32 :=
  let two := ((b0.toUInt32 &&& 0x1F) <<< 6) ||| six b1
  let three := ((b0.toUInt32 &&& 0x0F) <<< 12) ||| (six b1 <<< 6) ||| six b2
  let four := ((b0.toUInt32 &&& 0x07) <<< 18) ||| (six b1 <<< 12) ||| (six b2 <<< 6) ||| six b3
  if b0 &&& 0x80 == 0 then some b0.toUInt32
  else if b0 &&& 0xE0 == 0xC0 && available > 1 && two ≥ 0x80 then some two
  else if b0 &&& 0xF0 == 0xE0 && available > 2 && three ≥ 0x800 && (three < 0xD800 || three > 0xDFFF) then some three
  else if b0 &&& 0xF8 == 0xF0 && available > 3 && four ≥ 0x10000 && four ≤ 0x10FFFF then some four
  else none

/-- C word ABI entry point for `Mini/String.lean`: the character with bit 32 set, or zero if none. -/
@[export rt_utf8_read]
def readWord (b0 b1 b2 b3 : UInt8) (available : USize) : UInt64 :=
  match read b0 b1 b2 b3 available with
  | some c => c.toUInt64 ||| 0x100000000
  | none => 0

/-- The UTF-8 encoding of a character: its bytes packed little-endian in a `UInt32` (first byte lowest)
and its byte width (`1..4`). Unboxed by `compiler.unboxScalars` (`0` allocations). -/
def write (c : UInt32) : UInt32 × UInt8 :=
  let lead (mark : UInt32) (shift : UInt32) : UInt32 := (mark ||| (c >>> shift)) &&& 0xFF
  let tail (shift : UInt32) : UInt32 := (0x80 : UInt32) ||| ((c >>> shift) &&& 0x3F)
  if c < 0x80 then (c, 1)
  else if c < 0x800 then (lead 0xC0 6 ||| (tail 0 <<< 8), 2)
  else if c < 0x10000 then (lead 0xE0 12 ||| (tail 6 <<< 8) ||| (tail 0 <<< 16), 3)
  else (lead 0xF0 18 ||| (tail 12 <<< 8) ||| (tail 6 <<< 16) ||| (tail 0 <<< 24), 4)

/-- C word ABI entry point for `Mini/String.lean`: packed bytes in bits 0..31 and width in bits 32..39. -/
@[export rt_utf8_write]
def writeWord (c : UInt32) : UInt64 :=
  let (bytes, width) := write c
  bytes.toUInt64 ||| (width.toUInt64 <<< 32)

/-- How many bytes the character led by this byte claims. `String.next` steps by this, counting up to four
(`most` is 4); counting characters in bytes Lean already trusts goes up to six, as Lean's runtime does. A
byte that leads nothing claims one. -/
@[export rt_utf8_claims]
def claims (c : UInt8) (most : UInt8) : UInt8 :=
  if c &&& 0x80 == 0 then 1
  else if c &&& 0xE0 == 0xC0 then 2
  else if c &&& 0xF0 == 0xE0 then 3
  else if c &&& 0xF8 == 0xF0 then 4
  else if most > 4 && c &&& 0xFC == 0xF8 then 5
  else if most > 4 && c &&& 0xFE == 0xFC then 6
  else 1

end Runtime.Utf8
