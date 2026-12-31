import Fast.Bytes
import Init.Data.CT

/-! ChaCha20 (RFC 8439): the block function directly on sixteen 32-bit state words (`Words`, 64 B),
returning an unboxed 16×`UInt32` `Keystream` (`16 == maxUnboxFields`), and laying the keystream over a
message eight bytes at a time with zero per-block heap allocations. Additions, rotations and exclusive-ors
only: nothing here depends on the key or the message but the values computed. -/

namespace Tls.ChaCha20

/-- The sixteen 32-bit ChaCha20 state words (64 B). -/
@[secret]
structure Words where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

/-- Declassified 64-byte ChaCha20 block output (16 × `UInt32` == `maxUnboxFields`, unboxed in registers/struct). -/
structure Keystream where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32

@[secret, inline] def rotl (x : UInt32) (n : @pub UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- A quarter round on four 32-bit words, handed on. -/
@[inline] def quarter {α : Type} (a b c d : UInt32) (k : UInt32 → UInt32 → UInt32 → UInt32 → α) : α :=
  let a := a + b
  let d := rotl (d ^^^ a) 16
  let c := c + d
  let b := rotl (b ^^^ c) 12
  let a := a + b
  let d := rotl (d ^^^ a) 8
  let c := c + d
  let b := rotl (b ^^^ c) 7
  k a b c d

@[inline] private def qround (a b c d : UInt32) (k : UInt32 → UInt32 → UInt32 → UInt32 → @* Words) : @* Words :=
  let a := a + b
  let d := rotl (d ^^^ a) 16
  let c := c + d
  let b := rotl (b ^^^ c) 12
  let a := a + b
  let d := rotl (d ^^^ a) 8
  let c := c + d
  let b := rotl (b ^^^ c) 7
  k a b c d

/-- One ChaCha20 double round (4 column + 4 diagonal quarter rounds) directly on 16 `UInt32` words. -/
@[secret, inline] def doubleRound (w : @* Words) : @* Words :=
  qround w.w0 w.w4 w.w8  w.w12 fun w0 w4 w8  w12 =>
  qround w.w1 w.w5 w.w9  w.w13 fun w1 w5 w9  w13 =>
  qround w.w2 w.w6 w.w10 w.w14 fun w2 w6 w10 w14 =>
  qround w.w3 w.w7 w.w11 w.w15 fun w3 w7 w11 w15 =>
  qround w0   w5   w10   w15   fun w0 w5 w10 w15 =>
  qround w1   w6   w11   w12   fun w1 w6 w11 w12 =>
  qround w2   w7   w8    w13   fun w2 w7 w8  w13 =>
  qround w3   w4   w9    w14   fun w3 w4 w9  w14 =>
    { w with w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 }

/-- Wordwise modular addition of `src` into unique `dst`. -/
@[secret, inline] def addWords (dst : @* Words) (src : @& Words) : @* Words :=
  { dst with
    w0 := dst.w0 + src.w0, w1 := dst.w1 + src.w1, w2 := dst.w2 + src.w2, w3 := dst.w3 + src.w3
    w4 := dst.w4 + src.w4, w5 := dst.w5 + src.w5, w6 := dst.w6 + src.w6, w7 := dst.w7 + src.w7
    w8 := dst.w8 + src.w8, w9 := dst.w9 + src.w9, w10 := dst.w10 + src.w10, w11 := dst.w11 + src.w11
    w12 := dst.w12 + src.w12, w13 := dst.w13 + src.w13, w14 := dst.w14 + src.w14, w15 := dst.w15 + src.w15 }

/-- Fixed 10 double rounds (20 rounds) in place on `@* Words` (16 live `UInt32`s, zero ARM64/x86-64 spills). -/
@[secret, inline] def blockWords (w : @* Words) : @* Words :=
  doubleRound (doubleRound (doubleRound (doubleRound (doubleRound
    (doubleRound (doubleRound (doubleRound (doubleRound (doubleRound w)))))))))

/-- A 32-bit word from four bytes of `b` at `off`, least significant first; zero if out of bounds. -/
@[inline] def word (b : @& ByteArray) (off : USize) : UInt32 :=
  Fast.load32LE b off

/-- The 64 bytes of stream for a block, returned as an unboxed 16×`UInt32` `Keystream` (`0` heap allocations).
`key` is 32 bytes and `nonce` 12. -/
@[inline] def block (key nonce : @& ByteArray) (counter : UInt32) : Keystream :=
  let k0 := word key 0
  let k1 := word key 4
  let k2 := word key 8
  let k3 := word key 12
  let k4 := word key 16
  let k5 := word key 20
  let k6 := word key 24
  let k7 := word key 28
  let n0 := word nonce 0
  let n1 := word nonce 4
  let n2 := word nonce 8
  let init : @* Words :=
    ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     k0, k1, k2, k3, k4, k5, k6, k7, counter, n0, n1, n2⟩
  let work : @* Words := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let w := addWords (blockWords (addWords work init)) init
  let w0  := declassify% "ChaCha20 keystream w0"  w.w0
  let w1  := declassify% "ChaCha20 keystream w1"  w.w1
  let w2  := declassify% "ChaCha20 keystream w2"  w.w2
  let w3  := declassify% "ChaCha20 keystream w3"  w.w3
  let w4  := declassify% "ChaCha20 keystream w4"  w.w4
  let w5  := declassify% "ChaCha20 keystream w5"  w.w5
  let w6  := declassify% "ChaCha20 keystream w6"  w.w6
  let w7  := declassify% "ChaCha20 keystream w7"  w.w7
  let w8  := declassify% "ChaCha20 keystream w8"  w.w8
  let w9  := declassify% "ChaCha20 keystream w9"  w.w9
  let w10 := declassify% "ChaCha20 keystream w10" w.w10
  let w11 := declassify% "ChaCha20 keystream w11" w.w11
  let w12 := declassify% "ChaCha20 keystream w12" w.w12
  let w13 := declassify% "ChaCha20 keystream w13" w.w13
  let w14 := declassify% "ChaCha20 keystream w14" w.w14
  let w15 := declassify% "ChaCha20 keystream w15" w.w15
  ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩

@[inline] private def pair64 (lo hi : UInt32) : UInt64 :=
  lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- Byte `i` (`0..63`) of a block's stream held as eight 64-bit limbs, least significant first. -/
@[inline] private def ksByte (p0 p1 p2 p3 p4 p5 p6 p7 : UInt64) (i : USize) : UInt8 :=
  let k := i >>> 3
  let limb :=
    if k < 4 then
      if k < 2 then (if k == 0 then p0 else p1) else (if k == 2 then p2 else p3)
    else
      if k < 6 then (if k == 4 then p4 else p5) else (if k == 6 then p6 else p7)
  (limb >>> ((i &&& 7).toUInt64 <<< 3)).toUInt8

private partial def streamLoop (p0 p1 p2 p3 p4 p5 p6 p7 : UInt64) (i limit : USize) (out : ByteArray) :
    ByteArray :=
  if i < limit then
    streamLoop p0 p1 p2 p3 p4 p5 p6 p7 (i + 1) limit (out.push (ksByte p0 p1 p2 p3 p4 p5 p6 p7 i))
  else
    out

/-- The first `n` bytes (up to 64) of a block's stream. -/
def stream (key nonce : @& ByteArray) (counter : UInt32) (n : Nat) : ByteArray :=
  let ks := block key nonce counter
  let limit : USize := if n ≤ 64 then n.toUSize else 64
  streamLoop (pair64 ks.w0 ks.w1) (pair64 ks.w2 ks.w3) (pair64 ks.w4 ks.w5) (pair64 ks.w6 ks.w7)
    (pair64 ks.w8 ks.w9) (pair64 ks.w10 ks.w11) (pair64 ks.w12 ks.w13) (pair64 ks.w14 ks.w15)
    0 limit (ByteArray.emptyWithCapacity limit.toNat)

@[inline] private def xorWord (d : ByteArray) (off : USize) (w : UInt64) : ByteArray :=
  Fast.store d off (Fast.load64LE d off ^^^ w)

/-- The end of the message, a byte at a time. -/
private partial def applyTail (p0 p1 p2 p3 p4 p5 p6 p7 : UInt64) (off i rem : USize) (data : ByteArray) :
    ByteArray :=
  if i < rem then
    let pos := off + i
    let b := (if h : pos.toNat < data.size then data.uget pos h else 0) ^^^ ksByte p0 p1 p2 p3 p4 p5 p6 p7 i
    applyTail p0 p1 p2 p3 p4 p5 p6 p7 off (i + 1) rem (Fast.store8 data pos b)
  else
    data

private partial def applyLoop (key nonce : @& ByteArray) (counter : UInt32) (off : USize) (data : ByteArray) :
    ByteArray :=
  let sz := data.usize
  if off ≥ sz then
    data
  else
    let ks := block key nonce counter
    let p0 := pair64 ks.w0 ks.w1
    let p1 := pair64 ks.w2 ks.w3
    let p2 := pair64 ks.w4 ks.w5
    let p3 := pair64 ks.w6 ks.w7
    let p4 := pair64 ks.w8 ks.w9
    let p5 := pair64 ks.w10 ks.w11
    let p6 := pair64 ks.w12 ks.w13
    let p7 := pair64 ks.w14 ks.w15
    let rem := sz - off
    if (64 : USize) ≤ rem then
      -- A whole block: eight words read, crossed with the stream, and written back where they were.
      let data := xorWord data off p0
      let data := xorWord data (off + 8) p1
      let data := xorWord data (off + 16) p2
      let data := xorWord data (off + 24) p3
      let data := xorWord data (off + 32) p4
      let data := xorWord data (off + 40) p5
      let data := xorWord data (off + 48) p6
      let data := xorWord data (off + 56) p7
      applyLoop key nonce (counter + 1) (off + 64) data
    else
      applyTail p0 p1 p2 p3 p4 p5 p6 p7 off 0 rem data

/-- `data` with the stream laid over it from block `counter` on: encryption and decryption alike. -/
def apply (key nonce : @& ByteArray) (counter : UInt32) (data : ByteArray) : ByteArray :=
  applyLoop key nonce counter 0 data

end Tls.ChaCha20
