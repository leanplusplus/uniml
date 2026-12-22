import Fast.Bytes
import Init.Data.CT

/-! ChaCha20 (RFC 8439): the block function on sixteen 32-bit words in variables, and the stream it makes
laid over a message eight bytes at a time. Additions, rotations and exclusive-ors only: nothing here
depends on the key or the message but the values computed. -/

namespace Tls.ChaCha20

@[secret, inline] private def lo32 (p : UInt64) : UInt32 := p.toUInt32
@[secret, inline] private def hi32 (p : UInt64) : UInt32 := (p >>> 32).toUInt32
@[secret, inline] private def pack32 (lo hi : UInt32) : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)

/-- The sixteen 32-bit ChaCha20 words packed into eight 64-bit limbs (64 B) so all 16 words fit in scalar GPRs. -/
@[secret]
structure Words where
  p01 : UInt64
  p23 : UInt64
  p45 : UInt64
  p67 : UInt64
  p89 : UInt64
  p1011 : UInt64
  p1213 : UInt64
  p1415 : UInt64

@[secret, inline] def rotl (x : UInt32) (n : @pub UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- A quarter round, on four of the words, handed on. -/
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

@[secret] private partial def doubleRoundLoop (step : @pub UInt64) (w : @* Words) : @* Words :=
  if step < 8 then
    let w :=
      if step < 1 then
        qround (lo32 w.p01) (lo32 w.p45) (lo32 w.p89) (lo32 w.p1213) fun a b c d =>
          { w with
            p01 := pack32 a (hi32 w.p01), p45 := pack32 b (hi32 w.p45)
            p89 := pack32 c (hi32 w.p89), p1213 := pack32 d (hi32 w.p1213) }
      else if step < 2 then
        qround (hi32 w.p01) (hi32 w.p45) (hi32 w.p89) (hi32 w.p1213) fun a b c d =>
          { w with
            p01 := pack32 (lo32 w.p01) a, p45 := pack32 (lo32 w.p45) b
            p89 := pack32 (lo32 w.p89) c, p1213 := pack32 (lo32 w.p1213) d }
      else if step < 3 then
        qround (lo32 w.p23) (lo32 w.p67) (lo32 w.p1011) (lo32 w.p1415) fun a b c d =>
          { w with
            p23 := pack32 a (hi32 w.p23), p67 := pack32 b (hi32 w.p67)
            p1011 := pack32 c (hi32 w.p1011), p1415 := pack32 d (hi32 w.p1415) }
      else if step < 4 then
        qround (hi32 w.p23) (hi32 w.p67) (hi32 w.p1011) (hi32 w.p1415) fun a b c d =>
          { w with
            p23 := pack32 (lo32 w.p23) a, p67 := pack32 (lo32 w.p67) b
            p1011 := pack32 (lo32 w.p1011) c, p1415 := pack32 (lo32 w.p1415) d }
      else if step < 5 then
        qround (lo32 w.p01) (hi32 w.p45) (lo32 w.p1011) (hi32 w.p1415) fun a b c d =>
          { w with
            p01 := pack32 a (hi32 w.p01), p45 := pack32 (lo32 w.p45) b
            p1011 := pack32 c (hi32 w.p1011), p1415 := pack32 (lo32 w.p1415) d }
      else if step < 6 then
        qround (hi32 w.p01) (lo32 w.p67) (hi32 w.p1011) (lo32 w.p1213) fun a b c d =>
          { w with
            p01 := pack32 (lo32 w.p01) a, p67 := pack32 b (hi32 w.p67)
            p1011 := pack32 (lo32 w.p1011) c, p1213 := pack32 d (hi32 w.p1213) }
      else if step < 7 then
        qround (lo32 w.p23) (hi32 w.p67) (lo32 w.p89) (hi32 w.p1213) fun a b c d =>
          { w with
            p23 := pack32 a (hi32 w.p23), p67 := pack32 (lo32 w.p67) b
            p89 := pack32 c (hi32 w.p89), p1213 := pack32 (lo32 w.p1213) d }
      else
        qround (hi32 w.p23) (lo32 w.p45) (hi32 w.p89) (lo32 w.p1415) fun a b c d =>
          { w with
            p23 := pack32 (lo32 w.p23) a, p45 := pack32 b (hi32 w.p45)
            p89 := pack32 (lo32 w.p89) c, p1415 := pack32 d (hi32 w.p1415) }
    doubleRoundLoop (step + 1) w
  else
    w

/-- One ChaCha20 double round (column then diagonal quarter rounds), packed in 8 `UInt64` limbs. -/
@[secret, noinline] def doubleRound (w : @* Words) : @* Words :=
  doubleRoundLoop 0 w

@[secret, inline] private def addPair32 (a b : UInt64) : UInt64 :=
  pack32 (lo32 a + lo32 b) (hi32 a + hi32 b)

@[secret] private partial def addPairsLoop (i : @pub UInt64) (dst : @* Words) (src : @& Words) : @* Words :=
  if i < 8 then
    let dst :=
      if i < 1 then { dst with p01 := addPair32 dst.p01 src.p01 }
      else if i < 2 then { dst with p23 := addPair32 dst.p23 src.p23 }
      else if i < 3 then { dst with p45 := addPair32 dst.p45 src.p45 }
      else if i < 4 then { dst with p67 := addPair32 dst.p67 src.p67 }
      else if i < 5 then { dst with p89 := addPair32 dst.p89 src.p89 }
      else if i < 6 then { dst with p1011 := addPair32 dst.p1011 src.p1011 }
      else if i < 7 then { dst with p1213 := addPair32 dst.p1213 src.p1213 }
      else { dst with p1415 := addPair32 dst.p1415 src.p1415 }
    addPairsLoop (i + 1) dst src
  else
    dst

/-- Fixed 10 double rounds (20 rounds) + feed-forward as a `@[secret]` scalar kernel. -/
@[secret] def blockWords (init : @& Words) : @* Words :=
  let w : @* Words := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let w := addPairsLoop 0 w init
  let w := doubleRound (doubleRound (doubleRound (doubleRound (doubleRound
            (doubleRound (doubleRound (doubleRound (doubleRound (doubleRound w)))))))))
  addPairsLoop 0 w init

/-- Ten double rounds: down the columns, then down the diagonals. -/
def rounds : Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 →
    UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → @* Words
  | 0, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 =>
    ⟨pack32 x0 x1, pack32 x2 x3, pack32 x4 x5, pack32 x6 x7,
     pack32 x8 x9, pack32 x10 x11, pack32 x12 x13, pack32 x14 x15⟩
  | left + 1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15 =>
    quarter x0 x4 x8 x12 fun x0 x4 x8 x12 =>
    quarter x1 x5 x9 x13 fun x1 x5 x9 x13 =>
    quarter x2 x6 x10 x14 fun x2 x6 x10 x14 =>
    quarter x3 x7 x11 x15 fun x3 x7 x11 x15 =>
    quarter x0 x5 x10 x15 fun x0 x5 x10 x15 =>
    quarter x1 x6 x11 x12 fun x1 x6 x11 x12 =>
    quarter x2 x7 x8 x13 fun x2 x7 x8 x13 =>
    quarter x3 x4 x9 x14 fun x3 x4 x9 x14 =>
    rounds left x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15

/-- A 32-bit word from four bytes of `b` at `i`, least significant first; nothing for bytes not there. -/
@[inline] def word (b : @& ByteArray) (i : Nat) : UInt32 :=
  (Fast.byte b i).toUInt32 ||| ((Fast.byte b (i + 1)).toUInt32 <<< 8) ||| ((Fast.byte b (i + 2)).toUInt32 <<< 16) |||
    ((Fast.byte b (i + 3)).toUInt32 <<< 24)

/-- The 64 bytes of stream for a block, as eight 64-bit words to lay over eight bytes each. `key` is 32
bytes and `nonce` 12. -/
def block (key nonce : @& ByteArray) (counter : UInt32) : Array UInt64 :=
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
    ⟨pack32 0x61707865 0x3320646e, pack32 0x79622d32 0x6b206574,
     pack32 k0 k1, pack32 k2 k3, pack32 k4 k5, pack32 k6 k7,
     pack32 counter n0, pack32 n1 n2⟩
  let w := blockWords init
  #[declassify% "ChaCha20 keystream word 0" w.p01,
    declassify% "ChaCha20 keystream word 1" w.p23,
    declassify% "ChaCha20 keystream word 2" w.p45,
    declassify% "ChaCha20 keystream word 3" w.p67,
    declassify% "ChaCha20 keystream word 4" w.p89,
    declassify% "ChaCha20 keystream word 5" w.p1011,
    declassify% "ChaCha20 keystream word 6" w.p1213,
    declassify% "ChaCha20 keystream word 7" w.p1415]

/-- The first `n` bytes of a block's stream. -/
def stream (key nonce : @& ByteArray) (counter : UInt32) (n : Nat) : ByteArray :=
  let words := block key nonce counter
  (ByteArray.mk ((List.range n).map fun i => ((words.getD (i / 8) 0) >>> (8 * (i % 8)).toUInt64).toUInt8).toArray)

/-- `data` with the stream laid over it from block `counter` on: encryption and decryption alike. -/
def apply (key nonce : @& ByteArray) (counter : UInt32) (data : ByteArray) : ByteArray :=
  go key nonce (data.size / 64 + 1) counter 0 data
where
  go (key nonce : @& ByteArray) : Nat → UInt32 → USize → ByteArray → ByteArray
    | 0, _, _, data => data
    | left + 1, counter, off, data =>
      if off.toNat ≥ data.size then data
      else
        let words := block key nonce counter
        if off.toNat + 63 < data.size then
          -- A whole block: eight words read, crossed with the stream, and written back where they were.
          let data := (List.range 8).foldl (fun data j =>
            let at_ := off + USize.ofNat (8 * j)
            if h8 : at_.toNat + 7 < data.size then Fast.store data at_ (Fast.load data at_ h8 ^^^ words.getD j 0) else data) data
          go key nonce left (counter + 1) (off + 64) data
        else
          -- The end of the message, a byte at a time.
          (List.range (data.size - off.toNat)).foldl (fun data i =>
            data.set! (off.toNat + i) (Fast.byte data (off.toNat + i) ^^^ ((words.getD (i / 8) 0) >>> (8 * (i % 8)).toUInt64).toUInt8)) data

end Tls.ChaCha20
