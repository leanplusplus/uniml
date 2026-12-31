import Fast.Bytes
import Init.Data.CT

/-! Poly1305 (RFC 8439): a message authenticated under a one-time key, as arithmetic modulo 2^130 - 5 on
five 26-bit limbs in machine words. No branch and no index depends on the key or the message, only how
many blocks there are; the last reduction chooses between two candidates with a mask. -/

namespace Tls.Poly1305

/-- The accumulator: five limbs of 26 bits. -/
@[secret]
structure Acc where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64

def mask : UInt64 := 0x3ffffff

/-- Sixteen bytes of `b` at `off`, least significant first, as two words; bytes not there are nothing. -/
@[inline] def twoWords (b : @& ByteArray) (off : Nat) : UInt64 × UInt64 :=
  let word (i : Nat) : UInt64 := (List.range 8).foldl (fun n j => n ||| ((Fast.byte b (i + j)).toUInt64 <<< (8 * j).toUInt64)) 0
  (word off, word (off + 8))

@[secret, noinline] private def carryAcc (d : @* Acc) : @* Acc :=
  let d0 := d.h0
  let d1 := d.h1 + (d0 >>> 26)
  let d2 := d.h2 + (d1 >>> 26)
  let d3 := d.h3 + (d2 >>> 26)
  let d4 := d.h4 + (d3 >>> 26)
  let h0 := (d0 &&& mask) + (d4 >>> 26) * 5
  let h1 := (d1 &&& mask) + (h0 >>> 26)
  { d with h0 := h0 &&& mask, h1 := h1, h2 := d2 &&& mask, h3 := d3 &&& mask, h4 := d4 &&& mask }

@[secret] private partial def polyRowLoop (k : @pub UInt64) (out : @* Acc) (h r : @& Acc) : @* Acc :=
  if k < 5 then
    let out :=
      if k < 1 then
        { out with h0 := h.h0 * r.h0 + h.h1 * (r.h4 * 5) + h.h2 * (r.h3 * 5) + h.h3 * (r.h2 * 5) + h.h4 * (r.h1 * 5) }
      else if k < 2 then
        { out with h1 := h.h0 * r.h1 + h.h1 * r.h0 + h.h2 * (r.h4 * 5) + h.h3 * (r.h3 * 5) + h.h4 * (r.h2 * 5) }
      else if k < 3 then
        { out with h2 := h.h0 * r.h2 + h.h1 * r.h1 + h.h2 * r.h0 + h.h3 * (r.h4 * 5) + h.h4 * (r.h3 * 5) }
      else if k < 4 then
        { out with h3 := h.h0 * r.h3 + h.h1 * r.h2 + h.h2 * r.h1 + h.h3 * r.h0 + h.h4 * (r.h4 * 5) }
      else
        { out with h4 := h.h0 * r.h4 + h.h1 * r.h3 + h.h2 * r.h2 + h.h3 * r.h1 + h.h4 * r.h0 }
    polyRowLoop (k + 1) out h r
  else
    out

/-- One block taken in: the accumulator plus the block (with `high`, the bit above its sixteen bytes),
times `r`, reduced. Single public loop (`k = 0..4`) + `carryAcc` stays spill-free under `-O2` and `-O3`. -/
@[secret, inline] def step (a : @* Acc) (t0 t1 high : UInt64) (r : @& Acc) : @* Acc :=
  let h : @* Acc :=
    { a with
      h0 := a.h0 + (t0 &&& mask)
      h1 := a.h1 + ((t0 >>> 26) &&& mask)
      h2 := a.h2 + (((t0 >>> 52) ||| (t1 <<< 12)) &&& mask)
      h3 := a.h3 + ((t1 >>> 14) &&& mask)
      h4 := a.h4 + ((t1 >>> 40) ||| high) }
  let d : @* Acc := ⟨0, 0, 0, 0, 0⟩
  carryAcc (polyRowLoop 0 d h r)

/-- The whole blocks of `message` from `off`, `left` of them. -/
def blocks (message : @& ByteArray) (r : @& Acc) : Nat → Nat → @* Acc → @* Acc
  | 0, _, a => a
  | left + 1, off, a =>
    let (t0, t1) := twoWords message off
    blocks message r left (off + 16) (step a t0 t1 0x1000000 r)

/-- Carried all the way, then the accumulator less the modulus if that is not negative (branchless `@[secret]`). -/
@[secret] def finalize (a : @* Acc) : @* Acc :=
  let h2 := a.h2 + (a.h1 >>> 26)
  let h1 := a.h1 &&& mask
  let h3 := a.h3 + (h2 >>> 26)
  let h2 := h2 &&& mask
  let h4 := a.h4 + (h3 >>> 26)
  let h3 := h3 &&& mask
  let h0 := a.h0 + (h4 >>> 26) * 5
  let h4 := h4 &&& mask
  let h1 := h1 + (h0 >>> 26)
  let h0 := h0 &&& mask
  let g0 := h0 + 5
  let g1 := h1 + (g0 >>> 26)
  let g2 := h2 + (g1 >>> 26)
  let g3 := h3 + (g2 >>> 26)
  let g4 : UInt64 := h4 + (g3 >>> 26) - 0x4000000
  -- All ones if the subtraction did not go under, and then the candidate is taken.
  let take : UInt64 := CT.barrier64 ((g4 >>> 63) - 1)
  ⟨CT.select64 take (g0 &&& mask) h0,
   CT.select64 take (g1 &&& mask) h1,
   CT.select64 take (g2 &&& mask) h2,
   CT.select64 take (g3 &&& mask) h3,
   CT.select64 take g4 h4⟩

/-- The 16-byte tag of `message` under a 32-byte one-time `key`. -/
def tag (key message : @& ByteArray) : ByteArray :=
  -- `r`, with the bits the algorithm requires to be clear cleared.
  let (k0, k1) := twoWords key 0
  let k0 := k0 &&& 0x0ffffffc0fffffff
  let k1 := k1 &&& 0x0ffffffc0ffffffc
  let r : @* Acc := ⟨CT.barrier64 (k0 &&& mask), (k0 >>> 26) &&& mask, ((k0 >>> 52) ||| (k1 <<< 12)) &&& mask,
                     (k1 >>> 14) &&& mask, k1 >>> 40⟩
  let a0 : @* Acc := ⟨CT.barrier64 0, 0, 0, 0, 0⟩
  let whole := message.size / 16
  let a := blocks message r whole 0 a0
  -- What is left, with a one after it and zeros to sixteen bytes, and no bit above.
  let left := message.size - whole * 16
  let a :=
    if left == 0 then a
    else
      let last := (message.extract (whole * 16) message.size).push 1 ++ ByteArray.mk (Array.replicate (15 - left) 0)
      let (t0, t1) := twoWords last 0
      step a t0 t1 0 r
  let a := finalize a
  -- As two words of 64 bits, and `s`, the second half of the key, added.
  let low := a.h0 ||| (a.h1 <<< 26) ||| (a.h2 <<< 52)
  let high := (a.h2 >>> 12) ||| (a.h3 <<< 14) ||| (a.h4 <<< 40)
  let (s0, s1) := twoWords key 16
  let out0 := declassify% "Poly1305 tag low word" (low + s0)
  -- The carry between the two words, worked out from their top bits and not asked as a question.
  let out1 := declassify% "Poly1305 tag high word" (high + s1 + (((low &&& s0) ||| ((low ||| s0) &&& ~~~(low + s0))) >>> 63))
  Fast.store (Fast.store (ByteArray.mk (Array.replicate 16 0)) 0 out0) 8 out1

end Tls.Poly1305
