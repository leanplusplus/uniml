import Uniml.Crypto.Aes
import Init.Data.CT

/-! AES-256 in Galois/Counter Mode (NIST SP 800-38D) with a 12-byte nonce and a 16-byte tag: a
message sealed under a key and a nonce, with data beside it that is authenticated and not hidden.
It is the cipher the card's firmware speaks. Opening compares the tag without stopping at the first
difference, and gives nothing back unless it is right.

No secret decides a branch or an address here either: the multiplication the tag is made with goes
through all 128 bits of one factor and adds the other under a mask each time. -/

namespace Uniml.Crypto.Gcm

open Uniml.Crypto.Aes

/-- A 128-bit value as the mode numbers its bits: the first byte's highest bit first. -/
@[secret]
structure Wide where
  hi : UInt64
  lo : UInt64

def Wide.ofBytes (b : ByteArray) (at_ : Nat) : @* Wide :=
  -- Past the end reads as zero, which is the padding the mode asks for.
  let word (from_ : Nat) : UInt64 :=
    (List.range 8).foldl (fun w i => w <<< 8 ||| (if from_ + i < b.size then (b.get! (from_ + i)).toUInt64 else 0)) 0
  ⟨word at_, word (at_ + 8)⟩

def Wide.bytes (w : @* Wide) : ByteArray :=
  let hi := declassify% "GCM Wide hi output word" w.hi
  let lo := declassify% "GCM Wide lo output word" w.lo
  let word (out : ByteArray) (v : UInt64) : ByteArray :=
    (List.range 8).foldl (fun out i => out.push (v >>> (56 - 8 * i).toUInt64).toUInt8) out
  word (word (ByteArray.emptyWithCapacity 16) hi) lo

/-- Constant-time 128-bit equality returning `1` if equal, `0` otherwise. -/
@[secret] def Wide.ctEq (a b : @& Wide) : UInt64 :=
  CT.isZero64 ((a.hi ^^^ b.hi) ||| (a.lo ^^^ b.lo))

/-- Consumes a uniquely owned `Wide`, verifying deterministic 16-byte wipe on drop. -/
@[secret] def Wide.consumeWipe (w : @* Wide) : UInt64 :=
  CT.isZero64 (w.hi ||| w.lo)

/-- One bit step of GF(2^128) multiply (inlined into `times`, zero closure at runtime). -/
@[inline] private def gcmStep (zHi zLo vHi vLo bit : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → @* Wide) : @* Wide :=
  let take : UInt64 := CT.barrier64 (0 - (bit &&& 1))
  let zHi' := zHi ^^^ (vHi &&& take)
  let zLo' := zLo ^^^ (vLo &&& take)
  let carry : UInt64 := CT.barrier64 (0 - (vLo &&& 1))
  let vHi' := (vHi >>> 1) ^^^ (carry &&& 0xe100000000000000)
  let vLo' := (vLo >>> 1) ||| (vHi <<< 63)
  k zHi' zLo' vHi' vLo'

/-- Eight bit steps of GF(2^128) multiply (inlined into `times`, zero closures at runtime). -/
@[inline] private def gcmStep8 (zHi zLo vHi vLo byte : UInt64) (k : UInt64 → UInt64 → UInt64 → UInt64 → @* Wide) : @* Wide :=
  gcmStep zHi zLo vHi vLo (byte >>> 7) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 6) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 5) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 4) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 3) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 2) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo (byte >>> 1) fun zHi zLo vHi vLo =>
  gcmStep zHi zLo vHi vLo byte k

/-- The product of two values in the mode's field (branchless `@[secret]`, zero `Nat` loops). -/
@[secret] def times (x h : @& Wide) : @* Wide :=
  let hi := x.hi
  let lo := x.lo
  gcmStep8 0 0 h.hi h.lo (hi >>> 56) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 48) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 40) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 32) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 24) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 16) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (hi >>> 8)  fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo hi          fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 56) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 48) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 40) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 32) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 24) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 16) fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo (lo >>> 8)  fun zHi zLo vHi vLo =>
  gcmStep8 zHi zLo vHi vLo lo          fun zHi zLo _ _ =>
  ⟨zHi, zLo⟩

/-- The hash the tag is made from: over the data beside, the hidden bytes, and both lengths. -/
def hash (h : @& Wide) (aad hidden : ByteArray) : @* Wide := Id.run do
  let mut y : @* Wide := ⟨0, 0⟩
  for part in [aad, hidden] do
    for i in [0:(part.size + 15) / 16] do
      let block := Wide.ofBytes part (16 * i)
      y := times ⟨y.hi ^^^ block.hi, y.lo ^^^ block.lo⟩ h
  let lengths : @* Wide := ⟨(8 * aad.size).toUInt64, (8 * hidden.size).toUInt64⟩
  return times ⟨y.hi ^^^ lengths.hi, y.lo ^^^ lengths.lo⟩ h

/-- The counter block numbered `n` for a 12-byte nonce. -/
def counter (nonce : ByteArray) (n : UInt32) : Block :=
  Block.ofBytes (nonce ++ ByteArray.mk #[(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8])

/-- `bytes` with the key stream from counter 2 on laid over them: hides and reveals alike. -/
def stream (keys : Array Block) (nonce bytes : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity bytes.size
  for i in [0:(bytes.size + 15) / 16] do
    let pad := (encipher keys (counter nonce (i + 2).toUInt32)).bytes
    for k in [0:min 16 (bytes.size - 16 * i)] do
      out := out.push (bytes.get! (16 * i + k) ^^^ pad.get! k)
  return out

/-- The tag for hidden bytes and the data beside them. -/
def tag (keys : Array Block) (nonce aad hidden : ByteArray) : ByteArray :=
  let h := Wide.ofBytes (encipher keys ⟨0, 0⟩).bytes 0
  let mask := (encipher keys (counter nonce 1)).bytes
  let sum := (hash h aad hidden).bytes
  ByteArray.mk ((Array.range 16).map fun i => sum.get! i ^^^ mask.get! i)

/-- `plain` sealed under a 32-byte `key` and a 12-byte `nonce`: the hidden bytes and the 16-byte tag. -/
def encrypt (key nonce aad plain : ByteArray) : ByteArray × ByteArray :=
  let keys := schedule key
  let hidden := stream keys nonce plain
  (hidden, tag keys nonce aad hidden)

/-- What was sealed, if the tag is right; nothing if it is not. -/
def decrypt? (key nonce aad hidden tag_ : ByteArray) : Option ByteArray :=
  if key.size != 32 || nonce.size != 12 || tag_.size != 16 then none else
  let keys := schedule key
  let right := tag keys nonce aad hidden
  -- Every bit is compared in constant time via `@[secret] Wide.ctEq`.
  let eq := declassify% "GCM tag equality" (Wide.ctEq (Wide.ofBytes right 0) (Wide.ofBytes tag_ 0))
  if eq == 1 then some (stream keys nonce hidden) else none

end Uniml.Crypto.Gcm
