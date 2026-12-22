/-
SHA-256 of bytes that arrive in pieces, on top of the copied `Uniml/Sha256.lean`.
Uses hardware Intel SHA-NI (`boot/cipher.c`) when available for public weight/firmware hashing,
falling back to pure-Lean `Tls.Sha256.blocks` otherwise.
-/
import Uniml.Sha256

namespace Uniml.Sha256

@[extern "uniml_sha256_there"]
opaque sha256There (u : Unit) : UInt8

@[extern "uniml_sha256_blocks"]
opaque sha256BlocksNative (state32 : @& ByteArray) (data : @& ByteArray) (count : USize) (off : USize) : ByteArray

private def get32be (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 <<< 24 ||| (b.get! (off + 1)).toUInt32 <<< 16 |||
  (b.get! (off + 2)).toUInt32 <<< 8 ||| (b.get! (off + 3)).toUInt32

private def stateToBytes (st : State) : ByteArray :=
  [st.a, st.b, st.c, st.d, st.e, st.f, st.g, st.h].foldl word (ByteArray.emptyWithCapacity 32)

private def bytesToState (b : ByteArray) : State :=
  { a := get32be b 0, b := get32be b 4, c := get32be b 8, d := get32be b 12,
    e := get32be b 16, f := get32be b 20, g := get32be b 24, h := get32be b 28 }

private def runBlocks (b : ByteArray) (count off : Nat) (state : State) : State :=
  if count == 0 then state
  else if sha256There () != 0 then
    bytesToState (sha256BlocksNative (stateToBytes state) b count.toUSize off.toUSize)
  else
    blocks b count off.toUSize state

/-- A hash part way through. -/
structure Stream where
  state : State := start
  /-- Fewer than 64 bytes that have arrived and not yet been taken into the state. -/
  held : ByteArray := ByteArray.empty
  /-- Bytes so far. -/
  total : Nat := 0

namespace Stream

/-- The whole blocks of `b` taken in, the rest held. -/
def whole (state : State) (total : Nat) (b : ByteArray) : Stream :=
  let count := b.size / 64
  { state := runBlocks b count 0 state, held := b.extract (count * 64) b.size, total }

/-- More bytes. -/
def take (s : Stream) (b : ByteArray) : Stream :=
  if s.held.isEmpty then whole s.state (s.total + b.size) b
  else
    let need := 64 - s.held.size
    if b.size < need then { s with held := s.held ++ b, total := s.total + b.size }
    else
      let first := s.held ++ b.extract 0 need
      whole (runBlocks first 1 0 s.state) (s.total + b.size) (b.extract need b.size)

/-- The hash of all that arrived: 32 bytes. -/
def done (s : Stream) : ByteArray :=
  let room := if s.held.size + 9 ≤ 64 then 64 else 128
  let bits := (s.total * 8).toUInt64
  let last := (s.held.push 0x80 ++ ByteArray.mk (Array.replicate (room - s.held.size - 9) 0)) ++
    ByteArray.mk ((List.range 8).map fun i => (bits >>> (56 - 8 * i).toUInt64).toUInt8).toArray
  stateToBytes (runBlocks last (last.size / 64) 0 s.state)

end Stream

end Uniml.Sha256
