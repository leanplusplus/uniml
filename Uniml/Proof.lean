import Uniml.Sha256
import Uniml.Gpu.Bytes
import Tls.Hpke
import Tls.X25519

/-! # An answer tied to the machine and card that gave it, and sealed to its key

## Sealing key attestation (`UNIMLKEY1`)

At boot the guest draws a 32-byte X25519 secret key from `Platform.random` and keeps it in private
memory. Asking for the key with a 32-byte challenge (`'k'`) returns a 202-byte `keyStatement`
carrying the public key, card mode (0 ordinary, 1 confidential), and SHA-256 digests of weights,
tokenizer, GSP firmware image, GPU SPDM certificate chain, and GPU signed measurement transcript,
together with the raw GPU attestation evidence and a TDX report/quote over

    SHA-256("UNIMLKEY1" ++ challenge) ++ SHA-256(keyStatement)

## Proved answers (`UNIMLANS2`, and legacy `UNIMLANS1`)

A question asked for proof carries 32 bytes the asker chose (a challenge) in front, and is answered
with a statement of what was done and a TDX report/quote whose 64 bytes of REPORTDATA are

    SHA-256(what was asked, challenge first) ++ SHA-256(the statement)

The version-2 statement (`UNIMLANS2`), numbers least significant byte first:

    9    the words "UNIMLANS2"
    1    mode (0 ordinary, 1 confidential)
    32   the 32-byte challenge (secret in sealed mode, so SHA-256(statement) hides low-entropy answers)
    32   SHA-256 of the weights in card memory
    32   SHA-256 of the tokenizer file
    32   SHA-256 of the GSP firmware `.fwimage`
    32   SHA-256 of the card's SPDM certificate chain (zeros in ordinary mode)
    32   SHA-256 of the card's signed measurement transcript || 96-byte P-384 signature (zeros in ordinary mode)
    4    how many tokens went in, then each, four bytes
    4    how many came out, then each, four bytes
    4    how many bytes of text they spell, then the bytes

## Sealed questions and answers (`'e'`)

Uses silo-os's RFC 9180 HPKE Base (`Tls.Hpke`: X25519, HKDF-SHA-256, ChaCha20-Poly1305) with zero
new C code and no secrets passing through `Nat` or `Int`.

- Request (`'e'`): `32B enc || ct`, opened under the guest's `SealKey` with `info = "uniml sealed question v1"`
  and empty AAD, yielding `32B challenge || 32B replyPub || 4B maxNew || question UTF-8`.
- Reply (`sealed-answer:`): `32B enc || ct`, sealed to `replyPub` with a fresh 32-byte ephemeral key,
  `info = "uniml sealed answer v1"`, and `aad = challenge`, over `4B pace.size || pace || statementV2`.
-/

namespace Uniml.Proof

open Uniml.Gpu (push32)

def tag : ByteArray := "UNIMLANS1".toUTF8
def tagV2 : ByteArray := "UNIMLANS2".toUTF8
def keyTag : ByteArray := "UNIMLKEY1".toUTF8
def infoQuestion : ByteArray := "uniml sealed question v1".toUTF8
def infoAnswer : ByteArray := "uniml sealed answer v1".toUTF8
def infoChunk : ByteArray := "uniml sealed chunk v1".toUTF8

def challengeSize : Nat := 32
def zeroHash : ByteArray := ByteArray.mk (Array.replicate 32 0)

/-- The guest's ephemeral X25519 key pair for sealing questions. -/
structure SealKey where
  secret : ByteArray
  publicKey : ByteArray

def SealKey.of (secret : ByteArray) : SealKey :=
  { secret, publicKey := Tls.X25519.publicKey secret }

/-- The 202-byte key-attestation statement (`UNIMLKEY1`). -/
def keyStatement (sealPub : ByteArray) (mode : UInt8)
    (weights tokens firmware gpuChainHash gpuMeasHash : ByteArray) : ByteArray :=
  keyTag ++ sealPub ++ ByteArray.mk #[mode] ++ weights ++ tokens ++ firmware ++ gpuChainHash ++ gpuMeasHash

/-- The 64 bytes of REPORTDATA for a key-attestation response. -/
def keyReportData (challenge keyStmt : ByteArray) : ByteArray :=
  Sha256.hash (keyTag ++ challenge) ++ Sha256.hash keyStmt

/-- Legacy version-1 statement (`UNIMLANS1`). -/
def statement (weights tokens : ByteArray) (went came : Array UInt32) (text : ByteArray) : ByteArray :=
  let ids (b : ByteArray) (a : Array UInt32) : ByteArray := a.foldl push32 (push32 b a.size.toUInt32)
  (ids (ids (tag ++ weights ++ tokens) went) came |> (push32 · text.size.toUInt32)) ++ text

/-- Version-2 statement (`UNIMLANS2`), folding in mode, challenge, firmware hash, and GPU attestation digests. -/
def statementV2 (mode : UInt8) (challenge weights tokens firmware gpuChainHash gpuMeasHash : ByteArray)
    (went came : Array UInt32) (text : ByteArray) : ByteArray :=
  let ids (b : ByteArray) (a : Array UInt32) : ByteArray := a.foldl push32 (push32 b a.size.toUInt32)
  let head := tagV2 ++ ByteArray.mk #[mode] ++ challenge ++ weights ++ tokens ++ firmware ++ gpuChainHash ++ gpuMeasHash
  (ids (ids head went) came |> (push32 · text.size.toUInt32)) ++ text

/-- The 64 bytes a report of an answer carries. -/
def reportData (asked stmt : ByteArray) : ByteArray :=
  Sha256.hash asked ++ Sha256.hash stmt

/-- Opens an HPKE-sealed `'e'` question body (`32B enc || ct`).
Returns `(challenge, replyPub, maxNew ++ question)`. -/
def openQuestion? (k : SealKey) (body : ByteArray) : Option (ByteArray × ByteArray × ByteArray) := do
  if body.size < 32 + 16 then none
  let enc := body.extract 0 32
  let ct := body.extract 32 body.size
  let plain ← Tls.Hpke.open? k.secret k.publicKey enc infoQuestion .empty ct
  if plain.size < challengeSize + 32 + 5 then none
  let challenge := plain.extract 0 challengeSize
  let replyPub := plain.extract challengeSize (challengeSize + 32)
  let questionBody := plain.extract (challengeSize + 32) plain.size
  some (challenge, replyPub, questionBody)

/-- Seals `pace` and `stmt` to `replyPub` using `ephemeral` (32 random bytes) and `aad = challenge`.
Returns `32B enc || ct`. -/
def sealAnswer? (ephemeral replyPub challenge pace stmt : ByteArray) : Option ByteArray := do
  if ephemeral.size != 32 || replyPub.size != 32 || challenge.size != challengeSize then none
  let plain := push32 .empty pace.size.toUInt32 ++ pace ++ stmt
  let (enc, ct) ← Tls.Hpke.seal? ephemeral replyPub infoAnswer challenge plain
  some (enc ++ ct)

/-- Seals a streaming UTF-8 delta chunk to `replyPub` with `info = "uniml sealed chunk v1"` and
`aad = challenge || u32le(seq)`. Returns `32B enc || ct`. -/
def sealChunk? (ephemeral replyPub challenge : ByteArray) (seq : UInt32) (chunkUtf8 : ByteArray) :
    Option ByteArray := do
  if ephemeral.size != 32 || replyPub.size != 32 || challenge.size != challengeSize then none
  let aad := push32 challenge seq
  let (enc, ct) ← Tls.Hpke.seal? ephemeral replyPub infoChunk aad chunkUtf8
  some (enc ++ ct)

end Uniml.Proof
