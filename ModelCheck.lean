import Uniml.Sha256Stream
import Uniml.Text.Tokens
import Uniml.Proof

/-! Checks, as an ordinary process, of the parts of running a model that need no card: SHA-256
against the standard's examples, the hash of bytes that arrive in pieces against the hash of the
same bytes whole, the statement of an answer and what a report of it carries against the bytes
`scripts/check-answer` reads (worked out apart from this, in Python), and, when given a packed tokenizer and reference cases (both made by
`scripts/pack-tokenizer`), the tokenizer against the ids a reference tokenizer gave.

    lake exe model-check [tokens.bin reference.txt] -/

open Uniml

def hexOf (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => s ++ String.singleton (Nat.digitChar (b.toNat / 16)) ++ String.singleton (Nat.digitChar (b.toNat % 16))) ""

def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!)
  return out

/-- FIPS 180-4's examples and the empty message. -/
def examples : List (ByteArray × String) :=
  [("".toUTF8, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
   ("abc".toUTF8, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
   ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
   (ByteArray.mk (Array.replicate 1000000 'a'.toNat.toUInt8),
     "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")]

def hashes : IO Nat := do
  let mut failed := 0
  for (message, expected) in examples do
    if hexOf (Sha256.hash message) != expected then
      IO.println s!"FAILED: SHA-256 of a message of {message.size} bytes"
      failed := failed + 1
  -- In pieces of every awkward size, against the whole.
  let message := ByteArray.mk ((Array.range 5000).map fun i => (i * 131 + i / 7).toUInt8)
  let whole := Sha256.hash message
  for piece in [1, 3, 55, 56, 63, 64, 65, 119, 128, 1000, 4999, 5000] do
    let mut stream : Sha256.Stream := {}
    for i in [0:(message.size + piece - 1) / piece] do
      stream := stream.take (message.extract (i * piece) (min message.size ((i + 1) * piece)))
    if stream.done != whole then
      IO.println s!"FAILED: SHA-256 in pieces of {piece} bytes"
      failed := failed + 1
  if failed == 0 then
    IO.println s!"model-check: SHA-256 right on the standard's examples, and in pieces (sha-ni={Sha256.sha256There () != 0})"
  return failed

/-- Each reference case: the same ids, and the ids back to the same text. A case whose text is not
composed must be refused. -/
def tokens (packed reference : String) : IO Nat := do
  let t ← match Text.Tokens.read (← IO.FS.readBinFile packed) with
    | .ok t => pure t
    | .error why => IO.println s!"FAILED: {why}"; return 1
  let mut failed := 0
  let mut cases := 0
  let mut refused := 0
  for line in (← IO.FS.readFile reference).splitOn "\n" do
    let parts := (line.splitOn " ").toArray
    if parts.size < 2 then continue
    cases := cases + 1
    let text := if parts[0]! == "-" then ByteArray.empty else unhex parts[0]!
    let expected := (parts.extract 2 parts.size).map fun p => p.toNat!.toUInt32
    match t.ids text with
    | .ok got =>
      if parts[1]! != "C" then
        IO.println s!"FAILED: case {cases} is not composed text and was not refused"
        failed := failed + 1
      else if got != expected then
        IO.println s!"FAILED: case {cases}: got {got}, the reference has {expected}"
        failed := failed + 1
      else if t.text got != text then
        IO.println s!"FAILED: case {cases}: its ids do not give back its text"
        failed := failed + 1
    | .error why =>
      if parts[1]! == "C" then
        IO.println s!"FAILED: case {cases} refused: {why}"
        failed := failed + 1
      else refused := refused + 1
  if failed == 0 then
    IO.println s!"model-check: the tokenizer gives the reference's ids for {cases - refused} texts and refuses {refused} that are not composed"
  return failed

/-- One statement (v1 and v2), key-attestation statement, and HPKE question/answer sealing held to
bytes worked out apart in Python (`scripts/check-answer`). -/
def proof : IO Nat := do
  let weights := ByteArray.mk ((Array.range 32).map (·.toUInt8))
  let tokens := ByteArray.mk ((Array.range 32).map fun i => (i + 32).toUInt8)
  let statement := Proof.statement weights tokens #[1, 2, 151644] #[7, 9] "hi".toUTF8
  let asked := ByteArray.mk (Array.replicate 32 0) ++ ByteArray.mk #[5, 0, 0, 0] ++ "why".toUTF8
  let v1Right := hexOf statement == "554e494d4c414e5331000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f0300000001000000020000005c500200020000000700000009000000020000006869"
    && hexOf (Proof.reportData asked statement) == "2642c05b051bb3ce1a5aadfab2e55a164cb2f326e96e8457092c708a80c500c8aaa280ebe02102cb17148b97d1a83aef9290ba4b4494714124d5d44c22b765c8"
  -- UNIMLKEY1, UNIMLANS2, and HPKE question open / answer seal against Python vectors.
  let range32 (start : Nat) : ByteArray := ByteArray.mk ((Array.range 32).map fun i => (start + i).toUInt8)
  let guestKey := Proof.SealKey.of (range32 1)
  let replyKey := Proof.SealKey.of (range32 65)
  let ephemG := range32 97
  let ch := range32 129
  let fw := range32 64
  let gchain := range32 96
  let gmeas := range32 128
  let ks := Proof.keyStatement guestKey.publicKey 1 weights tokens fw gchain gmeas
  let krd := Proof.keyReportData ch ks
  let st2 := Proof.statementV2 1 ch weights tokens fw gchain gmeas #[1, 2, 151644] #[7, 9] "hi".toUTF8
  let asked2 := ch ++ ByteArray.mk #[5, 0, 0, 0] ++ "why".toUTF8
  let rd2 := Proof.reportData asked2 st2
  let qWire := unhex "5869aff450549732cbaaed5e5df9b30a6da31cb0e5742bad5ad4a1a768f1a67bba757c2fe86a59a361466dc4bc736f21fc5b3c80f715163c05d75a71d77346b24633166869f14675e29a24461bd034a2dc1b4b3aa456862a379936bd60fb80c89778d935aafa1536fa55f7c821cbb4b624eba37db3da48"
  let qBad := qWire.set! (qWire.size - 1) (qWire.get! (qWire.size - 1) ^^^ 1)
  let openOk := match Proof.openQuestion? guestKey qWire with
    | some (gotCh, gotReplyPub, gotQ) =>
      gotCh == ch && gotReplyPub == replyKey.publicKey && gotQ == (ByteArray.mk #[5, 0, 0, 0] ++ "why".toUTF8)
    | none => false
  let tamperRejected := (Proof.openQuestion? guestKey qBad).isNone
  let sealOk := match Proof.sealAnswer? ephemG replyKey.publicKey ch "ok".toUTF8 st2 with
    | some aWire =>
      aWire.size == 290
      && hexOf (Sha256.hash aWire) == "ac2f552df31f49a4185f93a14f540385f8474aefb3bea6491b7261504a9a49c9"
    | none => false
  let chunkOk := match Proof.sealChunk? ephemG replyKey.publicKey ch 7 "hello".toUTF8 with
    | some cWire =>
      cWire.size == 53
      && hexOf (Sha256.hash cWire) == "a1f8d816edad0b642c33d1628152f9c85919697c9a95cddb101721d69f623345"
    | none => false
  let v2Right := hexOf guestKey.publicKey == "07a37cbc142093c8b755dc1b10e86cb426374ad16aa853ed0bdfc0b2b86d1c7c"
    && ks.size == 202
    && hexOf krd == "71944e4b2fd1ffd92d71ac1c82943638bd8848f4a4b39b8b49087f4acbdac9bf0edfddcb1d52bc569271e68f48cba469ff5c57a8dc94f46772289ab0fd51e42b"
    && hexOf rd2 == "04dfbe34d1735271cf58b10bcce22f364e410df6a1106f00611efc0492b9ab0203d35700b78e8af5f33a88b23243d3ad33446ac2c6a6119bd5d871e27e943c82"
    && openOk && tamperRejected && sealOk && chunkOk
  let right := v1Right && v2Right
  IO.println (if right then "model-check: statements (v1, v2, key), report data, and HPKE sealing (incl. chunk) match Python"
    else s!"FAILED: proof check (v1={v1Right}, v2={v2Right}, open={openOk}, tamper={tamperRejected}, seal={sealOk}, chunk={chunkOk})")
  return (if right then 0 else 1)

def main (args : List String) : IO UInt32 := do
  let mut failed ← hashes
  failed := failed + (← proof)
  match args with
  | [packed, reference] => failed := failed + (← tokens packed reference)
  | [] => IO.println "model-check: no packed tokenizer given, so the tokenizer was not checked"
  | _ => IO.println "usage: model-check [tokens.bin reference.txt]"; return 2
  return (if failed == 0 then 0 else 1)
