import Uniml.Crypto.Gcm
import Uniml.Crypto.Hkdf384
import Uniml.Crypto.P384
import Uniml.Crypto.Pss
import Uniml.Crypto.Quick
import Uniml.Gpu.Exchange
import Tls.Sha256

/-! Checks, as an ordinary process, of the cryptography written in this repository against
published examples, and against values an independent implementation gave for inputs chosen here
(Python's `cryptography` package; the comments say which is which).

    lake exe crypto-check -/

open Uniml.Crypto

def hexOf (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => s ++ String.singleton (Nat.digitChar (b.toNat / 16)) ++ String.singleton (Nat.digitChar (b.toNat % 16))) ""

def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!)
  return out

def counting (n : Nat) (from_ : Nat := 0) : ByteArray := ByteArray.mk ((Array.range n).map fun i => (from_ + i).toUInt8)

def check (what : String) (got expected : String) : IO Nat := do
  if got == expected then return 0
  IO.println s!"FAILED: {what}: {got}"
  return 1

def main : IO UInt32 := do
  let mut failed := 0
  -- FIPS 197, appendix C.3: one block under the key 00 01 .. 1f.
  let block := Aes.encipher (Aes.schedule (counting 32)) (Aes.Block.ofBytes (unhex "00112233445566778899aabbccddeeff"))
  failed := failed + (← check "AES-256 on the standard's example" (hexOf block.bytes) "8ea2b7ca516745bfeafc49904b496089")
  -- The mode's published test cases 13 and 14 (McGrew and Viega): a zero key and nonce, nothing, then 16 zero bytes.
  let zero (n : Nat) := ByteArray.mk (Array.replicate n 0)
  let (hidden, tag) := Gcm.encrypt (zero 32) (zero 12) .empty .empty
  failed := failed + (← check "GCM test case 13" (hexOf hidden ++ hexOf tag) "530f8afbc74536b9a963b4f1c4cb738b")
  let (hidden, tag) := Gcm.encrypt (zero 32) (zero 12) .empty (zero 16)
  failed := failed + (← check "GCM test case 14" (hexOf hidden ++ hexOf tag)
    "cea7403d4d606b6e074ec5d3baf39d18d0d1c8a799996bf0265b98b5d48ab919")
  -- Against the independent implementation: 200 bytes, with 37 bytes beside them, so a last block that is not whole.
  let key := counting 32
  let nonce := counting 12
  let aad := counting 37
  let plain := counting 200
  let (hidden, tag) := Gcm.encrypt key nonce aad plain
  failed := failed + (← check "GCM over 200 bytes with data beside" (hexOf (hidden.extract 0 32) ++ hexOf tag)
    "4703d418c1e0c41c85489d80bde4766293c79527e46e496b207eff9e01741ead62f7fe8bc35766b2f22d8d8253f131bf")
  -- Opened again, and refused when one bit of anything is changed.
  let flip (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b.get! i ^^^ 1)
  let opened := Gcm.decrypt? key nonce aad hidden tag
  if opened.map hexOf != some (hexOf plain) then
    IO.println "FAILED: GCM does not open what it sealed"
    failed := failed + 1
  for (what, result) in [("the tag", Gcm.decrypt? key nonce aad hidden (flip tag 15)),
      ("the hidden bytes", Gcm.decrypt? key nonce aad (flip hidden 199) tag),
      ("the data beside", Gcm.decrypt? key nonce (flip aad 0) hidden tag),
      ("the nonce", Gcm.decrypt? key (flip nonce 3) aad hidden tag),
      ("the key", Gcm.decrypt? (flip key 31) nonce aad hidden tag)] do
    if result.isSome then
      IO.println s!"FAILED: GCM opens with {what} changed"
      failed := failed + 1
  -- RFC 4231, test case 2.
  failed := failed + (← check "HMAC-SHA-384 on RFC 4231's second case"
    (hexOf (hmac384 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8))
    "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649")
  -- Against the independent implementation: RFC 5869's first inputs, with SHA-384, 100 bytes out.
  let derived := Hkdf384.expand (Hkdf384.extract (counting 13) (ByteArray.mk (Array.replicate 22 0x0b))) (counting 10 0xf0) 100
  failed := failed + (← check "HKDF-SHA-384" (hexOf derived)
    "9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f748b6457763e4f0204fc5d95d1da3e62587b22eb8943d0fab6bb631a2fe9df1a68c6ce5d56116a52005b3f122b88b39b7251fcd6c44d3ef25f20ed96802bf1b2c1d98bf74")
  -- P-384 against the independent implementation: the base point from the number one, two keys'
  -- public halves, and what the two share, worked out from either side.
  let secretA := unhex "54a59b9f22b0b80880d8427e548b7c23abd873486e1f035dce9cd697e85175033caa88e6d57bc35efae0b5afd3145f32"
  let secretB := unhex "98a906182cdcfb1eb4eb47117600f68958e2ddd140248b47984f4bde6587b89c8215c3da895a336e94ad1aca39015c41"
  let publicA := "57736548505d03c819e3db36b0a425df3dbf7aa4f21e2efa65d144909dc2a9ec0b4a262ea29cdd7b41a497ca15addf24fb7307eab4305655ea961f0e8f4e4e6865becc14dab1d14564ac1d693ed6d41389cdcedd796d3262d538c71338b611c9"
  let publicB := "cdd18558df5697d964cad6ec8a3dc101edfbb96404c88089aa27f8a12b16866f04525dbc87103ee4f26b76c7d96654c989f37d5bc8f63a42a623f09c9b6cf3df193d4e6775f4443dacf0642ad969a2449cf1b65c7899ca78de3fa1a8f511185a"
  let both := "e63c5211574fcd0bff88bb091bf9ea65a5bee55724d461636a8ec4f40713b3d8c548bdca9160c5320489ccee86096154"
  let oneBytes := ByteArray.mk ((Array.replicate 47 0).push 1)
  failed := failed + (← check "P-384: the base point from one" (hexOf (P384.publicHalf oneBytes))
    "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab73617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f")
  failed := failed + (← check "P-384: a public half" (hexOf (P384.publicHalf secretA)) publicA)
  failed := failed + (← check "P-384: another public half" (hexOf (P384.publicHalf secretB)) publicB)
  failed := failed + (← check "P-384: shared from one side" ((P384.shared? secretA (unhex publicB)).map hexOf |>.getD "none") both)
  failed := failed + (← check "P-384: shared from the other side" ((P384.shared? secretB (unhex publicA)).map hexOf |>.getD "none") both)
  -- A half that is not on the curve (one bit of it changed) is refused, and so is one not below the prime.
  let off := (unhex publicB).set! 95 0x5b
  if (P384.shared? secretA off).isSome then
    IO.println "FAILED: P-384 takes a point that is not on the curve"
    failed := failed + 1
  if (P384.shared? secretA (ByteArray.mk (Array.replicate 96 0xff))).isSome then
    IO.println "FAILED: P-384 takes coordinates that are not below the prime"
    failed := failed + 1
  -- The mode on the processor's instructions against the mode in Lean alone: every length from
  -- nothing to 70 bytes with data beside of a length that changes too, then one of 5,000 bytes.
  if !Quick.there then
    IO.println "crypto-check: this processor lacks the AES instructions; the quick path is the slow one here"
  let quickKey := counting 32 9
  for n in (List.range 71) ++ [5000] do
    let nonce := counting 12 n
    let aad := counting (n % 23) 3
    let plain := counting n 5
    let (slow, slowTag) := Gcm.encrypt quickKey nonce aad plain
    let (quick, quickTag) := Quick.encrypt quickKey nonce aad plain
    if slow != quick || slowTag != quickTag then
      IO.println s!"FAILED: the quick cipher and the slow differ at {n} bytes: {hexOf quickTag} and {hexOf slowTag}"
      failed := failed + 1
    if Quick.decrypt? quickKey nonce aad quick quickTag != some plain then
      IO.println s!"FAILED: the quick cipher does not open what it sealed at {n} bytes"
      failed := failed + 1
    if n > 0 && (Quick.decrypt? quickKey nonce aad (quick.set! 0 (quick.get! 0 ^^^ 1)) quickTag).isSome then
      IO.println s!"FAILED: the quick cipher opens changed bytes at {n} bytes"
      failed := failed + 1
    if (Quick.decrypt? quickKey nonce aad quick (quickTag.set! 15 (quickTag.get! 15 ^^^ 0x80))).isSome then
      IO.println s!"FAILED: the quick cipher opens under a changed tag at {n} bytes"
      failed := failed + 1
  -- How long a megabyte takes each way, for the notes.
  let megabyte := ByteArray.mk (Array.replicate (1 <<< 20) 0x5a)
  let began ← IO.monoMsNow
  let (_, bigTag) := Quick.encrypt quickKey (counting 12) ByteArray.empty megabyte
  let quickMs := (← IO.monoMsNow) - began
  let sixteenth := megabyte.extract 0 (1 <<< 16)
  let began ← IO.monoMsNow
  let (_, smallTag) := Gcm.encrypt quickKey (counting 12) ByteArray.empty sixteenth
  let slowMs := (← IO.monoMsNow) - began
  IO.println s!"crypto-check: a megabyte sealed on the processor's instructions in {quickMs} ms (tag {hexOf (bigTag.extract 0 4)}); in Lean alone, at the rate of 64 KiB in {slowMs} ms (tag {hexOf (smallTag.extract 0 4)})"
  -- The signature the card asks of us, made with the key NVIDIA publishes: printed, so that an
  -- independent implementation can be asked whether it verifies, and opened again here.
  let digest := Tls.Sha512.hash384 "what was said".toUTF8
  let signature := Pss.sign Uniml.Gpu.SpdmConstants.modulus Uniml.Gpu.SpdmConstants.privateExponent digest (counting 48 7)
  IO.println s!"pss: {hexOf signature}"
  let key : Tls.Rsa.Key := { modulus := Tls.natOf Uniml.Gpu.SpdmConstants.modulus, exponent := 0x10001, size := 384 }
  let opened := (Tls.Rsa.opened key signature).getD ByteArray.empty
  let salted := Tls.Sha512.hash384 (ByteArray.mk (Array.replicate 8 0) ++ digest ++ counting 48 7)
  failed := failed + (← check "RSA-PSS: the signature opens to its own hash and end byte"
    (hexOf (opened.extract (opened.size - 49) opened.size)) (hexOf (salted.push 0xbc)))
  -- The key exchange's own pieces: the block a key is expanded with, a secured record against the
  -- independent implementation, and the same record read back, whole and with one bit changed.
  failed := failed + (← check "exchange: the block for a cipher key" (hexOf (Uniml.Gpu.Exchange.info 32 "key")) "20007370646d312e31206b6579")
  let message := ByteArray.mk #[0x11, 0xe5, 1, 0] ++ counting 60
  let record := Uniml.Gpu.Exchange.secure 0x1234ffff (counting 32) (counting 12 100) 3 message
  failed := failed + (← check "exchange: a secured record" (hexOf (Tls.Sha256.hash record)) "4b6893df6757e687d1f2c7f0324eb85539bc3b5548ba8f607f31e9a88d2c32e9")
  failed := failed + (← check "exchange: a secured record read back"
    (match Uniml.Gpu.Exchange.reveal 0x1234ffff (counting 32) (counting 12 100) 3 record with | .ok m => hexOf m | .error e => e) (hexOf message))
  for (what, changed, count) in [("one bit changed", record.set! 20 (record.get! 20 ^^^ 1), (3 : UInt64)),
      ("its length changed", record.set! 4 (record.get! 4 ^^^ 1), 3), ("another count", record, 4)] do
    if let .ok _ := Uniml.Gpu.Exchange.reveal 0x1234ffff (counting 32) (counting 12 100) count changed then
      IO.println s!"FAILED: exchange: a secured record with {what} is taken"
      failed := failed + 1
  -- NVIDIA's built-in certificates read, and each signed by the one above it.
  match Tls.X509.read? Uniml.Gpu.SpdmConstants.root, Tls.X509.read? Uniml.Gpu.SpdmConstants.second, Tls.X509.read? Uniml.Gpu.SpdmConstants.third with
  | some root, some second, some third =>
    if !(Tls.X509.signedBy root root.key && Tls.X509.signedBy second root.key && Tls.X509.signedBy third second.key) then
      IO.println "FAILED: exchange: the built-in certificates are not signed one by the next"
      failed := failed + 1
    if Tls.X509.signedBy third root.key then
      IO.println "FAILED: exchange: a certificate passes as signed by one that did not sign it"
      failed := failed + 1
  | _, _, _ =>
    IO.println "FAILED: exchange: a built-in certificate cannot be read"
    failed := failed + 1
  -- A chain as a card would send it, split into its certificates; and one that does not start
  -- from the certificate built in is refused.
  let chain := ByteArray.mk (Array.replicate 52 0) ++ Uniml.Gpu.SpdmConstants.second ++ Uniml.Gpu.SpdmConstants.third
  failed := failed + (← check "exchange: a chain split" (match Uniml.Gpu.Exchange.certificates chain with | .ok c => s!"{c.map (·.size)}" | .error e => e) "#[654, 686]")
  if let .ok _ := Uniml.Gpu.Exchange.cardKey chain then
    IO.println "FAILED: exchange: a chain not signed from the built-in certificate is taken"
    failed := failed + 1
  if failed == 0 then
    IO.println "crypto-check: AES-256, GCM, HMAC-SHA-384, HKDF-SHA-384 and P-384 give the published and the cross-checked values"
    IO.println "crypto-check: the key exchange's pieces hold: a signature that opens, a secured record, the built-in certificates"
  return (if failed == 0 then 0 else 1)
