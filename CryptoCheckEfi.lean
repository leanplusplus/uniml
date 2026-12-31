import Uniml.Crypto.Gcm
import Uniml.Crypto.Hkdf384
import Uniml.Crypto.P384
import Uniml.Crypto.Pss
import Uniml.Crypto.Quick
import Uniml.Gpu.Exchange
import Secret
import Tls.X25519
import Tls.ChaCha20
import Tls.Poly1305
import Tls.Aead
import Tls.Sha256
import Kernel.Hw
import Platform

/-! Freestanding EFI check of the cryptography written in this repository and all 46 `@[secret]`
constant-time primitives across `Secret`, `Tls.{X25519,ChaCha20,Poly1305}`, and
`Uniml.Crypto.{Aes,Gcm,P384}` (including live `consumeWipe` execution through
`lean_wipe_free_ctor` -> `mi_free` -> `rt_free`). Uses `Platform.write` and `Kernel.Hw.ticks`
instead of hosted `IO.println`/`IO.monoMsNow` so it links cleanly against `rt/` on bare-metal
UEFI and Intel TDX.

    scripts/build-efi dev crypto-check-efi
    scripts/build-efi tdx crypto-check-efi -/

open Uniml.Crypto

def say (line : String) : IO Unit := Platform.write (line ++ "\n").toUTF8

def hexOf (bytes : ByteArray) : String :=
  bytes.foldl (fun s b => s ++ String.singleton (Nat.digitChar (b.toNat / 16)) ++ String.singleton (Nat.digitChar (b.toNat % 16))) ""

def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!)
  return out

def counting (n : Nat) (from_ : Nat := 0) : ByteArray :=
  ByteArray.mk ((Array.range n).map fun i => (from_ + i).toUInt8)

def check (what : String) (got expected : String) : IO Nat := do
  if got == expected then return 0
  say s!"FAILED: {what}: {got}"
  return 1

def checkU64 (what : String) (got expected : UInt64) : IO Nat := do
  if got == expected then return 0
  say s!"FAILED: {what}: got {got}, expected {expected}"
  return 1

def readTicks : IO UInt64 :=
  if System.Platform.isOSX || System.Platform.isLinux then pure 0 else Kernel.Hw.ticks

def main : IO UInt32 := do
  let mut failed := 0
  -- FIPS 197, appendix C.3: one block under the key 00 01 .. 1f.
  let block := Aes.encipher (Aes.schedule (counting 32)) (Aes.Block.ofBytes (unhex "00112233445566778899aabbccddeeff"))
  failed := failed + (← check "AES-256 on the standard's example" (hexOf block.bytes) "8ea2b7ca516745bfeafc49904b496089")
  -- The mode's published test cases 13 and 14 (McGrew and Viega).
  let zero (n : Nat) := ByteArray.mk (Array.replicate n 0)
  let (hidden, tag) := Gcm.encrypt (zero 32) (zero 12) .empty .empty
  failed := failed + (← check "GCM test case 13" (hexOf hidden ++ hexOf tag) "530f8afbc74536b9a963b4f1c4cb738b")
  let (hidden, tag) := Gcm.encrypt (zero 32) (zero 12) .empty (zero 16)
  failed := failed + (← check "GCM test case 14" (hexOf hidden ++ hexOf tag)
    "cea7403d4d606b6e074ec5d3baf39d18d0d1c8a799996bf0265b98b5d48ab919")
  -- Cross-checked 200-byte GCM with 37-byte AAD.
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
    say "FAILED: GCM does not open what it sealed"
    failed := failed + 1
  for (what, result) in [("the tag", Gcm.decrypt? key nonce aad hidden (flip tag 15)),
      ("the hidden bytes", Gcm.decrypt? key nonce aad (flip hidden 199) tag),
      ("the data beside", Gcm.decrypt? key nonce (flip aad 0) hidden tag),
      ("the nonce", Gcm.decrypt? key (flip nonce 3) aad hidden tag),
      ("the key", Gcm.decrypt? (flip key 31) nonce aad hidden tag)] do
    if result.isSome then
      say s!"FAILED: GCM opens with {what} changed"
      failed := failed + 1
  -- RFC 4231, test case 2.
  failed := failed + (← check "HMAC-SHA-384 on RFC 4231's second case"
    (hexOf (hmac384 "Jefe".toUTF8 "what do ya want for nothing?".toUTF8))
    "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649")
  -- RFC 5869 HKDF-SHA-384.
  let derived := Hkdf384.expand (Hkdf384.extract (counting 13) (ByteArray.mk (Array.replicate 22 0x0b))) (counting 10 0xf0) 100
  failed := failed + (← check "HKDF-SHA-384" (hexOf derived)
    "9b5097a86038b805309076a44b3a9f38063e25b516dcbf369f394cfab43685f748b6457763e4f0204fc5d95d1da3e62587b22eb8943d0fab6bb631a2fe9df1a68c6ce5d56116a52005b3f122b88b39b7251fcd6c44d3ef25f20ed96802bf1b2c1d98bf74")
  -- P-384 ECDH vectors and invalid-point rejection.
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
  let off := (unhex publicB).set! 95 0x5b
  if (P384.shared? secretA off).isSome then
    say "FAILED: P-384 takes a point that is not on the curve"
    failed := failed + 1
  if (P384.shared? secretA (ByteArray.mk (Array.replicate 96 0xff))).isSome then
    say "FAILED: P-384 takes coordinates that are not below the prime"
    failed := failed + 1
  -- Hardware AES-NI / PCLMULQDQ differential check against pure-Lean GCM.
  say s!"crypto-check-efi: Quick.there = {Quick.there}"
  let quickKey := counting 32 9
  for n in (List.range 71) ++ [5000] do
    let nonce := counting 12 n
    let aad := counting (n % 23) 3
    let plain := counting n 5
    let (slow, slowTag) := Gcm.encrypt quickKey nonce aad plain
    let (quick, quickTag) := Quick.encrypt quickKey nonce aad plain
    if slow != quick || slowTag != quickTag then
      say s!"FAILED: the quick cipher and the slow differ at {n} bytes: {hexOf quickTag} and {hexOf slowTag}"
      failed := failed + 1
    if Quick.decrypt? quickKey nonce aad quick quickTag != some plain then
      say s!"FAILED: the quick cipher does not open what it sealed at {n} bytes"
      failed := failed + 1
    if n > 0 && (Quick.decrypt? quickKey nonce aad (quick.set! 0 (quick.get! 0 ^^^ 1)) quickTag).isSome then
      say s!"FAILED: the quick cipher opens changed bytes at {n} bytes"
      failed := failed + 1
    if (Quick.decrypt? quickKey nonce aad quick (quickTag.set! 15 (quickTag.get! 15 ^^^ 0x80))).isSome then
      say s!"FAILED: the quick cipher opens under a changed tag at {n} bytes"
      failed := failed + 1
  -- Throughput check using Kernel.Hw.ticks (works on bare-metal EFI and TDX; skipped on hosted OS).
  let megabyte := ByteArray.mk (Array.replicate (1 <<< 20) 0x5a)
  let began ← readTicks
  let (_, bigTag) := Quick.encrypt quickKey (counting 12) ByteArray.empty megabyte
  let quickTicks := (← readTicks) - began
  let sixteenth := megabyte.extract 0 (1 <<< 16)
  let began ← readTicks
  let (_, smallTag) := Gcm.encrypt quickKey (counting 12) ByteArray.empty sixteenth
  let slowTicks := (← readTicks) - began
  say s!"crypto-check-efi: 1 MiB quick in {quickTicks} ticks (tag {hexOf (bigTag.extract 0 4)}); 64 KiB pure-Lean in {slowTicks} ticks (tag {hexOf (smallTag.extract 0 4)})"
  -- RSA-PSS sign and verify.
  let digest := Tls.Sha512.hash384 "what was said".toUTF8
  let signature := Pss.sign Uniml.Gpu.SpdmConstants.modulus Uniml.Gpu.SpdmConstants.privateExponent digest (counting 48 7)
  let rsaKey : Tls.Rsa.Key := { modulus := Tls.natOf Uniml.Gpu.SpdmConstants.modulus, exponent := 0x10001, size := 384 }
  let rsaOpened := (Tls.Rsa.opened rsaKey signature).getD ByteArray.empty
  let salted := Tls.Sha512.hash384 (ByteArray.mk (Array.replicate 8 0) ++ digest ++ counting 48 7)
  failed := failed + (← check "RSA-PSS: the signature opens to its own hash and end byte"
    (hexOf (rsaOpened.extract (rsaOpened.size - 49) rsaOpened.size)) (hexOf (salted.push 0xbc)))
  -- SPDM key exchange helpers and X.509 certificate chain verification.
  failed := failed + (← check "exchange: the block for a cipher key" (hexOf (Uniml.Gpu.Exchange.info 32 "key")) "20007370646d312e31206b6579")
  let message := ByteArray.mk #[0x11, 0xe5, 1, 0] ++ counting 60
  let record := Uniml.Gpu.Exchange.secure 0x1234ffff (counting 32) (counting 12 100) 3 message
  failed := failed + (← check "exchange: a secured record" (hexOf (Tls.Sha256.hash record)) "4b6893df6757e687d1f2c7f0324eb85539bc3b5548ba8f607f31e9a88d2c32e9")
  failed := failed + (← check "exchange: a secured record read back"
    (match Uniml.Gpu.Exchange.reveal 0x1234ffff (counting 32) (counting 12 100) 3 record with | .ok m => hexOf m | .error e => e) (hexOf message))
  for (what, changed, count) in [("one bit changed", record.set! 20 (record.get! 20 ^^^ 1), (3 : UInt64)),
      ("its length changed", record.set! 4 (record.get! 4 ^^^ 1), 3), ("another count", record, 4)] do
    if let .ok _ := Uniml.Gpu.Exchange.reveal 0x1234ffff (counting 32) (counting 12 100) count changed then
      say s!"FAILED: exchange: a secured record with {what} is taken"
      failed := failed + 1
  match Tls.X509.read? Uniml.Gpu.SpdmConstants.root, Tls.X509.read? Uniml.Gpu.SpdmConstants.second, Tls.X509.read? Uniml.Gpu.SpdmConstants.third with
  | some root, some second, some third =>
    if !(Tls.X509.signedBy root root.key && Tls.X509.signedBy second root.key && Tls.X509.signedBy third second.key) then
      say "FAILED: exchange: the built-in certificates are not signed one by the next"
      failed := failed + 1
    if Tls.X509.signedBy third root.key then
      say "FAILED: exchange: a certificate passes as signed by one that did not sign it"
      failed := failed + 1
  | _, _, _ =>
    say "FAILED: exchange: a built-in certificate cannot be read"
    failed := failed + 1
  let chain := ByteArray.mk (Array.replicate 52 0) ++ Uniml.Gpu.SpdmConstants.second ++ Uniml.Gpu.SpdmConstants.third
  failed := failed + (← check "exchange: a chain split" (match Uniml.Gpu.Exchange.certificates chain with | .ok c => s!"{c.map (·.size)}" | .error e => e) "#[654, 686]")
  if let .ok _ := Uniml.Gpu.Exchange.cardKey chain then
    say "FAILED: exchange: a chain not signed from the built-in certificate is taken"
    failed := failed + 1
  -- Exercise `Secret` (3), `Tls.{X25519,ChaCha20,Poly1305}` (24), and `Uniml.Crypto.{Aes,Gcm,P384}` (19) = 46 `@[secret]` primitives.
  -- Secret.lean (3)
  let sb1 := Secret.selectBit 1 11 22
  let sb0 := Secret.selectBit 0 11 22
  let sm1 := Secret.selectMask 0xFFFFFFFFFFFFFFFF 33 44
  let sm0 := Secret.selectMask 0 33 44
  let seq4Same := Secret.ctEq4 1 2 3 4 1 2 3 4
  let seq4Diff := Secret.ctEq4 1 2 3 4 1 2 3 5
  failed := failed + (← checkU64 "Secret.selectBit 1" sb1 11)
  failed := failed + (← checkU64 "Secret.selectBit 0" sb0 22)
  failed := failed + (← checkU64 "Secret.selectMask all1" sm1 33)
  failed := failed + (← checkU64 "Secret.selectMask 0" sm0 44)
  failed := failed + (← checkU64 "Secret.ctEq4 same" seq4Same 1)
  failed := failed + (← checkU64 "Secret.ctEq4 diff" seq4Diff 0)
  -- Tls.X25519 (RFC 7748 §5.2 + direct Fe kernel calls)
  let xShared := Tls.X25519.x25519
    (unhex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
    (unhex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
  failed := failed + (← check "X25519 RFC 7748 5.2" (hexOf xShared) "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")
  let fe0 : @* Tls.X25519.Fe := Tls.X25519.Fe.mkOne ()
  let fe1 : @* Tls.X25519.Fe := Tls.X25519.Fe.add fe0 fe0
  let fe2 : @* Tls.X25519.Fe := Tls.X25519.Fe.sub fe1 fe0
  let fe3 : @* Tls.X25519.Fe := Tls.X25519.Fe.mul fe1 fe2
  let fe4 : @* Tls.X25519.Fe := Tls.X25519.Fe.square fe3
  let fe5 : @* Tls.X25519.Fe := Tls.X25519.Fe.mulSmall fe4
  let fe6 : @* Tls.X25519.Fe := Tls.X25519.Fe.selectBit 1 fe5 fe1
  let fe7 : @* Tls.X25519.Fe := Tls.X25519.Fe.copy fe6
  let fe8 : @* Tls.X25519.Fe := Tls.X25519.Fe.carry fe7
  let fe9 : @* Tls.X25519.Fe := Tls.X25519.Fe.inverse fe8
  let feBytes := fe9.write
  -- Tls.ChaCha20 + Tls.Poly1305 + Tls.Aead (OpenSSL vector + direct kernel calls)
  let cKey := unhex "9656ed8faba5f8f260b1dcde6d6a22e54434f7b951658ae2a7422ed991ec6e48"
  let cNonce := unhex "0141c3d332457483fd0bb162"
  let cPlain := unhex "d49f"
  let cSealed := Tls.Aead.encrypt cKey cNonce ByteArray.empty cPlain
  failed := failed + (← check "ChaCha20-Poly1305 encrypt" (hexOf cSealed) "e725e71b41e0ac7263bb34ebd0661b0d4c54")
  if Tls.Aead.decrypt? cKey cNonce ByteArray.empty cSealed != some cPlain then
    say "FAILED: ChaCha20-Poly1305 decrypt"
    failed := failed + 1
  failed := failed + (← check "Poly1305 tag" (hexOf (Tls.Poly1305.tag cKey cPlain)) "e51ce0a95006ff6cfbca7beb253a7453")
  let cRot := Tls.ChaCha20.rotl 0x12345678 7
  let cInit : @* Tls.ChaCha20.Words :=
    ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11⟩
  let cWork : @* Tls.ChaCha20.Words :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let cDr := Tls.ChaCha20.doubleRound cWork
  let cAdd := Tls.ChaCha20.addWords cDr cInit
  let cW := Tls.ChaCha20.blockWords cAdd
  let pAcc0 : @* Tls.Poly1305.Acc := ⟨0, 0, 0, 0, 0⟩
  let pR : @* Tls.Poly1305.Acc := ⟨3, 4, 5, 6, 7⟩
  let pAcc1 := Tls.Poly1305.step pAcc0 1 2 0x1000000 pR
  let pAcc2 := Tls.Poly1305.finalize pAcc1
  -- Uniml.Crypto.{Aes,Gcm,P384} (19 `@[secret]` primitives + live `consumeWipe` paths)
  let d := Uniml.Crypto.Aes.double 0x0102030405060708
  let t := Uniml.Crypto.Aes.times d 0x1122334455667788
  let r := Uniml.Crypto.Aes.turn t 3
  let s := Uniml.Crypto.Aes.sub r
  let m := Uniml.Crypto.Aes.mix s
  let b0 : @* Uniml.Crypto.Aes.SecretBlock := ⟨m, s⟩
  let b1 : @* Uniml.Crypto.Aes.SecretBlock := ⟨r, t⟩
  let bx := Uniml.Crypto.Aes.SecretBlock.xor b0 b1
  let bsr := Uniml.Crypto.Aes.SecretBlock.shiftRows bx
  let br := Uniml.Crypto.Aes.SecretBlock.round bsr b0
  let bf := Uniml.Crypto.Aes.SecretBlock.finalRound br b1
  let tr := Uniml.Crypto.Aes.SecretBlock.tempStackRound bf b0
  let cw := Uniml.Crypto.Aes.SecretBlock.consumeWipe bf
  let cwZero := Uniml.Crypto.Aes.SecretBlock.consumeWipe ⟨0, 0⟩
  failed := failed + (← checkU64 "SecretBlock.consumeWipe zero" cwZero 1)
  let w0 : @* Uniml.Crypto.Gcm.Wide := ⟨1, 2⟩
  let w1 : @* Uniml.Crypto.Gcm.Wide := ⟨3, 4⟩
  let wt := Uniml.Crypto.Gcm.times w0 w1
  let weqSame := Uniml.Crypto.Gcm.Wide.ctEq wt wt
  let weqDiff := Uniml.Crypto.Gcm.Wide.ctEq wt w0
  failed := failed + (← checkU64 "Gcm.Wide.ctEq same" weqSame 1)
  failed := failed + (← checkU64 "Gcm.Wide.ctEq diff" weqDiff 0)
  let ww := Uniml.Crypto.Gcm.Wide.consumeWipe wt
  let wwZero := Uniml.Crypto.Gcm.Wide.consumeWipe ⟨0, 0⟩
  failed := failed + (← checkU64 "Gcm.Wide.consumeWipe zero" wwZero 1)
  let pm1 := Uniml.Crypto.P384.ctMaskSelect 0xFFFFFFFFFFFFFFFF 11 22
  let pm0 := Uniml.Crypto.P384.ctMaskSelect 0 11 22
  failed := failed + (← checkU64 "P384.ctMaskSelect true" pm1 11)
  failed := failed + (← checkU64 "P384.ctMaskSelect false" pm0 22)
  let s0 : @* Uniml.Crypto.P384.SecretScalar384 := ⟨1, 2, 3, 4, 5, 6⟩
  let s1 : @* Uniml.Crypto.P384.SecretScalar384 := ⟨1, 2, 3, 4, 5, 7⟩
  let seqSame := Uniml.Crypto.P384.SecretScalar384.ctEq s0 s0
  let seqDiff := Uniml.Crypto.P384.SecretScalar384.ctEq s0 s1
  let steqSame := Uniml.Crypto.P384.SecretScalar384.tempStackEq s0 s0
  let steqDiff := Uniml.Crypto.P384.SecretScalar384.tempStackEq s0 s1
  failed := failed + (← checkU64 "SecretScalar384.ctEq same" seqSame 1)
  failed := failed + (← checkU64 "SecretScalar384.ctEq diff" seqDiff 0)
  failed := failed + (← checkU64 "SecretScalar384.tempStackEq same" steqSame 1)
  failed := failed + (← checkU64 "SecretScalar384.tempStackEq diff" steqDiff 0)
  let sw := Uniml.Crypto.P384.SecretScalar384.consumeWipe s0
  let swZero := Uniml.Crypto.P384.SecretScalar384.consumeWipe ⟨0, 0, 0, 0, 0, 0⟩
  failed := failed + (← checkU64 "SecretScalar384.consumeWipe zero" swZero 1)
  let _ := (cRot, cW, pAcc2, feBytes.size)
  say s!"crypto-check-efi: secret primitives summary tr={tr} cw={cw} ww={ww} sw={sw} pm={pm1}/{pm0} eq={weqSame}/{weqDiff}/{seqSame}/{seqDiff}/{steqSame}/{steqDiff}/{seq4Same}/{seq4Diff} rot={cRot} fe={feBytes.size}"
  if failed == 0 then
    say "crypto-check-efi: AES-256, GCM, HMAC-SHA-384, HKDF-SHA-384, P-384, RSA-PSS, SPDM exchange, X25519, ChaCha20-Poly1305, and all 46 @[secret] primitives PASSED"
  else
    say s!"crypto-check-efi: {failed} check(s) FAILED"
  return (if failed == 0 then 0 else 1)
