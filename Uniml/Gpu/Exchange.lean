import Uniml.Gpu.Spdm
import Uniml.Gpu.SpdmConstants
import Uniml.Crypto.Quick
import Uniml.Crypto.Hkdf384
import Uniml.Crypto.P384
import Uniml.Crypto.Pss
import Tls.X509
import Tls.Hkdf

/-! # The key exchange with the card, whole

What NVIDIA's published driver does to agree keys with a card in confidential mode, done here: the
protocol is SPDM at version 1.1 and no other, and every number below is the one that driver sends or
demands. `trial/cc/README.md`, sections 3 and 4, has each with its source.

In order: which versions, what each side can do, which algorithms; the card's certificates; a key
exchange on P-384, which the card signs; whatever the card asks of us about our own certificate; a
finish that we sign; then the keys both sides use from there on.

What it proves, and what it does not. The card's certificates are checked from the one NVIDIA's
driver has built in for this family of cards (`SpdmConstants.third`) down to the card's last, whose
key must have signed the exchange. So the other side holds a key NVIDIA certified for a card of
this family. Nothing is checked about which card, about dates, or about revocation, and the card's
own measurements of what it runs are not asked for here. Our own signature is made with a key
anyone can read in NVIDIA's source: it proves nothing about us, and the card asks for it all the
same.

The secret number of our half of the exchange comes from `random`, and never becomes a `Nat`
(`Uniml/Crypto/P384.lean`). Everything read from the card is held to its length before it is used. -/

namespace Uniml.Gpu.Exchange

open Uniml.Crypto

/-- What the exchange leaves: the secret NVIDIA's keys are made from, and what the session's own
cipher needs, should anything more be said in it. -/
structure Keys where
  /-- The first 32 bytes of the session's export secret. -/
  exported : ByteArray
  session : UInt32
  requestKey : ByteArray
  requestSalt : ByteArray
  responseKey : ByteArray
  responseSalt : ByteArray
  /-- How many messages have gone each way under these keys. -/
  sent : UInt64 := 0
  received : UInt64 := 0
  /-- The key in the card's last certificate, which signed the exchange. -/
  cardX : Nat
  cardY : Nat
  /-- SHA-384 of the card's certificates as it sent them, and the raw SPDM chain bytes. -/
  chain : ByteArray
  chainBytes : ByteArray

/-- What the card says it runs: the record of its measurements, and the bytes its signature is
over (our request with our nonce in it, and its answer up to the signature). -/
structure Measured where
  record : ByteArray
  blocks : Nat
  signed : ByteArray
  signature : ByteArray

/-- The card's attestation evidence for inclusion in quotes: its raw SPDM certificate chain, the
signed GET_MEASUREMENTS / MEASUREMENTS transcript, the 96-byte P-384 ECDSA signature, and the
DMTF measurement blocks. -/
structure CardProof where
  chain : ByteArray
  signed : ByteArray
  signature : ByteArray
  record : ByteArray

def fail {α : Type} (why : String) : IO α := throw (IO.userError s!"key exchange: {why}")

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def hexOf (b : ByteArray) : String := b.foldl (fun t x => t ++ hex x.toNat 2) ""

/-- The block a key is expanded with: the length wanted, the version's words, a label, and where
the schedule says so a hash of what has been said. -/
def info (length : Nat) (label : String) (context : ByteArray := .empty) : ByteArray :=
  ByteArray.mk #[length.toUInt8, (length / 256).toUInt8] ++ "spdm1.1 ".toUTF8 ++ label.toUTF8 ++ context

def expand (secret : ByteArray) (length : Nat) (label : String) (context : ByteArray := .empty) : ByteArray :=
  Hkdf384.expand secret (info length label context) length

/-- The cipher key and the salt its nonces are made from, out of a direction's secret. -/
def cipher (secret : ByteArray) : ByteArray × ByteArray := (expand secret 32 "key", expand secret 12 "iv")

/-- A nonce: the salt with the count of messages so far laid over its first eight bytes. -/
def nonce (salt : ByteArray) (count : UInt64) : ByteArray :=
  ByteArray.mk ((Array.range 12).map fun i =>
    salt.get! i ^^^ (if i < 8 then (count >>> (8 * i).toUInt64).toUInt8 else 0))

/-- A message as a secured record: the session's number and a length in the clear and vouched for,
then the message's own length and the message, hidden, then the tag. -/
def secure (session : UInt32) (key salt : ByteArray) (count : UInt64) (message : ByteArray) : ByteArray :=
  let plain := ByteArray.mk #[message.size.toUInt8, (message.size / 256).toUInt8] ++ message
  let length := plain.size + 16
  let head := push32 ByteArray.empty session ++ ByteArray.mk #[length.toUInt8, (length / 256).toUInt8]
  let (hidden, tag) := Quick.encrypt key (nonce salt count) head plain
  head ++ hidden ++ tag

/-- The message in a secured record, if it is for this session and its tag is right. -/
def reveal (session : UInt32) (key salt : ByteArray) (count : UInt64) (record : ByteArray) : Except String ByteArray := do
  if record.size < 6 + 2 + 16 then throw "a secured answer too short to be one"
  if get32 record 0 != session then throw "a secured answer for another session"
  let length := (get16 record 4).toNat
  if length != record.size - 6 then throw "a secured answer whose length is not what it says"
  let hidden := record.extract 6 (record.size - 16)
  let some plain := Quick.decrypt? key (nonce salt count) (record.extract 0 6) hidden (record.extract (record.size - 16) record.size)
    | throw "a secured answer whose tag is wrong"
  let size := (get16 plain 0).toNat
  if size + 2 > plain.size then throw "a secured answer whose message is longer than it is"
  return plain.extract 2 (2 + size)

/-- The certificates in a chain as the card sends it: after 4 bytes of header and 48 of hash, one
after another, each as long as its own first bytes say. -/
def certificates (chain : ByteArray) : Except String (Array ByteArray) := do
  let mut at_ := 52
  let mut out := #[]
  while at_ < chain.size do
    if at_ + 4 > chain.size || chain.get! at_ != 0x30 || chain.get! (at_ + 1) != 0x82 then
      throw s!"what follows certificate {out.size} is not a certificate"
    let size := 4 + (chain.get! (at_ + 2)).toNat * 256 + (chain.get! (at_ + 3)).toNat
    if at_ + size > chain.size then throw s!"certificate {out.size + 1} runs past the end of the chain"
    out := out.push (chain.extract at_ (at_ + size))
    at_ := at_ + size
  return out

/-- The key of the card's last certificate, if each certificate is signed by the one before it and
the first by the certificate built in here. -/
def cardKey (chain : ByteArray) : Except String (Nat × Nat) := do
  let certs ← certificates chain
  if certs.isEmpty then throw "the card sent no certificate"
  let some anchor := Tls.X509.read? SpdmConstants.third | throw "the built-in certificate cannot be read"
  let mut key := anchor.key
  for i in [0:certs.size] do
    let some cert := Tls.X509.read? certs[i]! | throw s!"the card's certificate {i + 1} of {certs.size} cannot be read"
    if !Tls.X509.signedBy cert key then throw s!"the card's certificate {i + 1} of {certs.size} is not signed by the one before it"
    key := cert.key
  match key with
  | .p384 x y => return (x, y)
  | _ => throw "the card's last certificate does not hold a P-384 key"

/-- Our answer to a request the card makes of us inside the exchange: for our certificate's hash,
or for a piece of the certificate. Anything else is answered with an error, as the driver does. -/
def encapsulated (request : ByteArray) : ByteArray :=
  let ours := SpdmConstants.ourCertificate
  if request.size ≥ 4 && request.get! 1 == 0x81 then
    ByteArray.mk #[0x11, 0x01, 0, 0x01] ++ Tls.Sha512.hash384 ours
  else if request.size ≥ 8 && request.get! 1 == 0x82 then
    let offset := min (get16 request 4).toNat ours.size
    let portion := min (min (get16 request 6).toNat 0x400) (ours.size - offset)
    let remainder := ours.size - offset - portion
    ByteArray.mk #[0x11, 0x02, request.get! 2, 0, portion.toUInt8, (portion / 256).toUInt8,
      remainder.toUInt8, (remainder / 256).toUInt8] ++ ours.extract offset (offset + portion)
  else
    -- An error: a request not understood.
    ByteArray.mk #[0x11, 0x7f, 0x07, 0]

/-- The whole exchange over a link the card is waiting on. `random n` gives `n` bytes nobody else
has; `say` is told each step. -/
def establish (link : Spdm.Link) (random : Nat → IO ByteArray) (say : String → IO Unit) : IO Keys := do
  -- A plain message and its plain answer, the answer held to the kind and version expected.
  let plain (message : ByteArray) (code : UInt8) (version : UInt8 := 0x11) : IO ByteArray := do
    let (kind, answer) ← link.exchange 0 message
    if kind != 0 then fail s!"an answer of kind {kind} where a plain one was expected"
    if answer.size < 4 then fail "an answer shorter than a header"
    if answer.get! 1 == 0x7f then fail s!"the card answered {hex (message.get! 1).toNat 2} with an error ({hex (answer.get! 2).toNat 2}, {hex (answer.get! 3).toNat 2})"
    if answer.get! 0 != version || answer.get! 1 != code then
      fail s!"asked {hex (message.get! 1).toNat 2}, the card answered {hexOf (answer.extract 0 4)}"
    return answer
  -- Which versions. Only 1.1 will do.
  let getVersion := ByteArray.mk #[0x10, 0x84, 0, 0]
  let version ← plain getVersion 0x04 0x10
  if version.size < 6 || version.size < 6 + 2 * (version.get! 5).toNat then fail "a list of versions shorter than it says"
  let versions := (List.range (version.get! 5).toNat).map fun i => (get16 version (6 + 2 * i)) >>> 8
  if !versions.contains 0x11 then fail s!"the card does not speak version 1.1 (it lists {versions})"
  -- What each side can do.
  let getCapabilities := ByteArray.mk #[0x11, 0xe1, 0, 0, 0, 0x1f, 0, 0] |> (push32 · 0x000073c2)
  let capabilities ← plain getCapabilities 0x61
  if capabilities.size < 12 then fail "capabilities shorter than they should be"
  if get32 capabilities 8 != 0x000073f2 || capabilities.get! 5 != 0x1f then
    fail s!"the card's capabilities are {hex (get32 capabilities 8).toNat} with exponent {capabilities.get! 5}, not those expected"
  -- Which algorithms: P-384 signatures, SHA-384, a P-384 exchange, AES-256-GCM, RSA-PSS 3072 from us.
  let negotiate := Id.run do
    let mut b := ByteArray.mk #[0x11, 0xe3, 4, 0, 48, 0, 1, 0]
    b := push32 (push32 b 0x80) 0x02
    b := b ++ zeros 16
    for (kind, bits) in [(2, 0x10), (3, 0x02), (4, 0x08), (5, 0x01)] do
      b := b ++ ByteArray.mk #[kind, 0x20, bits, 0]
    return b
  let algorithms ← plain negotiate 0x63
  if algorithms.size != 52 || get16 algorithms 4 != 52 then fail s!"algorithms in {algorithms.size} bytes"
  if algorithms.get! 6 != 1 || get32 algorithms 8 != 4 || get32 algorithms 12 != 0x80 || get32 algorithms 16 != 0x02
      || algorithms.extract 36 52 != ByteArray.mk #[2, 0x20, 0x10, 0, 3, 0x20, 0x02, 0, 4, 0x20, 0x08, 0, 5, 0x20, 0x01, 0] then
    fail s!"the card chose algorithms other than those expected: {hexOf algorithms}"
  say "key exchange: version 1.1, capabilities and algorithms agreed"
  let mut said := getVersion ++ version ++ getCapabilities ++ capabilities ++ negotiate ++ algorithms
  -- The card's certificates, in pieces.
  let mut chain := ByteArray.empty
  for _ in [0:8] do
    let ask := ByteArray.mk #[0x11, 0x82, 0, 0, chain.size.toUInt8, (chain.size / 256).toUInt8, 0x00, 0x10]
    let piece ← plain ask 0x02
    if piece.size < 8 then fail "a piece of certificate shorter than its header"
    let portion := (get16 piece 4).toNat
    if portion == 0 || 8 + portion > piece.size || chain.size + portion > 0x1000 then fail "a piece of certificate of a length that cannot be"
    chain := chain ++ piece.extract 8 (8 + portion)
    if get16 piece 6 == 0 then break
  let certs ← IO.ofExcept (certificates chain)
  say s!"key exchange: the card's certificates: {chain.size} bytes, {certs.size} of them, of {certs.map (·.size)} bytes"
  let (cardX, cardY) ← match cardKey chain with
    | .ok key => pure key
    | .error why => fail why
  say "key exchange: they are signed, one by the next, from the certificate built in here"
  said := said ++ Tls.Sha512.hash384 chain
  -- Our half of the exchange.
  let mut secret ← random 48
  for _ in [0:8] do
    if secret.size == 48 && secret.extract 0 4 != ByteArray.mk #[0xff, 0xff, 0xff, 0xff] then break
    secret ← random 48
  if secret.size != 48 then fail "no random bytes"
  let ownData := ByteArray.mk #[0x46, 0x54, 0x4d, 0x44, 1, 1, 0, 0, 0, 0, 7, 0, 1, 1, 2, 0, 0x10, 0, 0x11, 0]
  let exchange := ByteArray.mk #[0x11, 0xe4, 0, 0, 0xff, 0xff, 0, 0] ++ (← random 32) ++ P384.publicHalf secret
    ++ ByteArray.mk #[20, 0] ++ ownData
  if exchange.size != 158 then fail "our key exchange message is not the length it should be"
  let answer ← plain exchange 0x64
  if answer.size < 138 then fail "the card's half of the exchange is too short"
  let opaqueSize := (get16 answer 136).toNat
  if answer.size != 138 + opaqueSize + 96 + 48 then
    fail s!"the card's half of the exchange is {answer.size} bytes with {opaqueSize} of its own data"
  let heartbeat := answer.get! 2
  let proving := answer.get! 6 &&& 7
  let slot := answer.get! 7 &&& 0x0f
  let session : UInt32 := (get16 answer 4) <<< 16 ||| 0xffff
  say s!"key exchange: the card's half: session {hex session.toNat}, heartbeat {heartbeat} s, asks us to prove ourselves in way {proving} with slot {slot}, {opaqueSize} bytes of its own data ({hexOf (answer.extract 138 (138 + opaqueSize))})"
  let signatureAt := 138 + opaqueSize
  let signature := answer.extract signatureAt (signatureAt + 96)
  let verify := answer.extract (signatureAt + 96) (signatureAt + 144)
  said := said ++ exchange ++ answer.extract 0 signatureAt
  if !Tls.Ecdsa.verify Tls.Ecdsa.p384 cardX cardY (Tls.Sha512.hash384 said)
      (Tls.natOf (signature.extract 0 48)) (Tls.natOf (signature.extract 48 96)) then
    fail "the card's signature on the exchange is not by the key in its certificate"
  say "key exchange: the card signed the exchange with the key in its last certificate"
  said := said ++ signature
  let some shared := P384.shared? secret (answer.extract 40 136) | fail "the card's half is not a point of the curve"
  let first := Tls.Sha512.hash384 said
  let handshake := Hkdf384.extract (zeros 48) shared
  let requestSecret := expand handshake 48 "req hs data" first
  let responseSecret := expand handshake 48 "rsp hs data" first
  if hmac384 (expand responseSecret 48 "finished") first != verify then
    fail "the card's check value is not what our keys give: the two sides do not share a secret"
  say "key exchange: both sides have the same secret"
  said := said ++ verify
  let (requestKey, requestSalt) := cipher requestSecret
  let (responseKey, responseSalt) := cipher responseSecret
  -- From here on messages are hidden, under keys for this part of the exchange.
  let mut sent : UInt64 := 0
  let mut received : UInt64 := 0
  let hidden (message : ByteArray) (sent received : UInt64) : IO ByteArray := do
    let (kind, record) ← link.exchange 1 (secure session requestKey requestSalt sent message)
    if kind != 1 then fail s!"an answer of kind {kind} where a secured one was expected"
    match reveal session responseKey responseSalt received record with
    | .ok answer =>
      if answer.size ≥ 4 && answer.get! 1 == 0x7f then
        fail s!"the card answered {hex (message.get! 1).toNat 2} with an error ({hex (answer.get! 2).toNat 2}, {hex (answer.get! 3).toNat 2})"
      pure answer
    | .error why => fail why
  -- What the card wants to ask us first, if it does.
  if proving == 2 || proving == 4 then
    let mut next ← if proving == 2 then hidden (ByteArray.mk #[0x11, 0xea, 0, 0]) sent received
      else hidden (ByteArray.mk #[0x11, 0xeb, 0, 0] ++ encapsulated (ByteArray.mk #[0x11, 0x81, 0, 0])) sent received
    sent := sent + 1
    received := received + 1
    for _ in [0:16] do
      if next.size < 4 then fail "an answer about what the card asks of us that is too short"
      let code := next.get! 1
      -- A request (0x6a), or an acknowledgement (0x6b) that may carry the next request.
      if code != 0x6a && code != 0x6b then fail s!"the card answered {hexOf (next.extract 0 4)} where it was to ask or acknowledge"
      if code == 0x6b && next.get! 3 != 1 then break
      if next.size ≤ 4 then break
      let request := next.extract 4 next.size
      say s!"key exchange: the card asks us {hexOf (request.extract 0 (min request.size 8))}"
      next ← hidden (ByteArray.mk #[0x11, 0xeb, next.get! 2, 0] ++ encapsulated request) sent received
      sent := sent + 1
      received := received + 1
  -- The finish: signed with the published key if the card asked, and vouched for with our key.
  let finishHead := ByteArray.mk #[0x11, 0xe5, if proving != 0 then 1 else 0, if slot == 0x0f then 0xff else slot]
  let mut finish := finishHead
  if proving != 0 then
    said := said ++ Tls.Sha512.hash384 SpdmConstants.ourCertificate
  said := said ++ finishHead
  if proving != 0 then
    let ours := Pss.sign SpdmConstants.modulus SpdmConstants.privateExponent (Tls.Sha512.hash384 said) (← random 48)
    finish := finish ++ ours
    said := said ++ ours
  let vouch := hmac384 (expand requestSecret 48 "finished") (Tls.Sha512.hash384 said)
  finish := finish ++ vouch
  said := said ++ vouch
  let finished ← hidden finish sent received
  if finished.size != 4 || finished.get! 0 != 0x11 || finished.get! 1 != 0x65 then
    fail s!"the card answered our finish with {hexOf (finished.extract 0 (min finished.size 8))}"
  said := said ++ finished
  say "key exchange: finished; the card took our signature"
  -- The keys from here on.
  let second := Tls.Sha512.hash384 said
  let master := Hkdf384.extract (expand handshake 48 "derived") (zeros 48)
  let (dataRequestKey, dataRequestSalt) := cipher (expand master 48 "req app data" second)
  let (dataResponseKey, dataResponseSalt) := cipher (expand master 48 "rsp app data" second)
  return { exported := (expand master 48 "exp master" second).extract 0 32, session,
           requestKey := dataRequestKey, requestSalt := dataRequestSalt,
           responseKey := dataResponseKey, responseSalt := dataResponseSalt,
           cardX, cardY, chain := Tls.Sha512.hash384 chain, chainBytes := chain }

/-- The card's measurements of what it runs, asked for inside the session with 32 bytes of our
choosing, and held to the card's signature with the key that signed the exchange. What the
measurements ought to be is not known here: that is for whoever reads them to hold against what
NVIDIA publishes for its firmware. -/
def measurements (keys : Keys) (nonce : ByteArray) (exchange : ByteArray → IO (UInt32 × ByteArray)) : IO (Measured × Keys) := do
  if nonce.size != 32 then fail "a nonce for measurements is 32 bytes"
  -- All of them, signed, from slot 0.
  let request := ByteArray.mk #[0x11, 0xe0, 0x01, 0xff] ++ nonce ++ ByteArray.mk #[0]
  let (kind, record) ← exchange (secure keys.session keys.requestKey keys.requestSalt keys.sent request)
  if kind != 1 then fail s!"an answer of kind {kind} where a secured one was expected"
  let answer ← match reveal keys.session keys.responseKey keys.responseSalt keys.received record with
    | .ok answer => pure answer
    | .error why => fail why
  let keys := { keys with sent := keys.sent + 1, received := keys.received + 1 }
  if answer.size ≥ 4 && answer.get! 1 == 0x7f then
    fail s!"the card answered the request for measurements with an error ({hex (answer.get! 2).toNat 2}, {hex (answer.get! 3).toNat 2})"
  if answer.size < 8 || answer.get! 0 != 0x11 || answer.get! 1 != 0x60 then
    fail s!"asked for measurements, the card answered {hexOf (answer.extract 0 (min answer.size 8))}"
  let length := (answer.get! 5).toNat + (answer.get! 6).toNat * 256 + (answer.get! 7).toNat * 65536
  if 8 + length + 32 + 2 > answer.size then fail "measurements longer than the answer they are in"
  let ownSize := (get16 answer (8 + length + 32)).toNat
  if answer.size != 8 + length + 32 + 2 + ownSize + 96 then
    fail s!"measurements in {answer.size} bytes, of which {length} of record and {ownSize} of the card's own data"
  let signed := request ++ answer.extract 0 (answer.size - 96)
  let signature := answer.extract (answer.size - 96) answer.size
  if !Tls.Ecdsa.verify Tls.Ecdsa.p384 keys.cardX keys.cardY (Tls.Sha512.hash384 signed)
      (Tls.natOf (signature.extract 0 48)) (Tls.natOf (signature.extract 48 96)) then
    fail "the card's signature on its measurements is not by the key in its certificate"
  return ({ record := answer.extract 8 (8 + length), blocks := (answer.get! 4).toNat, signed, signature }, keys)

/-- The measurements one to a line: its number, its kind, and the value. -/
def Measured.lines (m : Measured) : Array String := Id.run do
  let mut out := #[]
  let mut at_ := 0
  for _ in [0:m.blocks] do
    if at_ + 4 > m.record.size then break
    let size := (get16 m.record (at_ + 2)).toNat
    if at_ + 4 + size > m.record.size || size < 3 then break
    let value := m.record.extract (at_ + 7) (at_ + 4 + size)
    out := out.push s!"{m.record.get! at_}: kind {hex (m.record.get! (at_ + 4)).toNat 2}, {value.size} bytes: {hexOf (value.extract 0 (min value.size 48))}"
    at_ := at_ + 4 + size
  return out

/-- One of NVIDIA's keys: 32 bytes out of the exported secret, for a purpose named in plain letters. -/
def Keys.named (keys : Keys) (label : String) : ByteArray := Tls.Hkdf.expand keys.exported label.toUTF8 32

end Uniml.Gpu.Exchange
