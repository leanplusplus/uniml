import Tls.Rsa
import Tls.Sha512

/-! An RSA signature made, in the PSS form (RFC 8017, 8.1.1 and 9.1.1) with SHA-384 throughout.

The card's key exchange asks whoever starts the card for one, made with a key whose private half
NVIDIA publishes in its driver's source (`Uniml/Gpu/SpdmConstants.lean`). So the key is no secret
and nothing here treats it as one: the numbers are `Nat`s and nothing is done about time. This must
not be used with a key that is a secret. -/

namespace Uniml.Crypto.Pss

/-- MGF1 with SHA-384: `length` bytes spun out of `seed`. -/
def mgf1 (seed : ByteArray) (length : Nat) : ByteArray :=
  ((List.range (length / 48 + 1)).foldl (fun out i =>
    out ++ Tls.Sha512.hash384 (seed ++ Tls.bytesOf i 4)) ByteArray.empty).extract 0 length

/-- The signature over a 48-byte `digest` with a 48-byte `salt`, under a key given as its modulus and
private exponent, most significant byte first. As long as the modulus, whose top bit must be set. -/
def sign (modulus exponent digest salt : ByteArray) : ByteArray :=
  let size := modulus.size
  let zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
  let h := Tls.Sha512.hash384 (zeros 8 ++ digest ++ salt)
  let block := (zeros (size - salt.size - 48 - 2)).push 1 ++ salt
  let mask := mgf1 h block.size
  let masked := ByteArray.mk ((Array.range block.size).map fun i =>
    (block.get! i ^^^ mask.get! i) &&& (if i == 0 then 0x7f else 0xff))
  let encoded := (masked ++ h).push 0xbc
  Tls.bytesOf (Tls.powerMod (Tls.natOf encoded) (Tls.natOf exponent) (Tls.natOf modulus)) size

end Uniml.Crypto.Pss
