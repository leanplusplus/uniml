import Tls.Sha512

/-! HMAC and HKDF over SHA-384 (RFC 2104, RFC 5869): what the card's key exchange derives its keys
with. Keys pass through here; nothing is done with them but hashing. The SHA-384 is the unikernel's
own (`Tls/Sha512.lean`). -/

namespace Uniml.Crypto

/-- SHA-384 works on blocks of this many bytes, and gives this many. -/
def block384 : Nat := 128
def size384 : Nat := 48

/-- HMAC-SHA-384 of `message` under `key`. -/
def hmac384 (key message : ByteArray) : ByteArray :=
  let key := if key.size > block384 then Tls.Sha512.hash384 key else key
  let block := key ++ ByteArray.mk (Array.replicate (block384 - key.size) 0)
  let inner := ByteArray.mk (block.data.map (· ^^^ 0x36))
  let outer := ByteArray.mk (block.data.map (· ^^^ 0x5c))
  Tls.Sha512.hash384 (outer ++ Tls.Sha512.hash384 (inner ++ message))

namespace Hkdf384

/-- A key of fixed length out of whatever there is to make one from. -/
def extract (salt material : ByteArray) : ByteArray := hmac384 salt material

/-- `length` bytes out of a key, for the purpose `info` names: at most 255 blocks of 48. -/
def expand (key info : ByteArray) (length : Nat) : ByteArray :=
  go key info length 1 ByteArray.empty ByteArray.empty (length / size384 + 1)
where
  go (key info : ByteArray) (length : Nat) (counter : UInt8) (last out : ByteArray) : Nat → ByteArray
    | 0 => out.extract 0 length
    | fuel + 1 =>
      if out.size ≥ length then out.extract 0 length
      else
        let next := hmac384 key ((last ++ info).push counter)
        go key info length (counter + 1) next (out ++ next) fuel

end Hkdf384
end Uniml.Crypto
