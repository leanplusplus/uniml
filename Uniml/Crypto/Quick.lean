import Uniml.Crypto.Gcm

/-! AES-256 in Galois/Counter Mode on the processor's own instructions

`Gcm.lean` is the mode in Lean alone, with no table and no instruction of the processor's but the
ordinary ones. It takes some tens of microseconds a block, which is too slow for anything but a few
messages. This is the same mode with its two inner loops done by the processor's instructions for
AES and for multiplying without carries (`boot/cipher.c`): laying the key stream over bytes, and
taking the tag's running value through bytes. Everything else is here: the round keys (from
`Aes.schedule`), which counter, what is hashed and in what order, and the comparison of the tag.

`encrypt` and `decrypt?` use the instructions where the processor has them and `Gcm.lean` where it
does not, so they can be called without asking. `lake exe crypto-check` holds the two to each
other. -/

namespace Uniml.Crypto.Quick

@[extern "uniml_cipher_there"]
private opaque asked (u : Unit) : Bool

/-- Whether the processor has the instructions. -/
def there : Bool := asked ()

/-- `data` with the key stream from counter `first` on laid over it. `keys` is the fifteen round
keys one after another, `nonce` is 12 bytes. -/
@[extern "uniml_aes_ctr"]
opaque stream (keys : @& ByteArray) (nonce : @& ByteArray) (first : UInt32) (data : ByteArray) : ByteArray

/-- The tag's running value `y` taken on through `data`, a short last piece filled out with zeros. -/
@[extern "uniml_ghash"]
opaque hashed (h : @& ByteArray) (y : @& ByteArray) (data : @& ByteArray) : ByteArray

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- The fifteen round keys of a 32-byte key, one after another. -/
def roundKeys (key : ByteArray) : ByteArray :=
  (Aes.schedule key).foldl (fun out k => Aes.Block.push out k) (ByteArray.emptyWithCapacity 240)

/-- A length in bits as eight bytes, most significant first. -/
def bits (bytes : Nat) : ByteArray :=
  ByteArray.mk ((Array.range 8).map fun i => ((8 * bytes) >>> (8 * (7 - i))).toUInt8)

/-- The tag for hidden bytes and the data beside them. -/
def tag (keys nonce aad hidden : ByteArray) : ByteArray :=
  let h := stream keys (zeros 12) 0 (zeros 16)
  let y := hashed h (hashed h (hashed h (zeros 16) aad) hidden) (bits aad.size ++ bits hidden.size)
  stream keys nonce 1 y

/-- `plain` sealed under a 32-byte `key` and a 12-byte `nonce`: the hidden bytes and the 16-byte tag. -/
def encrypt (key nonce aad plain : ByteArray) : ByteArray × ByteArray :=
  if !there || key.size != 32 || nonce.size != 12 then Gcm.encrypt key nonce aad plain else
  let keys := roundKeys key
  let hidden := stream keys nonce 2 plain
  (hidden, tag keys nonce aad hidden)

/-- What was sealed, if the tag is right; nothing if it is not. -/
def decrypt? (key nonce aad hidden tag_ : ByteArray) : Option ByteArray :=
  if !there then Gcm.decrypt? key nonce aad hidden tag_ else
  if key.size != 32 || nonce.size != 12 || tag_.size != 16 then none else
  let keys := roundKeys key
  let right := tag keys nonce aad hidden
  -- Every byte is compared, whatever the earlier ones were.
  let differ := (List.range 16).foldl (fun d i => d ||| (right.get! i ^^^ tag_.get! i)) (0 : UInt8)
  if differ == 0 then some (stream keys nonce 2 hidden) else none

end Uniml.Crypto.Quick
