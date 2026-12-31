import Secret
import Tls.X25519
import Tls.ChaCha20
import Tls.Poly1305
import Uniml.Crypto.Aes
import Uniml.Crypto.Gcm
import Uniml.Crypto.P384

def main : IO UInt32 := do
  -- Secret.lean (3)
  let x := Secret.selectBit 1 11 22
  let y := Secret.selectMask 0xFFFFFFFFFFFFFFFF 33 44
  let eq := Secret.ctEq4 1 2 3 4 1 2 3 4
  -- Tls.X25519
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
  -- Tls.ChaCha20
  let rot := Tls.ChaCha20.rotl 0x12345678 7
  let cInit : @* Tls.ChaCha20.Words :=
    ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11⟩
  let cWork : @* Tls.ChaCha20.Words :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let cDr := Tls.ChaCha20.doubleRound cWork
  let cAdd := Tls.ChaCha20.addWords cDr cInit
  let cw := Tls.ChaCha20.blockWords cAdd
  -- Tls.Poly1305
  let acc0 : @* Tls.Poly1305.Acc := ⟨0, 0, 0, 0, 0⟩
  let accR : @* Tls.Poly1305.Acc := ⟨3, 4, 5, 6, 7⟩
  let acc1 := Tls.Poly1305.step acc0 1 2 0x1000000 accR
  let acc2 := Tls.Poly1305.finalize acc1
  -- Uniml.Crypto.Aes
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
  let cwa := Uniml.Crypto.Aes.SecretBlock.consumeWipe bf
  -- Uniml.Crypto.Gcm
  let w0 : @* Uniml.Crypto.Gcm.Wide := ⟨1, 2⟩
  let w1 : @* Uniml.Crypto.Gcm.Wide := ⟨3, 4⟩
  let wt := Uniml.Crypto.Gcm.times w0 w1
  let weq := Uniml.Crypto.Gcm.Wide.ctEq wt w0
  let ww := Uniml.Crypto.Gcm.Wide.consumeWipe wt
  -- Uniml.Crypto.P384
  let pm := Uniml.Crypto.P384.ctMaskSelect 0xFFFFFFFFFFFFFFFF 11 22
  let s0 : @* Uniml.Crypto.P384.SecretScalar384 := ⟨1, 2, 3, 4, 5, 6⟩
  let s1 : @* Uniml.Crypto.P384.SecretScalar384 := ⟨1, 2, 3, 4, 5, 7⟩
  let seq := Uniml.Crypto.P384.SecretScalar384.ctEq s0 s1
  let steq := Uniml.Crypto.P384.SecretScalar384.tempStackEq s0 s1
  let sw := Uniml.Crypto.P384.SecretScalar384.consumeWipe s0
  let _ := (x, y, eq, fe9, rot, cw, acc2, tr, cwa, weq, ww, pm, seq, steq, sw)
  return 0
