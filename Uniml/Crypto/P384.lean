import Init.Data.CT

/-! The key exchange on the curve P-384 (FIPS 186-4, SP 800-56A): a public half made from a secret
number, and the secret two parties share from one's secret number and the other's public half. It is
the exchange the card's firmware does.

The secret number is never a `Nat` and never decides a branch or an address. A number modulo the
curve's prime is fourteen limbs of 28 bits in machine words, kept in Montgomery's form so that a
product is reduced without a division. Points are added and doubled with the formulas of Renes,
Costello and Batina (2016, algorithms 4 and 6), which have no special cases: the same operations for
every pair of points, the point at infinity among them. The multiplication of a point by the secret
number doubles and adds for every bit and keeps one of the two results under a mask.

What is public is treated as public: the other party's half is checked to be on the curve with
ordinary comparisons, and the power that inverts is a fixed number whose bits are followed.

`crypto-check` holds this to an independent implementation on two keys. -/

namespace Uniml.Crypto.P384

/-- A number modulo the prime: fourteen limbs of 28 bits, least first, below the prime. -/
abbrev Fe := Array UInt64

def mask : UInt64 := 0xfffffff

private def unhex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  let cs := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!)
  return out

/-- The limbs of 48 bytes, most significant byte first. Which bits go to which limb is fixed. -/
def ofBytes (b : ByteArray) : Fe := Id.run do
  let mut out : Fe := Array.mkEmpty 14
  let mut acc : UInt64 := 0
  let mut bits : UInt64 := 0
  for i in [0:48] do
    acc := acc ||| ((b.get! (47 - i)).toUInt64 <<< bits)
    bits := bits + 8
    if bits ≥ 28 then
      out := out.push (acc &&& mask)
      acc := acc >>> 28
      bits := bits - 28
  return out.push acc

/-- 48 bytes, most significant first, of limbs below the prime. -/
def toBytes (a : Fe) : ByteArray := Id.run do
  let mut low := ByteArray.emptyWithCapacity 52
  let mut acc : UInt64 := 0
  let mut bits : UInt64 := 0
  for i in [0:14] do
    acc := acc ||| (a[i]! <<< bits)
    bits := bits + 28
    for _ in [0:4] do
      if bits ≥ 8 then
        low := low.push acc.toUInt8
        acc := acc >>> 8
        bits := bits - 8
  return ByteArray.mk ((Array.range 48).map fun i => low.get! (47 - i))

/-- The prime, 2^384 - 2^128 - 2^96 + 2^32 - 1. -/
def prime : Fe := ofBytes (unhex "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff")

/-- Constant-time masked word selection protected by `CT.barrier64`. -/
@[secret, inline] def ctMaskSelect (take a b : UInt64) : UInt64 :=
  CT.select64 (CT.barrier64 take) a b

/-- Fixed-size `@[secret]` 384-bit ephemeral scalar (48 B, stack-allocatable, deterministic wipe). -/
@[secret]
structure SecretScalar384 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  w4 : UInt64
  w5 : UInt64

namespace SecretScalar384

@[secret] def ctEq (a b : @& SecretScalar384) : UInt64 :=
  CT.isZero64
    ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1) ||| (a.w2 ^^^ b.w2) |||
     (a.w3 ^^^ b.w3) ||| (a.w4 ^^^ b.w4) ||| (a.w5 ^^^ b.w5))

@[secret] def consumeWipe (a : @* SecretScalar384) : UInt64 :=
  CT.isZero64 (a.w0 ||| a.w1 ||| a.w2 ||| a.w3 ||| a.w4 ||| a.w5)

@[secret] def tempStackEq (a b : @& SecretScalar384) : UInt64 :=
  let d : @* SecretScalar384 :=
    ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4, a.w5 ^^^ b.w5⟩
  CT.isZero64 (d.w0 ||| d.w1 ||| d.w2 ||| d.w3 ||| d.w4 ||| d.w5)

end SecretScalar384

/-- `r`, below twice the prime, brought below the prime: the prime is taken off, and which of the
two is kept is chosen under a mask. -/
def settle (r : Fe) : Fe := Id.run do
  let mut less : Fe := Array.mkEmpty 14
  let mut borrow : UInt64 := 0
  for i in [0:14] do
    let v : UInt64 := r[i]! - prime[i]! - borrow
    less := less.push (v &&& mask)
    borrow := v >>> 63
  let keep : UInt64 := 0 - borrow
  return (Array.range 14).map fun i => ctMaskSelect keep r[i]! less[i]!

def add (a b : Fe) : Fe := Id.run do
  let mut out : Fe := Array.mkEmpty 14
  let mut carry : UInt64 := 0
  for i in [0:14] do
    let v : UInt64 := a[i]! + b[i]! + carry
    out := out.push (v &&& mask)
    carry := v >>> 28
  return settle out

def sub (a b : Fe) : Fe := Id.run do
  let mut less : Fe := Array.mkEmpty 14
  let mut borrow : UInt64 := 0
  for i in [0:14] do
    let v : UInt64 := a[i]! - b[i]! - borrow
    less := less.push (v &&& mask)
    borrow := v >>> 63
  -- Under zero: the prime is added back, and the carry out of the top is what was borrowed.
  let back : UInt64 := 0 - borrow
  let mut out : Fe := Array.mkEmpty 14
  let mut carry : UInt64 := 0
  for i in [0:14] do
    let v : UInt64 := less[i]! + (prime[i]! &&& back) + carry
    out := out.push (v &&& mask)
    carry := v >>> 28
  return out

/-- The product of two numbers in Montgomery's form, in that form: `a * b / 2^392` modulo the prime.
The prime is one less than a multiple of 2^28, so the multiple of it that clears a limb is that limb
itself. A column gathers at most 28 products of two 28-bit limbs and a carry, which fits a word. -/
def mul (a b : Fe) : Fe := Id.run do
  let mut t : Array UInt64 := Array.replicate 28 0
  for i in [0:14] do
    let ai := a[i]!
    for j in [0:14] do
      t := t.modify (i + j) (· + ai * b[j]!)
  for i in [0:14] do
    let m : UInt64 := t[i]! &&& mask
    for j in [0:14] do
      t := t.modify (i + j) (· + m * prime[j]!)
    let up : UInt64 := t[i]! >>> 28
    t := t.modify (i + 1) (· + up)
  let mut out : Fe := Array.mkEmpty 14
  let mut carry : UInt64 := 0
  for i in [14:28] do
    let v : UInt64 := t[i]! + carry
    out := out.push (v &&& mask)
    carry := v >>> 28
  return settle out

/-- 2^392 modulo the prime: one, in Montgomery's form. -/
def one : Fe := ofBytes (unhex "0000000000000000000000000000000000000000000000000000000000000100000000ffffffffffffffff0000000100")

/-- 2^784 modulo the prime: what a plain number is multiplied by to put it in Montgomery's form. -/
def r2 : Fe := ofBytes (unhex "00000000000000000000000000010000000200000000fffffffe000000000000000200000000fffffffe000000010000")

def plainOne : Fe := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def zero : Fe := Array.replicate 14 0

def enter (a : Fe) : Fe := mul a r2
def leave (a : Fe) : Fe := mul a plainOne

/-- The curve's constant `b`, in Montgomery's form. -/
def curveB : Fe := enter (ofBytes (unhex "b3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef"))

/-- The inverse: the power prime - 2, a fixed public number whose bits are followed. -/
def invert (a : Fe) : Fe := Id.run do
  let power := unhex "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000fffffffd"
  let mut r := one
  for i in [0:384] do
    r := mul r r
    if (power.get! (i / 8) >>> (7 - i % 8).toUInt8) &&& 1 == 1 then r := mul r a
  return r

/-- A point `(x / z, y / z)`, coordinates in Montgomery's form; `z = 0` is the point at infinity. -/
structure Point where
  x : Fe
  y : Fe
  z : Fe

def infinity : Point := ⟨zero, one, zero⟩

/-- The sum of two points, whatever they are. -/
def Point.plus (p q : Point) : Point :=
  let t0 := mul p.x q.x
  let t1 := mul p.y q.y
  let t2 := mul p.z q.z
  let t3 := mul (add p.x p.y) (add q.x q.y)
  let t3 := sub t3 (add t0 t1)
  let t4 := mul (add p.y p.z) (add q.y q.z)
  let t4 := sub t4 (add t1 t2)
  let x3 := mul (add p.x p.z) (add q.x q.z)
  let y3 := sub x3 (add t0 t2)
  let z3 := mul curveB t2
  let x3 := sub y3 z3
  let z3 := add x3 x3
  let x3 := add x3 z3
  let z3 := sub t1 x3
  let x3 := add t1 x3
  let y3 := mul curveB y3
  let t1 := add t2 t2
  let t2 := add t1 t2
  let y3 := sub (sub y3 t2) t0
  let t1 := add y3 y3
  let y3 := add t1 y3
  let t1 := add t0 t0
  let t0 := sub (add t1 t0) t2
  let t1 := mul t4 y3
  let t2 := mul t0 y3
  let y3 := add (mul x3 z3) t2
  let x3 := sub (mul t3 x3) t1
  let z3 := add (mul t4 z3) (mul t3 t0)
  ⟨x3, y3, z3⟩

/-- A point added to itself. -/
def Point.twice (p : Point) : Point :=
  let t0 := mul p.x p.x
  let t1 := mul p.y p.y
  let t2 := mul p.z p.z
  let t3 := mul p.x p.y
  let t3 := add t3 t3
  let z3 := mul p.x p.z
  let z3 := add z3 z3
  let y3 := sub (mul curveB t2) z3
  let x3 := add y3 y3
  let y3 := add x3 y3
  let x3 := sub t1 y3
  let y3 := add t1 y3
  let y3 := mul x3 y3
  let x3 := mul x3 t3
  let t3 := add t2 t2
  let t2 := add t2 t3
  let z3 := sub (sub (mul curveB z3) t2) t0
  let t3 := add z3 z3
  let z3 := add z3 t3
  let t3 := add t0 t0
  let t0 := sub (add t3 t0) t2
  let t0 := mul t0 z3
  let y3 := add y3 t0
  let t0 := mul p.y p.z
  let t0 := add t0 t0
  let z3 := mul t0 z3
  let x3 := sub x3 z3
  let z3 := mul t0 t1
  let z3 := add z3 z3
  let z3 := add z3 z3
  ⟨x3, y3, z3⟩

/-- `a` where `take` is all ones, `b` where it is zero. -/
@[inline] def choose (take : UInt64) (a b : Fe) : Fe :=
  (Array.range 14).map fun i => ctMaskSelect take a[i]! b[i]!

/-- A point times a secret number of 48 bytes, most significant first: for every bit a doubling and an
addition, and the sum kept or dropped under a mask made from the bit. -/
def Point.times (p : Point) (secret : ByteArray) : Point := Id.run do
  let mut r := infinity
  for i in [0:384] do
    r := r.twice
    let sum := r.plus p
    let bit : UInt64 := ((secret.get! (i / 8)).toUInt64 >>> (7 - i % 8).toUInt64) &&& 1
    let take : UInt64 := 0 - bit
    r := ⟨choose take sum.x r.x, choose take sum.y r.y, choose take sum.z r.z⟩
  return r

/-- The two plain coordinates of a point that is not the point at infinity, 96 bytes. -/
def Point.bytes (p : Point) : ByteArray :=
  let inverse := invert p.z
  toBytes (leave (mul p.x inverse)) ++ toBytes (leave (mul p.y inverse))

/-- The curve's base point. -/
def base : Point :=
  ⟨enter (ofBytes (unhex "aa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7")),
   enter (ofBytes (unhex "3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f")),
   one⟩

/-- Whether 48 public bytes are a number below the prime. -/
def below (b : ByteArray) : Bool :=
  let primeBytes := toBytes prime
  -- The first byte that differs decides. These are public.
  match (List.range 48).find? (fun i => b.get! i != primeBytes.get! i) with
  | some i => b.get! i < primeBytes.get! i
  | none => false

/-- The point with the 96 public bytes of coordinates given, if they are below the prime and on the
curve `y² = x³ - 3x + b`. -/
def point? (bytes : ByteArray) : Option Point :=
  if bytes.size != 96 then none else
  let xb := bytes.extract 0 48
  let yb := bytes.extract 48 96
  if !below xb || !below yb then none else
  let x := enter (ofBytes xb)
  let y := enter (ofBytes yb)
  let three := add (add x x) x
  let right := add (sub (mul (mul x x) x) three) curveB
  if toBytes (mul y y) == toBytes right then some ⟨x, y, one⟩ else none

/-- Whether a point is the point at infinity. Asked only of results that are about to be refused. -/
def Point.isInfinity (p : Point) : Bool := toBytes p.z == toBytes zero

/-- The public half of a secret number of 48 bytes: 96 bytes. The number must be between 1 and the
curve's order less one; whoever draws it sees to that. -/
def publicHalf (secret : ByteArray) : ByteArray := (base.times secret).bytes

/-- What two parties share: the first coordinate, 48 bytes, of the other's public half times our
secret number. Nothing if the other's half is not a point of the curve. -/
def shared? (secret other : ByteArray) : Option ByteArray :=
  if secret.size != 48 then none else
  match point? other with
  | none => none
  | some p =>
    let r := p.times secret
    if r.isInfinity then none else some (r.bytes.extract 0 48)

end Uniml.Crypto.P384
