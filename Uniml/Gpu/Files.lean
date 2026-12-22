import Uniml.Gpu.Bytes

/-! # The card's firmware files, read

Three files start an H100: a small first-stage image the card's own security processor checks and runs
(`fmc`), a boot loader, and the firmware proper (`gsp`, sixty megabytes). They are NVIDIA's, signed by
NVIDIA, and it is the card that checks the signatures, not this program. What is here only finds the
parts in them: every offset and length is checked against the file before it is used, and a file that
does not fit is refused with the reason.

The layouts are those the open Linux driver reads (nouveau: `gsp/gh100.c`, `gsp/rm/r535/gsp.c`). -/

namespace Uniml.Gpu

/-! ## The checksum the first-stage image's parts carry -/

def crcEntry (n : Nat) : UInt32 := Id.run do
  let mut c : UInt32 := n.toUInt32
  for _ in [0:8] do
    c := if c &&& 1 == 1 then (c >>> 1) ^^^ (0xedb88320 : UInt32) else c >>> 1
  return c

def crcTable : Array UInt32 := (Array.range 256).map crcEntry

/-- CRC-32 as Ethernet and zip have it, of `len` bytes from `start`. -/
def crc32 (b : ByteArray) (start len : Nat) : UInt32 := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [start:start + len] do
    c := crcTable[((c ^^^ (get8 b i).toUInt32) &&& 0xff).toNat]! ^^^ (c >>> 8)
  return c ^^^ 0xffffffff

/-- Whether the bytes of `b` from `at_` on are `name` and then a zero. -/
def nameAt (b : ByteArray) (at_ : Nat) (name : String) : Bool :=
  let want := name.toUTF8
  at_ + want.size < b.size && get8 b (at_ + want.size) == 0 &&
    (List.range want.size).all fun i => get8 b (at_ + i) == get8 want i

/-! ## The first-stage image -/

/-- The first-stage image and what the card's security processor checks it with. -/
structure Fmc where
  /-- 48 bytes. -/
  hash : ByteArray
  /-- 384 bytes. -/
  publicKey : ByteArray
  /-- 384 bytes. -/
  signature : ByteArray
  image : ByteArray

/-- The 52 bytes such a file must begin with: a 32-bit ELF header naming six section headers that
follow it at once, the second of them the names. -/
def fmcHeader : ByteArray := ByteArray.mk #[
  0x7f, 0x45, 0x4c, 0x46, 1, 1, 1, 0,  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0,
  52, 0, 0, 0, 0, 0, 0, 0,  52, 0, 0, 0,  0, 0, 40, 0,  6, 0, 1, 0]

def Fmc.parse (file : ByteArray) : Except String Fmc := do
  let sections := 6
  let first := 52 + sections * 40
  if file.size < first then throw "first-stage image: shorter than its headers"
  if file.extract 0 52 != fmcHeader then throw "first-stage image: not the header expected"
  let field (i at_ : Nat) : Nat := (get32 file (52 + i * 40 + at_)).toNat
  -- Each section a kind it may be, inside the file, and with the checksum its header gives.
  for i in [1:sections] do
    let kind := field i 4
    let flags := field i 8
    let offset := field i 16
    let size := field i 20
    let sum := field i 28
    if i == 1 && (kind != 3 || flags != 0x20) then throw "first-stage image: the names are not a table of names"
    if i != 1 && (kind != 1 || flags != 0xfff00102) then throw s!"first-stage image: section {i} is of no kind expected"
    if offset < first || offset + size > file.size then throw s!"first-stage image: section {i} is not inside the file"
    if sum != 0 && (crc32 file offset size).toNat != sum then throw s!"first-stage image: section {i} fails its checksum"
  let names := file.extract (field 1 16) (field 1 16 + field 1 20)
  let find (name : String) (want : Option Nat) : Except String ByteArray := do
    for i in [1:sections] do
      if nameAt names (field i 0) name then
        let size := field i 20
        if let some n := want then
          if size != n then throw s!"first-stage image: {name} is {size} bytes, not {n}"
        return file.extract (field i 16) (field i 16 + size)
    throw s!"first-stage image: no section {name}"
  let image ← find "image" none
  if image.isEmpty then throw "first-stage image: the image is empty"
  return { hash := ← find "hash" (some 48), publicKey := ← find "publickey" (some 384),
           signature := ← find "signature" (some 384), image }

/-! ## The boot loader -/

/-- The boot loader's bytes and where its parts begin in them. -/
structure Loader where
  image : ByteArray
  codeOffset : UInt32
  dataOffset : UInt32
  manifestOffset : UInt32
  appVersion : UInt32

def Loader.parse (file : ByteArray) : Except String Loader := do
  if file.size < 24 then throw "boot loader: shorter than its header"
  if get32 file 0 != 0x10de then throw "boot loader: not the header expected"
  let described := (get32 file 12).toNat
  let offset := (get32 file 16).toNat
  let size := (get32 file 20).toNat
  -- The description is 21 words: among them where the code, the data and the manifest begin.
  if described + 84 > file.size then throw "boot loader: its description is not inside the file"
  if size == 0 || offset + size > file.size then throw "boot loader: its image is not inside the file"
  return { image := file.extract offset (offset + size),
           appVersion := get32 file (described + 28), manifestOffset := get32 file (described + 32),
           dataOffset := get32 file (described + 40), codeOffset := get32 file (described + 48) }

/-! ## The firmware proper

Sixty megabytes, so it is never held whole: it lies in memory shared with the card, and what is read
here is its header, its table of sections and their names, each fetched by whoever calls. -/

/-- From the first 64 bytes of a 64-bit ELF file `length` bytes long: where its table of sections is,
how many there are, and which holds the names. -/
def elfTable (header : ByteArray) (length : Nat) : Except String (Nat × Nat × Nat) := do
  if header.size < 64 then throw "firmware: shorter than its header"
  if get32 header 0 != 0x464c457f || get8 header 4 != 2 || get8 header 5 != 1 then
    throw "firmware: not a 64-bit ELF file"
  let offset := (get64 header 0x28).toNat
  let each := (get16 header 0x3a).toNat
  let count := (get16 header 0x3c).toNat
  let names := (get16 header 0x3e).toNat
  if each != 64 || count == 0 || count > 64 || names ≥ count then throw "firmware: a table of sections of no shape expected"
  if offset + count * 64 > length then throw "firmware: its table of sections is not inside the file"
  return (offset, count, names)

/-- Where section `i` lies in the file and how long it is, from the table. -/
def elfSection (table : ByteArray) (i : Nat) : Nat × Nat :=
  ((get64 table (i * 64 + 24)).toNat, (get64 table (i * 64 + 32)).toNat)

/-- The section called `name`: where it lies in a file `length` bytes long, and how long it is. -/
def elfFind (table names : ByteArray) (length : Nat) (name : String) : Except String (Nat × Nat) := do
  for i in [0:table.size / 64] do
    if nameAt names (get32 table (i * 64)).toNat name then
      let (offset, size) := elfSection table i
      if offset + size > length then throw s!"firmware: section {name} is not inside the file"
      return (offset, size)
  throw s!"firmware: no section {name}"

end Uniml.Gpu
