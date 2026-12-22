import Uniml.Gpu.Start

/-! Reads the card's three firmware files with the code the image reads them with, as an ordinary
process, and says what it finds; and prints the two messages that are built before the firmware runs,
so that they can be set beside what the open Linux driver sends. A check of the reading that needs no
card.

    lake exe firmware-check fmc.bin bootloader.bin gsp.bin      (the files unpacked from .zst) -/

open Uniml.Gpu

def dump (b : ByteArray) : String :=
  String.join (b.toList.map fun x => hex x.toNat 2)

def main (args : List String) : IO UInt32 := do
  let [fmcPath, loaderPath, gspPath] := args | do IO.eprintln "usage: firmware-check fmc.bin bootloader.bin gsp.bin"; return 2
  let fmc ← IO.ofExcept (Fmc.parse (← IO.FS.readBinFile fmcPath))
  IO.println s!"first-stage image: {fmc.image.size} bytes, hash {dump (fmc.hash.extract 0 8)}.., key {fmc.publicKey.size}, signature {fmc.signature.size}"
  let loader ← IO.ofExcept (Loader.parse (← IO.FS.readBinFile loaderPath))
  IO.println s!"boot loader: {loader.image.size} bytes, code at {hex loader.codeOffset.toNat}, data at {hex loader.dataOffset.toNat}, manifest at {hex loader.manifestOffset.toNat}, version {loader.appVersion}"
  let gsp ← IO.FS.readBinFile gspPath
  let (tableAt, count, namesIndex) ← IO.ofExcept (elfTable (gsp.extract 0 64) gsp.size)
  let table := gsp.extract tableAt (tableAt + count * 64)
  let (namesAt, namesSize) := elfSection table namesIndex
  let names := gsp.extract namesAt (namesAt + namesSize)
  for name in [".fwimage", ".fwsignature_gh100", ".fwsignature_cc_gh100"] do
    let (at_, size) ← IO.ofExcept (elfFind table names gsp.size name)
    IO.println s!"firmware: {name} at {hex at_} for {size} bytes"
  -- A wrong byte is noticed.
  let bad := (← IO.FS.readBinFile fmcPath).set! 0x500 0x55
  match Fmc.parse bad with
  | .ok _ => IO.println "first-stage image with a byte changed: ACCEPTED, which is wrong"; return 1
  | .error why => IO.println s!"first-stage image with a byte changed: refused ({why})"
  let request := Fsp.request fmc 0x1000 0x2000 0x200000
  IO.println s!"request to the security processor: {request.size} bytes, begins {dump (request.extract 0 32)}"
  IO.println s!"settings: {settings.size} bytes: {dump settings}"
  IO.println s!"heap for a card of 95830 MiB: {heapBytes ((95830 : UInt64) <<< 20) >>> 20} MiB"
  return 0
