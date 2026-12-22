import Uniml.HwSecond
import Platform

/-! Looks for an NVIDIA graphics card among the PCI devices the firmware offers on the EFI target and
says what it finds, on the console: every device by its numbers; then, having claimed the card from the
firmware, its windows, the two registers by which such a card says what chip it is, and whether a page
of the memory shared with it holds what is put there.

It shows that a card passed through to a trust domain can be found, claimed and read through the
unikernel's `Kernel/Hw.lean` and `Uniml/HwSecond.lean` before a driver depends on it. It starts nothing on the card and writes to none of its
registers. Never in an image that serves anything.

    scripts/build-efi tdx gpu-probe && scripts/run-gpu gpu-probe -/

open Kernel

def say (line : String) : IO Unit := Platform.write (line ++ "\n").toUTF8

def hex (n : Nat) (digits : Nat := 4) : String :=
  let shown := Nat.toDigits 16 n
  String.ofList (List.replicate (digits - shown.length) '0' ++ shown)

def main : IO UInt32 := do
  let count ← Hw.devices
  say s!"gpu-probe: {count} PCI devices"
  let mut card : Option USize := none
  for i in [0:count.toNat] do
    let id ← Hw.config i.toUSize 0 4
    let kind ← Hw.config i.toUSize 8 4
    say s!"  {i}: vendor {hex (id &&& 0xffff).toNat} device {hex (id >>> 16).toNat} class {hex (kind >>> 8).toNat 6} revision {kind &&& 0xff}"
    -- NVIDIA's, and a display or 3D controller.
    if id &&& 0xffff == 0x10de && kind >>> 24 == 0x03 then card := some i.toUSize
  let some index := card | do say "gpu-probe: no NVIDIA card (vendor 10de, class 03)"; return 1
  let command ← Hw.config index 4 2
  say s!"gpu-probe: device {index}, command {hex command.toNat}"
  -- Its six address ranges as its configuration has them, before the firmware is asked.
  for bar in [0:6] do
    let raw ← Hw.config index (0x10 + 4 * bar).toUInt32 4
    say s!"  range {bar} in configuration: {hex raw.toNat 8}"
  -- Claimed as the second device, as a driver beside a network card would, with as much shared memory
  -- as the card's firmware image and queues will want.
  let arena : USize := 256 * 1024 * 1024
  let before ← Hw.ticks
  if !(← Hw.claimSecond index arena) then say "gpu-probe: the card could not be claimed"; return 1
  say s!"gpu-probe: claimed as the second device, {arena} bytes shared, in {(← Hw.ticks) - before} ticks"
  let windows ← Hw.windowsSecond
  for w in windows do
    if w.size != 0 then say s!"  window at {hex w.base.toNat 12}: {w.size} bytes"
  let some registers := windows[0]? | do say "gpu-probe: no windows"; return 1
  if registers.size < 0x1000 then say "gpu-probe: the first window is too small to be the card's registers"; return 1
  -- What chip it is: the register every NVIDIA card has had at 0, and the one newer cards have at a00.
  let boot0 ← Hw.read registers.base 4
  let boot42 ← Hw.read (registers.base + 0xa00) 4
  say s!"  boot register 0: {hex boot0.toNat 8} (chip {hex ((boot0 >>> 20) &&& 0x1ff).toNat 3}, revision {hex (boot0 &&& 0xff).toNat 2})"
  say s!"  boot register 42: {hex boot42.toNat 8}"
  -- Read again, a hundred times, to see that it is steady and what a read costs.
  let before ← Hw.ticks
  let mut steady := true
  for _ in [0:100] do
    if (← Hw.read registers.base 4) != boot0 then steady := false
  let after ← Hw.ticks
  say s!"  a hundred more reads: {if steady then "the same" else "NOT the same"}, {(after - before) / 100} ticks each"
  -- The shared memory: all of it handed out, and its first and last pages written and read back.
  let whole ← Hw.allocSecond arena
  if whole == 0 then say "gpu-probe: no shared memory"; return 1
  if (← Hw.allocSecond 4096) != 0 then say "gpu-probe: more shared memory was handed out than there is"; return 1
  let pattern := ByteArray.mk ((Array.range 64).map fun i => (i * 7 + 1).toUInt8)
  let last := whole + arena.toUInt64 - 4096
  Hw.store (whole + 100) pattern
  Hw.store (last + 4032) pattern
  let front ← Hw.load (whole + 100) 64
  let back ← Hw.load (last + 4032) 64
  say s!"  shared memory at {hex whole.toNat 12}: {if front == pattern && back == pattern then "holds what is put there, first page and last" else "does NOT hold what is put there"}"
  say "gpu-probe: done"
  return 0
