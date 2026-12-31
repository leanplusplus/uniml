import Kernel.Hw
import Kernel.Virtq
import Kernel.Efi
import Uniml.HwBlock

/-! # Read-only modern Virtio-PCI block driver (`virtio-blk`)

Polled, split-virtqueue, zero-interrupt reader for streaming flat model weight files attached via
QEMU `-drive if=none,format=raw,readonly=on -device virtio-blk-pci,disable-legacy=on,iommu_platform=on`.

Uses a 64-entry queue with up to 16 pipelined 3-descriptor read chains (16-byte request header,
up to 1 MiB data slice into a single contiguous 16 MiB DMA buffer, and 1-byte status trailer) so a
full 16 MiB chunk completes in a single doorbell notify and a single `Hw.load` copy out of shared
memory. Negotiates `VIRTIO_F_VERSION_1` (plus `VIRTIO_F_ACCESS_PLATFORM` when offered for TDX and
`VIRTIO_BLK_F_RO` when offered), clearing all optional features (`INDIRECT_DESC`, `EVENT_IDX`, etc.).

The host controls shared DMA memory: `used.idx`, descriptor IDs, `used.len`, and status bytes are
all bounds-checked before the chunk is accepted. -/

namespace Uniml.VirtioBlk

open Kernel

/-- Maximum bytes per individual `virtio-blk` request (1 MiB). -/
def reqBytes : Nat := 1 <<< 20

/-- Maximum pipelined 3-descriptor requests per notify (`16 * 3 = 48 <= 64`). -/
def maxInFlight : Nat := 16

/-- Maximum bytes returned by a single `readChunk` call (16 MiB). -/
def maxChunkBytes : Nat := maxInFlight * reqBytes

/-- Shared DMA arena size requested from `boot/hw.c` (20 MiB; limit is 32 MiB). -/
def arenaBytes : Nat := 20 * 1024 * 1024

private def sectorSize : Nat := 512
private def reqSlotStride : Nat := 64
private def statusSlotStride : Nat := 64
private def defaultTimeoutMs : Nat := 15000

/-- Parsed Virtio-PCI vendor-specific capability locations (`cap_id = 0x09`). -/
structure Parts where
  hasCommon : Bool := false
  commonBar : UInt8 := 0
  commonOff : UInt32 := 0
  hasTell : Bool := false
  tellBar : UInt8 := 0
  tellOff : UInt32 := 0
  multiplier : UInt32 := 0
  hasOwn : Bool := false
  ownBar : UInt8 := 0
  ownOff : UInt32 := 0
  deriving Inhabited

/-- Live state of an opened read-only `virtio-blk` device. -/
structure VirtioBlk where
  slot : Nat
  qSize : Nat
  inFlight : Nat
  capacitySectors : Nat
  capacityBytes : Nat
  notifyAddr : UInt64
  descBase : UInt64
  availBase : UInt64
  usedBase : UInt64
  reqBase : UInt64
  statusBase : UInt64
  dataBase : UInt64
  availIdx : UInt16 := 0
  lastUsedIdx : UInt16 := 0
  deriving Inhabited

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError s!"virtio-blk: {msg}")

private def parts (index : USize) : BaseIO Parts := do
  let mut found : Parts := {}
  let status ← Hw.config index 0x06 2
  if status &&& 0x10 == 0 then return found
  let mut at_ := (← Hw.config index 0x34 1) &&& 0xfc
  for _ in [0:48] do
    if at_ < 0x40 || at_ > 256 - 4 then break
    let kind ← Hw.config index at_ 1
    let next ← Hw.config index (at_ + 1) 1
    let capLen ← Hw.config index (at_ + 2) 1
    if kind == 9 && capLen ≥ 16 && at_ ≤ 256 - 16 then
      let part ← Hw.config index (at_ + 3) 1
      let bar ← Hw.config index (at_ + 4) 1
      let offset ← Hw.config index (at_ + 8) 4
      if bar < 6 then
        if part == 1 then
          found := { found with hasCommon := true, commonBar := bar.toUInt8, commonOff := offset }
        else if part == 2 && capLen ≥ 20 && at_ ≤ 256 - 20 then
          let mult ← Hw.config index (at_ + 16) 4
          found := { found with hasTell := true, tellBar := bar.toUInt8, tellOff := offset, multiplier := mult }
        else if part == 4 then
          found := { found with hasOwn := true, ownBar := bar.toUInt8, ownOff := offset }
    at_ := next &&& 0xfc
  return found

private def readCapacityUnclaimed (index : USize) (bar : UInt8) (off : UInt32) : BaseIO (Option Nat) := do
  if off > 0xfffffff8 then return none
  let mut sectors := 0
  for b in [0:8] do
    let v ← HwBlock.peekBar index bar (off + b.toUInt32) 1
    if v > 0xff then return none
    sectors := sectors ||| (v.toNat <<< (8 * b))
  return some sectors

private def readCapacityClaimed (ownAddr : UInt64) : BaseIO Nat := do
  let mut sectors := 0
  for b in [0:8] do
    let v ← Hw.read (ownAddr + b.toUInt64) 1
    sectors := sectors ||| ((v &&& 0xff).toNat <<< (8 * b))
  return sectors

private def checkWindow (windows : Array Hw.Window) (bar : UInt8) (off : UInt32) (need : Nat) (label : String) :
    IO Hw.Window := do
  let bi := bar.toNat
  if bi ≥ windows.size then fail s!"{label} BAR {bi} out of range"
  let win := windows[bi]!
  if win.size.toNat < need || off.toNat > win.size.toNat - need then
    fail s!"{label} offset {off} out of range for BAR {bi} ({win.size} bytes)"
  return win

/-- Scans unclaimed PCI devices for a modern/transitional `virtio-blk` device whose capacity in
512-byte sectors matches `roundUp expectedBytes 512 / 512`, claims it into block slot `slot`
(`0` or `1`), negotiates minimal Virtio 1.x features, and initializes queue 0 with up to 64
descriptors. Skips non-matching disks (such as the EFI boot disk). -/
def «open» (slot : Nat) (expectedBytes : Nat) : IO VirtioBlk := do
  if slot ≥ 2 then fail s!"invalid slot {slot}"
  if expectedBytes == 0 then fail "expected size is zero"
  let wantSectors := (expectedBytes + sectorSize - 1) / sectorSize
  let count := (← Hw.devices).toNat
  let mut picked : Option (USize × Parts) := none
  for i in [0:count] do
    let idx := i.toUSize
    let id ← Hw.config idx 0 4
    let vendor := id &&& 0xffff
    let device := id >>> 16
    if vendor == 0x1af4 && (device == 0x1042 || device == 0x1001) then
      let p ← parts idx
      if p.hasCommon && p.hasTell && p.hasOwn then
        let sectors? ← readCapacityUnclaimed idx p.ownBar p.ownOff
        if let some sectors := sectors? then
          if sectors == wantSectors then
            picked := some (idx, p)
            break
  let some (idx, p) := picked
    | fail s!"no unclaimed disk matching {expectedBytes} bytes ({wantSectors} sectors)"
  if !(← HwBlock.claimBlock slot.toUSize idx arenaBytes.toUSize) then
    fail s!"could not claim PCI device {idx} in block slot {slot}"
  let windows ← HwBlock.windowsBlock slot.toUSize
  let commonWin ← checkWindow windows p.commonBar p.commonOff 56 "common config"
  let tellWin ← checkWindow windows p.tellBar p.tellOff 2 "notify config"
  let ownWin ← checkWindow windows p.ownBar p.ownOff 8 "device config"
  let c := commonWin.base + p.commonOff.toUInt64
  let own := ownWin.base + p.ownOff.toUInt64
  -- Reset and wait briefly for the device to acknowledge reset.
  Hw.write (c + 20) 1 0
  let mut resetOk := false
  for _ in [0:10000] do
    if (← Hw.read (c + 20) 1) == 0 then
      resetOk := true
      break
    Hw.pause
  if !resetOk then fail "device did not reset"
  Hw.write (c + 20) 1 1
  Hw.write (c + 20) 1 3
  Hw.write c 4 0
  let low ← Hw.read (c + 4) 4
  Hw.write c 4 1
  let high ← Hw.read (c + 4) 4
  if high &&& 1 == 0 then fail "device does not offer VIRTIO_F_VERSION_1"
  -- Accept VIRTIO_BLK_F_RO (bit 5) if offered, VIRTIO_F_VERSION_1 (bit 32), and
  -- VIRTIO_F_ACCESS_PLATFORM (bit 33, required when iommu_platform=on in TDX).
  Hw.write (c + 8) 4 0
  Hw.write (c + 12) 4 (low &&& 0x20)
  Hw.write (c + 8) 4 1
  Hw.write (c + 12) 4 ((high &&& 2) ||| 1)
  Hw.write (c + 20) 1 11
  if (← Hw.read (c + 20) 1) &&& 8 == 0 then fail "device rejected FEATURES_OK"
  let sectors ← readCapacityClaimed own
  if sectors != wantSectors then
    fail s!"claimed disk capacity changed ({sectors} vs expected {wantSectors} sectors)"
  -- Configure queue 0.
  Hw.write (c + 22) 2 0
  let maxQ := (← Hw.read (c + 24) 2).toNat
  if maxQ < 4 then fail s!"queue 0 size {maxQ} too small"
  let mut qSize := 1
  while qSize * 2 ≤ 64 && qSize * 2 ≤ maxQ do
    qSize := qSize * 2
  let inFlight := min maxInFlight (qSize / 3)
  if inFlight == 0 then fail s!"queue 0 size {qSize} cannot hold a 3-descriptor chain"
  Hw.write (c + 24) 2 qSize.toUInt32
  Hw.write (c + 26) 2 0xffff
  let layout := Virtq.Layout.of qSize
  let tables ← HwBlock.allocBlock slot.toUSize (max 4096 layout.bytes).toUSize
  let reqBase ← HwBlock.allocBlock slot.toUSize 4096
  let statusBase ← HwBlock.allocBlock slot.toUSize 4096
  let dataBase ← HwBlock.allocBlock slot.toUSize maxChunkBytes.toUSize
  if tables == 0 || reqBase == 0 || statusBase == 0 || dataBase == 0 then
    fail "block DMA arena exhausted"
  let descBase := tables + layout.descriptors.toUInt64
  let availBase := tables + layout.available.toUInt64
  let usedBase := tables + layout.used.toUInt64
  let writeAddr (reg : UInt64) (addr : UInt64) : BaseIO Unit := do
    Hw.write reg 4 addr.toUInt32
    Hw.write (reg + 4) 4 (addr >>> 32).toUInt32
  writeAddr (c + 32) descBase
  writeAddr (c + 40) availBase
  writeAddr (c + 48) usedBase
  -- Disable interrupts on the available ring (polled driver) and start avail.idx at 0.
  Hw.store16 availBase 1
  Hw.store16 (availBase + 2) 0
  let notifyOff := (← Hw.read (c + 30) 2).toNat
  let notifyRel := notifyOff * p.multiplier.toNat
  if notifyRel > tellWin.size.toNat - 2 || p.tellOff.toNat > tellWin.size.toNat - 2 - notifyRel then
    fail "notify register out of range"
  let notifyAddr := tellWin.base + (p.tellOff.toNat + notifyRel).toUInt64
  Hw.write (c + 28) 2 1
  Hw.write (c + 20) 1 15
  return {
    slot, qSize, inFlight,
    capacitySectors := sectors,
    capacityBytes := sectors * sectorSize,
    notifyAddr, descBase, availBase, usedBase, reqBase, statusBase, dataBase
  }

private partial def pollUsed (dev : VirtioBlk) (byteOff batchOff batchLen n : Nat)
    (lastUsed : UInt16) (completed : Nat) (seen : Array Bool)
    (deadline : Nat) (idle : Nat) : IO UInt16 := do
  if completed ≥ n then return lastUsed
  let mask := dev.qSize - 1
  let curUsed ← Hw.load16 (dev.usedBase + 2)
  let claimed := (curUsed - lastUsed).toNat
  if claimed == 0 then
    if idle &&& 255 == 255 then
      if (← Efi.millis).toNat ≥ deadline then
        fail s!"timed out waiting for {n - completed}/{n} read completions at offset {byteOff + batchOff}"
    Hw.pause
    return ← pollUsed dev byteOff batchOff batchLen n lastUsed completed seen deadline (idle + 1)
  if claimed > n - completed then
    fail s!"used index jumped by {claimed} (expected at most {n - completed})"
  let mut seen := seen
  for j in [0:claimed] do
    let uSlot := (lastUsed.toNat + j) &&& mask
    let id := (← Hw.load32 (dev.usedBase + 4 + (uSlot * 8).toUInt64)).toNat
    let usedLen := (← Hw.load32 (dev.usedBase + 4 + (uSlot * 8 + 4).toUInt64)).toNat
    if id % 3 != 0 || id / 3 ≥ n then
      fail s!"device returned unexpected descriptor id {id}"
    let reqIdx := id / 3
    if seen[reqIdx]! then
      fail s!"device completed descriptor {id} twice"
    let seen' := seen.set! reqIdx true
    seen := seen'
    let status ← Volatile.load8 (dev.statusBase + (reqIdx * statusSlotStride).toUInt64)
    if status != 0 then
      fail s!"read failed at offset {byteOff + batchOff + reqIdx * reqBytes} (status {status})"
    let reqLen := min reqBytes (batchLen - reqIdx * reqBytes)
    if usedLen != reqLen + 1 then
      fail s!"short read at offset {byteOff + batchOff + reqIdx * reqBytes} (got {usedLen}, expected {reqLen + 1})"
  pollUsed dev byteOff batchOff batchLen n (lastUsed + claimed.toUInt16) (completed + claimed) seen deadline 0

private def submitAndPoll (dev : VirtioBlk) (byteOff batchOff batchLen : Nat) : IO VirtioBlk := do
  let n := (batchLen + reqBytes - 1) / reqBytes
  if n == 0 || n > dev.inFlight then
    fail s!"internal batch count {n} out of range (max {dev.inFlight})"
  let mask := dev.qSize - 1
  let availIdx := dev.availIdx
  let descSlice := MutByteSlice.fromRawAddr dev.descBase (dev.qSize * Virtq.descriptorSize).toUInt32
  let availRing := MutByteSlice.fromRawAddr (dev.availBase + 4) (dev.qSize * 2).toUInt32
  let reqSlice := MutByteSlice.fromRawAddr dev.reqBase 4096
  let statSlice := MutByteSlice.fromRawAddr dev.statusBase 4096
  for i in [0:n] do
    let reqLen := min reqBytes (batchLen - i * reqBytes)
    let sector := (byteOff + batchOff + i * reqBytes) / sectorSize
    let d0 := 3 * i
    let d1 := d0 + 1
    let d2 := d0 + 2
    let reqOff := (i * reqSlotStride).toUInt32
    let statOff := (i * statusSlotStride).toUInt32
    let reqAddr := dev.reqBase + reqOff.toUInt64
    let statAddr := dev.statusBase + statOff.toUInt64
    let bufAddr := dev.dataBase + (batchOff + i * reqBytes).toUInt64
    reqSlice.setU32LE reqOff 0
    reqSlice.setU32LE (reqOff + 4) 0
    reqSlice.setU64LE (reqOff + 8) sector.toUInt64
    statSlice.setU8 statOff 0xff
    let descOff := (d0 * Virtq.descriptorSize).toUInt32
    Virtq.writeDescriptor descSlice descOff reqAddr 16 Virtq.flagNext.toUInt16 d1.toUInt16
    Virtq.writeDescriptor descSlice (descOff + 16) bufAddr reqLen.toUInt32
      (Virtq.flagNext ||| Virtq.flagWrite).toUInt16 d2.toUInt16
    Virtq.writeDescriptor descSlice (descOff + 32) statAddr 1 Virtq.flagWrite.toUInt16 0
    let ringSlot := (availIdx.toNat + i) &&& mask
    availRing.setU16LE (ringSlot * 2).toUInt32 d0.toUInt16
  let newAvail := availIdx + n.toUInt16
  Hw.store16 (dev.availBase + 2) newAvail
  Hw.write dev.notifyAddr 2 0
  let deadline := (← Efi.millis).toNat + defaultTimeoutMs
  let lastUsed ← pollUsed dev byteOff batchOff batchLen n dev.lastUsedIdx 0 (Array.replicate n false) deadline 0
  return { dev with availIdx := newAvail, lastUsedIdx := lastUsed }

/-- Reads exactly `len` bytes (`<= 16 MiB`, multiple of 512) starting at `byteOff` (multiple of 512)
via pipelined `VIRTIO_BLK_T_IN` requests and returns `(updatedDev, data)`. -/
def readChunk (dev : VirtioBlk) (byteOff len : Nat) : IO (VirtioBlk × ByteArray) := do
  if len == 0 then return (dev, ByteArray.empty)
  if len > maxChunkBytes then fail s!"readChunk length {len} exceeds {maxChunkBytes}"
  if byteOff % sectorSize != 0 || len % sectorSize != 0 then
    fail s!"unaligned read (offset {byteOff}, length {len})"
  if byteOff > dev.capacityBytes || len > dev.capacityBytes - byteOff then
    fail s!"read past end of disk (offset {byteOff}, length {len}, capacity {dev.capacityBytes})"
  let batchBytes := dev.inFlight * reqBytes
  let mut dev := dev
  let mut done := 0
  for _ in [0:(len + batchBytes - 1) / batchBytes] do
    if done ≥ len then break
    let take := min batchBytes (len - done)
    dev ← submitAndPoll dev byteOff done take
    done := done + take
  let data ← Hw.load dev.dataBase len.toUSize
  if data.size != len then fail s!"readChunk returned {data.size} bytes (expected {len})"
  return (dev, data)

end Uniml.VirtioBlk
