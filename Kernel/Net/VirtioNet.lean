import Init.Data.MutByteSlice
import Kernel.Hw
import Kernel.Virtq
import Kernel.Net.Flat

/-! A driver for the virtio network card, for frames in batches: what `Kernel/Net/Flat.lean` needs under
it. Modern virtio over PCI, split queues, polled. It is not the system's virtio (`Kernel/Virtio.lean`),
which is another transport and is made for a few small messages; that one is left as it is.

How it is fast where the firmware's driver is not. The firmware's takes one frame a call and tells the
host about every frame, each way. Here:

* The buffers are set up once and never move: descriptor `i` is buffer `i`, for good, in each direction.
* `receive` reads the device's used ring directly via `MutByteSlice`, wraps each RX slot in a linear
  `@* DmaBuf`, copies valid frames once into `batch` (`Hw.loadFrame`), and reposts the buffer straight
  back into the available ring with zero `scratch` bounce copies and zero heap allocations.
* `transmit` copies every frame the stack wrote into the next TX `@* DmaBuf` slots in turn, updates
  descriptor lengths directly via `MutByteSlice`, and tells the host once — or not at all when the card
  says it is already looking (`tell`).

The host, which is the other end of the shared memory. It can write anything there at any time, and an
honest one writes there all the time: a queue's position is two bytes that the other side changes while
this side reads, so each is read and written in one go (`Hw.load16`, `Hw.store16`), never as two bytes one
after the other. The count of what the card has finished is cut to the queue's size, a buffer's number is
taken modulo the size, and a length is cut to the buffer's. Descriptors are never read back. What the host
can do by lying is lose or spoil frames, which it can do anyway. No feature is asked for that would have
the card hand over a frame unfinished (no checksum or segmentation left to this end, no frame across
several buffers).

Not done: more than one pair of queues; frames longer than one buffer. -/

namespace Kernel.Net.VirtioNet

open Kernel
open Kernel.Net.Flat (rd16)

/-- Bytes to a buffer: the card's twelve of its own, then a frame, with room to spare. -/
def stride : USize := 2048

/-- What the card puts before each frame, and wants before each one sent: twelve bytes, all nothing here. -/
def header : USize := 12

/-- What does not change once the card is set up. -/
structure Card where
  /-- Entries in each queue: a power of two. -/
  size : USize
  /-- Where the host is told that a queue has something for it. -/
  tellRx : UInt64
  tellTx : UInt64
  /-- In the shared memory: each queue's ring of what is offered, ring of what is finished, and buffers. -/
  rxOffered : UInt64
  rxFinished : UInt64
  rxBuffers : UInt64
  txOffered : UInt64
  txFinished : UInt64
  txBuffers : UInt64
  txDescriptors : UInt64
  /-- The card's Ethernet address: its first two bytes and its last four. -/
  macHigh : UInt16
  macLow : UInt32
  deriving Inhabited

/-- What changes: how far each ring has been used, by this end's own count (8 pure scalar fields <= 16). -/
structure Rings where
  /-- Receive: finished entries taken so far, and buffers offered so far. -/
  taken : UInt16 := 0
  given : UInt16 := 0
  /-- Transmit: frames offered so far, and those the card has finished with. -/
  sent : UInt16 := 0
  done : UInt16 := 0
  /-- Frames not sent because the card had not finished with any buffer in time. -/
  dropped : UInt64 := 0
  /-- Frames taken from the card and given to it, and the times the host was told of either: what leaving
  the guest costs is the second over the first. -/
  frames : UInt64 := 0
  calls : UInt64 := 0
  /-- Times the card was asked how far it had got while every buffer for sending was still with it:
  how long this end stood waiting for the other to take frames. -/
  waits : UInt64 := 0
  deriving Inhabited

/-- The parts of a virtio card, found through the chain of capabilities in its configuration: where its
common registers are, where the host is told, by how much a queue's number is multiplied there, and where
the card's own settings are. Addresses are in the windows as `Kernel/Hw.lean` numbers them. -/
structure Parts where
  common : UInt64 := 0
  tell : UInt64 := 0
  multiplier : UInt32 := 0
  own : UInt64 := 0

def parts (index : USize) : BaseIO Parts := do
  let mut found : Parts := {}
  let mut at_ := (← Hw.config index 0x34 1) &&& 0xfc
  for _ in [0:48] do
    if at_ == 0 then break
    let kind ← Hw.config index at_ 1
    let next ← Hw.config index (at_ + 1) 1
    if kind == 9 then
      let part ← Hw.config index (at_ + 3) 1
      let window ← Hw.config index (at_ + 4) 1
      let offset ← Hw.config index (at_ + 8) 4
      let address := ((window.toUInt64 + 1) <<< 32) ||| offset.toUInt64
      if window < 6 then
        if part == 1 then found := { found with common := address }
        if part == 2 then found := { found with tell := address, multiplier := ← Hw.config index (at_ + 16) 4 }
        if part == 4 then found := { found with own := address }
    at_ := next &&& 0xfc
  return found

/-- The first virtio network card among the PCI devices, by its numbers. -/
def find : BaseIO (Option USize) := do
  for i in [0:(← Hw.devices).toNat] do
    if (← Hw.config i.toUSize 0 4) == 0x10411af4 then return some i.toUSize
  return none

/-- One queue made ready: its size agreed, its three tables put in shared memory and the card told where,
and the place the host is told about it. `writes` says whether the card writes into its buffers (receive)
or reads them. -/
def queue (p : Parts) (number : UInt16) (wanted : USize) (writes : Bool) :
    BaseIO (Option (USize × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)) := do
  let c := p.common
  Hw.write (c + 22) 2 number.toUInt32
  let most := (← Hw.read (c + 24) 2).toUSize
  -- The largest power of two that both ends will take.
  let mut size : USize := 1
  while size * 2 ≤ wanted && size * 2 ≤ most do size := size * 2
  if most == 0 || size < 8 then return none
  Hw.write (c + 24) 2 size.toUInt32
  Hw.write (c + 26) 2 0xffff
  let layout := Virtq.Layout.of size.toNat
  let tables ← Hw.alloc layout.bytes.toUSize
  let buffers ← Hw.alloc (size * stride)
  if tables == 0 || buffers == 0 then return none
  -- Descriptor `i` is buffer `i`, written directly into shared DMA memory via `MutByteSlice`.
  let descBase := tables + layout.descriptors.toUInt64
  let availBase := tables + layout.available.toUInt64
  let usedBase := tables + layout.used.toUInt64
  let descSlice := MutByteSlice.fromRawAddr descBase (size.toUInt32 * 16)
  let availSlice := MutByteSlice.fromRawAddr availBase (4 + size.toUInt32 * 2)
  availSlice.setU16LE 0 1
  availSlice.setU16LE 2 0
  let initLen : UInt32 := if writes then stride.toUInt32 else header.toUInt32
  let initFlags : UInt16 := if writes then Virtq.flagWrite.toUInt16 else 0
  let mut i : USize := 0
  while i < size do
    let idx32 := i.toUInt32
    Virtq.writeDescriptor descSlice (idx32 * 16) (buffers + (i * stride).toUInt64) initLen initFlags 0
    availSlice.setU16LE (4 + idx32 * 2) i.toUInt16
    i := i + 1
  let place (register : UInt64) (address : UInt64) : BaseIO Unit := do
    Hw.write register 4 address.toUInt32
    Hw.write (register + 4) 4 (address >>> 32).toUInt32
  place (c + 32) descBase
  place (c + 40) availBase
  place (c + 48) usedBase
  let where_ ← Hw.read (c + 30) 2
  Hw.write (c + 28) 2 1
  return some (size, p.tell + (where_ * p.multiplier).toUInt64, availBase, usedBase, buffers, descBase)

/-- The card found, taken from the firmware, and made ready with one queue each way of up to `wanted`
entries, every receive buffer offered. Nothing if there is no such card or it will not do. -/
def start (wanted : USize := 256) : BaseIO (Option (Card × Rings)) := do
  let some index ← find | return none
  let p ← parts index
  if p.common == 0 || p.tell == 0 || p.own == 0 then return none
  if !(← Hw.claim index) then return none
  let c := p.common
  -- Reset; say there is a driver; agree on what the card may do.
  Hw.write (c + 20) 1 0
  Hw.write (c + 20) 1 3
  Hw.write c 4 0
  let low ← Hw.read (c + 4) 4
  Hw.write c 4 1
  let high ← Hw.read (c + 4) 4
  -- It must be a modern card. Taken: that it has an Ethernet address, and, when it says so, that its
  -- memory is the kind the host is given on purpose (a trust domain). Nothing else.
  if high &&& 1 == 0 then return none
  Hw.write (c + 8) 4 0
  Hw.write (c + 12) 4 (low &&& 0x20)
  Hw.write (c + 8) 4 1
  Hw.write (c + 12) 4 ((high &&& 2) ||| 1)
  Hw.write (c + 20) 1 11
  if (← Hw.read (c + 20) 1) &&& 8 == 0 then return none
  let some (size, tellRx, rxOffered, rxFinished, rxBuffers, _) ← queue p 0 wanted true | return none
  let some (size', tellTx, txOffered, txFinished, txBuffers, txDescriptors) ← queue p 1 size false | return none
  if size' != size then return none
  let macHigh := ((← Hw.read p.own 1) <<< 8) ||| (← Hw.read (p.own + 1) 1)
  let macLow := ((← Hw.read (p.own + 2) 1) <<< 24) ||| ((← Hw.read (p.own + 3) 1) <<< 16) |||
    ((← Hw.read (p.own + 4) 1) <<< 8) ||| (← Hw.read (p.own + 5) 1)
  -- Every receive buffer is offered, and the card is told to go.
  Hw.store16 (rxOffered + 2) size.toUInt16
  Hw.write (c + 20) 1 15
  Hw.write tellRx 2 0
  return some ({ size, tellRx, tellTx, rxOffered, rxFinished, rxBuffers, txOffered, txFinished, txBuffers,
                 txDescriptors, macHigh := macHigh.toUInt16, macLow },
               { given := size.toUInt16 })

/-- The host told that queue `number` has something for it, unless the card says, in the first two bytes of
its ring of finished entries, that it is looking already and need not be told. Telling is the one thing
here that leaves the guest, and in a trust domain it is dear; a card that is kept busy says so nearly
all the time. It says so and then looks once more before it stops looking, and `Hw.store16`, by which it
was given what to look at, is seen by it before this reads its word: so nothing is missed. What comes
back is 1 if the host was told. -/
@[inline] def tell (register finished : UInt64) (number : UInt32) : BaseIO UInt64 := do
  if (← Hw.load16 finished) &&& 1 == 0 then
    Hw.write register 2 number
    return 1
  else return 0

/-- Everything the card has received since the last call, copied directly from the RX `@* DmaBuf` slots
into `batch` (two bytes of length, then the frame, one after another) while reading `used` entries and
reposting `avail` entries in place via `MutByteSlice` (zero `scratch` bounce copies, zero heap allocations). -/
def receive (card : @& Card) (rings : Rings) (batch : ByteArray) : BaseIO (Rings × ByteArray × USize) := do
  let size := card.size
  let mask := size - 1
  -- How many more the card says it has finished: its word, read in one go (it changes as we look) and cut
  -- to what there can be.
  let claimed := ((← Hw.load16 (card.rxFinished + 2)) - rings.taken).toUSize
  let count := if claimed > size then size else claimed
  if count == 0 then return (rings, batch, 0)
  let usedRing := MutByteSlice.fromRawAddr (card.rxFinished + 4) (size.toUInt32 * 8)
  let availRing := MutByteSlice.fromRawAddr (card.rxOffered + 4) (size.toUInt32 * 2)
  let batchCap := batch.usize
  let takenBase := rings.taken.toUSize
  let givenBase := rings.given.toUSize
  let mut k : USize := 0
  let mut at_ : USize := 0
  while k < count do
    let uSlot := ((takenBase + k) &&& mask).toUInt32
    let buffer := (← usedRing.getU32LE (uSlot * 8)).toUSize &&& mask
    let said := (← usedRing.getU32LE (uSlot * 8 + 4)).toUSize
    let clamped := if said > stride then stride else said
    let rxBuf ← DmaBuf.fromPa (card.rxBuffers + (buffer * stride).toUInt64)
    if clamped ≥ header + 14 && at_ + 2 + (clamped - header) ≤ batchCap then
      let length := clamped - header
      Hw.loadFrame (DmaBuf.pa rxBuf + header.toUInt64) batch at_ length
      at_ := at_ + 2 + length
    let _repostedPa := rxBuf.intoPa
    let aSlot := ((givenBase + k) &&& mask).toUInt32
    availRing.setU16LE (aSlot * 2) buffer.toUInt16
    k := k + 1
  let given := rings.given + count.toUInt16
  Hw.store16 (card.rxOffered + 2) given
  let told ← tell card.tellRx card.rxFinished 0
  return ({ rings with taken := rings.taken + count.toUInt16, given, frames := rings.frames + count.toUInt64,
                       calls := rings.calls + told }, batch, at_)

/-- The card asked how far it has got, up to `patience` times, while every buffer for sending is still
with it. Returns `(done, tries)` unboxed via `compiler.unboxScalars` (zero bit-packing, zero heap allocs). -/
def await (card : @& Card) (size : USize) (sent done : UInt16) (patience : UInt64) : BaseIO (UInt16 × UInt64) := do
  let mut done := done
  let mut tries : UInt64 := 0
  while (sent - done).toUSize ≥ size && tries < patience do
    let finished ← Hw.load16 (card.txFinished + 2)
    -- Its word again: believed only if it is between what was known and what was sent.
    if (finished - done) ≤ (sent - done) then done := finished
    if (sent - done).toUSize ≥ size then Hw.pause
    tries := tries + 1
  return (done, tries)

/-- The end of a sending: the card told of what is queued and not yet told of, how far it has got asked
for next time, and the rings as they now are. -/
@[inline] def closeOut (card : @& Card) (rings : Rings) (sent done told : UInt16) (dropped frames waits calls : UInt64) : BaseIO Rings := do
  let calls ← if told != sent then do
      Hw.store16 (card.txOffered + 2) sent
      pure (calls + (← tell card.tellTx card.txFinished 1))
    else pure calls
  let finished ← Hw.load16 (card.txFinished + 2)
  let done := if (finished - done) ≤ (sent - done) then finished else done
  return { rings with sent, done, dropped, frames, waits, calls }

/-- The frames of `tx` from byte 8 to `stop` put into the card's TX `@* DmaBuf` slots in turn, scalarized
to a flat zero-allocation loop by `compiler.scalarizeLoops` + `compiler.unboxScalars`. -/
def giveEach (card : @& Card) (rings : Rings) (tx : @& ByteArray) (stop : USize) (patience : UInt64) : BaseIO Rings := do
  let size := card.size
  let mask := size - 1
  let txDesc := MutByteSlice.fromRawAddr card.txDescriptors (size.toUInt32 * 16)
  let mut o : USize := 8
  let mut sent : UInt16 := rings.sent
  let mut done : UInt16 := rings.done
  let mut told : UInt16 := rings.sent
  let mut dropped : UInt64 := rings.dropped
  let mut frames : UInt64 := rings.frames
  let mut waits : UInt64 := rings.waits
  let mut calls : UInt64 := rings.calls
  while o + 2 ≤ stop do
    let length := (rd16 tx o).toUSize
    if length < 14 || length > stride - header || o + 2 + length > stop then break
    if (sent - done).toUSize ≥ size then
      -- Full. What is queued is handed over, and the card is waited for.
      if told != sent then
        Hw.store16 (card.txOffered + 2) sent
        calls := calls + (← tell card.tellTx card.txFinished 1)
        told := sent
      let (done', tries) ← await card size sent done patience
      done := done'
      waits := waits + tries
    if (sent - done).toUSize ≥ size then
      dropped := dropped + 1
      o := o + 2 + length
    else
      let buffer := sent.toUSize &&& mask
      let txBuf ← DmaBuf.fromPa (card.txBuffers + (buffer * stride).toUInt64)
      Hw.storeFrom (DmaBuf.pa txBuf + header.toUInt64) tx (o + 2) length
      let _postedPa := txBuf.intoPa
      txDesc.setU32LE (buffer.toUInt32 * 16 + 8) (header + length).toUInt32
      sent := sent + 1
      frames := frames + 1
      o := o + 2 + length
  closeOut card rings sent done told dropped frames waits calls

/-- Every frame the stack wrote to `tx` (from its ninth byte to where its first eight say) put into the
card's buffers in turn, and the host told once. When every buffer is still with the card it is waited
for, asking `patience` times how far the card has got (some tens of milliseconds as it is set); what
cannot be sent then is dropped and counted, and the stack will send it again. -/
def transmit (card : @& Card) (rings : Rings) (tx : @& ByteArray) (patience : UInt64 := 400000) : BaseIO Rings := do
  let stop := Flat.written tx
  if stop ≤ 8 then return rings
  giveEach card rings tx stop patience

end Kernel.Net.VirtioNet
