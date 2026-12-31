import Init.Data.MutByteSlice
import Kernel.Hw
import Kernel.Net.Flat

/-! A driver for Google's virtual network card (gVNIC, PCI 1ae0:0042), the only card a trust domain on
Compute Engine has, in both its older big-endian queue-page-list mode ("GQI") and its newer little-endian
direct-address mode ("DQO", required on C3 Intel TDX machines). Polled and batched like
`Kernel/Net/VirtioNet.lean`, with zero heap allocations on RX/TX packet bursts.

* **Doorbells are written directly via `Volatile.store32`** to the BAR 2 machine base resolved once at
  `claim` (`Hw.windowBase`), not by way of the firmware's host MMIO calls, which hardware gVNIC doorbells
  in a trust domain ignore.
* **Zero `scratch` bounce copies:** TX and RX descriptors, offer rings, and `< 60`-byte Ethernet padding
  write directly to shared DMA rings/buffers via `MutByteSlice` + `@* DmaBuf` (`zeroRange`), while DQO's
  `<= 256`-slot in-flight table lives in a 4×`UInt64` guest-private scalar bitmask (`TxInUse`, register-
  unboxed by `compiler.unboxScalars`). -/

namespace Kernel.Net.Gvnic

open Kernel
open Kernel.Net.Flat

@[inline] def swap32 (v : UInt32) : UInt32 :=
  (v >>> (24 : UInt32)) ||| ((v >>> (8 : UInt32)) &&& (0xff00 : UInt32)) ||| ((v <<< (8 : UInt32)) &&& (0xff0000 : UInt32)) ||| (v <<< (24 : UInt32))

@[inline] def swap16 (v : UInt16) : UInt16 := (v >>> (8 : UInt16)) ||| (v <<< (8 : UInt16))

/-- A register of the card's: four bytes, most significant first. -/
@[inline] def reg (address : UInt64) : BaseIO UInt32 := do return swap32 (← Hw.read address 4)

@[inline] def setReg (address : UInt64) (value : UInt32) : BaseIO Unit := Hw.write address 4 (swap32 value)

@[inline] def wr64 (b : ByteArray) (i : USize) (v : UInt64) : ByteArray :=
  wr32 (wr32 b i (v >>> 32).toUInt32) (i + 4) v.toUInt32

/-- The most a frame's first descriptor may say in GQI mode, as Linux's driver has it. -/
def firstMost : USize := 182

/-- What stays the same however often the card is started over: where its registers and direct BAR 2
doorbells are, its revision, and the memory shared with it. -/
structure Ground where
  registers : UInt64 := 0
  doorbells : UInt64 := 0
  bellRoom : UInt64 := 0
  revision : UInt32 := 0
  fixed : UInt64 := 0
  rest : UInt64 := 0
  shape : UInt64 := 0
  deriving Inhabited

structure Card where
  ground : Ground := {}
  registers : UInt64
  doorbells : UInt64
  macHigh : UInt16
  macLow : UInt32
  mtu : UInt16
  /-- Sending: the descriptors, the pages frames are copied to, how many descriptors, how many places of
  2,048 bytes the pages make, the queue's direct doorbell address, and where the card keeps its count of
  descriptors done. -/
  txRing : UInt64
  txPages : UInt64
  txSize : USize
  txSlots : USize
  txBell : UInt64
  txCount : UInt64
  /-- Receiving: the descriptors, the pages, how many places, the queue's direct doorbell address. -/
  rxDesc : UInt64
  rxPages : UInt64
  rxSize : USize
  rxBell : UInt64
  /-- Whether the card is worked the newer way (DQO), and for that way: where it writes what it has
  done of what was sent, and where places for receiving are offered to it. -/
  newer : Bool := false
  txDone : UInt64 := 0
  rxOffer : UInt64 := 0
  /-- How many commands the card has been given, which is what its count of commands done reads for
  as long as it has not started over. -/
  asked : UInt32 := 0
  deriving Inhabited

/-- Guest-private 256-bit in-flight slot bitmap for DQO TX (`txSlots <= 256`, 4 scalar leaves). -/
structure TxInUse where
  u0 : UInt64 := 0
  u1 : UInt64 := 0
  u2 : UInt64 := 0
  u3 : UInt64 := 0
  deriving Inhabited

namespace TxInUse

@[inline] def isUsed (b : TxInUse) (slot : USize) : Bool :=
  let bit := (slot &&& 63).toUInt64
  let w := slot >>> 6
  let word := if w == 0 then b.u0 else if w == 1 then b.u1 else if w == 2 then b.u2 else b.u3
  ((word >>> bit) &&& 1) != 0

@[inline] def markUsed (b : TxInUse) (slot : USize) : TxInUse :=
  let mask : UInt64 := (1 : UInt64) <<< (slot &&& 63).toUInt64
  let w := slot >>> 6
  if w == 0 then { b with u0 := b.u0 ||| mask }
  else if w == 1 then { b with u1 := b.u1 ||| mask }
  else if w == 2 then { b with u2 := b.u2 ||| mask }
  else { b with u3 := b.u3 ||| mask }

@[inline] def markFree (b : TxInUse) (slot : USize) : TxInUse :=
  let mask : UInt64 := ~~~((1 : UInt64) <<< (slot &&& 63).toUInt64)
  let w := slot >>> 6
  if w == 0 then { b with u0 := b.u0 &&& mask }
  else if w == 1 then { b with u1 := b.u1 &&& mask }
  else if w == 2 then { b with u2 := b.u2 &&& mask }
  else { b with u3 := b.u3 &&& mask }

/-- First free slot from `cursor` on; returns `places` when all `places` slots are in flight. -/
@[inline] def freePlace (u0 u1 u2 u3 : UInt64) (places cursor : USize) : USize := Id.run do
  let mut at_ := cursor
  let mut left := places
  let mut found := places
  while left > 0 && found == places do
    let mask : UInt64 := (1 : UInt64) <<< (at_ &&& 63).toUInt64
    let w := at_ >>> 6
    let used :=
      if w == 0 then u0 &&& mask != 0
      else if w == 1 then u1 &&& mask != 0
      else if w == 2 then u2 &&& mask != 0
      else u3 &&& mask != 0
    if !used then
      found := at_
    else
      at_ := if at_ + 1 == places then 0 else at_ + 1
      left := left - 1
  return found

end TxInUse

/-- Receive ring state (6 pure scalar leaves <= 16). -/
structure RxRings where
  taken : UInt32 := 0
  expected : UInt16 := 1
  filled : UInt32 := 0
  dropped : UInt64 := 0
  frames : UInt64 := 0
  calls : UInt64 := 0
  deriving Inhabited

/-- Transmit ring state + guest-private 256-bit DQO slot bitmap (14 pure scalar leaves <= 16). -/
structure TxRings where
  posted : UInt32 := 0
  finished : UInt32 := 0
  serial : UInt32 := 0
  doneAt : UInt32 := 0
  doneTurn : UInt16 := 1
  since : UInt32 := 0
  dropped : UInt64 := 0
  frames : UInt64 := 0
  calls : UInt64 := 0
  waits : UInt64 := 0
  inUse : TxInUse := {}
  deriving Inhabited

/-- Combined RX and TX ring state. -/
structure Rings where
  rx : RxRings := {}
  tx : TxRings := {}
  deriving Inhabited

/-- A command to the card: its number, then nothing, to be filled in. -/
def commandOf (opcode : UInt32) : ByteArray := wr32 (zeros 64) 0 opcode

/-- One command put to the card and waited for. `queue` is the page of commands and `count` how many
were put before this one. What comes back is what the card says of it: 1 is done, 0 that it never
answered. -/
def command (registers queue : UInt64) (count : UInt32) (body : ByteArray) : BaseIO (UInt32 × String) := do
  let slot := queue + (count &&& 63).toUInt64 * 64
  Hw.store slot (body.extract 0 64)
  setReg (registers + 20) (count + 1)
  let began ← Hw.ticks
  let mut done ← reg (registers + 24)
  let mut looked : UInt64 := 0
  let mut how := ""
  while done != count + 1 && (← Hw.ticks) - began < 150000000000 do
    for _ in [0:2000] do Hw.pause
    done ← reg (registers + 24)
    if done != count + 1 && ((← Hw.ticks) - began) / 2500000000 > looked then
      looked := looked + 1
      let status ← reg registers
      if done < count || status &&& (2 : UInt32) != 0 then
        return (0, s!"; command {count} unanswered, the card's count of them at {done} and its status {status}: it has started over")
  if done != count + 1 then return (0, s!"; command {count} never answered")
  if looked != 0 then how := s!"; command {count} answered late ({looked})"
  return (rd32 (← Hw.load (slot + 4) 4) 0, how)

/-- The card left alone for so many thousand million ticks, its count of commands done watched. -/
def quiet (registers : UInt64) (count : UInt32) (ticks : UInt64) : BaseIO (Option (UInt64 × UInt32)) := do
  let began ← Hw.ticks
  let mut now := began
  while now - began < ticks do
    for _ in [0:2000] do Hw.pause
    let done ← reg (registers + 24)
    now ← Hw.ticks
    if done != count then return some ((now - began) / 1000000, done)
  return none

/-- `bytes` of the memory shared with the card, from `at_`, zeroed in place via `MutByteSlice.zeroRange`. -/
def wipe (at_ : UInt64) (bytes : USize) : BaseIO Unit :=
  (MutByteSlice.fromRawAddr at_ bytes.toUInt32).zeroRange 0 bytes.toUInt32

/-- The addresses of `pages` pages from `first` on, eight big-endian bytes each, written in place at `at_`. -/
def listAt (at_ first : UInt64) (pages : USize) : BaseIO Unit := do
  let s := MutByteSlice.fromRawAddr at_ (pages.toUInt32 * 8)
  let mut i : USize := 0
  while i < pages do
    s.setU64BE (i.toUInt32 * 8) (first + i.toUInt64 * 4096)
    i := i + 1

/-- The card found and taken from the firmware, with its BAR 2 direct doorbell address resolved once. -/
def claim : BaseIO (Except String Ground) := do
  let mut found : Option USize := none
  for i in [0:(← Hw.devices).toNat] do
    if (← Hw.config i.toUSize 0 4) == 0x00421ae0 then found := some i.toUSize
  let some index := found | return .error "no card 1ae0:0042"
  let revision ← Hw.config index 8 1
  if !(← Hw.claim index) then return .error "the card could not be claimed from the firmware"
  let windows ← Hw.windows
  if windows.size < 3 then return .error "the card has fewer than three windows"
  if windows[0]!.size < 44 || windows[2]!.size < 8 then return .error "the card's windows are too small"
  let doorbells ← Hw.windowBase windows[2]!.base
  if doorbells == 0 then return .error "the card's doorbells have no direct address"
  let fixed ← Hw.alloc 12288
  if fixed == 0 then return .error "no shared memory"
  return .ok { registers := windows[0]!.base, doorbells, bellRoom := windows[2]!.size, revision, fixed }

/-- The card reset and made ready from nothing, in the memory of `ground`; or why not. -/
def bring (ground : Ground) : BaseIO (Ground × Except String (Card × Rings × String)) := do
  let mut ground := ground
  let registers := ground.registers
  let doorbells := ground.doorbells
  let bellRoom := ground.bellRoom
  let revision := ground.revision
  let driven ← if revision == 0 then (do return (← reg (registers + 16)) != 0) else pure true
  if driven || ground.rest != 0 then
    if revision == 0 then setReg (registers + 16) 0 else setReg (registers + 4) 2
    let mut tries := 0
    let mut still := true
    while still && tries < 100000 do
      if revision == 0 then
        let left ← reg (registers + 16)
        still := left != 0
      else
        let status ← reg registers
        still := status &&& (0x10 : UInt32) == 0
      tries := tries + 1
    if still then return (ground, .error ("the card did not reset"))
    let began ← Hw.ticks
    while (← Hw.ticks) - began < 1500000000 do
      for _ in [0:2000] do Hw.pause
  for byte in "GVE-1.0.0\n".toUTF8 do Hw.write (registers + 31) 1 byte.toUInt32
  let queue := ground.fixed
  wipe queue 12288
  if revision == 0 then setReg (registers + 16) (queue >>> 12).toUInt32
  else
    Hw.write (registers + 40) 2 (swap16 4096).toUInt32
    setReg (registers + 32) (queue >>> 32).toUInt32
    setReg (registers + 36) queue.toUInt32
    setReg (registers + 4) 1
  let mut put : UInt32 := 0
  let mut slow := ""
  let info := ground.fixed + 4096
  Hw.store info (wr64 (wr8 (wr8 (zeros 304) 0 1) 1 1) 16 9)
  let (said, how) ← command registers queue put (wr64 (wr64 (commandOf 0xf) 8 304) 16 info)
  slow := slow ++ how
  put := put + 1
  if said != 1 && said != 0xfffffffe then return (ground, .error (s!"the card would not have this driver ({said}{slow})"))
  let about := ground.fixed + 8192
  let (said, how) ← command registers queue put (wr32 (wr32 (wr64 (commandOf 1) 8 about) 16 1) 20 4096)
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not describe itself ({said}{slow})"))
  let d ← Hw.load about 4096
  let most := (rd32 d 0).toUInt64 <<< 32 ||| (rd32 d 4).toUInt64
  let txSize := (rd16 d 10).toUSize
  let rxSize := (rd16 d 12).toUSize
  let mtu := rd16 d 16
  let counters := (rd16 d 18).toUSize
  let txCount := (rd16 d 20).toUSize
  let macHigh := rd16 d 24
  let macLow := rd32 d 26
  let power (n : USize) : Bool := n != 0 && n &&& (n - 1) == 0
  if !power txSize || !power rxSize || txSize < 64 || rxSize < 64 || txSize > 4096 || rxSize > 4096 then
    return (ground, .error (s!"queues of {txSize} and {rxSize} are not ones this driver takes"))
  let options := (rd16 d 30).toNat
  let mut newer := false
  let mut option : USize := 40
  for _ in [0:min options 16] do
    let size := (rd16 d (option + 2)).toUSize
    if rd16 d option == 4 && size ≥ 8 && rd32 d (option + 4) == 0 then newer := true
    option := option + 8 + size
  if counters == 0 || counters > 16384 then return (ground, .error (s!"{counters} counts are not what this driver takes"))
  if !newer && (txCount == 0 || txCount > 4096) then return (ground, .error (s!"{txCount} pages for sending are not what this driver takes"))
  if !newer && (txCount + rxSize).toUInt64 > most then return (ground, .error (s!"the card takes {most} pages and {txCount + rxSize} are needed"))
  let txSlots := if newer then (if txSize < 512 then txSize / 2 else 256) else if txCount * 2 < txSize then txCount * 2 else txSize
  if txSlots < 16 then return (ground, .error (s!"{txCount} pages for sending are too few"))
  let sizes : Array USize :=
    if newer then #[counters * 4, 4096, txSize * 16, txSize * 8, txSlots * 2048, rxSize * 32, rxSize * 32, rxSize * 2048, 4096]
    else #[counters * 4, 4096, txCount * 4096, rxSize * 4096, txCount * 8, rxSize * 8, txSize * 16, rxSize * 64, rxSize * 8, 4096]
  let pages (n : USize) : USize := (n + 4095) / 4096 * 4096
  let total := sizes.foldl (fun sum n => sum + pages n) 0
  let shape := sizes.foldl (fun mix n => mix * 1000003 + n.toUInt64) (if newer then 2 else 1)
  if ground.rest == 0 then
    let rest ← Hw.alloc total
    if rest == 0 then return (ground, .error (s!"no shared memory for {total} bytes"))
    ground := { ground with rest, shape }
  else if ground.shape != shape then
    return (ground, .error ("the card describes itself otherwise than when its memory was taken"))
  wipe ground.rest total
  let place (i : Nat) : UInt64 := ground.rest + ((sizes.extract 0 i).foldl (fun sum n => sum + pages n) 0).toUInt64
  let counts := place 0
  let bells := place 1
  let body := wr32 (wr32 (wr32 (wr64 (wr64 (commandOf 2) 8 counts) 16 bells) 24 counters.toUInt32) 28 2) 32 64
  let (said, how) ← command registers queue put (wr8 body 40 (if newer then 3 else 2))
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not take its counts and doorbells ({said}{slow})"))
  if let some (at_, to) ← quiet registers put 1000000000 then
    return (ground, .error (s!"left alone, the card's count of commands done went from {put} to {to} within {at_} million ticks"))
  let numbers ← Hw.load bells 128
  let mut notes := s!"the {if newer then "newer" else "older"} way; counts {counters}, pages for sending {txCount}, pages in all {most}, interrupt doorbells {rd32 numbers 0} and {rd32 numbers 64}"
  let mut where_ : USize := 40
  notes := notes ++ s!"; {options} options:"
  for _ in [0:min options 16] do
    let size := (rd16 d (where_ + 2)).toUSize
    notes := notes ++ s!" [{rd16 d where_} length {size} requires {rd32 d (where_ + 4)} says {rd32 d (where_ + 8)}]"
    where_ := where_ + 8 + size
  if newer then
    let txRing := place 2
    let txDone := place 3
    let txPages := place 4
    let rxDesc := place 5
    let rxOffer := place 6
    let rxPages := place 7
    let about := place 8
    -- Offer entries written directly into DMA memory via `MutByteSlice` (zero temporary ByteArray).
    let rxOfferSlice := MutByteSlice.fromRawAddr rxOffer (rxSize.toUInt32 * 32)
    let mut i : USize := 0
    while i < rxSize do
      let off := i.toUInt32 * 32
      rxOfferSlice.setU16LE off i.toUInt16
      rxOfferSlice.setU64LE (off + 8) (rxPages + i.toUInt64 * 2048)
      i := i + 1
    let body := wr64 (wr32 (wr32 (wr64 (wr64 (wr32 (commandOf 5) 8 0) 16 about) 24 txRing) 32 0xffffffff) 36 0) 40 txDone
    let (said, how) ← command registers queue put (wr16 (wr16 body 48 txSize.toUInt16) 50 txSize.toUInt16)
    slow := slow ++ how
    put := put + 1
    if said != 1 then return (ground, .error (s!"the card would not make the queue for sending ({said}{slow}); {notes}"))
    let body := wr64 (wr64 (wr64 (wr32 (wr32 (wr32 (commandOf 6) 8 0) 12 0) 20 1) 24 (about + 64)) 32 rxDesc) 40 rxOffer
    let body := wr16 (wr16 (wr16 (wr32 body 48 0xffffffff) 52 rxSize.toUInt16) 54 2048) 56 rxSize.toUInt16
    let (said, how) ← command registers queue put body
    slow := slow ++ how
    if said != 1 then return (ground, .error (s!"the card would not make the queue for receiving ({said}{slow}); {notes}"))
    let made ← Hw.load about 128
    let txBell : UInt64 := (rd32 made 0).toUInt64
    let rxBell : UInt64 := (rd32 made 64).toUInt64
    if txBell * (4 : UInt64) + (4 : UInt64) > bellRoom || rxBell * (4 : UInt64) + (4 : UInt64) > bellRoom then
      return (ground, .error (s!"the card named doorbells {txBell} and {rxBell}, which are not there; {notes}"))
    notes := notes ++ s!"; queue doorbells {txBell} and {rxBell}"
    for block in [0:2] do
      let bell : UInt64 := (rd32 numbers (block.toUSize * 64)).toUInt64
      if bell * (4 : UInt64) + (4 : UInt64) ≤ bellRoom then
        Volatile.store32 (doorbells + bell * (4 : UInt64)) 0x40000018
    Volatile.store32 (doorbells + rxBell * (4 : UInt64)) (rxSize.toUInt32 - 1)
    let card : Card :=
      { ground, registers, doorbells, macHigh, macLow, mtu, txRing, txPages, txSize, txSlots,
        txBell := doorbells + txBell * (4 : UInt64), txCount := 0,
        rxDesc, rxPages, rxSize, rxBell := doorbells + rxBell * (4 : UInt64), newer := true, txDone, rxOffer,
        asked := put + 1 }
    return (ground, .ok (card, { rx := { filled := rxSize.toUInt32 - 1 } }, notes ++ slow))
  let txPages := place 2
  let rxPages := place 3
  let txList := place 4
  let rxList := place 5
  listAt txList txPages txCount
  listAt rxList rxPages rxSize
  let rxId ← reg (registers + 8)
  let (said, how) ← command registers queue put (wr64 (wr64 (wr32 (wr32 (commandOf 3) 8 0) 12 txCount.toUInt32) 16 txList) 24 4096)
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not take the pages for sending ({said}{slow}); {notes}"))
  let (said, how) ← command registers queue put (wr64 (wr64 (wr32 (wr32 (commandOf 3) 8 rxId) 12 rxSize.toUInt32) 16 rxList) 24 4096)
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not take the pages for receiving ({said}{slow})"))
  let (said, how) ← command registers queue put (wr64 (wr32 (commandOf 0xb) 8 1) 16 mtu.toUInt64)
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not be told its packet size ({said}{slow}); {notes}"))
  let txRing := place 6
  let rxDesc := place 7
  let rxData := place 8
  let about := place 9
  let rxDataSlice := MutByteSlice.fromRawAddr rxData (rxSize.toUInt32 * 8)
  let mut ri : USize := 0
  while ri < rxSize do
    rxDataSlice.setU64BE (ri.toUInt32 * 8) (ri.toUInt64 * 4096)
    ri := ri + 1
  let body := wr64 (wr64 (wr32 (commandOf 5) 8 0) 16 about) 24 txRing
  let (said, how) ← command registers queue put (wr16 (wr32 (wr32 body 32 0) 36 0) 48 txSize.toUInt16)
  slow := slow ++ how
  put := put + 1
  if said != 1 then return (ground, .error (s!"the card would not make the queue for sending ({said}{slow})"))
  let body := wr64 (wr64 (wr64 (wr32 (wr32 (wr32 (commandOf 6) 8 0) 12 0) 20 1) 24 (about + 64)) 32 rxDesc) 40 rxData
  let (said, how) ← command registers queue put (wr16 (wr16 (wr32 body 48 rxId) 52 rxSize.toUInt16) 54 2048)
  slow := slow ++ how
  if said != 1 then return (ground, .error (s!"the card would not make the queue for receiving ({said}{slow}); {notes}"))
  let made ← Hw.load about 128
  let txBell : UInt64 := (rd32 made 0).toUInt64
  let txCounter : UInt64 := (rd32 made 4).toUInt64
  let rxBell : UInt64 := (rd32 made 64).toUInt64
  if txBell * (4 : UInt64) + (4 : UInt64) > bellRoom || rxBell * (4 : UInt64) + (4 : UInt64) > bellRoom || txCounter ≥ counters.toUInt64 then
    return (ground, .error (s!"the card named doorbells {txBell} and {rxBell} and count {txCounter}, which are not there"))
  notes := notes ++ s!"; queue doorbells {txBell} and {rxBell}, count {txCounter}, and the receiving queue's count {rd32 made 68}"
  for block in [0:2] do
    let bell : UInt64 := (rd32 numbers (block.toUSize * 64)).toUInt64
    if bell * (4 : UInt64) + (4 : UInt64) ≤ bellRoom then
      Volatile.store32 (doorbells + bell * (4 : UInt64)) (swap32 0x40000000)
  Volatile.store32 (doorbells + rxBell * (4 : UInt64)) (swap32 (rxSize.toUInt32 - 1))
  let card : Card :=
    { ground, registers, doorbells, macHigh, macLow, mtu, txRing, txPages, txSize, txSlots,
      txBell := doorbells + txBell * (4 : UInt64), txCount := counts + txCounter * (4 : UInt64),
      rxDesc, rxPages, rxSize, rxBell := doorbells + rxBell * (4 : UInt64), asked := put + 1 }
  return (ground, .ok (card, { rx := { filled := rxSize.toUInt32 - 1 } }, notes ++ slow))

/-- The card brought up, and brought up again for as long as it does not stay up, for most of a minute. -/
def bringUp (ground : Ground) : BaseIO (Except String (Card × Rings × String)) := do
  let mut ground := ground
  let mut tries := 0
  let mut first := ""
  let mut last := ""
  let began ← Hw.ticks
  while tries == 0 || (← Hw.ticks) - began < 150000000000 do
    let (g, got) ← bring ground
    ground := g
    match got with
    | .ok (card, rings, notes) =>
      return .ok (card, rings, if tries == 0 then notes else s!"{notes}; at try {tries + 1}, the first having ended: {first}")
    | .error why =>
      if tries == 0 then first := why
      last := why
      tries := tries + 1
  return .error s!"{tries} tries; the first ended: {first}; the last: {last}"

/-- The card found, taken from the firmware and made ready, or why not. -/
def start : BaseIO (Except String (Card × Rings × String)) := do
  match ← claim with
  | .error why => return .error why
  | .ok ground => bringUp ground

/-- Whether the card has started over or says it wants to be. -/
def wantsReset (card : @& Card) : BaseIO Bool := do
  if (← reg card.registers) &&& (2 : UInt32) != 0 then return true
  return (← reg (card.registers + 24)) != card.asked

/-- The card started over in the memory it had. -/
def restart (card : @& Card) : BaseIO (Except String (Card × Rings × String)) := bringUp card.ground

/-- GQI RX poll loop: copies up to `card.rxSize` ready frames from fixed RX pages into `batch` and
returns unboxed `(at_, count, dropped, expected)` via `compiler.unboxScalars` (zero bit-packing,
zero heap allocations). -/
def takeEach (card : @& Card) (rx : RxRings) (batch : @& ByteArray) :
    BaseIO (USize × USize × USize × UInt16) := do
  let mask := card.rxSize - 1
  let batchCap := batch.usize
  let rxDescSlice := MutByteSlice.fromRawAddr card.rxDesc (card.rxSize.toUInt32 * 64)
  let mut left : USize := card.rxSize
  let mut taken : UInt32 := rx.taken
  let mut expected : UInt16 := rx.expected
  let mut count : USize := 0
  let mut dropped : USize := 0
  let mut at_ : USize := 0
  while left > 0 do
    let slot := taken.toUSize &&& mask
    let here := card.rxDesc + (slot * 64).toUInt64
    let flags := swap16 (← Volatile.load16 (here + 62))
    if flags &&& 7 != expected then break
    let said := (← rxDescSlice.getU16BE (slot.toUInt32 * 64 + 60)).toUSize
    expected := if expected ≥ 7 then 1 else expected + 1
    taken := taken + 1
    left := left - 1
    count := count + 1
    -- GQI RX pages are fixed per slot and never reposted, so the page is addressed by PA alone.
    let rxPa := card.rxPages + (slot * 4096).toUInt64
    if flags &&& 0x2800 != 0 || said < 16 || said > 2048 || at_ + said > batchCap then
      dropped := dropped + 1
    else
      let length := said - 2
      Hw.loadFrame (rxPa + 2) batch at_ length
      at_ := at_ + 2 + length
  return (at_, count, dropped, expected)

/-- DQO RX poll loop: reads up to `card.rxSize` completion entries, copies valid frames from `@* DmaBuf`
pages into `batch`, reposts buffer PAs directly to `rxOffer` via `MutByteSlice`, and rings `rxBell` via
inline `Volatile.store32` (zero `lean_alloc_ctor`, zero `lean_box_*`). -/
def takeNewer (card : @& Card) (rx : RxRings) (batch : ByteArray) : BaseIO (RxRings × ByteArray × USize) := do
  let mask := card.rxSize - 1
  let batchCap := batch.usize
  let rxOfferSlice := MutByteSlice.fromRawAddr card.rxOffer (card.rxSize.toUInt32 * 32)
  let mut left : USize := card.rxSize
  let mut at_ : USize := rx.taken.toUSize
  let mut turn : UInt16 := rx.expected
  let mut tail : USize := rx.filled.toUSize
  let mut count : USize := 0
  let mut dropped : USize := 0
  let mut where_ : USize := 0
  let mut skipping : Bool := false
  while left > 0 do
    let here := card.rxDesc + (at_ * 32).toUInt64
    let said ← Volatile.load16 (here + 4)
    if (said >>> (14 : UInt16)) &&& (1 : UInt16) != turn then break
    let first ← Volatile.load16 here
    let ends := (← Volatile.load16 (here + 8)) &&& (2 : UInt16) != 0
    let place := (← Volatile.load16 (here + 12)).toUSize
    let length := (said &&& (0x3fff : UInt16)).toUSize
    let next := (at_ + 1) &&& mask
    turn := if next == 0 then turn ^^^ (1 : UInt16) else turn
    at_ := next
    left := left - 1
    count := count + 1
    if place ≥ card.rxSize then
      dropped := dropped + 1
      skipping := !ends
    else
      let offerOff := (tail * 32).toUInt32
      let rxBuf ← DmaBuf.fromPa (card.rxPages + (place * 2048).toUInt64)
      if first &&& (0x400 : UInt16) != 0 || skipping || !ends || length < 14 || length > 2048 || where_ + 2 + length > batchCap then
        rxOfferSlice.setU16LE offerOff place.toUInt16
        rxOfferSlice.setU64LE (offerOff + 8) rxBuf.intoPa
        tail := (tail + 1) &&& mask
        dropped := dropped + 1
        skipping := !ends
      else
        Hw.loadFrame (DmaBuf.pa rxBuf) batch where_ length
        rxOfferSlice.setU16LE offerOff place.toUInt16
        rxOfferSlice.setU64LE (offerOff + 8) rxBuf.intoPa
        tail := (tail + 1) &&& mask
        where_ := where_ + 2 + length
        skipping := false
  if count != 0 then Volatile.store32 card.rxBell tail.toUInt32
  return ({ taken := at_.toUInt32, expected := turn, filled := tail.toUInt32,
            dropped := rx.dropped + dropped.toUInt64,
            frames := rx.frames + (count - dropped).toUInt64,
            calls := rx.calls + (if count != 0 then 1 else 0) },
          batch, where_)

/-- DQO TX completion harvest: frees completed slot bits in `u0..u3` and advances `head`, `at_`, `turn`,
returning `(head, at_, turn, u0, u1, u2, u3)` unboxed (`7` scalar leaves <= 16, zero bit-packing, zero allocs). -/
def doneEach (card : @& Card) (mask left at_ : USize) (turn : UInt16) (head : USize)
    (u0 u1 u2 u3 : UInt64) : BaseIO (USize × USize × UInt16 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let mut left := left
  let mut at_ := at_
  let mut turn := turn
  let mut head := head
  let mut u0 := u0
  let mut u1 := u1
  let mut u2 := u2
  let mut u3 := u3
  while left > 0 do
    let here := card.txDone + (at_ * 8).toUInt64
    let first ← Volatile.load16 here
    if first >>> (15 : UInt16) != turn then
      left := 0
    else
      let second := (← Volatile.load16 (here + 2)).toUSize
      let kind := (first >>> (11 : UInt16)) &&& (7 : UInt16)
      if (kind == 2 || kind == 3) && second < card.txSlots then
        let cleared := TxInUse.markFree { u0, u1, u2, u3 } second
        u0 := cleared.u0; u1 := cleared.u1; u2 := cleared.u2; u3 := cleared.u3
      if kind == 4 then head := second &&& mask
      let next := (at_ + 1) &&& mask
      if next == 0 then turn := turn ^^^ (1 : UInt16)
      at_ := next
      left := left - 1
  return (head, at_, turn, u0, u1, u2, u3)

/-- DQO TX stall poller: polls `doneEach` and pauses up to `patience` times until a descriptor and
buffer slot are free, returning `(head, doneAt, turn, u0, u1, u2, u3, place, tries)` unboxed (`9` leaves). -/
def awaitNewer (card : @& Card) (mask tail cursor head doneAt : USize) (turn : UInt16)
    (u0 u1 u2 u3 patience : UInt64) :
    BaseIO (USize × USize × UInt16 × UInt64 × UInt64 × UInt64 × UInt64 × USize × UInt64) := do
  let mut head := head
  let mut doneAt := doneAt
  let mut turn := turn
  let mut u0 := u0
  let mut u1 := u1
  let mut u2 := u2
  let mut u3 := u3
  let mut tries : UInt64 := 0
  let mut place := TxInUse.freePlace u0 u1 u2 u3 card.txSlots cursor
  while (((tail - head) &&& mask) + 5 > card.txSize || place == card.txSlots) && tries < patience do
    let (h', d', t', n0, n1, n2, n3) ← doneEach card mask card.txSize doneAt turn head u0 u1 u2 u3
    head := h'; doneAt := d'; turn := t'; u0 := n0; u1 := n1; u2 := n2; u3 := n3
    place := TxInUse.freePlace u0 u1 u2 u3 card.txSlots cursor
    if ((tail - head) &&& mask) + 5 > card.txSize || place == card.txSlots then
      Hw.pause
      tries := tries + 1
  return (head, doneAt, turn, u0, u1, u2, u3, place, tries)

/-- DQO TX frame burst loop: copies frames into free `@* DmaBuf` slots, zero-pads `< 60` B frames via
`MutByteSlice.zeroRange`, writes 16-byte LE descriptors in place via `MutByteSlice`, and rings `txBell`
via inline `Volatile.store32` (`16` scalar loop accumulators == `maxUnboxFields`, zero `lean_alloc_ctor`). -/
def giveNewer (card : @& Card) (rings : TxRings) (tx : @& ByteArray) (stop : USize) (patience : UInt64) :
    BaseIO TxRings := do
  let mask := card.txSize - 1
  let txRingSlice := MutByteSlice.fromRawAddr card.txRing (card.txSize.toUInt32 * 16)
  let mut o : USize := 8
  let mut tail : USize := rings.posted.toUSize
  let mut posted : UInt32 := rings.posted
  let mut head : USize := rings.finished.toUSize
  let mut doneAt : USize := rings.doneAt.toUSize
  let mut turn : UInt16 := rings.doneTurn
  let mut cursor : USize := rings.serial.toUSize
  let mut since : UInt32 := rings.since
  let mut dropped : UInt64 := rings.dropped
  let mut frames : UInt64 := rings.frames
  let mut waits : UInt64 := rings.waits
  let mut calls : UInt64 := rings.calls
  let mut u0 : UInt64 := rings.inUse.u0
  let mut u1 : UInt64 := rings.inUse.u1
  let mut u2 : UInt64 := rings.inUse.u2
  let mut u3 : UInt64 := rings.inUse.u3
  while o + 2 ≤ stop do
    let length := (rd16 tx o).toUSize
    if length < 14 || length > 1514 || o + 2 + length > stop then
      o := stop
    else
      let mut place := TxInUse.freePlace u0 u1 u2 u3 card.txSlots cursor
      if ((tail - head) &&& mask) + 5 > card.txSize || place == card.txSlots then
        if tail.toUInt32 != posted then
          Volatile.store32 card.txBell tail.toUInt32
          posted := tail.toUInt32
          calls := calls + 1
        let (h', d', t', n0, n1, n2, n3, p', tries) ←
          awaitNewer card mask tail cursor head doneAt turn u0 u1 u2 u3 patience
        head := h'; doneAt := d'; turn := t'
        u0 := n0; u1 := n1; u2 := n2; u3 := n3
        place := p'
        waits := waits + tries
      if ((tail - head) &&& mask) + 5 > card.txSize || place == card.txSlots then
        dropped := dropped + 1
        o := o + 2 + length
      else
        let txBuf ← DmaBuf.fromPa (card.txPages + (place * 2048).toUInt64)
        Hw.storeFrom (DmaBuf.pa txBuf) tx (o + 2) length
        let whole := if length < 60 then 60 else length
        if length < 60 then
          (txBuf.asSlice 2048).zeroRange length.toUInt32 (60 - length).toUInt32
        let asks := since + 1 ≥ 32
        let descOff := (tail * 16).toUInt32
        txRingSlice.setU64LE descOff txBuf.intoPa
        txRingSlice.setU32LE (descOff + 8) (if asks then 0xac else 0x2c)
        txRingSlice.setU16LE (descOff + 12) place.toUInt16
        txRingSlice.setU16LE (descOff + 14) whole.toUInt16
        let marked := TxInUse.markUsed { u0, u1, u2, u3 } place
        u0 := marked.u0; u1 := marked.u1; u2 := marked.u2; u3 := marked.u3
        o := o + 2 + length
        tail := (tail + 1) &&& mask
        cursor := if place + 1 == card.txSlots then 0 else place + 1
        since := if asks then 0 else since + 1
        frames := frames + 1
  if tail.toUInt32 != posted then
    Volatile.store32 card.txBell tail.toUInt32
    posted := tail.toUInt32
    calls := calls + 1
  let (head', doneAt', turn', u0', u1', u2', u3') ← doneEach card mask card.txSize doneAt turn head u0 u1 u2 u3
  return { posted, finished := head'.toUInt32, serial := cursor.toUInt32,
           doneAt := doneAt'.toUInt32, doneTurn := turn', since,
           dropped, frames, calls, waits, inUse := { u0 := u0', u1 := u1', u2 := u2', u3 := u3' } }

/-- Everything the card has received since the last call, copied into `batch` and places handed back. -/
def receive (card : @& Card) (rx : RxRings) (batch : ByteArray) : BaseIO (RxRings × ByteArray × USize) := do
  if card.newer then
    return ← takeNewer card rx batch
  let (length, count, dropped, expected) ← takeEach card rx batch
  if count == 0 then return (rx, batch, 0)
  let filled := rx.filled + count.toUInt32
  Volatile.store32 card.rxBell (swap32 filled)
  return ({ taken := rx.taken + count.toUInt32, expected, filled,
            dropped := rx.dropped + dropped.toUInt64,
            frames := rx.frames + (count - dropped).toUInt64,
            calls := rx.calls + 1 }, batch, length)

/-- GQI TX wait loop: polls `txCount` up to `patience` times, returning `(finished, tries)` unboxed. -/
def await (card : @& Card) (posted finished : UInt32) (patience : UInt64) : BaseIO (UInt32 × UInt64) := do
  let mut finished := finished
  let mut tries : UInt64 := 0
  while (posted - finished).toUSize + 2 > card.txSlots && tries < patience do
    let done := swap32 (← Volatile.load32 card.txCount)
    if done - finished ≤ posted - finished then finished := done
    if (posted - finished).toUSize + 2 > card.txSlots then Hw.pause
    tries := tries + 1
  return (finished, tries)

/-- The end of a GQI sending: rings `txBell` via inline `Volatile.store32` and returns updated `TxRings`. -/
@[inline] def closeOut (card : @& Card) (rings : TxRings) (posted finished serial : UInt32)
    (told : UInt32) (dropped frames waits calls : UInt64) : BaseIO TxRings := do
  let calls := if posted != told then calls + 1 else calls
  if posted != told then Volatile.store32 card.txBell (swap32 posted)
  let done := swap32 (← Volatile.load32 card.txCount)
  let finished := if done - finished ≤ posted - finished then done else finished
  return { rings with posted, finished, serial, dropped, frames, waits, calls }

/-- GQI TX frame burst loop: copies frames into fixed TX queue pages, zero-pads `< 60` B frames via
`MutByteSlice.zeroRange`, and writes 16-byte BE descriptors in place via `MutByteSlice`
(zero `scratch` bounce copies, zero `lean_alloc_ctor`, zero `lean_box_*`). -/
def giveEach (card : @& Card) (rings : TxRings) (tx : @& ByteArray) (stop : USize) (patience : UInt64) :
    BaseIO TxRings := do
  let mask := card.txSize - 1
  let txRingSlice := MutByteSlice.fromRawAddr card.txRing (card.txSize.toUInt32 * 16)
  let mut o : USize := 8
  let mut posted : UInt32 := rings.posted
  let mut told : UInt32 := rings.posted
  let mut finished : UInt32 := rings.finished
  let mut serial : UInt32 := rings.serial
  let mut dropped : UInt64 := rings.dropped
  let mut frames : UInt64 := rings.frames
  let mut waits : UInt64 := rings.waits
  let mut calls : UInt64 := rings.calls
  while o + 2 ≤ stop do
    let length := (rd16 tx o).toUSize
    if length < 14 || length > 1514 || o + 2 + length > stop then break
    if (posted - finished).toUSize + 2 > card.txSlots then
      if posted != told then
        Volatile.store32 card.txBell (swap32 posted)
        told := posted
        calls := calls + 1
      let (finished', tries) ← await card posted finished patience
      finished := finished'
      waits := waits + tries
    if (posted - finished).toUSize + 2 > card.txSlots then
      dropped := dropped + 1
      o := o + 2 + length
    else
      let slot := posted.toUSize &&& mask
      let place := ((serial.toUSize % card.txSlots) * 2048).toUInt64
      -- GQI TX pages are a fixed queue page list addressed by offset (`place`), not handed-off PAs.
      let txPa := card.txPages + place
      Hw.storeFrom txPa tx (o + 2) length
      let whole := if length < 60 then 60 else length
      if length < 60 then
        (MutByteSlice.fromRawAddr txPa 2048).zeroRange length.toUInt32 (60 - length).toUInt32
      let first := if whole < firstMost then whole else firstMost
      let two := whole > firstMost
      let off1 := (slot * 16).toUInt32
      txRingSlice.setU32BE off1 (if two then 2 else 1)
      txRingSlice.setU16BE (off1 + 4) whole.toUInt16
      txRingSlice.setU16BE (off1 + 6) first.toUInt16
      txRingSlice.setU64BE (off1 + 8) place
      if two then
        let off2 := (((posted + 1).toUSize &&& mask) * 16).toUInt32
        txRingSlice.setU32BE off2 0x20000000
        txRingSlice.setU16BE (off2 + 4) 0
        txRingSlice.setU16BE (off2 + 6) (whole - firstMost).toUInt16
        txRingSlice.setU64BE (off2 + 8) (place + firstMost.toUInt64)
        posted := posted + 2
      else
        posted := posted + 1
      serial := serial + 1
      frames := frames + 1
      o := o + 2 + length
  closeOut card rings posted finished serial told dropped frames waits calls

/-- Every frame the stack wrote to `tx` given to the card, returning unboxed `TxRings`. -/
def transmit (card : @& Card) (rings : TxRings) (tx : @& ByteArray) (patience : UInt64 := 400000) :
    BaseIO TxRings := do
  let stop := Flat.written tx
  if stop ≤ 8 then return rings
  if card.newer then
    return ← giveNewer card rings tx stop patience
  giveEach card rings tx stop patience

end Kernel.Net.Gvnic
