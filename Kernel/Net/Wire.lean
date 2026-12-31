import Kernel.Efi
import Kernel.Net.VirtioNet
import Kernel.Net.Gvnic

/-! Ethernet frames one at a time, for the system's TCP (`Kernel/Net/Tcp.lean`) and whatever else takes
frames singly: from this program's own driver for the card when the machine has a card it drives, and
from the firmware's driver (`Kernel/Efi.lean`) when it has not. Two cards are driven: the virtio card
QEMU gives a guest (`Kernel/Net/VirtioNet.lean`) and the card Google's machines have
(`Kernel/Net/Gvnic.lean`), looked for in that order.

The firmware hands over one frame a call and tells the host of every one; a megabyte came in at six
megabytes a second that way. The driver here takes what the card has in one go and hands the frames on
from its own memory, and gives the card everything that is to be sent at once, with zero descriptor
`scratch` bounce arrays. -/

namespace Kernel.Net.Wire

open Kernel Kernel.Net

inductive Driver where
  | virtio (card : VirtioNet.Card) (rings : VirtioNet.Rings)
  | gvnic (card : Gvnic.Card) (rx : Gvnic.RxRings) (tx : Gvnic.TxRings)

/-- The card and what goes with it: frames taken from it and not yet handed on are in `batch` from `at_`
to `length`, each with its length in two bytes before it; `tx` is where frames to be sent are gathered. -/
structure Own where
  driver : Driver
  batch : ByteArray
  length : USize
  at_ : USize
  tx : ByteArray

/-- The network a card is taken to be on: the address everything not on the link goes by, how many
bits of this machine's address the link's other machines share with it, the name server, and the
largest TCP segment to ask for over IPv4. -/
structure Around where
  gateway : ByteArray
  onLink : Nat
  resolver : ByteArray
  mss : UInt16

/-- QEMU's own network for the virtio card. For Google's: the subnet's first address is the way out and
nothing else is on the link, names are asked of the metadata server, and a segment is forty bytes less
than the packet size the card gives (1,460 there), within what an Ethernet can carry. -/
def around (w : @& Own) : Around :=
  match w.driver with
  | .virtio _ _ => { gateway := ⟨#[10, 0, 2, 2]⟩, onLink := 24, resolver := ⟨#[10, 0, 2, 3]⟩, mss := 1460 }
  | .gvnic card _ _ =>
    let packet := min 1500 (max 576 card.mtu.toNat)
    { gateway := ⟨#[10, 0, 2, 1]⟩, onLink := 32, resolver := ⟨#[169, 254, 169, 254]⟩, mss := (packet - 40).toUInt16 }

/-- Whether Google's card is among the machine's devices. -/
private def googles : BaseIO Bool := do
  let mut found := false
  for i in [0:(← Hw.devices).toNat] do
    if (← Hw.config i.toUSize 0 4) == 0x00421ae0 then found := true
  return found

/-- The card taken from the firmware, if there is one this program drives, and a line about it. -/
def start : BaseIO (Option Own × String) := do
  match ← VirtioNet.start 256 with
  | some (card, rings) =>
    return (some { driver := .virtio card rings,
                   batch := Flat.zeros (card.size.toNat * 1520), length := 0, at_ := 0, tx := Flat.outbox 65536 },
            "a virtio card")
  | none =>
    if !(← googles) then return (none, "")
    match ← Gvnic.start with
    | .error why => return (none, why)
    | .ok (card, rings, notes) =>
      return (some { driver := .gvnic card rings.rx rings.tx,
                     batch := Flat.zeros (card.rxSize.toNat * 2050), length := 0, at_ := 0, tx := Flat.outbox 65536 },
              s!"Google's card, packets of {card.mtu}: {notes}")

/-- The card's Ethernet address, six bytes. -/
def mac (w : @& Own) : ByteArray :=
  let (high, low) := match w.driver with
    | .virtio card _ => (card.macHigh, card.macLow)
    | .gvnic card _ _ => (card.macHigh, card.macLow)
  ByteArray.mk #[(high >>> 8).toUInt8, high.toUInt8, (low >>> 24).toUInt8, (low >>> 16).toUInt8, (low >>> 8).toUInt8, low.toUInt8]

/-- What the card has, taken into `batch`. -/
private def take (driver : Driver) (batch : ByteArray) : BaseIO (Driver × ByteArray × USize) := do
  match driver with
  | .virtio card rings =>
    let (rings, batch, length) ← VirtioNet.receive card rings batch
    return (.virtio card rings, batch, length)
  | .gvnic card rx tx =>
    let (rx, batch, length) ← Gvnic.receive card rx batch
    return (.gvnic card rx tx, batch, length)

/-- What is gathered in `tx`, given to the card. -/
private def give (driver : Driver) (tx : @& ByteArray) : BaseIO Driver := do
  match driver with
  | .virtio card rings =>
    let rings ← VirtioNet.transmit card rings tx
    return .virtio card rings
  | .gvnic card rx txRings =>
    let txRings ← Gvnic.transmit card txRings tx
    return .gvnic card rx txRings

/-- The next frame, or nothing when the card has none. -/
def receive (w : Own) : BaseIO (Own × ByteArray) := do
  let ⟨driver, batch, length, at_, tx⟩ := w
  if at_ + 2 ≤ length then
    let n := (Flat.rd16 batch at_).toUSize
    let frame := batch.extract (at_ + 2).toNat (at_ + 2 + n).toNat
    return (⟨driver, batch, length, at_ + 2 + n, tx⟩, frame)
  else
    let (driver, batch, length) ← take driver batch
    if length < 2 then return (⟨driver, batch, 0, 0, tx⟩, ByteArray.empty)
    else
      let n := (Flat.rd16 batch 0).toUSize
      let frame := batch.extract 2 (2 + n).toNat
      return (⟨driver, batch, length, 2 + n, tx⟩, frame)

/-- A card that has started over by itself or says it wants to be, brought up again. -/
def mend (w : Own) : BaseIO (Own × String) := do
  let ⟨driver, batch, length, at_, tx⟩ := w
  match driver with
  | .virtio card rings => return (⟨.virtio card rings, batch, length, at_, tx⟩, "")
  | .gvnic card rx txRings =>
    if !(← Gvnic.wantsReset card) then return (⟨.gvnic card rx txRings, batch, length, at_, tx⟩, "")
    match ← Gvnic.restart card with
    | .ok (card, rings, notes) =>
      return (⟨.gvnic card rings.rx rings.tx, batch, length, at_, tx⟩,
              s!"the network card had started over or asked to be, and was brought up again: {notes}")
    | .error why =>
      return (⟨.gvnic card rx txRings, batch, length, at_, tx⟩,
              s!"the network card had started over or asked to be, and did not come up again: {why}")

/-- `frames` from the `i`-th on gathered into `tx`, and given to the card whenever `tx` is full and at the
end. A frame no Ethernet could carry is left out. -/
partial def gather (frames : @& Array ByteArray) (i : Nat) (driver : Driver)
    (tx : ByteArray) : BaseIO (Driver × ByteArray) := do
  if h : i < frames.size then
    let frame := frames[i]
    let n := frame.usize
    let at_ := Flat.written tx
    if n < 14 || n > 1514 then gather frames (i + 1) driver tx
    else if at_ + 2 + n > tx.usize then
      let driver ← give driver tx
      gather frames i driver (Flat.st64 tx 0 8)
    else
      let tx := frame.copySlice 0 (Flat.wr16 tx at_ n.toUInt16) (at_ + 2).toNat n.toNat
      gather frames (i + 1) driver (Flat.st64 tx 0 (at_ + 2 + n).toUInt64)
  else
    let driver ← give driver tx
    return (driver, Flat.st64 tx 0 8)

/-- Frames sent, in order. -/
def sendAll (w : Own) (frames : @& Array ByteArray) : BaseIO Own := do
  let ⟨driver, batch, length, at_, tx⟩ := w
  let (driver, tx) ← gather frames 0 driver (Flat.st64 tx 0 8)
  return ⟨driver, batch, length, at_, tx⟩

end Kernel.Net.Wire
