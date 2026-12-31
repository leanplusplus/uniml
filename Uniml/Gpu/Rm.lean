/-
Asking the card's firmware for things once it is up, and reaching the card's own memory.

The firmware keeps objects in a tree: a client, under it a device, under that an address space, a
channel and so on. Each is made by one request that names its parent, a handle of our choosing and
a class number. A control is a request to an object that exists. Both travel over the queues that
`Uniml.Gpu.Queue` lays out. The layouts are those of NVIDIA's firmware release 570.144, read from
the open Linux driver.

The card's memory is reached through a one-megabyte opening in its registers that can be pointed
at any megabyte of it. That is slow, four bytes a turn, and is used for what is small: tables, a
channel's own pages. Everything in card memory is handed out from the top of what the firmware said
is usable, downwards, and never taken back.

In the card's confidential mode that opening shows nothing. Card memory is then read and written
by asking the firmware, a request each time (`carry`), about a millisecond. What follows was found
on an H100 with firmware 570.144 on 2026-12-03 (`TODO.md` has the runs); none of it is in NVIDIA's
published source.

- Setting works, a megabyte a request.
- Reading spoils what it reads: the firmware enciphers in place in card memory before copying to
  shared memory, so a second read gives what crossed the first time.
- Card-memory surfaces must pass `cpuCacheAttrib = 1` (uncached); leaving it 0 (cached) maps card
  memory through the firmware's cached window, where stale cache lines fail AES-GCM verification
  with status `0x25` on writes to previously touched pages.

So in that mode this side never reads back what it wrote by way of the firmware. `peek` and `poke`
work on copies of whole pages kept on this side, which start as zeros because every page handed out
is set to zero first. Only the bytes that changed are sent (`settle`, `cardPut`), before the next
thing the card could notice: a request to the firmware, or `settle` called outright before a
register is written that sets the card going. Bulk transfers and results use the enciphering copy
engine (`Uniml.Gpu.Copy`).
-/
import Uniml.Gpu.Start
import Std.Data.HashMap

namespace Uniml.Gpu

open Kernel

/-- In confidential mode the processor does not reach card memory. Bytes go to it and come from
it by asking the firmware, through shared memory, hidden under a key for each direction
(`trial/cc/README.md`, 6.6). -/
structure Carrier where
  out : ByteArray
  back : ByteArray
  sent : UInt64 := 0
  received : UInt64 := 0
  /-- The firmware's own handles, which this request is made on. -/
  client : UInt32
  subdevice : UInt32
  /-- Shared memory the bytes cross in, and how much of it there is. -/
  staging : UInt64
  room : Nat
  /-- The key NVIDIA's scheme makes from the exchange's secret for a name. -/
  named : String → ByteArray := fun _ => ByteArray.empty

/-- What work on a started card is done against. -/
structure World where
  card : Card
  queues : Queues
  /-- Card memory from here up is in use; what is handed out next ends here. -/
  free : UInt64
  /-- Nothing is handed out below this. -/
  floor : UInt64 := 0
  /-- Which megabyte of card memory the opening in the registers shows now. -/
  shown : UInt64 := 0xffffffffffffffff
  /-- Non-zero when the processor reaches the 1 MiB BAR0 opening (`0x00700000..0x007fffff`)
  directly at this machine address via `Volatile.load32`/`store32`, without asking the host. -/
  directBase : UInt64 := 0
  /-- Set in confidential mode. -/
  carrier : Option Carrier := none
  /-- In confidential mode: pages of card memory as this side last read or wrote them, and the
  ones written and not yet sent. -/
  kept : Std.HashMap UInt64 ByteArray := {}
  /-- For each page written and not yet sent: from which byte of it to which. -/
  unsent : Std.HashMap UInt64 (Nat × Nat) := {}
  /-- In confidential mode: stretches set to zero, start and end. A page in one that this side
  has no copy of is zeros. -/
  cleared : Array (UInt64 × UInt64) := #[]
  /-- In confidential mode: stretches written and read whole, with no copy kept (`Lent`). -/
  lent : Array (UInt64 × UInt64) := #[]
  /-- Says each request that moves card memory by way of the firmware. -/
  traced : Bool := false
  say : String → IO Unit

abbrev Job := StateT World IO

def refuse {α : Type} (words : String) : Job α := throw (IO.userError words)

def tell (words : String) : Job Unit := do (← get).say words

/-- One request to the firmware and its answer, with nothing done first. -/
def callNow (function : UInt32) (body : ByteArray) (ms : Nat := 4000) : Job Message := do
  let w ← get
  let queues ← w.queues.push w.card function body
  set { w with queues }
  -- The answer is taken off the queue and our place in it kept before a refusal is raised.
  let (answer, queues) ← await queues function ms w.say (strict := false)
  set { w with queues }
  if answer.result != 0 then refuse s!"firmware: request {function} failed with {hex answer.result.toNat}"
  return answer

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop`.
set_option compiler.ownership.check false in
/-- Says whatever the firmware has sent unasked: its notes, and its word of anything gone wrong on
the card. -/
def heard : Job Nat := do
  let w ← get
  let mut count := 0
  let mut queues := w.queues
  for _ in [0:64] do
    let (message, after) ← queues.pull
    queues := after
    match message with
    | some m => w.say (notice m); count := count + 1
    | none => break
  set { w with queues }
  return count

/-- A control on an object, with nothing done first. -/
def controlNow (client object command : UInt32) (parameters : ByteArray) : Job ByteArray := do
  let mut b := zeros 24
  b := set32 b 0 client
  b := set32 b 4 object
  b := set32 b 8 command
  b := set32 b 16 parameters.size.toUInt32
  let m ← callNow 76 (b ++ parameters)
  let status := get32 m.body 12
  if status != 0 then refuse s!"firmware: control {hex command.toNat} on {hex object.toNat} failed with {hex status.toNat}"
  return m.body.extract 24 m.body.size

/-! ## Card memory by way of the firmware, in confidential mode -/

/-- One request to move or set bytes. A place is where it starts, how long it is, and whether it is
card memory (2) or this machine's (1). -/
def carry (k : Carrier) (source target : UInt64 × UInt32) (bytes : Nat) (tag : ByteArray) (set_ : Option UInt32 := none) : Job ByteArray := do
  let place (p : UInt64 × UInt32) : ByteArray :=
    set32 (set32 (set64 (set64 (zeros 0x20) 0x00 p.1) 0x08 bytes.toUInt64) 0x18 p.2) 0x1c (if p.2 == 2 then 1 else 0)
  let mut last := set64 (zeros 16) 0 bytes.toUInt64
  match set_ with
  | some value => last := set32 (set32 last 8 value) 12 1
  | none => pure ()
  let b := place source ++ (tag ++ zeros 16).extract 0 16 ++ place target ++ last
  if (← get).traced then
    let what := if set_.isSome then "set" else if source.2 == 2 then "read" else "write"
    tell s!"card memory: {what} {bytes} bytes at {hex (if source.2 == 2 then source.1 else target.1).toNat} (sent {k.sent}, received {k.received})"
  try
    controlNow k.client k.subdevice 0x20800afa b
  catch e =>
    let what := if set_.isSome then "set" else if source.2 == 2 then "read" else "write"
    let addr := if source.2 == 2 then source.1 else target.1
    tell s!"card memory FAILED: {what} {bytes} bytes at {hex addr.toNat} (sent {k.sent}, received {k.received})"
    throw e

/-- Writes `bytes` to card memory at `address` in one request, as they are given. See `cardPut`. -/
def cardWrite (address : UInt64) (bytes : ByteArray) : Job Unit := do
  let w ← get
  let some k := w.carrier | refuse "card memory by way of the firmware is for confidential mode"
  if bytes.size > k.room then refuse "more bytes than cross in one request"
  let (hidden, tag) := Crypto.Quick.encrypt k.out (Cipher.nonce (k.sent + 1)) ByteArray.empty bytes
  Hw.store k.staging hidden
  set { w with carrier := some { k with sent := k.sent + 1 } }
  discard <| carry k (k.staging, 1) (address, 2) bytes.size tag

/-- Reads `bytes` bytes of card memory at `address`: what they are, and how they crossed. -/
def cardReadBoth (address : UInt64) (bytes : Nat) : Job (ByteArray × ByteArray) := do
  let w ← get
  let some k := w.carrier | refuse "card memory by way of the firmware is for confidential mode"
  if bytes > k.room then refuse "more bytes than cross in one request"
  let answer ← carry k (address, 2) (k.staging, 1) bytes (zeros 16)
  let w ← get
  let hidden ← Hw.load k.staging bytes.toUSize
  let some plain := Crypto.Quick.decrypt? k.back (Cipher.nonce (k.received + 1)) ByteArray.empty hidden (answer.extract 0x20 0x30)
    | refuse s!"card memory came back and does not open under the agreed key (tag {shown (answer.extract 0x20 0x30)}, first bytes {shown (hidden.extract 0 16)})"
  set { w with carrier := some { k with received := k.received + 1 } }
  return (plain, hidden)

/-- Reads `bytes` bytes of card memory at `address`. -/
def cardRead (address : UInt64) (bytes : Nat) : Job ByteArray := do
  return (← cardReadBoth address bytes).1

/-- Sets `bytes` bytes of card memory at `address` to `value`. -/
def cardSet (address : UInt64) (bytes : Nat) (value : UInt32) : Job Unit := do
  let some k := (← get).carrier | refuse "card memory by way of the firmware is for confidential mode"
  discard <| carry k (0, 0) (address, 2) bytes (zeros 16) (some value)

/-- Writes `bytes` to card memory at `address`, in chunks of at most `k.room` (1 MiB). -/
def cardPut (address : UInt64) (bytes : ByteArray) : Job Unit := do
  let some k := (← get).carrier | refuse "card memory by way of the firmware is for confidential mode"
  let mut at_ := 0
  for _ in [0:bytes.size / k.room + 2] do
    if at_ ≥ bytes.size then break
    let take := min (bytes.size - at_) k.room
    cardWrite (address + at_.toUInt64) (bytes.extract at_ (at_ + take))
    at_ := at_ + take

/-- Sends the card what was written on this side and not yet sent: of each page, the bytes from
the first changed to the last. Nothing to do in ordinary mode, where a write goes straight to the
card. -/
def settle : Job Unit := do
  let w ← get
  if w.unsent.isEmpty then return
  if w.carrier.isNone then return
  let pages := (w.unsent.toArray.qsort fun a b => a.1 < b.1)
  set { w with unsent := {} }
  for (base, from_, to) in pages do
    let some bytes := (← get).kept[base]? | refuse "a page written to card memory is not kept"
    cardPut (base + from_.toUInt64) (bytes.extract from_ to)

/-- One request to the firmware and its answer. What was written to card memory is sent first. -/
def call (function : UInt32) (body : ByteArray) (ms : Nat := 4000) : Job Message := do
  settle
  callNow function body ms

/-- Makes an object. The answer is the parameters as the firmware filled them in. -/
def make (client parent object kind : UInt32) (parameters : ByteArray := ByteArray.empty) : Job ByteArray := do
  let mut b := zeros 32
  b := set32 b 0 client
  b := set32 b 4 parent
  b := set32 b 8 object
  b := set32 b 12 kind
  b := set32 b 20 parameters.size.toUInt32
  let m ← call 103 (b ++ parameters)
  let status := get32 m.body 16
  if status != 0 then refuse s!"firmware: making a {hex kind.toNat 4} as {hex object.toNat} failed with {hex status.toNat}"
  return m.body.extract 32 m.body.size

/-- A control on an object. The answer is the parameters as the firmware filled them in. -/
def control (client object command : UInt32) (parameters : ByteArray) : Job ByteArray := do
  settle
  controlNow client object command parameters

/-- Frees an object and all under it. -/
def free (client object : UInt32) : Job Unit := do
  let mut b := zeros 16
  b := set32 b 0 client
  b := set32 b 8 object
  let m ← call 10 b
  let status := get32 m.body 12
  if status != 0 then refuse s!"firmware: freeing {hex object.toNat} failed with {hex status.toNat}"

/-! ## The card's memory -/

/-- The register that shows the four bytes of card memory at `address`, the opening moved if need be. -/
def opening (address : UInt64) : Job UInt32 := do
  let w ← get
  let base := address &&& ~~~(0xfffff : UInt64)
  if w.shown != base then
    w.card.write 0x0010fd40 (base >>> 16).toUInt32
    set { w with shown := base }
  return 0x00700000 + (address &&& 0xfffff).toUInt32

/-- In confidential mode: this side's copy of the page `address` is in. A page with no copy yet
is zeros if it lies in a stretch set to zero. Anything else would have to be read from the card,
which spoils it, so it is refused. -/
def pageOf (address : UInt64) : Job ByteArray := do
  let base := address &&& ~~~(0xfff : UInt64)
  let w ← get
  match w.kept[base]? with
  | some bytes => return bytes
  | none =>
    if w.lent.any (fun (from_, to) => from_ ≤ base && base < to) then
      refuse s!"card memory at {hex base.toNat} is written whole, not four bytes at a time"
    if !(w.cleared.any fun (from_, to) => from_ ≤ base && base + 4096 ≤ to) then
      refuse s!"card memory at {hex base.toNat} was not set by this side, and reading it would spoil it"
    let bytes := zeros 4096
    modify fun w => { w with kept := w.kept.insert base bytes }
    return bytes

def peek (address : UInt64) : Job UInt32 := do
  if (← get).carrier.isSome then
    return get32 (← pageOf address) (address &&& 0xfff).toNat
  let r ← opening address
  let w ← get
  if w.directBase != 0 then Volatile.load32 (w.directBase + (r - 0x00700000).toUInt64) else w.card.read r

def poke (address : UInt64) (value : UInt32) : Job Unit := do
  if (← get).carrier.isSome then
    let base := address &&& ~~~(0xfff : UInt64)
    let bytes ← pageOf address
    -- Taken out of what is kept before it is changed, so that it is changed where it lies.
    modify fun w => { w with kept := w.kept.erase base }
    let within := (address &&& 0xfff).toNat
    let bytes := set32 bytes within value
    modify fun w =>
      let (from_, to) := (w.unsent[base]?).getD (within, within + 4)
      { w with kept := w.kept.insert base bytes, unsent := w.unsent.insert base (min from_ within, max to (within + 4)) }
    return
  let r ← opening address
  let w ← get
  if w.directBase != 0 then Volatile.store32 (w.directBase + (r - 0x00700000).toUInt64) value else w.card.write r value

/-- What the card itself has put at `address`. In ordinary mode a `peek`. In confidential mode
it is read from the card, after what this side has written is sent, and the reading spoils it:
the four bytes are left enciphered. -/
def peekFresh (address : UInt64) : Job UInt32 := do
  if (← get).carrier.isSome then
    settle
    return get32 (← cardRead address 4) 0
  peek address

/-- Four bytes written to the card now, and nothing else of their page with them. For a page the
card writes to as well, where sending this side's copy of the whole page would undo that. -/
def pokeNow (address : UInt64) (value : UInt32) : Job Unit := do
  if (← get).carrier.isSome then
    settle
    let base := address &&& ~~~(0xfff : UInt64)
    if let some bytes := (← get).kept[base]? then
      modify fun w => { w with kept := w.kept.erase base }
      let bytes := set32 bytes (address &&& 0xfff).toNat value
      modify fun w => { w with kept := w.kept.insert base bytes }
    cardWrite address (push32 ByteArray.empty value)
    return
  poke address value

def peek64 (address : UInt64) : Job UInt64 := do
  return (← peek address).toUInt64 ||| (← peek (address + 4)).toUInt64 <<< 32

def poke64 (address value : UInt64) : Job Unit := do
  poke address value.toUInt32
  poke (address + 4) (value >>> 32).toUInt32

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles control-flow merge false positives on `clear`.
set_option compiler.ownership.check false in
/-- Zeroes card memory. `address` and `bytes` are multiples of four. -/
def clear (address : UInt64) (bytes : Nat) : Job Unit := do
  if (← get).carrier.isSome then
    -- The firmware sets it, a megabyte a request. This side's copies of those pages go: a page
    -- in a stretch set to zero, with no copy, is zeros.
    if address &&& 0xfff != 0 || bytes % 4096 != 0 then refuse "card memory is set to zero in whole pages"
    settle
    let mut done := 0
    for _ in [0:bytes / 0x100000 + 1] do
      if done ≥ bytes then break
      let run := min (bytes - done) 0x100000
      cardSet (address + done.toUInt64) run 0
      done := done + run
    let end_ := address + bytes.toUInt64
    modify fun w => { w with
      kept := w.kept.filter (fun base _ => base < address || base ≥ end_),
      cleared := w.cleared.push (address, end_) }
    return
  let card := (← get).card
  let directBase := (← get).directBase
  let mut at_ := address
  let mut left := bytes
  for _ in [0:bytes / 0x100000 + 2] do
    if left == 0 then break
    let r ← opening at_
    let run := min left (0x100000 - (at_ &&& 0xfffff).toNat)
    if directBase != 0 then
      let base := directBase + (r - 0x00700000).toUInt64
      for i in [0:run / 4] do
        Volatile.store32 (base + (4 * i).toUInt64) 0
    else
      for i in [0:run / 4] do
        card.write (r + (4 * i).toUInt32) 0
    at_ := at_ + run.toUInt64
    left := left - run

/-- Card memory of our own: whole pages, aligned, zeroed unless told not to. -/
def grab (bytes : Nat) (aligned : Nat := 4096) (zeroed : Bool := true) : Job UInt64 := do
  let w ← get
  let size := (roundUp (max bytes 1) 4096).toUInt64
  if size > w.free then refuse "no card memory left"
  let at_ := (w.free - size) / aligned.toUInt64 * aligned.toUInt64
  if at_ < w.floor then refuse "no card memory left"
  set { w with free := at_ }
  if zeroed then clear at_ size.toNat
  return at_

/-- Shared memory of our own, which the card reaches as system memory at the same address. -/
def share (bytes : Nat) : Job UInt64 := do
  let size := roundUp (max bytes 1) 4096
  let at_ ← Hw.allocSecond size.toUSize
  if at_ == 0 then refuse "no shared memory left for the card"
  if at_ &&& 0xfff != 0 then refuse "shared memory came unaligned"
  return at_

/-! ## Memory both sides use -/

/-- Memory this side fills for the card to read, or reads after the card has written to it. In
ordinary mode it is memory shared with the card, which the card reaches as system memory. In
confidential mode the card may not be given such memory for its work, so it is the card's own,
written and read by way of the firmware. -/
structure Lent where
  at_ : UInt64
  /-- Shared memory, not the card's own. -/
  system : Bool

/-- `bytes` of such memory, zeroed. -/
def lend (bytes : Nat) : Job Lent := do
  if (← get).carrier.isSome then
    let at_ ← grab bytes
    modify fun w => { w with lent := w.lent.push (at_, at_ + (roundUp (max bytes 1) 4096).toUInt64) }
    return { at_, system := false }
  let at_ ← share bytes
  Hw.store at_ (zeros (roundUp (max bytes 1) 4096))
  return { at_, system := true }

/-- Writes `bytes` at `offset`. In confidential mode that is a request to the firmware. -/
def Lent.store (l : Lent) (offset : Nat) (bytes : ByteArray) : Job Unit := do
  if l.system then return ← Hw.store (l.at_ + offset.toUInt64) bytes
  cardPut (l.at_ + offset.toUInt64) bytes

def Lent.store32 (l : Lent) (offset : Nat) (value : UInt32) : Job Unit := do
  if l.system then Hw.store32 (l.at_ + offset.toUInt64) value else l.store offset (push32 ByteArray.empty value)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop`.
set_option compiler.ownership.check false in
/-- `bytes` bytes at `offset` as they are now. In confidential mode the reading spoils them: they
are left enciphered in card memory. And there what a program has just written is not all seen
until the card has been idle for a quarter of a second or so: whoever reads waits first. -/
def Lent.load (l : Lent) (offset bytes : Nat) : Job ByteArray := do
  if l.system then return ← Hw.load (l.at_ + offset.toUInt64) bytes.toUSize
  let some k := (← get).carrier | refuse "card memory by way of the firmware is for confidential mode"
  let mut out := ByteArray.emptyWithCapacity bytes
  let mut done := 0
  for _ in [0:bytes / k.room + 1] do
    if done ≥ bytes then break
    let run := min (bytes - done) k.room
    out := out ++ (← cardRead (l.at_ + (offset + done).toUInt64) run)
    done := done + run
  return out

/-- The four bytes at `offset` as they are now, the card having perhaps written them. Spoils them
in confidential mode, as `load` does. -/
def Lent.load32 (l : Lent) (offset : Nat) : Job UInt32 := do
  if l.system then Hw.load32 (l.at_ + offset.toUInt64) else return get32 (← l.load offset 4) 0

/-- Waits up to `ms` milliseconds for the four bytes at `offset` to be `value`. In confidential
mode each look is a request to the firmware and spoils what it reads, so the looks are few: after
`first` milliseconds, then at longer and longer waits. A look that lands while the card is writing
the value could lose it; that is not ruled out here. -/
def Lent.await (l : Lent) (offset : Nat) (value : UInt32) (ms : Nat) (first : Nat := 20) : Job Bool := do
  if l.system then
    let at_ := l.at_ + offset.toUInt64
    return ← waitFor ms do return (← Hw.load32 at_) == value
  let began := (← Efi.millis).toNat
  let mut wait := first
  for _ in [0:64] do
    let until_ := (← Efi.millis).toNat + wait
    discard <| waitFor wait do return (← Efi.millis).toNat ≥ until_
    if (← l.load32 offset) == value then return true
    if (← Efi.millis).toNat ≥ began + ms then break
    wait := wait * 4
  return false

end Uniml.Gpu
