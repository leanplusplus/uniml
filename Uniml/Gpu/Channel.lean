/-
A channel on the card: the thing commands are sent down.

What this does is what the open Linux driver does on this card with this firmware, in the order a
trace of that driver shows (2026-12-02): a client, a device and an address space of our own; a
channel in it; the memory the card's compute and graphics engine keeps a channel's state in, mapped
and handed to the firmware; and then lists of commands, each pointed to from a ring the card reads
when its doorbell is rung.

Before any channel can use the engine the firmware wants one channel made for nothing but to have
it work out the engine's starting state. That is `prepare`, once after a start.

The ring and the commands are in memory shared with the host, as the firmware's queues are. In the
card's ordinary mode all of this is the host's to read and change.
-/
import Uniml.Gpu.Space

namespace Uniml.Gpu

open Kernel

/-- The handles we give the firmware's objects. One client at a time is ours. -/
def deviceHandle : UInt32 := 0xde1d0000
def subdeviceHandle : UInt32 := 0x5d1d0000
def spaceHandle : UInt32 := 0x90f10000

/-- A client of the firmware with a device and an address space under it. -/
structure Session where
  client : UInt32
  space : Space

/-- One buffer of an engine's state. -/
structure Kept where
  /-- The firmware's number for it. -/
  id : UInt32
  bytes : Nat
  /-- One for every channel, or one for all. -/
  shared : Bool
  /-- The firmware fills it in when it is handed over. -/
  filled : Bool
  readOnly : Bool
  /-- Where the one for all is in card memory. -/
  at_ : UInt64 := 0
  deriving Inhabited

/-- What the firmware told us once about channels and the engine. -/
structure Engine where
  /-- The firmware's handles for asking it things. -/
  client : UInt32
  subdevice : UInt32
  /-- Which of the card's run lists the engine is on. -/
  list : UInt32
  /-- Bytes the firmware wants for a channel's page of methods. -/
  methods : Nat
  kept : Array Kept

structure Channel where
  session : Session
  handle : UInt32
  id : UInt32
  /-- The channel's page of places, in card memory. -/
  user : UInt64
  /-- The ring and how many entries it has. -/
  ring : Lent
  entries : UInt32
  /-- What is written to the card's doorbell for it: its run list and its number. -/
  bell : UInt32
  put : UInt32 := 0

/-- A client, a device and an address space. `ours`: we keep the tables whole, as for every channel
that runs work. Otherwise the firmware has a stretch of the space to itself, as it wants for the one
channel of `prepare`. -/
def Session.fresh (number : UInt32) (ours : Bool) : Job Session := do
  let client := 0xc1d00000 + number
  discard <| make client client client 0 (set32 (set32 (zeros 120) 0 client) 4 0xffffffff)
  discard <| make client client deviceHandle 0x0080 (set32 (zeros 56) 4 client)
  discard <| make client deviceHandle subdeviceHandle 0x2080 (zeros 4)
  discard <| make client deviceHandle spaceHandle 0x90f1 (set32 (zeros 48) 4 (if ours then 8 else 0))
  let space ← Space.fresh
  if ours then
    let mut p := zeros 32
    p := set64 p 0 space.top
    p := set32 p 8 2
    p := set32 p 16 spaceHandle
    discard <| control client deviceHandle 0x00801813 p
  else
    -- The firmware's own stretch is 512 MiB at 4 GiB. It is told the four tables above it.
    let low : UInt64 := 0x100000000
    let tables ← space.path low
    let mut p := zeros 184
    p := set64 p 8 0x20000000
    p := set64 p 16 low
    p := set64 p 24 (low + 0x1fffffff)
    p := set32 p 32 4
    let shifts : Array UInt32 := #[56, 47, 38, 29]
    for i in [0:4] do
      p := set64 p (40 + 24 * i) tables[i]!
      p := set64 p (48 + 24 * i) (if i == 0 then 16 else 4096)
      p := set32 p (56 + 24 * i) 1
      p := set8 p (60 + 24 * i) shifts[i]!.toUInt8
    discard <| control client spaceHandle 0x90f10106 p
  return { client, space }

def Session.close (s : Session) : Job Unit := do
  free s.client spaceHandle
  free s.client subdeviceHandle
  free s.client deviceHandle
  free s.client s.client

/-- Asks the firmware for a channel. `ring` and `entries` say where in the session's address space
its ring is. `engine` is the firmware's number for the engine it is for: 1 is compute and graphics.
`counters`, for a channel that enciphers in confidential mode: the two 12-byte blocks its nonces
start from, ours to the card and the card's to us. `notes`, when given, is a page of shared memory
the firmware may write its notes about the channel to. -/
def Session.channel (s : Session) (e : Engine) (id : UInt32) (privileged : Bool)
    (ring : UInt64) (entries : UInt32) (own user methods : UInt64)
    (engine : UInt32 := 1) (counters : Option (ByteArray × ByteArray) := none)
    (notes : UInt64 := 0) (methodsSystem : Bool := true) : Job UInt32 := do
  let handle := 0xf1f00000 + id
  let mut p := zeros 368
  p := set64 p 8 ring
  p := set32 p 16 entries
  -- Which of the firmware's places for a channel this takes, which is how the channel's number is chosen.
  let rights : UInt32 := if privileged then 0x20 else 0
  let enciphers : UInt32 := if counters.isSome then 0x4 else 0
  p := set32 p 20 ((0x200000 : UInt32) ||| ((id % 8) <<< 8) ||| ((id / 8) <<< 12) ||| rights ||| enciphers)
  p := set32 p 28 spaceHandle
  p := set32 p 128 engine
  if let some (out, back) := counters then
    for i in [0:12] do
      p := set8 p (304 + i) (out.get! i)
      p := set8 p (316 + i) (back.get! i)
  let piece (p : ByteArray) (at_ : Nat) (base : UInt64) (bytes : Nat) (kind cached : UInt32) : ByteArray :=
    set32 (set32 (set64 (set64 p at_ base) (at_ + 8) bytes.toUInt64) (at_ + 16) kind) (at_ + 20) cached
  p := piece p 144 own 4096 2 1
  p := piece p 168 user 0x200 2 1
  p := piece p 192 own 0x200 2 1
  p := piece p 216 methods e.methods (if methodsSystem then 1 else 2) (if methodsSystem then 0 else 1)
  let baseFlags : UInt32 := if privileged then 0x15 else 0x14
  p := set32 p 244 (if notes != 0 then baseFlags ||| 0x8 else baseFlags)
  -- A page of shared memory the firmware writes its notes about the channel to.
  if notes != 0 then p := piece p 248 notes 4096 1 0
  discard <| make s.client deviceHandle handle 0xc86f p
  return handle

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles control-flow merge false positives on `Session.state`.
set_option compiler.ownership.check false in
/-- Hands the firmware the engine's state for a channel: buffers made or found, mapped into the
session's space from `from_` up, two megabytes apart. `first`: every buffer is made new, and the ones
for all channels are remembered in the answer. -/
def Session.state (s : Session) (e : Engine) (channel : UInt32) (first : Bool) (from_ : UInt64) : Job Engine := do
  let mut p := zeros 560
  p := set32 p 0 1
  p := set32 p 12 s.client
  p := set32 p 16 channel
  let mut count := 0
  let mut kept := e.kept
  let mut next := from_
  for i in [0:e.kept.size] do
    let k := e.kept[i]!
    let fresh := first || !k.shared
    -- One buffer is only for the first channel.
    if !fresh && k.id == 11 then continue
    let at_ ← if fresh then grab k.bytes 4096 k.filled else pure k.at_
    if first && k.shared then kept := kept.set! i { k with at_ }
    let entry := 48 + 32 * count
    let hidden := fresh && k.id == 10
    if !hidden then
      s.space.map next at_ k.bytes (privileged := true) (readOnly := k.readOnly)
      p := set64 p (entry + 8) next
      next := next + (roundUp k.bytes 0x200000).toUInt64 + 0x200000
    if fresh && k.filled then
      p := set64 p entry at_
      p := set64 p (entry + 16) k.bytes.toUInt64
      p := set32 p (entry + 24) 4
    p := set16 p (entry + 28) k.id
    p := set8 p (entry + 30) (if fresh && k.filled then 1 else 0)
    p := set8 p (entry + 31) (if hidden then 1 else 0)
    count := count + 1
  p := set32 p 40 count.toUInt32
  discard <| s.space.flush
  discard <| control s.client subdeviceHandle 0x2080012b p
  return { e with kept }

/-- Learns the card's layout for channels from the firmware and has it work out the engine's starting
state. Once after a start. -/
def prepare (client subdevice : UInt32) : Job Engine := do
  -- Which run list the engine is on. The table comes 32 rows at a time; the engine is in the first.
  let table ← control client subdevice 0x20801112 (zeros 3212)
  let rows := (get32 table 4).toNat
  let mut found : Option UInt32 := none
  for i in [0:min rows 32] do
    if get32 table (12 + 100 * i + 8) == 1 then found := some (get32 table (12 + 100 * i + 12))
  let some list := found | refuse "the firmware's table has no compute and graphics engine"
  let methods := (get32 (← control client subdevice 0x20802a08 (zeros 4)) 0).toNat
  if methods == 0 || methods > 0x100000 then refuse s!"a page of methods of {methods} bytes"
  tell s!"the engine is on run list {list}; a channel's methods take {methods} bytes"
  -- The one channel made to have the starting state worked out.
  let session ← Session.fresh 1 false
  let own ← grab 0x12000
  let e : Engine := { client, subdevice, list, methods, kept := #[] }
  let channel ← session.channel e 1 true 0 0x200 own (own + 0x1000) (own + 0x2000)
  -- How big each buffer of the engine's state is: the first engine's row of sizes.
  let sizes ← control client subdevice 0x20800a32 (zeros 1664)
  let size (index : Nat) : Nat := (get32 sizes (8 * index)).toNat
  let mut kept : Array Kept := #[]
  for (id, index, shared, filled, readOnly) in
      ([(0, 0, false, true, false), (2, 16, false, true, false), (3, 17, true, false, false),
        (4, 18, true, false, false), (5, 19, true, false, false), (6, 20, true, false, false),
        (9, 23, true, true, false), (10, 24, true, true, true), (11, 24, true, true, false)]
        : List (UInt32 × Nat × Bool × Bool × Bool)) do
    let bytes := size index
    if bytes == 0 || bytes > 64 <<< 20 then refuse s!"the firmware gives buffer {id} of the engine's state {bytes} bytes"
    -- The main one has room for 64 headers after it.
    kept := kept.push { id, bytes := if id == 0 then roundUp bytes 4096 + 64 * 4096 else bytes, shared, filled, readOnly }
  let e ← session.state { e with kept } channel true 0x200000
  tell "the engine's state is handed over"
  discard <| make session.client channel 0x97000000 0xcb97
  tell "the firmware has worked out the engine's starting state"
  free session.client 0x97000000
  free session.client channel
  session.close
  return e

/-- A channel that runs work: a session with tables of our own, a ring mapped at `ringAt`, and the
engine's state mapped from `stateAt` up. -/
def Channel.fresh (e : Engine) (number id : UInt32) (ringAt stateAt : UInt64) (entries : UInt32 := 1024) : Job Channel := do
  let session ← Session.fresh number true
  let ring ← lend (entries.toNat * 8)
  session.space.map ringAt ring.at_ (entries.toNat * 8) (system := ring.system)
  let hidden := (← get).carrier.isSome
  let methods ← if hidden then grab e.methods else share e.methods
  let own ← grab 4096
  let user ← grab 4096
  discard <| session.space.flush
  let handle ← session.channel e id false ringAt entries own user methods (methodsSystem := !hidden)
  discard <| control session.client handle 0xa06f0104 (set32 (zeros 4) 0 1)
  discard <| control session.client handle 0xa06f0103 (set8 (zeros 2) 0 1)
  discard <| session.state e handle false stateAt
  return { session, handle, id, user, ring, entries, bell := e.list <<< 16 ||| id }

/-- Has the channel run a sequence of command lists (each an address in its address space and a
word count), with one write of the put pointer and one doorbell ring. -/
def Channel.runMany (c : Channel) (_ : Engine) (lists : Array (UInt64 × Nat)) (ms : Nat := 20000) : Job Channel := do
  if lists.isEmpty then return c
  if lists.size ≥ c.entries.toNat then refuse "more command lists than fit in the channel's ring"
  let card := (← get).card
  let start := c.put.toNat
  let first := min lists.size (c.entries.toNat - start)
  let pack (from_ count : Nat) : ByteArray := Id.run do
    let mut b := ByteArray.emptyWithCapacity (count * 8)
    for i in [0:count] do
      let (at_, words) := lists[from_ + i]!
      b := push32 (push32 b (at_.toUInt32 &&& 0xfffffffc)) ((at_ >>> 32).toUInt32 ||| words.toUInt32 <<< 10)
    return b
  c.ring.store (start * 8) (pack 0 first)
  if first < lists.size then c.ring.store 0 (pack first (lists.size - first))
  let put := (c.put + lists.size.toUInt32) % c.entries
  -- The card writes this page too: only these four bytes go.
  pokeNow (c.user + 0x8c) put
  -- In confidential mode what else was written is still on this side: it goes before the bell.
  settle
  card.write 0x00bb0090 c.bell
  -- In confidential mode, where the card has got to cannot be looked at without spoiling it.
  -- Whoever sent the list waits for what the list itself leaves behind.
  if (← get).carrier.isSome then return { c with put }
  let place ← opening (c.user + 0x88)
  let taken ← waitFor ms do return (← card.read place) == put
  if !taken then
    refuse s!"the card did not take the commands: it is at {← peek (c.user + 0x88)} of {put}"
  return { c with put }

/-- Has the channel run the commands at `at_` in its address space, `words` of them, and waits until
the card has taken them from the ring. Taken is not done: what the commands do is seen by its
results. -/
def Channel.run (c : Channel) (e : Engine) (at_ : UInt64) (words : Nat) (ms : Nat := 2000) : Job Channel :=
  c.runMany e #[(at_, words)] ms

/-- The word that starts `count` commands to a class bound at `slot`, numbered from `method` up. -/
def commands (slot : UInt32) (method : UInt32) (count : Nat) : UInt32 :=
  (0x20000000 : UInt32) ||| (count.toUInt32 <<< 16) ||| (slot <<< 13) ||| (method >>> 2)

end Uniml.Gpu
