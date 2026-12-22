/-
The card's copy engine, on a channel of its own in the address space of the channel that runs work.

It is here to bring results out. In the card's ordinary mode it copies from card memory into memory
shared with the host. In confidential mode the card enciphers on the way, under a key made from the
key exchange, and what lands in shared memory is hidden bytes and a tag: nothing is asked of the
firmware, and what is read is what the card's engines see, not what lies beneath its cache (see
`Uniml.Gpu.Rm`). This is how NVIDIA's own second kernel module moves data out in that mode
(`trial/cc/README.md`, 6.4 to 6.7).

The requests that make the channel are the open Linux driver's, from a trace of it on this card.
-/
import Uniml.Gpu.Channel
import Uniml.Crypto.Quick

namespace Uniml.Gpu

open Kernel

namespace Copy

/-- The firmware's number for the engine used: the card's third copy engine. The open Linux driver
uses the same one, and it is the first of those that can encipher. -/
def engine : UInt32 := 0xb

/-- The number the firmware is asked by when it makes that engine's keys: NVIDIA's driver counts the
enciphering engines from the number of the card's first copy engine. -/
def keyed : UInt32 := 0x9

/-- The class of the engine's commands, and the slot of a channel they go to. -/
def kind : UInt32 := 0xc8b5
def slot : UInt32 := 4

end Copy

structure Copier where
  channel : Channel
  engine : Engine
  /-- Its list of commands, and where its channel sees it. -/
  list : Lent
  listAt : UInt64
  /-- A zeroed card-memory page used to confirm that a decrypt into card memory has finished. -/
  sentinelAt : UInt64
  /-- Shared memory for what it moves, where its channel sees it, and how much it holds. After it:
  tag, nonce, mark, and a small trailer for decrypt confirmation. -/
  out : UInt64
  outAt : UInt64
  room : Nat
  mark : UInt32 := 0
  /-- Confidential mode: keys and nonce masks for both directions (to the card and from it), the
  block nonces count from, and how many operations have run in each direction. -/
  inKey : ByteArray := ByteArray.empty
  inMask : ByteArray := ByteArray.empty
  outKey : ByteArray := ByteArray.empty
  outMask : ByteArray := ByteArray.empty
  block : ByteArray := ByteArray.empty
  sent : UInt32 := 0
  made : UInt32 := 0

namespace Copier

/-- A copy channel beside `work`, in its address space, which sees it from `at_` up (18 MiB with
default `room` of 16 MiB). -/
def fresh (work : Channel) (e : Engine) (id : UInt32) (at_ : UInt64) (room : Nat := 0x1000000) : Job Copier := do
  let s := work.session
  let table ← control e.client e.subdevice 0x20801112 (zeros 3212)
  let mut found : Option UInt32 := none
  for i in [0:min (get32 table 4).toNat 32] do
    if get32 table (12 + 100 * i + 8) == Copy.engine then found := some (get32 table (12 + 100 * i + 12))
  let some runList := found | refuse "the firmware's table has no third copy engine"
  -- Confidential mode: set the physical-to-logical copy engine mapping so the firmware prepares
  -- the engines' key slots, then have it derive the engine's keys and return what it lays over nonces.
  let mut inKey := ByteArray.empty
  let mut inMask := ByteArray.empty
  let mut outKey := ByteArray.empty
  let mut outMask := ByteArray.empty
  let mut counters : Option (ByteArray × ByteArray) := none
  let block := set32 (zeros 12) 4 1
  let hidden := (← get).carrier.isSome
  if let some k := (← get).carrier then
    let mut map := zeros 156
    for i in [0:8] do map := set32 map (4 * i) (i + 2).toUInt32
    map := set32 map (4 * 8) 0
    map := set32 map (4 * 9) 1
    for i in [10:32] do map := set32 map (4 * i) 0xf
    for i in [0:4] do map := set32 map (128 + 4 * i) 0xf
    map := set32 map 144 0x3ff
    map := set8 map 148 1
    discard <| control k.client k.subdevice 0x20802a0d map
    let masks ← control k.client k.subdevice 0x20800ae2 (set32 (zeros 76) 0 Copy.keyed)
    if masks.size < 28 then refuse s!"the firmware returned only {masks.size} bytes of copy-engine masks"
    inKey := k.named "Lce00_h2d_user"
    inMask := masks.extract 4 16
    outKey := k.named "Lce00_d2h_user"
    outMask := masks.extract 16 28
    counters := some (block, block)
  let entries : UInt32 := 1024
  let ring ← lend (entries.toNat * 8)
  s.space.map at_ ring.at_ (entries.toNat * 8) (system := ring.system)
  let list ← lend 0x1000
  let listAt := at_ + 0x10000
  s.space.map listAt list.at_ 0x1000 (system := list.system)
  let sentinel ← grab 4096
  let sentinelAt := at_ + 0x20000
  s.space.map sentinelAt sentinel 4096
  let out ← share (room + 4096)
  let totalOut := room + 4096
  let z64 := zeros 65536
  for i in [0:(totalOut + 65535) / 65536] do
    let off := i * 65536
    let n := min 65536 (totalOut - off)
    Hw.store (out + off.toUInt64) (if n == 65536 then z64 else zeros n)
  let outAt := at_ + 0x200000
  s.space.map outAt out (room + 4096) (system := true)
  discard <| s.space.flush
  let methods ← if hidden then grab e.methods else share e.methods
  let own ← grab 4096
  let user ← grab 4096
  -- A channel that enciphers has a page of shared memory the firmware writes its notes to.
  let notes ← if counters.isSome then share 4096 else pure 0
  if notes != 0 then Hw.store notes (zeros 4096)
  let handle ← s.channel e id true at_ entries own user methods (engine := Copy.engine)
    (counters := counters) (notes := notes) (methodsSystem := !hidden)
  discard <| control s.client handle 0xa06f0104 (set32 (zeros 4) 0 Copy.engine)
  discard <| control s.client handle 0xa06f0103 (set8 (zeros 2) 0 1)
  discard <| make s.client handle (0x00040000 ||| Copy.kind) Copy.kind (set32 (set32 (zeros 8) 0 1) 4 Copy.engine)
  let channel : Channel := { session := s, handle, id, user, ring, entries, bell := runList <<< 16 ||| id }
  return { channel, engine := e, list, listAt, sentinelAt, out, outAt, room, inKey, inMask, outKey, outMask, block }

/-- The nonce of the `count`th operation in a direction, before its mask is laid over it. -/
def nonce (c : Copier) (count : UInt32) : ByteArray := set32 c.block 0 count

/-- Brings out `bytes` bytes that the channel sees at `from_`. `after`: a place in the address space
and a number; the card waits until the place holds the number before it copies, which is how this is
put behind work on another channel that ends by writing its mark. In confidential mode the bytes
come enciphered and are opened here; a tag that does not hold is waited on, since the card may be
part way through writing, and refused when `ms` milliseconds are up. -/
def bring (c : Copier) (from_ : UInt64) (bytes : Nat) (after : Option (UInt64 × UInt32) := none)
    (ms : Nat := 2000) : Job (Copier × ByteArray) := do
  if bytes == 0 || bytes > c.room || bytes % 32 != 0 || from_ % 32 != 0 then
    refuse s!"the copy engine is asked for {bytes} bytes at {hex from_.toNat}"
  let hidden := (← get).carrier.isSome
  let tagAt := c.outAt + c.room.toUInt64
  let nonceAt := tagAt + 32
  let markAt := tagAt + 64
  let mark := c.mark + 1
  let two (a : UInt64) : Array UInt32 := #[(a >>> 32).toUInt32, a.toUInt32]
  let host (place : UInt64) (value how : UInt32) : Array UInt32 :=
    #[commands 0 0x005c 5, place.toUInt32 &&& 0xfffffffc, (place >>> 32).toUInt32, value, 0, how]
  let mut words : Array UInt32 := #[commands Copy.slot 0x0000 1, Copy.kind]
  -- Wait for the number, letting other channels run meanwhile.
  if let some (place, value) := after then words := words ++ host place value 0x00001000
  -- Encipher, with where the tag and the nonce used are to be written.
  if hidden then
    words := words ++ #[commands Copy.slot 0x0500 1, 0, commands Copy.slot 0x0530 4] ++ two tagAt ++ two nonceAt
  -- From, to, how many bytes, and go: one line, both sides plain bytes in a row, by address in the
  -- channel's space, written out when done.
  words := words ++ #[commands Copy.slot 0x0400 4] ++ two from_ ++ two c.outAt
    ++ #[commands Copy.slot 0x0418 1, bytes.toUInt32, commands Copy.slot 0x0300 1, if hidden then 0x04100186 else 0x04000186]
  -- Ordinary mode: a mark when the engine is idle. In confidential mode the tag is the mark.
  if !hidden then words := words ++ host markAt mark 0x00100001
  let trailer := c.out + c.room.toUInt64
  Hw.store trailer (zeros 96)
  c.list.store 0 (words.foldl push32 ByteArray.empty)
  let channel ← c.channel.run c.engine c.listAt words.size
  let c := { c with channel, mark }
  if !hidden then
    if !(← waitFor ms do return (← Hw.load32 (trailer + 64)) == mark) then
      discard <| heard
      refuse s!"the copy engine did not finish in {ms} ms"
    return (c, ← Hw.load c.out bytes.toUSize)
  let count := c.made + 1
  let nonce := ByteArray.mk ((Array.range 12).map fun i => (c.nonce count).get! i ^^^ c.outMask.get! i)
  let until_ := (← Efi.millis).toNat + ms
  let mut seen := false
  for _ in [0:ms * 1000000] do
    let tag ← Hw.load trailer 16
    if tag != zeros 16 then
      seen := true
      let bytes_ ← Hw.load c.out bytes.toUSize
      if let some plain := Crypto.Quick.decrypt? c.outKey nonce ByteArray.empty bytes_ tag then
        return ({ c with made := count }, plain)
    if (← Efi.millis).toNat ≥ until_ then break
    Hw.pause
  discard <| heard
  if !seen then refuse s!"the copy engine wrote no tag in {ms} ms"
  refuse s!"what the copy engine enciphered does not open: tag {shown (← Hw.load trailer 16)}, the nonce it says it used {shown (← Hw.load (trailer + 32) 12)}, ours {shown (c.nonce count)}, laid over with {shown c.outMask}"

/-- Sends `plain` into card memory at `to_` (an address in the channel's space). In confidential mode
this side enciphers `plain` into shared memory and the copy engine deciphers it straight into card
memory, followed by a 32-byte enciphered sentinel that confirms completion and channel health. -/
def send (c : Copier) (to_ : UInt64) (plain : ByteArray) (ms : Nat := 5000) : Job Copier := do
  let bytes := plain.size
  if bytes == 0 || bytes > c.room || bytes % 32 != 0 || to_ % 32 != 0 then
    refuse s!"the copy engine is asked to send {bytes} bytes to {hex to_.toNat}"
  let hidden := (← get).carrier.isSome
  let tagAt := c.outAt + c.room.toUInt64
  let markAt := tagAt + 64
  let sentOutAt := tagAt + 128
  let sentTagAt := tagAt + 160
  let sentNonceAt := tagAt + 192
  let trailer := c.out + c.room.toUInt64
  let two (a : UInt64) : Array UInt32 := #[(a >>> 32).toUInt32, a.toUInt32]
  let host (place : UInt64) (value how : UInt32) : Array UInt32 :=
    #[commands 0 0x005c 5, place.toUInt32 &&& 0xfffffffc, (place >>> 32).toUInt32, value, 0, how]
  let mark := c.mark + 1
  if !hidden then
    Hw.store c.out plain
    Hw.store (trailer + 64) (zeros 4)
    let words : Array UInt32 :=
      #[commands Copy.slot 0x0000 1, Copy.kind,
        commands Copy.slot 0x0400 4] ++ two c.outAt ++ two to_
      ++ #[commands Copy.slot 0x0418 1, bytes.toUInt32, commands Copy.slot 0x0300 1, 0x04000186]
      ++ host markAt mark 0x00100001
    c.list.store 0 (words.foldl push32 ByteArray.empty)
    let channel ← c.channel.run c.engine c.listAt words.size
    if !(← waitFor ms do return (← Hw.load32 (trailer + 64)) == mark) then
      discard <| heard
      refuse s!"the copy engine did not finish sending in {ms} ms"
    return { c with channel, mark }
  let inCount := c.sent + 1
  let inNonce := ByteArray.mk ((Array.range 12).map fun i => (c.nonce inCount).get! i ^^^ c.inMask.get! i)
  let (hiddenBytes, tag) := Crypto.Quick.encrypt c.inKey inNonce ByteArray.empty plain
  Hw.store c.out hiddenBytes
  Hw.store trailer tag
  Hw.store (trailer + 128) (zeros 96)
  let words : Array UInt32 :=
    #[commands Copy.slot 0x0000 1, Copy.kind,
      commands Copy.slot 0x0500 1, 1,
      commands Copy.slot 0x0514 2] ++ two tagAt
    ++ #[commands Copy.slot 0x0400 4] ++ two c.outAt ++ two to_
    ++ #[commands Copy.slot 0x0418 1, bytes.toUInt32, commands Copy.slot 0x0300 1, 0x04100186,
         commands Copy.slot 0x0500 1, 0,
         commands Copy.slot 0x0530 4] ++ two sentTagAt ++ two sentNonceAt
    ++ #[commands Copy.slot 0x0400 4] ++ two c.sentinelAt ++ two sentOutAt
    ++ #[commands Copy.slot 0x0418 1, 32, commands Copy.slot 0x0300 1, 0x04100186]
  c.list.store 0 (words.foldl push32 ByteArray.empty)
  let channel ← c.channel.run c.engine c.listAt words.size
  let outCount := c.made + 1
  let outNonce := ByteArray.mk ((Array.range 12).map fun i => (c.nonce outCount).get! i ^^^ c.outMask.get! i)
  let until_ := (← Efi.millis).toNat + ms
  let mut seen := false
  for _ in [0:ms * 1000000] do
    let sTag ← Hw.load (trailer + 160) 16
    if sTag != zeros 16 then
      seen := true
      let sBytes ← Hw.load (trailer + 128) 32
      if let some sPlain := Crypto.Quick.decrypt? c.outKey outNonce ByteArray.empty sBytes sTag then
        if sPlain != zeros 32 then refuse "the copy engine's sentinel after decrypt was not zero"
        return { c with channel, mark, sent := inCount, made := outCount }
    if (← Efi.millis).toNat ≥ until_ then break
    Hw.pause
  discard <| heard
  if !seen then refuse s!"the copy engine did not confirm decrypt in {ms} ms"
  refuse s!"the copy engine's sentinel after decrypt did not open (tag {shown (← Hw.load (trailer + 160) 16)})"

end Copier

end Uniml.Gpu
