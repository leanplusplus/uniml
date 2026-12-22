import Uniml.Gpu.Fsp
import Uniml.Crypto.Quick

/-! # Messages to and from the card's firmware

Once it runs, the firmware is spoken to through two queues in memory shared with it: one this side
writes and it reads, one it writes and this side reads. Each is a header page and then 63 slots of a
page each. A message is a 48-byte queue header (a checksum, a count, how many slots it takes), a
32-byte header saying what is asked and how long it is, and then what the request itself says. It
takes whole slots and may run round the end of the queue to its beginning.

After nouveau's `gsp/rm/r535/rpc.c`. A request longer than sixteen slots would have to be sent in
pieces; nothing here is, and one is refused.

What the firmware writes is read with every length checked: in the card's ordinary mode this memory
is the host's to write as well.

In the card's confidential mode all of a message after the 48-byte queue header is hidden, out to
the end of its last slot, under keys agreed with the card (`Exchange.lean`), one key for each
direction. The tag is in the first 16 bytes of the queue header and the 16 after them are vouched
for with it. Nothing says which message a hidden one is but its place in the count each side keeps,
so one that is lost or comes twice fails its tag, and that is the end of the conversation.
`trial/cc/README.md`, section 5. -/

namespace Uniml.Gpu

open Kernel

def page : Nat := 4096

/-- The keys messages are hidden under in confidential mode, and how many have gone each way. -/
structure Cipher where
  out : ByteArray
  back : ByteArray
  sent : UInt64 := 0
  received : UInt64 := 0

/-- The nonce of the `count`th message in a direction, the first being 1. -/
def Cipher.nonce (count : UInt64) : ByteArray := push64 ByteArray.empty count ++ zeros 4

/-- The two queues, and the numbering of what is sent. -/
structure Queues where
  /-- The queue this side writes. -/
  send : UInt64
  /-- The queue the firmware writes. -/
  receive : UInt64
  slots : Nat := 63
  sent : UInt32 := 0
  asked : UInt32 := 0
  /-- Set in confidential mode, once there are keys. -/
  cipher : Option Cipher := none

/-- A message the firmware sent. -/
structure Message where
  function : UInt32
  result : UInt32
  body : ByteArray

namespace Queues

/-- The shared memory for both queues with its table of pages in front, as the firmware is told of
it: the table at `memory`, then this side's queue, then the firmware's. `memory` must be `bytes`
long. -/
def bytes : Nat := page + 0x40000 + 0x40000

def lay (memory : UInt64) : BaseIO Queues := do
  let send := memory + page.toUInt64
  let receive := send + 0x40000
  -- The table: where each page of the whole thing is, the table's own page included.
  let mut table := ByteArray.empty
  for i in [0:bytes / page] do
    table := push64 table (memory + (i * page).toUInt64)
  Hw.store memory table
  -- This side's queue says how it is laid out; the firmware's header is the firmware's to write.
  let mut header := zeros 32
  header := set32 header 4 0x40000          -- the queue's size
  header := set32 header 8 page.toUInt32    -- a slot
  header := set32 header 12 63              -- how many
  header := set32 header 20 1               -- the reader's place is in the other queue's header
  header := set32 header 24 32              -- where in a header the reader's place is
  header := set32 header 28 page.toUInt32   -- where the slots begin
  Hw.store send header
  return { send, receive }

/-- Sends request `function` with `body`. `numbered` is false for the two requests put in the queue
before the firmware is started. -/
def push (q : Queues) (c : Card) (function : UInt32) (body : ByteArray) (numbered : Bool := true) : IO Queues := do
  let length := roundUp (48 + roundUp (32 + body.size) 8) page
  if length > 16 * page then throw (IO.userError s!"firmware: a request of {body.size} bytes is more than one message holds")
  let mut m := zeros 80 ++ body ++ zeros (length - 80 - body.size)
  m := set32 m 36 q.sent
  m := set32 m 40 (length / page).toUInt32
  m := set32 m 48 0x03000000
  m := set32 m 52 0x43505256
  m := set32 m 56 (32 + body.size).toUInt32
  m := set32 m 60 function
  m := set32 m 64 0xffffffff
  m := set32 m 68 0xffffffff
  m := set32 m 72 (if numbered then q.asked else 0)
  let mut cipher := q.cipher
  if let some k := q.cipher then
    -- Its number again where the tag will cover it, then everything past the queue header hidden.
    m := set32 m 16 q.sent
    let (hidden, tag) := Crypto.Quick.encrypt k.out (Cipher.nonce (k.sent + 1)) (m.extract 16 32) (m.extract 48 length)
    m := tag ++ m.extract 16 48 ++ hidden
    cipher := some { k with sent := k.sent + 1 }
  let mut sum : UInt64 := 0
  for i in [0:length / 8] do
    sum := sum ^^^ get64 m (i * 8)
  m := set32 m 32 ((sum >>> 32).toUInt32 ^^^ sum.toUInt32)
  -- Room for it: the firmware's place in this queue is kept in the header of its own.
  let need := length / page
  let written := (← Hw.load32 (q.send + 16)).toNat
  if written ≥ q.slots then throw (IO.userError "firmware: this side's queue is in no state it left it in")
  let room : IO Bool := do
    let read := (← Hw.load32 (q.receive + 32)).toNat % q.slots
    return (read + q.slots - written - 1) % q.slots ≥ need
  if !(← waitFor 2000 room) then throw (IO.userError "firmware: it is not reading its queue")
  for i in [0:need] do
    Hw.storeFrom (q.send + (page * (1 + (written + i) % q.slots)).toUInt64) m (i * page).toUSize page.toUSize
  Hw.store32 (q.send + 16) ((written + need) % q.slots).toUInt32
  -- And a register written to say there is something to read.
  c.write 0x00110c00 0
  return { q with sent := q.sent + 1, asked := if numbered then q.asked + 1 else q.asked, cipher }

/-- The next message from the firmware, if a whole one is there, and the queues after it. -/
def pull (q : Queues) : IO (Option Message × Queues) := do
  let read := (← Hw.load32 (q.send + 32)).toNat
  let written := (← Hw.load32 (q.receive + 16)).toNat
  if read ≥ q.slots || written ≥ q.slots then throw (IO.userError s!"firmware: its queue says place {read} and {written} of {q.slots}")
  if read == written then return (none, q)
  let slot (i : Nat) : UInt64 := q.receive + (page * (1 + (read + i) % q.slots)).toUInt64
  let first ← Hw.load (slot 0) page.toUSize
  match q.cipher with
  | none =>
    let length := (get32 first 56).toNat
    if length < 32 || 48 + length > 16 * page then throw (IO.userError s!"firmware: a message that says it is {length} bytes")
    let need := roundUp (48 + length) page / page
    if (written + q.slots - read) % q.slots < need then return (none, q)
    let mut m := first
    for i in [1:need] do
      m := m ++ (← Hw.load (slot i) page.toUSize)
    Hw.store32 (q.send + 32) ((read + need) % q.slots).toUInt32
    return (some { function := get32 m 60, result := get32 m 64, body := m.extract 80 (48 + length) }, q)
  | some k =>
    -- How many slots is in the clear; how long the message is, is not.
    let need := (get32 first 40).toNat
    if need < 1 || need > 16 then throw (IO.userError s!"firmware: a message that says it takes {need} slots")
    if (written + q.slots - read) % q.slots < need then return (none, q)
    let mut m := first
    for i in [1:need] do
      m := m ++ (← Hw.load (slot i) page.toUSize)
    let some plain := Crypto.Quick.decrypt? k.back (Cipher.nonce (k.received + 1)) (m.extract 16 32) (m.extract 48 m.size) (m.extract 0 16)
      | throw (IO.userError s!"firmware: message {k.received + 1} from it does not open under the agreed key")
    let length := (get32 plain 8).toNat
    if length < 32 || 48 + length > need * page then throw (IO.userError s!"firmware: a message that says it is {length} bytes in {need} slots")
    Hw.store32 (q.send + 32) ((read + need) % q.slots).toUInt32
    return (some { function := get32 plain 12, result := get32 plain 16, body := plain.extract 32 length },
            { q with cipher := some { k with received := k.received + 1 } })

end Queues

end Uniml.Gpu
