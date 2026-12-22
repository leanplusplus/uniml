import Uniml.HwSecond
import Uniml.Gpu.Files
import Kernel.Efi

/-! # The card's security processor

An H100 has a small processor of its own that is running before anything else on the card is, from
code in the card. It alone can start the card's main firmware: it is handed the first-stage image with
its hash, public key and signature, checks them against what NVIDIA put in the card, and runs the
image, which then loads the rest. This is how it is asked.

Messages go through a little memory of the processor's that is reached a word at a time through two
registers, with two more registers to say a message is there. After nouveau's `fsp/gh100.c`. -/

namespace Uniml.Gpu

open Kernel

/-- The card: where its registers are. -/
structure Card where
  registers : UInt64

def Card.read (c : Card) (register : UInt32) : BaseIO UInt32 := Hw.read (c.registers + register.toUInt64) 4

def Card.write (c : Card) (register value : UInt32) : BaseIO Unit := Hw.write (c.registers + register.toUInt64) 4 value

/-- Asks `ready` again and again for up to `ms` milliseconds. Whether it came true. -/
def waitFor (ms : Nat) (ready : IO Bool) : IO Bool := do
  waitUntil ((← Efi.millis).toNat + ms)
where
  waitUntil (end_ : Nat) : IO Bool := do
    -- Bounded by the clock, and by a count far beyond what the time allows, should the clock stand still.
    for _ in [0:ms * 1000000] do
      if ← ready then return true
      if (← Efi.millis).toNat > end_ then return false
      Hw.pause
    return false

namespace Fsp

def bootStatus : UInt32 := 0x000200bc
def memoryControl : UInt32 := 0x008f2ac0
def memoryData : UInt32 := 0x008f2ac4
def sendHead : UInt32 := 0x008f2c00
def sendTail : UInt32 := 0x008f2c04
def answerHead : UInt32 := 0x008f2c80
def answerTail : UInt32 := 0x008f2c84

/-- Whether the security processor has finished starting itself, which it does unasked when the card
is reset. Nothing can be asked of it before. -/
def started (c : Card) : IO Bool := waitFor 4000 do return (← c.read bootStatus) == 0xff

/-- The request to run a first-stage image that lies at `image` in shared memory, with the arguments
it is to be given at `arguments`. The card keeps `reserved` bytes of its own memory back at the top,
and puts a megabyte of its start-up tables below that. -/
def request (fmc : Fmc) (image arguments : UInt64) (reserved : Nat) : ByteArray := Id.run do
  -- One packet, whole (first and last). Then: NVIDIA's own kind of message, of type 0x14.
  let mut m := push32 (push32 .empty 0xc0000000) 0x1410de7e
  -- Version 1, and the length of what follows the two headers.
  m := (m.push 1).push 0
  m := (m.push (860 : Nat).toUInt8).push (860 / 256 : Nat).toUInt8
  m := push64 m image
  m := push32 (push64 m 0) 0
  m := push32 (push64 m (roundUp reserved 0x200000).toUInt64) 0x100000
  m := m ++ fmc.hash ++ fmc.publicKey ++ fmc.signature
  return push64 m arguments

/-- Puts `message` (a whole number of words) where the security processor reads, and says so. -/
def send (c : Card) (message : ByteArray) : IO Unit := do
  if message.size % 4 != 0 || message.isEmpty then throw (IO.userError "security processor: a message of no whole words")
  -- Whatever was sent before has been taken.
  if !(← waitFor 2000 do return (← c.read sendHead) == (← c.read sendTail)) then
    throw (IO.userError "security processor: it never took the last message")
  c.write memoryControl 0x01000000
  for i in [0:message.size / 4] do
    c.write memoryData (get32 message (i * 4))
  c.write sendTail (message.size - 4).toUInt32
  c.write sendHead 0

/-- The security processor's answer, of at most `most` bytes. -/
def receive (c : Card) (most : Nat) : IO ByteArray := do
  if !(← waitFor 2000 do return (← c.read answerHead) != (← c.read answerTail)) then
    throw (IO.userError "security processor: no answer")
  let head ← c.read answerHead
  let tail ← c.read answerTail
  let size := (tail - head).toNat + 4
  if size % 4 != 0 || size > most then throw (IO.userError s!"security processor: an answer of {size} bytes")
  c.write memoryControl 0x02000000
  let mut answer := ByteArray.empty
  for _ in [0:size / 4] do
    answer := push32 answer (← c.read memoryData)
  c.write answerTail 0
  c.write answerHead 0
  return answer

/-- Asks for the first-stage image to be run, and reads the verdict. -/
def run (c : Card) (fmc : Fmc) (image arguments : UInt64) (reserved : Nat) : IO Unit := do
  send c (request fmc image arguments reserved)
  let answer ← receive c 64
  if answer.size < 20 then throw (IO.userError s!"security processor: an answer of {answer.size} bytes")
  let packet := get32 answer 0
  let kind := get32 answer 4
  if packet >>> 30 != 3 then throw (IO.userError s!"security processor: an answer in pieces ({hex packet.toNat})")
  if kind != 0x1510de7e then throw (IO.userError s!"security processor: an answer of another kind ({hex kind.toNat})")
  if get32 answer 12 != 0x14 then throw (IO.userError s!"security processor: an answer to something else ({hex (get32 answer 12).toNat})")
  let verdict := get32 answer 16
  if verdict != 0 then throw (IO.userError s!"security processor: it refused the first-stage image, error {hex verdict.toNat}")

end Fsp

end Uniml.Gpu
