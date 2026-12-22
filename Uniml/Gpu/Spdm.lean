import Uniml.Gpu.Fsp

/-! # Messages of the key exchange, to the card and back

In confidential mode the card's first-stage image does a key exchange (SPDM) with whoever starts the
card, before the firmware proper runs. `trial/cc/README.md` has what NVIDIA's published driver does,
with the source for each fact; this follows its sections 1.3, 2.1 and 2.2.

One buffer in memory shared with the card carries both directions. A message is put at its start
behind twelve bytes that say what kind it is and how long; a word written to a register of the
card's says it is there, and the same register says when the answer is. Everything read back is the
host's word as much as the card's until the exchange has checked the card's signature: lengths are
held to the buffer, and nothing here trusts what a message says. -/

namespace Uniml.Gpu.Spdm

open Kernel

/-- The buffer: this much shared memory, of which this much is told to the card. -/
def bufferBytes : Nat := 0x2000
def usable : Nat := 0x1200

/-- The register the two sides signal through, and the words they write. -/
def mailbox : UInt32 := 0x00110040
def cardWaiting : UInt32 := 0x59D3B007
def keysReady : UInt32 := 0x59D35DED
def requestThere : UInt32 := 0xAFAFAFAF
def answerThere : UInt32 := 0xFAFAFAFA

structure Link where
  card : Card
  /-- Where the buffer is, in shared memory. -/
  buffer : UInt64

/-- A message of `kind` (0 plain, 1 secured, 2 secured for the application) put in the buffer. -/
def Link.put (l : Link) (kind : UInt32) (message : ByteArray) : IO Unit := do
  if 12 + message.size > usable then throw (IO.userError "key exchange: a message too long for the buffer")
  Hw.store l.buffer (push32 (push32 (push32 ByteArray.empty kind) message.size.toUInt32) 0x10 ++ message)

/-- What is in the buffer, taken as an answer: its kind and its bytes. -/
def Link.take (l : Link) : IO (UInt32 × ByteArray) := do
  let head ← Hw.load l.buffer 12
  let size := (get32 head 4).toNat
  if get32 head 8 != 0x10 then throw (IO.userError s!"key exchange: an answer of version {hex (get32 head 8).toNat}")
  if 12 + size > usable then throw (IO.userError s!"key exchange: an answer that says it is {size} bytes long")
  return (get32 head 0, ← Hw.load (l.buffer + 12) size.toUSize)

/-- One message sent and its answer awaited for `patience` milliseconds, before the firmware
proper runs: the card is told through its register, and tells back the same way. Once the firmware
runs, a message is put, the firmware is asked to pass it on, and the answer is taken. -/
def Link.exchange (l : Link) (kind : UInt32) (message : ByteArray) (patience : Nat := 4000) : IO (UInt32 × ByteArray) := do
  l.put kind message
  l.card.write mailbox requestThere
  let answered ← waitFor patience do return (← l.card.read mailbox) == answerThere
  if !answered then
    throw (IO.userError s!"key exchange: no answer (the register reads {hex (← l.card.read mailbox).toNat})")
  l.take

end Uniml.Gpu.Spdm
