import Uniml.Gpu.Queue
import Uniml.Gpu.Exchange

/-! # Starting the card's firmware

What has to be in memory shared with the card before its security processor is asked to start it, the
asking, and the wait for the firmware to say it is up. After nouveau's `gsp/gh100.c` and
`gsp/rm/r535/gsp.c`, for firmware 570.144.

The firmware runs on the card. It is not this program's and is not trusted by it for anything but
doing what a graphics card does. In the card's ordinary mode, which is all that is here, everything
below crosses memory the host can read and write. -/

namespace Uniml.Gpu

open Kernel

/-- The three firmware files as a start needs them: two read into parts, and the third where it lies
in shared memory. -/
structure Firmware where
  fmc : Fmc
  loader : Loader
  /-- Where the firmware proper lies, a whole number of pages from a page boundary. -/
  image : UInt64
  imageBytes : Nat
  /-- The signature that goes with this kind of card in its ordinary mode, as the file has it. -/
  signature : ByteArray
  /-- And the one for its confidential mode. -/
  signatureConfidential : ByteArray

/-- What is known of the machine the card sits in, for the firmware to be told. -/
structure Seat where
  /-- Where the card's three address ranges are in the machine's memory. -/
  registers : UInt64
  memory : UInt64
  instance_ : UInt64
  /-- Bus, device and function as one number. -/
  place : UInt32
  /-- Device and vendor, and the same of the board, as the card's configuration gives them. -/
  identity : UInt32
  board : UInt32
  revision : UInt32

/-- A running firmware: the queues, and what it said of itself. -/
structure Running where
  queues : Queues
  /-- Bytes of memory the card has, as its registers say. -/
  memory : UInt64
  /-- The handles the firmware made for this side to ask it things with. -/
  client : UInt32
  device : UInt32
  subdevice : UInt32
  /-- The memory the firmware reports as usable: where each stretch starts and ends. -/
  regions : Array (UInt64 × UInt64)
  name : String
  /-- In confidential mode, what was agreed with the card, and its signed attestation evidence. -/
  keys : Option Exchange.Keys := none
  cardProof : Option Exchange.CardProof := none

/-- Shared memory holding `bytes`, zero to the end of its last page. -/
def place (bytes : ByteArray) : IO UInt64 := do
  let at_ ← Hw.allocSecond (max bytes.size 1).toUSize
  if at_ == 0 then throw (IO.userError "no shared memory left for the card")
  Hw.store at_ bytes
  return at_

/-- A name of up to eight letters as one number, first letter highest. -/
def tag (name : String) : UInt64 := name.toUTF8.foldl (fun n b => n <<< 8 ||| b.toUInt64) 0

/-- A buffer the firmware logs into: 64 KiB, with the addresses of its own pages from its second word
on. Its first word is the firmware's, to say how far it has written. -/
def logBuffer : IO UInt64 := do
  let at_ ← place (zeros 0x10000)
  let mut pages := ByteArray.empty
  for i in [0:16] do
    pages := push64 pages (at_ + (i * page).toUInt64)
  Hw.store (at_ + 8) pages
  return at_

/-- The three-level table by which the firmware finds its own image in this machine's memory: a page
naming a page that names the pages that name the image's pages. -/
def imageTable (image : UInt64) (bytes : Nat) : IO UInt64 := do
  let leaves := roundUp (bytes / page * 8) page
  if leaves > 512 * page then throw (IO.userError "firmware: larger than its table can name")
  let mut entries := ByteArray.empty
  for i in [0:roundUp bytes page / page] do
    entries := push64 entries (image + (i * page).toUInt64)
  let low ← place (entries ++ zeros (leaves - entries.size))
  let mut middle := ByteArray.empty
  for i in [0:leaves / page] do
    middle := push64 middle (low + (i * page).toUInt64)
  let middleAt ← place (middle ++ zeros (page - middle.size))
  place (push64 .empty middleAt ++ zeros (page - 8))

/-- What the firmware is told of the machine. -/
def systemInfo (seat : Seat) : ByteArray := Id.run do
  let mut b := zeros 928
  b := set64 b 0 seat.registers
  b := set64 b 8 seat.memory
  b := set64 b 16 seat.instance_
  b := set64 b 32 seat.place.toUInt64
  -- The highest address a program may have, as Linux on this kind of processor has it.
  b := set64 b 72 0x7ffffffff000
  -- Where in its registers the card shows its own configuration.
  b := set32 b 80 0x00092000
  b := set32 b 84 0x1000
  b := set32 b 88 seat.identity
  b := set32 b 92 seat.board
  b := set32 b 96 seat.revision
  return b

/-- The three settings nouveau gives the firmware: resets by the bus allowed, the card's
configuration kept across them, and a card it has no name for started all the same. -/
def settings : ByteArray := Id.run do
  let names := #["RMSecBusResetEnable", "RMForcePcieConfigSave", "RMDevidCheckIgnore"]
  let mut head := push32 (push32 .empty 0) names.size.toUInt32
  let mut tail := ByteArray.empty
  for name in names do
    -- Where the name is, a number of four bytes, its value.
    head := push32 (push32 (push32 (push32 head (8 + names.size * 16 + tail.size).toUInt32) 1) 1) 4
    tail := tail ++ name.toUTF8 ++ zeros 1
  let all := head ++ tail
  return set32 all 0 all.size.toUInt32

/-- The memory the firmware keeps for itself on the card, in bytes, for a card with `memory` bytes. -/
def heapBytes (memory : UInt64) : Nat :=
  let gigabytes := (memory.toNat + (1 <<< 30) - 1) >>> 30
  (22 <<< 20) + (14 <<< 20) + roundUp (gigabytes * (96 <<< 10)) (1 <<< 20) + roundUp ((48 <<< 10) * 2048) (1 <<< 20)

/-- The plain letters among `bytes`, up to the first zero. -/
def text (bytes : ByteArray) : String := Id.run do
  let mut s := ""
  for b in bytes do
    if b == 0 then break
    if b ≥ 32 && b < 127 then s := s.push (Char.ofNat b.toNat)
  return s

/-- For reading by eye: a short run of bytes in sixteens, a long one as the runs of plain letters in it. -/
def shown (bytes : ByteArray) : String := Id.run do
  if bytes.size ≤ 64 then return String.join (bytes.toList.map fun b => hex b.toNat 2)
  let mut all := ""
  let mut run := ""
  for b in bytes do
    if b ≥ 32 && b < 127 then run := run.push (Char.ofNat b.toNat)
    else
      if run.length ≥ 4 then all := all ++ run ++ " | "
      run := ""
  return if run.length ≥ 4 then all ++ run else all

/-- What the firmware sends unasked while it starts and after, with what to say of each. -/
def notice (m : Message) : String :=
  let what := match m.function with
    | 0x1002 => "a list of register writes it wants done (NOT done)"
    | 0x1003 => "an event"
    | 0x1004 =>
      if m.body.size < 40 then "word that a channel was stopped" else
        s!"word that channel {get32 m.body 4} was stopped: error {get32 m.body 16}, memory fault of kind {get32 m.body 36} at address {hex (get32 m.body 32).toNat}{hex (get32 m.body 28).toNat 8}"
    | 0x1005 => "word of a memory fault"
    | 0x1006 => "an error: " ++ text (m.body.extract 12 268)
    | 0x100c => "a line of its log"
    | 0x101c => "a note that its registers are locked or unlocked"
    | 0x1020 => "a record"
    | _ => "something"
  -- A record of something the firmware did not expect: who says so, then what it noted, as it is.
  if m.function == 0x1020 then
    s!"firmware sent a record (kind 1020, {m.body.size} bytes): {String.join (m.body.toList.map fun b => hex b.toNat 2)}"
  else
  s!"firmware sent {what} (kind {hex m.function.toNat 4}, {m.body.size} bytes): {shown m.body}"

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop`.
set_option compiler.ownership.check false in
/-- Waits up to `ms` milliseconds for a message of kind `function`, passing over others and saying
so with `say`. The message, and the queues after it. With `strict` off an answer that says the
request failed is returned like any other, for the caller to judge with the queues kept. -/
def await (q : Queues) (function : UInt32) (ms : Nat) (say : String → IO Unit) (strict : Bool := true) : IO (Message × Queues) := do
  let end_ := (← Efi.millis).toNat + ms
  let mut q := q
  for _ in [0:ms * 1000000] do
    let (message, after) ← q.pull
    q := after
    match message with
    | some m =>
      if m.function == function then
        if m.result != 0 && strict then throw (IO.userError s!"firmware: request {function} failed with {hex m.result.toNat}")
        return (m, q)
      say (notice m)
    | none =>
      if (← Efi.millis).toNat > end_ then break
      Hw.pause
  throw (IO.userError s!"firmware: no message of kind {hex function.toNat 4} in {ms} ms")

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles `_pconst` reuse on indirect `.fvar` calls.
set_option compiler.ownership.check false in
/-- Starts the firmware and returns when it has said it is up and what it has. `say` is given a line
for each step. Once only: a card that has been started is started again only after a reset. -/
def start (c : Card) (fw : Firmware) (seat : Seat) (say : String → IO Unit) : IO Running := do
  if !(← Fsp.started c) then throw (IO.userError s!"security processor: not started (status {hex (← c.read Fsp.bootStatus).toNat})")
  say "the card's security processor is up"
  -- How much memory the card has, in megabytes, from a register that can be read before anything runs.
  let memory := (← c.read 0x001183a4).toUInt64 <<< 20
  say s!"the card says it has {memory >>> 20} MiB"
  -- Which mode the card was put in before it was last reset, by its own account. The firmware has a
  -- signature for each. This is the host's word: the card is believed about its mode only once its
  -- attestation has been checked, which nothing here does yet.
  let mode := (← c.read 0x001182cc) &&& 3
  let confidential := mode == 1
  if mode != 0 then say s!"the card says it is in confidential mode ({mode})"
  let signature := if confidential then fw.signatureConfidential else fw.signature
  -- The first-stage image and the boot loader, where the card can read them.
  let fmcAt ← place fw.fmc.image
  let loaderAt ← place fw.loader.image
  let signatureAt ← place (signature ++ zeros (roundUp signature.size 256 - signature.size))
  let table ← imageTable fw.image fw.imageBytes
  -- What the firmware is given when it starts: three buffers to log into, and its arguments, which
  -- say where the queues are.
  let queuesAt ← place (zeros Queues.bytes)
  let mut q ← Queues.lay queuesAt
  let arguments ← place <| Id.run do
    let mut b := zeros page
    b := set64 b 0 queuesAt
    b := set32 b 8 (Queues.bytes / page).toUInt32
    b := set64 b 16 page.toUInt64
    b := set64 b 24 (page + 0x40000).toUInt64
    -- Its stack in its own data memory.
    return set8 b 48 1
  let mut regions := ByteArray.empty
  for (name, at_, size) in [("LOGINIT", ← logBuffer, 0x10000), ("LOGINTR", ← logBuffer, 0x10000),
                            ("LOGRM", ← logBuffer, 0x10000), ("RMARGS", arguments, page)] do
    -- A name, where, how long, in one piece, in this machine's memory.
    regions := push64 (push64 (push64 regions (tag name)) at_) size.toUInt64
    regions := regions ++ ByteArray.mk #[1, 1, 0, 0, 0, 0, 0, 0]
  let regionsAt ← place (regions ++ zeros (page - regions.size))
  -- The first two requests wait in the queue for the firmware to find when it starts. In
  -- confidential mode they may not: they go later, enciphered, once there are keys.
  if !confidential then
    q ← q.push c 72 (systemInfo seat) (numbered := false)
    q ← q.push c 73 settings (numbered := false)
  -- In confidential mode, a buffer for the key exchange the first-stage image will want.
  let exchangeAt ← if confidential then place (zeros Spdm.bufferBytes) else pure 0
  -- The description of what is to be loaded and how the card's memory is to be laid out around it.
  let reserved := 0x200000
  let description ← place <| Id.run do
    let mut b := zeros 256
    b := set64 b 0 0xdc3aae21371a60b3
    b := set64 b 8 1
    b := set64 b 16 table
    b := set64 b 24 fw.imageBytes.toUInt64
    b := set64 b 32 loaderAt
    b := set64 b 40 fw.loader.image.size.toUInt64
    b := set64 b 48 fw.loader.codeOffset.toUInt64
    b := set64 b 56 fw.loader.dataOffset.toUInt64
    b := set64 b 64 fw.loader.manifestOffset.toUInt64
    b := set64 b 72 signatureAt
    b := set64 b 80 (roundUp signature.size 256).toUInt64
    b := set64 b 104 reserved.toUInt64
    b := set64 b 128 (heapBytes memory).toUInt64
    b := set64 b 160 0x100000
    return set64 b 192 (128 * 1024)
  -- The first-stage image's own arguments: where that description is, and where the firmware's are.
  let handover ← place <| Id.run do
    let mut b := zeros 80
    b := set32 b 8 1
    b := set32 b 12 256
    b := set64 b 16 description
    b := set8 b 36 1
    b := set32 b 40 2
    b := set64 b 48 regionsAt
    if confidential then
      -- The buffer is in this machine's memory, at this address, and this much of it may be used.
      b := set32 b 56 1
      b := set64 b 64 exchangeAt
      b := set32 b 72 Spdm.usable.toUInt32
    return b
  say s!"shared memory laid out: first-stage image at {hex fmcAt.toNat}, firmware table at {hex table.toNat}, queues at {hex queuesAt.toNat}"
  Fsp.run c fw.fmc fmcAt handover reserved
  say "the security processor accepted the first-stage image"
  let mut agreed : Option Exchange.Keys := none
  if confidential then
    -- The card's main processor's registers become readable, then the first-stage image's part
    -- that does the key exchange says it is waiting (`trial/cc/README.md`, 1.2, steps 4 and 5).
    let began := (← Efi.millis).toNat
    let readable ← waitFor 4000 do
      let v ← c.read 0x001100f4
      return v != 0 && v &&& 0xffffff00 != 0xbadf4100
    if !readable then
      throw (IO.userError s!"confidential mode: the main processor's registers did not become readable ({hex (← c.read 0x001100f4).toNat})")
    let waiting ← waitFor 4000 do return (← c.read Spdm.mailbox) != 0
    let word ← c.read Spdm.mailbox
    say s!"at {(← Efi.millis).toNat - began} ms the card's mailbox reads {hex word.toNat}, the second {hex (← c.read 0x00110044).toNat}, lock {hex (← c.read 0x001100f4).toNat}"
    if !waiting || word != Spdm.cardWaiting then
      throw (IO.userError s!"confidential mode: the card did not say it waits for a key exchange (mailbox {hex word.toNat})")
    say "the card waits for a key exchange"
    -- The key exchange, whole. What it proves and what it does not is said in `Exchange.lean`.
    let link : Spdm.Link := { card := c, buffer := exchangeAt }
    let started := (← Efi.millis).toNat
    let keys ← Exchange.establish link (fun n => Platform.random n.toUSize) say
    say s!"keys agreed with the card in {(← Efi.millis).toNat - started} ms (session {hex keys.session.toNat})"
    agreed := some keys
    -- From here every message to the firmware and from it is hidden under keys made from what
    -- was agreed. The first two requests go now, and the card is told the keys are in use.
    q := { q with cipher := some { out := keys.named "cpu_gsp_locked_rpc", back := keys.named "gsp_cpu_locked_rpc" } }
    q ← q.push c 72 (systemInfo seat) (numbered := false)
    q ← q.push c 73 settings (numbered := false)
    c.write Spdm.mailbox Spdm.keysReady
    if !(← waitFor 4000 do return (← c.read Spdm.mailbox) == 0) then
      throw (IO.userError s!"confidential mode: the card did not take the word that keys are ready (mailbox {hex (← c.read Spdm.mailbox).toNat})")
    say "the first two requests are in the queue, hidden, and the card has been told the keys are ready"
  -- The first-stage image runs with the card's main processor shut off from this side. It says it is
  -- done by letting go; until then one of its registers holds where its arguments are, and afterwards
  -- nothing, or an error.
  let mut word : UInt32 := 0
  let mut released := false
  let end_ := (← Efi.millis).toNat + 8000
  for _ in [0:8000000] do
    word ← c.read 0x00110040
    if word != 0 && word &&& 0xffffff00 == 0xbadf4100 then pure ()
    else if word != 0 && ((← c.read 0x00110044).toUInt64 <<< 32 ||| word.toUInt64) != handover then released := true
    else if (← c.read 0x001100f4) &&& 0x2000 == 0 then released := true
    if released || (← Efi.millis).toNat > end_ then break
  if !released then throw (IO.userError s!"first-stage image: it did not finish (register {hex word.toNat})")
  if word != 0 then throw (IO.userError s!"first-stage image: it failed with {hex word.toNat}")
  say "the first-stage image finished and let go of the main processor"
  c.write 0x00110080 fw.loader.appVersion
  let state ← c.read 0x00111388
  if state &&& 0x80 == 0 then throw (IO.userError s!"the card's main processor is not running (state {hex state.toNat})")
  say "the card's main processor is running the firmware"
  let (_, up) ← await q 0x1001 10000 say
  q := up
  say "the firmware says it is up"
  -- What it has: asked with an empty form it fills in.
  q ← q.push c 65 (zeros 1656)
  let (info, told) ← await q 65 5000 say
  q := told
  if info.body.size < 1656 then throw (IO.userError s!"firmware: it described itself in {info.body.size} bytes")
  let mut usable := #[]
  let count := min (get32 info.body 344).toNat 16
  for i in [0:count] do
    let at_ := 352 + i * 48
    -- Not held back, and not the protected part. In confidential mode all of the card's memory is
    -- the protected part, and that is what there is to use.
    if confidential then
      say s!"memory from {hex (get64 info.body at_).toNat 12} to {hex (get64 info.body (at_ + 8)).toNat 12}: held back {hex (get64 info.body (at_ + 16)).toNat}, and of it the firmware says {shown (info.body.extract (at_ + 24) (at_ + 48))}"
    if get64 info.body (at_ + 16) == 0 && (confidential || get8 info.body (at_ + 30) == 0) then
      usable := usable.push (get64 info.body at_, get64 info.body (at_ + 8))
  let client := get32 info.body 1600
  let subdevice := get32 info.body 1608
  let mut cardProof : Option Exchange.CardProof := none
  if let some keys := agreed then
    -- What the card says it runs, signed by it over 32 bytes it could not have known. Now that
    -- the firmware runs, a message for the card's side of the exchange is put in the buffer and
    -- the firmware is asked to pass it on (`trial/cc/README.md`, 2.3).
    let link : Spdm.Link := { card := c, buffer := exchangeAt }
    let asked := (← Efi.millis).toNat
    let mut passed := q
    let nonce ← Platform.random 32
    -- The queues cannot be carried out of the function given to `measurements`, so the request
    -- is made here around it: put, ask, take.
    let request := ByteArray.mk #[0x11, 0xe0, 0x01, 0xff] ++ nonce ++ ByteArray.mk #[0]
    link.put 1 (Exchange.secure keys.session keys.requestKey keys.requestSalt keys.sent request)
    let mut ask := zeros 24
    ask := set32 ask 0 client
    ask := set32 ask 4 subdevice
    ask := set32 ask 8 0x20800ad9
    ask := set32 ask 16 192
    passed ← passed.push c 76 (ask ++ set8 (zeros 192) 4 3)
    let (answer, after) ← await passed 76 4000 say
    passed := after
    q := passed
    if get32 answer.body 12 != 0 then
      throw (IO.userError s!"confidential mode: the firmware refused to pass measurements request ({hex (get32 answer.body 12).toNat})")
    if answer.body.size < 24 + 192 || get32 answer.body (24 + 168) != 0 then
      throw (IO.userError s!"confidential mode: the card's SPDM side refused measurements ({if answer.body.size ≥ 24 + 192 then hex (get32 answer.body (24 + 168)).toNat else "short"})")
    let (measured, keys) ← Exchange.measurements keys nonce (fun _ => link.take)
    agreed := some keys
    cardProof := some { chain := keys.chainBytes, signed := measured.signed,
                        signature := measured.signature, record := measured.record }
    say s!"the card's measurements in {(← Efi.millis).toNat - asked} ms: {measured.blocks} of them in {measured.record.size} bytes, signed by the key in its certificate; SHA-384 of what it signed {Exchange.hexOf (Tls.Sha512.hash384 measured.signed)}"
    for line in measured.lines do say s!"measurement {line}"
  return { queues := q, memory, regions := usable, name := text (info.body.extract 1260 1324),
           client := get32 info.body 1600, device := get32 info.body 1604, subdevice := get32 info.body 1608,
           keys := agreed, cardProof }

end Uniml.Gpu
