/-
Jobs for the compute engine, queued and sent together.

A runner owns six megabytes of card memory, mapped into its channel's address space as three large
pages: room for programs (and optional CUDA `.nv.constant2` blobs), for the description and constant
buffer of each queued job, and for baked static command lists. They are in card memory and not in
memory shared with the host because the card reads them for every job, and reading from the host's
memory cost about 3 microseconds a job. It also owns a little shared memory, for the list of commands
that launches the jobs and for the mark the card writes when the engine is idle again: those two the
guest and the card both use.
-/
import Uniml.Gpu.Compute

namespace Uniml.Gpu

open Kernel

structure Runner where
  channel : Channel
  engine : Engine
  /-- The card memory, and where the channel sees it. -/
  card : UInt64
  base : UInt64
  /-- The shared memory, which the channel sees 6 MiB above `base`. -/
  room : Lent
  /-- Bytes of the room's first megabyte, which holds programs and `const2` blobs, in use. -/
  programs : Nat := 0
  /-- Bytes of the static command-list area in card memory in use. -/
  baked : Nat := 0
  /-- Commands queued and not yet sent, and how many jobs they launch. -/
  queued : Array UInt32 := #[]
  jobs : Nat := 0
  mark : UInt32 := 0
  /-- The compute engine has been bound on the channel. -/
  bound : Bool := false
  /-- How many of the queued commands come before the first launch. -/
  lead : Nat := 0
  /-- The processor's count of time spent, over all sendings: writing the list, having the card take
  it, and waiting for the mark. -/
  spent : Array UInt64 := #[0, 0, 0]

namespace Runner

/-- In the 6 MiB card memory:
  - `0x000000..0x0fffff` (1 MiB): programs + optional 64B-aligned `const2` blobs
  - `0x100000..0x2fffff` (2 MiB): 1600 job slots x `0x500` (1280 B): QMD (`+0x000..+0x17f`) + cbuf (`+0x200..+0x4ff`, 768 B)
  - `0x300000..0x47ffff` (1.5 MiB): baked static command lists
  - `0x480000..0x4807ff`: zeroed `c[0x0]` table for NAK jobs -/
def cardBytes : Nat := 0x600000
def slotsAt : UInt64 := 0x100000
def slotBytes : UInt64 := 0x500
def cbufOff : UInt64 := 0x200
def cbufBytes : Nat := 0x300
def slots : Nat := 1600
def bakedAt : UInt64 := 0x300000
def bakedBytes : Nat := 0x180000
def numbersAt : UInt64 := 0x480000

/-- In the shared memory, as the channel sees it from `base`: the list of commands and the mark. -/
def roomBytes : Nat := 0x40000
def listAt : UInt64 := 0x600000
def markAt : UInt64 := 0x620000

/-- The most arrays one job may name. -/
def mostArrays : Nat := 16

/-- Writes bytes, a multiple of four of them, into card memory. -/
def put (address : UInt64) (bytes : ByteArray) : Job Unit := do
  for i in [0:bytes.size / 4] do poke (address + (4 * i).toUInt64) (get32 bytes (4 * i))

/-- A runner on a channel, its memory mapped from `base`: 6 MiB + 256 KiB of the channel's address
space that nothing else uses, on a boundary of 2 MiB, clear of the two stretches the engine keeps for
threads' own memory (see `computeReady`). -/
def fresh (channel : Channel) (engine : Engine) (base : UInt64 := 0x1000000000)
    (createObject : Bool := true) : Job Runner := do
  let card ← grab cardBytes 0x200000
  channel.session.space.mapLarge base card cardBytes
  let room ← lend roomBytes
  channel.session.space.map (base + listAt) room.at_ roomBytes (system := room.system)
  discard <| channel.session.space.flush
  if createObject then
    discard <| make channel.session.client channel.handle 0xbeef00c0 0xcbc0
  return { channel, engine, card, base, room }

/-- Puts a program (and optional `.nv.constant2` blob) in card memory and gives `(runner, code, const2At)`.
Every program has a place of its own for good: the card remembers a program by where it is. -/
def loadWithConst (r : Runner) (p : Program) : Job (Runner × UInt64 × UInt64) := do
  let bytes := p.words.foldl push32 ByteArray.empty
  let at_ := roundUp r.programs 0x1000
  let cStart := roundUp (at_ + bytes.size) 64
  let cBytes := if p.const2.isEmpty then ByteArray.empty else p.const2.foldl push32 ByteArray.empty
  let cEnd := cStart + roundUp cBytes.size 64
  if cEnd > 0x100000 then refuse "no room left for programs"
  put (r.card + at_.toUInt64) bytes
  let const2At :=
    if cBytes.isEmpty then 0
    else r.base + cStart.toUInt64
  if !cBytes.isEmpty then
    put (r.card + cStart.toUInt64) cBytes
  return ({ r with programs := cEnd }, r.base + at_.toUInt64, const2At)

/-- Puts a program in card memory and gives its address. -/
def load (r : Runner) (p : Program) : Job (Runner × UInt64) := do
  let (r', code, _) ← r.loadWithConst p
  return (r', code)

/-- Writes a static list of commands into card memory once, returning its address in the channel's
space and its word count. -/
def bake (r : Runner) (words : Array UInt32) : Job (Runner × UInt64 × Nat) := do
  let bytes := words.size * 4
  let at_ := roundUp r.baked 16
  if at_ + bytes > bakedBytes then refuse "no room left for baked commands"
  put (r.card + bakedAt + at_.toUInt64) (words.foldl push32 ByteArray.empty)
  return ({ r with baked := at_ + bytes }, r.base + bakedAt + at_.toUInt64, words.size)

/-- Writes the description and constant buffer(s) of one job into slot `slotIndex` in card memory,
returning its description address in the channel's space. -/
def placeJob (r : Runner) (slotIndex : Nat) (p : Program) (code : UInt64) (groups : Nat)
    (arrays : Array (UInt64 × Nat)) (const2At : UInt64 := 0) (gridY : Nat := 1) (gridZ : Nat := 1) :
    Job UInt64 := do
  if arrays.size > mostArrays then refuse "a job with more arrays than there is room to name"
  if slotIndex ≥ slots then refuse "more jobs than slots"
  let smemBytes := roundUp p.sharedBytes 0x100
  if smemBytes > 228 * 1024 then refuse "shared memory exceeds H100 228 KiB limit"
  let slot := slotsAt + slotIndex.toUInt64 * slotBytes
  match p.abi with
  | .nak =>
    let mut names := zeros (16 * mostArrays)
    for i in [0:arrays.size] do
      names := set64 names (16 * i) arrays[i]!.1
      names := set32 names (16 * i + 8) arrays[i]!.2.toUInt32
    put (r.card + slot + cbufOff) (names.extract 0 (16 * arrays.size))
    put (r.card + slot) (describe p code groups
      #[(0, r.base + numbersAt, 0x800), (1, r.base + slot + cbufOff, 16 * mostArrays)] gridY gridZ)
  | .cuda paramOffset =>
    if paramOffset + 8 * arrays.size > cbufBytes then
      refuse "CUDA parameter bank exceeds slot constant buffer"
    let mut cb := zeros cbufBytes
    cb := set32 cb 0x00 p.group.toUInt32
    cb := set32 cb 0x04 p.groupY.toUInt32
    cb := set32 cb 0x08 p.groupZ.toUInt32
    cb := set32 cb 0x0c groups.toUInt32
    cb := set32 cb 0x10 gridY.toUInt32
    cb := set32 cb 0x14 gridZ.toUInt32
    for i in [0:arrays.size] do
      cb := set64 cb (paramOffset + 8 * i) arrays[i]!.1
    put (r.card + slot + cbufOff) cb
    let tables :=
      if const2At != 0 then
        #[(0, r.base + slot + cbufOff, cbufBytes), (2, const2At, roundUp (p.const2.size * 4) 64)]
      else
        #[(0, r.base + slot + cbufOff, cbufBytes)]
    put (r.card + slot) (describe p code groups tables gridY gridZ)
  return r.base + slot

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles `Runner` field false positives.
set_option compiler.ownership.check false in
/-- Sends a sequence of command lists (already in the channel's address space), followed by a mark
written via `r.room` at `scratchWords`, and waits unless `watch` is off. -/
def sendMany (r : Runner) (lists : Array (UInt64 × Nat)) (scratch : Array UInt32 := #[])
    (ms : Nat := 20000) (watch : Bool := true) : Job Runner := do
  let mark := r.mark + 1
  let done := r.base + markAt
  let markCmd : Array UInt32 :=
    #[commands 0 0x005c 5, done.toUInt32 &&& 0xfffffffc, (done >>> 32).toUInt32, mark, 0, 0x00100001]
  let buf := scratch ++ markCmd
  if buf.size * 4 > 0x20000 then refuse "too many scratch commands"
  let t0 ← Hw.ticks
  r.room.store 0 (buf.foldl push32 ByteArray.empty)
  let t1 ← Hw.ticks
  let markAddr := r.base + listAt + (scratch.size * 4).toUInt64
  let allLists := lists.push (markAddr, markCmd.size)
  let channel ← r.channel.runMany r.engine allLists ms
  let t2 ← Hw.ticks
  if !watch then
    let spent := #[r.spent[0]! + (t1 - t0), r.spent[1]! + (t2 - t1), r.spent[2]!]
    return { r with channel, mark, spent }
  let finished ← r.room.await (markAt - listAt).toNat mark ms
  let t3 ← Hw.ticks
  let spent := #[r.spent[0]! + (t1 - t0), r.spent[1]! + (t2 - t1), r.spent[2]! + (t3 - t2)]
  discard <| heard
  if !finished then
    let card := (← get).card
    let mut noted := ""
    for register in [0x00b83080, 0x00b83084, 0x00b83088, 0x00b8308c, 0x00b83090, 0x00b83094] do
      noted := noted ++ " " ++ hex (← card.read register).toNat 8
    refuse s!"the card did not finish batched work in {ms} ms; its note of a fault reads{noted}"
  return { r with channel, mark, spent }

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles `Runner` field false positives.
set_option compiler.ownership.check false in
/-- Sends a list of commands and waits until the engine is idle again. With `watch` off it does not
wait: whoever sent it has something else wait for the mark, at `r.base + markAt`, to be `r.mark`. -/
def send (r : Runner) (commands_ : Array UInt32) (jobs : Nat) (ms : Nat) (watch : Bool := true) : Job Runner := do
  let mark := r.mark + 1
  let done := r.base + markAt
  -- Last in the list: when the engine has nothing left to do, write the mark.
  let list := commands_ ++ #[commands 0 0x005c 5, done.toUInt32 &&& 0xfffffffc, (done >>> 32).toUInt32, mark, 0, 0x00100001]
  if list.size * 4 > 0x20000 then refuse "too many commands queued"
  let t0 ← Hw.ticks
  r.room.store 0 (list.foldl push32 ByteArray.empty)
  let t1 ← Hw.ticks
  let channel ← r.channel.run r.engine (r.base + listAt) list.size
  let t2 ← Hw.ticks
  if !watch then return { r with channel, mark }
  let finished ← r.room.await (markAt - listAt).toNat mark ms
  let t3 ← Hw.ticks
  let spent := #[r.spent[0]! + (t1 - t0), r.spent[1]! + (t2 - t1), r.spent[2]! + (t3 - t2)]
  discard <| heard
  if !finished then
    let card := (← get).card
    let mut noted := ""
    for register in [0x00b83080, 0x00b83084, 0x00b83088, 0x00b8308c, 0x00b83090, 0x00b83094] do
      noted := noted ++ " " ++ hex (← card.read register).toNat 8
    refuse s!"the card did not finish {jobs} jobs in {ms} ms; its note of a fault reads{noted}"
  return { r with channel, mark, spent }

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles control-flow merge false positives on `go`.
set_option compiler.ownership.check false in
/-- Sends what is queued, waits until the engine is idle again, and empties the queue. -/
def go (r : Runner) (ms : Nat := 20000) (watch : Bool := true) : Job Runner := do
  if r.queued.isEmpty then return r
  let r ← r.send r.queued r.jobs ms watch
  return { r with queued := #[], jobs := 0, lead := 0 }

/-- Sends the first `jobs` of what is queued and keeps all of it queued, to be sent again: for a
sequence of jobs that is run over and over, with only what is in the arrays changing. -/
def again (r : Runner) (jobs : Nat) (ms : Nat := 20000) : Job Runner := do
  if jobs == 0 || jobs > r.jobs then refuse "asked to send jobs that are not queued"
  r.send (if jobs == r.jobs then r.queued else r.queued.extract 0 (r.lead + computeLaunchWords * jobs)) jobs ms

/-- Changes how many groups of threads (X) a job runs in (and updates CUDA `c[0x0][0x0c]` when `cuda`). -/
def resize (r : Runner) (job groups : Nat) (cuda : Bool := false) : Job Unit := do
  if job ≥ slots then refuse "asked to change a job outside the slot table"
  poke (r.card + slotsAt + job.toUInt64 * slotBytes + 128) groups.toUInt32
  if cuda then
    poke (r.card + slotsAt + job.toUInt64 * slotBytes + cbufOff + 0x0c) groups.toUInt32

/-- Queues one job: the program at `code`, in `(groups, gridY, gridZ)` groups of threads, over the
arrays given. -/
def add (r : Runner) (p : Program) (code : UInt64) (groups : Nat) (arrays : Array (UInt64 × Nat))
    (const2At : UInt64 := 0) (gridY : Nat := 1) (gridZ : Nat := 1) : Job Runner := do
  let r ← if r.jobs == slots then r.go else pure r
  let desc ← r.placeJob r.jobs p code groups arrays const2At gridY gridZ
  let ready := if r.bound then #[] else computeReady
  let lead := if r.jobs == 0 then ready.size else r.lead
  return { r with queued := r.queued ++ ready ++ computeLaunch desc, jobs := r.jobs + 1, bound := true, lead }

end Runner

end Uniml.Gpu
