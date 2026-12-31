import Uniml.Gpu.Start
import Uniml.Gpu.Runner
import Uniml.Gpu.Copy
import Uniml.Gpu.Programs
import Uniml.Gpu.HopperSmokePrograms
import Uniml.Sha256Stream
import Uniml.VirtioBlk
import Uniml.Model.Qwen
import Uniml.Text.Tokens
import Uniml.Proof
import Kernel.Net.Serve
import Kernel.Quote
import Platform

/-! Starts the firmware of an NVIDIA H100 passed through to the guest, from a trust domain, and says
what the firmware reports: the first thing a driver for the card has to do, and the proof that the
card is being driven from here and not by Linux.

The three firmware files (NVIDIA's, as Linux distributions ship them for the open driver) are not in
the image. They are sent to it over TCP, port 5005, by `scripts/send-firmware`, and the largest goes
straight into memory shared with the card. Then one more message says start. The card checks the files'
signatures; this program does not, and does not need to trust who sent them.

    scripts/build-efi tdx gpu-boot && scripts/run-gpu gpu-boot      and, beside it,
    scripts/send-firmware /lib/firmware/nvidia

What goes over the connection: a letter, four bytes of length (most significant first), then that many
bytes. `f` is the first-stage image, `b` the boot loader, `g` the firmware proper, `s` (of no length)
says start. Each is answered with lines of text.

The card is in its ordinary mode: nothing here is private from the host. Never in an image that
serves anything. -/

open Kernel
-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop`
-- and `_pconst` reuse on indirect `.fvar` calls. `GpuBoot.lean` contains zero `@[secret]` or `@*`
-- declarations; all crypto libraries keep `compiler.ownership.check` enabled.
set_option compiler.ownership.check false

open Uniml.Gpu
open Uniml.Model (Qwen)

def say (line : String) : IO Unit := Platform.write (line ++ "\n").toUTF8

/-- The signatures in the firmware file that go with this card: in its ordinary mode, and in its
confidential mode. -/
def signatureNames : String × String := (".fwsignature_gh100", ".fwsignature_cc_gh100")

/-- Weights on their way into card memory. -/
structure Loading where
  /-- How many bytes are to come in all. -/
  bytes : Nat
  /-- Confidential mode: bytes accumulate in private guest memory and move by copy-engine decrypt. -/
  hidden : Bool := false
  /-- Shared memory they arrive in (ordinary mode), and how much of it is filled. -/
  staging : UInt64
  staged : Nat := 0
  /-- Private chunk buffer (confidential mode), and its size. -/
  buf : ByteArray := ByteArray.empty
  chunkBytes : Nat := 16 <<< 20
  /-- How many are in card memory. -/
  moved : Nat := 0
  /-- Where the program that moves them is (ordinary mode). -/
  copy : UInt64
  /-- Destination virtual address in the channel's address space and whether these are secondary weights. -/
  baseAt : UInt64 := 0x2000000000
  isSmall : Bool := false
  totalChunks : Nat := 0
  chunkIdx : Nat := 0
  spotFirst : Option ByteArray := none
  spotMid : Option ByteArray := none
  spotLast : Option ByteArray := none
  fullReadback : Bool := false
  hash : Uniml.Sha256.Stream := {}
  began : UInt64

/-- What the machine has, for as long as it runs. -/
structure Machine where
  card : Card
  seat : Seat
  fmc : Option Fmc := none
  loader : Option Loader := none
  /-- Where the firmware proper was put as it arrived, and how much room was set aside there. -/
  arrived : UInt64 := 0
  /-- The firmware proper, found in what arrived: where, how long, and its two signatures. -/
  image : Option (UInt64 × Nat × ByteArray × ByteArray) := none
  /-- SHA-256 of the GSP `.fwimage` section as settled. -/
  firmwareHash : ByteArray := Uniml.Proof.zeroHash
  /-- The guest's ephemeral X25519 sealing key pair, drawn at boot. -/
  sealKey : Uniml.Proof.SealKey
  running : Option Running := none
  tried : Bool := false
  channelTried : Bool := false
  /-- What work on the card is done against, once a channel is up. -/
  world : Option World := none
  runner : Option Runner := none
  copier : Option Copier := none
  loading : Option Loading := none
  /-- The weights in card memory: how many bytes, and their hash. -/
  weights : Option (Nat × ByteArray) := none
  /-- The tokenizer's vocabulary, as it was sent, and its hash. -/
  tokens : Option (Uniml.Text.Tokens × ByteArray) := none
  model : Option Qwen := none
  /-- Optional secondary (small) model hosted alongside the primary model in isolated VRAM + KV cache. -/
  smallRunner : Option Runner := none
  smallWeights : Option (Nat × ByteArray) := none
  smallModel : Option Qwen := none
  /-- Primary KV cache slots: `(residentLen, exactTokens)` per slot (`0` and `1`), plus next LRU victim. -/
  kvSlotTokens : Array (Nat × Array UInt32) := #[(0, #[]), (0, #[])]
  lruSlot : Nat := 0
  smallKvTokens : Array UInt32 := #[]
  /-- Multi-turn OS session state: whether a session is active in the KV cache, and an un-fed
  last token if the prior turn hit `maxNew` without stopping on an end token. -/
  osStarted : Bool := false
  osNeedsToken : Option UInt32 := none
  osMode : UInt8 := 0
  /-- Where requests for quotes are put for the host to see (`Kernel/Quote.lean`): nowhere until the
  first is made. Once the host has taken a request and not finished it, that memory is the host's to
  write whenever it likes, and no more are asked. -/
  quoteAt : UInt64 := 0
  quoteLost : Bool := false

/-- In-flight cooperative chunked HPKE streaming state for a structured `'o'` request (`flags & 0x28 == 0x28`). -/
structure StreamState where
  challenge : ByteArray
  replyPub : ByteArray
  questionBody : ByteArray
  prompt : Array UInt32
  useSmall : Bool
  slot : Nat := 0
  model : Qwen
  maxNew : Nat
  out : Array UInt32
  firstMs : UInt64
  decodeStartMs : UInt64
  cachedLen : Nat
  seq : UInt32 := 0
  pending : ByteArray := .empty

/-- What one connection is in the middle of. -/
structure Upload where
  head : ByteArray := .empty
  kind : UInt8 := 0
  want : Nat := 0
  got : Nat := 0
  held : ByteArray := .empty
  stream : Option StreamState := none

def fail {α : Type} (why : String) : IO α := throw (IO.userError why)

/-- What an error says. Everything here fails with words of its own; the image has no room for the
runtime's way of putting every other kind of error into words. -/
def words (e : IO.Error) : String :=
  match e with
  | .userError said => said
  | _ => "an error with no words"

/-- The firmware proper has all arrived at `m.arrived`, `length` bytes: its image found, moved down to
start on a page if it does not, and its signature taken. -/
def settle (m : Machine) (length : Nat) : IO Machine := do
  let (tableAt, count, namesIndex) ← IO.ofExcept (elfTable (← Hw.load m.arrived 64) length)
  let table ← Hw.load (m.arrived + tableAt.toUInt64) (count * 64).toUSize
  let (namesAt, namesSize) := elfSection table namesIndex
  if namesSize > 65536 || namesAt + namesSize > length then fail "firmware: its names are not inside the file"
  let names ← Hw.load (m.arrived + namesAt.toUInt64) namesSize.toUSize
  let (imageAt, imageBytes) ← IO.ofExcept (elfFind table names length ".fwimage")
  if imageBytes == 0 || imageBytes % page != 0 then fail s!"firmware: an image of {imageBytes} bytes"
  let signed (name : String) : IO ByteArray := do
    let (at_, bytes) ← IO.ofExcept (elfFind table names length name)
    if bytes == 0 || bytes > 65536 then fail s!"firmware: a signature of {bytes} bytes"
    Hw.load (m.arrived + at_.toUInt64) bytes.toUSize
  let signature ← signed signatureNames.1
  let confidential ← signed signatureNames.2
  -- Down to the page boundary below it, a megabyte at a time from the front, hashing `.fwimage`
  -- on the way so nothing is written over before it has been read.
  let down := imageAt % page
  let to := m.arrived + (imageAt - down).toUInt64
  let step := 1 <<< 20
  let mut fwStream : Uniml.Sha256.Stream := {}
  for i in [0:(imageBytes + step - 1) / step] do
    let n := min step (imageBytes - i * step)
    let chunk ← Hw.load (to + (down + i * step).toUInt64) n.toUSize
    if down != 0 then Hw.store (to + (i * step).toUInt64) chunk
    fwStream := fwStream.take chunk
  return { m with image := some (to, imageBytes, signature, confidential), firmwareHash := fwStream.done }

/-- Starts the card, saying each step on the console, and what came of it for whoever asked. -/
def begin (m : Machine) : IO (Machine × String) := do
  if m.tried then return (m, "the card has been started once already; it needs a reset before another try\n")
  let (some fmc, some loader, some (image, imageBytes, signature, signatureConfidential)) := (m.fmc, m.loader, m.image)
    | return (m, "not all three firmware files have arrived\n")
  let tell (line : String) : IO Unit := say s!"gpu-boot: {line}"
  let m := { m with tried := true }
  let before ← Efi.millis
  try
    let running ← start m.card { fmc, loader, image, imageBytes, signature, signatureConfidential } m.seat tell
    let mut told := s!"the firmware is up; it calls the card: {running.name}\nthe card says it has {running.memory >>> 20} MiB\n"
    for (first, last) in running.regions do
      told := told ++ s!"usable memory from {hex first.toNat 12} to {hex last.toNat 12}: {(last - first + 1) >>> 20} MiB\n"
    told := told ++ s!"started in {(← Efi.millis) - before} ms\n"
    say s!"gpu-boot: {told}"
    return ({ m with running := some running }, told)
  catch e =>
    tell s!"FAILED: {words e}"
    return (m, s!"FAILED: {words e}\nthe steps before it are on the guest's console\n")

/-- The bits of the single-precision number that is half of `m`, for `m` below 2^24. The guest has
no floating point; what a program on the card should answer is worked out in whole numbers. -/
def halves (m : Nat) : UInt32 :=
  if m == 0 then 0 else
    let top := Nat.log2 m
    ((top + 126) <<< 23 ||| ((m <<< (23 - top)) &&& 0x7fffff)).toUInt32

def wordsToBytes (words : Array UInt32) : ByteArray := words.foldl push32 ByteArray.empty

def hexOf (bytes : ByteArray) : String := bytes.foldl (fun s b => s ++ hex b.toNat 2) ""

/-- Where things are in the channel's address space. The engine keeps 16 MiB below 4 GiB and what is
from 4 GiB up for threads' own memory, so ours is either well below or well above. -/
def ringAt : UInt64 := 0x00100000
def trialAt : UInt64 := 0x00200000
def stateAt : UInt64 := 0x40000000
def roomAt : UInt64 := 0x1000000000
def stagingAt : UInt64 := 0x1100000000
def arraysAt : UInt64 := 0x1200000000
def copyAt : UInt64 := 0x1300000000
def weightsAt : UInt64 := 0x2000000000
def smallRoomAt : UInt64 := 0x1400000000
def smallWeightsAt : UInt64 := 0x3000000000
def smallModelAt : UInt64 := 0x5000000000

/-- Whether the weights are mapped in pages of 2 MiB. -/
def largePages : Bool := true

/-- How much arrives before it is moved to card memory. -/
def stagingBytes : Nat := 16 <<< 20

/-- Exact IEEE-754 binary32 bits for a signed integer `v` with `|v| < 2^24`. -/
def f32Int (v : Int) : UInt32 :=
  if v == 0 then 0 else
    let sign : UInt32 := if v < 0 then 0x80000000 else 0
    let mag := v.natAbs
    let top := Nat.log2 mag
    sign ||| (((top + 127) <<< 23) ||| ((mag <<< (23 - top)) &&& 0x7fffff)).toUInt32

/-- Exact BF16 bits for a signed integer `v` with `|v| <= 127`. -/
def bf16Int (v : Int) : UInt16 := (f32Int v >>> 16).toUInt16

/-- Hopper `sm_90a` QMD v4.0 proof-of-life: verifies > 48 KiB shared memory (`66560` B) and
`HGMMA.64x64x16.F32.BF16` with `cp.async.cg` + 128B swizzle on non-symmetric `64x64` matrices. -/
def hopperSmokeTrial (runner : Runner) (copier : Copier) (ticksAMilli : UInt64) : Job (Runner × Copier × String) := do
  let hBytes := 0x10000
  let hAt := arraysAt + 0x100000
  let hbuf ← lend hBytes
  runner.channel.session.space.map hAt hbuf.at_ hBytes (system := hbuf.system)
  discard <| runner.channel.session.space.flush
  let hidden := (← get).carrier.isSome
  let mut runner := runner
  let mut copier := copier
  let mut told := ""
  -- 1) sm90_smem_smoke (64 KiB static smem + 1 KiB reserved = 66560 B)
  let inWords := (Array.range 128).map fun i => (i * 131 + 17).toUInt32
  hbuf.store 0x0000 (wordsToBytes inWords)
  hbuf.store 0x1000 (wordsToBytes (Array.replicate 128 0xffffffff))
  let (r1, smemCode) ← runner.load HopperSmokePrograms.sm90SmemSmoke
  let before1 ← Hw.ticks
  let r1 ← r1.add HopperSmokePrograms.sm90SmemSmoke smemCode 1 #[(hAt, 512), (hAt + 0x1000, 512)]
  runner ← r1.go (watch := !hidden)
  let done1 := (runner.base + Runner.markAt, runner.mark)
  let got1 ← if hidden then
    let (c, brought) ← copier.bring (hAt + 0x1000) 512 (after := some done1)
    copier := c; pure brought
  else hbuf.load 0x1000 512
  let took1 := (← Hw.ticks) - before1
  let mut wrong1 := 0
  for i in [0:128] do
    let exp := inWords[127 - i]! + inWords[127 - i]! + inWords[(i + 17) &&& 127]!
    if get32 got1 (4 * i) != exp then wrong1 := wrong1 + 1
  if wrong1 != 0 then
    refuse s!"sm90_smem_smoke: {wrong1}/128 wrong; first four {(List.range 4).map (fun i => hex (get32 got1 (4 * i)).toNat)}"
  told := told ++ s!"sm90_smem_smoke (66560 B smem, c[0][0x210]): 128/128 right"
  told := told ++ (if ticksAMilli != 0 then s!", {took1 * 1000 / ticksAMilli} us\n" else "\n")
  -- 2) sm90_wgmma_smoke (HGMMA.64x64x16.F32.BF16, 4 K-steps, non-symmetric 64x64)
  let aElem (r k : Nat) : Int := Int.ofNat ((r * 3 + k * 5 + 1) % 7) - 3
  let bElem (c k : Nat) : Int := Int.ofNat ((c * 7 + k * 2 + 3) % 5) - 2
  let mut aBytes := ByteArray.emptyWithCapacity 8192
  let mut bBytes := ByteArray.emptyWithCapacity 8192
  for r in [0:64] do
    for k in [0:64] do
      let u := bf16Int (aElem r k)
      aBytes := aBytes.push (u &&& 0xff).toUInt8 |>.push (u >>> 8).toUInt8
  for c in [0:64] do
    for k in [0:64] do
      let u := bf16Int (bElem c k)
      bBytes := bBytes.push (u &&& 0xff).toUInt8 |>.push (u >>> 8).toUInt8
  hbuf.store 0x2000 aBytes
  hbuf.store 0x4000 bBytes
  hbuf.store 0x6000 (wordsToBytes (Array.replicate 4096 0xdeadbeef))
  let (r2, wgmmaCode) ← runner.load HopperSmokePrograms.sm90WgmmaSmoke
  let before2 ← Hw.ticks
  let r2 ← r2.add HopperSmokePrograms.sm90WgmmaSmoke wgmmaCode 1
    #[(hAt + 0x2000, 8192), (hAt + 0x4000, 8192), (hAt + 0x6000, 16384)]
  runner ← r2.go (watch := !hidden)
  let done2 := (runner.base + Runner.markAt, runner.mark)
  let got2 ← if hidden then
    let (c, brought) ← copier.bring (hAt + 0x6000) 16384 (after := some done2)
    copier := c; pure brought
  else hbuf.load 0x6000 16384
  let took2 := (← Hw.ticks) - before2
  let mut wrong2 := 0
  let mut firstBad := ""
  for r in [0:64] do
    for c in [0:64] do
      let mut acc : Int := 0
      for k in [0:64] do
        acc := acc + aElem r k * bElem c k
      let exp := f32Int acc
      let got := get32 got2 (4 * (r * 64 + c))
      if got != exp then
        if wrong2 == 0 then
          firstBad := s!" at ({r},{c}): got {hex got.toNat 8} exp {hex exp.toNat 8} (int {acc})"
        wrong2 := wrong2 + 1
  if wrong2 != 0 then
    refuse s!"sm90_wgmma_smoke: {wrong2}/4096 wrong{firstBad}"
  told := told ++ s!"sm90_wgmma_smoke (HGMMA 64x64x16 BF16, 128B swizzle): 4096/4096 exact"
  told := told ++ (if ticksAMilli != 0 then s!", {took2 * 1000 / ticksAMilli} us\n" else "\n")
  return (runner, copier, told)

/-- Three compiled programs run on the card, each over 4,096 numbers in memory shared with it, and
every number each writes checked against what it should be. -/
def programTrial (runner : Runner) (copier : Copier) (ticksAMilli : UInt64) : Job (Runner × Copier × String) := do
  let count := 4096
  let bytes := 4 * count
  -- The numbers, then a stretch for each program to write to: in confidential mode a stretch
  -- that was read is not written to again (see `Uniml.Gpu.Rm`).
  let arrays ← lend (4 * bytes)
  runner.channel.session.space.map arraysAt arrays.at_ (4 * bytes) (system := arrays.system)
  discard <| runner.channel.session.space.flush
  arrays.store 0 (wordsToBytes ((Array.range count).map halves))
  let mut runner := runner
  let mut copier := copier
  let mut told := ""
  let mut out := 0
  let hidden := (← get).carrier.isSome
  for (name, program, expected) in
      ([("copies each number", Programs.copy, fun i => halves i),
        ("doubles each number and adds one", Programs.twicePlusOne, fun i => halves (2 * i + 2)),
        ("adds each number and the seven after it, going round at the end", Programs.sumOfEight,
          fun i => halves ((List.range 8).foldl (fun sum k => sum + (i + k) % count) 0))]
        : List (String × Program × (Nat → UInt32))) do
    let (r, code) ← runner.load program
    out := out + bytes
    arrays.store out (wordsToBytes (Array.replicate count 0xffffffff))
    let before ← Hw.ticks
    let r ← r.add program code (count / program.group) #[(arraysAt, bytes), (arraysAt + out.toUInt64, bytes)]
    -- In confidential mode nothing here waits for the program or reads card memory: the copy
    -- engine waits for the program's mark on the card, and brings the numbers out enciphered.
    runner ← r.go (watch := !hidden)
    let done := (runner.base + Runner.markAt, runner.mark)
    let mut got := ByteArray.empty
    if hidden then
      let (c, brought) ← copier.bring (arraysAt + out.toUInt64) bytes (after := some done)
      copier := c
      got := brought
    let took := (← Hw.ticks) - before
    if !hidden then
      got ← arrays.load out bytes
      -- The same by the copy engine, to hold the two ways to each other.
      let (c, brought) ← copier.bring (arraysAt + out.toUInt64) bytes (after := some done)
      copier := c
      if brought != got then refuse s!"the copy engine brought out other numbers than the program that {name} left"
    let mut wrong := 0
    for i in [0:count] do
      if get32 got (4 * i) != expected i then wrong := wrong + 1
    if wrong != 0 then
      refuse s!"the program that {name}: {wrong} of {count} numbers wrong; the first four are {(List.range 4).map (fun i => hex (get32 got (4 * i)).toNat)}"
    told := told ++ s!"a compiled program that {name}: all {count} right, {program.words.size / 4} instructions"
    told := told ++ (if ticksAMilli != 0 then s!", {took * 1000 / ticksAMilli} microseconds from launch to {if hidden then "the numbers opened here" else "done"}\n" else "\n")
  return (runner, copier, told)

/-- The copy engine on a channel of its own beside the runner's: bytes put in card memory are
brought out by it and are the same. In confidential mode they go in by copy-engine decrypt too. -/
def copyTrial (runner : Runner) (ticksAMilli : UInt64) : Job (Copier × String) := do
  let hidden := (← get).carrier.isSome
  let before ← Efi.millis
  let mut copier ← Copier.fresh runner.channel runner.engine 3 copyAt
  let made := (← Efi.millis) - before
  let bytes := 16384
  let kept ← grab bytes
  let keptAt := copyAt + 0x2000000
  runner.channel.session.space.map keptAt kept bytes
  discard <| runner.channel.session.space.flush
  let pattern := ByteArray.mk ((Array.range bytes).map fun i => (i * 7 + 3).toUInt8)
  if hidden then
    copier ← copier.send keptAt pattern
  else
    Runner.put kept pattern
  let mut times := ""
  -- Twice: the second time the card's count of what it has enciphered has moved on.
  for _ in [0:2] do
    let before ← Hw.ticks
    let (c, got) ← copier.bring keptAt bytes
    copier := c
    if got != pattern then refuse s!"the copy engine brought out other bytes than were put in: {shown (got.extract 0 16)}"
    if ticksAMilli != 0 then times := times ++ s!" {((← Hw.ticks) - before) * 1000 / ticksAMilli}"
  return (copier, s!"a copy channel made in {made} ms; the copy engine brought {bytes} bytes out of card memory{if hidden then ", enciphered in and out," else ""} twice, in{times} microseconds\n")

/-- A channel on the started card, and things sent down it: a list of commands that does nothing,
one that has the card's compute engine write sixteen bytes we chose into memory we share with it,
and three compiled programs. What is left is a runner and a copier ready for more. -/
def channelTrial (running : Running) : Job (Runner × Copier × String) := do
  let mut told := ""
  -- How fast card memory is through the opening in the registers.
  let before ← Efi.millis
  let scratch ← grab (1 <<< 20)
  let took := (← Efi.millis) - before
  poke scratch 0x600dcafe
  if (← peekFresh scratch) != 0x600dcafe then refuse "card memory does not read back what was written"
  let hidden := (← get).carrier.isSome
  told := told ++ s!"card memory {if hidden then "by way of the firmware" else "through the registers"}: a megabyte zeroed in {took} ms\n"
  let before ← Efi.millis
  let beforeTicks ← Hw.ticks
  let engine ← prepare running.client running.subdevice
  -- The processor's count of time against the clock, over a stretch long enough to tell.
  let spent := (← Efi.millis) - before
  let spentTicks := (← Hw.ticks) - beforeTicks
  let ticksAMilli := if spent ≥ 20 then spentTicks / spent else 0
  told := told ++ s!"the engine's starting state worked out in {spent} ms\n"
  let before ← Efi.millis
  let channel ← Channel.fresh engine 2 2 ringAt stateAt 4096
  told := told ++ s!"a channel made in {(← Efi.millis) - before} ms\n"
  let list ← lend 0x10000
  channel.session.space.map trialAt list.at_ 0x10000 (system := list.system)
  let target ← lend 4096
  channel.session.space.map (trialAt + 0x10000) target.at_ 4096 (system := target.system)
  discard <| channel.session.space.flush
  -- Nothing, to the channel itself.
  list.store32 0 (commands 0 0x8 1)
  list.store32 4 0
  let channel ← channel.run engine trialAt 2
  discard <| heard
  told := told ++ "the card took a list of commands that does nothing\n"
  -- The compute engine, bound at slot 1, told to write four words where we can see them.
  let runner ← Runner.fresh channel engine roomAt
  let sent : Array UInt32 := #[0x756e696d, 0x6c206f6e, 0x20746865, 0x20483130]
  let words : Array UInt32 :=
    #[commands 1 0 1, 0xcbc0,
      commands 1 0x180 5, 16, 1, 0, (trialAt + 0x10000).toUInt32, 16,
      commands 1 0x1b0 1, 0x11,
      (0x60000000 : UInt32) ||| ((4 : UInt32) <<< 16) ||| ((1 : UInt32) <<< 13) ||| ((0x1b4 : UInt32) >>> 2)] ++ sent
  list.store 0x100 (wordsToBytes words)
  let before ← Efi.millis
  let channel ← runner.channel.run engine (trialAt + 0x100) words.size
  let runner := { runner with channel }
  let arrived ← target.await 12 sent[3]! 2000
  let took := (← Efi.millis) - before
  discard <| heard
  let mut got : Array UInt32 := #[]
  -- The last word was looked at while waiting, which in confidential mode spoils it.
  for i in [0:3] do got := got.push (← target.load32 (4 * i))
  got := got.push (if arrived then sent[3]! else 0)
  if !arrived || got != sent then
    refuse s!"the compute engine did not write what it was sent: {got.toList.map (fun w => hex w.toNat)}"
  told := told ++ s!"the compute engine wrote the sixteen bytes it was sent into {if hidden then "card memory" else "shared memory"}, in {took} ms\n"
  let (copier, copied) ← copyTrial runner ticksAMilli
  let (runner, copier, more) ← programTrial runner copier ticksAMilli
  let (runner, copier, hopper) ← hopperSmokeTrial runner copier ticksAMilli
  return (runner, copier, told ++ copied ++ more ++ hopper)

/-- In confidential mode: what of card memory can be reached, and how. -/
def hiddenTrial : Job String := do
  let mut told := ""
  let scratch ← grab 0x20000
  let step (what : String) (action : Job String) : Job String := do
    let before ← Efi.millis
    let said ← action
    let line := s!"{what}: {said} ({(← Efi.millis) - before} ms)"
    tell line
    return line ++ "\n"
  let pattern (n : Nat) : ByteArray := ByteArray.mk ((Array.range n).map fun i => (i * 3 + 1).toUInt8)
  told := told ++ (← step "card memory set by the firmware to 5a, 32 bytes of it read, and read again" do
    cardSet scratch 4096 0x5a
    let (plain, crossed) ← cardReadBoth scratch 32
    let again ← cardRead scratch 32
    return s!"first {shown (plain.extract 0 8)}, which crossed as {shown (crossed.extract 0 8)}; second {shown (again.extract 0 8)}: {if again == crossed then "what crossed the first time, so the read left them enciphered" else "something else"}")
  told := told ++ (← step "65,536 bytes written to pages nothing had crossed, then read back" do
    cardWrite (scratch + 0x10000) (pattern 65536)
    return if (← cardRead (scratch + 0x10000) 65536) == pattern 65536 then "the same" else "NOT the same")
  told := told ++ (← step "what the opening in the registers shows of card memory" do
    let r ← opening scratch
    return hex (← (← get).card.read r).toNat 8)
  return told

def tryChannel (m : Machine) : IO (Machine × String) := do
  let some running := m.running | return (m, "the card is not started\n")
  if m.channelTried then return (m, "a channel has been tried once already on this start\n")
  let m := { m with channelTried := true }
  let tell (line : String) : IO Unit := say s!"gpu-boot: {line}"
  let some (first, last) := running.regions[0]? | return (m, "the firmware named no usable memory\n")
  let floor := max ((first + 0x1fffff) &&& ~~~(0x1fffff : UInt64)) 0x200000
  let top := (last + 1) &&& ~~~(0x1fffff : UInt64)
  let directBase ← Hw.openDirect (m.card.registers + 0x00700000) (0x100000 : USize)
  tell (if directBase != 0 then "the processor reaches the card's memory opening itself" else "the card's memory opening is reached by asking the host each time")
  let world : World := { card := m.card, queues := running.queues, free := top, floor, directBase, say := tell }
  if let some keys := running.keys then
    -- Confidential mode: first, what of card memory can be reached at all.
    let staging ← Hw.allocSecond 0x100000
    if staging == 0 then return (m, "no shared memory left for the card\n")
    let carrier : Carrier := { out := keys.named "cpu_gsp_dma", back := keys.named "gsp_cpu_dma",
                               client := running.client, subdevice := running.subdevice, staging, room := 0x100000,
                               named := keys.named }
    let world := { world with carrier := some carrier }
    let first ← try
        let (told, world) ← hiddenTrial.run world
        pure (some (told, world))
      catch e =>
        tell s!"FAILED: {words e}"
        pure none
    let some (before, world) := first
      | return (m, "FAILED: card memory by way of the firmware\nthe steps before it are on the guest's console\n")
    try
      let ((runner, copier, told), world) ← (channelTrial running).run world
      say s!"gpu-boot: {told}"
      return ({ m with world := some world, runner := some runner, copier := some copier }, before ++ told)
    catch e =>
      tell s!"FAILED: {words e}"
      return ({ m with world := some world }, before ++ s!"FAILED: {words e}\nthe steps before it are on the guest's console\n")
  try
    let ((runner, copier, told), world) ← (channelTrial running).run world
    say s!"gpu-boot: {told}"
    return ({ m with world := some world, runner := some runner, copier := some copier }, told)
  catch e =>
    tell s!"FAILED: {words e}"
    return (m, s!"FAILED: {words e}\nthe steps before it are on the guest's console\n")

/-- Runs work on the card against what the machine holds, and keeps what it changed. -/
def Machine.work {α : Type} (m : Machine) (action : Runner → Job (Runner × α)) : IO (Machine × α) := do
  let (some world, some runner) := (m.world, m.runner) | fail "no channel has been set up"
  let ((runner, answer), world) ← (action runner).run world
  return ({ m with world := some world, runner := some runner }, answer)

/-- Runs work on the card with both the compute runner and copy engine, keeping what both changed. -/
def Machine.workCopy {α : Type} (m : Machine) (action : Runner → Option Copier → Job (Runner × Option Copier × α)) :
    IO (Machine × α) := do
  let (some world, some runner) := (m.world, m.runner) | fail "no channel has been set up"
  let ((runner, copier, answer), world) ← (action runner m.copier).run world
  return ({ m with world := some world, runner := some runner, copier }, answer)

/-- Runs work on the card using the secondary runner, syncing the shared channel handle and `bound` state. -/
def Machine.workSmall {α : Type} (m : Machine) (action : Runner → Job (Runner × α)) : IO (Machine × α) := do
  let (some world, some mainRunner, some smallRunner) := (m.world, m.runner, m.smallRunner)
    | fail "no secondary runner has been set up"
  let sr := { smallRunner with channel := mainRunner.channel, bound := mainRunner.bound }
  let ((sr, answer), world) ← (action sr).run world
  let mainRunner := { mainRunner with channel := sr.channel, bound := sr.bound }
  return ({ m with world := some world, runner := some mainRunner, smallRunner := some sr }, answer)

/-- Runs work on the card using the secondary runner and shared copy engine. -/
def Machine.workSmallCopy {α : Type} (m : Machine)
    (action : Runner → Option Copier → Job (Runner × Option Copier × α)) : IO (Machine × α) := do
  let (some world, some mainRunner, some smallRunner) := (m.world, m.runner, m.smallRunner)
    | fail "no secondary runner has been set up"
  let sr := { smallRunner with channel := mainRunner.channel, bound := mainRunner.bound }
  let ((sr, copier, answer), world) ← (action sr m.copier).run world
  let mainRunner := { mainRunner with channel := sr.channel, bound := sr.bound }
  return ({ m with world := some world, runner := some mainRunner, smallRunner := some sr, copier }, answer)

/-- SHA-256 digest of a single chunk using the streaming SHA-NI path. -/
def hashChunk (b : ByteArray) : ByteArray :=
  (Uniml.Sha256.Stream.take {} b).done

/-- Deduplicated chunk indices for 3-chunk spot-check readback: first, middle, and last. -/
def spotCheckIndices (totalChunks : Nat) : Array Nat := Id.run do
  let mut idxs : Array Nat := #[]
  for i in [0, totalChunks / 2, totalChunks - 1] do
    if !idxs.contains i then idxs := idxs.push i
  return idxs

/-- Allocates and maps GPU VRAM for `bytes` of weights, returning mode, staging, copy kernel, and chunk size. -/
def prepareWeightsTarget (m : Machine) (bytes : Nat) (isSmall : Bool) :
    IO (Machine × Bool × UInt64 × UInt64 × Nat) := do
  if (if isSmall then m.smallWeights.isSome else m.weights.isSome) || m.loading.isSome then
    fail (if isSmall then "small weights have been sent once already on this start" else "weights have been sent once already on this start")
  let baseAt := if isSmall then smallWeightsAt else weightsAt
  m.workCopy fun runner copier => do
    let hidden := (← get).carrier.isSome
    let card ← grab (roundUp bytes 0x200000) 0x200000 false
    if largePages then runner.channel.session.space.mapLarge baseAt card bytes
    else runner.channel.session.space.map baseAt card bytes
    if hidden then
      let some c := copier | refuse "no copy engine has been set up"
      discard <| runner.channel.session.space.flush
      return (runner, some c, (true, 0, 0, c.room))
    let staging ← share stagingBytes
    runner.channel.session.space.map stagingAt staging stagingBytes (system := true)
    discard <| runner.channel.session.space.flush
    let (runner, copy) ← runner.load Programs.copy
    return (runner, copier, (false, staging, copy, stagingBytes))

/-- Reads back one chunk from card memory into guest memory. -/
def bringWeightsChunk (m : Machine) (baseAt : UInt64) (off len : Nat) (hidden : Bool)
    (staging copy : UInt64) : IO (Machine × ByteArray) := do
  if hidden then
    m.workCopy fun runner copier => do
      let some c := copier | refuse "no copy engine has been set up"
      let (c, got) ← c.bring (baseAt + off.toUInt64) len (ms := 5000)
      return (runner, some c, got)
  else
    let (m', _) ← m.work fun runner => do
      let runner ← runner.add Programs.copy copy (roundUp len 256 / 256)
        #[(baseAt + off.toUInt64, len), (stagingAt, len)]
      return (← runner.go, ())
    return (m', ← Hw.load staging len.toUSize)

/-- Verifies weights resident in card memory via either full-file re-hash or 3-chunk spot-check. -/
def verifyWeightsReadback (m : Machine) (baseAt : UInt64) (bytes : Nat) (hidden : Bool)
    (chunkBytes : Nat) (staging copy : UInt64) (fullReadback : Bool) (expectedHash : ByteArray)
    (spotFirst spotMid spotLast : Option ByteArray) : IO (Machine × Bool × String) := do
  let before ← Efi.millis
  let mut m := m
  let totalChunks := (bytes + chunkBytes - 1) / chunkBytes
  if fullReadback then
    let mut back : Uniml.Sha256.Stream := {}
    let mut done := 0
    for _ in [0:bytes / chunkBytes + 1] do
      if done ≥ bytes then break
      let take := min chunkBytes (bytes - done)
      let (m', brought) ← bringWeightsChunk m baseAt done take hidden staging copy
      m := m'
      back := back.take brought
      done := done + take
    let read := (← Efi.millis) - before
    let same := back.done == expectedHash
    return (m, same, s!"read back from card memory and hashed again in {read} ms: {if same then "the same" else "NOT THE SAME"}\n")
  let idxs := spotCheckIndices totalChunks
  let mut same := true
  for idx in idxs do
    let off := idx * chunkBytes
    let take := min chunkBytes (bytes - off)
    let expected? := if idx == 0 then spotFirst else if idx == totalChunks / 2 then spotMid else spotLast
    match expected? with
    | none =>
      same := false
      break
    | some expected =>
      let (m', brought) ← bringWeightsChunk m baseAt off take hidden staging copy
      m := m'
      if hashChunk brought != expected then
        same := false
        break
  let read := (← Efi.millis) - before
  return (m, same, s!"spot-check readback ({idxs.size} chunks, {read} ms): {if same then "the same" else "NOT THE SAME"}\n")

/-- Makes ready to take `bytes` of a model's weights: card memory for them, mapped, and either
shared staging memory (ordinary mode) or a private chunk buffer for copy-engine decrypt. -/
def weightsBegin (m : Machine) (bytes : Nat) (isSmall : Bool := false) (fullReadback : Bool := false) : IO Machine := do
  let baseAt := if isSmall then smallWeightsAt else weightsAt
  let (m, (hidden, staging, copy, chunkBytes)) ← prepareWeightsTarget m bytes isSmall
  let totalChunks := (bytes + chunkBytes - 1) / chunkBytes
  let buf := if hidden then ByteArray.emptyWithCapacity chunkBytes else ByteArray.empty
  return { m with loading := some { bytes, hidden, staging, buf, chunkBytes, copy, baseAt, isSmall, totalChunks, fullReadback, began := ← Efi.millis } }

/-- Moves what has been staged into card memory behind what is already there, hashing per chunk. -/
def weightsMove (m : Machine) (l : Loading) : IO (Machine × Loading) := do
  let recordChunk (l : Loading) (chunk : ByteArray) : Loading :=
    let idx := l.chunkIdx
    let midIdx := l.totalChunks / 2
    let isFirst := idx == 0
    let isMid := idx == midIdx
    let isLast := idx + 1 == l.totalChunks
    let ch := if isFirst || isMid || isLast then some (hashChunk chunk) else none
    { l with
      hash := l.hash.take chunk,
      chunkIdx := idx + 1,
      spotFirst := if isFirst then ch else l.spotFirst,
      spotMid := if isMid then ch else l.spotMid,
      spotLast := if isLast then ch else l.spotLast }
  if l.hidden then
    if l.buf.isEmpty then return (m, l)
    let len := l.buf.size
    let l := recordChunk l l.buf
    let (m, _) ← m.workCopy fun runner copier => do
      let some c := copier | refuse "no copy engine has been set up"
      let c ← c.send (l.baseAt + l.moved.toUInt64) l.buf
      return (runner, some c, ())
    return (m, { l with moved := l.moved + len, buf := ByteArray.emptyWithCapacity l.chunkBytes })
  if l.staged == 0 then return (m, l)
  let chunk ← Hw.load l.staging l.staged.toUSize
  let l := recordChunk l chunk
  let (m, _) ← m.work fun runner => do
    let runner ← runner.add Programs.copy l.copy (roundUp l.staged 256 / 256)
      #[(stagingAt, l.staged), (l.baseAt + l.moved.toUInt64, l.staged)]
    return (← runner.go, ())
  return (m, { l with moved := l.moved + l.staged, staged := 0 })

/-- More of the weights, from `bytes` at `at_`. -/
def weightsTake (m : Machine) (l : Loading) (bytes : ByteArray) (at_ size : Nat) : IO (Machine × Loading) := do
  let mut m := m
  let mut l := l
  let mut at_ := at_
  let mut left := size
  if l.hidden then
    for _ in [0:size / l.chunkBytes + 2] do
      if left == 0 then break
      let take := min left (l.chunkBytes - l.buf.size)
      let part := if at_ == 0 && take == bytes.size then bytes else bytes.extract at_ (at_ + take)
      l := { l with buf := l.buf ++ part }
      at_ := at_ + take
      left := left - take
      if l.buf.size == l.chunkBytes then (m, l) ← weightsMove m l
    return (m, l)
  for _ in [0:size / stagingBytes + 2] do
    if left == 0 then break
    let take := min left (stagingBytes - l.staged)
    Hw.storeFrom (l.staging + l.staged.toUInt64) bytes at_.toUSize take.toUSize
    l := { l with staged := l.staged + take }
    at_ := at_ + take
    left := left - take
    if l.staged == stagingBytes then (m, l) ← weightsMove m l
  return (m, l)

/-- All of the weights have arrived: the last of them moved, then checked via 3-chunk spot-check
(default) or full readback (`l.fullReadback`). -/
def weightsEnd (m : Machine) (l : Loading) : IO (Machine × String) := do
  let (m, l) ← weightsMove m l
  let arrived := (← Efi.millis) - l.began
  let hash := l.hash.done
  let (m, same, verifyLine) ← verifyWeightsReadback m l.baseAt l.bytes l.hidden l.chunkBytes l.staging l.copy
    l.fullReadback hash l.spotFirst l.spotMid l.spotLast
  let megabytes := l.bytes >>> 20
  let label := if l.isSmall then "small weights" else "weights"
  let mut told := s!"{label}: {l.bytes} bytes in card memory, SHA-256 {hexOf hash}\n"
  told := told ++ s!"they arrived and were moved there in {arrived} ms"
  if arrived > 0 then told := told ++ s!" ({megabytes * 1000 / arrived.toNat} MiB a second)"
  told := told ++ "\n" ++ verifyLine
  say s!"gpu-boot: {told}"
  if l.isSmall then
    return ({ m with loading := none, smallWeights := if same then some (l.bytes, hash) else none }, told)
  return ({ m with loading := none, weights := if same then some (l.bytes, hash) else none }, told)

/-- Streams flat model weights directly from a read-only modern Virtio-PCI `virtio-blk` disk
into card memory in 16 MiB chunks, hashing with SHA-NI along the way and verifying with either
3-chunk spot-check readback (default) or full readback (`fullReadback = true`). -/
def loadWeightsBlock (m : Machine) (isSmall fullReadback : Bool) (exactBytes : Nat) : IO (Machine × String) := do
  if exactBytes < 4096 || exactBytes % 4096 != 0 then
    fail s!"invalid block weights size {exactBytes}"
  if (if isSmall then m.smallWeights.isSome else m.weights.isSome) || m.loading.isSome then
    fail (if isSmall then "small weights have been sent once already on this start" else "weights have been sent once already on this start")
  let slot := if isSmall then 1 else 0
  let mut blk ← Uniml.VirtioBlk.«open» slot exactBytes
  let baseAt := if isSmall then smallWeightsAt else weightsAt
  let (m0, (hidden, staging, copy, chunkBytes)) ← prepareWeightsTarget m exactBytes isSmall
  if chunkBytes == 0 || chunkBytes > Uniml.VirtioBlk.maxChunkBytes then
    fail s!"copy chunk size {chunkBytes} unsupported for virtio-blk"
  let mut m := m0
  let began ← Efi.millis
  let totalChunks := (exactBytes + chunkBytes - 1) / chunkBytes
  let midIdx := totalChunks / 2
  let mut fullHash : Uniml.Sha256.Stream := {}
  let mut spotFirst : Option ByteArray := none
  let mut spotMid : Option ByteArray := none
  let mut spotLast : Option ByteArray := none
  let megabytes := exactBytes >>> 20
  let label := if isSmall then "small weights" else "weights"
  say s!"gpu-boot: loading {label} ({megabytes} MiB) from virtio-blk slot {slot} (qSize={blk.qSize}, inFlight={blk.inFlight})"
  for chunkIdx in [0:totalChunks] do
    let off := chunkIdx * chunkBytes
    let len := min chunkBytes (exactBytes - off)
    let (blk', chunk) ← Uniml.VirtioBlk.readChunk blk off len
    blk := blk'
    fullHash := fullHash.take chunk
    let isFirst := chunkIdx == 0
    let isMid := chunkIdx == midIdx
    let isLast := chunkIdx + 1 == totalChunks
    if isFirst || isMid || isLast then
      let ch := hashChunk chunk
      if isFirst then spotFirst := some ch
      if isMid then spotMid := some ch
      if isLast then spotLast := some ch
    if hidden then
      let (m', _) ← m.workCopy fun runner copier => do
        let some c := copier | refuse "no copy engine has been set up"
        let c ← c.send (baseAt + off.toUInt64) chunk
        return (runner, some c, ())
      m := m'
    else
      Hw.store staging chunk
      let (m', _) ← m.work fun runner => do
        let runner ← runner.add Programs.copy copy (roundUp len 256 / 256)
          #[(stagingAt, len), (baseAt + off.toUInt64, len)]
        return (← runner.go, ())
      m := m'
    if (chunkIdx + 1) % 256 == 0 then
      say s!"gpu-boot: {label} blk {(off + len) >>> 20}/{megabytes} MiB"
  let arrived := (← Efi.millis) - began
  let hash := fullHash.done
  let (mFinal, same, verifyLine) ← verifyWeightsReadback m baseAt exactBytes hidden chunkBytes staging copy
    fullReadback hash spotFirst spotMid spotLast
  let mut told := s!"{label}: {exactBytes} bytes in card memory, SHA-256 {hexOf hash}\n"
  told := told ++ s!"loaded from virtio-blk and moved there in {arrived} ms"
  if arrived > 0 then told := told ++ s!" ({megabytes * 1000 / arrived.toNat} MiB a second)"
  told := told ++ "\n" ++ verifyLine
  say s!"gpu-boot: {told}"
  if isSmall then
    return ({ mFinal with smallWeights := if same then some (exactBytes, hash) else none }, told)
  return ({ mFinal with weights := if same then some (exactBytes, hash) else none }, told)

/-- Where the model's arrays are in the channel's address space. -/
def modelAt : UInt64 := 0x4000000000

/-- The model, set up on first use from the weights in card memory. -/
def modelReady (m : Machine) : IO (Machine × Qwen) := do
  if let some model := m.model then return (m, model)
  let some (bytes, hash) := m.weights | fail "no weights have been sent"
  let hashHex := hexOf hash
  let some cfg := Qwen.known.find? (fun c => c.weightsBytes == bytes && c.weightsHash == hashHex)
    | fail "the weights in card memory are not a model file this image knows"
  let before ← Efi.millis
  let (m, model) ← m.work fun runner => do
    let runner ← runner.go
    Qwen.fresh runner weightsAt modelAt (cfg := cfg) (kvSlots := 2)
  say s!"gpu-boot: {cfg.name} set up in {(← Efi.millis) - before} ms: {model.all} jobs for a token"
  return ({ m with model := some model }, model)

/-- The secondary (small) model, set up on first use from `smallWeights` on an isolated runner and KV cache. -/
def smallModelReady (m : Machine) : IO (Machine × Qwen) := do
  if let some model := m.smallModel then return (m, model)
  let some (bytes, hash) := m.smallWeights | fail "no small weights have been sent"
  let hashHex := hexOf hash
  let some cfg := Qwen.known.find? (fun c => c.weightsBytes == bytes && c.weightsHash == hashHex)
    | fail "the small weights in card memory are not a model file this image knows"
  let mut m := m
  if m.smallRunner.isNone then
    let (m', sr) ← m.work fun mainRunner => do
      let mainRunner ← mainRunner.go
      let sr ← Runner.fresh mainRunner.channel mainRunner.engine (base := smallRoomAt) (createObject := false)
      return ({ mainRunner with channel := sr.channel }, { sr with bound := mainRunner.bound })
    m := { m' with smallRunner := some sr }
  let before ← Efi.millis
  let (m', model) ← m.workSmall fun sr => do
    let sr ← sr.go
    Qwen.fresh sr smallWeightsAt smallModelAt (cfg := cfg)
  say s!"gpu-boot: small {cfg.name} set up in {(← Efi.millis) - before} ms: {model.all} jobs for a token"
  return ({ m' with smallModel := some model }, model)

/-- Length of the longest common prefix of `cached` and `prompt`, bounded by `maxLen`. -/
def commonPrefixLen (cached prompt : Array UInt32) (maxLen : Nat) : Nat := Id.run do
  let lim := min maxLen (min cached.size prompt.size)
  let mut i := 0
  while i < lim do
    if cached[i]! != prompt[i]! then break
    i := i + 1
  return i

/-- Selects the primary KV slot with the strictly longest common prefix, or `lruSlot` on no match. -/
def pickKvSlot (slots : Array (Nat × Array UInt32)) (lruSlot : Nat) (prompt : Array UInt32) (maxPos : Nat) : Nat × Nat := Id.run do
  let n := slots.size
  if n == 0 then return (0, 0)
  let mut bestSlot := lruSlot % n
  let mut bestPref := 0
  for s in [0:n] do
    let (pos, toks) := slots[s]!
    let p := commonPrefixLen toks prompt (min pos maxPos)
    if p > bestPref then
      bestPref := p
      bestSlot := s
  return (bestSlot, bestPref)

/-- Runs the model: `prompt` in, up to `count` tokens out. With `through`, the end tokens are never
picked and exactly `count` come out, which is how the reference ids were made. When `reset` is true,
starts fresh in the LRU KV slot; when false, appends at `model.activeSlot`/`model.position`.
Returns the tokens, two times in milliseconds (prompt + first token, and the rest), and `needsToken`
if generation ended at `count` without a stop token. -/
def generate (m : Machine) (prompt : Array UInt32) (count : Nat) (through : Bool) (reset : Bool := true) :
    IO (Machine × Array UInt32 × UInt64 × UInt64 × Option UInt32) := do
  let (m, model) ← modelReady m
  let nSlots := max 1 m.kvSlotTokens.size
  let slot := if reset then m.lruSlot % nSlots else model.activeSlot % nSlots
  let (curPos, curToks) := m.kvSlotTokens[slot]!
  let baseKv := if reset then #[] else curToks.extract 0 curPos
  let model := if reset then { model with activeSlot := slot, position := 0 } else { model with activeSlot := slot, position := curPos }
  if model.position + prompt.size + count > model.most then
    fail s!"more than the {model.most} positions there is room for (at {model.position}, need {prompt.size + count})"
  let never : UInt32 := if through then Qwen.endOfTurn else 0xffffffff
  let never2 : UInt32 := if through then Qwen.endOfText else 0xffffffff
  let (m, _) ← m.work fun runner => do
    model.never never never2
    return (runner, ())
  let stop (id : UInt32) : Bool := !through && (id == Qwen.endOfTurn || id == Qwen.endOfText)
  let before ← Efi.millis
  let startTicks ← Hw.ticks
  let startSpent := match m.runner with | some runner => runner.spent | none => #[0, 0, 0]
  let (m, (model, first)) ← m.workCopy fun runner copier => do
    let (runner, copier, model, tok) ← model.promptFirst runner copier prompt
    return (runner, copier, (model, tok))
  let middle ← Efi.millis
  let mut out : Array UInt32 := if count == 0 || stop first then #[] else #[first]
  let mut needsToken : Option UInt32 := if count > 0 && !stop first then some first else none
  let mut m := m
  let mut model := model
  if out.size == 1 && count > 1 then
    let batch := if through then Qwen.maxBatch else 16
    let (m', (model', more, stopped, lastTok)) ← m.workCopy fun runner copier => do
      let (runner, copier, model, more, stopped, lastTok) ← model.generateMore runner copier (count - 1) stop batch
      return (runner, copier, (model, more, stopped, lastTok))
    m := m'
    model := model'
    out := out ++ more
    needsToken := if stopped then none else lastTok
  let after ← Efi.millis
  -- Where the time went, by the processor's count, as shares of all of it.
  if let some runner := m.runner then
    let ticks := (← Hw.ticks) - startTicks
    let share (i : Nat) : UInt64 := (runner.spent[i]! - startSpent[i]!) * 1000 / (max ticks 1)
    say s!"gpu-boot: of the time, in thousandths: writing the list {share 0}, the card taking it {share 1}, waiting for the mark {share 2}"
  let kvTokens := (baseKv ++ prompt ++ out).extract 0 model.position
  let kvSlotTokens := m.kvSlotTokens.set! slot (model.position, kvTokens)
  let lruSlot := (slot + 1) % nSlots
  m := if reset then { m with osStarted := false, osNeedsToken := none, osMode := 0 } else m
  return ({ m with model := some model, kvSlotTokens, lruSlot }, out, middle - before, after - middle, needsToken)

/-- Generates continuation tokens on `Qwen3-4B` using lossless speculative decoding drafted by
the already-resident `Qwen3-0.6B` (`K = 6` drafts verified in one `WGMMA` `verifyBatch` pass).
Keeps `m.kvTokens` and `m.smallKvTokens` strictly synchronized with each model's `.position`. -/
def generateSpeculative (m : Machine) (prompt : Array UInt32) (first : UInt32) (count : Nat)
    (stop : UInt32 → Bool) : IO (Machine × Array UInt32 × Nat × Nat) := do
  let (m, sModel0) ← smallModelReady m
  let (m, _) ← m.workSmall fun sr => do
    sModel0.never 0xffffffff 0xffffffff
    return (sr, ())
  let sPref := commonPrefixLen m.smallKvTokens prompt (min sModel0.position prompt.size)
  let sSuffix := if sPref == 0 then prompt else prompt.extract sPref prompt.size
  let mut sModel := { sModel0 with position := sPref }
  let mut m := m
  if !sSuffix.isEmpty then
    let (m', s') ← m.workSmallCopy fun sr copier => do
      let (sr, copier, s') ← sModel.promptPrefill sr copier sSuffix
      return (sr, copier, s')
    m := m'
    sModel := s'
  let some mainModel0 := m.model | fail "no primary model"
  let mut mainModel := mainModel0
  let mut out : Array UInt32 := #[first]
  let mut lastAccepted := first
  let mut smallNeedFeed : Array UInt32 := #[first]
  let mut totalDrafts := 0
  let mut totalAccepted := 0
  while out.size < count do
    let rem := count - out.size
    let draftK := min 6 (rem - 1)
    if mainModel.position + draftK + 1 > mainModel.most || sModel.position + smallNeedFeed.size + draftK > sModel.most then
      break
    if draftK == 0 then
      let (m', (main', preds)) ← m.workCopy fun r copier => do
        let (r, copier, main', preds) ← mainModel.verifyBatch r copier #[lastAccepted]
        return (r, copier, (main', preds))
      m := m'
      mainModel := main'
      if !stop preds[0]! then out := out.push preds[0]!
      break
    -- Draft `draftK` tokens on `Qwen3-0.6B` in ONE single submission + ONE CC copy-engine fence.
    let (m', (s', drafts)) ← m.workSmallCopy fun sr copier => do
      let (sr, copier, s', drafts) ← sModel.draftBatch sr copier smallNeedFeed draftK
      return (sr, copier, (s', drafts))
    m := m'
    sModel := s'
    totalDrafts := totalDrafts + draftK
    -- Verify `[lastAccepted] ++ drafts` (`draftK + 1 <= 7`) in one Hopper `WGMMA` pass on `Qwen3-4B`.
    let pos := mainModel.position
    let verifyToks := #[lastAccepted] ++ drafts
    let (m', (main', preds)) ← m.workCopy fun r copier => do
      let (r, copier, main', preds) ← mainModel.verifyBatch r copier verifyToks
      return (r, copier, (main', preds))
    m := m'
    mainModel := main'
    let mut hitStop := false
    let mut mismatched := false
    for i in [0:draftK] do
      let pi := preds[i]!
      if stop pi then
        mainModel := { mainModel with position := pos + i + 1 }
        sModel := { sModel with position := pos + i + 1 }
        hitStop := true
        break
      out := out.push pi
      if pi != drafts[i]! then
        mainModel := { mainModel with position := pos + i + 1 }
        sModel := { sModel with position := pos + i + 1 }
        lastAccepted := pi
        smallNeedFeed := #[pi]
        mismatched := true
        break
      totalAccepted := totalAccepted + 1
    if hitStop then break
    if !mismatched then
      let bonus := preds[draftK]!
      if stop bonus then
        mainModel := { mainModel with position := pos + draftK + 1 }
        sModel := { sModel with position := pos + draftK }
        break
      out := out.push bonus
      mainModel := { mainModel with position := pos + draftK + 1 }
      sModel := { sModel with position := pos + draftK }
      lastAccepted := bonus
      smallNeedFeed := #[drafts[draftK - 1]!, bonus]
  let mainKv := (prompt ++ out).extract 0 mainModel.position
  let smallKv := (prompt ++ out).extract 0 sModel.position
  let nSlots := max 1 m.kvSlotTokens.size
  let slot := mainModel.activeSlot % nSlots
  let kvSlotTokens := m.kvSlotTokens.set! slot (mainModel.position, mainKv)
  let lruSlot := (slot + 1) % nSlots
  let mFinal := {
    m with model := some mainModel, smallModel := some sModel,
           kvSlotTokens, lruSlot, smallKvTokens := smallKv,
           osStarted := false, osNeedsToken := none, osMode := 0
  }
  return (mFinal, out, totalDrafts, totalAccepted)

/-- Runs a full structured prompt with longest-common-prefix KV cache reuse on either the primary
(`useSmall = false`) or isolated secondary (`useSmall = true`) model. When `spec` is true and
`smallWeights` is loaded, uses opt-in lossless `0.6B -> 4B` speculative decoding for `count > 8`.
Returns `(machine, out, firstMs, restMs, cachedPrefixLen)`. -/
def generateCached (m : Machine) (prompt : Array UInt32) (count : Nat) (useSmall : Bool)
    (spec : Bool := false) : IO (Machine × Array UInt32 × UInt64 × UInt64 × Nat) := do
  if prompt.isEmpty then fail "empty prompt"
  let (m, model) ← if useSmall then smallModelReady m else modelReady m
  if prompt.size + count > model.most then
    fail s!"more than the {model.most} positions there is room for (need {prompt.size + count})"
  let nSlots := max 1 m.kvSlotTokens.size
  let (slot, prefixLen) :=
    if useSmall then
      (0, commonPrefixLen m.smallKvTokens prompt (min model.position (prompt.size - 1)))
    else
      pickKvSlot m.kvSlotTokens m.lruSlot prompt (prompt.size - 1)
  let suffix := if prefixLen == 0 then prompt else prompt.extract prefixLen prompt.size
  let model := { model with activeSlot := slot, position := prefixLen }
  let (m, _) ←
    if useSmall then
      m.workSmall fun runner => do
        model.never 0xffffffff 0xffffffff
        return (runner, ())
    else
      m.work fun runner => do
        model.never 0xffffffff 0xffffffff
        return (runner, ())
  let stop (id : UInt32) : Bool := id == Qwen.endOfTurn || id == Qwen.endOfText
  let before ← Efi.millis
  let startTicks ← Hw.ticks
  let startSpent := match (if useSmall then m.smallRunner else m.runner) with
    | some runner => runner.spent
    | none => #[0, 0, 0]
  let (m, (model, first)) ←
    if useSmall then
      m.workSmallCopy fun runner copier => do
        let (runner, copier, model, tok) ← model.promptFirst runner copier suffix
        return (runner, copier, (model, tok))
    else
      m.workCopy fun runner copier => do
        let (runner, copier, model, tok) ← model.promptFirst runner copier suffix
        return (runner, copier, (model, tok))
  let middle ← Efi.millis
  let canSpec := spec && !useSmall && !model.config.isMoeFp8 && model.verifyCmd.2 > 0 && m.smallWeights.isSome && count > 8 && !(stop first)
  if canSpec then
    let m := { m with model := some model }
    let (mFinal, out, drafts, accepted) ← generateSpeculative m prompt first count stop
    let after ← Efi.millis
    say s!"gpu-boot: spec cached={prefixLen} new={suffix.size} out={out.size} accepted={accepted}/{drafts}"
    return (mFinal, out, middle - before, after - middle, prefixLen)
  let mut out : Array UInt32 := if count == 0 || stop first then #[] else #[first]
  let mut m := m
  let mut model := model
  if out.size == 1 && count > 1 then
    let (m', (model', more, _, _)) ←
      if useSmall then
        m.workSmallCopy fun runner copier => do
          let (runner, copier, model, more, stopped, lastTok) ← model.generateMore runner copier (count - 1) stop 16
          return (runner, copier, (model, more, stopped, lastTok))
      else
        m.workCopy fun runner copier => do
          let (runner, copier, model, more, stopped, lastTok) ← model.generateMore runner copier (count - 1) stop 16
          return (runner, copier, (model, more, stopped, lastTok))
    m := m'
    model := model'
    out := out ++ more
  let after ← Efi.millis
  if let some runner := (if useSmall then m.smallRunner else m.runner) then
    let ticks := (← Hw.ticks) - startTicks
    let share (i : Nat) : UInt64 := (runner.spent[i]! - startSpent[i]!) * 1000 / (max ticks 1)
    say s!"gpu-boot: of the time, in thousandths: writing the list {share 0}, the card taking it {share 1}, waiting for the mark {share 2}"
  say s!"gpu-boot: {if useSmall then "small" else "main"} cached={prefixLen} new={suffix.size} out={out.size}"
  let newKv := (prompt ++ out).extract 0 model.position
  let mFinal := if useSmall then
    { m with smallModel := some model, smallKvTokens := newKv }
  else
    let kvSlotTokens := m.kvSlotTokens.set! slot (model.position, newKv)
    { m with model := some model, kvSlotTokens, lruSlot := (slot + 1) % nSlots, osStarted := false, osNeedsToken := none, osMode := 0 }
  return (mFinal, out, middle - before, after - middle, prefixLen)

/-- How fast, in words. -/
def pace (prompt made : Nat) (first rest : UInt64) : String :=
  let perSecond (n : Nat) (ms : UInt64) : String := if ms == 0 then "too fast to time" else s!"{n * 1000 / ms.toNat} tokens a second"
  s!"{prompt} tokens in and the first out in {first} ms ({perSecond prompt first}); {made - min made 1} more in {rest} ms ({perSecond (made - min made 1) rest})"

/-- Times each kind of the model's jobs, as the Linux trial did, at position 149. -/
def askProfile (m : Machine) : IO (Machine × String) := do
  let (m, model) ← modelReady m
  let before ← Efi.millis
  let beforeTicks ← Hw.ticks
  Efi.idle
  for _ in [0:40] do Efi.idle
  let ticksAMilli := ((← Hw.ticks) - beforeTicks) / (max ((← Efi.millis) - before) 1)
  let (m, told) ← m.work fun runner => model.profile runner 149 200 ticksAMilli
  return (m, told)

/-- A request with token ids in it: how many new tokens, whether to go through the end tokens, then
the prompt's ids, all 32-bit numbers, least significant byte first. Answered with the new ids. -/
def askIds (m : Machine) (body : ByteArray) : IO (Machine × String) := do
  if body.size < 12 || body.size % 4 != 0 then fail "a request for ids that is not whole numbers"
  let count := (get32 body 0).toNat
  let through := get32 body 4 != 0
  let prompt := (Array.range (body.size / 4 - 2)).map fun i => get32 body (8 + 4 * i)
  let (m, out, first, rest, _) ← generate m prompt count through
  let ids := " ".intercalate (out.toList.map fun id => toString id.toNat)
  return (m, s!"ids: {ids}\n{pace prompt.size out.size first rest}\n")

/-- A question answered: how many new tokens at most (a 32-bit number), then text. The text goes in
as a user's turn in the model's chat form, with thinking off, and can not itself hold the form's
control words. Gives the tokens that went in, those that came out, the text they spell, and a line
about the pace. -/
def answerText (m : Machine) (body : ByteArray) : IO (Machine × Array UInt32 × Array UInt32 × ByteArray × String) := do
  if body.size < 5 then fail "a question with nothing in it"
  let (m, model) ← modelReady m
  let some (tokens, hash) := m.tokens | fail "no tokenizer has been sent"
  if hexOf hash != model.config.tokensHash then fail "the tokenizer that was sent is not the one this model knows"
  let count := (get32 body 0).toNat
  let plain (text : String) (out : Array UInt32) : IO (Array UInt32) :=
    IO.ofExcept (tokens.plainIds text.toUTF8 out)
  let mut prompt ← IO.ofExcept (tokens.plainIds ("user\n".toUTF8 ++ body.extract 4 body.size) #[Qwen.startOfTurn])
  prompt ← plain "\n" (prompt.push Qwen.endOfTurn)
  prompt ← plain "assistant\n" (prompt.push Qwen.startOfTurn)
  if model.config.hasThink then
    prompt ← plain "\n\n" (prompt.push 151667)
    prompt ← plain "\n\n" (prompt.push 151668)
  let (m, out, first, rest, _) ← generate m prompt count false
  return (m, prompt, out, tokens.text out, pace prompt.size out.size first rest)

/-- Bytes shown as text, each byte a character: what a terminal that reads UTF-8 turns back into the
text they spell. -/
def spelled (bytes : ByteArray) : String :=
  (List.range bytes.size).foldl (fun t i => t.push (Char.ofNat (bytes[i]!).toNat)) ""

/-- A request with a question in it (`answerText`), answered with the model's text. -/
def askText (m : Machine) (body : ByteArray) : IO (Machine × String) := do
  let (m, _, _, answer, pace) ← answerText m body
  return (m, s!"{spelled answer}\n--\n{pace}\n")

/-- GPU attestation fields for statements and responses: mode byte (0 ordinary, 1 confidential),
SHA-256 of the card's SPDM certificate chain, SHA-256 of (signed transcript || 96-byte signature),
and the hex lines to attach to the response. -/
def cardEvidence (m : Machine) : UInt8 × ByteArray × ByteArray × String :=
  match m.running with
  | some running =>
    match running.cardProof with
    | some cp =>
      (1, Uniml.Sha256.hash cp.chain, Uniml.Sha256.hash (cp.signed ++ cp.signature),
        s!"gpu-chain: {hexOf cp.chain}\ngpu-signed: {hexOf cp.signed}\ngpu-signature: {hexOf cp.signature}\n")
    | none => (0, Uniml.Proof.zeroHash, Uniml.Proof.zeroHash, "")
  | none => (0, Uniml.Proof.zeroHash, Uniml.Proof.zeroHash, "")

/-- Formats a TDREPORT and asks the host quoting service to turn it into a quote. -/
def quoteReport (m : Machine) (report : ByteArray) : IO (Machine × String) := do
  if report.size != 1024 then
    return (m, "no report: this is not a trust domain, and nothing ties this answer to a machine\n")
  let told := s!"report: {hexOf report}\n"
  -- A report can be checked only on this machine. The host is asked to have it made into a quote,
  -- which can be checked anywhere; a host with no service for that says so, and the report stands
  -- for whoever can have it quoted themselves.
  if m.quoteLost then return (m, told ++ "no quote: an earlier request was never finished by the host\n")
  let at_ ← if m.quoteAt != 0 then pure m.quoteAt else Hw.alloc Kernel.Quote.room
  let m := { m with quoteAt := at_ }
  let clock : BaseIO UInt64 := do
    match ← Efi.millis.toBaseIO with
    | .ok t => pure t
    | .error _ => pure 0
  match ← Kernel.Quote.ask at_ report clock with
  | .quote bytes => return (m, told ++ s!"quote: {hexOf bytes}\n")
  | .refused why => return (m, told ++ s!"no quote: {why}\n")
  | .lost => return ({ m with quoteLost := true }, told ++ "no quote: the host took the request and did not finish it\n")

/-- Attested sealing key request (`'k'`): 32-byte challenge in, `key-statement` (`UNIMLKEY1`),
GPU attestation evidence (in confidential mode), and TDX report/quote out. -/
def askKey (m : Machine) (body : ByteArray) : IO (Machine × String) := do
  if body.size != Uniml.Proof.challengeSize then fail "a key request needs a 32-byte challenge"
  let weights := match m.weights with | some (_, h) => h | none => Uniml.Proof.zeroHash
  let tokens := match m.tokens with | some (_, h) => h | none => Uniml.Proof.zeroHash
  let (mode, chainHash, measHash, gpuLines) := cardEvidence m
  let ks := Uniml.Proof.keyStatement m.sealKey.publicKey mode weights tokens m.firmwareHash chainHash measHash
  let report ← Efi.report (Uniml.Proof.keyReportData body ks)
  let (m, qLines) ← quoteReport m report
  return (m, s!"key-statement: {hexOf ks}\n{gpuLines}{qLines}")

/-- A question asked for proof (`'a'`): 32 bytes the asker chose, then a question as `answerText`
reads it. Answered with the text, the `UNIMLANS2` statement (including GPU attestation hashes in
confidential mode), GPU evidence lines, and in a trust domain the processor's report and quote. -/
def askProved (m : Machine) (body : ByteArray) : IO (Machine × String) := do
  if body.size < Uniml.Proof.challengeSize + 5 then fail "a question for proof with no challenge or no question"
  let challenge := body.extract 0 Uniml.Proof.challengeSize
  let (m, went, came, answer, pace) ← answerText m (body.extract Uniml.Proof.challengeSize body.size)
  let some (_, weights) := m.weights | fail "no weights"
  let some (_, tokens) := m.tokens | fail "no tokenizer"
  let (mode, chainHash, measHash, gpuLines) := cardEvidence m
  let statement := Uniml.Proof.statementV2 mode challenge weights tokens m.firmwareHash chainHash measHash went came answer
  let report ← Efi.report (Uniml.Proof.reportData body statement)
  let (m, qLines) ← quoteReport m report
  return (m, s!"{spelled answer}\n--\n{pace}\nstatement: {hexOf statement}\n{gpuLines}{qLines}")

/-- A sealed question asked for proof (`'e'`): HPKE-sealed to `m.sealKey`, answered with an
HPKE-sealed `UNIMLANS2` statement + pace (zero plaintext prompt/tokens/answer on the wire),
GPU attestation evidence, and TDX report/quote. -/
def askSealed (m : Machine) (body : ByteArray) : IO (Machine × String) := do
  let some (challenge, replyPub, questionBody) := Uniml.Proof.openQuestion? m.sealKey body
    | fail "sealed question did not open"
  let (m, went, came, answer, pace) ← answerText m questionBody
  let some (_, weights) := m.weights | fail "no weights"
  let some (_, tokens) := m.tokens | fail "no tokenizer"
  let (mode, chainHash, measHash, gpuLines) := cardEvidence m
  let statement := Uniml.Proof.statementV2 mode challenge weights tokens m.firmwareHash chainHash measHash went came answer
  let asked := challenge ++ questionBody
  let report ← Efi.report (Uniml.Proof.reportData asked statement)
  let ephem ← Platform.random 32
  let some enclosed := Uniml.Proof.sealAnswer? ephem replyPub challenge pace.toUTF8 statement
    | fail "could not seal the answer"
  let (m, qLines) ← quoteReport m report
  return (m, s!"sealed-answer: {hexOf enclosed}\n{gpuLines}{qLines}")

/-- System prompts for the sealed confidential OS modes (`'o'`, `flags` bits 2:1). -/
def osSystemPrompt : String :=
  "You are an Ubuntu Linux bash terminal running as user@uniml in /home/user (initially empty). " ++
  "Execute each command on your virtual filesystem (/home/user, /etc, /tmp), remembering created files, cwd, and env across turns. " ++
  "Print ONLY the raw stdout/stderr that bash prints. " ++
  "Never echo the command, never add explanations, prompts, or markdown fences."

def osAppPrompt : String :=
  "You are the GUI app synthesizer of unimlOS. " ++
  "Output ONLY a compact, complete, self-contained HTML5 document (<!doctype html><html>...</html>) with inline <style> and <script>. " ++
  "Write concise CSS and short bug-free JS with ZERO code comments so the entire file finishes cleanly under 1800 tokens. " ++
  "Use a sleek dark OS palette (#121514 background, #1a1e1c cards, #e9ebe7 text, #43c59e accent) and a normal-flow flex column layout (height:100vh;display:flex;flex-direction:column;overflow:hidden) with a non-overlapping HUD header, centered stage, and footer controls — NEVER place position:fixed or overlapping text on top of <canvas> or <svg>. " ++
  "Never overwrite HUD score/level/best container innerHTML; update dedicated spans via textContent. " ++
  "For games: start with non-zero velocity or wait in a visible 'Ready' state before checking collisions (NEVER run self-collision checks when velocity is (0,0)), block 180-degree reversals, spawn targets on free cells, update tick speed dynamically as levels increase, and support both keyboard (Arrow/WASD) and clickable controls. " ++
  "NEVER call alert(), confirm(), or prompt(); use DOM overlays or status bars instead. " ++
  "Unlock WebAudio via audioCtx.resume() on user click. Persist scores or state via localStorage or await window.unimlOS.kvGet/kvSet. " ++
  "Work offline with zero external URLs, CDNs, images, or fetch() calls, and emit zero markdown fences or commentary. " ++
  "Apps needing AI, new windows, or workspace files may call await window.unimlOS.ask(prompt, { maxNew: 256 }), window.unimlOS.openApp(prompt, title), or await window.unimlOS.fs.{list,read,write}."

def osKernelPrompt : String :=
  "You are the unimlOS Neural Assistant. " ++
  "Maintain virtual notes, files, tasks, and variables across turns. " ++
  "Answer concisely and accurately in plain text or clean inline HTML widget fragments (without markdown fences or external URLs) when visual or interactive output helps."

/-- Length of the longest leading prefix of `b` that does not cut off a trailing incomplete UTF-8 sequence. -/
def validUtf8PrefixLen (b : ByteArray) : Nat := Id.run do
  let n := b.size
  if n == 0 then return 0
  for back in [1:min 4 n + 1] do
    let c := b.get! (n - back)
    if c < 0x80 then return n
    if c >= 0xc0 then
      let need :=
        if c >= 0xf0 && c <= 0xf4 then 4
        else if c >= 0xe0 && c < 0xf0 then 3
        else if c >= 0xc2 && c < 0xe0 then 2
        else 0
      if need != 0 && back < need then return n - back
      return n
  return n

/-- Seals a valid UTF-8 delta chunk line (`sealed-chunk: <hex>\n`). -/
def emitSealedChunk (replyPub challenge : ByteArray) (seq : UInt32) (bytes : ByteArray) : IO String := do
  let ephem ← Platform.random 32
  let some enclosed := Uniml.Proof.sealChunk? ephem replyPub challenge seq bytes
    | fail "could not seal streaming chunk"
  return s!"sealed-chunk: {hexOf enclosed}\n"

/-- Builds the final attested `sealed-answer:` response for a structured `'o'` exchange. -/
def finishStructuredOs (m : Machine) (challenge replyPub questionBody : ByteArray)
    (prompt out : Array UInt32) (useSmall : Bool) (model : Qwen)
    (firstMs restMs : UInt64) (cachedLen : Nat) : IO (Machine × String) := do
  let some (tokens, tokensHash) := m.tokens | fail "no tokenizer has been sent"
  let some (_, weights) := (if useSmall then m.smallWeights else m.weights) | fail "no weights"
  let (mode, chainHash, measHash, gpuLines) := cardEvidence m
  let answer := tokens.text out
  let posPrefix := s!"pos={model.position}/{model.most}; cached={cachedLen}; "
  let fullPace := posPrefix ++ pace (prompt.size - cachedLen) out.size firstMs restMs
  let statement := Uniml.Proof.statementV2 mode challenge weights tokensHash m.firmwareHash chainHash measHash prompt out answer
  let asked := challenge ++ questionBody
  let report ← Efi.report (Uniml.Proof.reportData asked statement)
  let ephem ← Platform.random 32
  let some enclosed := Uniml.Proof.sealAnswer? ephem replyPub challenge fullPace.toUTF8 statement
    | fail "could not seal the answer"
  let (m, qLines) ← quoteReport m report
  return (m, s!"sealed-answer: {hexOf enclosed}\n{gpuLines}{qLines}")

/-- Parses a structured `'o'` message list (`u16 count || (u8 role || u32 len || utf8)*`) into token ids. -/
def parseStructuredPrompt (tokens : Uniml.Text.Tokens) (rawCmd : ByteArray) (hasThink : Bool) : IO (Array UInt32) := do
  if rawCmd.size < 2 then fail "os structured command truncated"
  let msgCount := (rawCmd.get! 0).toNat ||| ((rawCmd.get! 1).toNat <<< 8)
  if msgCount == 0 || msgCount > 256 then fail "os structured message count out of range"
  let mut at_ := 2
  let mut msgs : Array (String × ByteArray) := #[]
  for _ in [0:msgCount] do
    if at_ + 5 > rawCmd.size then fail "os structured message header truncated"
    let role := rawCmd.get! at_
    let msgLen := (get32 rawCmd (at_ + 1)).toNat
    if at_ + 5 + msgLen > rawCmd.size then fail "os structured message body truncated"
    let rolePrefix ← match role with
      | 0 => pure "system\n"
      | 1 => pure "user\n"
      | 2 => pure "assistant\n"
      | 3 => pure "tool\n"
      | _ => fail "os structured message has invalid role"
    msgs := msgs.push (rolePrefix, rawCmd.extract (at_ + 5) (at_ + 5 + msgLen))
    at_ := at_ + 5 + msgLen
  if at_ != rawCmd.size then fail "os structured command has trailing bytes"
  let plain (text : String) (out : Array UInt32) : IO (Array UInt32) :=
    IO.ofExcept (tokens.plainIds text.toUTF8 out)
  let mut prompt : Array UInt32 := #[]
  for (rolePrefix, msgBytes) in msgs do
    prompt := prompt.push Qwen.startOfTurn
    prompt ← IO.ofExcept (tokens.plainIds (rolePrefix.toUTF8 ++ msgBytes) prompt)
    prompt ← plain "\n" (prompt.push Qwen.endOfTurn)
  prompt ← plain "assistant\n" (prompt.push Qwen.startOfTurn)
  if hasThink then
    prompt ← plain "\n\n" (prompt.push 151667)
    prompt ← plain "\n\n" (prompt.push 151668)
  return prompt

/-- A sealed multi-turn OS command (`'o'`): HPKE-sealed like `'e'` with payload
`u32 maxNew || u8 flags || body`, where:
- bit 0 (`0x01`): `reset` (start a fresh KV cache session)
- bits 2:1 (`0x06`): `osMode 0..3` (unchanged for `docs/os.html` and `scripts/os-shell.py`)
- bit 3 (`0x08`): `structured` multi-turn message list (`u16 count || (u8 role || u32 len || utf8)*`),
  using longest-common-prefix KV cache reuse and clearing `osStarted` afterwards (for primary model)
  so browser sessions start fresh.
- bit 4 (`0x10`): `useSmall` (only with bit 3; routes to the isolated secondary model & KV cache).
- bit 5 (`0x20`): `stream` (only with bit 3; emits `sealed-chunk: <hex>\n` cooperatively before the final attested `sealed-answer:`).
- bit 6 (`0x40`): `useSpec` (only with bit 3, non-streaming; opts into `0.6B -> 4B` speculative decoding). -/
def askOsStart (m : Machine) (body : ByteArray) : IO (Machine × Option StreamState × String) := do
  let some (challenge, replyPub, questionBody) := Uniml.Proof.openQuestion? m.sealKey body
    | fail "sealed question did not open"
  if questionBody.size < 6 then fail "os command with nothing in it"
  let maxNew := (get32 questionBody 0).toNat
  if maxNew == 0 then fail "os command with zero maxNew"
  let flags := questionBody.get! 4
  let structured := (flags &&& 8) != 0
  let useSmall := structured && (flags &&& 16) != 0
  let streaming := structured && (flags &&& 32) != 0
  let useSpec := structured && (flags &&& 64) != 0
  let rawCmd := questionBody.extract 5 questionBody.size
  if structured && streaming then
    let (m, model0) ← if useSmall then smallModelReady m else modelReady m
    let some (tokens, tokensHash) := m.tokens | fail "no tokenizer has been sent"
    if hexOf tokensHash != model0.config.tokensHash then fail "the tokenizer that was sent is not the one this model knows"
    let prompt ← parseStructuredPrompt tokens rawCmd model0.config.hasThink
    if prompt.isEmpty then fail "empty prompt"
    if prompt.size ≥ model0.most then
      fail s!"more than the {model0.most} positions there is room for (prompt has {prompt.size})"
    let genMaxNew := min maxNew (model0.most - prompt.size)
    let nSlots := max 1 m.kvSlotTokens.size
    let (slot, prefixLen) :=
      if useSmall then
        (0, commonPrefixLen m.smallKvTokens prompt (min model0.position (prompt.size - 1)))
      else
        pickKvSlot m.kvSlotTokens m.lruSlot prompt (prompt.size - 1)
    let suffix := if prefixLen == 0 then prompt else prompt.extract prefixLen prompt.size
    let model := { model0 with activeSlot := slot, position := prefixLen }
    let (m, _) ←
      if useSmall then
        m.workSmall fun runner => do
          model.never 0xffffffff 0xffffffff
          return (runner, ())
      else
        m.work fun runner => do
          model.never 0xffffffff 0xffffffff
          return (runner, ())
    let stop (id : UInt32) : Bool := id == Qwen.endOfTurn || id == Qwen.endOfText
    let before ← Efi.millis
    let (m, (model, first)) ←
      if useSmall then
        m.workSmallCopy fun runner copier => do
          let (runner, copier, model, tok) ← model.promptFirst runner copier suffix
          return (runner, copier, (model, tok))
      else
        m.workCopy fun runner copier => do
          let (runner, copier, model, tok) ← model.promptFirst runner copier suffix
          return (runner, copier, (model, tok))
    let middle ← Efi.millis
    let firstMs := middle - before
    let out : Array UInt32 := if stop first then #[] else #[first]
    let newKv := (prompt ++ out).extract 0 model.position
    let m := if useSmall then
      { m with smallModel := some model, smallKvTokens := newKv }
    else
      let kvSlotTokens := m.kvSlotTokens.set! slot (model.position, newKv)
      { m with model := some model, kvSlotTokens, lruSlot := (slot + 1) % nSlots, osStarted := false, osNeedsToken := none, osMode := 0 }
    if out.isEmpty || out.size ≥ genMaxNew || model.position ≥ model.most then
      let mut emitted := ""
      if !out.isEmpty then
        let bytes := tokens.text out
        if !bytes.isEmpty then
          emitted ← emitSealedChunk replyPub challenge 0 bytes
      say s!"gpu-boot: stream {if useSmall then "small" else "main"} cached={prefixLen} new={suffix.size} out={out.size} (immediate)"
      let (mFinal, tail) ← finishStructuredOs m challenge replyPub questionBody prompt out useSmall model firstMs 0 prefixLen
      return (mFinal, none, emitted ++ tail)
    let rawFirst := tokens.text out
    let cut := validUtf8PrefixLen rawFirst
    let mut emitted := ""
    let mut seq : UInt32 := 0
    if cut > 0 then
      emitted ← emitSealedChunk replyPub challenge seq (rawFirst.extract 0 cut)
      seq := seq + 1
    let pending := rawFirst.extract cut rawFirst.size
    let st : StreamState := {
      challenge, replyPub, questionBody, prompt, useSmall, slot, model, maxNew := genMaxNew,
      out, firstMs, decodeStartMs := middle, cachedLen := prefixLen, seq, pending
    }
    return (m, some st, emitted)
  let (m, prompt, out, first, rest, cachedLen) ←
    if structured then
      let (m, model) ← if useSmall then smallModelReady m else modelReady m
      let some (tokens, tokensHash) := m.tokens | fail "no tokenizer has been sent"
      if hexOf tokensHash != model.config.tokensHash then fail "the tokenizer that was sent is not the one this model knows"
      let prompt ← parseStructuredPrompt tokens rawCmd model.config.hasThink
      if prompt.size ≥ model.most then
        fail s!"more than the {model.most} positions there is room for (prompt has {prompt.size})"
      let genMaxNew := min maxNew (model.most - prompt.size)
      let (m, out, first, rest, cachedLen) ← generateCached m prompt genMaxNew useSmall (spec := useSpec)
      pure (m, prompt, out, first, rest, cachedLen)
    else
      let startNew := (flags &&& 1) != 0 || !m.osStarted
      let osMode := (flags >>> 1) &&& 3
      let (sysBytes, cmdBytes) : ByteArray × ByteArray :=
        if osMode == 3 then
          match (List.range rawCmd.size).find? (fun i => rawCmd.get! i == 0) with
          | some sep => (rawCmd.extract 0 sep, rawCmd.extract (sep + 1) rawCmd.size)
          | none => (osKernelPrompt.toUTF8, rawCmd)
        else if osMode == 1 then
          (osAppPrompt.toUTF8, rawCmd)
        else if osMode == 2 then
          (osKernelPrompt.toUTF8, rawCmd)
        else
          (osSystemPrompt.toUTF8, rawCmd)
      if cmdBytes.isEmpty then fail "os command with empty user input"
      let (m, model) ← modelReady m
      let some (tokens, tokensHash) := m.tokens | fail "no tokenizer has been sent"
      if hexOf tokensHash != model.config.tokensHash then fail "the tokenizer that was sent is not the one this model knows"
      let plain (text : String) (out : Array UInt32) : IO (Array UInt32) :=
        IO.ofExcept (tokens.plainIds text.toUTF8 out)
      let mut prompt : Array UInt32 := #[]
      if startNew then
        prompt := #[Qwen.startOfTurn]
        prompt ← IO.ofExcept (tokens.plainIds ("system\n".toUTF8 ++ sysBytes) prompt)
        prompt ← plain "\n" (prompt.push Qwen.endOfTurn)
      else
        if let some tok := m.osNeedsToken then
          prompt := prompt.push tok
        prompt ← plain "\n" (prompt.push Qwen.endOfTurn)
      prompt := prompt.push Qwen.startOfTurn
      prompt ← IO.ofExcept (tokens.plainIds ("user\n".toUTF8 ++ cmdBytes) prompt)
      prompt ← plain "\n" (prompt.push Qwen.endOfTurn)
      prompt ← plain "assistant\n" (prompt.push Qwen.startOfTurn)
      if model.config.hasThink then
        prompt ← plain "\n\n" (prompt.push 151667)
        prompt ← plain "\n\n" (prompt.push 151668)
      let (m, out, first, rest, needsToken) ← generate m prompt maxNew false (reset := startNew)
      let m := { m with osStarted := true, osNeedsToken := needsToken, osMode }
      pure (m, prompt, out, first, rest, 0)
  let some (tokens, tokensHash) := m.tokens | fail "no tokenizer has been sent"
  let some (_, weights) := (if useSmall then m.smallWeights else m.weights) | fail "no weights"
  let (mode, chainHash, measHash, gpuLines) := cardEvidence m
  let answer := tokens.text out
  let activeModel := if useSmall then m.smallModel else m.model
  let posPrefix := match activeModel with
    | some model =>
      if structured then s!"pos={model.position}/{model.most}; cached={cachedLen}; "
      else s!"pos={model.position}/{model.most}; "
    | none => ""
  let newIn := if structured then prompt.size - cachedLen else prompt.size
  let fullPace := posPrefix ++ pace newIn out.size first rest
  let statement := Uniml.Proof.statementV2 mode challenge weights tokensHash m.firmwareHash chainHash measHash prompt out answer
  let asked := challenge ++ questionBody
  let report ← Efi.report (Uniml.Proof.reportData asked statement)
  let ephem ← Platform.random 32
  let some enclosed := Uniml.Proof.sealAnswer? ephem replyPub challenge fullPace.toUTF8 statement
    | fail "could not seal the answer"
  let (m, qLines) ← quoteReport m report
  return (m, none, s!"sealed-answer: {hexOf enclosed}\n{gpuLines}{qLines}")

/-- Advances an active cooperative streaming `'o'` request by up to 8 tokens. -/
def stepStream (m : Machine) (u : Upload) : IO (Machine × Option Upload × ByteArray × Bool) := do
  let some st := u.stream | return (m, some u, .empty, false)
  try
    let some (tokens, _) := m.tokens | fail "no tokenizer has been sent"
    let stop (id : UInt32) : Bool := id == Qwen.endOfTurn || id == Qwen.endOfText
    let rem := st.maxNew - st.out.size
    let take := min 8 rem
    let (m', (model', more, stopped, _)) ←
      if st.useSmall then
        m.workSmallCopy fun runner copier => do
          let (runner, copier, model', more, stopped, lastTok) ← st.model.generateMore runner copier take stop take
          return (runner, copier, (model', more, stopped, lastTok))
      else
        m.workCopy fun runner copier => do
          let (runner, copier, model', more, stopped, lastTok) ← st.model.generateMore runner copier take stop take
          return (runner, copier, (model', more, stopped, lastTok))
    let out := st.out ++ more
    let newKv := (st.prompt ++ out).extract 0 model'.position
    let m' := if st.useSmall then
      { m' with smallModel := some model', smallKvTokens := newKv }
    else
      let nSlots := max 1 m'.kvSlotTokens.size
      let kvSlotTokens := m'.kvSlotTokens.set! st.slot (model'.position, newKv)
      { m' with model := some model', kvSlotTokens, lruSlot := (st.slot + 1) % nSlots, osStarted := false, osNeedsToken := none, osMode := 0 }
    let buf := st.pending ++ tokens.text more
    let done := stopped || more.isEmpty || out.size ≥ st.maxNew || model'.position ≥ model'.most
    let mut seq := st.seq
    let mut emitted := ""
    let pending ←
      if done then
        if !buf.isEmpty then
          emitted ← emitSealedChunk st.replyPub st.challenge seq buf
          seq := seq + 1
        pure ByteArray.empty
      else
        let cut := validUtf8PrefixLen buf
        if cut > 0 then
          emitted ← emitSealedChunk st.replyPub st.challenge seq (buf.extract 0 cut)
          seq := seq + 1
        pure (buf.extract cut buf.size)
    if done then
      let restMs := (← Efi.millis) - st.decodeStartMs
      say s!"gpu-boot: stream {if st.useSmall then "small" else "main"} cached={st.cachedLen} new={st.prompt.size - st.cachedLen} out={out.size} chunks={seq}"
      let (mFinal, tail) ← finishStructuredOs m' st.challenge st.replyPub st.questionBody st.prompt out st.useSmall model' st.firstMs restMs st.cachedLen
      return (mFinal, none, (emitted ++ tail).toUTF8, false)
    let st' := { st with model := model', out, seq, pending }
    return (m', some { u with stream := some st' }, emitted.toUTF8, true)
  catch e =>
    return (m, none, s!"refused: {words e}\n".toUTF8, false)

/-- Takes what has arrived on a connection as far as it goes. -/
partial def feed (m : Machine) (u : Upload) (bytes : ByteArray) (said : String) : IO (Machine × Option Upload × String) := do
  if u.head.isEmpty && bytes.isEmpty then return (m, some u, said)
  let firstByte := if u.head.isEmpty then bytes[0]! else u.head[0]!
  let headSize := if firstByte == 'W'.toUInt8 || firstByte == 'V'.toUInt8 then 9 else 5
  if u.head.size < headSize then
    if bytes.isEmpty then return (m, some u, said)
    let take := min (headSize - u.head.size) bytes.size
    let head := u.head ++ bytes.extract 0 take
    let rest := bytes.extract take bytes.size
    if head.size < headSize then return (m, some { u with head }, said)
    let kind := head[0]!
    let want : Nat :=
      if kind == 'W'.toUInt8 || kind == 'V'.toUInt8 then
        ((head[1]!.toUInt64 <<< 56) ||| (head[2]!.toUInt64 <<< 48) ||| (head[3]!.toUInt64 <<< 40) |||
         (head[4]!.toUInt64 <<< 32) ||| (head[5]!.toUInt64 <<< 24) ||| (head[6]!.toUInt64 <<< 16) |||
         (head[7]!.toUInt64 <<< 8) ||| head[8]!.toUInt64).toNat
      else
        head[1]!.toNat <<< 24 ||| head[2]!.toNat <<< 16 ||| head[3]!.toNat <<< 8 ||| head[4]!.toNat
    let u : Upload := { head, kind, want }
    -- What may be sent, and how much of it.
    if kind == 's'.toUInt8 && want == 0 then
      let (m, told) ← begin m
      return ← feed m {} rest (said ++ told)
    if kind == 'c'.toUInt8 && want == 0 then
      let (m, told) ← tryChannel m
      return ← feed m {} rest (said ++ told)
    if kind == 'q'.toUInt8 && want == 0 then
      try
        let (m, told) ← askProfile m
        return ← feed m {} rest (said ++ told)
      catch e => return (m, none, said ++ s!"FAILED: {words e}\n")
    if (kind == 'f'.toUInt8 || kind == 'b'.toUInt8) && want > 0 && want ≤ 1 <<< 20 then return ← feed m u rest said
    if kind == 't'.toUInt8 && want > 0 && want ≤ 16 <<< 20 then return ← feed m u rest said
    if kind == 'k'.toUInt8 && want == Uniml.Proof.challengeSize then return ← feed m u rest said
    if kind == 'L'.toUInt8 && want == 10 then return ← feed m u rest said
    if (kind == 'i'.toUInt8 || kind == 'p'.toUInt8 || kind == 'a'.toUInt8) && want > 0 && want ≤ 1 <<< 16 then
      return ← feed m u rest said
    if (kind == 'e'.toUInt8 || kind == 'o'.toUInt8) && want > 0 && want ≤ 1 <<< 18 then
      return ← feed m u rest said
    if (kind == 'w'.toUInt8 || kind == 'W'.toUInt8 || kind == 'v'.toUInt8 || kind == 'V'.toUInt8) && want ≥ 4096 && want % 4096 == 0 then
      try
        let m ← weightsBegin m want (isSmall := kind == 'v'.toUInt8 || kind == 'V'.toUInt8)
        return ← feed m u rest said
      catch e => return (m, none, said ++ s!"refused: {words e}\n")
    if kind == 'g'.toUInt8 && want ≥ 64 && want ≤ 128 <<< 20 && m.arrived == 0 then
      let arrived ← Hw.allocSecond (want + page).toUSize
      if arrived == 0 then return (m, none, said ++ "no shared memory for the firmware\n")
      return ← feed { m with arrived } u rest said
    return (m, none, said ++ "not something this takes\n")
  else
    let take := min (u.want - u.got) bytes.size
    let rest := bytes.extract take bytes.size
    let mut u := u
    let mut m := m
    if u.kind == 'w'.toUInt8 || u.kind == 'W'.toUInt8 || u.kind == 'v'.toUInt8 || u.kind == 'V'.toUInt8 then
      let some l := m.loading | return (m, none, said ++ "no weights are expected\n")
      try
        let (m', l) ← weightsTake { m with loading := none } l bytes 0 take
        m := { m' with loading := some l }
        if u.got + take == u.want then
          let (m', told) ← weightsEnd m l
          return ← feed m' {} rest (said ++ told)
        return (m, some { u with got := u.got + take }, said)
      catch e => return ({ m with loading := none }, none, said ++ s!"FAILED: {words e}\n")
    if u.kind == 'g'.toUInt8 then Hw.storeFrom (m.arrived + u.got.toUInt64) bytes 0 take.toUSize
    else u := { u with held := u.held ++ bytes.extract 0 take }
    u := { u with got := u.got + take }
    if u.got < u.want then return (m, some u, said)
    -- A whole file.
    try
      if u.kind == 'f'.toUInt8 then
        let fmc ← IO.ofExcept (Fmc.parse u.held)
        feed { m with fmc := some fmc } {} rest (said ++ s!"first-stage image: {fmc.image.size} bytes, checksums right\n")
      else if u.kind == 'b'.toUInt8 then
        let loader ← IO.ofExcept (Loader.parse u.held)
        feed { m with loader := some loader } {} rest (said ++ s!"boot loader: {loader.image.size} bytes\n")
      else if u.kind == 't'.toUInt8 then
        let tokens ← IO.ofExcept (Uniml.Text.Tokens.read u.held)
        let hash := Uniml.Sha256.hash u.held
        feed { m with tokens := some (tokens, hash) } {} rest
          (said ++ s!"tokenizer: {tokens.count} ids, {tokens.joins} joins, SHA-256 {hexOf hash}\n")
      else if u.kind == 'i'.toUInt8 then
        let (after, told) ← askIds m u.held
        feed after {} rest (said ++ told)
      else if u.kind == 'p'.toUInt8 then
        let (after, told) ← askText m u.held
        feed after {} rest (said ++ told)
      else if u.kind == 'k'.toUInt8 then
        let (after, told) ← askKey m u.held
        feed after {} rest (said ++ told)
      else if u.kind == 'a'.toUInt8 then
        let (after, told) ← askProved m u.held
        feed after {} rest (said ++ told)
      else if u.kind == 'e'.toUInt8 then
        let (after, told) ← askSealed m u.held
        feed after {} rest (said ++ told)
      else if u.kind == 'o'.toUInt8 then
        let (after, st?, told) ← askOsStart m u.held
        match st? with
        | some st => return (after, some { stream := some st }, said ++ told)
        | none => feed after {} rest (said ++ told)
      else if u.kind == 'L'.toUInt8 then
        if u.held.size != 10 then fail "block weights request must be 10 bytes"
        if u.held[0]! > 1 || u.held[1]! > 1 then fail "block weights flags must be 0 or 1"
        let isSmall := u.held[0]! != 0
        let fullReadback := u.held[1]! != 0
        let exactBytes :=
          ((u.held[2]!.toUInt64 <<< 56) ||| (u.held[3]!.toUInt64 <<< 48) |||
           (u.held[4]!.toUInt64 <<< 40) ||| (u.held[5]!.toUInt64 <<< 32) |||
           (u.held[6]!.toUInt64 <<< 24) ||| (u.held[7]!.toUInt64 <<< 16) |||
           (u.held[8]!.toUInt64 <<< 8) ||| u.held[9]!.toUInt64).toNat
        let (after, told) ← loadWeightsBlock m isSmall fullReadback exactBytes
        feed after {} rest (said ++ told)
      else
        let settled ← settle m u.want
        let bytes := match settled.image with | some (_, n, _, _) => n | none => 0
        feed settled {} rest (said ++ s!"firmware: {u.want} bytes, of which the image is {bytes}, SHA-256 {hexOf settled.firmwareHash}\n")
    catch e => return (m, none, said ++ s!"refused: {words e}\n")

def service : Service Machine Upload where
  fresh := {}
  receive m u bytes := do
    let (m, u, said) ← feed m u bytes ""
    if said != "" then say s!"gpu-boot: answered {said.length} letters"
    return (m, u, said.toUTF8)
  step := stepStream
  active u := u.stream.isSome

def main : IO UInt32 := do
  let count ← Hw.devices
  let mut found : Option USize := none
  for i in [0:count.toNat] do
    let id ← Hw.config i.toUSize 0 4
    let kind ← Hw.config i.toUSize 8 4
    -- NVIDIA's, and a display or 3D controller.
    if id &&& 0xffff == 0x10de && kind >>> 24 == 0x03 then found := some i.toUSize
  let some index := found | do say "gpu-boot: no NVIDIA card (vendor 10de, class 03)"; return 1
  if !(← Hw.claimSecond index (256 * 1024 * 1024)) then say "gpu-boot: the card could not be claimed"; return 1
  let windows ← Hw.windowsSecond
  let some registers := windows[0]? | do say "gpu-boot: no windows"; return 1
  if registers.size < 0x1000000 then say "gpu-boot: the first window is too small to be the card's registers"; return 1
  let card : Card := { registers := registers.base }
  let chip ← card.read 0
  say s!"gpu-boot: card claimed, chip {hex ((chip >>> 20) &&& 0x1ff).toNat 3}"
  if (chip >>> 20) &&& 0x1ff != 0x180 then say "gpu-boot: not the chip this knows how to start"; return 1
  let at_ ← Hw.whereSecond
  let seat : Seat := {
    registers := at_[0]!, memory := at_[1]!, instance_ := at_[2]!,
    place := (at_[7]! <<< 8 ||| at_[8]! <<< 3 ||| at_[9]!).toUInt32,
    identity := ← Hw.config index 0 4, board := ← Hw.config index 0x2c 4,
    revision := (← Hw.config index 8 4) &&& 0xff }
  let secret ← Platform.random 32
  if secret.size != 32 then say "gpu-boot: no randomness for the sealing key"; return 1
  let sealKey := Uniml.Proof.SealKey.of secret
  say s!"gpu-boot: registers at {hex seat.registers.toNat 12}, memory at {hex seat.memory.toNat 12}, place {hex seat.place.toNat 4}, sealing key {hexOf sealKey.publicKey}"
  Net.serve 5005 service { card, seat, sealKey }
