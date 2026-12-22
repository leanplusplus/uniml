/-
A job on the card's compute engine: a program, how many groups of threads to run it in, and the
tables it reads its arguments from.

The card is handed a 384-byte description of the job and told to schedule it. The layout of the
description is the H100's (version 4), with the fields verified against Mesa's `clcbc0qmd.h` and
`qmd.rs`. The program reaches its arguments through numbered constant-buffer banks:
- NAK ABI: bank 0 holds zeroed launch-wide numbers and bank 1 holds 16-byte `(addr, size)` entries.
- CUDA `sm_90a` ABI: bank 0 holds `blockDim`/`gridDim` and contiguous 64-bit pointer args at
  `paramOffset`, and optional bank 2 holds compiler-emitted `.nv.constant2` constants.
-/
import Uniml.Gpu.Channel
import Uniml.Gpu.Program

namespace Uniml.Gpu

open Kernel

/-- Sets bits `low` to `high` of a block, counted from the low bit of its first byte. -/
def setBits (b : ByteArray) (low high : Nat) (value : UInt64) : ByteArray := Id.run do
  let mut b := b
  for i in [0:high - low + 1] do
    let at_ := low + i
    let bit : UInt8 := (1 : UInt8) <<< (at_ % 8).toUInt8
    let old := get8 b (at_ / 8)
    b := set8 b (at_ / 8) (if (value >>> i.toUInt64) &&& 1 == 1 then old ||| bit else old &&& ~~~bit)
  return b

/-- Valid H100 (SM90) shared-memory carveouts in KiB (`nouveau_device.c:218`). -/
def sm90SmemCarveoutsKb : Array Nat := #[0, 8, 16, 32, 64, 100, 132, 164, 196, 228]

/-- Hardware encoding for `SM_CONFIG_SHARED_MEM_SIZE` (`qmd.rs:552`). -/
def sm90SmemToHw (kb : Nat) : UInt64 := (kb / 4 + 1).toUInt64

/-- Smallest carveout (in KiB) that fits `needBytes`. -/
def pickSmemCarveoutKb (needBytes : Nat) : Nat := Id.run do
  for kb in sm90SmemCarveoutsKb do
    if kb * 1024 ≥ needBytes then return kb
  return 228

/-- The description of one job: the program at `code`, run in `(groups, gridY, gridZ)` groups of
threads, with the constant-buffer banks `(bankIdx, addr, bytes)` given. Addresses are in the
channel's address space; a table's address is a multiple of 64. -/
def describe (p : Program) (code : UInt64) (groups : Nat) (tables : Array (Nat × UInt64 × Nat))
    (gridY : Nat := 1) (gridZ : Nat := 1) : ByteArray := Id.run do
  let mut q := zeros 384
  q := setBits q 23 25 2                      -- QMD_TYPE = GRID_CTA
  q := setBits q 568 568 1                    -- API_VISIBLE_CALL_LIMIT = NO_CHECK
  q := setBits q 580 583 4                    -- QMD_MAJOR_VERSION = 4
  let smemBytes := roundUp p.sharedBytes 0x100
  if smemBytes == 0 then
    q := setBits q 608 613 1                  -- MIN/MAX/TARGET SM_CONFIG_SHARED_MEM_SIZE (0 KB / 228 KB / 0 KB)
    q := setBits q 614 619 0x3a
    q := setBits q 620 625 1
  else
    let capped := min smemBytes (228 * 1024)
    let minKb := pickSmemCarveoutKb capped
    let targetWgs := max 1 (min 2 ((228 * 1024) / capped))
    let targetKb := pickSmemCarveoutKb (min (228 * 1024) (capped * targetWgs))
    q := setBits q 584 601 capped.toUInt64    -- SHARED_MEMORY_SIZE (bits 601:584)
    q := setBits q 608 613 (sm90SmemToHw minKb)
    q := setBits q 614 619 0x3a               -- 228 KB max carveout
    q := setBits q 620 625 (sm90SmemToHw targetKb)
  q := setBits q 1024 1055 groups.toUInt64    -- GRID_WIDTH, HEIGHT, DEPTH
  q := setBits q 1056 1071 gridY.toUInt64
  q := setBits q 1088 1103 gridZ.toUInt64
  q := setBits q 1152 1167 p.group.toUInt64   -- CTA_THREAD_DIMENSION0/1/2
  q := setBits q 1168 1183 p.groupY.toUInt64
  q := setBits q 1184 1199 p.groupZ.toUInt64
  q := setBits q 1200 1208 p.registers.toUInt64
  q := setBits q 1211 1215 p.barriers.toUInt64
  q := setBits q 1216 1247 (code &&& 0xffffffff)
  q := setBits q 1248 1272 (code >>> 32)
  for (bank, at_, bytes) in tables do
    q := setBits q (416 + 4 * bank) (416 + 4 * bank) 1
    q := setBits q (1536 + 64 * bank) (1567 + 64 * bank) ((at_ >>> 6) &&& 0xffffffff)
    q := setBits q (1568 + 64 * bank) (1586 + 64 * bank) (at_ >>> 38)
    q := setBits q (1587 + 64 * bank) (1599 + 64 * bank) (roundUp bytes 64 / 16).toUInt64
  return q

/-- A command with its one small value in the same word. -/
def command (slot method value : UInt32) : UInt32 :=
  (0x80000000 : UInt32) ||| (value <<< 16) ||| (slot <<< 13) ||| (method >>> 2)

/-- The slot the compute engine is bound at. -/
def computeSlot : UInt32 := 1

/-- The commands that bind the compute engine on a channel and tell it where in the address space it
may keep threads' own memory. Those two stretches must be left free of anything else: 16 MiB below
4 GiB, and from 4 GiB up. Once for a channel, after the engine's object is made. -/
def computeReady : Array UInt32 :=
  #[commands computeSlot 0x0000 1, 0xcbc0,
    commands computeSlot 0x02a0 2, 1, 0,
    commands computeSlot 0x07b0 2, 0, 0xff000000]

/-- The command that has the engine forget what it remembers of memory: the tables of constants, and
what its threads have read. It keeps both by address. Without this a job reads, here and there,
what was at an address before the guest or an earlier job changed it. Mesa's driver sends the same
at every barrier between two jobs. -/
def computeForget : Array UInt32 := #[commands computeSlot 0x1698 1, 0x1010]

/-- The command that has the engine forget what its threads have read from memory, keeping its
constant-buffer cache: for a fixed sequence of jobs whose array tables do not change. -/
def computeForgetGlobal : Array UInt32 := #[commands computeSlot 0x1698 1, 0x0010]

/-- The commands that launch the job described at `description`, a multiple of 256, after having the
engine forget what it remembers. -/
def computeLaunch (description : UInt64) : Array UInt32 :=
  computeForget ++
  #[command computeSlot 0x0298 0,
    commands computeSlot 0x02b4 1, (description >>> 8).toUInt32,
    command computeSlot 0x02c0 3]

/-- As `computeLaunch`, keeping the constant-buffer cache. -/
def computeLaunchFast (description : UInt64) : Array UInt32 :=
  computeForgetGlobal ++
  #[command computeSlot 0x0298 0,
    commands computeSlot 0x02b4 1, (description >>> 8).toUInt32,
    command computeSlot 0x02c0 3]

/-- How many words `computeLaunch` is. -/
def computeLaunchWords : Nat := 6

end Uniml.Gpu
