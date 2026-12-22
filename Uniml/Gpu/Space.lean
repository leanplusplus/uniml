/-
An address space on the card: the tables that say which of the card's addresses lead to which
memory, kept in card memory and written by us.

A channel on the card runs in an address space. The firmware can keep the tables, but the open Linux
driver keeps its own and tells the firmware where they are, and so do we: then nothing is mapped
that this file did not map. The layout is the H100's (six levels, the Linux driver's
`vmmgh100.c`): one bit, then three levels of nine bits, a level of eight whose entries are two
words, and a last level of nine bits for pages of 4 KiB. Only 4 KiB pages are made here.
-/
import Uniml.Gpu.Rm

namespace Uniml.Gpu

/-- An address space: where its top table is in card memory. -/
structure Space where
  top : UInt64

namespace Space

/-- A table entry that leads to a table in card memory. -/
def toTable (table : UInt64) : UInt64 := table ||| 0x12

/-- The table an entry leads to, made and entered if the entry is empty. -/
def below (entry : UInt64) : Job UInt64 := do
  let now ← peek64 entry
  if now != 0 then return now &&& 0x000ffffffffff000
  let table ← grab 4096
  poke64 entry (toTable table)
  return table

/-- A new, empty address space. -/
def fresh : Job Space := do return { top := ← grab 4096 }

/-- The tables on the way to `address`, top first, made where missing: four that hold entries of one
word, and the one that holds entries of two. -/
def path (s : Space) (address : UInt64) : Job (Array UInt64) := do
  let second ← below (s.top + ((address >>> 56) &&& 1) * 8)
  let third ← below (second + ((address >>> 47) &&& 0x1ff) * 8)
  let fourth ← below (third + ((address >>> 38) &&& 0x1ff) * 8)
  let fifth ← below (fourth + ((address >>> 29) &&& 0x1ff) * 8)
  return #[s.top, second, third, fourth, fifth]

/-- The table of page entries that covers `address`, made if missing. The entry above it has two
halves, for large pages and for small; ours is the small. -/
def pages (s : Space) (address : UInt64) : Job UInt64 := do
  let fifth := (← s.path address)[4]!
  below (fifth + ((address >>> 21) &&& 0xff) * 16 + 8)

/-- Maps `bytes` at `address` to memory at `target`: card memory, or system memory the card reaches
through the host's translation. Whole pages. `privileged` is for what only the card's own engines may
touch (a channel's context). -/
def map (s : Space) (address target : UInt64) (bytes : Nat) (system : Bool := false)
    (privileged : Bool := false) (readOnly : Bool := false) : Job Unit := do
  if address &&& 0xfff != 0 || target &&& 0xfff != 0 then refuse "a mapping that does not start on a page"
  let access : UInt64 := 0x10 + (if system then 1 else 0) + (if privileged then 2 else 0) + (if readOnly then 4 else 0)
  let reached : UInt64 := if system then 4 else 0
  let kind : UInt64 := (1 : UInt64) ||| reached ||| (access <<< 3)
  let count := roundUp bytes 4096 / 4096
  let mut table : UInt64 := 0
  for i in [0:count] do
    let at_ := address + (i * 4096).toUInt64
    if i == 0 || (at_ >>> 12) &&& 0x1ff == 0 then table ← s.pages at_
    poke64 (table + ((at_ >>> 12) &&& 0x1ff) * 8) ((target + (i * 4096).toUInt64) ||| kind)

/-- Maps `bytes` at `address` to card memory at `target` in pages of 2 MiB: one entry where `map`
writes 512, and far fewer for the card to look up. Both must be multiples of 2 MiB, the stretch of
address space must have no small pages in it, and what is mapped is rounded up to whole pages, so the
card memory must be that long. -/
def mapLarge (s : Space) (address target : UInt64) (bytes : Nat) (readOnly : Bool := false) : Job Unit := do
  if address &&& 0x1fffff != 0 || target &&& 0x1fffff != 0 then refuse "a large mapping that does not start on a large page"
  let access : UInt64 := 0x10 + (if readOnly then 4 else 0)
  let kind : UInt64 := (1 : UInt64) ||| (access <<< 3)
  let count := roundUp bytes 0x200000 / 0x200000
  let mut table : UInt64 := 0
  for i in [0:count] do
    let at_ := address + (i * 0x200000).toUInt64
    if i == 0 || (at_ >>> 21) &&& 0xff == 0 then table := (← s.path at_)[4]!
    let entry := table + ((at_ >>> 21) &&& 0xff) * 16
    if (← peek64 (entry + 8)) != 0 then refuse "a large mapping over small pages"
    -- The first half of the entry is the large page; the second, a table of small ones, stays empty.
    poke64 entry ((target + (i * 0x200000).toUInt64) ||| kind)

/-- Has the card forget what it remembers of this space's tables. -/
def flush (s : Space) : Job Bool := do
  settle
  let card := (← get).card
  card.write 0x00b830a0 (s.top >>> 8).toUInt32
  card.write 0x00b830a4 0
  card.write 0x00b830b0 0x80000001
  waitFor 2000 do return (← card.read 0x00b830b0) &&& 0x80000000 == 0

end Space

end Uniml.Gpu
