import Kernel.Hw

/-! # Read-only block device slots, beside the network card and GPU

`boot/hw.c` holds four claimed PCI devices: slot 0 is the network card (`Kernel.Hw.claim`), slot 1
is the GPU (`Kernel.Hw.claimSecond`), and slots 2 and 3 are read-only block devices (exposed here as
block slots `0` and `1`). Registers and DMA arenas use the same `Kernel.Hw` window and arena
primitives because every window base and arena range uniquely identifies its device slot. -/

namespace Uniml.HwBlock

open Kernel.Hw

/-- Takes unclaimed PCI device `index` as read-only block device slot `slot` (`0` or `1`, stored in
`devices[2 + slot]`), with `arenaBytes` of shared DMA memory (page-aligned, at most 32 MiB). -/
@[extern "silo_hw_claim_block"]
opaque claimBlock (slot : USize) (index : USize) (arenaBytes : USize) : BaseIO Bool

@[extern "silo_hw_windows_block"]
opaque windowsBlockRaw (slot : USize) : BaseIO (Array UInt64)

/-- The six register windows of block device `slot` (`0` or `1`). -/
def windowsBlock (slot : USize) : BaseIO (Array Window) := do
  let raw ← windowsBlockRaw slot
  return (Array.range (raw.size / 2)).map fun i => { base := raw[2 * i]!, size := raw[2 * i + 1]! }

/-- Reads `width` bytes (1, 2 or 4) from BAR `bar` at `offset` of unclaimed PCI device `index`,
returning `0xffffffff` on any error or bounds failure. -/
@[extern "silo_hw_peek_bar"]
opaque peekBar (index : USize) (bar : UInt8) (offset : UInt32) (width : UInt8) : BaseIO UInt32

/-- `size` bytes of zeroed, page-aligned DMA memory from block device `slot`'s arena; `0` if full. -/
@[extern "silo_hw_alloc_block"]
opaque allocBlock (slot : USize) (size : USize) : BaseIO UInt64

end Uniml.HwBlock
