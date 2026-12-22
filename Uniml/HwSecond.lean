import Kernel.Hw

/-! # A second device, beside the first

The unikernel (silo-os) lets a program claim one PCI device, with `Kernel.Hw.claim`. A program here
drives a graphics card beside its network card, so it claims one more. The second device has its own six
windows, at made-up addresses that do not meet the first device's (window `i` at `(i + 9) <<< 32`), and
its own arena of shared memory, as large as the program asks for when it claims. Registers and shared
memory are then read and written with the unikernel's own functions (`Kernel.Hw.read`, `load`, `store`
and the rest): an address says which device it belongs to.

The C half is `boot/hw.c` here, which an image built here carries in place of the unikernel's. -/

namespace Kernel.Hw

/-- Takes device `index` from the firmware's drivers as the second device, lets it use memory, and sets
aside `arenaBytes` of memory shared with it (a whole number of 4096-byte pages). Once. Whether it
worked. -/
@[extern "silo_hw_claim_second"]
opaque claimSecond (index : USize) (arenaBytes : USize) : BaseIO Bool

@[extern "silo_hw_windows_second"]
opaque windowsSecondRaw : BaseIO (Array UInt64)

/-- The second device's six windows. -/
def windowsSecond : BaseIO (Array Window) := do
  let raw ← windowsSecondRaw
  return (Array.range (raw.size / 2)).map fun i => { base := raw[2 * i]!, size := raw[2 * i + 1]! }

/-- Where the second device really is, for a card whose firmware asks to be told: the addresses of its
six windows in the machine's memory, then its segment, bus, device and function. All zero before it
is claimed. -/
@[extern "silo_hw_where_second"]
opaque whereSecond : BaseIO (Array UInt64)

/-- Has the processor's own loads and stores reach `size` bytes of a window from `address`: whole
pages. In a trust domain the firmware leaves a window marked as the domain's own memory, which it is
not, and `readDirect` and `writeDirect` on it stop the machine until this has marked it shared. False
if it could not be done; nothing is then changed that matters. -/
@[extern "silo_hw_open_direct"]
opaque openDirect (address : UInt64) (size : USize) : BaseIO Bool

/-- A 32-bit device register read by the processor's own load and not by way of the firmware: the
other half of `writeDirect`. For registers that are the device's own hardware. Stops the machine if
`address` is not inside a window. -/
@[extern "silo_hw_read_direct"]
opaque readDirect (address : UInt64) : BaseIO UInt32

/-- `size` bytes of zeroed memory the second device can be pointed at, page-aligned and never freed.
Zero if its arena has no room left. -/
@[extern "silo_hw_alloc_second"]
opaque allocSecond (size : USize) : BaseIO UInt64

end Kernel.Hw
