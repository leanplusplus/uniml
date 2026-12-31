import Init.System.Volatile

/-! # The machine, as far as Lean may touch it

Everything a driver does to hardware goes through the handful of functions here. Control-plane PCI
discovery, BAR claiming, and bounds-checked bulk DMA copies are implemented in C per platform
(`rt/bare/hw.c`, `boot/efi/hw.c`, `boot/hw.c`); hot data-plane volatile MMIO/ring loads, stores,
memory fences, and spin-wait hints lower directly to single instructions via `Init.System.Volatile`.

All logic about what the registers and the shared memory mean is in Lean (`Kernel/Virtq.lean`,
`Kernel/Virtio.lean`). -/

namespace Kernel.Hw

/-- A device's registers as the boot loader announced them: where they are and how many bytes. -/
structure Window where
  base : UInt64
  size : UInt64
  deriving Repr, Inhabited, BEq

/-- The register windows, as `base₀, size₀, base₁, size₁, …`. -/
@[extern "silo_hw_windows"]
opaque windowsRaw : BaseIO (Array UInt64)

def windows : BaseIO (Array Window) := do
  let raw ← windowsRaw
  return (Array.range (raw.size / 2)).map fun i => { base := raw[2 * i]!, size := raw[2 * i + 1]! }

/-- A 32-bit device register. Stops the machine if `address` is not inside an announced window. -/
@[extern "silo_hw_read32"]
opaque read32 (address : UInt64) : BaseIO UInt32

@[extern "silo_hw_write32"]
opaque write32 (address : UInt64) (value : UInt32) : BaseIO Unit

/-- `size` bytes of zeroed memory a device can be pointed at, page-aligned and never freed. Zero if the
arena has no room left. -/
@[extern "silo_hw_alloc"]
opaque alloc (size : USize) : BaseIO UInt64

/-- A copy of `size` bytes of device memory. Stops the machine if they are not all inside the arena. -/
@[extern "silo_hw_load"]
opaque load (address : UInt64) (size : USize) : BaseIO ByteArray

/-- Copies `bytes` into device memory. Stops the machine if they would not all land inside the arena. -/
@[extern "silo_hw_store"]
opaque store (address : UInt64) (bytes : @& ByteArray) : BaseIO Unit

/-! ## A PCI device, where the firmware offers them (the EFI target)

There a driver first looks through the PCI devices by their configuration, claims one, and after that the
windows are that device's six address ranges (window `i` at the made-up address `(i + 1) <<< 32`), and the
shared memory is an arena got when it was claimed. Registers come in three widths. -/

/-- How many PCI devices the firmware found. -/
@[extern "silo_hw_devices"]
opaque devices : BaseIO USize

/-- `width` bytes (1, 2 or 4) of device `index`'s configuration at `offset`; all ones if it will not say. -/
@[extern "silo_hw_config"]
opaque config (index : USize) (offset : UInt32) (width : UInt8) : BaseIO UInt32

/-- Takes device `index` from the firmware's drivers for this program alone, lets it use memory, and sets
aside the memory shared with it. Once, for one device. Whether it worked. -/
@[extern "silo_hw_claim"]
opaque claim (index : USize) : BaseIO Bool

/-- A device register of `width` bytes (1, 2 or 4). Stops the machine if it is not inside a window. -/
@[extern "silo_hw_read"]
opaque read (address : UInt64) (width : UInt8) : BaseIO UInt32

@[extern "silo_hw_write"]
opaque write (address : UInt64) (width : UInt8) (value : UInt32) : BaseIO Unit

/-- Writes a two-byte big-endian length `size` at `at_` in `bytes` and copies `size` bytes of device
memory into `bytes` from `at_ + 2` on, in place without allocating. Stops the machine if `bytes` has
another owner or is too short. -/
@[extern "silo_hw_load_frame"]
opaque loadFrame (address : UInt64) (bytes : @& ByteArray) (at_ size : USize) : BaseIO Unit

/-- `size` bytes of `bytes` from place `at_` on copied into device memory. -/
@[extern "silo_hw_store_from"]
opaque storeFrom (address : UInt64) (bytes : @& ByteArray) (at_ size : USize) : BaseIO Unit

/-- Two bytes of device memory at an even address, least significant first, read in one go via inline
`Volatile.load16`. -/
@[inline] def load16 (address : UInt64) : BaseIO UInt16 :=
  Volatile.load16 address

/-- Two bytes of device memory written in one go via inline `Volatile.store16`, followed by a full
`Volatile.fence` (`mfence`) so it is visible before any subsequent notification-suppression read. -/
@[inline] def store16 (address : UInt64) (value : UInt16) : BaseIO Unit := do
  Volatile.store16 address value
  Volatile.fence

/-- The boot loader's command line, as the bytes it gave. -/
@[extern "silo_hw_command_line"]
opaque commandLine : BaseIO ByteArray

/-- The machine's direct physical/virtual base address for a claimed PCI register `windowBase`,
resolved once at bring-up so hardware doorbells can be written directly via `Volatile.store32`.
Returns `0` if the firmware reported no direct address for the window. -/
@[extern "silo_hw_window_base"]
opaque windowBase (windowBase : UInt64) : BaseIO UInt64

/-- Four bytes of device memory at a 4-byte-aligned address, least significant first, read in one go
via inline `Volatile.load32`. -/
@[inline] def load32 (address : UInt64) : BaseIO UInt32 :=
  Volatile.load32 address

/-- Four bytes of device memory at a 4-byte-aligned address, least significant first, written in one go
via inline `Volatile.store32`. -/
@[inline] def store32 (address : UInt64) (value : UInt32) : BaseIO Unit :=
  Volatile.store32 address value

/-- The processor's count of time, in units of its own: for comparing how long things take with one
another. Nothing says how many make a second. -/
@[extern "silo_hw_ticks"]
opaque ticks : BaseIO UInt64

/-- A hint to the processor that this is a wait loop (`pause` / `yield`). -/
@[inline] def pause : BaseIO Unit :=
  Volatile.cpuPause

end Kernel.Hw
