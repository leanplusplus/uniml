/*
The machine, as far as Lean may touch it, on the EFI target: the C half of Kernel/Hw.lean here, as
rt/bare/hw.c is on the other.

What can be reached is one PCI device that Lean chose and claimed, through the firmware's PCI protocol:

  - its configuration space, and that of any other device before one is claimed, as numbers read out;
  - its registers, by window (one of its six address ranges) and offset, which the firmware checks against
    the range before it touches anything;
  - an arena of memory the device may be pointed at, got from the firmware when the device is claimed, in
    and out of which bytes are copied, every address checked against what has been handed out.

Nothing here decides anything about what it reads: which device to claim, what its capabilities mean, what
a register or a ring holds, is all Lean (Kernel/Net/VirtioNet.lean). Lean never gets a pointer.

In a trust domain the firmware turns each register access into a call to the host, and gives out for the
arena pages the host can see: what is put there is the host's to read and to change at any time, and what
is copied out of it is to be treated as the host's word.
*/
#include "efi.h"
#include "../boot.h"
#include "../../rt/rt.h"

// How much memory is set aside for sharing with the device, when one is claimed.
#ifndef BOOT_DEVICE_BYTES
#define BOOT_DEVICE_BYTES (8u << 20)
#endif

static const Guid pci_guid = {0x4cf5b200, 0x68b8, 0x4ca5, {0x9e,0xec,0xb2,0x3e,0x3f,0x50,0x02,0x9a}};

static Handle *found;
static size_t found_count;
static PciIo *device;
static uint64_t window_size[6];
static uint64_t window_start[6];
static uint8_t *arena;
static size_t arena_used;

static void find(void) {
    if (found) return;
    if (efi_system_table->boot->handles(2, &pci_guid, NULL, &found_count, &found) != 0) found_count = 0;
}

size_t silo_hw_devices(void) {
    find();
    return found_count;
}

static uint32_t width_code(uint8_t width) {
    if (width == 1) return 0;
    if (width == 2) return 1;
    if (width == 4) return 2;
    rt_stop("a driver asked for a register of a width that is not one, two or four bytes");
}

uint32_t silo_hw_config(size_t index, uint32_t offset, uint8_t width) {
    find();
    PciIo *pci = NULL;
    uint32_t value = 0;
    if (index >= found_count || offset > 4096 - width) rt_stop("a driver reached past the PCI devices there are");
    if (device && found[index] == NULL) pci = device;
    else if (efi_system_table->boot->open_protocol(found[index], &pci_guid, (void **)&pci, efi_image_handle, NULL, 2) != 0 || !pci)
        return 0xffffffff;
    if (pci->config_read(pci, width_code(width), offset, 1, &value) != 0) return 0xffffffff;
    return value;
}

// The firmware's description of one address range of a device, as ACPI lays it out.
typedef struct __attribute__((packed)) {
    uint8_t tag; uint16_t length; uint8_t kind, general, specific;
    uint64_t granularity, minimum, maximum, translation, size;
} Range;

uint8_t silo_hw_claim(size_t index) {
    find();
    BootServices *bs = efi_system_table->boot;
    if (device || index >= found_count) return 0;
    Handle handle = found[index];
    // The firmware's own drivers let go of it, and it is opened so that none can take it back.
    bs->disconnect(handle, NULL, NULL);
    PciIo *pci = NULL;
    if (bs->open_protocol(handle, &pci_guid, (void **)&pci, efi_image_handle, handle, 0x10 | 0x20) != 0 || !pci) return 0;
    // Its registers answer, and it may read and write the memory it is pointed at.
    if (pci->attributes(pci, 2, 0x0200 | 0x0400, NULL) != 0) return 0;
    for (uint8_t bar = 0; bar < 6; bar++) {
        Range *range = NULL;
        window_size[bar] = 0;
        window_start[bar] = 0;
        if (pci->bar_attributes(pci, bar, NULL, (void **)&range) != 0 || !range) continue;
        if (range->tag == 0x8a && range->kind == 0) { window_size[bar] = range->size; window_start[bar] = range->minimum; }
        bs->free_pool(range);
    }
    void *host = NULL;
    size_t bytes = BOOT_DEVICE_BYTES;
    uint64_t address = 0;
    void *mapping = NULL;
    if (pci->allocate_buffer(pci, 0, 4, BOOT_DEVICE_BYTES / 4096, &host, 0) != 0 || !host) return 0;
    // Mapped as memory both sides read and write. The address the device is to use must be the one it has
    // here: Lean is told one address, not two.
    if (pci->map(pci, 2, host, &bytes, &address, &mapping) != 0 || bytes != BOOT_DEVICE_BYTES ||
        address != (uint64_t)(uintptr_t)host) return 0;
    memset(host, 0, BOOT_DEVICE_BYTES);
    arena = host;
    arena_used = 0;
    device = pci;
    found[index] = NULL;
    return 1;
}

// Window `i` is given the made-up base (i + 1) << 32, so that an address says which window it is in.
lean_obj_res silo_hw_windows(void) {
    lean_object *r = lean_alloc_array(12, 12);
    for (size_t i = 0; i < 6; i++) {
        lean_array_cptr(r)[2 * i] = lean_box_uint64((uint64_t)(i + 1) << 32);
        lean_array_cptr(r)[2 * i + 1] = lean_box_uint64(device ? window_size[i] : 0);
    }
    return r;
}

static uint8_t window_of(uint64_t address, uint8_t width) {
    uint64_t bar = (address >> 32) - 1, offset = address & 0xffffffff;
    if (!device || bar >= 6 || (offset & (width - 1)) != 0 || window_size[bar] < width || offset > window_size[bar] - width)
        rt_stop("a driver reached for a register outside every window of its device");
    return (uint8_t)bar;
}

uint32_t silo_hw_read(uint64_t address, uint8_t width) {
    uint32_t code = width_code(width), value = 0;
    uint8_t bar = window_of(address, width);
    if (device->mem_read(device, code, bar, address & 0xffffffff, 1, &value) != 0)
        rt_stop("the firmware would not read a device register");
    return value;
}

lean_obj_res silo_hw_write(uint64_t address, uint8_t width, uint32_t value) {
    uint32_t code = width_code(width);
    uint8_t bar = window_of(address, width);
    if (device->mem_write(device, code, bar, address & 0xffffffff, 1, &value) != 0)
        rt_stop("the firmware would not write a device register");
    return lean_box(0);
}

uint32_t silo_hw_read32(uint64_t address) { return silo_hw_read(address, 4); }
lean_obj_res silo_hw_write32(uint64_t address, uint32_t value) { return silo_hw_write(address, 4, value); }

uint64_t silo_hw_alloc(size_t size) {
    size_t rounded = (size + 4095) & ~(size_t)4095;
    if (!arena || size == 0 || rounded < size || rounded > BOOT_DEVICE_BYTES - arena_used) return 0;
    uint8_t *block = arena + arena_used;
    arena_used += rounded;
    return (uint64_t)(uintptr_t)block;
}

// Only memory that has been handed out can be read or written, not the whole arena.
static uint8_t *device_memory(uint64_t address, size_t size);

// Where in this machine's memory a run of the arena is, for the one other piece of C that hands such
// memory to the host (the request for a quote, boot/efi/platform.c). Stops the machine like every
// other access if the run is not wholly inside the arena.
uint8_t *silo_hw_shared(uint64_t address, size_t size) { return device_memory(address, size); }

static uint8_t *device_memory(uint64_t address, size_t size) {
    uint64_t start = (uint64_t)(uintptr_t)arena;
    if (!arena || address < start || address - start > arena_used || size > arena_used - (address - start))
        rt_stop("a driver reached for memory outside what it shares with its device");
    return (uint8_t *)(uintptr_t)address;
}

// Bytes copied by the processor's own instruction for it, which on those that have trust domains is as
// fast as anything for a frame's worth and for a megabyte. The runtime's `memcpy` (rt/bare/libc.c) is a
// loop a byte at a time, which is right for what the runtime copies and a quarter of a card driver's
// time when every frame goes through it.
static void copy(void *to, void const *from, size_t count) {
    __asm__ volatile("rep movsb" : "+D"(to), "+S"(from), "+c"(count) : : "memory");
}

lean_obj_res silo_hw_load(uint64_t address, size_t size) {
    uint8_t const *from = device_memory(address, size);
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(bytes), from, size);
    return bytes;
}

lean_obj_res silo_hw_store(uint64_t address, b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes);
    memcpy(device_memory(address, size), lean_sarray_cptr(bytes), size);
    return lean_box(0);
}

// Writes a two-byte big-endian frame length at `at` and copies `size` bytes of device memory into
// `bytes` from `at + 2` on, in place without allocating. The array filled must have one owner.
lean_obj_res silo_hw_load_frame(uint64_t address, b_lean_obj_arg bytes, size_t at, size_t size) {
    uint8_t const *from = device_memory(address, size);
    if (!lean_is_exclusive(bytes)) rt_stop("a driver filled an array that something else also holds");
    if (at > lean_sarray_size(bytes) || size > lean_sarray_size(bytes) - at ||
        2 > lean_sarray_size(bytes) - at - size)
        rt_stop("a driver filled an array past its end");
    uint8_t *dst = lean_sarray_cptr(bytes) + at;
    dst[0] = (uint8_t)(size >> 8);
    dst[1] = (uint8_t)size;
    copy(dst + 2, from, size);
    return lean_box(0);
}

lean_obj_res silo_hw_store_from(uint64_t address, b_lean_obj_arg bytes, size_t at, size_t size) {
    if (at > lean_sarray_size(bytes) || size > lean_sarray_size(bytes) - at)
        rt_stop("a driver sent an array from past its end");
    copy(device_memory(address, size), lean_sarray_cptr(bytes) + at, size);
    return lean_box(0);
}

// The machine's direct base address for a claimed PCI register window, queried once at bring-up so
// hardware doorbells can be written inline via `Init.System.Volatile.store32`.
uint64_t silo_hw_window_base(uint64_t address) {
    uint8_t bar = window_of(address, 4);
    return window_start[bar] ? (window_start[bar] + (address & 0xffffffff)) : 0;
}

#ifndef LEAN_SILICON_NATIVE_SHIMS
lean_obj_res silo_hw_command_line(void) {
    return lean_alloc_sarray(1, 0, 0);
}

// The processor's own count of time, as it stands: for a program to see where its time goes. It is not
// a clock of anyone's (the firmware's time is `silo_efi_millis`), and in a trust domain the host cannot
// set it.
uint64_t silo_hw_ticks(void) {
    uint32_t low, high;
    __asm__ volatile("lfence; rdtsc" : "=a"(low), "=d"(high) :: "memory");
    return ((uint64_t)high << 32) | low;
}
#endif
