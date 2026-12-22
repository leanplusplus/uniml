/*
The machine, as far as Lean may touch it, on the EFI target: the C half of the unikernel's Kernel/Hw.lean
and of Uniml/HwSecond.lean here.

This file takes the place of silo-os's boot/efi/hw.c in an image built here (scripts/build-efi). It is
that file, as it is at the commit of silo-os the lakefile names, with one thing added: a second claimed
device. Everything the first device had is as it was, down to the made-up window addresses, so the
unikernel's own drivers run on it unchanged. If silo-os takes the addition, this copy goes.

What can be reached is one PCI device that Lean chose and claimed, through the firmware's PCI protocol:

  - its configuration space, and that of any other device before one is claimed, as numbers read out;
  - its registers, by window (one of its six address ranges) and offset, which the firmware checks against
    the range before it touches anything;
  - an arena of memory the device may be pointed at, got from the firmware when the device is claimed, in
    and out of which bytes are copied, every address checked against what has been handed out.

And, for a program that drives a second card beside its network card (Uniml/HwSecond.lean), one more
device claimed the same way, with windows and an arena of its own, the arena as large as the program
asks for. This file lets bytes in and out of the two arenas only; what a card does with an address it is
given is the card's business and the host's, and in a trust domain neither can reach memory that was
not shared.

Nothing here decides anything about what it reads: which device to claim, what its capabilities mean, what
a register or a ring holds, is all Lean (Kernel/Net/VirtioNet.lean). Lean never gets a pointer.

In a trust domain the firmware turns each register access into a call to the host, and gives out for the
arena pages the host can see: what is put there is the host's to read and to change at any time, and what
is copied out of it is to be treated as the host's word.
*/
// The unikernel's headers: boot/efi/efi.h, boot/boot.h and rt/rt.h, found by scripts/build-efi.
#include "efi.h"
#include "boot.h"
#include "rt.h"

// How much memory is set aside for sharing with the device, when one is claimed.
#ifndef BOOT_DEVICE_BYTES
#define BOOT_DEVICE_BYTES (8u << 20)
#endif

static const Guid pci_guid = {0x4cf5b200, 0x68b8, 0x4ca5, {0x9e,0xec,0xb2,0x3e,0x3f,0x50,0x02,0x9a}};

// The most a second device's arena may be: a card's firmware image and its queues, with room over.
#ifndef BOOT_SECOND_DEVICE_BYTES
#define BOOT_SECOND_DEVICE_BYTES (1024u << 20)
#endif

// The most each read-only block device's arena may be: queue tables, request/status slots, and 16 MiB data.
#ifndef BOOT_BLOCK_DEVICE_BYTES
#define BOOT_BLOCK_DEVICE_BYTES (32u << 20)
#endif

// Claimed devices: slot 0 is the primary network card, slot 1 the GPU, slots 2 and 3 read-only block disks.
typedef struct {
    PciIo *pci;
    size_t index;
    uint64_t window_size[6];
    uint64_t window_start[6];
    uint8_t *arena;
    size_t arena_bytes;
    size_t arena_used;
} Device;

static Handle *found;
static size_t found_count;
static Device devices[4];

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
    if (found[index] == NULL) {
        // One that was claimed: asked through the claim, which is the only way left to it.
        for (size_t slot = 0; slot < 4; slot++)
            if (devices[slot].pci && devices[slot].index == index) pci = devices[slot].pci;
        if (!pci) return 0xffffffff;
    } else if (efi_system_table->boot->open_protocol(found[index], &pci_guid, (void **)&pci, efi_image_handle, NULL, 2) != 0 || !pci)
        return 0xffffffff;
    if (pci->config_read(pci, width_code(width), offset, 1, &value) != 0) return 0xffffffff;
    return value;
}

// The firmware's description of one address range of a device, as ACPI lays it out.
typedef struct __attribute__((packed)) {
    uint8_t tag; uint16_t length; uint8_t kind, general, specific;
    uint64_t granularity, minimum, maximum, translation, size;
} Range;

static uint8_t claim(size_t slot, size_t index, size_t arena_bytes) {
    find();
    if (slot >= 4) return 0;
    BootServices *bs = efi_system_table->boot;
    Device *device = &devices[slot];
    if (device->pci || index >= found_count || !found[index]) return 0;
    if (arena_bytes == 0 || (arena_bytes & 4095) != 0) return 0;
    Handle handle = found[index];
    // The firmware's own drivers let go of it, and it is opened so that none can take it back.
    bs->disconnect(handle, NULL, NULL);
    PciIo *pci = NULL;
    if (bs->open_protocol(handle, &pci_guid, (void **)&pci, efi_image_handle, handle, 0x10 | 0x20) != 0 || !pci) return 0;
    // Its registers answer, and it may read and write the memory it is pointed at.
    if (pci->attributes(pci, 2, 0x0200 | 0x0400, NULL) != 0) return 0;
    for (uint8_t bar = 0; bar < 6; bar++) {
        Range *range = NULL;
        device->window_size[bar] = 0;
        device->window_start[bar] = 0;
        if (pci->bar_attributes(pci, bar, NULL, (void **)&range) != 0 || !range) continue;
        if (range->tag == 0x8a && range->kind == 0) {
            device->window_size[bar] = range->size;
            device->window_start[bar] = range->minimum;
        }
        bs->free_pool(range);
    }
    void *host = NULL;
    size_t bytes = arena_bytes;
    uint64_t address = 0;
    void *mapping = NULL;
    if (pci->allocate_buffer(pci, 0, 4, arena_bytes / 4096, &host, 0) != 0 || !host) return 0;
    // Mapped as memory both sides read and write. The address the device is to use must be the one it has
    // here: Lean is told one address, not two.
    if (pci->map(pci, 2, host, &bytes, &address, &mapping) != 0 || bytes != arena_bytes ||
        address != (uint64_t)(uintptr_t)host) return 0;
    memset(host, 0, arena_bytes);
    device->arena = host;
    device->arena_bytes = arena_bytes;
    device->arena_used = 0;
    device->index = index;
    device->pci = pci;
    found[index] = NULL;
    return 1;
}

uint8_t silo_hw_claim(size_t index) { return claim(0, index, BOOT_DEVICE_BYTES); }

// A second device, beside the first, with `arena_bytes` of memory shared with it: a whole number of
// pages, and no more than this image was built to allow.
uint8_t silo_hw_claim_second(size_t index, size_t arena_bytes) {
    if (arena_bytes > BOOT_SECOND_DEVICE_BYTES) return 0;
    return claim(1, index, arena_bytes);
}

// A read-only block device in slot 0 or 1 (stored in devices[2] or devices[3]).
uint8_t silo_hw_claim_block(size_t slot, size_t index, size_t arena_bytes) {
    if (slot >= 2 || arena_bytes > BOOT_BLOCK_DEVICE_BYTES) return 0;
    return claim(2 + slot, index, arena_bytes);
}

// Reads `width` bytes (1, 2 or 4) from BAR `bar` at `offset` on an unclaimed PCI device, returning
// 0xffffffff on any error or bounds failure. Used to inspect virtio-blk capacity without claiming ESP.
uint32_t silo_hw_peek_bar(size_t index, uint8_t bar, uint32_t offset, uint8_t width) {
    find();
    uint32_t code = width_code(width), value = 0;
    if (index >= found_count || bar >= 6 || !found[index] || (offset & (width - 1)) != 0)
        return 0xffffffff;
    PciIo *pci = NULL;
    if (efi_system_table->boot->open_protocol(found[index], &pci_guid, (void **)&pci, efi_image_handle, NULL, 2) != 0 || !pci)
        return 0xffffffff;
    Range *range = NULL;
    if (pci->bar_attributes(pci, bar, NULL, (void **)&range) != 0 || !range) return 0xffffffff;
    int ok = (range->tag == 0x8a && range->kind == 0 && range->size >= width && offset <= range->size - width);
    efi_system_table->boot->free_pool(range);
    if (!ok) return 0xffffffff;
    uint16_t cmd = 0;
    if (pci->config_read(pci, 1, 0x04, 1, &cmd) != 0) return 0xffffffff;
    int turned_on = 0;
    if ((cmd & 0x02) == 0) {
        if (pci->attributes(pci, 2, 0x0200, NULL) != 0) return 0xffffffff;
        turned_on = 1;
    }
    Status st = pci->mem_read(pci, code, bar, offset, 1, &value);
    if (turned_on) pci->attributes(pci, 3, 0x0200, NULL);
    return st == 0 ? value : 0xffffffff;
}

// Window `i` of slot `s` (0..3) is given the made-up base (s * 8 + i + 1) << 32, so that an address
// says which device and which window it is in.
static lean_obj_res windows(size_t slot) {
    lean_object *r = lean_alloc_array(12, 12);
    for (size_t i = 0; i < 6; i++) {
        lean_array_cptr(r)[2 * i] = lean_box_uint64((uint64_t)(slot * 8 + i + 1) << 32);
        lean_array_cptr(r)[2 * i + 1] = lean_box_uint64(devices[slot].pci ? devices[slot].window_size[i] : 0);
    }
    return r;
}

lean_obj_res silo_hw_windows(void) { return windows(0); }
lean_obj_res silo_hw_windows_second(void) { return windows(1); }
lean_obj_res silo_hw_windows_block(size_t slot) {
    if (slot >= 2) return lean_alloc_array(0, 0);
    return windows(2 + slot);
}

// Where the second device really is, for a card whose firmware asks to be told: the addresses of its
// six windows in this machine's memory, then its segment, bus, device and function as the firmware
// gives them. Numbers only; nothing can be reached with them.
lean_obj_res silo_hw_where_second(void) {
    typedef Status (EFIAPI *Location)(PciIo *, size_t *, size_t *, size_t *, size_t *);
    Device *device = &devices[1];
    size_t place[4] = {0, 0, 0, 0};
    if (device->pci && ((Location)device->pci->get_location)(device->pci, &place[0], &place[1], &place[2], &place[3]) != 0)
        place[0] = place[1] = place[2] = place[3] = 0;
    lean_object *r = lean_alloc_array(10, 10);
    for (size_t i = 0; i < 6; i++)
        lean_array_cptr(r)[i] = lean_box_uint64(device->pci ? device->window_start[i] : 0);
    for (size_t i = 0; i < 4; i++) lean_array_cptr(r)[6 + i] = lean_box_uint64(place[i]);
    return r;
}

// Which device and which of its windows an address is in. Stops the machine if it is in none.
static Device *window_of(uint64_t address, uint8_t width, uint8_t *bar_out) {
    uint64_t number = (address >> 32) - 1, slot = number >> 3, bar = number & 7, offset = address & 0xffffffff;
    if ((address >> 32) == 0 || slot >= 4 || bar >= 6 || !devices[slot].pci || (offset & (width - 1)) != 0 ||
        devices[slot].window_size[bar] < width || offset > devices[slot].window_size[bar] - width)
        rt_stop("a driver reached for a register outside every window of its device");
    *bar_out = (uint8_t)bar;
    return &devices[slot];
}

uint32_t silo_hw_read(uint64_t address, uint8_t width) {
    uint32_t code = width_code(width), value = 0;
    uint8_t bar = 0;
    PciIo *pci = window_of(address, width, &bar)->pci;
    if (pci->mem_read(pci, code, bar, address & 0xffffffff, 1, &value) != 0)
        rt_stop("the firmware would not read a device register");
    return value;
}

lean_obj_res silo_hw_write(uint64_t address, uint8_t width, uint32_t value) {
    uint32_t code = width_code(width);
    uint8_t bar = 0;
    PciIo *pci = window_of(address, width, &bar)->pci;
    if (pci->mem_write(pci, code, bar, address & 0xffffffff, 1, &value) != 0)
        rt_stop("the firmware would not write a device register");
    return lean_box(0);
}

uint32_t silo_hw_read32(uint64_t address) { return silo_hw_read(address, 4); }
lean_obj_res silo_hw_write32(uint64_t address, uint32_t value) { return silo_hw_write(address, 4, value); }

static uint64_t alloc(Device *device, size_t size) {
    size_t rounded = (size + 4095) & ~(size_t)4095;
    if (!device->arena || size == 0 || rounded < size || rounded > device->arena_bytes - device->arena_used) return 0;
    uint8_t *block = device->arena + device->arena_used;
    device->arena_used += rounded;
    return (uint64_t)(uintptr_t)block;
}

uint64_t silo_hw_alloc(size_t size) { return alloc(&devices[0], size); }
uint64_t silo_hw_alloc_second(size_t size) { return alloc(&devices[1], size); }
uint64_t silo_hw_alloc_block(size_t slot, size_t size) {
    if (slot >= 2) return 0;
    return alloc(&devices[2 + slot], size);
}

// Only memory that has been handed out can be read or written, not the whole arena.
static uint8_t *device_memory(uint64_t address, size_t size);

// Where in this machine's memory a run of the arena is, for the one other piece of C that hands such
// memory to the host (the request for a quote, boot/efi/platform.c). Stops the machine like every
// other access if the run is not wholly inside the arena.
uint8_t *silo_hw_shared(uint64_t address, size_t size) { return device_memory(address, size); }

static uint8_t *device_memory(uint64_t address, size_t size) {
    for (size_t slot = 0; slot < 4; slot++) {
        uint64_t start = (uint64_t)(uintptr_t)devices[slot].arena;
        size_t used = devices[slot].arena_used;
        if (devices[slot].arena && address >= start && address - start <= used && size <= used - (address - start))
            return (uint8_t *)(uintptr_t)address;
    }
    rt_stop("a driver reached for memory outside what it shares with its device");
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

// The same into and out of a part of an array that is there already, so that a batch of frames costs no
// allocation. The array filled must have one owner: it is changed where it is.
lean_obj_res silo_hw_load_into(uint64_t address, lean_obj_arg bytes, size_t at, size_t size) {
    uint8_t const *from = device_memory(address, size);
    if (!lean_is_exclusive(bytes)) rt_stop("a driver filled an array that something else also holds");
    if (at > lean_sarray_size(bytes) || size > lean_sarray_size(bytes) - at)
        rt_stop("a driver filled an array past its end");
    copy(lean_sarray_cptr(bytes) + at, from, size);
    return bytes;
}

lean_obj_res silo_hw_store_from(uint64_t address, b_lean_obj_arg bytes, size_t at, size_t size) {
    if (at > lean_sarray_size(bytes) || size > lean_sarray_size(bytes) - at)
        rt_stop("a driver sent an array from past its end");
    copy(device_memory(address, size), lean_sarray_cptr(bytes) + at, size);
    return lean_box(0);
}

// Two bytes of device memory read, or written, in one go. A queue's position is such a pair, changed by
// the other side while this side looks: copied a byte at a time it can be read half old and half new,
// which is a position 256 away from either. (It was, until this was here: whole queues of frames were
// taken a second time, and sent a second time.) The address must be even.
static volatile uint16_t *pair_at(uint64_t address) {
    if (address & 1) rt_stop("a driver reached for two bytes of device memory at an odd address");
    return (volatile uint16_t *)device_memory(address, 2);
}

uint16_t silo_hw_load16(uint64_t address) {
    return *pair_at(address);
}

// The write is made to have happened before anything read after it: a driver writes how far it has got
// and then reads whether the other side is still looking, the other side does the same the other way
// round, and a processor that let the read go ahead of its own write would have each see the other's
// old word and both stop.
lean_obj_res silo_hw_store16(uint64_t address, uint16_t value) {
    *pair_at(address) = value;
    __sync_synchronize();
    return lean_box(0);
}

// A device register written by the processor's own store, and not by way of the firmware. In a trust
// domain the firmware does not touch a register itself: it asks the host to carry the access out. Some
// registers are the device's own all the way down and only answer to a store made on them (the
// doorbells of Google's network card, on the machines where the card is hardware): an operating system
// writes those directly, and so does this. The register must be in a window of the claimed device, like
// any other; where it is in the machine's addresses is the firmware's word.
lean_obj_res silo_hw_write_direct(uint64_t address, uint32_t value) {
    uint8_t bar = 0;
    Device *device = window_of(address, 4, &bar);
    if (!device->window_start[bar]) rt_stop("a driver wrote directly to a window the firmware gave no place for");
    *(volatile uint32_t *)(uintptr_t)(device->window_start[bar] + (address & 0xffffffff)) = value;
    return lean_box(0);
}

// In a trust domain a page is the domain's own or shared with the host, and the page tables say which.
// The firmware marks the arenas shared and leaves the windows as it found them, which here is the
// domain's own: a load or store the processor makes on a window is then refused by the host, since
// there is no memory of the domain's behind it. This marks a stretch of a window shared, a page at a
// time, in the firmware's own tables, which we run on. It learns which bit says "shared" from the page
// of an arena, where the firmware has set it. The tables may hold the stretch in pages of 2 MiB or
// 1 GiB; those are broken into smaller ones first, using a few tables of our own.
static uint64_t spare_tables[4][512] __attribute__((aligned(4096)));
static size_t spare_tables_used;

static uint64_t control_register(int which) {
    uint64_t value = 0;
    if (which == 0) __asm__ volatile("mov %%cr0, %0" : "=r"(value));
    else if (which == 3) __asm__ volatile("mov %%cr3, %0" : "=r"(value));
    else __asm__ volatile("mov %%cr4, %0" : "=r"(value));
    return value;
}

// The entry that maps `address`. With `split`, an entry for a large page is first replaced by a table
// of smaller ones that map the same memory the same way, down to pages of 4 KiB.
static uint64_t *page_entry(uint64_t address, int split) {
    const uint64_t where = 0x000ffffffffff000ull;
    uint64_t *table = (uint64_t *)(uintptr_t)(control_register(3) & where);
    for (int shift = 39;; shift -= 9) {
        uint64_t *entry = &table[(address >> shift) & 511];
        if (!(*entry & 1)) return NULL;
        if (shift == 12) return entry;
        if (!(*entry & 0x80)) {
            table = (uint64_t *)(uintptr_t)(*entry & where);
            continue;
        }
        if (!split) return entry;
        if (shift == 39 || spare_tables_used == 4) return NULL;
        uint64_t *lower = spare_tables[spare_tables_used++];
        uint64_t whole = *entry, step = 1ull << (shift - 9);
        if (shift == 21) {
            // In an entry for 4 KiB the bit that marks a large page means something else, and the bit
            // that says how the page is cached sits where that one was.
            uint64_t cached = (whole >> 12) & 1;
            whole = (whole & ~((1ull << 12) | 0x80ull)) | (cached << 7);
        }
        for (size_t i = 0; i < 512; i++) lower[i] = whole + i * step;
        *entry = (uint64_t)(uintptr_t)lower | 0x23 | (whole & 4);
        table = lower;
    }
}

uint8_t silo_hw_open_direct(uint64_t address, size_t size) {
    uint8_t bar = 0;
    Device *device = window_of(address, 4, &bar);
    uint64_t offset = address & 0xffffffff;
    if (!device->window_start[bar] || !device->arena || size == 0 || (size & 4095) || (offset & 4095) ||
        size > device->window_size[bar] - offset) return 0;
    if (control_register(4) & (1ull << 12)) return 0;  // five levels of tables: not what this walks
    uint64_t *known = page_entry((uint64_t)(uintptr_t)device->arena, 0);
    if (!known) return 0;
    uint64_t shared = *known & ((1ull << 51) | (1ull << 47));
    if (shared != (1ull << 51) && shared != (1ull << 47)) return 0;
    // The firmware may have its tables closed to writing.
    uint64_t was = control_register(0);
    __asm__ volatile("mov %0, %%cr0" : : "r"(was & ~(1ull << 16)));
    uint8_t done = 1;
    for (uint64_t page = device->window_start[bar] + offset, end = page + size; page < end; page += 4096) {
        uint64_t *entry = page_entry(page, 1);
        if (!entry) { done = 0; break; }
        *entry |= shared;
        __asm__ volatile("invlpg (%0)" : : "r"((void *)(uintptr_t)page) : "memory");
    }
    __asm__ volatile("mov %0, %%cr0" : : "r"(was));
    return done;
}

// And read the same way. The graphics card shows its own memory through a megabyte of its registers,
// four bytes at a time; asked of the host one by one that is microseconds each, and there are millions.
uint32_t silo_hw_read_direct(uint64_t address) {
    uint8_t bar = 0;
    Device *device = window_of(address, 4, &bar);
    if (!device->window_start[bar]) rt_stop("a driver read directly from a window the firmware gave no place for");
    return *(volatile uint32_t *)(uintptr_t)(device->window_start[bar] + (address & 0xffffffff));
}

// Four bytes of device memory read in one go, at an address that is a multiple of four: a count the
// other side keeps adding to, which read a byte at a time could come out part old and part new.
uint32_t silo_hw_load32(uint64_t address) {
    if (address & 3) rt_stop("a driver reached for four bytes of device memory at an address not a multiple of four");
    return *(volatile uint32_t *)device_memory(address, 4);
}

// Four bytes of device memory written in one go, at an address that is a multiple of four: a length in
// a queue's table, say, which the other side must not see half written.
lean_obj_res silo_hw_store32(uint64_t address, uint32_t value) {
    if (address & 3) rt_stop("a driver reached for four bytes of device memory at an address not a multiple of four");
    *(volatile uint32_t *)device_memory(address, 4) = value;
    return lean_box(0);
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

lean_obj_res silo_hw_pause(void) {
    __asm__ volatile("pause");
    return lean_box(0);
}
#endif
