#!/usr/bin/env python3
"""Strict pure-Python ELF64 .cubin -> Lean 4 Program extractor for Hopper sm_90a.

Usage:
    cubin-lean.py --namespace Uniml.Gpu.HopperSmokePrograms \
        --about "..." [--dyn-smem kernel=BYTES ...] [--group kernel=X[,Y[,Z]] ...] \
        path/to/kernels.cubin kernel1 kernel2 ... > Out.lean

Validates for every requested kernel:
  - .text.<name> exists and length is a multiple of 16 bytes (128-bit SASS instructions)
  - ZERO local memory (.nv.local.<name> absent or size 0)
  - ZERO stack/frame/CRS bytes in .nv.info.<name>
  - ZERO relocations (.rela.text.<name> / .rel.text.<name> absent or size 0)
  - Parameter bank offset from EIATTR_PARAM_CBANK (0x040a) and contiguous 8-byte pointer args
    from EIATTR_KPARAM_INFO (0x0417)
  - Only .nv.constant0.<name> (empty/params) and optional .nv.constant2.<name> allowed
  - Exact register count, barrier count, and static+dynamic shared memory bytes
"""
import argparse
import struct
import sys


# NVIDIA ELF attribute codes (.nv.info / .nv.info.<sym>)
EIFMT_NVAL = 0x01
EIFMT_BVAL = 0x02
EIFMT_HVAL = 0x03
EIFMT_SVAL = 0x04

EIATTR_MAX_THREADS = 0x05
EIATTR_PARAM_CBANK = 0x0a
EIATTR_FRAME_SIZE = 0x11
EIATTR_MIN_STACK_SIZE = 0x12
EIATTR_SAMPLING_RATE = 0x14
EIATTR_KPARAM_INFO = 0x17
EIATTR_CBANK_PARAM_SIZE = 0x19
EIATTR_MAXREG_COUNT = 0x1b
EIATTR_CRS_STACK_SIZE = 0x1e
EIATTR_SHARED_MEM_SIZE = 0x22
EIATTR_BARRIERS = 0x2b
EIATTR_REGCOUNT = 0x2f
EIATTR_NUM_BARRIERS = 0x4c
EIATTR_REQNTID = 0x10


def camel(name):
    first, *rest = name.split("_")
    return first + "".join(r[:1].upper() + r[1:] for r in rest)


def parse_elf64(data):
    if data[:4] != b"\x7fELF":
        raise ValueError("not an ELF file")
    ei_class, ei_data = data[4], data[5]
    if ei_class != 2 or ei_data != 1:
        raise ValueError(f"expected ELF64 little-endian, got class={ei_class} data={ei_data}")
    e_type, e_machine, e_version, e_entry, e_phoff, e_shoff, e_flags, e_ehsize, e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx = struct.unpack_from(
        "<HHIQQQIHHHHHH", data, 16
    )
    if e_machine != 190:  # EM_CUDA
        raise ValueError(f"expected EM_CUDA (190), got {e_machine}")
    sections = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = struct.unpack_from(
            "<IIQQQQIIQQ", data, off
        )
        sections.append({
            "idx": i,
            "name_off": sh_name,
            "type": sh_type,
            "flags": sh_flags,
            "addr": sh_addr,
            "offset": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "info": sh_info,
            "align": sh_addralign,
            "entsize": sh_entsize,
        })
    shstr_sec = sections[e_shstrndx]
    shstr = data[shstr_sec["offset"]:shstr_sec["offset"] + shstr_sec["size"]]

    def cstr(table, offset):
        end = table.index(b"\x00", offset)
        return table[offset:end].decode("utf-8", "replace")

    for s in sections:
        s["name"] = cstr(shstr, s["name_off"])
        if s["type"] == 8:  # SHT_NOBITS
            s["data"] = b""
        else:
            s["data"] = data[s["offset"]:s["offset"] + s["size"]]

    by_name = {s["name"]: s for s in sections}

    # Parse symbol table to map section index -> register count / info if needed
    syms = []
    sym_by_name = {}
    if ".symtab" in by_name and ".strtab" in by_name:
        symsec = by_name[".symtab"]
        strtab = by_name[".strtab"]["data"]
        entsize = symsec["entsize"] or 24
        for off in range(0, len(symsec["data"]), entsize):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", symsec["data"], off)
            sname = cstr(strtab, st_name)
            sym = {"name": sname, "info": st_info, "other": st_other, "shndx": st_shndx, "value": st_value, "size": st_size}
            syms.append(sym)
            if sname:
                sym_by_name[sname] = sym

    return {"flags": e_flags, "sections": sections, "by_name": by_name, "syms": syms, "sym_by_name": sym_by_name}


def parse_nv_info(raw):
    """Parse .nv.info or .nv.info.<kernel> into list of (fmt, attr, val_or_bytes)."""
    items = []
    pos = 0
    while pos < len(raw):
        if pos + 2 > len(raw):
            raise ValueError(f"truncated .nv.info at offset {pos}")
        fmt, attr = raw[pos], raw[pos + 1]
        pos += 2
        if fmt == EIFMT_NVAL:
            if pos + 2 > len(raw):
                raise ValueError(f"truncated NVAL at {pos}")
            pos += 2  # padding 2 bytes
            items.append((fmt, attr, None))
        elif fmt == EIFMT_BVAL:
            if pos + 2 > len(raw):
                raise ValueError(f"truncated BVAL at {pos}")
            val = raw[pos]
            pos += 2
            items.append((fmt, attr, val))
        elif fmt == EIFMT_HVAL:
            if pos + 2 > len(raw):
                raise ValueError(f"truncated HVAL at {pos}")
            (val,) = struct.unpack_from("<H", raw, pos)
            pos += 2
            items.append((fmt, attr, val))
        elif fmt == EIFMT_SVAL:
            if pos + 2 > len(raw):
                raise ValueError(f"truncated SVAL length at {pos}")
            (length,) = struct.unpack_from("<H", raw, pos)
            pos += 2
            if pos + length > len(raw):
                raise ValueError(f"truncated SVAL payload (len={length}) at {pos}")
            items.append((fmt, attr, raw[pos:pos + length]))
            pos += length
        else:
            raise ValueError(f"unknown .nv.info format {fmt:#x} attr {attr:#x} at offset {pos - 2}")
    return items


def extract_kernel(elf, name, dyn_smem, group_override):
    by_name = elf["by_name"]
    text_name = f".text.{name}"
    if text_name not in by_name:
        available = sorted(s["name"][6:] for s in elf["sections"] if s["name"].startswith(".text."))
        raise ValueError(f"kernel {name!r} not found (available: {available})")
    text = by_name[text_name]
    raw = text["data"]
    if len(raw) == 0 or len(raw) % 16 != 0:
        raise ValueError(f"{name}: .text size {len(raw)} must be non-zero multiple of 16 bytes")
    words = list(struct.unpack(f"<{len(raw) // 4}I", raw))

    # In CUDA 13 (ELF ABI=8), .text sh_info holds the symbol index, NOT regs << 24;
    # EIATTR_REGCOUNT in .nv.info and EIATTR_NUM_BARRIERS in .nv.info.<name> are authoritative.
    regs = 0
    barriers = (text["flags"] >> 20) & 0x7f
    if barriers == 0 and (text["info"] >> 24) != 0:
        regs = (text["info"] >> 24) & 0xff

    # Check relocations
    for rel_prefix in (".rela.text.", ".rel.text."):
        rsec = by_name.get(rel_prefix + name)
        if rsec and rsec["size"] != 0:
            raise ValueError(f"{name}: unexpected non-empty relocation section {rsec['name']} ({rsec['size']} bytes)")

    # Check zero local memory
    lsec = by_name.get(f".nv.local.{name}")
    if lsec and lsec["size"] != 0:
        raise ValueError(f"{name}: non-zero local memory {lsec['size']} bytes (spill disallowed)")

    # Shared memory (static from .nv.shared.<name>)
    ssec = by_name.get(f".nv.shared.{name}")
    static_smem = ssec["size"] if ssec else 0

    # Parse .nv.info (global) for per-symbol regcount/stack/frame/crs
    sym_idx = None
    for i, sym in enumerate(elf["syms"]):
        if sym["name"] == name:
            sym_idx = i
            break
    if sym_idx is None:
        raise ValueError(f"{name}: symbol not found in .symtab")

    global_nvinfo = by_name.get(".nv.info")
    if global_nvinfo:
        for fmt, attr, val in parse_nv_info(global_nvinfo["data"]):
            if fmt != EIFMT_SVAL or len(val) < 8:
                continue
            target_sym, arg = struct.unpack_from("<II", val, 0)
            if target_sym != sym_idx:
                continue
            if attr == EIATTR_REGCOUNT:
                if regs != 0 and regs != arg:
                    raise ValueError(f"{name}: regcount mismatch sh_info={regs} EIATTR_REGCOUNT={arg}")
                regs = arg
            elif attr == EIATTR_MIN_STACK_SIZE and arg != 0:
                raise ValueError(f"{name}: EIATTR_MIN_STACK_SIZE={arg} (spill disallowed)")
            elif attr == EIATTR_FRAME_SIZE and arg != 0:
                raise ValueError(f"{name}: EIATTR_FRAME_SIZE={arg} (spill disallowed)")
            elif attr == EIATTR_CRS_STACK_SIZE and arg != 0:
                raise ValueError(f"{name}: EIATTR_CRS_STACK_SIZE={arg} (spill disallowed)")
            elif attr == EIATTR_BARRIERS:
                if barriers != 0 and barriers != arg:
                    raise ValueError(f"{name}: barrier mismatch sh_flags={barriers} EIATTR_BARRIERS={arg}")
                barriers = arg

    # Parse .nv.info.<name>
    param_offset = None
    param_size = 0
    kparams = []
    reqntid = None
    info_sec = by_name.get(f".nv.info.{name}")
    if info_sec:
        for fmt, attr, val in parse_nv_info(info_sec["data"]):
            if attr == EIATTR_PARAM_CBANK and fmt == EIFMT_SVAL:
                if len(val) < 8:
                    raise ValueError(f"{name}: malformed EIATTR_PARAM_CBANK ({len(val)} bytes)")
                _cbank_sym, off_sz = struct.unpack_from("<II", val, 0)
                cbank_off = off_sz & 0xffff
                cbank_sz = (off_sz >> 16) & 0xffff
                param_offset = cbank_off
                param_size = cbank_sz
            elif attr == EIATTR_KPARAM_INFO and fmt == EIFMT_SVAL:
                if len(val) < 12:
                    raise ValueError(f"{name}: malformed EIATTR_KPARAM_INFO ({len(val)} bytes)")
                _idx, ordinal, offset, packed = struct.unpack_from("<IHHI", val, 0)
                size_bytes = (packed >> 18) & 0x3fff
                kparams.append((ordinal, offset, size_bytes, packed))
            elif attr == EIATTR_MAX_THREADS and fmt == EIFMT_SVAL and len(val) >= 12:
                reqntid = struct.unpack_from("<III", val, 0)
            elif attr == EIATTR_REQNTID and fmt == EIFMT_SVAL and len(val) >= 12:
                reqntid = struct.unpack_from("<III", val, 0)
            elif attr == EIATTR_NUM_BARRIERS and fmt == EIFMT_BVAL:
                barriers = val
            elif attr == EIATTR_MIN_STACK_SIZE and fmt == EIFMT_SVAL and len(val) >= 8:
                _, arg = struct.unpack_from("<II", val, 0)
                if arg != 0:
                    raise ValueError(f"{name}: per-kernel EIATTR_MIN_STACK_SIZE={arg}")
            elif attr == EIATTR_FRAME_SIZE and fmt == EIFMT_SVAL and len(val) >= 8:
                _, arg = struct.unpack_from("<II", val, 0)
                if arg != 0:
                    raise ValueError(f"{name}: per-kernel EIATTR_FRAME_SIZE={arg}")
            elif attr == EIATTR_CRS_STACK_SIZE and fmt == EIFMT_SVAL and len(val) >= 8:
                _, arg = struct.unpack_from("<II", val, 0)
                if arg != 0:
                    raise ValueError(f"{name}: per-kernel EIATTR_CRS_STACK_SIZE={arg}")
            elif attr == EIATTR_SHARED_MEM_SIZE and fmt == EIFMT_SVAL and len(val) >= 4:
                (sz,) = struct.unpack_from("<I", val, 0)
                if static_smem == 0:
                    static_smem = sz

    if param_offset is None:
        raise ValueError(f"{name}: missing EIATTR_PARAM_CBANK in .nv.info.{name}")
    if param_offset + param_size > 0x300:
        raise ValueError(f"{name}: c[0x0] param end {param_offset + param_size:#x} exceeds 0x300 slot cbuf")

    # Verify kparams are contiguous 8-byte arguments (pointers / uint64_t)
    kparams.sort(key=lambda x: x[0])
    for idx, (ordinal, offset, size_bytes, packed) in enumerate(kparams):
        if ordinal != idx:
            raise ValueError(f"{name}: non-sequential kparam ordinal {ordinal} at index {idx}")
        if offset != idx * 8 or size_bytes != 8:
            raise ValueError(
                f"{name}: kparam {idx} must be contiguous 8-byte uint64/ptr arg, got offset={offset} size={size_bytes} (packed={packed:#x})"
            )

    # Check constant banks
    const2_words = []
    suffix = f".{name}"
    for sec in elf["sections"]:
        sn = sec["name"]
        if sn.startswith(".nv.constant") and sn.endswith(suffix):
            bank_str = sn[len(".nv.constant"):-len(suffix)]
            if bank_str == "0":
                continue  # parameter constant bank c[0x0]
            if bank_str == "2":
                cdata = sec["data"]
                if len(cdata) % 4 != 0:
                    cdata = cdata + b"\x00" * (4 - (len(cdata) % 4))
                const2_words = list(struct.unpack(f"<{len(cdata) // 4}I", cdata)) if cdata else []
            elif sec["size"] != 0:
                raise ValueError(f"{name}: unsupported non-empty constant bank {sn} ({sec['size']} bytes)")

    # Warn/fail if global .nv.constant2 exists without per-kernel section
    for sec in elf["sections"]:
        sn = sec["name"]
        if sn == ".nv.constant2" and sec["size"] != 0:
            raise ValueError(f"{name}: unexpected module-global .nv.constant2 ({sec['size']} bytes)")
        if sn.startswith(".nv.constant") and "." not in sn[len(".nv.constant"):] and sn != ".nv.constant0" and sec["size"] != 0:
            raise ValueError(f"{name}: unexpected module-global constant bank {sn} ({sec['size']} bytes)")

    if group_override:
        gx, gy, gz = group_override
    elif reqntid:
        gx, gy, gz = reqntid
    else:
        raise ValueError(f"{name}: no __launch_bounds__/reqntid found; pass --group {name}=X[,Y[,Z]]")

    total_smem = static_smem + dyn_smem
    if total_smem > 228 * 1024:
        raise ValueError(f"{name}: shared memory {total_smem} exceeds H100 228 KiB limit")
    if regs == 0:
        raise ValueError(f"{name}: register count parsed as 0")
    if barriers > 16:
        raise ValueError(f"{name}: barrier count {barriers} exceeds 16")

    return {
        "name": name,
        "words": words,
        "registers": regs,
        "group": gx,
        "groupY": gy,
        "groupZ": gz,
        "barriers": barriers,
        "sharedBytes": total_smem,
        "staticSmem": static_smem,
        "dynSmem": dyn_smem,
        "paramOffset": param_offset,
        "nParams": len(kparams),
        "const2": const2_words,
    }


def main():
    ap = argparse.ArgumentParser(description="Extract Hopper sm_90a .cubin kernels into Lean Program definitions.")
    ap.add_argument("--namespace", default="Uniml.Gpu.HopperPrograms")
    ap.add_argument("--about", default="Compiled offline with CUDA nvcc -arch=sm_90a -cubin (zero runtime, zero spills).")
    ap.add_argument("--dyn-smem", action="append", default=[], help="kernel=BYTES dynamic shared memory")
    ap.add_argument("--group", action="append", default=[], help="kernel=X[,Y[,Z]] workgroup dimensions")
    ap.add_argument("cubin")
    ap.add_argument("kernels", nargs="+")
    args = ap.parse_args()

    dyn_map = {}
    for spec in args.dyn_smem:
        k, v = spec.split("=", 1)
        dyn_map[k] = int(v, 0)

    grp_map = {}
    for spec in args.group:
        k, v = spec.split("=", 1)
        parts = [int(x) for x in v.split(",")]
        while len(parts) < 3:
            parts.append(1)
        grp_map[k] = (parts[0], parts[1], parts[2])

    with open(args.cubin, "rb") as f:
        elf = parse_elf64(f.read())

    extracted = [
        extract_kernel(elf, k, dyn_map.get(k, 0), grp_map.get(k))
        for k in args.kernels
    ]

    # Print summary to stderr for verification
    for p in extracted:
        print(
            f"cubin-lean: {p['name']}: {len(p['words']) // 4} instr, regs={p['registers']}, "
            f"bar={p['barriers']}, smem={p['sharedBytes']} (static={p['staticSmem']} dyn={p['dynSmem']}), "
            f"group=({p['group']},{p['groupY']},{p['groupZ']}), paramOff={p['paramOffset']:#x}, "
            f"params={p['nParams']}, const2={len(p['const2']) * 4}B",
            file=sys.stderr,
        )

    out = []
    out.append("/-")
    out.append("Hopper sm_90a compute programs extracted from an offline ELF64 .cubin.")
    out.append("")
    out.append("Written by `trial/cubin-lean.py`. Not to be edited by hand.")
    out.append(args.about)
    out.append(f"ELF flags: {elf['flags']:#x}.")
    out.append("-/")
    out.append("import Uniml.Gpu.Program")
    out.append("")
    out.append(f"namespace {args.namespace}")
    out.append("")
    out.append("open Uniml.Gpu")
    out.append("")
    out.append("set_option maxRecDepth 32768")

    for p in extracted:
        lname = camel(p["name"])
        out.append("")
        out.append(f"/-- `{p['name']}`: {len(p['words']) // 4} SASS instructions, {p['registers']} regs, "
                   f"{p['barriers']} barriers, {p['sharedBytes']} B shared mem, "
                   f"{p['nParams']} uint64 params at `c[0][{p['paramOffset']:#x}]`. -/")
        out.append(f"def {lname} : Program where")
        out.append(f"  registers := {p['registers']}")
        out.append(f"  group := {p['group']}")
        if p["groupY"] != 1:
            out.append(f"  groupY := {p['groupY']}")
        if p["groupZ"] != 1:
            out.append(f"  groupZ := {p['groupZ']}")
        out.append(f"  barriers := {p['barriers']}")
        if p["sharedBytes"] != 0:
            out.append(f"  sharedBytes := {p['sharedBytes']}")
        out.append(f"  abi := .cuda {p['paramOffset']:#x}")
        if p["const2"]:
            out.append("  const2 := #[")
            for i in range(0, len(p["const2"]), 8):
                chunk = ", ".join(f"0x{w:08x}" for w in p["const2"][i:i + 8])
                comma = "," if i + 8 < len(p["const2"]) else ""
                out.append(f"    {chunk}{comma}")
            out.append("  ]")
        out.append("  words := #[")
        for i in range(0, len(p["words"]), 8):
            chunk = ", ".join(f"0x{w:08x}" for w in p["words"][i:i + 8])
            comma = "," if i + 8 < len(p["words"]) else ""
            out.append(f"    {chunk}{comma}")
        out.append("  ]")

    out.append("")
    out.append(f"end {args.namespace}")
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
