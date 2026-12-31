#!/usr/bin/env python3
"""Audits emitted C IR under `.lake/build/ir/` for Lean++ v4.38.0-lnpp.4 zero-copy,
scalar-unboxing, and loop-scalarization invariants across `uniml`.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
IR = ROOT / ".lake" / "build" / "ir"

FUNC_DEF_RE = re.compile(
    r"^(?:LEAN_SECRET_FN_ATTR\s+)?(?:LEAN_SECRET_NO_SSP_ATTR\s+)?(?:LEAN_EXPORT|static)\s+[^\n;({]+?\b([A-Za-z0-9_]+)\s*\([^;]*?\)\s*\{",
    re.MULTILINE,
)

HEAP_BOX_RE = r"\blean_box_(?:uint|usize|float)[A-Za-z0-9_]*\b"


def parse_functions(c_text: str) -> dict[str, str]:
    funcs: dict[str, str] = {}
    for m in FUNC_DEF_RE.finditer(c_text):
        name = m.group(1)
        start = m.end() - 1
        depth = 0
        i = start
        n = len(c_text)
        while i < n:
            ch = c_text[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    funcs[name] = c_text[m.start() : i + 1]
                    break
            i += 1
    return funcs


def check_no_pattern(errors: list[str], label: str, body: str, pattern: str) -> None:
    hits = re.findall(pattern, body)
    if hits:
        errors.append(f"{label}: forbidden `{pattern}` ({len(hits)} hit(s))")


def check_has_pattern(errors: list[str], label: str, body: str, pattern: str) -> None:
    if not re.search(pattern, body):
        errors.append(f"{label}: missing expected `{pattern}`")


def main() -> int:
    errors: list[str] = []

    # 1. Kernel/Hw.c & Uniml/Gpu/{Rm,Channel}.c: inline Volatile MMIO + zero retired C shims
    for rel in ("Kernel/Hw.c", "Uniml/Gpu/Rm.c", "Uniml/Gpu/Channel.c"):
        p = IR / rel
        if not p.is_file():
            errors.append(f"missing IR file: {p}")
            continue
        txt = p.read_text(encoding="utf-8")
        for retired in (
            "silo_hw_load16",
            "silo_hw_store16",
            "silo_hw_load32",
            "silo_hw_store32",
            "silo_hw_read_direct",
            "silo_hw_write_direct",
            "silo_hw_pause",
            "silo_hw_load_into",
        ):
            check_no_pattern(errors, rel, txt, rf"\b{retired}\b")

    hw_txt = (IR / "Kernel/Hw.c").read_text(encoding="utf-8")
    check_has_pattern(errors, "Kernel/Hw.c", hw_txt, r"volatile\s+uint32_t")
    rm_txt = (IR / "Uniml/Gpu/Rm.c").read_text(encoding="utf-8")
    check_has_pattern(errors, "Uniml/Gpu/Rm.c", rm_txt, r"volatile\s+uint32_t")

    # 2. Tls/ChaCha20.c: 16xUInt32 Keystream unboxing + 0 lean_alloc_ctor on all active functions
    chacha_txt = (IR / "Tls/ChaCha20.c").read_text(encoding="utf-8")
    check_has_pattern(
        errors,
        "Tls/ChaCha20.c",
        chacha_txt,
        r"_lean_ur_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32_u32\s+lp_uniml_Tls_ChaCha20_block___unbox",
    )
    chacha_funcs = parse_functions(chacha_txt)
    for fn_name, body in chacha_funcs.items():
        if fn_name in ("lp_uniml_Tls_ChaCha20_block",) or fn_name.endswith("___boxed"):
            continue
        check_no_pattern(errors, f"Tls/ChaCha20.c:{fn_name}", body, r"\blean_alloc_ctor\b")

    # 3. Runtime/Utf8.c: Option UInt32 & UInt32 x UInt8 unboxed + 0 lean_alloc_ctor in C exports
    utf8_txt = (IR / "Runtime/Utf8.c").read_text(encoding="utf-8")
    utf8_funcs = parse_functions(utf8_txt)
    for exact in (
        "lp_uniml_Runtime_Utf8_read___unbox",
        "lp_uniml_Runtime_Utf8_write___unbox",
        "rt_utf8_read",
        "rt_utf8_write",
    ):
        if exact not in utf8_funcs:
            errors.append(f"Runtime/Utf8.c: missing `{exact}`")
        else:
            check_no_pattern(errors, f"Runtime/Utf8.c:{exact}", utf8_funcs[exact], r"\blean_alloc_ctor\b")
            check_no_pattern(errors, f"Runtime/Utf8.c:{exact}", utf8_funcs[exact], HEAP_BOX_RE)

    # 4. Tls/Wire.c: zero-copy ByteSpan Cursor unboxed + 0 extract/copy_slice + 0 alloc_ctor
    wire_txt = (IR / "Tls/Wire.c").read_text(encoding="utf-8")
    wire_funcs = parse_functions(wire_txt)
    for exact in (
        "lp_uniml_Tls_Cursor_of___unbox",
        "lp_uniml_Tls_Cursor_done",
        "lp_uniml_Tls_Cursor_take___unbox",
        "lp_uniml_Tls_Cursor_number___unbox",
        "lp_uniml_Tls_Cursor_framed___unbox",
    ):
        if exact not in wire_funcs:
            errors.append(f"Tls/Wire.c: missing `{exact}`")
        else:
            check_no_pattern(errors, f"Tls/Wire.c:{exact}", wire_funcs[exact], r"\blean_alloc_ctor\b")
            check_no_pattern(errors, f"Tls/Wire.c:{exact}", wire_funcs[exact], HEAP_BOX_RE)
            check_no_pattern(errors, f"Tls/Wire.c:{exact}", wire_funcs[exact], r"\blean_byte_array_copy_slice\b")

    # 5. Kernel/Net/Flat.c: Option USize & Rtt unboxed
    flat_txt = (IR / "Kernel/Net/Flat.c").read_text(encoding="utf-8")
    flat_funcs = parse_functions(flat_txt)
    for exact in ("lp_uniml_Kernel_Net_Flat_find___unbox", "lp_uniml_Kernel_Net_Flat_measure___unbox"):
        if exact not in flat_funcs:
            errors.append(f"Kernel/Net/Flat.c: missing `{exact}`")
        else:
            check_no_pattern(errors, f"Kernel/Net/Flat.c:{exact}", flat_funcs[exact], r"\blean_alloc_ctor\b")
            check_no_pattern(errors, f"Kernel/Net/Flat.c:{exact}", flat_funcs[exact], HEAP_BOX_RE)

    # 6. Kernel/Net/VirtioNet.c & Kernel/Net/Gvnic.c: 0 alloc_ctor & 0 heap box in all scalarized hot loops
    for rel, required_zero_alloc in (
        (
            "Kernel/Net/VirtioNet.c",
            [
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_VirtioNet_receive_spec__0___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_VirtioNet_await_spec__0___scalar___redArg___unbox",
                "lp_uniml_Kernel_Net_VirtioNet_await___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_VirtioNet_giveEach_spec__0___scalar___redArg___unbox",
            ],
        ),
        (
            "Kernel/Net/Gvnic.c",
            [
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_takeEach_spec__0___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_takeNewer_spec__0___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_doneEach_spec__0___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_awaitNewer_spec__1___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_giveNewer_spec__1___scalar___redArg___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_await_spec__0___scalar___redArg___unbox",
                "lp_uniml_Kernel_Net_Gvnic_await___unbox",
                "lp_uniml___private_Init_While_0__repeatM_erased___at___00Kernel_Net_Gvnic_giveEach_spec__0___scalar___redArg___unbox",
            ],
        ),
    ):
        txt = (IR / rel).read_text(encoding="utf-8")
        check_no_pattern(errors, rel, txt, r"\bsilo_hw_load_into\b")
        funcs = parse_functions(txt)
        for exact in required_zero_alloc:
            if exact not in funcs:
                errors.append(f"{rel}: missing `{exact}`")
            else:
                check_no_pattern(errors, f"{rel}:{exact}", funcs[exact], r"\blean_alloc_ctor\b")
                check_no_pattern(errors, f"{rel}:{exact}", funcs[exact], HEAP_BOX_RE)

    if errors:
        sys.stderr.write("check-zerocopy-ir FAILED:\n")
        for err in errors:
            sys.stderr.write(f"  - {err}\n")
        return 1

    print(
        "check-zerocopy-ir: PASSED (inline Volatile MMIO, 16xUInt32 ChaCha20, "
        "ByteSpan Tls.Wire, unboxed Utf8/Flat/Net, and 0-alloc scalarized VirtioNet/Gvnic loops)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
