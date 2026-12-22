#!/usr/bin/env python3
"""Decodes a Hopper job description (QMD version 4.0) from a trace into named fields.

    qmd_decode.py clcbc0qmd.h trace.log [which]

Takes the 96-word inline uploads in trace.log (the lines "\t\t\tN: dec | 0xhex" under a LOAD_INLINE_DATA
of size 96) and prints the fields that are not zero, using the bit positions in Mesa's clcbc0qmd.h.
`which` picks one upload by number, counting from 0; without it, all are printed.
"""
import re, sys

def fields(header):
    out = []
    for line in open(header):
        m = re.match(r'#define NVCBC0_QMDV04_00_(\w+)\s+MW\((\d+):(\d+)\)', line)
        if m:
            out.append((m.group(1), int(m.group(2)), int(m.group(3))))
            continue
        m = re.match(r'#define NVCBC0_QMDV04_00_(\w+)\(i\)\s+MW\(\((\d+)\+\(i\)\*(\d+)\):\((\d+)\+\(i\)\*(\d+)\)\)', line)
        if m:
            name, hi, step, lo, step2 = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5))
            for i in range(8):
                out.append((f"{name}({i})", hi + i * step, lo + i * step2))
    return out

def uploads(trace, size=96):
    found, cur, want = [], None, 0
    for line in open(trace, errors="replace"):
        if "LOAD_INLINE_DATA" in line and f"size={size} " in line:
            cur, want = [], size
            continue
        if cur is not None:
            m = re.match(r'\s+(\d+): \d+ \| 0x([0-9a-f]+)', line)
            if m and int(m.group(1)) == len(cur):
                cur.append(int(m.group(2), 16))
                if len(cur) == want:
                    found.append(cur)
                    cur = None
            else:
                cur = None
    return found

def main():
    fs = fields(sys.argv[1])
    ups = uploads(sys.argv[2])
    pick = int(sys.argv[3]) if len(sys.argv) > 3 else None
    for n, words in enumerate(ups):
        if pick is not None and n != pick:
            continue
        big = sum(w << (32 * i) for i, w in enumerate(words))
        print(f"== job description {n}: {len(words)} words")
        covered = 0
        for name, hi, lo in sorted(fs, key=lambda f: f[2]):
            if hi >= 32 * len(words):
                continue
            mask = ((1 << (hi - lo + 1)) - 1) << lo
            covered |= mask
            v = (big & mask) >> lo
            if v:
                print(f"  {name:55s} [{hi}:{lo}] = 0x{v:x}")
        rest = big & ~covered
        if rest:
            for i in range(len(words)):
                w = (rest >> (32 * i)) & 0xffffffff
                if w:
                    print(f"  bits with no name in word {i}: 0x{w:08x}")

main()
