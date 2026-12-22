#!/usr/bin/env python3
"""Turns what trial/nak-words.sh (or trial/qwen/nak-words.sh) printed into a Lean file of programs.

    nak-lean.py nak-words.txt name2 name3 ... > Uniml/Gpu/Programs.lean
    nak-lean.py --namespace Uniml.Model.QwenPrograms --about "..." trial/qwen/nak-words.txt \\
        > Uniml/Model/QwenPrograms.lean

One Lean name for each program in the file, in order; with none given, each program's own name is
used (sum_parts becomes sumParts). A program's threads to a group are read from its source
(local_size_x), 64 if it does not say, and the branch registers it uses from a line that says so,
none if there is no such line. Where a source is compiled more than one way, a line that says how
(`compiled:`) is carried into the program's comment. The file's last line is the Mesa commit the compiler was
built from.
"""
import re
import sys


def camel(name):
    first, *rest = name.split("_")
    return first + "".join(r.capitalize() for r in rest)


def main():
    args = sys.argv[1:]
    namespace = "Uniml.Gpu.Programs"
    about = ("Each program is a Vulkan compute shader with 64 threads to a group, a\n"
             "read-only array of floats `a` at binding 0 and a write-only one `b` at binding 1.")
    while args and args[0].startswith("--"):
        if args[0] == "--namespace":
            namespace = args[1]
        elif args[0] == "--about":
            about = args[1]
        else:
            sys.exit(__doc__)
        args = args[2:]
    if not args:
        sys.exit(__doc__)
    text = open(args[0]).read().splitlines()
    names = args[1:]
    commit = text[-1].strip() if re.fullmatch(r"[0-9a-f]{40}", text[-1].strip()) else "unknown"
    programs, cur = [], None
    for line in text:
        m = re.match(r"program (\S+)", line)
        if m:
            cur = {"id": m.group(1), "source": [], "words": [], "registers": None, "group": 64, "barriers": 0, "compiled": None}
            programs.append(cur)
            continue
        if cur is None:
            continue
        m = re.match(r"\s+compiled: (.*)", line)
        if m:
            cur["compiled"] = m.group(1)
        m = re.match(r"\s+source: ?(.*)", line)
        if m:
            cur["source"].append(m.group(1))
            g = re.search(r"local_size_x\s*=\s*(\d+)", m.group(1))
            if g:
                cur["group"] = int(g.group(1))
        m = re.match(r"\s+Num GPRs: (\d+)", line)
        if m:
            cur["registers"] = int(m.group(1))
        m = re.match(r"\s+Branch registers: (\d+)", line)
        if m:
            cur["barriers"] = int(m.group(1))
        m = re.match(r"\s+(SLM size|Shared size): (\d+)", line)
        if m and int(m.group(2)) != 0:
            sys.exit(f"{cur['id']}: wants memory of its own, which the launch does not give yet")
        m = re.match(r"\s+words:\s+(.*)", line)
        if m:
            cur["words"] += m.group(1).split()
    if not names:
        names = [camel(p["id"]) for p in programs]
    if len(programs) != len(names):
        sys.exit(f"{len(programs)} programs in the file, {len(names)} names given")
    out = []
    out.append("/-")
    out.append("Programs for the card's compute engine, as Mesa's compiler (NAK) encoded them.")
    out.append("")
    out.append("Written by `trial/nak-lean.py` from what `nak-words.sh` printed. Not to be edited by hand.")
    out.append(f"The compiler: Mesa at {commit} with `trial/mesa-hopper.patch`, run with")
    out.append("`NAK_DEBUG=nougpr`. " + about)
    out.append("-/")
    out.append("import Uniml.Gpu.Program")
    out.append("")
    out.append(f"namespace {namespace}")
    out.append("")
    out.append("open Uniml.Gpu")
    for p, name in zip(programs, names):
        if p["registers"] is None or not p["words"] or len(p["words"]) % 4:
            sys.exit(f"{p['id']}: not all of it was printed")
        if any("-/" in line for line in p["source"]):
            sys.exit(f"{p['id']}: its source would end a Lean comment")
        out.append("")
        out.append("/--")
        if p["compiled"]:
            out.append(f"Compiled to SPIR-V with `{p['compiled']}`.")
            out.append("")
        out.append("```")
        out += p["source"]
        out.append("```")
        out.append("-/")
        out.append(f"def {name} : Program where")
        out.append(f"  registers := {p['registers']}")
        out.append(f"  group := {p['group']}")
        out.append(f"  barriers := {p['barriers']}")
        out.append("  words := #[")
        w = p["words"]
        for i in range(0, len(w), 8):
            out.append("    " + ", ".join("0x" + x for x in w[i:i + 8]) + ("," if i + 8 < len(w) else ""))
        out.append("  ]")
    out.append("")
    out.append(f"end {namespace}")
    print("\n".join(out))


main()
