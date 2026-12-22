#!/bin/bash
# Sums up what the compiler printed for each shader of a bench run (NAME.nak.err): instructions,
# static cycles, memory of its own, and how many loads of each width the final listing has.
#   bash naksum.sh out/s1.nak.err
awk '
  /^==== compiling/ { if (label != "") show(); label = $NF; b32 = b64 = b128 = st = 0; ic = cyc = slm = sh = "?"; next }
  /^NAK IR after calc_instr_deps/ { last = 1; b32 = b64 = b128 = st = bs = 0; next }
  last && /ld\.global.*\.b32/ { b32++ }
  last && /ld\.global.*\.b64/ { b64++ }
  last && /ld\.global.*\.b128/ { b128++ }
  last && /st\.global/ { st++ }
  last && /bssy/ { bs++ }
  /^Instruction count:/ { ic = $3; last = 0 }
  /^Static cycle count:/ { cyc = $4 }
  /^SLM size:/ { slm = $3 }
  /^Shared size:/ { sh = $3 }
  function show() { printf "%-22s instr %5s cycles %6s slm %s shared %s loads b32 %3d b64 %3d b128 %3d stores %2d bssy %d\n", label, ic, cyc, slm, sh, b32, b64, b128, st, bs }
  END { show() }' "$1"
