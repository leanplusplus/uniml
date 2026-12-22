#!/bin/bash
# Inside the VM, with the card, after run.sh has compiled the shaders and qwen-vk: has Mesa's
# compiler (NAK) print what it makes of each shader and keeps the part a launch needs. For each:
# the source, how many registers and how much memory of its own it wants, the encoded
# instructions, how many branch registers it uses, and which words of the two constant tables it reads. c[0x1] is the binding table:
# binding b's address is at 16 * b (low half) and 16 * b + 4 (high half). c[0x0] is the driver's
# own table: word 0 is the number that group ids are counted from.
#   bash nak-words.sh /path/to/nouveau_icd.json > nak-words.txt
# The whole print for each shader is kept beside it as NAME.nak. The last line of the output is the
# Mesa commit the compiler was built from (MESA, default ~/mesa, is its source tree).
icd=$1
cd "$(dirname "$0")" || exit 1
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr,print MESA_SHADER_CACHE_DISABLE=true
for s in embed sumsq rmsnorm matvec sum_parts silu_mul qk_rope att_scores att_mix argmax1 argmax2; do
  echo "program $s"
  sed 's/^/  source: /' $s.comp
  ./qwen-vk --compile $s > $s.nak 2>&1
  awk '
    /^Instruction count:|^Num GPRs:|^SLM size:|^Shared size:/ { print "  " $0 }
    /^Encoded shader:/ { on = 1; next }
    on && /^  [0-9a-f]{8}/ { print "  words: " $0; next }
    on { on = 0 }' $s.nak
  echo "  Branch registers: $(bash branch-registers.sh $s.nak)"
  # The constant-table reads, from the last print of the compiler's own form of the program.
  awk '/^NAK IR/ { n++ } { line[NR] = n " " $0 } END { for (i = 1; i <= NR; i++) if (index(line[i], n " ") == 1) print line[i] }' $s.nak |
    grep -a -o 'c\[0x[0-9a-f]*\]\[+\?0x[0-9a-f]*\]' | tr -d + | sort -u > $s.cbuf
  for table in 0x1 0x0; do
    echo "  reads from c[$table]:" $(for x in $(grep -a "^c\[$table\]" $s.cbuf | sed 's/.*\]\[\(.*\)\]/\1/'); do printf '%d\n' $x; done |
      sort -n | while read d; do printf '0x%x ' $d; done)
  done
  other=$(grep -a -v -e '^c\[0x1\]' -e '^c\[0x0\]' $s.cbuf | tr '\n' ' ')
  [ -n "$other" ] && echo "  reads from other tables: $other"
  rm -f $s.cbuf
done
git -C "${MESA:-$HOME/mesa}" rev-parse HEAD
