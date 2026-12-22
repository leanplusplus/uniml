#!/bin/bash
# Inside the VM, after vkmini/run.sh has written the test programs: has Mesa's compiler (NAK) print
# what it makes of each, and keeps the part a launch needs: the encoded instructions, and how many
# registers and how much memory of its own the program wants.
#   bash nak-words.sh /path/to/nouveau_icd.json [programs...]   (default: 2 3 4)
icd=$1; shift
cd "$(dirname "$0")/vkmini" || exit 1
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr,print MESA_SHADER_CACHE_DISABLE=true
for m in "${@:-2 3 4}"; do
  for p in $m; do
    echo "program p$p"
    sed -n '/^void main/,$p' p$p.comp | sed 's/^/  source: /'
    ./vkmini p$p.spv $p 2>&1 | awk '
      /^Num GPRs:|^SLM size:|^Shared size:|^Instruction count:/ { print "  " $0 }
      /^Encoded shader:/ { on = 1; next }
      on && /^  [0-9a-f]{8}/ { print "  words: " $0; next }
      on { on = 0 }
      /^mode / { print "  " $0 }'
  done
done
