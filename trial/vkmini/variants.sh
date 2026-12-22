#!/bin/bash
# Inside the VM: small programs that each use one more feature, run over the software driver and over
# the open NVIDIA driver, with a sum of the output from each. Where the sums differ, or the card
# reports a fault, the feature is the one the card does not accept as compiled.
#   bash variants.sh /path/to/nouveau_icd.json
cd "$(dirname "$0")" || exit 1
head='#version 450
layout(local_size_x = 64) in;
layout(set = 0, binding = 0) readonly buffer A { float a[]; };
layout(set = 0, binding = 1) writeonly buffer B { float b[]; };
void main() {
  uint i = gl_GlobalInvocationID.x;
  uint n = uint(a.length());'
names=(length umod_var udiv_const umod_const loop_const loop_var branch select mul_add sqrt exp int_mul shift float_to_int)
body=(
 'b[i] = float(n);'
 'b[i] = a[i % n];'
 'b[i] = float(i / 3u);'
 'b[i] = float(i % 8u);'
 'float s = 0.0; for (uint k = 0u; k < 8u; k++) s += a[i] * float(k); b[i] = s;'
 'float s = 0.0; for (uint k = 0u; k < (i & 7u) + 1u; k++) s += a[k]; b[i] = s;'
 'if ((i & 1u) == 0u) { b[i] = a[i]; } else { b[i] = -a[i]; }'
 'b[i] = (i & 1u) == 0u ? a[i] : 2.0;'
 'b[i] = a[i] * a[i] + 3.0;'
 'b[i] = sqrt(a[i]);'
 'b[i] = exp(a[i] * 0.001);'
 'b[i] = float(i * 2654435761u >> 20);'
 'b[i] = float((i << 3) ^ (i >> 2));'
 'b[i] = float(int(a[i]) + 1);'
)
cc -O1 -o vkmini vkmini.c -lvulkan || exit 1
for k in "${!names[@]}"; do
  printf '%s\n  %s\n}\n' "$head" "${body[$k]}" > v$k.comp
  glslangValidator -V v$k.comp -o v$k.spv > /dev/null || { echo "${names[$k]}: does not compile"; continue; }
  soft=$(VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json ./vkmini v$k.spv 9 2>&1 | grep -a '^sum' | cut -d, -f1)
  sudo dmesg -C
  card=$(NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$1 timeout 60 ./vkmini v$k.spv 9 2>&1 | grep -a '^sum' | cut -d, -f1-2)
  fault=$(sudo dmesg | grep -a 'Warp Exception' | sed 's/.*): //' | sort | uniq -c | head -2 | tr '\n' ';')
  verdict=differs; [ "$soft, 0 never written" = "$card" ] && verdict=same
  echo "${names[$k]}: $verdict | software $soft | card $card | $fault"
done
