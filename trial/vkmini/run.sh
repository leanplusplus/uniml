#!/bin/bash
# Inside the VM: writes the five test programs, compiles them and vkmini, and runs each over the
# Vulkan driver named by ICD (a path to its .json), or over the software driver when ICD is "cpu".
#   bash run.sh /path/to/icd.json
cd "$(dirname "$0")" || exit 1
head='#version 450
layout(local_size_x = 64) in;
layout(set = 0, binding = 0) readonly buffer A { float a[]; };
layout(set = 0, binding = 1) writeonly buffer B { float b[]; };
void main() {
  uint i = gl_GlobalInvocationID.x;
  uint n = uint(a.length());'
body[0]='b[i] = 42.0;'
body[1]='b[i] = float(i);'
body[2]='b[i] = a[i];'
body[3]='b[i] = a[i] * 2.0 + 1.0;'
body[4]='float s = 0.0; for (uint k = 0u; k < 8u; k++) s += a[(i + k) % n]; b[i] = s;'
for m in 0 1 2 3 4; do
  printf '%s\n  %s\n}\n' "$head" "${body[$m]}" > p$m.comp
  glslangValidator -V p$m.comp -o p$m.spv > /dev/null || exit 1
done
cc -O1 -o vkmini vkmini.c -lvulkan || exit 1
if [ "$1" != cpu ]; then export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$1; else export VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json; fi
for m in 0 1 2 3 4; do ./vkmini p$m.spv $m 2>&1 | grep -a -v WARNING; done
