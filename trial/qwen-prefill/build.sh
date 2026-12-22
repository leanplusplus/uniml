#!/bin/bash
# Compiles the 10 zero-SLM batched prefill shaders into spv/ and builds prefill-vk.
# Optional env override: TILE_T (8 or 16, default 16).
set -euo pipefail
cd "$(dirname "$0")"
out=${OUT:-spv}
tile_t=${TILE_T:-16}
mkdir -p "$out"
one() {
  local name=$1 src=$2; shift 2
  glslangValidator -V "$@" "$src" -o "$out/$name.spv" > "$out/$name.log" || { cat "$out/$name.log"; echo "$name failed to compile"; exit 1; }
}
for s in pre_embed pre_rms_scale pre_rms_apply pre_qk_rope_v pre_att_scores pre_att_softmax pre_att_mix pre_x_add pre_silu; do
  one "$s" "$s.comp"
done
one pre_gemm pre_gemm.comp -DTILE_T="$tile_t"
if [ -f prefill-vk.c ]; then
  cc -O2 -Wall -Wextra -o prefill-vk prefill-vk.c -lvulkan -lm
fi
