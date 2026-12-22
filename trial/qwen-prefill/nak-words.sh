#!/bin/bash
# Inside the offline SM90 overlay VM: compiles all 10 prefill shaders to Hopper SM90 SASS
# using /usr/local/bin/compile-sm90 --nak-words and writes the format consumed by trial/nak-lean.py.
#   TILE_T=16 bash nak-words.sh > nak-words.txt
set -euo pipefail
cd "$(dirname "$0")"
compiler=${NAK_OFFLINE:-/usr/local/bin/compile-sm90}
tile_t=${TILE_T:-16}
for s in pre_embed pre_rms_scale pre_rms_apply pre_gemm pre_qk_rope_v pre_att_scores pre_att_softmax pre_att_mix pre_x_add pre_silu; do
  if [ "$s" = "pre_gemm" ]; then
    "$compiler" --nak-words "$s" "$s.comp" -DTILE_T="$tile_t"
  else
    "$compiler" --nak-words "$s" "$s.comp"
  fi
done
if [ -d "${MESA:-$HOME/mesa}/.git" ]; then
  git -C "${MESA:-$HOME/mesa}" rev-parse HEAD
else
  echo "${MESA_COMMIT:-c9fd3120489a590314d2d15469622edcd15ba9be}"
fi
