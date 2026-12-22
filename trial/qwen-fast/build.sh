#!/bin/bash
# Inside the VM: compiles the shaders and qwen-vk.
#   bash build.sh            wide loads, into spv/
#   bash build.sh narrow     every load one word (-DNARROW), into spv-narrow/
# matvec.comp is compiled three times, once for each width of row. README.md says what the
# numbers are.
cd "$(dirname "$0")" || exit 1
if [ "$1" = narrow ]; then out=spv-narrow; flag=-DNARROW; else out=spv; flag=; fi
mkdir -p $out
one() {   # one NAME SOURCE [flags]: SOURCE compiled to $out/NAME.spv
  local name=$1 src=$2; shift 2
  glslangValidator -V $flag "$@" "$src" -o "$out/$name.spv" > "$out/$name.log" || { cat "$out/$name.log"; echo "$name does not compile"; exit 1; }
}
for s in embed sum_norm qk_rope att_scores att_mix att_join x_add silu amax1 amax2; do one $s $s.comp; done
one matvec_n matvec.comp -DQUADS=128 -DPARTS=16 -DNORM
one matvec_o matvec.comp -DQUADS=256 -DPARTS=32
one matvec_d matvec.comp -DQUADS=384 -DPARTS=32
cc -O2 -Wall -o qwen-vk qwen-vk.c -lvulkan -lm || exit 1
