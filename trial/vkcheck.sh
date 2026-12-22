#!/bin/bash
# Inside the nouveau VM: the same short greedy generation over the open Vulkan stack with features of
# llama.cpp's Vulkan backend switched off one at a time, and once on the CPU, to see which give a
# sensible answer.
cd ~/llama.cpp
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/nouveau_icd.json
M=${1:-$HOME/models/Qwen3-0.6B-f16.gguf}
run() {
  name=$1; shift
  out=$(env "$@" timeout 300 ./build/bin/llama-cli -m "$M" $NGL --temp 0 -n 40 --single-turn -p "Explain in three sentences why the sky is blue. /no_think" 2>/dev/null | grep -a -v '^$' | tail -3 | head -2 | tr '\n' ' ' | cut -c1-260)
  echo "[$name] $out"
}
NGL="-ngl 0" run "cpu only"
NGL="-ngl 99" run "vulkan default"
NGL="-ngl 99" run "no coopmat" GGML_VK_DISABLE_COOPMAT=1 GGML_VK_DISABLE_COOPMAT2=1
NGL="-ngl 99" run "no f16" GGML_VK_DISABLE_F16=1
NGL="-ngl 99" run "no coopmat, no f16" GGML_VK_DISABLE_COOPMAT=1 GGML_VK_DISABLE_COOPMAT2=1 GGML_VK_DISABLE_F16=1
