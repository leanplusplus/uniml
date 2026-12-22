#!/bin/bash
# In a Linux guest with the open kernel driver (nouveau) on the card, Mesa built with
# mesa-hopper.patch and installed under ~/mesa-main, and llama.cpp built with -DGGML_VULKAN=ON and
# -DLLAMA_BUILD_TESTS=ON in ~/llama.cpp: the small programs, llama.cpp's comparison of single
# operations against the processor, a short greedy answer from each model, and the benchmark.
#
# Two things are switched off because they still go wrong on this chip family (TODO.md): the open
# compiler's use of uniform registers, and the card's matrix units.
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1
export VK_ICD_FILENAMES=$HOME/mesa-main/share/vulkan/icd.d/nouveau_icd.x86_64.json
export NAK_DEBUG=nougpr GGML_VK_DISABLE_COOPMAT=1 GGML_VK_DISABLE_COOPMAT2=1
here=$(cd "$(dirname "$0")" && pwd)
bash "$here/vkmini/run.sh" "$VK_ICD_FILENAMES" | grep -a '^mode'
bash "$here/vkmini/variants.sh" "$VK_ICD_FILENAMES" | cut -d'|' -f1
cd ~/llama.cpp || exit 1
for op in ADD ABS MUL_MAT RMS_NORM SILU ROPE SOFT_MAX GET_ROWS CPY; do
  timeout 900 ./build/bin/test-backend-ops test -b Vulkan0 -o $op > /tmp/op-$op.log 2>&1
  code=$?
  ok=$(sed 's/\x1b\[[0-9;]*m//g' /tmp/op-$op.log | grep -a -c 'OK$')
  bad=$(sed 's/\x1b\[[0-9;]*m//g' /tmp/op-$op.log | grep -a -c 'FAIL$')
  echo "[$op] exit $code, ok $ok, fail $bad"
done
for m in Qwen3-0.6B Qwen3-4B; do
  out=$(timeout 300 ./build/bin/llama-cli -m ~/models/$m-f16.gguf -ngl 99 --temp 0 -n 60 --single-turn \
    -p "Explain in three sentences why the sky is blue. /no_think" 2>/dev/null | grep -a -v '^$' | tail -3 | head -1 | cut -c1-300)
  echo "[text $m] $out"
  timeout 900 ./build/bin/llama-bench -m ~/models/$m-f16.gguf -ngl 99 -p 512 -n 128 -r 3 2>&1 | grep -a 'qwen3'
done
