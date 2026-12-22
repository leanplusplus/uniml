#!/bin/bash
# Inside the VM with the card: the third session. The new set three times (the last with the
# per-launch table), the one-word build, the per-stage comparison, the compiler's words for both
# builds, the third batch of variants, and the present set of trial/qwen once more. Everything
# goes to out3/.
cd "$(dirname "$0")" || exit 1
icd=$HOME/mesa-main/share/vulkan/icd.d/nouveau_icd.x86_64.json
w=$HOME/qwen-data/qwen3-0.6b.bf16
mkdir -p out3
(
  cd ..
  bash run.sh $icd $w 128 > exp/out3/wide-1.log 2>&1
  bash run.sh $icd $w 128 > exp/out3/wide-2.log 2>&1
  bash run.sh $icd $w 128 --bench > exp/out3/wide-3.log 2>&1
  NARROW=1 bash run.sh $icd $w 128 --bench > exp/out3/narrow-1.log 2>&1
  timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --isolated --parts-step 4099 > exp/out3/check-isolated.log 2>&1
  timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --parts-step 4099 > exp/out3/check-added.log 2>&1
  MESA=$HOME/mesa bash nak-words.sh $icd > nak-words.txt 2> exp/out3/nak-words.err
  MESA=$HOME/mesa bash nak-words.sh $icd narrow > nak-words-narrow.txt 2>> exp/out3/nak-words.err
)
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr MESA_SHADER_CACHE_DISABLE=true
./bench $w s3.spec > out3/s3.nvk 2> out3/s3.err
BENCH_POS=149 ./bench --sum $w s3pos-149.spec > out3/s3pos-149.nvk 2> /dev/null
BENCH_POS=999 ./bench --sum $w s3pos-999.spec > out3/s3pos-999.nvk 2> /dev/null
(
  cd ~/qwen
  bash run.sh $icd $w 128 --bench > ~/qwen-fast/exp/out3/old-1.log 2>&1
)
sudo dmesg | grep -a -i nouveau | tail -3 | cut -c1-160 > out3/dmesg.txt
echo done
