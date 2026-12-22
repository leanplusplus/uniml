#!/bin/bash
# Inside the VM with the card: the second session. The new set three times (the last with the
# per-launch table), the one-word build, the present set of trial/qwen for the same day's numbers,
# the per-stage comparison, and the second batch of variants. Everything goes to out2/.
cd "$(dirname "$0")" || exit 1
icd=$HOME/mesa-main/share/vulkan/icd.d/nouveau_icd.x86_64.json
w=$HOME/qwen-data/qwen3-0.6b.bf16
mkdir -p out2
(
  cd ..
  bash run.sh $icd $w 128 > exp/out2/wide-1.log 2>&1
  bash run.sh $icd $w 128 > exp/out2/wide-2.log 2>&1
  bash run.sh $icd $w 128 --bench > exp/out2/wide-3.log 2>&1
  NARROW=1 bash run.sh $icd $w 128 --bench > exp/out2/narrow-1.log 2>&1
)
(
  cd ~/qwen
  bash run.sh $icd $w 128 > ~/qwen-fast/exp/out2/old-1.log 2>&1
  bash run.sh $icd $w 128 > ~/qwen-fast/exp/out2/old-2.log 2>&1
  bash run.sh $icd $w 128 --bench > ~/qwen-fast/exp/out2/old-3.log 2>&1
)
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr MESA_SHADER_CACHE_DISABLE=true
./bench $w s2.spec > out2/s2.nvk 2> out2/s2.err
BENCH_NOBARRIER=1 ./bench $w s2.spec > out2/s2-nobarrier.nvk 2> /dev/null
BENCH_POS=149 BENCH_SUM=1 ./bench --sum $w s2pos-149.spec > out2/s2pos-149.nvk 2> /dev/null
BENCH_POS=999 ./bench --sum $w s2pos-999.spec > out2/s2pos-999.nvk 2> /dev/null
(
  cd ..
  timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --isolated --parts-step 4099 > exp/out2/check-isolated.log 2>&1
  timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --parts-step 4099 > exp/out2/check-added.log 2>&1
)
sudo dmesg | grep -a -i nouveau | tail -3 | cut -c1-160 > out2/dmesg.txt
echo done
