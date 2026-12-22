#!/bin/bash
# Inside the VM with the card: the fourth session. Builds the set four ways (wide and one-word
# loads, matvec asking for two loads of weights at a time or one), runs each with the per-launch
# table and with the run repeated in the same process, then the per-stage comparison, the
# compiler's words for both builds, and the present set of trial/qwen. Everything goes to out4/.
cd "$(dirname "$0")" || exit 1
icd=$HOME/mesa-main/share/vulkan/icd.d/nouveau_icd.x86_64.json
w=$HOME/qwen-data/qwen3-0.6b.bf16
mkdir -p out4
cd ..
bash build.sh || exit 1
bash build.sh narrow || exit 1
for v in "" -narrow; do
  flag=; [ -n "$v" ] && flag=-DNARROW
  mkdir -p spv$v-one
  cp spv$v/*.spv spv$v-one/
  glslangValidator -V $flag -DONE -DQUADS=128 -DPARTS=16 -DNORM matvec.comp -o spv$v-one/matvec_n.spv > /dev/null || exit 1
  glslangValidator -V $flag -DONE -DQUADS=256 -DPARTS=32 matvec.comp -o spv$v-one/matvec_o.spv > /dev/null || exit 1
  glslangValidator -V $flag -DONE -DQUADS=384 -DPARTS=32 matvec.comp -o spv$v-one/matvec_d.spv > /dev/null || exit 1
done
ids=$(python3 -c 'import json,sys; print(" ".join(map(str, json.load(open(sys.argv[1]))["prompt_ids"])))' ref-0.6B.json)

bash run.sh $icd $w 128 --again 4 --bench > exp/out4/wide-1.log 2>&1
bash run.sh $icd $w 128 > exp/out4/wide-2.log 2>&1
bash run.sh $icd $w 128 > exp/out4/wide-3.log 2>&1
NARROW=1 bash run.sh $icd $w 128 --again 3 --bench > exp/out4/narrow-1.log 2>&1
(
  export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr
  for d in spv-one spv-narrow-one spv; do
    ./qwen-vk --spv $d --never 151645 --never 151643 --again 3 --bench $w 128 $ids 2>&1 | grep -a -v WARNING > exp/out4/$d.log
  done
)
timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --isolated --parts-step 4099 > exp/out4/check-isolated.log 2>&1
timeout 240 bash run.sh $icd $w 2 --check ~/qwen-data/ref-dump.bin --parts-step 4099 > exp/out4/check-added.log 2>&1
MESA=$HOME/mesa bash nak-words.sh $icd > nak-words.txt 2> exp/out4/nak-words.err
MESA=$HOME/mesa bash nak-words.sh $icd narrow > nak-words-narrow.txt 2>> exp/out4/nak-words.err
(
  cd ~/qwen
  bash run.sh $icd $w 128 --bench > ~/qwen-fast/exp/out4/old-1.log 2>&1
  bash run.sh $icd $w 128 > ~/qwen-fast/exp/out4/old-2.log 2>&1
  bash run.sh $icd $w 128 > ~/qwen-fast/exp/out4/old-3.log 2>&1
  # three more straight after each other, without the rebuild between, so the card stays busy
  export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr
  for k in 4 5 6; do
    ./qwen-vk --never 151645 --never 151643 $w 128 $ids 2>&1 | grep -a "tokens/second" > ~/qwen-fast/exp/out4/old-$k.log
  done
)
sudo dmesg | grep -a -i nouveau | tail -3 | cut -c1-160 > exp/out4/dmesg.txt
echo done
