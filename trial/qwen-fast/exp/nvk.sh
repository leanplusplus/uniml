#!/bin/bash
# Inside the VM with the card: runs bench over a list of launches on the H100 through NVK, keeps
# the compiler's prints, and shows the kernel's last words about the card.
#   bash nvk.sh NAME      reads NAME.spec, writes NAME.nvk (times) and NAME.nak.err (prints)
cd "$(dirname "$0")" || exit 1
export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$HOME/mesa-main/share/vulkan/icd.d/nouveau_icd.x86_64.json
export NAK_DEBUG=nougpr,print MESA_SHADER_CACHE_DISABLE=true
./bench ${BENCH_SUM:+--sum} ~/qwen-data/qwen3-0.6b.bf16 $1.spec > $1.nvk 2> $1.nak.err
echo "exit $?"
sudo dmesg | grep -a -i nouveau | tail -2 | cut -c1-160
