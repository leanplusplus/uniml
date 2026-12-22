#!/bin/bash
# Inside the VM: compiles the shaders and qwen-vk, runs the reference prompt over the Vulkan driver
# named by ICD (a path to its .json), or over the software driver when ICD is "cpu", and says how
# many of the generated ids are the reference's.
#   bash run.sh cpu|/path/to/icd.json weights.bf16 [N] [qwen-vk options]
# N is how many tokens to generate (default 128). With NARROW=1 in the environment the shaders are
# compiled with every load one word. The reference is ref-0.6B.json, here or one directory up. It
# was made with a fixed number of new tokens, which forbids the two end tokens, so the run forbids
# them too (--never). If ref-dump.json is beside the weights, the ids are also set against
# PyTorch's greedy ids in 32-bit floats.
cd "$(dirname "$0")" || exit 1
icd=$1; weights=$2; n=${3:-128}; shift 3
if [ -n "$NARROW" ]; then bash build.sh narrow || exit 1; spv=spv-narrow; else bash build.sh || exit 1; spv=spv; fi
if [ "$icd" != cpu ]; then
  export NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1 VK_ICD_FILENAMES=$icd NAK_DEBUG=nougpr
else
  export VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json
fi
ref=ref-0.6B.json; [ -f $ref ] || ref=../ref-0.6B.json
ids=$(python3 -c 'import json,sys; print(" ".join(map(str, json.load(open(sys.argv[1]))["prompt_ids"])))' $ref)
./qwen-vk --spv $spv --never 151645 --never 151643 "$@" "$weights" "$n" $ids 2>&1 | grep -a -v WARNING | tee run.out
python3 - $ref "$(dirname "$weights")/ref-dump.json" <<'EOF'
import json, sys, os
got = [int(x) for l in open("run.out") if l.startswith("ids:") for x in l.split()[1:]]
def same(want):
    k = 0
    while k < len(got) and k < len(want) and got[k] == want[k]:
        k += 1
    return k
want = json.load(open(sys.argv[1]))["new_ids"]
print("against the bf16 reference: the first %d of %d generated ids are the same" % (same(want), len(got)))
if os.path.exists(sys.argv[2]):
    want = json.load(open(sys.argv[2]))["fp32_new_ids"]
    print("against PyTorch in 32-bit floats: the first %d of %d generated ids are the same" % (same(want), len(got)))
EOF
