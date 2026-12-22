#!/bin/bash
# Inside the VM: builds the first batch of variants and their list for bench.c.
#   bash s1.sh        then: ./bench [--sum] weights.bf16 s1.spec
cd "$(dirname "$0")" || exit 1
mkdir -p spv
cc -O2 -Wall -o bench bench.c -lvulkan -lm || exit 1
L0=77791232
: > s1.spec
# name, flags -> spv/name.spv
build() {
  local name=$1 src=$2; shift 2
  [ -f spv/$name.spv ] && return
  glslangValidator -V "$@" $src -o spv/$name.spv > spv/$name.log || { cat spv/$name.log; echo "$name does not compile"; exit 1; }
}
# matrix label, word offset, rows, quads, then the PARTS to try, for each WIDE in $wides
mv() {
  local label=$1 off=$2 rows=$3 quads=$4; shift 4
  for parts in "$@"; do
    for wide in $wides; do
      local loc=256
      [ $(( rows * parts % 256 )) -ne 0 ] && loc=64
      local n=mv_q${quads}_p${parts}_w${wide}_l${loc}
      build $n mv.comp -DLOCAL=$loc -DPARTS=$parts -DQUADS=$quads -DWIDE=$wide -DEXTRA=0
      echo "${label}_p${parts}_w${wide} spv/$n.spv $(( rows * parts / loc )) W,P,X,PART $off,$rows PART $(( rows * parts ))" >> s1.spec
    done
  done
}
for loc in 64 256; do build empty_l$loc empty.comp -DLOCAL=$loc; done
echo "empty_1x64 spv/empty_l64.spv 1 X" >> s1.spec
echo "empty_16x64 spv/empty_l64.spv 16 X" >> s1.spec
echo "empty_64x64 spv/empty_l64.spv 64 X" >> s1.spec
echo "empty_512x256 spv/empty_l256.spv 512 X" >> s1.spec
echo "empty_18992x256 spv/empty_l256.spv 18992 X" >> s1.spec

# The present set, for the same day's numbers.
for s in embed sumsq rmsnorm matvec sum_parts silu_mul qk_rope att_scores att_mix argmax1 argmax2; do
  build old_$s old/$s.comp
done
echo "old_embed spv/old_embed.spv 16 W,T,X" >> s1.spec
echo "old_sumsq spv/old_sumsq.spv 1 X,SS" >> s1.spec
echo "old_rmsnorm spv/old_rmsnorm.spv 16 W,P,SS,X,XG $L0" >> s1.spec
echo "old_matvec_qkv spv/old_matvec.spv 512 W,P,X,PART $(( L0 + 1024 )),512,4096 PART 131072" >> s1.spec
echo "old_sum_parts_qkv spv/old_sum_parts.spv 64 P,PART,QKV 4096,0" >> s1.spec
echo "old_qk_rope spv/old_qk_rope.spv 64 W,P,G,QKV,Q,KC,VC $(( L0 + 3146752 )),$(( L0 + 3147776 )),0" >> s1.spec
echo "old_att_scores spv/old_att_scores.spv 38 P,G,Q,KC,S 0" >> s1.spec
echo "old_att_mix spv/old_att_mix.spv 32 P,G,S,VC,ATT 0" >> s1.spec
echo "old_matvec_o spv/old_matvec.spv 128 W,P,ATT,PART $(( L0 + 2098176 )),1024,1024 PART 32768" >> s1.spec
echo "old_sum_parts_x spv/old_sum_parts.spv 16 P,PART,XG 1024,1" >> s1.spec
echo "old_matvec_gu spv/old_matvec.spv 768 W,P,X,PART $(( L0 + 3149824 )),512,6144 PART 196608" >> s1.spec
echo "old_silu_mul spv/old_silu_mul.spv 48 PART,H" >> s1.spec
echo "old_matvec_dn spv/old_matvec.spv 128 W,P,H,PART $(( L0 + 6295552 )),1536,1024 PART 32768" >> s1.spec
echo "old_matvec_lg spv/old_matvec.spv 18992 W,P,X,PART 0,512,151936" >> s1.spec
echo "old_sum_parts_lg spv/old_sum_parts.spv 2374 P,PART,LOGITS 151936,0" >> s1.spec
echo "old_argmax1 spv/old_argmax1.spv 10 P,LOGITS,BV,BI 151936,4294967295,4294967295" >> s1.spec
echo "old_argmax2 spv/old_argmax2.spv 1 P,BV,BI,T 594" >> s1.spec

wides="0 1 2"
mv qkv $(( L0 + 1024 )) 4096 128 1 2 4 8 16 32
wides="1 2"
mv gu $(( L0 + 3149824 )) 6144 128 4 8 16 32
mv o $(( L0 + 2098176 )) 1024 256 4 8 16 32 64
mv dn $(( L0 + 6295552 )) 1024 384 4 8 16 32 64
wides="0 1 2"
mv lg 0 151936 128 4 8 16 32
# Group size, on two of them.
for loc in 64 128; do
  n=mv_q128_p8_w1_l$loc
  build $n mv.comp -DLOCAL=$loc -DPARTS=8 -DQUADS=128 -DWIDE=1 -DEXTRA=0
  echo "qkv_p8_w1_l$loc spv/$n.spv $(( 4096 * 8 / loc )) W,P,X,PART $(( L0 + 1024 )),4096 PART 32768" >> s1.spec
  echo "lg_p8_w1_l$loc spv/$n.spv $(( 151936 * 8 / loc )) W,P,X,PART 0,151936" >> s1.spec
done
# With the norm's sums done by one extra group.
build mv_q128_p8_w1_x mv.comp -DLOCAL=256 -DPARTS=8 -DQUADS=128 -DWIDE=1 -DEXTRA=1
echo "qkv_p8_w1_extra spv/mv_q128_p8_w1_x.spv 129 W,P,X,PART,XG,SS $(( L0 + 1024 )),4096 SS 32" >> s1.spec

for parts in 4 8 16 32; do
  for wide in 0 1 2; do
    build sum_p${parts}_w$wide sum.comp -DPARTS=$parts -DWIDE=$wide
    echo "sum_p${parts}_w$wide spv/sum_p${parts}_w$wide.spv 16 W,P,PART,X,XG $L0 XG 1024" >> s1.spec
  done
done
for parts in 4 8; do
  build amax1_p${parts}_b16 amax1.comp -DPARTS=$parts -DBLOCK=16
  build amax1_p${parts}_b64 amax1.comp -DPARTS=$parts -DBLOCK=64
  build amax1_p${parts}_b256 amax1.comp -DPARTS=$parts -DBLOCK=256
  echo "amax1_p${parts}_b16 spv/amax1_p${parts}_b16.spv 149 P,PART,BV,BI 151936,151645,151643 BV 9536" >> s1.spec
  echo "amax1_p${parts}_b64 spv/amax1_p${parts}_b64.spv 38 P,PART,BV,BI 151936,151645,151643 BV 2432" >> s1.spec
  echo "amax1_p${parts}_b256 spv/amax1_p${parts}_b256.spv 10 P,PART,BV,BI 151936,151645,151643 BV 640" >> s1.spec
done
build amax2 amax2.comp
echo "amax2_9536 spv/amax2.spv 3 P,BV,BI,BV2,BI2 9536,192 BV2 192" >> s1.spec
echo "amax2_2432 spv/amax2.spv 1 P,BV,BI,BV2,BI2 2432,64 BV2 64" >> s1.spec
echo "amax2_64 spv/amax2.spv 1 P,BV2,BI2,BV,T 64,1 BV 1" >> s1.spec
wc -l s1.spec
