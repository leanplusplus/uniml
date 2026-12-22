#!/bin/bash
# Inside the VM: builds the second batch of variants and their lists for bench.c.
#   s2.spec        matvec variants: loop length from the parameters, two rows to a thread
#   s2pos-N.spec   the attention launches at position N (149 and 999), new, old and chunked
cd "$(dirname "$0")" || exit 1
mkdir -p spv
cc -O2 -Wall -o bench bench.c -lvulkan -lm || exit 1
L0=77791232
build() {
  local name=$1 src=$2; shift 2
  glslangValidator -V "$@" $src -o spv/$name.spv > spv/$name.log || { cat spv/$name.log; echo "$name does not compile"; exit 1; }
}
: > s2.spec
build empty_l64 empty.comp -DLOCAL=64
echo "empty_1x64 spv/empty_l64.spv 1 X" >> s2.spec
# name label offset rows quads parts wide
one() {
  local label=$1 off=$2 rows=$3 quads=$4 parts=$5 wide=$6
  build mv_q${quads}_p${parts}_w${wide} mv.comp -DLOCAL=256 -DPARTS=$parts -DQUADS=$quads -DWIDE=$wide -DEXTRA=0
  build mvdyn_q${quads}_p${parts}_w${wide} mv.comp -DLOCAL=256 -DPARTS=$parts -DQUADS=$quads -DWIDE=$wide -DEXTRA=0 -DDYN=1
  build mv2_q${quads}_p${parts}_w${wide} mv2.comp -DLOCAL=256 -DPARTS=$parts -DQUADS=$quads -DWIDE=$wide
  echo "${label}_p${parts}_w${wide} spv/mv_q${quads}_p${parts}_w${wide}.spv $(( rows * parts / 256 )) W,P,X,PART $off,$rows PART $(( rows * parts ))" >> s2.spec
  echo "${label}_p${parts}_w${wide}_dyn spv/mvdyn_q${quads}_p${parts}_w${wide}.spv $(( rows * parts / 256 )) W,P,X,PART $off,$rows,$(( quads / parts )) PART $(( rows * parts ))" >> s2.spec
  echo "${label}_p${parts}_w${wide}_two spv/mv2_q${quads}_p${parts}_w${wide}.spv $(( rows * parts / 512 )) W,P,X,PART $off,$rows PART $(( rows * parts ))" >> s2.spec
}
for wide in 2 0; do
  one qkv $(( L0 + 1024 )) 4096 128 16 $wide
  one qkv $(( L0 + 1024 )) 4096 128 32 $wide
  one gu $(( L0 + 3149824 )) 6144 128 16 $wide
  one gu $(( L0 + 3149824 )) 6144 128 32 $wide
  one o $(( L0 + 2098176 )) 1024 256 32 $wide
  one o $(( L0 + 2098176 )) 1024 256 64 $wide
  one dn $(( L0 + 6295552 )) 1024 384 32 $wide
  one dn $(( L0 + 6295552 )) 1024 384 64 $wide
  one lg 0 151936 128 16 $wide
  one lg 0 151936 128 32 $wide
done
one lg 0 151936 128 8 0

# Attention, at two positions.
for s in att_scores att_mix; do
  build new_$s ../$s.comp
  build newn_$s ../$s.comp -DNARROW
  build old_$s old/$s.comp
done
# The mix with one thread a value is no longer the set's: it is kept here as att_mix_single.comp.
build new_att_mix att_mix_single.comp
build newn_att_mix att_mix_single.comp -DNARROW
for s in att_mixc att_join; do
  build $s $s.comp
  build ${s}_n $s.comp -DNARROW
done
for pos in 149 999; do
  f=s2pos-$pos.spec
  : > $f
  g=$(( pos / 4 + 1 ))
  echo "old_att_scores spv/old_att_scores.spv $g P,G,Q,KC,S 0" >> $f
  echo "old_att_mix spv/old_att_mix.spv 32 P,G,S,VC,ATT 0 ATT 2048" >> $f
  echo "att_scores spv/new_att_scores.spv $g P,G,Q,KC,S 0,1024,1024,4,1" >> $f
  echo "att_scores_narrow spv/newn_att_scores.spv $g P,G,Q,KC,S 0,1024,1024,4,1" >> $f
  echo "att_mix spv/new_att_mix.spv 32 P,G,S,VC,ATT 0,1024,1 ATT 2048" >> $f
  echo "att_mix_narrow spv/newn_att_mix.spv 32 P,G,S,VC,ATT 0,1024,1 ATT 2048" >> $f
  echo "att_mixc spv/att_mixc.spv 256 P,G,S,VC,MX 0,1024,1" >> $f
  echo "att_join spv/att_join.spv 32 MX,ATT - ATT 2048" >> $f
  echo "att_mixc_narrow spv/att_mixc_n.spv 256 P,G,S,VC,MX 0,1024,1" >> $f
  echo "att_join_narrow spv/att_join_n.spv 32 MX,ATT - ATT 2048" >> $f
done
wc -l s2.spec s2pos-149.spec
