#!/bin/bash
# Inside the VM: builds the third batch of variants and their lists for bench.c.
#   s3.spec        the four matvecs of a layer as one string, going round the 28 layers so that
#                  no launch finds its weights where an earlier one left them ("cold"), with
#                  different splits of a row, loads asked for ahead, and fetching launches
#   s3pos-N.spec   the chunked attention mix and its join at position N, for 4, 8 and 16 chunks
cd "$(dirname "$0")" || exit 1
mkdir -p spv
cc -O2 -Wall -o bench bench.c -lvulkan -lm || exit 1
L0=77791232
build() {
  local name=$1 src=$2; shift 2
  glslangValidator -V "$@" $src -o spv/$name.spv > spv/$name.log || { cat spv/$name.log; echo "$name does not compile"; exit 1; }
}
# word offset in layer 0, rows, groups of four words in a row
off_qkv=$(( L0 + 1024 ));    rows_qkv=4096; quads_qkv=128
off_o=$(( L0 + 2098176 ));   rows_o=1024;   quads_o=256
off_gu=$(( L0 + 3149824 ));  rows_gu=6144;  quads_gu=128
off_dn=$(( L0 + 6295552 ));  rows_dn=1024;  quads_dn=384
# line MARK LABEL MATRIX PARTS KIND: one matvec launch. KIND: w2, w0 (mv.comp) or b2, b4 (mv3.comp)
line() {
  local mark=$1 label=$2 m=$3 parts=$4 kind=$5
  local off=off_$m rows=rows_$m quads=quads_$m name
  case $kind in
    w*) name=mv_q${!quads}_p${parts}_$kind
        build $name mv.comp -DLOCAL=256 -DPARTS=$parts -DQUADS=${!quads} -DWIDE=${kind#w} -DEXTRA=0 ;;
    b*) name=mv3_q${!quads}_p${parts}_$kind
        build $name mv3.comp -DLOCAL=256 -DPARTS=$parts -DQUADS=${!quads} -DB=${kind#b} ;;
  esac
  echo "$mark$label${m}_p${parts}_$kind spv/$name.spv $(( ${!rows} * parts / 256 )) W,P,X,PART ${!off},${!rows}" >> s3.spec
}
# layer COLD PQ PO PG PD KIND: the four matvecs as one string
layer() {
  local cold=$1 pq=$2 po=$3 pg=$4 pd=$5 kind=$6
  line "&" "$cold" qkv $pq $kind
  line "&" "$cold" o $po $kind
  line "&" "$cold" gu $pg $kind
  line "" "$cold" dn $pd $kind
}
: > s3.spec
build empty_l64 empty.comp -DLOCAL=64
echo "empty_1x64 spv/empty_l64.spv 1 X" >> s3.spec
layer "" 16 32 16 32 w2
layer cold: 16 32 16 32 w2
layer cold: 8 16 8 16 w2
layer cold: 32 64 32 64 w2
layer cold: 64 64 64 64 w2
layer "" 16 32 16 32 b2
layer cold: 16 32 16 32 b2
layer "" 16 32 16 32 b4
layer cold: 16 32 16 32 b4
layer cold: 32 64 32 64 b2
layer "" 16 32 16 32 w0
layer cold: 16 32 16 32 w0
# each matvec alone, going round the layers
for m in qkv o gu dn; do
  p=16; [ $m = o ] || [ $m = dn ] && p=32
  line "" cold: $m $p w2
done
# a fetching launch for the next matvec's weights, running beside each matvec (no barrier between)
for step in 2 8; do
  build pf_s$step pf.comp -DSTEP=$step
  pf() {  # pf MARK COLD MATRIX
    local off=off_$3 rows=rows_$3 quads=quads_$3
    echo "$1$2pf${step}_$3 spv/pf_s$step.spv $(( ${!rows} * ${!quads} / step / 256 )) W,P,D ${!off}" >> s3.spec
  }
  line "+" cold: qkv 16 w2; pf "&" cold: o
  line "+" cold: o 32 w2;   pf "&" cold: gu
  line "+" cold: gu 16 w2;  pf "&" cold: dn
  line "+" cold: dn 32 w2;  pf "" cold+: qkv
done

for pos in 149 999; do
  f=s3pos-$pos.spec
  : > $f
  for c in 4 8 16; do
    build att_mix_c$c ../att_mix.comp -DCHUNKS=$c
    build att_join_c$c ../att_join.comp -DCHUNKS=$c
    echo "att_mix_c$c spv/att_mix_c$c.spv $(( 2048 * c / 64 )) P,G,S,VC,MX 0,1024,1" >> $f
    echo "att_join_c$c spv/att_join_c$c.spv 32 MX,ATT - ATT 2048" >> $f
    echo "&att_mix_c$c spv/att_mix_c$c.spv $(( 2048 * c / 64 )) P,G,S,VC,MX 0,1024,1" >> $f
    echo "att_join_c$c spv/att_join_c$c.spv 32 MX,ATT - ATT 2048" >> $f
  done
done
wc -l s3.spec s3pos-149.spec
