# Qwen3 batched prefill shaders (`B = 64`, zero SLM)

Ten GLSL `#version 450` compute shaders for batched prompt prefill (`1 <= n <= 64`) at arbitrary
`basePos` (`0 <= basePos`, `basePos + n <= most <= 8192`, `most % 4 == 0`). One single shader set
serves both `Qwen3-0.6B` and `Qwen3-4B` by passing `K / 8`, `hidden`, `qHeads`, `gqaLog2`, and
`mlp` through the 32-byte per-job parameter table `P_PRE`.

All shaders use a 1D grid (`gl_WorkGroupID.x`), zero shared memory (`Shared size: 0`), zero local
memory (`SLM size: 0`), zero control barriers (`Control barriers: 0`), zero spills, and read only
`c[0x0][0x0]` (except `pre_rms_scale`, none) and `c[0x1][16*b, 16*b+4]`. Outputs match the exact
`KC[layer][pos][kDim]` and transposed `VC[layer][kDim][pos]` cache layouts of `trial/qwen-fast/`
and `Uniml/Model/Qwen.lean`, so existing single-token decode (`Qwen.promptFirst` / `generateMore`)
runs seamlessly right after prefill.

## Compiled Hopper SM90 stats

Mesa `c9fd3120489a590314d2d15469622edcd15ba9be` with `trial/mesa-hopper.patch` (`NAK_DEBUG=nougpr,print`):

| Program | Lean def | `local_size_x` | Instructions | GPRs | Branch regs | SLM / Shared / Spills |
| --- | --- | --- | --- | --- | --- | --- |
| `pre_embed` | `preEmbed` | 64 | 50 | 24 | 0 | 0 / 0 / 0 |
| `pre_rms_scale` | `preRmsScale` | 64 | 38 | 24 | 0 | 0 / 0 / 0 |
| `pre_rms_apply` | `preRmsApply` | 64 | 69 | 24 | 0 | 0 / 0 / 0 |
| `pre_gemm` (`-DTILE_T=16`) | `preGemm` | 32 | 1471 | 64 | 0 | 0 / 0 / 0 |
| `pre_qk_rope_v` | `preQkRopeV` | 64 | 409 | 24 | 1 | 0 / 0 / 0 |
| `pre_att_scores` | `preAttScores` | 64 | 457 | 32 | 0 | 0 / 0 / 0 |
| `pre_att_softmax` | `preAttSoftmax` | 64 | 175 | 24 | 2 | 0 / 0 / 0 |
| `pre_att_mix` | `preAttMix` | 64 | 122 | 32 | 2 | 0 / 0 / 0 |
| `pre_x_add` | `preXAdd` | 64 | 26 | 24 | 0 | 0 / 0 / 0 |
| `pre_silu` | `preSilu` | 64 | 76 | 24 | 0 | 0 / 0 / 0 |

`pre_gemm` handles `TILE_T = 16` tokens per thread across 1 output row (`local_size_x = 32`,
1 warp/block) with `vec4`/`uvec4` wide loads (`ld.global.a64.constant.b128`) and fused `ffma.ftz`.
Group `g` maps to `rb = g / nTiles`, `tt = g % nTiles` (`nTiles = (n + 15) / 16`), so adjacent
blocks share the same 32 weight rows in H100's 50 MB L2 cache.

## Buffers

Every buffer is 16-byte aligned and 16-byte sized (`most <= 8192`, `most % 4 == 0`, `B = 64`):

- `CTRL` (320 B): `ctrl[0] = basePos`, `ctrl[1] = n`, `ctrl[2..15] = 0`, `ctrl[16..79] = Qwen.turns`
- `TOK` (256 B): `tok[0..n-1]` token IDs
- `SCALE` (256 B): 64 FP32 RMSNorm inverse scales
- `X` (`64 * hidden * 4` B): 256 KiB (0.6B) / 640 KiB (4B)
- `XN` (`64 * max(hidden, qDim, mlp) * 4` B): 768 KiB (0.6B) / 2.375 MiB (4B)
- `QKV` (`64 * qkvDim * 4` B): 1 MiB (0.6B) / 1.5 MiB (4B)
- `Q` (`64 * qDim * 4` B): 512 KiB (0.6B) / 1 MiB (4B)
- `ATT` (`64 * qDim * 4` B): 512 KiB (0.6B) / 1 MiB (4B)
- `GATEUP` (`64 * 2 * mlp * 4` B): 1.5 MiB (0.6B) / 4.75 MiB (4B)
- `H` (`64 * mlp * 4` B): 768 KiB (0.6B) / 2.375 MiB (4B)
- `TMP` (`64 * hidden * 4` B): 256 KiB (0.6B) / 640 KiB (4B)
- `S` (`64 * qHeads * most * 4` B): 32 MiB (0.6B) / 64 MiB (4B) at `most = 8192`
- `P_PRE` (`32 * (1 + 15 * layers)` B): 13,472 B (0.6B, 421 jobs) / 17,312 B (4B, 541 jobs)

## Job sequence (`1 + 15 * layers`)

With `wHead = (weights, layerBase * 4)`, `w = (weights + layerAt cfg l * 4, layerStride * 4)`,
`c = l * most * kDim`, `nTiles = (n + 15) / 16`, and `P` bound at byte offset `32 * jobIndex`:

| Job | Program | Bindings (in order) | Row of `P_PRE` | Groups |
| --- | --- | --- | --- | --- |
| 0 | `pre_embed` | `wHead P CTRL TOK X` | `hidden` | `n * hidden / 64` |
| +0 | `pre_rms_scale` | `P CTRL X SCALE` | `hidden/4, overHidden` | `1` |
| +1 | `pre_rms_apply` | `w P CTRL SCALE X XN` | `0, hidden/4` | `n * hidden / 256` |
| +2 | `pre_gemm` | `w P CTRL XN QKV` | `qkvProjOff, qkvDim, hidden/8` | `(qkvDim / 32) * nTiles` |
| +3 | `pre_qk_rope_v` | `w P CTRL QKV Q KC VC` | `qNormOff, kNormOff, c, qDim, kDim, most` | `n * qkvDim / 64` |
| +4 | `pre_att_scores` | `P CTRL Q KC S` | `c, most, kDim, qHeads, gqaLog2` | `(n * qHeads * (basePos + n) + 63) / 64` |
| +5 | `pre_att_softmax` | `P CTRL S` | `most, qHeads` | `(n * qHeads + 63) / 64` |
| +6 | `pre_att_mix` | `P CTRL S VC ATT` | `c, most, qHeads, gqaLog2` | `n * qDim / 64` |
| +7 | `pre_gemm` | `w P CTRL ATT TMP` | `oProjOff, hidden, qDim/8` | `(hidden / 32) * nTiles` |
| +8 | `pre_x_add` | `P CTRL TMP X` | `hidden/4` | `n * hidden / 256` |
| +9 | `pre_rms_scale` | `P CTRL X SCALE` | `hidden/4, overHidden` | `1` |
| +10 | `pre_rms_apply` | `w P CTRL SCALE X XN` | `postNormOff, hidden/4` | `n * hidden / 256` |
| +11 | `pre_gemm` | `w P CTRL XN GATEUP` | `mlpGateUpOff, 2*mlp, hidden/8` | `(2*mlp / 32) * nTiles` |
| +12 | `pre_silu` | `P CTRL GATEUP H` | `mlp/4` | `n * mlp / 256` |
| +13 | `pre_gemm` | `w P CTRL H TMP` | `mlpDownOff, hidden, mlp/8` | `(hidden / 32) * nTiles` |
| +14 | `pre_x_add` | `P CTRL TMP X` | `hidden/4` | `n * hidden / 256` |

## Rebuilding and verification

Inside the offline SM90 overlay VM (`lavapipe` ICD `/usr/share/vulkan/icd.d/lvp_icd.json`):

```bash
bash build.sh
VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json \
  ./prefill-vk --synth-4b --real-06b weights.bf16 ../qwen-fast/spv ../ref-0.6B.json ref-dump.json
bash nak-words.sh > nak-words.txt
```

And from the repo root:

```bash
python3 trial/nak-lean.py \
  --namespace Uniml.Model.QwenPrefillPrograms \
  --about "Zero-SLM batched prefill shaders (B = 64) for Qwen3-0.6B and Qwen3-4B (trial/qwen-prefill/)." \
  trial/qwen-prefill/nak-words.txt \
  > Uniml/Model/QwenPrefillPrograms.lean
```

Note: `preGemm` contains 1,471 instructions (5,884 `UInt32` words), so `Uniml/Model/QwenPrefillPrograms.lean` includes `set_option maxRecDepth 16384` after `open Uniml.Gpu`.
