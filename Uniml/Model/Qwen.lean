/-
Qwen3-0.6B and Qwen3-4B on the card: fused Hopper `sm_90a` prefill (`B = 256`), decode (`B = 1`),
and speculative verify (`B <= 16`).
-/
import Uniml.Gpu.Runner
import Uniml.Gpu.Copy
import Uniml.Gpu.Programs
import Uniml.Model.QwenHopperPrograms
import Uniml.Model.QwenHopperDecodePrograms
import Uniml.Model.QwenHopperMoePrograms

namespace Uniml.Model

open Kernel
open Uniml.Gpu

namespace Qwen

/-- For each of a head's 64 pairs, the angle it turns by for one position, as a fraction of a full
turn scaled by 2^32. -/
def turns1e6 : Array UInt32 := #[
  0x28be60dc, 0x20d53d40, 0x1a754bd2, 0x1552354d, 0x112e7446, 0x0dd875b9, 0x0b284683, 0x08fdb500,
  0x073ed00c, 0x05d6afb8, 0x04b47b39, 0x03ca9f2f, 0x030e2b01, 0x02764dd6, 0x01fbecf1, 0x01994ecf,
  0x0149d669, 0x0109cc08, 0x00d630c1, 0x00ac9a8c, 0x008b1762, 0x007015ee, 0x005a52c7, 0x0048c950,
  0x003aa782, 0x002f4421, 0x002616cc, 0x001eb19a, 0x0018bbfd, 0x0013ee95, 0x00100fe0, 0x000cf186,
  0x000a6e2d, 0x000867be, 0x0006c5f7, 0x0005754d, 0x00046601, 0x00038b62, 0x0002db35, 0x00024d3d,
  0x0001dad5, 0x00017ea4, 0x00013459, 0x0000f87b, 0x0000c83c, 0x0000a15c, 0x00008207, 0x000068c8,
  0x00005470, 0x0000440b, 0x000036d5, 0x00002c30, 0x0000239b, 0x00001cb2, 0x0000171f, 0x000012a2,
  0x00000f04, 0x00000c1a, 0x000009c0, 0x000007dc, 0x00000655, 0x0000051a, 0x0000041d, 0x00000350]

def turns : Array UInt32 := turns1e6

def turns5e6 : Array UInt32 := #[
  0x28be60dc, 0x200480fa, 0x19290ef1, 0x13c593b6, 0x0f8989ee, 0x0c35ab5f, 0x09983e9f, 0x078a30d4,
  0x05eccd42, 0x04a7f2c3, 0x03a8ab2d, 0x02e00ff4, 0x02426b7b, 0x01c68a26, 0x016530df, 0x0118b0fa,
  0x00dc935d, 0x00ad55c0, 0x00883639, 0x006b0a11, 0x00541d5e, 0x00421990, 0x0033f179, 0x0028d18e,
  0x00201392, 0x001934e6, 0x0013cee2, 0x000f90da, 0x000c3b6a, 0x00099cc3, 0x00078dbd, 0x0005ef97,
  0x0004aa24, 0x0003aa64, 0x0002e16a, 0x0002437c, 0x0001c760, 0x000165d9, 0x00011935, 0x0000dcfb,
  0x0000ada7, 0x00008876, 0x00006b3c, 0x00005445, 0x00004239, 0x0000340a, 0x000028e5, 0x00002023,
  0x00001941, 0x000013d8, 0x00000f98, 0x00000c41, 0x000009a1, 0x00000791, 0x000005f2, 0x000004ac,
  0x000003ac, 0x000002e3, 0x00000245, 0x000001c8, 0x00000167, 0x0000011a, 0x000000dd, 0x000000ae]

def turns1e7 : Array UInt32 := #[
  0x28be60dc, 0x1fac361c, 0x189f0a3a, 0x1323c342, 0x0ee0e778, 0x0b90e8af, 0x08fdb50a, 0x06fd4443,
  0x056ee9d0, 0x04393f55, 0x0348861f, 0x028d64d7, 0x01fbecf1, 0x018ad7f3, 0x0132f005, 0x00ee9a40,
  0x00b97b35, 0x00902fc9, 0x007015ee, 0x005721a8, 0x0043bba3, 0x0034a73b, 0x0028ee48, 0x001fd173,
  0x0018bbfd, 0x00133a44, 0x000ef266, 0x000b9e82, 0x00090847, 0x0007057c, 0x0005754d, 0x00043e37,
  0x00034c62, 0x00029065, 0x0001fe42, 0x00018ca8, 0x00013459, 0x0000efb3, 0x0000ba55, 0x000090d9,
  0x0000709a, 0x00005788, 0x0000440b, 0x000034e5, 0x0000291e, 0x00001ff7, 0x000018d9, 0x00001351,
  0x00000f04, 0x00000bac, 0x00000913, 0x0000070e, 0x0000057c, 0x00000443, 0x00000350, 0x00000293,
  0x00000201, 0x0000018e, 0x00000136, 0x000000f1, 0x000000bb, 0x00000092, 0x00000071, 0x00000058]

/-- Model-specific shape and flat weights layout. -/
structure Config where
  name : String
  layers : Nat
  hidden : Nat
  mlp : Nat
  qHeads : Nat
  kvHeads : Nat
  qLog2 : Nat
  gqaLog2 : Nat
  /-- 1 / hidden as the bits of a 32-bit float, for RMSNorm. -/
  overHidden : Nat
  weightsBytes : Nat
  weightsHash : String
  tokensHash : String
  turns : Array UInt32 := turns1e6
  hasThink : Bool := true
  layerBase : Nat := 0
  layerStride : Nat := 0
  finalNormAt : Nat := 0
  layerBaseBytes : Nat := 0
  layerStrideBytes : Nat := 0
  finalNormByteOff : Nat := 0
  lmHeadByteOff : Nat := 0
  qkvProjOff : Nat
  oProjOff : Nat
  qNormOff : Nat
  kNormOff : Nat
  postNormOff : Nat
  mlpGateUpOff : Nat := 0
  mlpDownOff : Nat := 0
  isMoeFp8 : Bool := false
  numExperts : Nat := 0
  topK : Nat := 0
  moeMlp : Nat := 0
  qkvScaleOff : Nat := 0
  oScaleOff : Nat := 0
  routerOff : Nat := 0
  expGateUpOff : Nat := 0
  expGateUpScaleOff : Nat := 0
  expDownOff : Nat := 0
  expDownScaleOff : Nat := 0

def Config.layerBaseB (c : Config) : Nat := if c.layerBaseBytes != 0 then c.layerBaseBytes else c.layerBase * 4
def Config.layerStrideB (c : Config) : Nat := if c.layerStrideBytes != 0 then c.layerStrideBytes else c.layerStride * 4
def Config.finalNormB (c : Config) : Nat := if c.finalNormByteOff != 0 then c.finalNormByteOff else c.finalNormAt * 4

def qwen3_0_6b : Config where
  name := "Qwen3-0.6B"
  layers := 28
  hidden := 1024
  mlp := 3072
  qHeads := 16
  kvHeads := 8
  qLog2 := 4
  gqaLog2 := 1
  overHidden := 0x3a800000
  weightsBytes := 1192431616
  weightsHash := "dd0a68846f5c83726e351ebd4407e8206a5c296ac75a5d73ac1f2d1a7cd6a60e"
  tokensHash := "0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a"
  layerBase := 77791232
  layerStride := 7868416
  finalNormAt := 298106880
  qkvProjOff := 1024
  oProjOff := 2098176
  qNormOff := 3146752
  kNormOff := 3147776
  postNormOff := 3148800
  mlpGateUpOff := 3149824
  mlpDownOff := 6295552

def qwen3_4b : Config where
  name := "Qwen3-4B"
  layers := 36
  hidden := 2560
  mlp := 9728
  qHeads := 32
  kvHeads := 8
  qLog2 := 5
  gqaLog2 := 2
  overHidden := 0x39cccccd
  weightsBytes := 8045436928
  weightsHash := "b71487445a0a1b44e70e706c85b6093f082452da0e3748b8b591cdb0c471359f"
  tokensHash := "0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a"
  layerBase := 194478080
  layerStride := 50468864
  finalNormAt := 2011357184
  qkvProjOff := 2048
  oProjOff := 7866368
  qNormOff := 13109248
  kNormOff := 13110272
  postNormOff := 13111296
  mlpGateUpOff := 13113344
  mlpDownOff := 38017024

def qwen3_4b_2507 : Config where
  name := "Qwen3-4B-Instruct-2507"
  layers := 36
  hidden := 2560
  mlp := 9728
  qHeads := 32
  kvHeads := 8
  qLog2 := 5
  gqaLog2 := 2
  overHidden := 0x39cccccd
  weightsBytes := 8045436928
  weightsHash := "8da964b74d8a8867d89404c3603156eb70d6ade0d64fb946b3f5d9069c8df107"
  tokensHash := "0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a"
  turns := turns5e6
  hasThink := false
  layerBase := 194478080
  layerStride := 50468864
  finalNormAt := 2011357184
  qkvProjOff := 2048
  oProjOff := 7866368
  qNormOff := 13109248
  kNormOff := 13110272
  postNormOff := 13111296
  mlpGateUpOff := 13113344
  mlpDownOff := 38017024

def qwen3_coder_30b_a3b_fp8 : Config where
  name := "Qwen3-Coder-30B-A3B-Instruct-FP8"
  layers := 48
  hidden := 2048
  mlp := 0
  qHeads := 32
  kvHeads := 4
  qLog2 := 5
  gqaLog2 := 3
  overHidden := 0x3a000000
  weightsBytes := 31175086080
  weightsHash := "f1f96a35129ca0b4f6eb6d4b5f95e601888d15da854dd44a60a5c4fb9b107d4f"
  tokensHash := "0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a"
  turns := turns1e7
  hasThink := false
  layerBaseBytes := 622329856
  layerStrideBytes := 623550464
  finalNormByteOff := 30552752128
  lmHeadByteOff := 30552756224
  qkvProjOff := 1024
  qkvScaleOff := 2622464
  oProjOff := 2623488
  oScaleOff := 4720640
  qNormOff := 4721664
  kNormOff := 4722688
  postNormOff := 4723712
  routerOff := 4724736
  expGateUpOff := 4855808
  expGateUpScaleOff := 105519104
  expDownOff := 105543680
  expDownScaleOff := 155875328
  isMoeFp8 := true
  numExperts := 128
  topK := 8
  moeMlp := 768

def known : List Config := [qwen3_0_6b, qwen3_4b, qwen3_4b_2507, qwen3_coder_30b_a3b_fp8]

def layers : Nat := qwen3_0_6b.layers
def vocabulary : Nat := 151936

/-- The flat weights file: its length, and its SHA-256 as `trial/qwen/flatten.py` printed it. -/
def weightsBytes : Nat := qwen3_0_6b.weightsBytes
def weightsHash : String := qwen3_0_6b.weightsHash

/-- The SHA-256 of the model's tokenizer as `scripts/pack-tokenizer` packs it. -/
def tokensHash : String := qwen3_0_6b.tokensHash

/-- Where a layer's tensors start in the weights, counted in 32-bit words, and the final norm's gains. -/
def layerAt (cfg : Config) (l : Nat) : Nat := cfg.layerBase + cfg.layerStride * l
def finalNormAt : Nat := qwen3_0_6b.finalNormAt

/-- The model's two end tokens, and the control words of its chat template. -/
def endOfTurn : UInt32 := 151645
def endOfText : UInt32 := 151643
def startOfTurn : UInt32 := 151644

/-- One token's fused Hopper `sm_90a` decode jobs: embed+RMS, 9 (dense) or 11 (MoE) per layer, lm_head GEMV, argmax. -/
def layerJobsOf (cfg : Config) : Nat := if cfg.isMoeFp8 then 11 else 9
def layerJobs : Nat := 9
def bodyJobsOf (cfg : Config) : Nat := 1 + layerJobsOf cfg * cfg.layers
def allJobsOf (cfg : Config) : Nat := bodyJobsOf cfg + 2

/-- A row of the table of parameters is eight numbers, and every job has a row: job `j`'s is row `j`. -/
def rowBytes : Nat := 32

/-- The job that picks the argmax over vocabulary logits (its row holds `vocab, never1, never2`). -/
def pickJobOf (cfg : Config) : Nat := bodyJobsOf cfg + 1

/-- The table of parameters for fused Hopper `sm_90a` decode jobs, one 32-byte row per job. -/
def parameters (cfg : Config) (most : Nat) (never : UInt32 × UInt32) : ByteArray := Id.run do
  let bodyJobs := bodyJobsOf cfg
  let allJobs := allJobsOf cfg
  let pickJob := pickJobOf cfg
  let qDim := cfg.qHeads * 128
  let kDim := cfg.kvHeads * 128
  let qkvDim := qDim + 2 * kDim
  let mut p := zeros (rowBytes * allJobs)
  let row (p : ByteArray) (r : Nat) (numbers : List Nat) : ByteArray := Id.run do
    let mut p := p
    let mut at_ := rowBytes * r
    for n in numbers do
      p := set32 p at_ n.toUInt32
      at_ := at_ + 4
    return p
  -- Job 0: hopper_dec_embed_rms: p[0]=layerBase (in uint32 words), p[1]=hidden, p[2]=1/hidden
  p := row p 0 [cfg.layerBaseB / 4, cfg.hidden, cfg.overHidden]
  let lj := layerJobsOf cfg
  for l in [0:cfg.layers] do
    let c := l * most * kDim
    let j := 1 + lj * l
    if cfg.isMoeFp8 then
      p := row p j [cfg.qkvProjOff, cfg.qkvScaleOff, qkvDim, cfg.hidden]
      p := row p (j + 1) [cfg.qNormOff, cfg.kNormOff, c, qDim, kDim, most]
      p := row p (j + 2) [c, most, kDim, cfg.gqaLog2]
      p := row p (j + 3) [cfg.qHeads]
      p := row p (j + 4) [cfg.oProjOff, cfg.oScaleOff, cfg.hidden, qDim]
      p := row p (j + 5) [cfg.postNormOff, cfg.hidden, cfg.overHidden]
      p := row p (j + 6) [cfg.routerOff, cfg.numExperts, cfg.hidden]
      p := row p (j + 7) [cfg.numExperts]
      p := row p (j + 8) [cfg.expGateUpOff, cfg.expGateUpScaleOff, cfg.moeMlp, cfg.hidden]
      p := row p (j + 9) [cfg.expDownOff, cfg.expDownScaleOff, cfg.hidden, cfg.moeMlp]
      p := row p (j + 10) [0, cfg.hidden, cfg.overHidden, cfg.topK]
    else
      p := row p j [cfg.qkvProjOff, qkvDim, cfg.hidden]
      p := row p (j + 1) [cfg.qNormOff, cfg.kNormOff, c, qDim, kDim, most]
      p := row p (j + 2) [c, most, kDim, cfg.gqaLog2]
      p := row p (j + 3) [cfg.qHeads]
      p := row p (j + 4) [cfg.oProjOff, cfg.hidden, qDim]
      p := row p (j + 5) [cfg.postNormOff, cfg.hidden, cfg.overHidden]
      p := row p (j + 6) [cfg.mlpGateUpOff, cfg.mlp, cfg.hidden]
      p := row p (j + 7) [cfg.mlpDownOff, cfg.hidden, cfg.mlp]
      p := row p (j + 8) [0, cfg.hidden, cfg.overHidden]
  p := row p bodyJobs [0, vocabulary, cfg.hidden]
  p := row p pickJob [vocabulary, never.1.toNat, never.2.toNat]
  return p

/-- Batched Hopper `sm_90a` prefill jobs: one fused embed+RMS job, 9 (dense) or 10 (MoE) per non-final layer,
and the final layer stops after `hopper_pre_qk_rope_v` (only `KC` and `VC` persist into decode). -/
def prefillLayerJobsOf (cfg : Config) : Nat := if cfg.isMoeFp8 then 10 else 9
def prefillLayerJobs : Nat := 9
def prefillJobsOf (cfg : Config) : Nat :=
  if cfg.layers == 0 then 0 else 1 + prefillLayerJobsOf cfg * (cfg.layers - 1) + 2

/-- Batched Hopper `sm_90a` verify jobs (`1 <= n <= 16`): dense models only. -/
def verifyJobsOf (layers : Nat) : Nat := 1 + prefillLayerJobs * layers + 2
def verifyPickJobOf (layers : Nat) : Nat := 1 + prefillLayerJobs * layers + 1

/-- Parameter table for batched speculative verify (`1 <= n <= 16`). -/
def verifyParameters (cfg : Config) (most : Nat) (never : UInt32 × UInt32) : ByteArray := Id.run do
  let total := verifyJobsOf cfg.layers
  let qDim := cfg.qHeads * 128
  let kDim := cfg.kvHeads * 128
  let qkvDim := qDim + 2 * kDim
  let mut p := zeros (rowBytes * total)
  let row (p : ByteArray) (r : Nat) (numbers : List Nat) : ByteArray := Id.run do
    let mut p := p
    let mut at_ := rowBytes * r
    for n in numbers do
      p := set32 p at_ n.toUInt32
      at_ := at_ + 4
    return p
  p := row p 0 [cfg.hidden, cfg.overHidden, cfg.layerBaseB / 4]
  for l in [0:cfg.layers] do
    let c := l * most * kDim
    let j := 1 + prefillLayerJobs * l
    p := row p j [cfg.qkvProjOff, qkvDim, cfg.hidden]
    p := row p (j + 1) [cfg.qNormOff, cfg.kNormOff, c, qDim, kDim, most]
    p := row p (j + 2) [c, most, kDim, cfg.qHeads, cfg.gqaLog2]
    p := row p (j + 3) [cfg.oProjOff, cfg.hidden, qDim]
    p := row p (j + 4) [cfg.postNormOff, cfg.hidden, cfg.overHidden]
    p := row p (j + 5) [cfg.mlpGateUpOff, 2 * cfg.mlp, cfg.hidden]
    p := row p (j + 6) [cfg.mlp]
    p := row p (j + 7) [cfg.mlpDownOff, cfg.hidden, cfg.mlp]
    p := row p (j + 8) [0, cfg.hidden, cfg.overHidden]
  let tail := 1 + prefillLayerJobs * cfg.layers
  p := row p tail [0, vocabulary, cfg.hidden]
  p := row p (tail + 1) [vocabulary, never.1.toNat, never.2.toNat]
  return p

/-- The table of parameters for fused Hopper `sm_90a` prefill jobs (`B = 256`), one 32-byte row per job. -/
def prefillParameters (cfg : Config) (most : Nat) : ByteArray := Id.run do
  let total := prefillJobsOf cfg
  let qDim := cfg.qHeads * 128
  let kDim := cfg.kvHeads * 128
  let qkvDim := qDim + 2 * kDim
  let mut p := zeros (rowBytes * total)
  let row (p : ByteArray) (r : Nat) (numbers : List Nat) : ByteArray := Id.run do
    let mut p := p
    let mut at_ := rowBytes * r
    for n in numbers do
      p := set32 p at_ n.toUInt32
      at_ := at_ + 4
    return p
  if cfg.layers == 0 then return p
  let plj := prefillLayerJobsOf cfg
  -- Job 0: hopper_pre_embed_rms: p[0]=hidden, p[1]=1/hidden, p[2]=layerBase (in uint32 words)
  p := row p 0 [cfg.hidden, cfg.overHidden, cfg.layerBaseB / 4]
  for l in [0:cfg.layers] do
    let c := l * most * kDim
    let j := 1 + plj * l
    if cfg.isMoeFp8 then
      p := row p j [cfg.qkvProjOff, cfg.qkvScaleOff, qkvDim, cfg.hidden]
      p := row p (j + 1) [cfg.qNormOff, cfg.kNormOff, c, qDim, kDim, most]
      if l + 1 < cfg.layers then
        p := row p (j + 2) [c, most, kDim, cfg.qHeads, cfg.gqaLog2]
        p := row p (j + 3) [cfg.oProjOff, cfg.oScaleOff, cfg.hidden, qDim]
        p := row p (j + 4) [cfg.postNormOff, cfg.hidden, cfg.overHidden]
        p := row p (j + 5) [cfg.routerOff, cfg.numExperts, cfg.hidden]
        p := row p (j + 6) []
        p := row p (j + 7) [cfg.expGateUpOff, cfg.expGateUpScaleOff, cfg.moeMlp, cfg.hidden]
        p := row p (j + 8) [cfg.expDownOff, cfg.expDownScaleOff, cfg.hidden, cfg.moeMlp]
        p := row p (j + 9) [0, cfg.hidden, cfg.overHidden, cfg.topK]
    else
      p := row p j [cfg.qkvProjOff, qkvDim, cfg.hidden]
      p := row p (j + 1) [cfg.qNormOff, cfg.kNormOff, c, qDim, kDim, most]
      if l + 1 < cfg.layers then
        p := row p (j + 2) [c, most, kDim, cfg.qHeads, cfg.gqaLog2]
        p := row p (j + 3) [cfg.oProjOff, cfg.hidden, qDim]
        p := row p (j + 4) [cfg.postNormOff, cfg.hidden, cfg.overHidden]
        p := row p (j + 5) [cfg.mlpGateUpOff, 2 * cfg.mlp, cfg.hidden]
        p := row p (j + 6) [cfg.mlp]
        p := row p (j + 7) [cfg.mlpDownOff, cfg.hidden, cfg.mlp]
        p := row p (j + 8) [0, cfg.hidden, cfg.overHidden]
  return p

end Qwen

/-- The model set up on a channel. -/
structure Qwen where
  /-- Which model configuration is loaded. -/
  config : Qwen.Config
  /-- How many positions the caches have room for. -/
  most : Nat
  /-- Card memory that holds the small arrays, and where the channel sees it. -/
  small : UInt64
  smallAt : UInt64
  /-- The jobs whose size goes with the position, and the group count currently written in them. -/
  scores : Array Nat
  scoreGroups : Nat := 0
  /-- How many jobs take a token in, how many more pick the next, and the `amax1` job index. -/
  body : Nat
  all : Nat
  pickJob : Nat
  /-- Baked static command lists in card memory: one token without picking, one with picking,
  the per-slot token-save copy jobs, and the per-position host-semaphore writes. -/
  bodyCmd : UInt64 × Nat
  allCmd : UInt64 × Nat
  saveCmdsAt : UInt64
  posCmdsAt : UInt64
  /-- Batched Hopper `sm_90a` prefill (`B = 256`) and speculative verify (`B <= 16`). -/
  preSmall : UInt64
  preSmallAt : UInt64
  prefillCmd : UInt64 × Nat
  verifyCmd : UInt64 × Nat
  verifyPickJob : Nat
  /-- The position of the next token to go in. -/
  position : Nat := 0
  /-- Number of isolated KV cache slots and the slot targeted by subsequent submissions. -/
  kvSlots : Nat := 1
  activeSlot : Nat := 0
  /-- One token's jobs as they were laid out: a name, the program and where it is, the groups, the arrays. -/
  plan : Array (String × Program × UInt64 × Nat × Array (UInt64 × Nat)) := #[]

namespace Qwen

/-- Where in the small arrays' card memory the guest-written arrays and batched output slots live. -/
def parametersAt : UInt64 := 0xa0000
def turnsAt : UInt64 := 0xb0000
def tokenAt : UInt64 := 0xb8000
def pickedAt : UInt64 := 0xd0000

/-- Offsets inside the batched prefill/verify control page (`preSmall`). -/
def preCtrlAt : UInt64 := 0x00000
def preTokAt : UInt64 := 0x01000
def prePickedAt : UInt64 := 0x02000
def preParamsAt : UInt64 := 0x10000
def verifyParamsAt : UInt64 := 0x20000

/-- How many tokens may be batched into one decode submission, prefill chunk size, and verify batch size. -/
def maxBatch : Nat := 64
def prefillBatch : Nat := 256
def prefillBatchOf (cfg : Config) : Nat := if cfg.isMoeFp8 then 1024 else prefillBatch
def verifyMaxBatch : Nat := 16
def scoreBucket : Nat := 256

def slotElemOff (m : Qwen) : UInt32 :=
  (m.activeSlot * m.config.layers * m.most * (m.config.kvHeads * 128)).toUInt32

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `fresh`.
set_option compiler.ownership.check false in
/-- Sets the model up: arrays in card memory, programs, job descriptions, and baked command lists.
`weights` is where the channel sees the weights; `at_` is a stretch of the channel's address space
for the arrays, with nothing else in it. `never` names up to two tokens never to pick (0xffffffff
for none). The runner's queue must be empty, and its slot table stays the model's. -/
def fresh (runner : Runner) (weights : UInt64) (at_ : UInt64) (most : Nat := 32768)
    (never : UInt32 × UInt32 := (0xffffffff, 0xffffffff)) (cfg : Config := qwen3_0_6b)
    (kvSlots : Nat := 1) : Job (Runner × Qwen) := do
  if runner.jobs != 0 then refuse "the runner has jobs queued"
  let space := runner.channel.session.space
  -- All arrays are the card's alone, in card memory, in pages of 2 MiB. The small ones share one
  -- such page, zeroed so confidential-mode writes to it are tracked cleanly.
  if most == 0 || most > 32768 || most % 4 != 0 then refuse "more positions than the arrays are laid out for"
  if kvSlots == 0 || kvSlots > 4 then refuse "invalid KV slot count"
  let qDim := cfg.qHeads * 128
  let kDim := cfg.kvHeads * 128
  let qkvDim := qDim + 2 * kDim
  let large (bytes : Nat) (va : UInt64) (zeroed : Bool := false) : Job (UInt64 × UInt64 × Nat) := do
    let card ← grab (roundUp bytes 0x200000) 0x200000 zeroed
    space.mapLarge va card bytes
    return (card, va, bytes)
  let (small, smallAt, _) ← large 0x200000 at_ true
  let within (offset bytes : Nat) : UInt64 × Nat := (smallAt + offset.toUInt64, bytes)
  -- Single-token fused Hopper sm_90a decode buffers share the 2 MiB `small` page.
  let x := within 0x00000 (cfg.hidden * 4)
  let xg := within 0x10000 (cfg.hidden * 2)
  let tmp := within 0x20000 (cfg.hidden * 4)
  let qkv := within 0x30000 (qkvDim * 4)
  let q := within 0x40000 (qDim * 4)
  let att := within 0x50000 (qDim * 2)
  let routerBuf := within 0x58000 128
  let routerLogits := within 0x58100 (cfg.numExperts * 4)
  let h := within 0x60000 (if cfg.isMoeFp8 then cfg.topK * cfg.moeMlp * 2 else cfg.mlp * 2)
  let attSplit := within 0x70000 (cfg.qHeads * 8 * 130 * 4)
  let logits := within 0x100000 (vocabulary * 4)
  let decMoeOut := within 0x1a0000 (cfg.topK * cfg.hidden * 4)
  -- BF16 KV cache (2 B/elem), spaced 8 GiB apart so 2-slot 32K caches never overlap.
  let (_, kcAt, cacheBytes) ← large (kvSlots * cfg.layers * most * kDim * 2) (at_ + 0x20000000)
  let (_, vcAt, _) ← large (kvSlots * cfg.layers * most * kDim * 2) (at_ + 0x200000000)
  -- Batched Hopper sm_90a prefill (B = 256 dense, B = 1024 MoE) and optional dense verify (B <= 16) at `at_ + 0x400000000`.
  let preBase := at_ + 0x400000000
  let preBatch := prefillBatchOf cfg
  let (preSmall, preSmallAt, _) ← large 0x200000 preBase true
  let preXBytes := preBatch * cfg.hidden * 4
  let preXnBytes := preBatch * max cfg.hidden (max qDim (if cfg.isMoeFp8 then cfg.moeMlp else cfg.mlp)) * 2
  let preQkvBytes := preBatch * qkvDim * 4
  let preQBytes := preBatch * qDim * 2
  let preAttBytes := preBatch * qDim * 2
  let preGateUpBytes := if cfg.isMoeFp8 then 0 else preBatch * 2 * cfg.mlp * 4
  let preHBytes := if cfg.isMoeFp8 then 0 else preBatch * cfg.mlp * 2
  let preTmpBytes := preBatch * cfg.hidden * 4
  let preTopkBytes := if cfg.isMoeFp8 then 131072 else 0
  let preBucketBytes := if cfg.isMoeFp8 then 131072 else 0
  let preMoeHBytes := if cfg.isMoeFp8 then preBatch * cfg.topK * cfg.moeMlp * 2 else 0
  let preMoeOutBytes := if cfg.isMoeFp8 then preBatch * cfg.topK * cfg.hidden * 4 else 0
  let preXOff := 0
  let preXnOff := roundUp (preXOff + preXBytes) 4096
  let preQkvOff := roundUp (preXnOff + preXnBytes) 4096
  let preQOff := roundUp (preQkvOff + preQkvBytes) 4096
  let preAttOff := roundUp (preQOff + preQBytes) 4096
  let preGateUpOff := roundUp (preAttOff + preAttBytes) 4096
  let preHOff := roundUp (preGateUpOff + preGateUpBytes) 4096
  let preTmpOff := roundUp (preHOff + preHBytes) 4096
  let preTopkOff := roundUp (preTmpOff + preTmpBytes) 4096
  let preBucketOff := roundUp (preTopkOff + preTopkBytes) 4096
  let preMoeHOff := roundUp (preBucketOff + preBucketBytes) 4096
  let preMoeOutOff := roundUp (preMoeHOff + preMoeHBytes) 4096
  let preActBytes := preMoeOutOff + preMoeOutBytes
  let (_, preActAt, _) ← large preActBytes (preBase + 0x08000000)
  let preLogitsBytes := if cfg.isMoeFp8 then 0 else verifyMaxBatch * vocabulary * 4
  let preLogitsAt ←
    if cfg.isMoeFp8 then pure 0
    else
      let (_, at_, _) ← large preLogitsBytes (preBase + 0x10000000)
      pure at_
  -- Dedicated 2 MiB split-K workspace for GQA-8 MoE FlashDecoding (32 qHeads x 32 splits x 130 floats = 532,480 B).
  -- Placed at `preBase + 0x20000000`, well clear of `preActAt` (ends ~`preBase + 0x10a00000`).
  let moeAttSplitBytes := if cfg.isMoeFp8 then cfg.qHeads * 32 * 130 * 4 else 0
  let moeAttSplitAt ←
    if cfg.isMoeFp8 then
      let (_, at_, _) ← large moeAttSplitBytes (preBase + 0x20000000)
      pure at_
    else pure 0
  let kc := (kcAt, cacheBytes)
  let vc := (vcAt, cacheBytes)
  let preCtrl := (preSmallAt + preCtrlAt, 320)
  let preTok := (preSmallAt + preTokAt, preBatch * 4)
  let prePicked := (preSmallAt + prePickedAt, verifyMaxBatch * 4)
  let preX := (preActAt + preXOff.toUInt64, preXBytes)
  let preXn := (preActAt + preXnOff.toUInt64, preXnBytes)
  let preQkv := (preActAt + preQkvOff.toUInt64, preQkvBytes)
  let preQ := (preActAt + preQOff.toUInt64, preQBytes)
  let preAtt := (preActAt + preAttOff.toUInt64, preAttBytes)
  let preGateUp := (preActAt + preGateUpOff.toUInt64, preGateUpBytes)
  let preH := (preActAt + preHOff.toUInt64, preHBytes)
  let preTmp := (preActAt + preTmpOff.toUInt64, preTmpBytes)
  let preTopk := (preActAt + preTopkOff.toUInt64, preTopkBytes)
  let preBucket := (preActAt + preBucketOff.toUInt64, preBucketBytes)
  let preMoeH := (preActAt + preMoeHOff.toUInt64, preMoeHBytes)
  let preMoeOut := (preActAt + preMoeOutOff.toUInt64, preMoeOutBytes)
  let preLogits := (preLogitsAt, preLogitsBytes)
  let moeAttSplit := (moeAttSplitAt, moeAttSplitBytes)
  discard <| space.flush
  -- The tables of parameters (decode, prefill, optional verify) and per-model RoPE turns.
  let table := parameters cfg most never
  for i in [0:table.size / 4] do poke (small + parametersAt + (4 * i).toUInt64) (get32 table (4 * i))
  for i in [0:16] do poke (small + turnsAt + (4 * i).toUInt64) 0
  for i in [0:cfg.turns.size] do poke (small + turnsAt + 64 + (4 * i).toUInt64) cfg.turns[i]!
  poke (small + tokenAt) 0
  let preTable := prefillParameters cfg most
  for i in [0:preTable.size / 4] do poke (preSmall + preParamsAt + (4 * i).toUInt64) (get32 preTable (4 * i))
  if !cfg.isMoeFp8 then
    let verTable := verifyParameters cfg most never
    for i in [0:verTable.size / 4] do poke (preSmall + verifyParamsAt + (4 * i).toUInt64) (get32 verTable (4 * i))
  for i in [0:16] do poke (preSmall + preCtrlAt + (4 * i).toUInt64) 0
  for i in [0:cfg.turns.size] do poke (preSmall + preCtrlAt + 64 + (4 * i).toUInt64) cfg.turns[i]!
  let wHead := (weights, cfg.layerBaseB + roundUp (cfg.hidden * 2) 4096)
  let wLmHead :=
    if cfg.lmHeadByteOff != 0 then
      (weights + cfg.lmHeadByteOff.toUInt64, roundUp (vocabulary * cfg.hidden * 2) 4096)
    else
      (weights, cfg.layerBaseB)
  let wLayer (l : Nat) : UInt64 × Nat :=
    (weights + (cfg.layerBaseB + cfg.layerStrideB * l).toUInt64, cfg.layerStrideB)
  let wNext (l : Nat) : UInt64 × Nat :=
    if l + 1 < cfg.layers then
      (weights + (cfg.layerBaseB + cfg.layerStrideB * (l + 1)).toUInt64, roundUp (cfg.hidden * 2) 4096)
    else
      (weights + cfg.finalNormB.toUInt64, roundUp (cfg.hidden * 2) 4096)
  let g := (smallAt + turnsAt, 320)
  let t := (smallAt + tokenAt, 16)
  let (r', copyCode) ← runner.load Programs.copy
  let mut r := r'
  let loadProg (r : Runner) (prog : Program) : Job (Runner × (Program × UInt64)) := do
    let (r', code) ← r.load prog
    return (r', (prog, code))
  let (r1, dEmbedRms) ← loadProg r QwenHopperDecodePrograms.hopperDecEmbedRms
  let (r2, dGemv) ← loadProg r1 QwenHopperDecodePrograms.hopperDecGemv
  let (r3, dQkRopeV) ← loadProg r2 QwenHopperDecodePrograms.hopperDecQkRopeV
  let (r4, dFlashAttSplit) ← loadProg r3 QwenHopperDecodePrograms.hopperDecFlashAttSplit
  let (r5, dFlashAttReduce) ← loadProg r4 QwenHopperDecodePrograms.hopperDecFlashAttReduce
  let (r6, dAddRms) ← loadProg r5 QwenHopperDecodePrograms.hopperDecAddRms
  let (r7, dArgmax) ← loadProg r6 QwenHopperDecodePrograms.hopperDecArgmax
  let (r8, hEmbedRms) ← loadProg r7 QwenHopperPrograms.hopperPreEmbedRms
  let (r9, hAddRms) ← loadProg r8 QwenHopperPrograms.hopperPreAddRms
  let (r10, hQkRopeV) ← loadProg r9 QwenHopperPrograms.hopperPreQkRopeV
  let (r11, hFlashAtt) ← loadProg r10 QwenHopperPrograms.hopperFlashAttPrefill
  r := r11
  let totHeads := cfg.qHeads + 2 * cfg.kvHeads
  let nTilesMax := preBatch / 64
  let mut jobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat)) := #[]
  let mut names : Array (UInt64 × String) := #[]
  let mut preJobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat)) := #[]
  let mut verJobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat)) := #[]
  let p (jobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat))) : UInt64 × Nat :=
    (smallAt + parametersAt + (rowBytes * jobs.size).toUInt64, rowBytes)
  let pp (preJobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat))) : UInt64 × Nat :=
    (preSmallAt + preParamsAt + (rowBytes * preJobs.size).toUInt64, rowBytes)
  if cfg.isMoeFp8 then
    let (ra, dFp8Gemv) ← loadProg r QwenHopperMoePrograms.hopperDecFp8Gemv
    let (rb, dRouterGemv) ← loadProg ra QwenHopperMoePrograms.hopperDecMoeRouterGemv
    let (rc, dRouterTopk) ← loadProg rb QwenHopperMoePrograms.hopperDecMoeRouterTopk
    let (rd, dGateup) ← loadProg rc QwenHopperMoePrograms.hopperDecMoeGateupSilu
    let (re, dDown) ← loadProg rd QwenHopperMoePrograms.hopperDecMoeDown
    let (rf, dRedRms) ← loadProg re QwenHopperMoePrograms.hopperDecMoeReduceAddRms
    let (rg, dMoeFlashAttSplit) ← loadProg rf QwenHopperMoePrograms.hopperDecMoeFlashAttSplit
    let (rh, dMoeFlashAttReduce) ← loadProg rg QwenHopperMoePrograms.hopperDecMoeFlashAttReduce
    let (ri, hFp8Gemm) ← loadProg rh QwenHopperMoePrograms.hopperPreFp8Gemm
    let (rj, hRouter) ← loadProg ri QwenHopperMoePrograms.hopperPreMoeRouter
    let (rk, hBucket) ← loadProg rj QwenHopperMoePrograms.hopperPreMoeBucket
    let (rl, hGateup) ← loadProg rk QwenHopperMoePrograms.hopperPreMoeGateupSilu
    let (rm, hDown) ← loadProg rl QwenHopperMoePrograms.hopperPreMoeDown
    let (rn, hRedRms) ← loadProg rm QwenHopperMoePrograms.hopperPreMoeReduceAddRms
    r := rn
    names := #[(dEmbedRms.2, "dec_embed_rms"), (dGemv.2, "dec_gemv"), (dFp8Gemv.2, "dec_fp8_gemv"),
               (dQkRopeV.2, "dec_qk_rope_v"), (dMoeFlashAttSplit.2, "dec_moe_flash_att_split"),
               (dMoeFlashAttReduce.2, "dec_moe_flash_att_reduce"), (dAddRms.2, "dec_add_rms"),
               (dRouterGemv.2, "dec_moe_router_gemv"), (dRouterTopk.2, "dec_moe_router_topk"),
               (dGateup.2, "dec_moe_gateup_silu"), (dDown.2, "dec_moe_down"),
               (dRedRms.2, "dec_moe_reduce_add_rms"), (dArgmax.2, "dec_argmax")]
    jobs := jobs.push (dEmbedRms, 1, #[wHead, p jobs, t, x, xg])
    for l in [0:cfg.layers] do
      let w := wLayer l
      jobs := jobs.push (dFp8Gemv, qkvDim / 2, #[w, p jobs, xg, qkv])
      jobs := jobs.push (dQkRopeV, totHeads / 4, #[w, p jobs, g, qkv, q, kc, vc])
      jobs := jobs.push (dMoeFlashAttSplit, cfg.kvHeads * 32, #[p jobs, g, q, kc, vc, moeAttSplit])
      jobs := jobs.push (dMoeFlashAttReduce, cfg.qHeads, #[p jobs, moeAttSplit, att])
      jobs := jobs.push (dFp8Gemv, cfg.hidden / 2, #[w, p jobs, att, tmp])
      jobs := jobs.push (dAddRms, 1, #[w, p jobs, tmp, x, xg])
      jobs := jobs.push (dRouterGemv, cfg.numExperts / 2, #[w, p jobs, xg, routerLogits])
      jobs := jobs.push (dRouterTopk, 1, #[p jobs, routerLogits, routerBuf])
      jobs := jobs.push (dGateup, (cfg.topK * cfg.moeMlp) / 4, #[w, p jobs, routerBuf, xg, h])
      jobs := jobs.push (dDown, cfg.topK * (cfg.hidden / 8), #[w, p jobs, routerBuf, h, decMoeOut])
      jobs := jobs.push (dRedRms, 1, #[wNext l, p jobs, decMoeOut, x, xg])
    jobs := jobs.push (dGemv, vocabulary / 8, #[wLmHead, p jobs, xg, logits])
    jobs := jobs.push (dArgmax, 1, #[p jobs, logits, t])
    if cfg.layers > 0 then
      preJobs := preJobs.push (hEmbedRms, preBatch, #[wHead, pp preJobs, preCtrl, preTok, preX, preXn])
      for l in [0:cfg.layers] do
        let w := wLayer l
        preJobs := preJobs.push (hFp8Gemm, (qkvDim / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preXn, preQkv])
        preJobs := preJobs.push (hQkRopeV, preBatch * totHeads / 4, #[w, pp preJobs, preCtrl, preQkv, preQ, kc, vc])
        if l + 1 < cfg.layers then
          preJobs := preJobs.push (hFlashAtt, nTilesMax * cfg.qHeads, #[pp preJobs, preCtrl, preQ, kc, vc, preAtt])
          preJobs := preJobs.push (hFp8Gemm, (cfg.hidden / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preAtt, preTmp])
          preJobs := preJobs.push (hAddRms, preBatch, #[w, pp preJobs, preCtrl, preTmp, preX, preXn])
          preJobs := preJobs.push (hRouter, preBatch, #[w, pp preJobs, preCtrl, preXn, preTopk])
          preJobs := preJobs.push (hBucket, 1, #[pp preJobs, preCtrl, preTopk, preBucket])
          preJobs := preJobs.push (hGateup, cfg.numExperts * (cfg.moeMlp / 64), #[w, pp preJobs, preCtrl, preXn, preBucket, preMoeH])
          preJobs := preJobs.push (hDown, cfg.numExperts * (cfg.hidden / 64), #[w, pp preJobs, preCtrl, preMoeH, preBucket, preMoeOut])
          preJobs := preJobs.push (hRedRms, preBatch, #[wNext l, pp preJobs, preCtrl, preMoeOut, preX, preXn])
  else
    let (ra, dGemvSilu) ← loadProg r QwenHopperDecodePrograms.hopperDecGemvSilu
    let (rb, hGemm) ← loadProg ra QwenHopperPrograms.hopperBf16GemmPrefill
    let (rc, hGemmSmall) ← loadProg rb QwenHopperPrograms.hopperBf16GemmSmalln
    let (rd, hSilu) ← loadProg rc QwenHopperPrograms.hopperPreSilu
    let (re, hArgmax) ← loadProg rd QwenHopperPrograms.hopperPreArgmax
    r := re
    names := #[(dEmbedRms.2, "dec_embed_rms"), (dGemv.2, "dec_gemv"), (dQkRopeV.2, "dec_qk_rope_v"),
               (dFlashAttSplit.2, "dec_flash_att_split"), (dFlashAttReduce.2, "dec_flash_att_reduce"),
               (dAddRms.2, "dec_add_rms"), (dGemvSilu.2, "dec_gemv_silu"), (dArgmax.2, "dec_argmax")]
    jobs := jobs.push (dEmbedRms, 1, #[wHead, p jobs, t, x, xg])
    for l in [0:cfg.layers] do
      let w := wLayer l
      jobs := jobs.push (dGemv, qkvDim / 8, #[w, p jobs, xg, qkv])
      jobs := jobs.push (dQkRopeV, totHeads / 4, #[w, p jobs, g, qkv, q, kc, vc])
      jobs := jobs.push (dFlashAttSplit, cfg.qHeads * 8, #[p jobs, g, q, kc, vc, attSplit])
      jobs := jobs.push (dFlashAttReduce, cfg.qHeads, #[p jobs, attSplit, att])
      jobs := jobs.push (dGemv, cfg.hidden / 8, #[w, p jobs, att, tmp])
      jobs := jobs.push (dAddRms, 1, #[w, p jobs, tmp, x, xg])
      jobs := jobs.push (dGemvSilu, cfg.mlp / 8, #[w, p jobs, xg, h])
      jobs := jobs.push (dGemv, cfg.hidden / 8, #[w, p jobs, h, tmp])
      jobs := jobs.push (dAddRms, 1, #[wNext l, p jobs, tmp, x, xg])
    jobs := jobs.push (dGemv, vocabulary / 8, #[wLmHead, p jobs, xg, logits])
    jobs := jobs.push (dArgmax, 1, #[p jobs, logits, t])
    if cfg.layers > 0 then
      preJobs := preJobs.push (hEmbedRms, prefillBatch, #[wHead, pp preJobs, preCtrl, preTok, preX, preXn])
      for l in [0:cfg.layers] do
        let w := wLayer l
        preJobs := preJobs.push (hGemm, (qkvDim / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preXn, preQkv])
        preJobs := preJobs.push (hQkRopeV, prefillBatch * totHeads / 4, #[w, pp preJobs, preCtrl, preQkv, preQ, kc, vc])
        if l + 1 < cfg.layers then
          preJobs := preJobs.push (hFlashAtt, nTilesMax * cfg.qHeads, #[pp preJobs, preCtrl, preQ, kc, vc, preAtt])
          preJobs := preJobs.push (hGemm, (cfg.hidden / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preAtt, preTmp])
          preJobs := preJobs.push (hAddRms, prefillBatch, #[w, pp preJobs, preCtrl, preTmp, preX, preXn])
          preJobs := preJobs.push (hGemm, (2 * cfg.mlp / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preXn, preGateUp])
          preJobs := preJobs.push (hSilu, prefillBatch * (cfg.mlp / 4) / 64, #[pp preJobs, preCtrl, preGateUp, preH])
          preJobs := preJobs.push (hGemm, (cfg.hidden / 128) * nTilesMax, #[w, pp preJobs, preCtrl, preH, preTmp])
          preJobs := preJobs.push (hAddRms, prefillBatch, #[wNext l, pp preJobs, preCtrl, preTmp, preX, preXn])
    let vp (verJobs : Array ((Program × UInt64) × Nat × Array (UInt64 × Nat))) : UInt64 × Nat :=
      (preSmallAt + verifyParamsAt + (rowBytes * verJobs.size).toUInt64, rowBytes)
    verJobs := verJobs.push (hEmbedRms, verifyMaxBatch, #[wHead, vp verJobs, preCtrl, preTok, preX, preXn])
    for l in [0:cfg.layers] do
      let w := wLayer l
      verJobs := verJobs.push (hGemmSmall, qkvDim / 64, #[w, vp verJobs, preCtrl, preXn, preQkv])
      verJobs := verJobs.push (hQkRopeV, verifyMaxBatch * totHeads / 4, #[w, vp verJobs, preCtrl, preQkv, preQ, kc, vc])
      verJobs := verJobs.push (hFlashAtt, cfg.qHeads, #[vp verJobs, preCtrl, preQ, kc, vc, preAtt])
      verJobs := verJobs.push (hGemmSmall, cfg.hidden / 64, #[w, vp verJobs, preCtrl, preAtt, preTmp])
      verJobs := verJobs.push (hAddRms, verifyMaxBatch, #[w, vp verJobs, preCtrl, preTmp, preX, preXn])
      verJobs := verJobs.push (hGemmSmall, 2 * cfg.mlp / 64, #[w, vp verJobs, preCtrl, preXn, preGateUp])
      verJobs := verJobs.push (hSilu, verifyMaxBatch * (cfg.mlp / 4) / 64, #[vp verJobs, preCtrl, preGateUp, preH])
      verJobs := verJobs.push (hGemmSmall, cfg.hidden / 64, #[w, vp verJobs, preCtrl, preH, preTmp])
      verJobs := verJobs.push (hAddRms, verifyMaxBatch, #[wNext l, vp verJobs, preCtrl, preTmp, preX, preXn])
    verJobs := verJobs.push (hGemmSmall, vocabulary / 64, #[wLmHead, vp verJobs, preCtrl, preXn, preLogits])
    verJobs := verJobs.push (hArgmax, verifyMaxBatch, #[vp verJobs, preCtrl, preLogits, prePicked])
  let body := bodyJobsOf cfg
  if jobs.size != allJobsOf cfg then
    refuse "the list of jobs is not the length the table of parameters is laid out for"
  if preJobs.size != prefillJobsOf cfg then
    refuse "the list of prefill jobs is not the length the table of parameters is laid out for"
  if !cfg.isMoeFp8 && verJobs.size != verifyJobsOf cfg.layers then
    refuse "the list of verify jobs is not the length the table of parameters is laid out for"
  if !r.bound then
    let (r', readyAt, readyWords) ← r.bake computeReady
    r ← r'.sendMany #[(readyAt, readyWords)] (watch := !(← get).carrier.isSome)
    r := { r with bound := true }
  let mut plan : Array (String × Program × UInt64 × Nat × Array (UInt64 × Nat)) := #[]
  let mut bodyWords : Array UInt32 := Array.emptyWithCapacity (body * computeLaunchWords)
  let mut allWords : Array UInt32 := Array.emptyWithCapacity (jobs.size * computeLaunchWords)
  for i in [0:jobs.size] do
    let ((program, code), groups, arrays) := jobs[i]!
    let desc ← r.placeJob i program code groups arrays
    let launch := if i == 0 then computeLaunch desc else computeLaunchFast desc
    allWords := allWords ++ launch
    if i < body then bodyWords := bodyWords ++ launch
    let name := match names.find? (fun (c, _) => c == code) with
      | some (_, s) => s
      | none => "?"
    plan := plan.push (name, program, code, groups, arrays)
  -- Per-slot copy jobs that snapshot the picked token into `pickedAt + k * 256` inside a batch.
  let mut saveWords : Array UInt32 := Array.emptyWithCapacity (maxBatch * computeLaunchWords)
  for k in [0:maxBatch] do
    let desc ← r.placeJob (jobs.size + k) Programs.copy copyCode 1
      #[(smallAt + tokenAt, 256), (smallAt + pickedAt + (k * 256).toUInt64, 256)]
    saveWords := saveWords ++ computeLaunchFast desc
  -- Batched Hopper sm_90a prefill jobs (`B = 256`), placed after `jobs.size + maxBatch`.
  let preSlotBase := jobs.size + maxBatch
  let mut prefillWords : Array UInt32 := Array.emptyWithCapacity (preJobs.size * computeLaunchWords)
  for i in [0:preJobs.size] do
    let ((program, code), groups, arrays) := preJobs[i]!
    let desc ← r.placeJob (preSlotBase + i) program code groups arrays
    let launch := if i == 0 then computeLaunch desc else computeLaunchFast desc
    prefillWords := prefillWords ++ launch
  -- Optional dense verify jobs (`1 <= n <= 16`), placed after prefill slots.
  let verSlotBase := preSlotBase + preJobs.size
  let mut verifyWords : Array UInt32 := Array.emptyWithCapacity (verJobs.size * computeLaunchWords)
  for i in [0:verJobs.size] do
    let ((program, code), groups, arrays) := verJobs[i]!
    let desc ← r.placeJob (verSlotBase + i) program code groups arrays
    let launch := if i == 0 then computeLaunch desc else computeLaunchFast desc
    verifyWords := verifyWords ++ launch
  -- Pre-baked host-semaphore writes for every position 0..most-1.
  let turnsVa := smallAt + turnsAt
  let mut posWords : Array UInt32 := Array.emptyWithCapacity (most * 6)
  for pos in [0:most] do
    posWords := posWords ++ #[commands 0 0x005c 5, turnsVa.toUInt32 &&& 0xfffffffc, (turnsVa >>> 32).toUInt32, pos.toUInt32, 0, 0x00100001]
  let (r1, bodyAt, bodyCount) ← r.bake bodyWords
  let (r2, allAt, allCount) ← r1.bake allWords
  let (r3, saveCmdsAt, _) ← r2.bake saveWords
  let (r4, posCmdsAt, _) ← r3.bake posWords
  let (r5, prefillAt, prefillCount) ← r4.bake prefillWords
  let (r6, verifyAt, verifyCount) ←
    if verJobs.isEmpty then pure (r5, 0, 0)
    else r5.bake verifyWords
  let model : Qwen := {
    config := cfg, most, small, smallAt, scores := #[], scoreGroups := 0, body, all := jobs.size,
    pickJob := pickJobOf cfg, bodyCmd := (bodyAt, bodyCount), allCmd := (allAt, allCount),
    saveCmdsAt, posCmdsAt, preSmall, preSmallAt, prefillCmd := (prefillAt, prefillCount),
    verifyCmd := (verifyAt, verifyCount), verifyPickJob := verifyPickJobOf cfg.layers,
    kvSlots, activeSlot := 0, plan
  }
  return (r6, model)

/-- Names up to two tokens the card is never to pick; 0xffffffff for none (updates decode and optional verify). -/
def never (m : Qwen) (first second : UInt32) : Job Unit := do
  poke (m.small + parametersAt + (rowBytes * m.pickJob).toUInt64 + 4) first
  poke (m.small + parametersAt + (rowBytes * m.pickJob).toUInt64 + 8) second
  if m.verifyCmd.2 > 0 then
    poke (m.preSmall + verifyParamsAt + (rowBytes * m.verifyPickJob).toUInt64 + 4) first
    poke (m.preSmall + verifyParamsAt + (rowBytes * m.verifyPickJob).toUInt64 + 8) second

/-- No-op for Hopper FlashDecoding (single-launch GQA handles any position `0..most-1`). -/
def ensureScores (m : Qwen) (_runner : Runner) (_maxPos : Nat) : Job Qwen := pure m

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `verifyBatch`.
set_option compiler.ownership.check false in
/-- Runs `tokens` (`1 <= tokens.size <= 16`) through all layers + final RMSNorm + `lm_head` + argmax
in one Hopper `sm_90a` `WGMMA` pass, advancing `m.position` by `tokens.size` and returning the model's
greedy next-token prediction after each input token `[p_0, ..., p_{n-1}]`. -/
def verifyBatch (m : Qwen) (runner : Runner) (copier : Option Copier) (tokens : Array UInt32) :
    Job (Runner × Option Copier × Qwen × Array UInt32) := do
  if tokens.isEmpty || tokens.size > verifyMaxBatch then
    refuse s!"verifyBatch expects 1..{verifyMaxBatch} tokens, got {tokens.size}"
  if m.position + tokens.size > m.most then refuse "no room left in the model's caches"
  for id in tokens do
    if id.toNat ≥ vocabulary then refuse "a token the model does not have"
  let hidden := (← get).carrier.isSome
  let ctrlVa := m.preSmallAt + preCtrlAt
  let tokVa := m.preSmallAt + preTokAt
  let sem (va : UInt64) (val : UInt32) : Array UInt32 :=
    #[commands 0 0x005c 5, va.toUInt32 &&& 0xfffffffc, (va >>> 32).toUInt32, val, 0, 0x00100001]
  let n := tokens.size
  let mut scratch : Array UInt32 := Array.emptyWithCapacity ((3 + n) * 6)
  scratch := scratch ++ sem ctrlVa m.position.toUInt32
  scratch := scratch ++ sem (ctrlVa + 4) n.toUInt32
  scratch := scratch ++ sem (ctrlVa + 8) m.slotElemOff
  for i in [0:n] do
    scratch := scratch ++ sem (tokVa + (4 * i).toUInt64) tokens[i]!
  let lists : Array (UInt64 × Nat) := #[(runner.base + Runner.listAt, scratch.size), m.verifyCmd]
  let mut runner ← runner.sendMany lists scratch (watch := !hidden)
  let mut copier := copier
  let brought ←
    if hidden then
      let some c := copier | refuse "confidential mode requires a copy engine"
      let t0 ← Hw.ticks
      let (c, bytes) ← c.bring (m.preSmallAt + prePickedAt) (verifyMaxBatch * 4)
        (after := some (runner.base + Runner.markAt, runner.mark)) (ms := 20000)
      let dt := (← Hw.ticks) - t0
      runner := { runner with spent := #[runner.spent[0]!, runner.spent[1]!, runner.spent[2]! + dt] }
      copier := some c
      pure bytes
    else
      let mut out := ByteArray.emptyWithCapacity (verifyMaxBatch * 4)
      for i in [0:verifyMaxBatch] do out := push32 out (← peek (m.preSmall + prePickedAt + (4 * i).toUInt64))
      pure out
  let mut preds : Array UInt32 := Array.emptyWithCapacity n
  for i in [0:n] do preds := preds.push (get32 brought (4 * i))
  return (runner, copier, { m with position := m.position + n }, preds)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `promptPrefill`.
set_option compiler.ownership.check false in
/-- Ingests `tokens` into the KV cache in batched Hopper `sm_90a` chunks of up to `prefillBatch` (`256`),
chaining chunks into a single `sendMany` + single CC copy-engine fence (splitting only when scratch
bytes approach `0x1e000` or command list count approaches `3800`). -/
def promptPrefill (m : Qwen) (runner : Runner) (copier : Option Copier) (tokens : Array UInt32) :
    Job (Runner × Option Copier × Qwen) := do
  if tokens.isEmpty then return (runner, copier, m)
  if m.position + tokens.size > m.most then refuse "no room left in the model's caches"
  for id in tokens do
    if id.toNat ≥ vocabulary then refuse "a token the model does not have"
  let hidden := (← get).carrier.isSome
  let ctrlVa := m.preSmallAt + preCtrlAt
  let tokVa := m.preSmallAt + preTokAt
  let sem (va : UInt64) (val : UInt32) : Array UInt32 :=
    #[commands 0 0x005c 5, va.toUInt32 &&& 0xfffffffc, (va >>> 32).toUInt32, val, 0, 0x00100001]
  let mut m := m
  let mut runner := runner
  let mut copier := copier
  let mut offset := 0
  let maxScratchWords := 0x1e000 / 4
  let maxLists := 3800
  let mut scratch : Array UInt32 := #[]
  let mut lists : Array (UInt64 × Nat) := #[]
  let flush := fun (runner : Runner) (copier : Option Copier) (lists : Array (UInt64 × Nat)) (scratch : Array UInt32) => do
    if lists.isEmpty then return (runner, copier)
    let mut runner ← runner.sendMany lists scratch (watch := !hidden)
    let mut copier := copier
    if hidden then
      let some c := copier | refuse "confidential mode requires a copy engine"
      let t0 ← Hw.ticks
      let (c, _) ← c.bring c.sentinelAt 32 (after := some (runner.base + Runner.markAt, runner.mark)) (ms := 20000)
      let dt := (← Hw.ticks) - t0
      runner := { runner with spent := #[runner.spent[0]!, runner.spent[1]!, runner.spent[2]! + dt] }
      copier := some c
    return (runner, copier)
  let preBatch := prefillBatchOf m.config
  for _ in [0:(tokens.size + preBatch - 1) / preBatch] do
    if offset ≥ tokens.size then break
    let take := min preBatch (tokens.size - offset)
    let needWords := (3 + take) * 6
    if !lists.isEmpty && (scratch.size + needWords > maxScratchWords || lists.size + 2 > maxLists) then
      let (r', c') ← flush runner copier lists scratch
      runner := r'
      copier := c'
      scratch := #[]
      lists := #[]
    let basePos := m.position
    let startOff := (scratch.size * 4).toUInt64
    scratch := scratch ++ sem ctrlVa basePos.toUInt32
    scratch := scratch ++ sem (ctrlVa + 4) take.toUInt32
    scratch := scratch ++ sem (ctrlVa + 8) m.slotElemOff
    for i in [0:take] do
      scratch := scratch ++ sem (tokVa + (4 * i).toUInt64) tokens[offset + i]!
    lists := lists.push (runner.base + Runner.listAt + startOff, needWords)
    lists := lists.push m.prefillCmd
    m := { m with position := basePos + take }
    offset := offset + take
  let (r', c') ← flush runner copier lists scratch
  return (r', c', m)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `draftBatch`.
set_option compiler.ownership.check false in
/-- Feeds `feed` (`1..2` tokens) and autoregressively drafts `draftK` total tokens (`draftK >= 1`,
`draftK <= maxBatch`) in ONE single `sendMany` + ONE single CC copy-engine `bring`.
Advances `m.position` by `feed.size + draftK - 1`. -/
def draftBatch (m : Qwen) (runner : Runner) (copier : Option Copier)
    (feed : Array UInt32) (draftK : Nat) :
    Job (Runner × Option Copier × Qwen × Array UInt32) := do
  if feed.isEmpty || draftK == 0 || draftK > maxBatch then
    refuse "draftBatch expects non-empty feed and 1..64 draftK"
  let advance := feed.size + draftK - 1
  if m.position + advance > m.most then refuse "no room left in the model's caches"
  for id in feed do
    if id.toNat ≥ vocabulary then refuse "a token the model does not have"
  let hidden := (← get).carrier.isSome
  let tokenVa := m.smallAt + tokenAt
  let turnsVa := m.smallAt + turnsAt
  let mut scratch : Array UInt32 := Array.emptyWithCapacity ((1 + feed.size) * 6)
  let mut lists : Array (UInt64 × Nat) := Array.emptyWithCapacity (1 + feed.size * 3 + draftK * 3)
  scratch := scratch ++ #[commands 0 0x005c 5, (turnsVa + 4).toUInt32 &&& 0xfffffffc, ((turnsVa + 4) >>> 32).toUInt32, m.slotElemOff, 0, 0x00100001]
  lists := lists.push (runner.base + Runner.listAt, 6)
  let basePos := m.position
  for i in [0:feed.size] do
    scratch := scratch ++ #[commands 0 0x005c 5, tokenVa.toUInt32 &&& 0xfffffffc, (tokenVa >>> 32).toUInt32, feed[i]!, 0, 0x00100001]
    lists := lists.push (m.posCmdsAt + ((basePos + i) * 24).toUInt64, 6)
    lists := lists.push (runner.base + Runner.listAt + ((i + 1) * 24).toUInt64, 6)
    let isLastFeed := i + 1 == feed.size
    lists := lists.push (if isLastFeed then m.allCmd else m.bodyCmd)
    if isLastFeed then
      lists := lists.push (m.saveCmdsAt, 6)
  for k in [1:draftK] do
    lists := lists.push (m.posCmdsAt + ((basePos + feed.size - 1 + k) * 24).toUInt64, 6)
    lists := lists.push m.allCmd
    lists := lists.push (m.saveCmdsAt + (k * 24).toUInt64, 6)
  let mut runner ← runner.sendMany lists scratch (watch := !hidden)
  let mut copier := copier
  let mut drafts : Array UInt32 := Array.emptyWithCapacity draftK
  if hidden then
    let some c := copier | refuse "confidential mode requires a copy engine"
    let t0 ← Hw.ticks
    let (c, brought) ← c.bring (m.smallAt + pickedAt) (draftK * 256)
      (after := some (runner.base + Runner.markAt, runner.mark)) (ms := 20000)
    let dt := (← Hw.ticks) - t0
    runner := { runner with spent := #[runner.spent[0]!, runner.spent[1]!, runner.spent[2]! + dt] }
    copier := some c
    for k in [0:draftK] do drafts := drafts.push (get32 brought (k * 256))
  else
    for k in [0:draftK] do drafts := drafts.push (← peek (m.small + pickedAt + (k * 256).toUInt64))
  return (runner, copier, { m with position := basePos + advance }, drafts)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `promptFirst`.
set_option compiler.ownership.check false in
/-- Ingests `prompt` (via batched `B = 64` prefill for `prompt.size > 4`, then single-token decode on
the final token) and returns the first picked token. -/
def promptFirst (m : Qwen) (runner : Runner) (copier : Option Copier) (prompt : Array UInt32) :
    Job (Runner × Option Copier × Qwen × UInt32) := do
  if prompt.isEmpty then refuse "an empty prompt"
  if m.position + prompt.size > m.most then refuse "no room left in the model's caches"
  for id in prompt do
    if id.toNat ≥ vocabulary then refuse "a token the model does not have"
  let mut runner := runner
  let mut copier := copier
  let mut m := m
  let tail ←
    if prompt.size > 4 && m.prefillCmd.2 > 0 then
      let (r', c', m') ← m.promptPrefill runner copier (prompt.extract 0 (prompt.size - 1))
      runner := r'
      copier := c'
      m := m'
      pure #[prompt[prompt.size - 1]!]
    else
      pure prompt
  m ← m.ensureScores runner (m.position + tail.size - 1)
  let tokenVa := m.smallAt + tokenAt
  let turnsVa := m.smallAt + turnsAt
  let hidden := (← get).carrier.isSome
  -- Keep each submission's command-list count <= 4000 (ring has 4096 entries).
  let chunkMax : Nat := 1300
  let mut offset := 0
  let mut firstPicked : UInt32 := 0
  for _ in [0:tail.size / chunkMax + 1] do
    if offset ≥ tail.size then break
    let take := min chunkMax (tail.size - offset)
    let isLast := offset + take == tail.size
    let mut scratch : Array UInt32 := Array.emptyWithCapacity ((1 + take) * 6)
    let mut lists : Array (UInt64 × Nat) := Array.emptyWithCapacity (1 + take * 3 + (if isLast then 1 else 0))
    scratch := scratch ++ #[commands 0 0x005c 5, (turnsVa + 4).toUInt32 &&& 0xfffffffc, ((turnsVa + 4) >>> 32).toUInt32, m.slotElemOff, 0, 0x00100001]
    lists := lists.push (runner.base + Runner.listAt, 6)
    for i in [0:take] do
      scratch := scratch ++ #[commands 0 0x005c 5, tokenVa.toUInt32 &&& 0xfffffffc, (tokenVa >>> 32).toUInt32, tail[offset + i]!, 0, 0x00100001]
      lists := lists.push (m.posCmdsAt + ((m.position + i) * 24).toUInt64, 6)
      lists := lists.push (runner.base + Runner.listAt + ((i + 1) * 24).toUInt64, 6)
      lists := lists.push (if isLast && i + 1 == take then m.allCmd else m.bodyCmd)
    if isLast then
      lists := lists.push (m.saveCmdsAt, 6)
    runner ← runner.sendMany lists scratch (watch := !hidden)
    m := { m with position := m.position + take }
    offset := offset + take
    if hidden then
      let some c := copier | refuse "confidential mode requires a copy engine"
      let t0 ← Hw.ticks
      let (c, brought) ← c.bring (m.smallAt + pickedAt) 32 (after := some (runner.base + Runner.markAt, runner.mark)) (ms := 20000)
      let dt := (← Hw.ticks) - t0
      runner := { runner with spent := #[runner.spent[0]!, runner.spent[1]!, runner.spent[2]! + dt] }
      copier := some c
      if isLast then firstPicked := get32 brought 0
    else if isLast then
      firstPicked ← peek (m.small + pickedAt)
  return (runner, copier, m, firstPicked)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` on `forIn'.loop` in `generateMore`.
set_option compiler.ownership.check false in
/-- Generates up to `count` more tokens in batches of at most `batch`, stopping early when `stop`
holds on a picked token (that token is not returned). Returns `(runner, copier, model, out, stopped, lastTok)`
where `m.position` is rewound past any speculative tokens after `stop`, and `lastTok` (when `!stopped`)
is the last predicted token that has not yet been fed into the KV cache. -/
def generateMore (m : Qwen) (runner : Runner) (copier : Option Copier) (count : Nat)
    (stop : UInt32 → Bool) (batch : Nat := maxBatch) :
    Job (Runner × Option Copier × Qwen × Array UInt32 × Bool × Option UInt32) := do
  let hidden := (← get).carrier.isSome
  let stepBatch := max 1 (min batch maxBatch)
  let mut m := m
  let mut runner := runner
  let mut copier := copier
  let mut out : Array UInt32 := Array.emptyWithCapacity count
  let mut stopped := false
  let mut lastTok : Option UInt32 := none
  for _ in [0:count / stepBatch + 1] do
    if out.size ≥ count then break
    let left := count - out.size
    if m.position ≥ m.most then refuse "no room left in the model's caches"
    let b := min left (min stepBatch (m.most - m.position))
    m ← m.ensureScores runner (m.position + b - 1)
    let turnsVa := m.smallAt + turnsAt
    let scratch : Array UInt32 :=
      #[commands 0 0x005c 5, (turnsVa + 4).toUInt32 &&& 0xfffffffc, ((turnsVa + 4) >>> 32).toUInt32, m.slotElemOff, 0, 0x00100001]
    let mut lists : Array (UInt64 × Nat) := Array.emptyWithCapacity (1 + b * 3)
    lists := lists.push (runner.base + Runner.listAt, 6)
    for k in [0:b] do
      lists := lists.push (m.posCmdsAt + ((m.position + k) * 24).toUInt64, 6)
      lists := lists.push m.allCmd
      lists := lists.push (m.saveCmdsAt + (k * 24).toUInt64, 6)
    runner ← runner.sendMany lists scratch (watch := !hidden)
    let mut picked : Array UInt32 := Array.emptyWithCapacity b
    if hidden then
      let some c := copier | refuse "confidential mode requires a copy engine"
      let t0 ← Hw.ticks
      let (c, brought) ← c.bring (m.smallAt + pickedAt) (b * 256) (after := some (runner.base + Runner.markAt, runner.mark)) (ms := 20000)
      let dt := (← Hw.ticks) - t0
      runner := { runner with spent := #[runner.spent[0]!, runner.spent[1]!, runner.spent[2]! + dt] }
      copier := some c
      for k in [0:b] do picked := picked.push (get32 brought (k * 256))
    else
      for k in [0:b] do picked := picked.push (← peek (m.small + pickedAt + (k * 256).toUInt64))
    let batchStart := m.position
    let mut stopAt : Option Nat := none
    for j in [0:b] do
      let tok := picked[j]!
      if stop tok then
        stopAt := some j
        break
      out := out.push tok
    match stopAt with
    | some j =>
      -- Step `j` fed the previous token at `batchStart + j` and predicted `picked[j]`;
      -- steps `j+1..b-1` wrote speculative KV entries past the stop token.
      m := { m with position := batchStart + j + 1 }
      stopped := true
      lastTok := none
      break
    | none =>
      m := { m with position := batchStart + b }
      lastTok := picked[b - 1]?
  return (runner, copier, m, out, stopped, lastTok)

/-- How long each kind of job takes: the first thirteen of a token and the last five, each sent `times`
times over in one sending, as position `position` would have it. Returns a line for each, in
hundredths of a microsecond a job by the processor's count (`ticksAMilli` of them to a millisecond).
The model's own slots are put back after. What is in the arrays afterwards is not an answer to
anything. -/
def profile (m : Qwen) (runner : Runner) (position times : Nat) (ticksAMilli : UInt64) : Job (Runner × String) := do
  poke (m.small + turnsAt) position.toUInt32
  let mut r := { runner with queued := #[], jobs := 0, lead := 0 }
  let mut told := ""
  for k in (List.range (1 + layerJobsOf m.config)) ++ (List.range (m.all - m.body)).map (· + m.body) do
    let (name, program, code, groups, arrays) := m.plan[k]!
    let groups := if m.scores.contains k then ((position + 1) * m.config.qHeads + 63) / 64 else groups
    for _ in [0:times] do r ← r.add program code groups arrays
    let before ← Hw.ticks
    r ← r.go
    let took := (← Hw.ticks) - before
    let hundredths := took * 100000 / (max ticksAMilli 1) / times.toUInt64
    told := told ++ s!"{k} {name} x{groups}: {hundredths / 100}.{hundredths % 100 / 10}{hundredths % 10} microseconds\n"
  for i in [0:m.plan.size] do
    let (_, program, code, groups, arrays) := m.plan[i]!
    let groups := if m.scores.contains i then m.scoreGroups else groups
    discard <| r.placeJob i program code groups arrays
  return (r, told)

-- TODO(lean4#12): remove once `OwnershipCheck.lean` handles compiler-inferred `@*` tuple merges in `answer`.
set_option compiler.ownership.check false in
/-- Takes `prompt` in and returns the tokens the card picks after it: `count` of them, or fewer when
`stop` says a picked token ends the answer (that token is not returned). -/
def answer (m : Qwen) (runner : Runner) (copier : Option Copier) (prompt : Array UInt32)
    (count : Nat) (stop : UInt32 → Bool) (batch : Nat := maxBatch) :
    Job (Runner × Option Copier × Qwen × Array UInt32) := do
  let (runner, copier, m, first) ← m.promptFirst runner copier prompt
  if count == 0 || stop first then return (runner, copier, m, #[])
  if count == 1 then return (runner, copier, m, #[first])
  let (runner, copier, m, rest, _, _) ← m.generateMore runner copier (count - 1) stop batch
  return (runner, copier, m, #[first] ++ rest)

end Qwen

end Uniml.Model
