// Super-tuned Hopper sm_90a kernels for uniml Qwen3-0.6B and Qwen3-4B prefill & batched verify.
// Compiled offline with: nvcc -arch=sm_90a -cubin -O3 -Xptxas=-v qwen_hopper.cu -o qwen_hopper.cubin
// Zero CUDA runtime, zero NVIDIA driver, zero local/stack spills, zero relocations.
// All kernel arguments are 64-bit GPU virtual addresses (contiguous at c[0x0][0x210]).
#include <stdint.h>
#include <math.h>

__device__ __forceinline__ uint32_t smem_addr(const void* ptr) {
  return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

__device__ __forceinline__ float bf16_to_f32(uint16_t u) {
  return __uint_as_float(static_cast<uint32_t>(u) << 16);
}

__device__ __forceinline__ uint16_t f32_to_bf16(float x) {
  uint16_t r;
  asm volatile("cvt.rn.bf16.f32 %0, %1;\n" : "=h"(r) : "f"(x));
  return r;
}

__device__ __forceinline__ uint32_t f32x2_to_bf16x2(float a, float b) {
  uint32_t r;
  // cvt.rn.bf16x2.f32 dst, src_hi, src_lo -> low 16 bits = src_lo (a), high 16 bits = src_hi (b)
  asm volatile("cvt.rn.bf16x2.f32 %0, %1, %2;\n" : "=r"(r) : "f"(b), "f"(a));
  return r;
}

__device__ __forceinline__ float fast_exp2(float x) {
  float r;
  asm volatile("ex2.approx.ftz.f32 %0, %1;\n" : "=f"(r) : "f"(x));
  return r;
}

__device__ __forceinline__ float fast_rsqrt(float x) {
  float r;
  asm volatile("rsqrt.approx.ftz.f32 %0, %1;\n" : "=f"(r) : "f"(x));
  return r;
}

// 128B-swizzled Hopper WGMMA shared memory descriptor (K-major, 64 bf16/row = 128B, 8 rows = 1024B).
__device__ __forceinline__ uint64_t make_gmma_desc_sw128(uint32_t smem_byte_addr) {
  uint64_t start = static_cast<uint64_t>((smem_byte_addr & 0x3ffffu) >> 4);
  uint64_t lbo = 16ull >> 4;
  uint64_t sbo = 1024ull >> 4;
  uint64_t layout_type = 1ull; // 128B swizzle
  return start | (lbo << 16) | (sbo << 32) | (layout_type << 62);
}

__device__ __forceinline__ void cp_async_cg_16(uint32_t smem_dst, const void* gmem_src) {
  asm volatile("cp.async.cg.shared.global [%0], [%1], 16;\n" :: "r"(smem_dst), "l"(gmem_src));
}

__device__ __forceinline__ void cp_async_cg_16_pred(uint32_t smem_dst, const void* gmem_src, int src_size) {
  asm volatile("cp.async.cg.shared.global [%0], [%1], 16, %2;\n" :: "r"(smem_dst), "l"(gmem_src), "r"(src_size));
}

__device__ __forceinline__ void cp_async_commit() {
  asm volatile("cp.async.commit_group;\n" ::: "memory");
}

template <int N>
__device__ __forceinline__ void cp_async_wait() {
  asm volatile("cp.async.wait_group %0;\n" :: "n"(N) : "memory");
}

__device__ __forceinline__ void wgmma_m64n64k16_bf16(float d[32], uint64_t descA, uint64_t descB) {
  asm volatile(
    "wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16 "
    "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"
    "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, "
    "%32, %33, 1, 1, 1, 0, 0;\n"
    : "+f"(d[0]),  "+f"(d[1]),  "+f"(d[2]),  "+f"(d[3]),
      "+f"(d[4]),  "+f"(d[5]),  "+f"(d[6]),  "+f"(d[7]),
      "+f"(d[8]),  "+f"(d[9]),  "+f"(d[10]), "+f"(d[11]),
      "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15]),
      "+f"(d[16]), "+f"(d[17]), "+f"(d[18]), "+f"(d[19]),
      "+f"(d[20]), "+f"(d[21]), "+f"(d[22]), "+f"(d[23]),
      "+f"(d[24]), "+f"(d[25]), "+f"(d[26]), "+f"(d[27]),
      "+f"(d[28]), "+f"(d[29]), "+f"(d[30]), "+f"(d[31])
    : "l"(descA), "l"(descB)
  );
}

__device__ __forceinline__ void wgmma_m64n16k16_bf16(float d[8], uint64_t descA, uint64_t descB) {
  asm volatile(
    "wgmma.mma_async.sync.aligned.m64n16k16.f32.bf16.bf16 "
    "{%0,%1,%2,%3,%4,%5,%6,%7}, "
    "%8, %9, 1, 1, 1, 0, 0;\n"
    : "+f"(d[0]), "+f"(d[1]), "+f"(d[2]), "+f"(d[3]),
      "+f"(d[4]), "+f"(d[5]), "+f"(d[6]), "+f"(d[7])
    : "l"(descA), "l"(descB)
  );
}

__device__ __forceinline__ void wgmma_fence() {
  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");
}

__device__ __forceinline__ void wgmma_commit() {
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
}

template <int N>
__device__ __forceinline__ void wgmma_wait() {
  asm volatile("wgmma.wait_group.sync.aligned %0;\n" :: "n"(N) : "memory");
}

__device__ __forceinline__ float warp_sum(float v) {
  #pragma unroll
  for (int off = 16; off > 0; off >>= 1) v += __shfl_xor_sync(0xffffffffu, v, off);
  return v;
}

__device__ __forceinline__ float block_sum_256(float v, float smem[8]) {
  uint32_t lane = threadIdx.x & 31u;
  uint32_t warp = threadIdx.x >> 5;
  v = warp_sum(v);
  if (lane == 0u) smem[warp] = v;
  __syncthreads();
  float total = (warp == 0u) ? ((lane < 8u) ? smem[lane] : 0.0f) : 0.0f;
  if (warp == 0u) {
    total = warp_sum(total);
    if (lane == 0u) smem[0] = total;
  }
  __syncthreads();
  return smem[0];
}

// ============================================================================
// 1. hopper_pre_embed_rms: embed BF16 -> FP32 preX + RMSNorm -> BF16 preXn
//    p[0] = hidden, p[1] = bits(1/hidden), p[2] = layerBase (in uint32 words in wHead)
//    grid = prefillBatch (256), block = 256 (1 CTA per token)
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_embed_rms(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t tok_va,
    uint64_t x_va, uint64_t xn_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  uint32_t hidden = p[0];
  float inv_h = __uint_as_float(p[1]);
  uint32_t norm_word_off = p[2];
  const uint16_t* w = reinterpret_cast<const uint16_t*>(w_va);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(norm_word_off) << 2));
  const uint32_t* tok = reinterpret_cast<const uint32_t*>(tok_va);
  float* gX = reinterpret_cast<float*>(x_va) + static_cast<uint64_t>(t) * hidden;
  uint16_t* gXn = reinterpret_cast<uint16_t*>(xn_va) + static_cast<uint64_t>(t) * hidden;
  const uint16_t* emb = w + static_cast<uint64_t>(tok[t]) * hidden;

  uint32_t tid = threadIdx.x;
  float e = 0.0f;
  for (uint32_t i = tid * 2u; i < hidden; i += 512u) {
    uint32_t pk = *reinterpret_cast<const uint32_t*>(emb + i);
    float v0 = bf16_to_f32(static_cast<uint16_t>(pk));
    float v1 = bf16_to_f32(static_cast<uint16_t>(pk >> 16));
    *reinterpret_cast<float2*>(gX + i) = make_float2(v0, v1);
    e = fmaf(v0, v0, e);
    e = fmaf(v1, v1, e);
  }
  float total = block_sum_256(e, ssum);
  float scale = fast_rsqrt(total * inv_h + 1e-6f);
  for (uint32_t i = tid * 2u; i < hidden; i += 512u) {
    float2 xv = *reinterpret_cast<const float2*>(gX + i);
    uint32_t gp = *reinterpret_cast<const uint32_t*>(gain + i);
    float y0 = xv.x * scale * bf16_to_f32(static_cast<uint16_t>(gp));
    float y1 = xv.y * scale * bf16_to_f32(static_cast<uint16_t>(gp >> 16));
    *reinterpret_cast<uint32_t*>(gXn + i) = f32x2_to_bf16x2(y0, y1);
  }
}

// ============================================================================
// 2. hopper_pre_add_rms: preX += preTmp; preXn = bf16(rmsnorm(preX) * gain)
//    p[0] = normOff (in uint32 words in w), p[1] = hidden, p[2] = bits(1/hidden)
//    grid = prefillBatch (256), block = 256 (1 CTA per token)
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_add_rms(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t tmp_va,
    uint64_t x_va, uint64_t xn_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  uint32_t norm_off = p[0];
  uint32_t hidden = p[1];
  float inv_h = __uint_as_float(p[2]);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(norm_off) << 2));
  const float* gTmp = reinterpret_cast<const float*>(tmp_va) + static_cast<uint64_t>(t) * hidden;
  float* gX = reinterpret_cast<float*>(x_va) + static_cast<uint64_t>(t) * hidden;
  uint16_t* gXn = reinterpret_cast<uint16_t*>(xn_va) + static_cast<uint64_t>(t) * hidden;

  uint32_t tid = threadIdx.x;
  float e = 0.0f;
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    float4 tv = *reinterpret_cast<const float4*>(gTmp + i);
    xv.x += tv.x; xv.y += tv.y; xv.z += tv.z; xv.w += tv.w;
    *reinterpret_cast<float4*>(gX + i) = xv;
    e = fmaf(xv.x, xv.x, e);
    e = fmaf(xv.y, xv.y, e);
    e = fmaf(xv.z, xv.z, e);
    e = fmaf(xv.w, xv.w, e);
  }
  float total = block_sum_256(e, ssum);
  float scale = fast_rsqrt(total * inv_h + 1e-6f);
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    uint2 gp = *reinterpret_cast<const uint2*>(gain + i);
    float y0 = xv.x * scale * bf16_to_f32(static_cast<uint16_t>(gp.x));
    float y1 = xv.y * scale * bf16_to_f32(static_cast<uint16_t>(gp.x >> 16));
    float y2 = xv.z * scale * bf16_to_f32(static_cast<uint16_t>(gp.y));
    float y3 = xv.w * scale * bf16_to_f32(static_cast<uint16_t>(gp.y >> 16));
    *reinterpret_cast<uint2*>(gXn + i) = make_uint2(f32x2_to_bf16x2(y0, y1), f32x2_to_bf16x2(y2, y3));
  }
}

// ============================================================================
// 3. hopper_pre_final_rms: preXn = bf16(rmsnorm(preX) * wFinal)
//    p[0] = hidden, p[1] = bits(1/hidden)
//    grid = 64 (or n <= 16 for verify), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_final_rms(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t x_va, uint64_t xn_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  uint32_t hidden = p[0];
  float inv_h = __uint_as_float(p[1]);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va);
  const float* gX = reinterpret_cast<const float*>(x_va) + static_cast<uint64_t>(t) * hidden;
  uint16_t* gXn = reinterpret_cast<uint16_t*>(xn_va) + static_cast<uint64_t>(t) * hidden;

  uint32_t tid = threadIdx.x;
  float e = 0.0f;
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    e = fmaf(xv.x, xv.x, e);
    e = fmaf(xv.y, xv.y, e);
    e = fmaf(xv.z, xv.z, e);
    e = fmaf(xv.w, xv.w, e);
  }
  float total = block_sum_256(e, ssum);
  float scale = fast_rsqrt(total * inv_h + 1e-6f);
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    uint2 gp = *reinterpret_cast<const uint2*>(gain + i);
    float y0 = xv.x * scale * bf16_to_f32(static_cast<uint16_t>(gp.x));
    float y1 = xv.y * scale * bf16_to_f32(static_cast<uint16_t>(gp.x >> 16));
    float y2 = xv.z * scale * bf16_to_f32(static_cast<uint16_t>(gp.y));
    float y3 = xv.w * scale * bf16_to_f32(static_cast<uint16_t>(gp.y >> 16));
    *reinterpret_cast<uint2*>(gXn + i) = make_uint2(f32x2_to_bf16x2(y0, y1), f32x2_to_bf16x2(y2, y3));
  }
}

// ============================================================================
// 4. hopper_bf16_gemm_prefill: Y_fp32[n, M] = X_bf16[n, K] @ W_bf16[M, K]^T
//    BM=128 (2 warpgroups x 64), BN=64 tokens, BK=64, 3-stage cp.async.cg + 128B swizzle.
//    M and K must be multiples of 128.
//    p[0] = wOff (uint32 words), p[1] = M, p[2] = K
//    grid = (M / 128) * (prefillBatch / 64), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_bf16_gemm_prefill(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t x_va, uint64_t y_va) {
  constexpr uint32_t BM = 128;
  constexpr uint32_t BN = 64;
  constexpr uint32_t BK = 64;
  constexpr uint32_t STAGES = 3;
  constexpr uint32_t W_STAGE_BYTES = BM * BK * 2; // 16 KiB
  constexpr uint32_t X_STAGE_BYTES = BN * BK * 2; // 8 KiB

  __shared__ __align__(1024) uint16_t sW[STAGES * BM * BK]; // 48 KiB
  __shared__ __align__(1024) uint16_t sX[STAGES * BN * BK]; // 24 KiB

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t n = ctrl[1];
  uint32_t M = p[1];
  uint32_t K = p[2];

  uint32_t nTiles = (n + 63u) >> 6;
  uint32_t maxNTiles = gridDim.x / (M >> 7);
  uint32_t g = blockIdx.x;
  uint32_t tileM = g / maxNTiles;
  uint32_t tileN = g - tileM * maxNTiles;
  if (tileN >= nTiles) return;

  uint32_t mBase = tileM * BM;
  uint32_t tBase = tileN * BN;
  uint32_t kTiles = K >> 6;

  const uint8_t* gW = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(mBase) * (K * 2u);
  const uint8_t* gX = reinterpret_cast<const uint8_t*>(x_va)
      + static_cast<uint64_t>(tBase) * (K * 2u);
  float* gY = reinterpret_cast<float*>(y_va);

  uint32_t tid = threadIdx.x;
  uint32_t wg = tid >> 7;
  uint32_t ltid = tid & 127u;
  uint32_t warp = ltid >> 5;
  uint32_t lane = ltid & 31u;

  uint32_t sWBase = smem_addr(sW);
  uint32_t sXBase = smem_addr(sX);
  uint32_t kRowBytes = K << 1;

  auto issue_stage = [&](uint32_t stage, uint32_t kt) {
    uint32_t wDst = sWBase + stage * W_STAGE_BYTES;
    uint32_t xDst = sXBase + stage * X_STAGE_BYTES;
    uint32_t kOff = kt << 7; // kt * 64 * 2 bytes
    #pragma unroll
    for (uint32_t i = 0; i < 4; i++) {
      uint32_t chunk = tid + i * 256u; // 0..1023
      uint32_t row = chunk >> 3;       // 0..127
      uint32_t col_c = chunk & 7u;
      uint32_t swz_c = col_c ^ (row & 7u);
      cp_async_cg_16(wDst + row * 128u + (swz_c << 4),
                     gW + static_cast<uint64_t>(row) * kRowBytes + kOff + (col_c << 4));
    }
    #pragma unroll
    for (uint32_t i = 0; i < 2; i++) {
      uint32_t chunk = tid + i * 256u; // 0..511
      uint32_t row = chunk >> 3;       // 0..63
      uint32_t col_c = chunk & 7u;
      uint32_t swz_c = col_c ^ (row & 7u);
      uint32_t sz = (tBase + row < n) ? 16u : 0u;
      cp_async_cg_16_pred(xDst + row * 128u + (swz_c << 4),
                          gX + static_cast<uint64_t>(row) * kRowBytes + kOff + (col_c << 4),
                          static_cast<int>(sz));
    }
    cp_async_commit();
  };

  // Prologue: load stages 0 and 1.
  issue_stage(0, 0);
  if (1u < kTiles) issue_stage(1, 1);
  else cp_async_commit();

  float d[32];
  #pragma unroll
  for (int i = 0; i < 32; i++) d[i] = 0.0f;

  uint32_t wgWOff = wg * 64u * 128u; // 8 KiB offset for second warpgroup
  for (uint32_t kt = 0; kt < kTiles; kt++) {
    cp_async_wait<1>();
    __syncthreads();

    uint32_t next_kt = kt + 2u;
    if (next_kt < kTiles) {
      issue_stage(next_kt % STAGES, next_kt);
    } else {
      cp_async_commit();
    }

    uint32_t rd = kt % STAGES;
    uint32_t aBase = sWBase + rd * W_STAGE_BYTES + wgWOff;
    uint32_t bBase = sXBase + rd * X_STAGE_BYTES;
    wgmma_fence();
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      wgmma_m64n64k16_bf16(d, make_gmma_desc_sw128(aBase + k * 32u),
                              make_gmma_desc_sw128(bBase + k * 32u));
    }
    wgmma_commit();
    wgmma_wait<0>();
  }
  cp_async_wait<0>();

  uint32_t row0 = mBase + wg * 64u + warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;
  #pragma unroll
  for (uint32_t j = 0; j < 8; j++) {
    uint32_t t0 = tBase + j * 8u + col_base;
    uint32_t t1 = t0 + 1u;
    if (t0 < n) {
      gY[static_cast<uint64_t>(t0) * M + row0] = d[j * 4u + 0u];
      gY[static_cast<uint64_t>(t0) * M + row1] = d[j * 4u + 2u];
    }
    if (t1 < n) {
      gY[static_cast<uint64_t>(t1) * M + row0] = d[j * 4u + 1u];
      gY[static_cast<uint64_t>(t1) * M + row1] = d[j * 4u + 3u];
    }
  }
}

// ============================================================================
// 5. hopper_bf16_gemm_smalln: Y_fp32[n, M] = X_bf16[n, K] @ W_bf16[M, K]^T
//    Optimized for 1 <= n <= 16 (short prompts, speculative verify batch).
//    BM=64 (1 warpgroup), BN=16, BK=64, 3-stage cp.async.cg + 128B swizzle.
//    p[0] = wOff (uint32 words), p[1] = M, p[2] = K
//    grid = M / 64, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_bf16_gemm_smalln(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t x_va, uint64_t y_va) {
  constexpr uint32_t BM = 64;
  constexpr uint32_t BN = 16;
  constexpr uint32_t BK = 64;
  constexpr uint32_t STAGES = 3;
  constexpr uint32_t W_STAGE_BYTES = BM * BK * 2; // 8 KiB
  constexpr uint32_t X_STAGE_BYTES = BN * BK * 2; // 2 KiB

  __shared__ __align__(1024) uint16_t sW[STAGES * BM * BK]; // 24 KiB
  __shared__ __align__(1024) uint16_t sX[STAGES * BN * BK]; // 6 KiB

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t n = ctrl[1];
  uint32_t M = p[1];
  uint32_t K = p[2];
  uint32_t mBase = blockIdx.x * BM;
  uint32_t kTiles = K >> 6;

  const uint8_t* gW = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(mBase) * (K * 2u);
  const uint8_t* gX = reinterpret_cast<const uint8_t*>(x_va);
  float* gY = reinterpret_cast<float*>(y_va);

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  uint32_t sWBase = smem_addr(sW);
  uint32_t sXBase = smem_addr(sX);
  uint32_t kRowBytes = K << 1;

  auto issue_stage = [&](uint32_t stage, uint32_t kt) {
    uint32_t wDst = sWBase + stage * W_STAGE_BYTES;
    uint32_t xDst = sXBase + stage * X_STAGE_BYTES;
    uint32_t kOff = kt << 7;
    #pragma unroll
    for (uint32_t i = 0; i < 4; i++) {
      uint32_t chunk = tid + i * 128u; // 0..511
      uint32_t row = chunk >> 3;       // 0..63
      uint32_t col_c = chunk & 7u;
      uint32_t swz_c = col_c ^ (row & 7u);
      cp_async_cg_16(wDst + row * 128u + (swz_c << 4),
                     gW + static_cast<uint64_t>(row) * kRowBytes + kOff + (col_c << 4));
    }
    {
      uint32_t row = tid >> 3; // 0..15
      uint32_t col_c = tid & 7u;
      uint32_t swz_c = col_c ^ (row & 7u);
      uint32_t sz = (row < n) ? 16u : 0u;
      cp_async_cg_16_pred(xDst + row * 128u + (swz_c << 4),
                          gX + static_cast<uint64_t>(row) * kRowBytes + kOff + (col_c << 4),
                          static_cast<int>(sz));
    }
    cp_async_commit();
  };

  issue_stage(0, 0);
  if (1u < kTiles) issue_stage(1, 1);
  else cp_async_commit();

  float d[8];
  #pragma unroll
  for (int i = 0; i < 8; i++) d[i] = 0.0f;

  for (uint32_t kt = 0; kt < kTiles; kt++) {
    cp_async_wait<1>();
    __syncthreads();
    uint32_t next_kt = kt + 2u;
    if (next_kt < kTiles) issue_stage(next_kt % STAGES, next_kt);
    else cp_async_commit();

    uint32_t rd = kt % STAGES;
    uint32_t aBase = sWBase + rd * W_STAGE_BYTES;
    uint32_t bBase = sXBase + rd * X_STAGE_BYTES;
    wgmma_fence();
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      wgmma_m64n16k16_bf16(d, make_gmma_desc_sw128(aBase + k * 32u),
                              make_gmma_desc_sw128(bBase + k * 32u));
    }
    wgmma_commit();
    wgmma_wait<0>();
  }
  cp_async_wait<0>();

  uint32_t row0 = mBase + warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;
  #pragma unroll
  for (uint32_t j = 0; j < 2; j++) {
    uint32_t t0 = j * 8u + col_base;
    uint32_t t1 = t0 + 1u;
    if (t0 < n) {
      gY[static_cast<uint64_t>(t0) * M + row0] = d[j * 4u + 0u];
      gY[static_cast<uint64_t>(t0) * M + row1] = d[j * 4u + 2u];
    }
    if (t1 < n) {
      gY[static_cast<uint64_t>(t1) * M + row0] = d[j * 4u + 1u];
      gY[static_cast<uint64_t>(t1) * M + row1] = d[j * 4u + 3u];
    }
  }
}

// ============================================================================
// 6. hopper_pre_qk_rope_v: QK-RMSNorm + RoPE -> BF16 preQ, FP32 KC, FP32 VC
//    1 warp (32 threads) per head (128 dims -> 4 dims/lane). 4 warps = 128 threads/CTA.
//    p[0]=qNormOff, p[1]=kNormOff, p[2]=c (layer*most*kDim), p[3]=qDim, p[4]=kDim, p[5]=most
//    grid = prefillBatch * (qHeads + 2*kvHeads) / 4, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_pre_qk_rope_v(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va,
    uint64_t qkv_va, uint64_t q_va, uint64_t kc_va, uint64_t vc_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t n = ctrl[1];
  uint32_t qDim = p[3];
  uint32_t kDim = p[4];
  uint32_t most = p[5];
  uint32_t qHeads = qDim >> 7;
  uint32_t kvHeads = kDim >> 7;
  uint32_t totHeads = qHeads + 2u * kvHeads;

  uint32_t global_warp = (blockIdx.x * 4u) + (threadIdx.x >> 5);
  uint32_t t = global_warp / totHeads;
  if (t >= n) return;
  uint32_t h = global_warp - t * totHeads;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t pos = ctrl[0] + t;
  uint32_t qkvDim = qDim + 2u * kDim;

  const float* gQkv = reinterpret_cast<const float*>(qkv_va)
      + static_cast<uint64_t>(t) * qkvDim + h * 128u;
  uint64_t c_base = static_cast<uint64_t>(p[2]) + static_cast<uint64_t>(ctrl[2]);

  // V head: copy directly to BF16 VC[slot][layer][kDim][pos].
  if (h >= qHeads + kvHeads) {
    uint32_t vh = h - (qHeads + kvHeads);
    uint16_t* gVc = reinterpret_cast<uint16_t*>(vc_va) + c_base;
    uint32_t vi_base = vh * 128u + lane * 4u;
    float4 v = *reinterpret_cast<const float4*>(gQkv + lane * 4u);
    gVc[static_cast<uint64_t>(vi_base + 0u) * most + pos] = f32_to_bf16(v.x);
    gVc[static_cast<uint64_t>(vi_base + 1u) * most + pos] = f32_to_bf16(v.y);
    gVc[static_cast<uint64_t>(vi_base + 2u) * most + pos] = f32_to_bf16(v.z);
    gVc[static_cast<uint64_t>(vi_base + 3u) * most + pos] = f32_to_bf16(v.w);
    return;
  }

  // Q or K head: 4 elements/lane at [d0..d0+3], paired with [d0^64..].
  // Because lane in 0..15 holds dims 0..63 and lane^16 holds dims 64..127,
  // __shfl_xor_sync(..., 16) pairs a and b with ZERO extra global reads!
  uint32_t d0 = lane * 4u;
  float4 v = *reinterpret_cast<const float4*>(gQkv + d0);
  float s = v.x * v.x + v.y * v.y + v.z * v.z + v.w * v.w;
  float r = fast_rsqrt(warp_sum(s) * (1.0f / 128.0f) + 1e-6f);

  bool isQ = (h < qHeads);
  uint32_t goff = isQ ? p[0] : p[1];
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(goff) << 2));
  uint2 gp = *reinterpret_cast<const uint2*>(gain + d0);
  float a0 = v.x * r * bf16_to_f32(static_cast<uint16_t>(gp.x));
  float a1 = v.y * r * bf16_to_f32(static_cast<uint16_t>(gp.x >> 16));
  float a2 = v.z * r * bf16_to_f32(static_cast<uint16_t>(gp.y));
  float a3 = v.w * r * bf16_to_f32(static_cast<uint16_t>(gp.y >> 16));

  float b0 = __shfl_xor_sync(0xffffffffu, a0, 16);
  float b1 = __shfl_xor_sync(0xffffffffu, a1, 16);
  float b2 = __shfl_xor_sync(0xffffffffu, a2, 16);
  float b3 = __shfl_xor_sync(0xffffffffu, a3, 16);

  float sgn = (lane < 16u) ? -1.0f : 1.0f;
  uint32_t pbase = d0 & 63u;
  constexpr float kTwoPiOver2p32 = 6.283185307179586f / 4294967296.0f;
  float o[4];
  float av[4] = {a0, a1, a2, a3};
  float bv[4] = {b0, b1, b2, b3};
  #pragma unroll
  for (int i = 0; i < 4; i++) {
    float ang = static_cast<float>(static_cast<int32_t>(pos * ctrl[16u + pbase + i])) * kTwoPiOver2p32;
    float si, co;
    __sincosf(ang, &si, &co);
    o[i] = fmaf(sgn * bv[i], si, av[i] * co);
  }

  if (isQ) {
    uint16_t* gQ = reinterpret_cast<uint16_t*>(q_va) + static_cast<uint64_t>(t) * qDim + h * 128u + d0;
    *reinterpret_cast<uint2*>(gQ) = make_uint2(f32x2_to_bf16x2(o[0], o[1]), f32x2_to_bf16x2(o[2], o[3]));
  } else {
    uint32_t kh = h - qHeads;
    uint16_t* gKc = reinterpret_cast<uint16_t*>(kc_va) + c_base + static_cast<uint64_t>(pos) * kDim + kh * 128u + d0;
    *reinterpret_cast<uint2*>(gKc) = make_uint2(f32x2_to_bf16x2(o[0], o[1]), f32x2_to_bf16x2(o[2], o[3]));
  }
}

// ============================================================================
// 7. hopper_flash_att_prefill: Causal GQA FlashAttention-2 with WGMMA
//    Br=64, Bc=64, D=128, 128 threads (1 warpgroup).
//    Reads BF16 Q[n, qDim], FP32 KC[layer][pos][kDim], FP32 VC[layer][kDim][pos].
//    Writes BF16 preAtt[n, qDim]. Zero materialized S matrix!
//    p[0]=c, p[1]=most, p[2]=kDim, p[3]=qHeads, p[4]=gqaLog2
//    grid = (prefillBatch / 64) * qHeads, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_flash_att_prefill(
    uint64_t p_va, uint64_t ctrl_va,
    uint64_t q_va, uint64_t kc_va, uint64_t vc_va, uint64_t att_va) {
  constexpr uint32_t BR = 64;
  constexpr uint32_t BC = 64;
  constexpr uint32_t D = 128;
  constexpr float kScaleLog2 = 0.08838834764831845f * 1.4426950408889634f; // log2(e) / sqrt(128)

  __shared__ __align__(1024) uint16_t sQ[BR * D];   // 16 KiB: two 64x64 K-major tiles (d=0..63, d=64..127)
  __shared__ __align__(1024) uint16_t sK[BC * D];   // 16 KiB: two 64x64 K-major tiles (d=0..63, d=64..127)
  __shared__ __align__(1024) uint16_t sP[BR * BC];  // 8 KiB:  one 64x64 K-major tile
  __shared__ __align__(1024) uint16_t sV[D * BC];   // 16 KiB: two 64x64 K-major (pos-major!) tiles

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t basePos = ctrl[0];
  uint32_t n = ctrl[1];
  uint32_t qHeads = p[3];
  uint32_t g = blockIdx.x;
  uint32_t qBlock = g / qHeads;
  uint32_t h = g - qBlock * qHeads;
  uint32_t qBase = qBlock * BR;
  if (qBase >= n) return;

  uint64_t c_base = static_cast<uint64_t>(p[0]) + static_cast<uint64_t>(ctrl[2]);
  uint32_t most = p[1];
  uint32_t kDim = p[2];
  uint32_t kvh = h >> p[4];
  uint32_t qDim = qHeads << 7;
  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;

  uint32_t sQ0 = smem_addr(sQ);
  uint32_t sQ1 = sQ0 + 8192u;
  uint32_t sK0 = smem_addr(sK);
  uint32_t sK1 = sK0 + 8192u;
  uint32_t sPBase = smem_addr(sP);
  uint32_t sV0 = smem_addr(sV);
  uint32_t sV1 = sV0 + 8192u;

  // Load Q[qBase..qBase+63, h*128..(h+1)*128-1] into two 128B-swizzled 64x64 halves via cp.async.
  const uint8_t* gQ = reinterpret_cast<const uint8_t*>(q_va) + static_cast<uint64_t>(h) * 256u;
  #pragma unroll
  for (uint32_t i = 0; i < 4; i++) {
    uint32_t chunk = tid + i * 128u; // 0..511
    uint32_t row = chunk >> 3;       // 0..63
    uint32_t col_c = chunk & 7u;
    uint32_t swz_c = col_c ^ (row & 7u);
    uint32_t qIdx = qBase + row;
    int sz = (qIdx < n) ? 16 : 0;
    uint64_t qRowOff = static_cast<uint64_t>(qIdx) * (qDim * 2u);
    cp_async_cg_16_pred(sQ0 + row * 128u + (swz_c << 4), gQ + qRowOff + (col_c << 4), sz);
    cp_async_cg_16_pred(sQ1 + row * 128u + (swz_c << 4), gQ + qRowOff + 128u + (col_c << 4), sz);
  }
  cp_async_commit();
  cp_async_wait<0>();

  // Online softmax state for this thread's two rows.
  uint32_t row0 = warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;
  uint32_t qPos0 = basePos + qBase + row0;
  uint32_t qPos1 = basePos + qBase + row1;

  float m0 = -1e30f, m1 = -1e30f;
  float l0 = 0.0f, l1 = 0.0f;
  float o0[32], o1[32];
  #pragma unroll
  for (int i = 0; i < 32; i++) { o0[i] = 0.0f; o1[i] = 0.0f; }

  const uint16_t* gKcBase = reinterpret_cast<const uint16_t*>(kc_va) + c_base + kvh * 128u;
  const uint16_t* gVcBase = reinterpret_cast<const uint16_t*>(vc_va) + c_base + static_cast<uint64_t>(kvh * 128u) * most;

  uint32_t qValid = min(BR, n - qBase);
  uint32_t maxPos = basePos + qBase + qValid - 1u;
  uint32_t kBlocks = (maxPos + BC) / BC;

  for (uint32_t kb = 0; kb < kBlocks; kb++) {
    uint32_t kStart = kb * BC;
    uint32_t kValid = (kStart + BC <= maxPos + 1u) ? BC : (maxPos + 1u - kStart);
    bool full_tile = (kStart + BC <= basePos + qBase + 1u);

    // Load BF16 K[kStart..kStart+63, 0..127] directly as uint4 (8xBF16) into swizzled sK0, sK1.
    #pragma unroll
    for (uint32_t i = 0; i < 4; i++) {
      uint32_t chunk = tid + i * 128u;
      uint32_t kRow = chunk >> 3;      // 0..63 (pos offset)
      uint32_t col_c = chunk & 7u;     // 0..7 (8 bf16 elems)
      uint32_t swz_c = col_c ^ (kRow & 7u);
      uint32_t sOff = kRow * 128u + (swz_c << 4);
      uint4 z = make_uint4(0u, 0u, 0u, 0u);
      if (kRow < kValid) {
        const uint16_t* kp0 = gKcBase + static_cast<uint64_t>(kStart + kRow) * kDim + col_c * 8u;
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sK) + sOff) = *reinterpret_cast<const uint4*>(kp0);
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sK) + 8192u + sOff) = *reinterpret_cast<const uint4*>(kp0 + 64u);
      } else {
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sK) + sOff) = z;
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sK) + 8192u + sOff) = z;
      }
    }

    // Load BF16 V[0..127, kStart..kStart+63] directly as uint4 (8xBF16) into swizzled sV0, sV1.
    #pragma unroll
    for (uint32_t i = 0; i < 4; i++) {
      uint32_t chunk = tid + i * 128u;
      uint32_t dRow = chunk >> 3;      // 0..63
      uint32_t col_c = chunk & 7u;     // 0..7 (8 pos elems)
      uint32_t pos0 = kStart + col_c * 8u;
      uint32_t swz_c = col_c ^ (dRow & 7u);
      uint32_t sOff = dRow * 128u + (swz_c << 4);
      if (col_c * 8u + 8u <= kValid) {
        const uint16_t* vp0 = gVcBase + static_cast<uint64_t>(dRow) * most + pos0;
        const uint16_t* vp1 = gVcBase + static_cast<uint64_t>(dRow + 64u) * most + pos0;
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sV) + sOff) = *reinterpret_cast<const uint4*>(vp0);
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sV) + 8192u + sOff) = *reinterpret_cast<const uint4*>(vp1);
      } else {
        uint16_t tmp0[8], tmp1[8];
        #pragma unroll
        for (uint32_t e = 0; e < 8; e++) {
          uint32_t kp = col_c * 8u + e;
          if (kp < kValid) {
            tmp0[e] = gVcBase[static_cast<uint64_t>(dRow) * most + kStart + kp];
            tmp1[e] = gVcBase[static_cast<uint64_t>(dRow + 64u) * most + kStart + kp];
          } else {
            tmp0[e] = 0; tmp1[e] = 0;
          }
        }
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sV) + sOff) = *reinterpret_cast<const uint4*>(tmp0);
        *reinterpret_cast<uint4*>(reinterpret_cast<uint8_t*>(sV) + 8192u + sOff) = *reinterpret_cast<const uint4*>(tmp1);
      }
    }
    __syncthreads();

    // S[64, 64] = Q[64, 128] @ K[64, 128]^T
    float s[32];
    #pragma unroll
    for (int i = 0; i < 32; i++) s[i] = 0.0f;

    wgmma_fence();
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      wgmma_m64n64k16_bf16(s, make_gmma_desc_sw128(sQ0 + k * 32u),
                              make_gmma_desc_sw128(sK0 + k * 32u));
    }
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      wgmma_m64n64k16_bf16(s, make_gmma_desc_sw128(sQ1 + k * 32u),
                              make_gmma_desc_sw128(sK1 + k * 32u));
    }
    wgmma_commit();
    wgmma_wait<0>();

    // Scale + causal mask + row max
    float rm0 = -1e30f, rm1 = -1e30f;
    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      uint32_t kp0 = kStart + j * 8u + col_base;
      uint32_t kp1 = kp0 + 1u;
      float s00 = s[j * 4u + 0u] * kScaleLog2;
      float s01 = s[j * 4u + 1u] * kScaleLog2;
      float s10 = s[j * 4u + 2u] * kScaleLog2;
      float s11 = s[j * 4u + 3u] * kScaleLog2;
      if (!full_tile) {
        if (kp0 > qPos0) s00 = -1e30f;
        if (kp1 > qPos0) s01 = -1e30f;
        if (kp0 > qPos1) s10 = -1e30f;
        if (kp1 > qPos1) s11 = -1e30f;
      }
      s[j * 4u + 0u] = s00;
      s[j * 4u + 1u] = s01;
      s[j * 4u + 2u] = s10;
      s[j * 4u + 3u] = s11;
      rm0 = fmaxf(rm0, fmaxf(s00, s01));
      rm1 = fmaxf(rm1, fmaxf(s10, s11));
    }
    rm0 = fmaxf(rm0, __shfl_xor_sync(0xffffffffu, rm0, 1));
    rm0 = fmaxf(rm0, __shfl_xor_sync(0xffffffffu, rm0, 2));
    rm1 = fmaxf(rm1, __shfl_xor_sync(0xffffffffu, rm1, 1));
    rm1 = fmaxf(rm1, __shfl_xor_sync(0xffffffffu, rm1, 2));

    float m0_new = fmaxf(m0, rm0);
    float m1_new = fmaxf(m1, rm1);
    float alpha0 = (m0 > -1e29f) ? fast_exp2(m0 - m0_new) : 0.0f;
    float alpha1 = (m1 > -1e29f) ? fast_exp2(m1 - m1_new) : 0.0f;

    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      o0[j * 4u + 0u] *= alpha0; o0[j * 4u + 1u] *= alpha0;
      o0[j * 4u + 2u] *= alpha1; o0[j * 4u + 3u] *= alpha1;
      o1[j * 4u + 0u] *= alpha0; o1[j * 4u + 1u] *= alpha0;
      o1[j * 4u + 2u] *= alpha1; o1[j * 4u + 3u] *= alpha1;
    }
    m0 = m0_new;
    m1 = m1_new;

    float rs0 = 0.0f, rs1 = 0.0f;
    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      float p00 = (s[j * 4u + 0u] > -1e29f) ? fast_exp2(s[j * 4u + 0u] - m0) : 0.0f;
      float p01 = (s[j * 4u + 1u] > -1e29f) ? fast_exp2(s[j * 4u + 1u] - m0) : 0.0f;
      float p10 = (s[j * 4u + 2u] > -1e29f) ? fast_exp2(s[j * 4u + 2u] - m1) : 0.0f;
      float p11 = (s[j * 4u + 3u] > -1e29f) ? fast_exp2(s[j * 4u + 3u] - m1) : 0.0f;
      rs0 += p00 + p01;
      rs1 += p10 + p11;
      uint32_t c_swz0 = j ^ (row0 & 7u);
      uint32_t c_swz1 = j ^ (row1 & 7u);
      *reinterpret_cast<uint32_t*>(reinterpret_cast<uint8_t*>(sP) + row0 * 128u + (c_swz0 << 4) + col_base * 2u) =
          f32x2_to_bf16x2(p00, p01);
      *reinterpret_cast<uint32_t*>(reinterpret_cast<uint8_t*>(sP) + row1 * 128u + (c_swz1 << 4) + col_base * 2u) =
          f32x2_to_bf16x2(p10, p11);
    }
    rs0 += __shfl_xor_sync(0xffffffffu, rs0, 1);
    rs0 += __shfl_xor_sync(0xffffffffu, rs0, 2);
    rs1 += __shfl_xor_sync(0xffffffffu, rs1, 1);
    rs1 += __shfl_xor_sync(0xffffffffu, rs1, 2);
    l0 = fmaf(l0, alpha0, rs0);
    l1 = fmaf(l1, alpha1, rs1);
    __syncthreads();

    // O[64, 128] += P[64, 64] @ V[128, 64]^T
    wgmma_fence();
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      uint64_t dp = make_gmma_desc_sw128(sPBase + k * 32u);
      wgmma_m64n64k16_bf16(o0, dp, make_gmma_desc_sw128(sV0 + k * 32u));
      wgmma_m64n64k16_bf16(o1, dp, make_gmma_desc_sw128(sV1 + k * 32u));
    }
    wgmma_commit();
    wgmma_wait<0>();
    __syncthreads();
  }

  float inv_l0 = (l0 > 0.0f) ? (1.0f / l0) : 0.0f;
  float inv_l1 = (l1 > 0.0f) ? (1.0f / l1) : 0.0f;
  uint16_t* gAtt = reinterpret_cast<uint16_t*>(att_va) + static_cast<uint64_t>(h) * 128u;
  if (qBase + row0 < n) {
    uint16_t* dst = gAtt + static_cast<uint64_t>(qBase + row0) * qDim + col_base;
    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      *reinterpret_cast<uint32_t*>(dst + j * 8u) = f32x2_to_bf16x2(o0[j * 4u + 0u] * inv_l0, o0[j * 4u + 1u] * inv_l0);
      *reinterpret_cast<uint32_t*>(dst + 64u + j * 8u) = f32x2_to_bf16x2(o1[j * 4u + 0u] * inv_l0, o1[j * 4u + 1u] * inv_l0);
    }
  }
  if (qBase + row1 < n) {
    uint16_t* dst = gAtt + static_cast<uint64_t>(qBase + row1) * qDim + col_base;
    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      *reinterpret_cast<uint32_t*>(dst + j * 8u) = f32x2_to_bf16x2(o0[j * 4u + 2u] * inv_l1, o0[j * 4u + 3u] * inv_l1);
      *reinterpret_cast<uint32_t*>(dst + 64u + j * 8u) = f32x2_to_bf16x2(o1[j * 4u + 2u] * inv_l1, o1[j * 4u + 3u] * inv_l1);
    }
  }
}

// ============================================================================
// 8. hopper_pre_silu: preH[t, j] = bf16(silu(gate[t, j]) * up[t, j])
//    p[0] = mlp (multiple of 4)
//    grid = prefillBatch * (mlp / 4) / 64, block = 64
// ============================================================================
extern "C" __global__ __launch_bounds__(64)
void hopper_pre_silu(uint64_t p_va, uint64_t ctrl_va, uint64_t gateup_va, uint64_t h_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t mlp4 = p[0] >> 2;
  uint32_t idx = blockIdx.x * 64u + threadIdx.x;
  if (idx >= ctrl[1] * mlp4) return;
  uint32_t t = idx / mlp4;
  uint32_t j = idx - t * mlp4;
  uint32_t gb = t * (mlp4 << 1);
  const float4* gu = reinterpret_cast<const float4*>(gateup_va);
  float4 g = gu[gb + j];
  float4 u = gu[gb + mlp4 + j];
  float r0 = (g.x / (1.0f + __expf(-g.x))) * u.x;
  float r1 = (g.y / (1.0f + __expf(-g.y))) * u.y;
  float r2 = (g.z / (1.0f + __expf(-g.z))) * u.z;
  float r3 = (g.w / (1.0f + __expf(-g.w))) * u.w;
  reinterpret_cast<uint2*>(h_va)[idx] = make_uint2(f32x2_to_bf16x2(r0, r1), f32x2_to_bf16x2(r2, r3));
}

// ============================================================================
// 9. hopper_pre_argmax: batched greedy argmax over logits[n, vocab]
//    p[0] = vocab, p[1] = never1, p[2] = never2
//    Tie-breaking: smallest token id wins (matches amax1/amax2).
//    grid = 16 (or up to 64), block = 256 (1 CTA per token)
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_argmax(uint64_t p_va, uint64_t ctrl_va, uint64_t logits_va, uint64_t out_va) {
  __shared__ float sv[8];
  __shared__ uint32_t si[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  uint32_t vocab = p[0];
  uint32_t never1 = p[1];
  uint32_t never2 = p[2];
  const float* row = reinterpret_cast<const float*>(logits_va) + static_cast<uint64_t>(t) * vocab;

  float best_v = -3.402823466e+38f;
  uint32_t best_i = 0u;
  for (uint32_t i = threadIdx.x; i < vocab; i += 256u) {
    if (i == never1 || i == never2) continue;
    float v = row[i];
    if (v > best_v || (v == best_v && i < best_i)) {
      best_v = v;
      best_i = i;
    }
  }
  #pragma unroll
  for (int off = 16; off > 0; off >>= 1) {
    float ov = __shfl_xor_sync(0xffffffffu, best_v, off);
    uint32_t oi = __shfl_xor_sync(0xffffffffu, best_i, off);
    if (ov > best_v || (ov == best_v && oi < best_i)) {
      best_v = ov;
      best_i = oi;
    }
  }
  uint32_t lane = threadIdx.x & 31u;
  uint32_t warp = threadIdx.x >> 5;
  if (lane == 0u) { sv[warp] = best_v; si[warp] = best_i; }
  __syncthreads();
  if (warp == 0u) {
    best_v = (lane < 8u) ? sv[lane] : -3.402823466e+38f;
    best_i = (lane < 8u) ? si[lane] : 0xffffffffu;
    #pragma unroll
    for (int off = 4; off > 0; off >>= 1) {
      float ov = __shfl_xor_sync(0xffffffffu, best_v, off);
      uint32_t oi = __shfl_xor_sync(0xffffffffu, best_i, off);
      if (ov > best_v || (ov == best_v && oi < best_i)) {
        best_v = ov;
        best_i = oi;
      }
    }
    if (lane == 0u) reinterpret_cast<uint32_t*>(out_va)[t] = best_i;
  }
}
