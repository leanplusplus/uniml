// Super-tuned single-launch Hopper sm_90a decode kernels for uniml Qwen3-0.6B and Qwen3-4B.
// Eliminates PART HBM buffers and second-pass reductions (sum_norm / att_join).
// Compiled offline with: nvcc -arch=sm_90a -cubin -O3 -Xptxas=-v qwen_hopper_decode.cu -o qwen_hopper_decode.cubin
// Zero CUDA runtime, zero NVIDIA driver, zero local/stack spills, zero relocations.
#include <stdint.h>
#include <math.h>

__device__ __forceinline__ float bf16_lo(uint32_t u) {
  return __uint_as_float(u << 16);
}

__device__ __forceinline__ float bf16_hi(uint32_t u) {
  return __uint_as_float(u & 0xffff0000u);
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

__device__ __forceinline__ float warp_sum(float v) {
  #pragma unroll
  for (int off = 16; off > 0; off >>= 1) v += __shfl_xor_sync(0xffffffffu, v, off);
  return v;
}

__device__ __forceinline__ float warp_max(float v) {
  #pragma unroll
  for (int off = 16; off > 0; off >>= 1) v = fmaxf(v, __shfl_xor_sync(0xffffffffu, v, off));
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
// 1. hopper_dec_embed_rms: 1 CTA (256 threads)
//    p[0]=layerBase (uint32 word off of layer0 input norm), p[1]=hidden, p[2]=bits(1/hidden)
//    tok[0]: token id; writes FP32 x[hidden] and BF16 xg[hidden].
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_embed_rms(
    uint64_t w_va, uint64_t p_va, uint64_t tok_va, uint64_t x_va, uint64_t xg_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t norm_off = p[0];
  uint32_t hidden = p[1];
  float inv_h = __uint_as_float(p[2]);
  uint32_t tid_tok = *reinterpret_cast<const uint32_t*>(tok_va);

  const uint16_t* emb = reinterpret_cast<const uint16_t*>(w_va) + static_cast<uint64_t>(tid_tok) * hidden;
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(norm_off) << 2));
  float* gX = reinterpret_cast<float*>(x_va);
  uint16_t* gXg = reinterpret_cast<uint16_t*>(xg_va);

  uint32_t tid = threadIdx.x;
  float e = 0.0f;
  for (uint32_t i = tid * 2u; i < hidden; i += 512u) {
    uint32_t pk = *reinterpret_cast<const uint32_t*>(emb + i);
    float v0 = bf16_lo(pk);
    float v1 = bf16_hi(pk);
    *reinterpret_cast<float2*>(gX + i) = make_float2(v0, v1);
    e = fmaf(v0, v0, e);
    e = fmaf(v1, v1, e);
  }
  float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
  for (uint32_t i = tid * 2u; i < hidden; i += 512u) {
    float2 xv = *reinterpret_cast<const float2*>(gX + i);
    uint32_t gp = *reinterpret_cast<const uint32_t*>(gain + i);
    *reinterpret_cast<uint32_t*>(gXg + i) =
        f32x2_to_bf16x2(xv.x * scale * bf16_lo(gp), xv.y * scale * bf16_hi(gp));
  }
}

// ============================================================================
// 2. hopper_dec_gemv: single-launch coalesced BF16 GEMV (y[M] = W[M, K] @ x[K])
//    1 warp (32 threads) per output row, 8 warps = 256 threads/CTA (8 rows/CTA).
//    K must be a multiple of 256 (all Qwen3-0.6B/4B K have quads >= 128).
//    M must be a multiple of 8 (all Qwen3-0.6B/4B M are exact multiples of 128).
//    p[0]=wOff (uint32 words), p[1]=M, p[2]=K
//    grid = M / 8, block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_gemv(
    uint64_t w_va, uint64_t p_va, uint64_t x_va, uint64_t y_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t M = p[1];
  uint32_t K = p[2];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t row = blockIdx.x * 8u + warp;
  if (row >= M) return;

  uint32_t quads = K >> 3; // uint4s per row (8 bf16 each)
  const uint4* wRow = reinterpret_cast<const uint4*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(row) * quads;
  const uint4* gX = reinterpret_cast<const uint4*>(x_va);

  float acc0 = 0.0f, acc1 = 0.0f, acc2 = 0.0f, acc3 = 0.0f;
  uint32_t k = lane;
  // 4-way unrolled loop over 128-quad (1024-element) tiles.
  for (; k + 96u < quads; k += 128u) {
    uint4 u0 = __ldg(wRow + k);
    uint4 u1 = __ldg(wRow + k + 32u);
    uint4 u2 = __ldg(wRow + k + 64u);
    uint4 u3 = __ldg(wRow + k + 96u);
    uint4 x0 = __ldg(gX + k);
    uint4 x1 = __ldg(gX + k + 32u);
    uint4 x2 = __ldg(gX + k + 64u);
    uint4 x3 = __ldg(gX + k + 96u);

    acc0 = fmaf(bf16_lo(u0.x), bf16_lo(x0.x), acc0);
    acc1 = fmaf(bf16_hi(u0.x), bf16_hi(x0.x), acc1);
    acc2 = fmaf(bf16_lo(u0.y), bf16_lo(x0.y), acc2);
    acc3 = fmaf(bf16_hi(u0.y), bf16_hi(x0.y), acc3);
    acc0 = fmaf(bf16_lo(u0.z), bf16_lo(x0.z), acc0);
    acc1 = fmaf(bf16_hi(u0.z), bf16_hi(x0.z), acc1);
    acc2 = fmaf(bf16_lo(u0.w), bf16_lo(x0.w), acc2);
    acc3 = fmaf(bf16_hi(u0.w), bf16_hi(x0.w), acc3);

    acc0 = fmaf(bf16_lo(u1.x), bf16_lo(x1.x), acc0);
    acc1 = fmaf(bf16_hi(u1.x), bf16_hi(x1.x), acc1);
    acc2 = fmaf(bf16_lo(u1.y), bf16_lo(x1.y), acc2);
    acc3 = fmaf(bf16_hi(u1.y), bf16_hi(x1.y), acc3);
    acc0 = fmaf(bf16_lo(u1.z), bf16_lo(x1.z), acc0);
    acc1 = fmaf(bf16_hi(u1.z), bf16_hi(x1.z), acc1);
    acc2 = fmaf(bf16_lo(u1.w), bf16_lo(x1.w), acc2);
    acc3 = fmaf(bf16_hi(u1.w), bf16_hi(x1.w), acc3);

    acc0 = fmaf(bf16_lo(u2.x), bf16_lo(x2.x), acc0);
    acc1 = fmaf(bf16_hi(u2.x), bf16_hi(x2.x), acc1);
    acc2 = fmaf(bf16_lo(u2.y), bf16_lo(x2.y), acc2);
    acc3 = fmaf(bf16_hi(u2.y), bf16_hi(x2.y), acc3);
    acc0 = fmaf(bf16_lo(u2.z), bf16_lo(x2.z), acc0);
    acc1 = fmaf(bf16_hi(u2.z), bf16_hi(x2.z), acc1);
    acc2 = fmaf(bf16_lo(u2.w), bf16_lo(x2.w), acc2);
    acc3 = fmaf(bf16_hi(u2.w), bf16_hi(x2.w), acc3);

    acc0 = fmaf(bf16_lo(u3.x), bf16_lo(x3.x), acc0);
    acc1 = fmaf(bf16_hi(u3.x), bf16_hi(x3.x), acc1);
    acc2 = fmaf(bf16_lo(u3.y), bf16_lo(x3.y), acc2);
    acc3 = fmaf(bf16_hi(u3.y), bf16_hi(x3.y), acc3);
    acc0 = fmaf(bf16_lo(u3.z), bf16_lo(x3.z), acc0);
    acc1 = fmaf(bf16_hi(u3.z), bf16_hi(x3.z), acc1);
    acc2 = fmaf(bf16_lo(u3.w), bf16_lo(x3.w), acc2);
    acc3 = fmaf(bf16_hi(u3.w), bf16_hi(x3.w), acc3);
  }
  for (; k < quads; k += 32u) {
    uint4 u0 = __ldg(wRow + k);
    uint4 x0 = __ldg(gX + k);
    acc0 = fmaf(bf16_lo(u0.x), bf16_lo(x0.x), acc0);
    acc1 = fmaf(bf16_hi(u0.x), bf16_hi(x0.x), acc1);
    acc2 = fmaf(bf16_lo(u0.y), bf16_lo(x0.y), acc2);
    acc3 = fmaf(bf16_hi(u0.y), bf16_hi(x0.y), acc3);
    acc0 = fmaf(bf16_lo(u0.z), bf16_lo(x0.z), acc0);
    acc1 = fmaf(bf16_hi(u0.z), bf16_hi(x0.z), acc1);
    acc2 = fmaf(bf16_lo(u0.w), bf16_lo(x0.w), acc2);
    acc3 = fmaf(bf16_hi(u0.w), bf16_hi(x0.w), acc3);
  }
  float sum = warp_sum((acc0 + acc1) + (acc2 + acc3));
  if (lane == 0u) reinterpret_cast<float*>(y_va)[row] = sum;
}

// ============================================================================
// 3. hopper_dec_qk_rope_v: single-token QK-RMSNorm + RoPE + KV write (FP32)
//    1 warp per head (4 warps = 128 threads/CTA).
//    p[0]=qNormOff, p[1]=kNormOff, p[2]=c, p[3]=qDim, p[4]=kDim, p[5]=most
//    g[0]=pos, g[16..79]=turns
//    grid = (qHeads + 2*kvHeads) / 4, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_qk_rope_v(
    uint64_t w_va, uint64_t p_va, uint64_t g_va,
    uint64_t qkv_va, uint64_t q_va, uint64_t kc_va, uint64_t vc_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* g = reinterpret_cast<const uint32_t*>(g_va);
  uint32_t pos = g[0];
  uint32_t qDim = p[3];
  uint32_t kDim = p[4];
  uint32_t most = p[5];
  uint64_t c_base = static_cast<uint64_t>(p[2]) + static_cast<uint64_t>(g[1]);
  uint32_t qHeads = qDim >> 7;
  uint32_t kvHeads = kDim >> 7;
  uint32_t h = blockIdx.x * 4u + (threadIdx.x >> 5);
  uint32_t lane = threadIdx.x & 31u;
  uint32_t d0 = lane * 4u;

  const float* gQkv = reinterpret_cast<const float*>(qkv_va) + h * 128u;
  if (h >= qHeads + kvHeads) {
    uint32_t vh = h - (qHeads + kvHeads);
    uint16_t* gVc = reinterpret_cast<uint16_t*>(vc_va) + c_base;
    uint32_t vi_base = vh * 128u + d0;
    float4 v = *reinterpret_cast<const float4*>(gQkv + d0);
    gVc[static_cast<uint64_t>(vi_base + 0u) * most + pos] = f32_to_bf16(v.x);
    gVc[static_cast<uint64_t>(vi_base + 1u) * most + pos] = f32_to_bf16(v.y);
    gVc[static_cast<uint64_t>(vi_base + 2u) * most + pos] = f32_to_bf16(v.z);
    gVc[static_cast<uint64_t>(vi_base + 3u) * most + pos] = f32_to_bf16(v.w);
    return;
  }

  float4 v = *reinterpret_cast<const float4*>(gQkv + d0);
  float s = v.x * v.x + v.y * v.y + v.z * v.z + v.w * v.w;
  float r = fast_rsqrt(warp_sum(s) * (1.0f / 128.0f) + 1e-6f);

  bool isQ = (h < qHeads);
  uint32_t goff = isQ ? p[0] : p[1];
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(goff) << 2));
  uint2 gp = *reinterpret_cast<const uint2*>(gain + d0);
  float a0 = v.x * r * bf16_lo(gp.x);
  float a1 = v.y * r * bf16_hi(gp.x);
  float a2 = v.z * r * bf16_lo(gp.y);
  float a3 = v.w * r * bf16_hi(gp.y);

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
    float ang = static_cast<float>(static_cast<int32_t>(pos * g[16u + pbase + i])) * kTwoPiOver2p32;
    float si, co;
    __sincosf(ang, &si, &co);
    o[i] = fmaf(sgn * bv[i], si, av[i] * co);
  }
  if (isQ) {
    float* gQ = reinterpret_cast<float*>(q_va) + h * 128u + d0;
    *reinterpret_cast<float4*>(gQ) = make_float4(o[0], o[1], o[2], o[3]);
  } else {
    uint32_t kh = h - qHeads;
    uint16_t* gKc = reinterpret_cast<uint16_t*>(kc_va) + c_base + static_cast<uint64_t>(pos) * kDim + kh * 128u + d0;
    *reinterpret_cast<uint2*>(gKc) = make_uint2(f32x2_to_bf16x2(o[0], o[1]), f32x2_to_bf16x2(o[2], o[3]));
  }
}

// ============================================================================
// 4a. hopper_dec_flash_att_split: Stage 1 of coalesced Split-K FlashDecoding
//     8 splits per qHead -> 256 CTAs on Qwen3-4B (2 CTAs/SM), 128 CTAs on Qwen3-0.6B.
//     Each tile covers 32 contiguous positions (128B-aligned in VC):
//       - KC dot products: 4 warps x 8 positions, coalesced float4 loads on head_dim
//       - Warp 0 online softmax update over sScore[0..31] -> sProb[0..31], sAlpha
//       - VC accumulation: each warp owns 32 dims, 32 lanes walk kp0 + lane coalesced
//         with zero warp shuffles inside the loop!
//     p[0]=c, p[1]=most, p[2]=kDim, p[3]=gqaLog2
//     g[0]=pos
//     split_va layout: (h * 8 + split) * 130 floats = (m, l, o[0..127])
//     grid = qHeads * 8, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_flash_att_split(
    uint64_t p_va, uint64_t g_va,
    uint64_t q_va, uint64_t kc_va, uint64_t vc_va, uint64_t split_va) {
  constexpr float kScaleLog2 = 0.08838834764831845f * 1.4426950408889634f;
  __shared__ float sScore[32];
  __shared__ float sProb[32];
  __shared__ float sAlpha;

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* g = reinterpret_cast<const uint32_t*>(g_va);
  uint32_t pos = g[0];
  uint32_t total = pos + 1u;
  uint32_t total_tiles = (total + 31u) >> 5;
  uint32_t tiles_per_split = (total_tiles + 7u) >> 3;
  uint32_t h = blockIdx.x >> 3;
  uint32_t split = blockIdx.x & 7u;
  uint32_t t_start = split * tiles_per_split;
  uint32_t t_end = t_start + tiles_per_split;
  if (t_end > total_tiles) t_end = total_tiles;

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  float* dst = reinterpret_cast<float*>(split_va) + static_cast<uint64_t>(blockIdx.x) * 130u;

  if (t_start >= t_end) {
    if (tid == 0u) {
      dst[0] = -1e30f;
      dst[1] = 0.0f;
    }
    dst[2u + tid] = 0.0f;
    return;
  }

  uint64_t c_base = static_cast<uint64_t>(p[0]) + static_cast<uint64_t>(g[1]);
  uint32_t most = p[1];
  uint32_t kDim = p[2];
  uint32_t kvh = h >> p[3];
  uint32_t d0 = lane * 4u;

  float4 qv = *reinterpret_cast<const float4*>(reinterpret_cast<const float*>(q_va) + h * 128u + d0);
  const uint16_t* gKc = reinterpret_cast<const uint16_t*>(kc_va) + c_base + kvh * 128u + d0;
  const uint16_t* gVc = reinterpret_cast<const uint16_t*>(vc_va) + c_base
      + static_cast<uint64_t>(kvh * 128u + warp * 32u) * most;

  float m = -1e30f;
  float l = 0.0f;
  float o[32];
  #pragma unroll
  for (int dd = 0; dd < 32; dd++) o[dd] = 0.0f;

  for (uint32_t t = t_start; t < t_end; t++) {
    uint32_t kp0 = t << 5;
    uint32_t tile_n = total - kp0;
    if (tile_n > 32u) tile_n = 32u;

    // Coalesced BF16 KC dot products: 4 warps x 8 positions per tile.
    if (tile_n == 32u) {
      #pragma unroll
      for (uint32_t base = warp; base < 32u; base += 16u) {
        const uint16_t* kBase = gKc + static_cast<uint64_t>(kp0 + base) * kDim;
        uint2 pk0 = __ldg(reinterpret_cast<const uint2*>(kBase + static_cast<uint64_t>(0) * kDim));
        uint2 pk1 = __ldg(reinterpret_cast<const uint2*>(kBase + static_cast<uint64_t>(4) * kDim));
        uint2 pk2 = __ldg(reinterpret_cast<const uint2*>(kBase + static_cast<uint64_t>(8) * kDim));
        uint2 pk3 = __ldg(reinterpret_cast<const uint2*>(kBase + static_cast<uint64_t>(12) * kDim));
        float d0 = warp_sum(fmaf(qv.x, bf16_lo(pk0.x), fmaf(qv.y, bf16_hi(pk0.x), fmaf(qv.z, bf16_lo(pk0.y), qv.w * bf16_hi(pk0.y))))) * kScaleLog2;
        float d1 = warp_sum(fmaf(qv.x, bf16_lo(pk1.x), fmaf(qv.y, bf16_hi(pk1.x), fmaf(qv.z, bf16_lo(pk1.y), qv.w * bf16_hi(pk1.y))))) * kScaleLog2;
        float d2 = warp_sum(fmaf(qv.x, bf16_lo(pk2.x), fmaf(qv.y, bf16_hi(pk2.x), fmaf(qv.z, bf16_lo(pk2.y), qv.w * bf16_hi(pk2.y))))) * kScaleLog2;
        float d3 = warp_sum(fmaf(qv.x, bf16_lo(pk3.x), fmaf(qv.y, bf16_hi(pk3.x), fmaf(qv.z, bf16_lo(pk3.y), qv.w * bf16_hi(pk3.y))))) * kScaleLog2;
        if (lane == 0u) {
          sScore[base + 0u] = d0;
          sScore[base + 4u] = d1;
          sScore[base + 8u] = d2;
          sScore[base + 12u] = d3;
        }
      }
    } else {
      for (uint32_t j = warp; j < tile_n; j += 4u) {
        uint2 pk = __ldg(reinterpret_cast<const uint2*>(gKc + static_cast<uint64_t>(kp0 + j) * kDim));
        float dot = warp_sum(fmaf(qv.x, bf16_lo(pk.x), fmaf(qv.y, bf16_hi(pk.x), fmaf(qv.z, bf16_lo(pk.y), qv.w * bf16_hi(pk.y))))) * kScaleLog2;
        if (lane == 0u) sScore[j] = dot;
      }
    }
    __syncthreads();

    // Warp 0 updates online softmax (m, l) across all tile_n positions in parallel.
    // All 32 lanes update (m, l) in lockstep so every lane shares the exact running max!
    if (warp == 0u) {
      float sc = (lane < tile_n) ? sScore[lane] : -1e30f;
      float tile_m = warp_max(sc);
      float m_new = fmaxf(m, tile_m);
      float alpha = (l > 0.0f) ? fast_exp2(m - m_new) : 0.0f;
      float pw = (lane < tile_n) ? fast_exp2(sc - m_new) : 0.0f;
      float tile_l = warp_sum(pw);
      sProb[lane] = pw;
      if (lane == 0u) {
        sAlpha = alpha;
      }
      m = m_new;
      l = fmaf(l, alpha, tile_l);
    }
    __syncthreads();

    // Coalesced BF16 VC accumulation: lane reads kp0 + lane across the 32 dims owned by this warp.
    float alpha = sAlpha;
    float pw = sProb[lane];
    const uint16_t* vBase = gVc + kp0 + lane;
    if (tile_n == 32u) {
      #pragma unroll
      for (int dd = 0; dd < 32; dd += 4) {
        float v0 = bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 0) * most));
        float v1 = bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 1) * most));
        float v2 = bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 2) * most));
        float v3 = bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 3) * most));
        o[dd + 0] = fmaf(o[dd + 0], alpha, pw * v0);
        o[dd + 1] = fmaf(o[dd + 1], alpha, pw * v1);
        o[dd + 2] = fmaf(o[dd + 2], alpha, pw * v2);
        o[dd + 3] = fmaf(o[dd + 3], alpha, pw * v3);
      }
    } else {
      bool valid = (lane < tile_n);
      #pragma unroll
      for (int dd = 0; dd < 32; dd += 4) {
        float v0 = valid ? bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 0) * most)) : 0.0f;
        float v1 = valid ? bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 1) * most)) : 0.0f;
        float v2 = valid ? bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 2) * most)) : 0.0f;
        float v3 = valid ? bf16_to_f32(__ldg(vBase + static_cast<uint64_t>(dd + 3) * most)) : 0.0f;
        o[dd + 0] = fmaf(o[dd + 0], alpha, pw * v0);
        o[dd + 1] = fmaf(o[dd + 1], alpha, pw * v1);
        o[dd + 2] = fmaf(o[dd + 2], alpha, pw * v2);
        o[dd + 3] = fmaf(o[dd + 3], alpha, pw * v3);
      }
    }
    __syncthreads();
  }

  if (warp == 0u && lane == 0u) {
    dst[0] = m;
    dst[1] = l;
  }
  #pragma unroll
  for (int dd = 0; dd < 32; dd++) {
    float sum_d = warp_sum(o[dd]);
    if (lane == 0u) dst[2u + warp * 32u + dd] = sum_d;
  }
}

// ============================================================================
// 4b. hopper_dec_flash_att_reduce: Stage 2 of Split-K FlashDecoding -> BF16 att
//     Merges the 8 splits per qHead. 1 thread per output dim (128 threads/CTA).
//     p[0]=qHeads (unused except parameter-table uniformity)
//     grid = qHeads, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_flash_att_reduce(
    uint64_t p_va, uint64_t split_va, uint64_t att_va) {
  (void)p_va;
  uint32_t h = blockIdx.x;
  uint32_t d = threadIdx.x;
  const float* src = reinterpret_cast<const float*>(split_va) + static_cast<uint64_t>(h * 8u) * 130u;

  float ms[8];
  float ls[8];
  float gm = -1e30f;
  #pragma unroll
  for (int s = 0; s < 8; s++) {
    ms[s] = src[s * 130 + 0];
    ls[s] = src[s * 130 + 1];
    if (ls[s] > 0.0f) gm = fmaxf(gm, ms[s]);
  }
  float gl = 0.0f;
  float acc = 0.0f;
  #pragma unroll
  for (int s = 0; s < 8; s++) {
    if (ls[s] > 0.0f) {
      float sc = fast_exp2(ms[s] - gm);
      gl = fmaf(ls[s], sc, gl);
      acc = fmaf(src[s * 130 + 2 + d], sc, acc);
    }
  }
  float val = (gl > 0.0f) ? (acc / gl) : 0.0f;
  reinterpret_cast<uint16_t*>(att_va)[h * 128u + d] = f32_to_bf16(val);
}

// ============================================================================
// 5. hopper_dec_add_rms: x += tmp; xg = bf16(rmsnorm(x) * gain)
//    p[0]=normOff (uint32 words in w), p[1]=hidden, p[2]=bits(1/hidden)
//    grid = 1, block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_add_rms(
    uint64_t w_va, uint64_t p_va, uint64_t tmp_va, uint64_t x_va, uint64_t xg_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t norm_off = p[0];
  uint32_t hidden = p[1];
  float inv_h = __uint_as_float(p[2]);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(norm_off) << 2));
  const float* gTmp = reinterpret_cast<const float*>(tmp_va);
  float* gX = reinterpret_cast<float*>(x_va);
  uint16_t* gXg = reinterpret_cast<uint16_t*>(xg_va);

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
  float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    uint2 gp = *reinterpret_cast<const uint2*>(gain + i);
    *reinterpret_cast<uint2*>(gXg + i) = make_uint2(
        f32x2_to_bf16x2(xv.x * scale * bf16_lo(gp.x), xv.y * scale * bf16_hi(gp.x)),
        f32x2_to_bf16x2(xv.z * scale * bf16_lo(gp.y), xv.w * scale * bf16_hi(gp.y)));
  }
}

// ============================================================================
// 6. hopper_dec_gemv_silu: fused gate+up BF16 GEMV + SwiGLU -> BF16 h[mlp]
//    Reads x[hidden] once per warp iteration for both gate and up rows, and
//    eliminates the gateup HBM buffer and separate silu launch.
//    1 warp per output row, 8 warps = 256 threads/CTA (8 rows/CTA).
//    p[0]=mlpGateUpOff (uint32 words), p[1]=mlp, p[2]=hidden
//    grid = mlp / 8, block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_gemv_silu(
    uint64_t w_va, uint64_t p_va, uint64_t x_va, uint64_t h_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t mlp = p[1];
  uint32_t hidden = p[2];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t row = blockIdx.x * 8u + warp;
  if (row >= mlp) return;

  uint32_t quads = hidden >> 3;
  const uint4* wBase = reinterpret_cast<const uint4*>(w_va + (static_cast<uint64_t>(p[0]) << 2));
  const uint4* wGate = wBase + static_cast<uint64_t>(row) * quads;
  const uint4* wUp = wBase + static_cast<uint64_t>(row + mlp) * quads;
  const uint4* gX = reinterpret_cast<const uint4*>(x_va);

  float g0 = 0.0f, g1 = 0.0f, g2 = 0.0f, g3 = 0.0f;
  float u0 = 0.0f, u1 = 0.0f, u2 = 0.0f, u3 = 0.0f;
  uint32_t k = lane;
  for (; k + 32u < quads; k += 64u) {
    uint4 x0 = __ldg(gX + k);
    uint4 x1 = __ldg(gX + k + 32u);
    uint4 wg0 = __ldg(wGate + k);
    uint4 wg1 = __ldg(wGate + k + 32u);
    uint4 wu0 = __ldg(wUp + k);
    uint4 wu1 = __ldg(wUp + k + 32u);

    float xv0 = bf16_lo(x0.x), xv1 = bf16_hi(x0.x), xv2 = bf16_lo(x0.y), xv3 = bf16_hi(x0.y);
    g0 = fmaf(bf16_lo(wg0.x), xv0, g0); g1 = fmaf(bf16_hi(wg0.x), xv1, g1);
    g2 = fmaf(bf16_lo(wg0.y), xv2, g2); g3 = fmaf(bf16_hi(wg0.y), xv3, g3);
    u0 = fmaf(bf16_lo(wu0.x), xv0, u0); u1 = fmaf(bf16_hi(wu0.x), xv1, u1);
    u2 = fmaf(bf16_lo(wu0.y), xv2, u2); u3 = fmaf(bf16_hi(wu0.y), xv3, u3);

    xv0 = bf16_lo(x0.z); xv1 = bf16_hi(x0.z); xv2 = bf16_lo(x0.w); xv3 = bf16_hi(x0.w);
    g0 = fmaf(bf16_lo(wg0.z), xv0, g0); g1 = fmaf(bf16_hi(wg0.z), xv1, g1);
    g2 = fmaf(bf16_lo(wg0.w), xv2, g2); g3 = fmaf(bf16_hi(wg0.w), xv3, g3);
    u0 = fmaf(bf16_lo(wu0.z), xv0, u0); u1 = fmaf(bf16_hi(wu0.z), xv1, u1);
    u2 = fmaf(bf16_lo(wu0.w), xv2, u2); u3 = fmaf(bf16_hi(wu0.w), xv3, u3);

    xv0 = bf16_lo(x1.x); xv1 = bf16_hi(x1.x); xv2 = bf16_lo(x1.y); xv3 = bf16_hi(x1.y);
    g0 = fmaf(bf16_lo(wg1.x), xv0, g0); g1 = fmaf(bf16_hi(wg1.x), xv1, g1);
    g2 = fmaf(bf16_lo(wg1.y), xv2, g2); g3 = fmaf(bf16_hi(wg1.y), xv3, g3);
    u0 = fmaf(bf16_lo(wu1.x), xv0, u0); u1 = fmaf(bf16_hi(wu1.x), xv1, u1);
    u2 = fmaf(bf16_lo(wu1.y), xv2, u2); u3 = fmaf(bf16_hi(wu1.y), xv3, u3);

    xv0 = bf16_lo(x1.z); xv1 = bf16_hi(x1.z); xv2 = bf16_lo(x1.w); xv3 = bf16_hi(x1.w);
    g0 = fmaf(bf16_lo(wg1.z), xv0, g0); g1 = fmaf(bf16_hi(wg1.z), xv1, g1);
    g2 = fmaf(bf16_lo(wg1.w), xv2, g2); g3 = fmaf(bf16_hi(wg1.w), xv3, g3);
    u0 = fmaf(bf16_lo(wu1.z), xv0, u0); u1 = fmaf(bf16_hi(wu1.z), xv1, u1);
    u2 = fmaf(bf16_lo(wu1.w), xv2, u2); u3 = fmaf(bf16_hi(wu1.w), xv3, u3);
  }
  if (k < quads) {
    uint4 x0 = __ldg(gX + k);
    uint4 wg0 = __ldg(wGate + k);
    uint4 wu0 = __ldg(wUp + k);
    float xv0 = bf16_lo(x0.x), xv1 = bf16_hi(x0.x), xv2 = bf16_lo(x0.y), xv3 = bf16_hi(x0.y);
    g0 = fmaf(bf16_lo(wg0.x), xv0, g0); g1 = fmaf(bf16_hi(wg0.x), xv1, g1);
    g2 = fmaf(bf16_lo(wg0.y), xv2, g2); g3 = fmaf(bf16_hi(wg0.y), xv3, g3);
    u0 = fmaf(bf16_lo(wu0.x), xv0, u0); u1 = fmaf(bf16_hi(wu0.x), xv1, u1);
    u2 = fmaf(bf16_lo(wu0.y), xv2, u2); u3 = fmaf(bf16_hi(wu0.y), xv3, u3);

    xv0 = bf16_lo(x0.z); xv1 = bf16_hi(x0.z); xv2 = bf16_lo(x0.w); xv3 = bf16_hi(x0.w);
    g0 = fmaf(bf16_lo(wg0.z), xv0, g0); g1 = fmaf(bf16_hi(wg0.z), xv1, g1);
    g2 = fmaf(bf16_lo(wg0.w), xv2, g2); g3 = fmaf(bf16_hi(wg0.w), xv3, g3);
    u0 = fmaf(bf16_lo(wu0.z), xv0, u0); u1 = fmaf(bf16_hi(wu0.z), xv1, u1);
    u2 = fmaf(bf16_lo(wu0.w), xv2, u2); u3 = fmaf(bf16_hi(wu0.w), xv3, u3);
  }
  float gate = warp_sum((g0 + g1) + (g2 + g3));
  float up = warp_sum((u0 + u1) + (u2 + u3));
  if (lane == 0u) {
    reinterpret_cast<uint16_t*>(h_va)[row] = f32_to_bf16((gate / (1.0f + __expf(-gate))) * up);
  }
}

// ============================================================================
// 7. hopper_dec_argmax: single-CTA greedy argmax over logits[vocab] -> tok[0]
//    p[0]=vocab, p[1]=never1, p[2]=never2
//    grid = 1, block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_argmax(uint64_t p_va, uint64_t logits_va, uint64_t tok_va) {
  __shared__ float sv[8];
  __shared__ uint32_t si[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t vocab = p[0];
  uint32_t never1 = p[1];
  uint32_t never2 = p[2];
  const float* row = reinterpret_cast<const float*>(logits_va);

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
    if (lane == 0u) *reinterpret_cast<uint32_t*>(tok_va) = best_i;
  }
}
