// Super-tuned Hopper sm_90a FP8 (e4m3fn, 128x128 block-scaled) + 128-expert MoE kernels
// for uniml Qwen3-Coder-30B-A3B-Instruct-FP8.
// Compiled offline with: nvcc -arch=sm_90a -cubin -O3 -Xptxas=-v qwen_hopper_moe.cu -o qwen_hopper_moe.cubin
// Zero CUDA runtime, zero NVIDIA driver, zero local/stack spills, zero relocations.
// All kernel arguments are 64-bit GPU virtual addresses (contiguous at c[0x0][0x210]).
#include <stdint.h>
#include <math.h>

__device__ __forceinline__ void ldg2_u4(const void* p0, const void* p1, uint4& a, uint4& b) {
  asm("ld.global.nc.v4.u32 {%0,%1,%2,%3}, [%8];\n"
      "ld.global.nc.v4.u32 {%4,%5,%6,%7}, [%9];\n"
      : "=r"(a.x), "=r"(a.y), "=r"(a.z), "=r"(a.w),
        "=r"(b.x), "=r"(b.y), "=r"(b.z), "=r"(b.w)
      : "l"(p0), "l"(p1));
}

__device__ __forceinline__ uint32_t smem_addr(const void* ptr) {
  return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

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
  asm("cvt.rn.bf16.f32 %0, %1;\n" : "=h"(r) : "f"(x));
  return r;
}

__device__ __forceinline__ uint32_t f32x2_to_bf16x2(float a, float b) {
  uint32_t r;
  asm("cvt.rn.bf16x2.f32 %0, %1, %2;\n" : "=r"(r) : "f"(b), "f"(a));
  return r;
}

__device__ __forceinline__ void e4m3x2_to_f32x2(uint16_t packed, float& f0, float& f1) {
  uint32_t h2;
  asm("cvt.rn.f16x2.e4m3x2 %0, %1;\n" : "=r"(h2) : "h"(packed));
  uint16_t h0 = static_cast<uint16_t>(h2 & 0xffffu);
  uint16_t h1 = static_cast<uint16_t>(h2 >> 16);
  asm("cvt.f32.f16 %0, %1;\n" : "=f"(f0) : "h"(h0));
  asm("cvt.f32.f16 %0, %1;\n" : "=f"(f1) : "h"(h1));
}

__device__ __forceinline__ void e4m3x4_to_f32x4(uint32_t u, float& f0, float& f1, float& f2, float& f3) {
  e4m3x2_to_f32x2(static_cast<uint16_t>(u & 0xffffu), f0, f1);
  e4m3x2_to_f32x2(static_cast<uint16_t>(u >> 16), f2, f3);
}

__device__ __forceinline__ float dot_e4m3x16_bf16x16(uint4 fw, uint4 x0, uint4 x1) {
  float f0, f1, f2, f3, f4, f5, f6, f7;
  e4m3x4_to_f32x4(fw.x, f0, f1, f2, f3);
  e4m3x4_to_f32x4(fw.y, f4, f5, f6, f7);
  float a0 = fmaf(f0, bf16_lo(x0.x), fmaf(f4, bf16_lo(x0.z), 0.0f));
  float a1 = fmaf(f1, bf16_hi(x0.x), fmaf(f5, bf16_hi(x0.z), 0.0f));
  float a2 = fmaf(f2, bf16_lo(x0.y), fmaf(f6, bf16_lo(x0.w), 0.0f));
  float a3 = fmaf(f3, bf16_hi(x0.y), fmaf(f7, bf16_hi(x0.w), 0.0f));
  e4m3x4_to_f32x4(fw.z, f0, f1, f2, f3);
  e4m3x4_to_f32x4(fw.w, f4, f5, f6, f7);
  a0 = fmaf(f0, bf16_lo(x1.x), fmaf(f4, bf16_lo(x1.z), a0));
  a1 = fmaf(f1, bf16_hi(x1.x), fmaf(f5, bf16_hi(x1.z), a1));
  a2 = fmaf(f2, bf16_lo(x1.y), fmaf(f6, bf16_lo(x1.w), a2));
  a3 = fmaf(f3, bf16_hi(x1.y), fmaf(f7, bf16_hi(x1.w), a3));
  return (a0 + a1) + (a2 + a3);
}

__device__ __forceinline__ void dot2_e4m3x16_bf16x16(
    uint4 fg, uint4 fu, uint4 x0, uint4 x1, float& gb, float& ub) {
  float x00 = bf16_lo(x0.x), x01 = bf16_hi(x0.x), x02 = bf16_lo(x0.y), x03 = bf16_hi(x0.y);
  float g0, g1, g2, g3, u0, u1, u2, u3;
  e4m3x4_to_f32x4(fg.x, g0, g1, g2, g3);
  e4m3x4_to_f32x4(fu.x, u0, u1, u2, u3);
  float ga0 = g0 * x00, ga1 = g1 * x01, ga2 = g2 * x02, ga3 = g3 * x03;
  float ua0 = u0 * x00, ua1 = u1 * x01, ua2 = u2 * x02, ua3 = u3 * x03;

  x00 = bf16_lo(x0.z); x01 = bf16_hi(x0.z); x02 = bf16_lo(x0.w); x03 = bf16_hi(x0.w);
  e4m3x4_to_f32x4(fg.y, g0, g1, g2, g3);
  e4m3x4_to_f32x4(fu.y, u0, u1, u2, u3);
  ga0 = fmaf(g0, x00, ga0); ga1 = fmaf(g1, x01, ga1); ga2 = fmaf(g2, x02, ga2); ga3 = fmaf(g3, x03, ga3);
  ua0 = fmaf(u0, x00, ua0); ua1 = fmaf(u1, x01, ua1); ua2 = fmaf(u2, x02, ua2); ua3 = fmaf(u3, x03, ua3);

  x00 = bf16_lo(x1.x); x01 = bf16_hi(x1.x); x02 = bf16_lo(x1.y); x03 = bf16_hi(x1.y);
  e4m3x4_to_f32x4(fg.z, g0, g1, g2, g3);
  e4m3x4_to_f32x4(fu.z, u0, u1, u2, u3);
  ga0 = fmaf(g0, x00, ga0); ga1 = fmaf(g1, x01, ga1); ga2 = fmaf(g2, x02, ga2); ga3 = fmaf(g3, x03, ga3);
  ua0 = fmaf(u0, x00, ua0); ua1 = fmaf(u1, x01, ua1); ua2 = fmaf(u2, x02, ua2); ua3 = fmaf(u3, x03, ua3);

  x00 = bf16_lo(x1.z); x01 = bf16_hi(x1.z); x02 = bf16_lo(x1.w); x03 = bf16_hi(x1.w);
  e4m3x4_to_f32x4(fg.w, g0, g1, g2, g3);
  e4m3x4_to_f32x4(fu.w, u0, u1, u2, u3);
  ga0 = fmaf(g0, x00, ga0); ga1 = fmaf(g1, x01, ga1); ga2 = fmaf(g2, x02, ga2); ga3 = fmaf(g3, x03, ga3);
  ua0 = fmaf(u0, x00, ua0); ua1 = fmaf(u1, x01, ua1); ua2 = fmaf(u2, x02, ua2); ua3 = fmaf(u3, x03, ua3);

  gb = (ga0 + ga1) + (ga2 + ga3);
  ub = (ua0 + ua1) + (ua2 + ua3);
}

__device__ __forceinline__ void store_e4m3x16_scaled_bf16_sw128(
    uint8_t* dstStage, uint32_t row, uint32_t col16, uint4 fw, float sc) {
  uint32_t c0 = col16 << 1;
  uint32_t c1 = c0 | 1u;
  uint32_t sw0 = c0 ^ (row & 7u);
  uint32_t sw1 = c1 ^ (row & 7u);
  float f0, f1, f2, f3, f4, f5, f6, f7;
  e4m3x4_to_f32x4(fw.x, f0, f1, f2, f3);
  e4m3x4_to_f32x4(fw.y, f4, f5, f6, f7);
  *reinterpret_cast<uint4*>(dstStage + row * 128u + (sw0 << 4)) = make_uint4(
      f32x2_to_bf16x2(f0 * sc, f1 * sc),
      f32x2_to_bf16x2(f2 * sc, f3 * sc),
      f32x2_to_bf16x2(f4 * sc, f5 * sc),
      f32x2_to_bf16x2(f6 * sc, f7 * sc));
  e4m3x4_to_f32x4(fw.z, f0, f1, f2, f3);
  e4m3x4_to_f32x4(fw.w, f4, f5, f6, f7);
  *reinterpret_cast<uint4*>(dstStage + row * 128u + (sw1 << 4)) = make_uint4(
      f32x2_to_bf16x2(f0 * sc, f1 * sc),
      f32x2_to_bf16x2(f2 * sc, f3 * sc),
      f32x2_to_bf16x2(f4 * sc, f5 * sc),
      f32x2_to_bf16x2(f6 * sc, f7 * sc));
}

__device__ __forceinline__ float fast_exp2(float x) {
  float r;
  asm("ex2.approx.ftz.f32 %0, %1;\n" : "=f"(r) : "f"(x));
  return r;
}

__device__ __forceinline__ float fast_rsqrt(float x) {
  float r;
  asm("rsqrt.approx.ftz.f32 %0, %1;\n" : "=f"(r) : "f"(x));
  return r;
}

__device__ __forceinline__ uint64_t make_gmma_desc_sw128(uint32_t smem_byte_addr) {
  uint64_t start = static_cast<uint64_t>((smem_byte_addr & 0x3ffffu) >> 4);
  uint64_t lbo = 16ull >> 4;
  uint64_t sbo = 1024ull >> 4;
  uint64_t layout_type = 1ull; // 128B swizzle
  return start | (lbo << 16) | (sbo << 32) | (layout_type << 62);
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

__device__ __forceinline__ void wgmma_m64n32k16_bf16(float d[16], uint64_t descA, uint64_t descB) {
  asm volatile(
    "wgmma.mma_async.sync.aligned.m64n32k16.f32.bf16.bf16 "
    "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, "
    "%16, %17, 1, 1, 1, 0, 0;\n"
    : "+f"(d[0]),  "+f"(d[1]),  "+f"(d[2]),  "+f"(d[3]),
      "+f"(d[4]),  "+f"(d[5]),  "+f"(d[6]),  "+f"(d[7]),
      "+f"(d[8]),  "+f"(d[9]),  "+f"(d[10]), "+f"(d[11]),
      "+f"(d[12]), "+f"(d[13]), "+f"(d[14]), "+f"(d[15])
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

__device__ __forceinline__ float dot_bf16_row_warp(const uint4* wRow, const uint4* gX, uint32_t quads, uint32_t lane) {
  float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
  uint32_t k = lane;
  for (; k + 96u < quads; k += 128u) {
    uint4 u0 = __ldg(wRow + k);
    uint4 u1 = __ldg(wRow + k + 32u);
    uint4 u2 = __ldg(wRow + k + 64u);
    uint4 u3 = __ldg(wRow + k + 96u);
    uint4 x0 = __ldg(gX + k);
    uint4 x1 = __ldg(gX + k + 32u);
    uint4 x2 = __ldg(gX + k + 64u);
    uint4 x3 = __ldg(gX + k + 96u);

    a0 = fmaf(bf16_lo(u0.x), bf16_lo(x0.x), a0);
    a1 = fmaf(bf16_hi(u0.x), bf16_hi(x0.x), a1);
    a2 = fmaf(bf16_lo(u0.y), bf16_lo(x0.y), a2);
    a3 = fmaf(bf16_hi(u0.y), bf16_hi(x0.y), a3);
    a0 = fmaf(bf16_lo(u0.z), bf16_lo(x0.z), a0);
    a1 = fmaf(bf16_hi(u0.z), bf16_hi(x0.z), a1);
    a2 = fmaf(bf16_lo(u0.w), bf16_lo(x0.w), a2);
    a3 = fmaf(bf16_hi(u0.w), bf16_hi(x0.w), a3);

    a0 = fmaf(bf16_lo(u1.x), bf16_lo(x1.x), a0);
    a1 = fmaf(bf16_hi(u1.x), bf16_hi(x1.x), a1);
    a2 = fmaf(bf16_lo(u1.y), bf16_lo(x1.y), a2);
    a3 = fmaf(bf16_hi(u1.y), bf16_hi(x1.y), a3);
    a0 = fmaf(bf16_lo(u1.z), bf16_lo(x1.z), a0);
    a1 = fmaf(bf16_hi(u1.z), bf16_hi(x1.z), a1);
    a2 = fmaf(bf16_lo(u1.w), bf16_lo(x1.w), a2);
    a3 = fmaf(bf16_hi(u1.w), bf16_hi(x1.w), a3);

    a0 = fmaf(bf16_lo(u2.x), bf16_lo(x2.x), a0);
    a1 = fmaf(bf16_hi(u2.x), bf16_hi(x2.x), a1);
    a2 = fmaf(bf16_lo(u2.y), bf16_lo(x2.y), a2);
    a3 = fmaf(bf16_hi(u2.y), bf16_hi(x2.y), a3);
    a0 = fmaf(bf16_lo(u2.z), bf16_lo(x2.z), a0);
    a1 = fmaf(bf16_hi(u2.z), bf16_hi(x2.z), a1);
    a2 = fmaf(bf16_lo(u2.w), bf16_lo(x2.w), a2);
    a3 = fmaf(bf16_hi(u2.w), bf16_hi(x2.w), a3);

    a0 = fmaf(bf16_lo(u3.x), bf16_lo(x3.x), a0);
    a1 = fmaf(bf16_hi(u3.x), bf16_hi(x3.x), a1);
    a2 = fmaf(bf16_lo(u3.y), bf16_lo(x3.y), a2);
    a3 = fmaf(bf16_hi(u3.y), bf16_hi(x3.y), a3);
    a0 = fmaf(bf16_lo(u3.z), bf16_lo(x3.z), a0);
    a1 = fmaf(bf16_hi(u3.z), bf16_hi(x3.z), a1);
    a2 = fmaf(bf16_lo(u3.w), bf16_lo(x3.w), a2);
    a3 = fmaf(bf16_hi(u3.w), bf16_hi(x3.w), a3);
  }
  for (; k < quads; k += 32u) {
    uint4 u = __ldg(wRow + k);
    uint4 x = __ldg(gX + k);
    a0 = fmaf(bf16_lo(u.x), bf16_lo(x.x), a0);
    a1 = fmaf(bf16_hi(u.x), bf16_hi(x.x), a1);
    a2 = fmaf(bf16_lo(u.y), bf16_lo(x.y), a2);
    a3 = fmaf(bf16_hi(u.y), bf16_hi(x.y), a3);
    a0 = fmaf(bf16_lo(u.z), bf16_lo(x.z), a0);
    a1 = fmaf(bf16_hi(u.z), bf16_hi(x.z), a1);
    a2 = fmaf(bf16_lo(u.w), bf16_lo(x.w), a2);
    a3 = fmaf(bf16_hi(u.w), bf16_hi(x.w), a3);
  }
  return warp_sum((a0 + a1) + (a2 + a3));
}

__device__ __forceinline__ void warp_topk8_from_probs(
    float p0, float p1, float p2, float p3, uint32_t lane,
    uint32_t* outIds, float* outWeights) {
  float w_sel = 0.0f;
  float top_sum = 0.0f;
  #pragma unroll 1
  for (int k = 0; k < 8; k++) {
    float bv = p0;
    uint32_t bi = lane;
    if (p1 > bv) { bv = p1; bi = lane + 32u; }
    if (p2 > bv) { bv = p2; bi = lane + 64u; }
    if (p3 > bv) { bv = p3; bi = lane + 96u; }
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
      float ov = __shfl_xor_sync(0xffffffffu, bv, off);
      uint32_t oi = __shfl_xor_sync(0xffffffffu, bi, off);
      if (ov > bv || (ov == bv && oi < bi)) { bv = ov; bi = oi; }
    }
    if ((bi & 31u) == lane) {
      uint32_t q = bi >> 5;
      if (q == 0u) p0 = -1.0f;
      else if (q == 1u) p1 = -1.0f;
      else if (q == 2u) p2 = -1.0f;
      else p3 = -1.0f;
    }
    if (lane == static_cast<uint32_t>(k)) w_sel = bv;
    if (lane == 0u) outIds[k] = bi;
    top_sum += bv;
  }
  if (lane < 8u) {
    float inv_top = (top_sum > 0.0f) ? (1.0f / top_sum) : 0.0f;
    outWeights[lane] = w_sel * inv_top;
  }
}

__device__ __forceinline__ void router_topk8_128(
    const uint8_t* wBase, uint32_t hidden, const uint16_t* xRow,
    uint32_t* outIds, float* outWeights, float slog[128]) {
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t quads = hidden >> 3;
  const uint4* gX = reinterpret_cast<const uint4*>(xRow);
  const uint4* gW = reinterpret_cast<const uint4*>(wBase);

  for (uint32_t row = warp; row < 128u; row += 8u) {
    float s = dot_bf16_row_warp(gW + static_cast<uint64_t>(row) * quads, gX, quads, lane);
    if (lane == 0u) slog[row] = s;
  }
  __syncthreads();

  if (warp == 0u) {
    float l0 = slog[lane];
    float l1 = slog[lane + 32u];
    float l2 = slog[lane + 64u];
    float l3 = slog[lane + 96u];
    float mx = warp_max(fmaxf(fmaxf(l0, l1), fmaxf(l2, l3)));
    float p0 = expf(l0 - mx);
    float p1 = expf(l1 - mx);
    float p2 = expf(l2 - mx);
    float p3 = expf(l3 - mx);
    float inv_sum = 1.0f / warp_sum((p0 + p1) + (p2 + p3));
    warp_topk8_from_probs(p0 * inv_sum, p1 * inv_sum, p2 * inv_sum, p3 * inv_sum, lane, outIds, outWeights);
  }
}

// ============================================================================
// 1. hopper_dec_fp8_gemv: block-scaled [128,128] FP8 e4m3fn GEMV (y[M] = W @ x)
//    16-byte uint4 FP8 loads (8 lanes = 128B K-block, 2 warps = 8 K-blocks/step).
//    2 warps/row, 2 rows/CTA (block = 128, grid = M / 2) -> 2560 CTAs (qkv), 1024 CTAs (o).
//    p[0]=wOff (uint32 words), p[1]=scaleOff (uint32 words), p[2]=M, p[3]=K
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_fp8_gemv(
    uint64_t w_va, uint64_t p_va, uint64_t x_va, uint64_t y_va) {
  __shared__ float sPart[4];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t M = p[2];
  uint32_t K = p[3];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t row_in_cta = warp >> 1;
  uint32_t w_in_row = warp & 1u;
  uint32_t row = blockIdx.x * 2u + row_in_cta;

  float acc = 0.0f;
  if (row < M) {
    uint32_t kBlocks = K >> 7;
    const uint8_t* wRow = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
        + static_cast<uint64_t>(row) * K;
    const float* sRow = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
        + static_cast<uint64_t>(row >> 7) * kBlocks;
    const uint4* gX = reinterpret_cast<const uint4*>(x_va);

    uint32_t lane64 = (w_in_row << 5) | lane;
    uint32_t blk_in_step = lane64 >> 3;  // 0..7
    uint32_t col_in_blk = lane & 7u;     // 0..7 (16 FP8 / 16 BF16 per lane)
    uint32_t kb = blk_in_step;

    for (; kb + 8u < kBlocks; kb += 16u) {
      uint32_t kb1 = kb + 8u;
      uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wRow + (kb << 7) + (col_in_blk << 4)));
      uint4 fw1 = __ldg(reinterpret_cast<const uint4*>(wRow + (kb1 << 7) + (col_in_blk << 4)));
      uint32_t xi0 = (kb << 4) + (col_in_blk << 1);
      uint32_t xi1 = (kb1 << 4) + (col_in_blk << 1);
      uint4 x0a = __ldg(gX + xi0);
      uint4 x0b = __ldg(gX + xi0 + 1u);
      uint4 x1a = __ldg(gX + xi1);
      uint4 x1b = __ldg(gX + xi1 + 1u);
      float sc0 = __ldg(sRow + kb);
      float sc1 = __ldg(sRow + kb1);
      acc = fmaf(dot_e4m3x16_bf16x16(fw0, x0a, x0b), sc0, acc);
      acc = fmaf(dot_e4m3x16_bf16x16(fw1, x1a, x1b), sc1, acc);
    }
    for (; kb < kBlocks; kb += 8u) {
      uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wRow + (kb << 7) + (col_in_blk << 4)));
      uint32_t xi0 = (kb << 4) + (col_in_blk << 1);
      uint4 x0a = __ldg(gX + xi0);
      uint4 x0b = __ldg(gX + xi0 + 1u);
      float sc0 = __ldg(sRow + kb);
      acc = fmaf(dot_e4m3x16_bf16x16(fw0, x0a, x0b), sc0, acc);
    }
  }
  float sum = warp_sum(acc);
  if (lane == 0u) sPart[warp] = sum;
  __syncthreads();
  if (w_in_row == 0u && lane == 0u && row < M) {
    reinterpret_cast<float*>(y_va)[row] = sPart[warp] + sPart[warp + 1u];
  }
}

// ============================================================================
// 2a. hopper_dec_moe_router_gemv: BF16 [128, 2048] router GEMV -> 128 FP32 logits
//     p[0]=routerOff (uint32 words), p[1]=numExperts (128), p[2]=hidden (2048)
//     grid = numExperts / 2 (64), block = 64 (2 warps/CTA, 1 warp/row, uint4 BF16 loads)
// ============================================================================
extern "C" __global__ __launch_bounds__(64)
void hopper_dec_moe_router_gemv(
    uint64_t w_va, uint64_t p_va, uint64_t x_va, uint64_t router_logits_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t numExperts = p[1];
  uint32_t hidden = p[2];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t row = blockIdx.x * 2u + warp;
  if (row >= numExperts) return;

  uint32_t quads = hidden >> 3;
  const uint4* gW = reinterpret_cast<const uint4*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(row) * quads;
  const uint4* gX = reinterpret_cast<const uint4*>(x_va);
  float s = dot_bf16_row_warp(gW, gX, quads, lane);
  if (lane == 0u) reinterpret_cast<float*>(router_logits_va)[row] = s;
}

// ============================================================================
// 2b. hopper_dec_moe_router_topk: softmax + warp-parallel top-8 norm
//     p[0]=numExperts (128)
//     router_va layout: uint32_t ids[8] at +0, float weights[8] at +32
//     grid = 1, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_moe_router_topk(
    uint64_t p_va, uint64_t router_logits_va, uint64_t router_va) {
  (void)p_va;
  __shared__ float sMax[4];
  __shared__ float sSum[4];
  __shared__ float sProb[128];

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;

  float logit = __ldg(reinterpret_cast<const float*>(router_logits_va) + tid);
  float wmax = warp_max(logit);
  if (lane == 0u) sMax[warp] = wmax;
  __syncthreads();
  float mx = fmaxf(fmaxf(sMax[0], sMax[1]), fmaxf(sMax[2], sMax[3]));
  float pr = expf(logit - mx);
  float wsum = warp_sum(pr);
  if (lane == 0u) sSum[warp] = wsum;
  __syncthreads();
  float inv_sum = 1.0f / ((sSum[0] + sSum[1]) + (sSum[2] + sSum[3]));
  sProb[tid] = pr * inv_sum;
  __syncthreads();

  if (warp == 0u) {
    uint32_t* outIds = reinterpret_cast<uint32_t*>(router_va);
    float* outWeights = reinterpret_cast<float*>(router_va + 32ull);
    warp_topk8_from_probs(sProb[lane], sProb[lane + 32u], sProb[lane + 64u], sProb[lane + 96u],
                          lane, outIds, outWeights);
  }
}

// ============================================================================
// 3. hopper_dec_moe_gateup_silu: 8 selected experts, gate+up FP8 GEMV + SwiGLU
//    16-byte uint4 FP8 loads (4 K-blocks/step/warp), reads x once for gate+up.
//    p[0]=expGateUpOff, p[1]=expGateUpScaleOff, p[2]=moeMlp (768), p[3]=hidden (2048)
//    grid = (8 * moeMlp) / 4 (1536), block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_moe_gateup_silu(
    uint64_t w_va, uint64_t p_va, uint64_t router_va, uint64_t x_va, uint64_t moe_h_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t moeMlp = p[2];
  uint32_t hidden = p[3];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t gRow = blockIdx.x * 4u + warp;
  uint32_t slot = gRow / moeMlp;
  if (slot >= 8u) return;
  uint32_t row = gRow - slot * moeMlp;

  uint32_t e = __ldg(reinterpret_cast<const uint32_t*>(router_va) + slot);
  uint32_t kBlocks = hidden >> 7;
  uint32_t mBlocks = moeMlp >> 7;

  const uint8_t* wExp = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(e) * (2ull * static_cast<uint64_t>(moeMlp) * hidden);
  const uint8_t* wGate = wExp + static_cast<uint64_t>(row) * hidden;
  const uint8_t* wUp   = wExp + static_cast<uint64_t>(row + moeMlp) * hidden;

  const float* sExp = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
      + static_cast<uint64_t>(e) * (2u * mBlocks * kBlocks);
  const float* sGate = sExp + (row >> 7) * kBlocks;
  const float* sUp   = sExp + (mBlocks + (row >> 7)) * kBlocks;
  const uint4* gX = reinterpret_cast<const uint4*>(x_va);

  uint32_t blk_in_step = lane >> 3; // 0..3 (4 K-blocks/step)
  uint32_t col_in_blk = lane & 7u;  // 0..7 (16 FP8 / 16 BF16 per lane)
  float gacc = 0.0f;
  float uacc = 0.0f;
  uint32_t kb = blk_in_step;

  for (; kb + 4u < kBlocks; kb += 8u) {
    uint32_t kb1 = kb + 4u;
    uint32_t wo0 = (kb << 7) + (col_in_blk << 4);
    uint32_t wo1 = (kb1 << 7) + (col_in_blk << 4);
    uint32_t xi0 = (kb << 4) + (col_in_blk << 1);
    uint32_t xi1 = (kb1 << 4) + (col_in_blk << 1);
    uint4 fg0 = __ldg(reinterpret_cast<const uint4*>(wGate + wo0));
    uint4 fu0 = __ldg(reinterpret_cast<const uint4*>(wUp + wo0));
    uint4 fg1 = __ldg(reinterpret_cast<const uint4*>(wGate + wo1));
    uint4 fu1 = __ldg(reinterpret_cast<const uint4*>(wUp + wo1));
    uint4 x0a = __ldg(gX + xi0);
    uint4 x0b = __ldg(gX + xi0 + 1u);
    uint4 x1a = __ldg(gX + xi1);
    uint4 x1b = __ldg(gX + xi1 + 1u);
    float sg0 = __ldg(sGate + kb), su0 = __ldg(sUp + kb);
    float sg1 = __ldg(sGate + kb1), su1 = __ldg(sUp + kb1);
    float gb0, ub0, gb1, ub1;
    dot2_e4m3x16_bf16x16(fg0, fu0, x0a, x0b, gb0, ub0);
    gacc = fmaf(gb0, sg0, gacc);
    uacc = fmaf(ub0, su0, uacc);
    dot2_e4m3x16_bf16x16(fg1, fu1, x1a, x1b, gb1, ub1);
    gacc = fmaf(gb1, sg1, gacc);
    uacc = fmaf(ub1, su1, uacc);
  }
  for (; kb < kBlocks; kb += 4u) {
    uint32_t wo0 = (kb << 7) + (col_in_blk << 4);
    uint32_t xi0 = (kb << 4) + (col_in_blk << 1);
    uint4 fg0 = __ldg(reinterpret_cast<const uint4*>(wGate + wo0));
    uint4 fu0 = __ldg(reinterpret_cast<const uint4*>(wUp + wo0));
    uint4 x0a = __ldg(gX + xi0);
    uint4 x0b = __ldg(gX + xi0 + 1u);
    float sg0 = __ldg(sGate + kb), su0 = __ldg(sUp + kb);
    float gb0, ub0;
    dot2_e4m3x16_bf16x16(fg0, fu0, x0a, x0b, gb0, ub0);
    gacc = fmaf(gb0, sg0, gacc);
    uacc = fmaf(ub0, su0, uacc);
  }
  float gate = warp_sum(gacc);
  float up = warp_sum(uacc);
  if (lane == 0u) {
    reinterpret_cast<uint16_t*>(moe_h_va)[slot * moeMlp + row] =
        f32_to_bf16((gate / (1.0f + __expf(-gate))) * up);
  }
}

// ============================================================================
// 4a. hopper_dec_moe_down: parallelized across (slot, row) -> FP32 decMoeOut[8, hidden]
//     16-byte uint4 FP8 loads (all 6 K-blocks of moeMlp=768 in 2 back-to-back loads).
//     p[0]=expDownOff, p[1]=expDownScaleOff, p[2]=hidden (2048), p[3]=moeMlp (768)
//     grid = 8 * (hidden / 8) (2048), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_moe_down(
    uint64_t w_va, uint64_t p_va, uint64_t router_va, uint64_t moe_h_va, uint64_t dec_moe_out_va) {
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t hidden = p[2];
  uint32_t moeMlp = p[3];
  uint32_t warp = threadIdx.x >> 5;
  uint32_t lane = threadIdx.x & 31u;
  uint32_t gRow = blockIdx.x * 8u + warp;
  uint32_t slot = gRow / hidden;
  if (slot >= 8u) return;
  uint32_t row = gRow - slot * hidden;

  uint32_t e = __ldg(reinterpret_cast<const uint32_t*>(router_va) + slot);
  float rw = __ldg(reinterpret_cast<const float*>(router_va + 32ull) + slot);
  uint32_t kBlocks = moeMlp >> 7;
  uint32_t mBlocks = hidden >> 7;

  const uint8_t* wRow = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + (static_cast<uint64_t>(e) * hidden + row) * moeMlp;
  const float* sRow = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
      + (static_cast<uint64_t>(e) * mBlocks + (row >> 7)) * kBlocks;
  const uint4* gX = reinterpret_cast<const uint4*>(moe_h_va) + ((slot * moeMlp) >> 3);

  uint32_t blk_in_step = lane >> 3; // 0..3
  uint32_t col_in_blk = lane & 7u;  // 0..7
  float acc = 0.0f;

  if (kBlocks == 6u) {
    uint32_t wo0 = (blk_in_step << 7) + (col_in_blk << 4);
    uint32_t xi0 = (blk_in_step << 4) + (col_in_blk << 1);
    uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wRow + wo0));
    uint4 x0a = __ldg(gX + xi0);
    uint4 x0b = __ldg(gX + xi0 + 1u);
    float sc0 = __ldg(sRow + blk_in_step);
    uint32_t kb1 = blk_in_step + 4u;
    uint4 fw1 = make_uint4(0u, 0u, 0u, 0u), x1a = make_uint4(0u, 0u, 0u, 0u), x1b = make_uint4(0u, 0u, 0u, 0u);
    float sc1 = 0.0f;
    if (kb1 < 6u) {
      uint32_t wo1 = (kb1 << 7) + (col_in_blk << 4);
      uint32_t xi1 = (kb1 << 4) + (col_in_blk << 1);
      fw1 = __ldg(reinterpret_cast<const uint4*>(wRow + wo1));
      x1a = __ldg(gX + xi1);
      x1b = __ldg(gX + xi1 + 1u);
      sc1 = __ldg(sRow + kb1);
    }
    acc = fmaf(dot_e4m3x16_bf16x16(fw0, x0a, x0b), sc0, acc);
    if (kb1 < 6u) acc = fmaf(dot_e4m3x16_bf16x16(fw1, x1a, x1b), sc1, acc);
  } else {
    for (uint32_t kb = blk_in_step; kb < kBlocks; kb += 4u) {
      uint32_t wo0 = (kb << 7) + (col_in_blk << 4);
      uint32_t xi0 = (kb << 4) + (col_in_blk << 1);
      uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wRow + wo0));
      uint4 x0a = __ldg(gX + xi0);
      uint4 x0b = __ldg(gX + xi0 + 1u);
      acc = fmaf(dot_e4m3x16_bf16x16(fw0, x0a, x0b), __ldg(sRow + kb), acc);
    }
  }
  float sum = warp_sum(acc);
  if (lane == 0u) reinterpret_cast<float*>(dec_moe_out_va)[slot * hidden + row] = sum * rw;
}

// ============================================================================
// 4b. hopper_dec_moe_reduce_add_rms: sum 8 expert outputs + residual + RMSNorm
//     Replaces separate dAddRms at j+10.
//     p[0]=normOff (uint32 words), p[1]=hidden (2048), p[2]=bits(1/hidden), p[3]=topK (8)
//     grid = 1, block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_moe_reduce_add_rms(
    uint64_t w_va, uint64_t p_va, uint64_t dec_moe_out_va, uint64_t x_va, uint64_t xg_va) {
  __shared__ float ssum[8];
  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t hidden = p[1];
  float inv_h = __uint_as_float(p[2]);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2));
  const float* gMoe = reinterpret_cast<const float*>(dec_moe_out_va);
  float* gX = reinterpret_cast<float*>(x_va);
  uint16_t* gXg = reinterpret_cast<uint16_t*>(xg_va);
  uint32_t tid = threadIdx.x;

  if (hidden == 2048u) {
    uint32_t i0 = tid * 4u;
    uint32_t i1 = i0 + 1024u;
    float4 xv0 = *reinterpret_cast<const float4*>(gX + i0);
    float4 xv1 = *reinterpret_cast<const float4*>(gX + i1);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      const float* row = gMoe + static_cast<uint64_t>(k) * 2048u;
      float4 m0 = __ldg(reinterpret_cast<const float4*>(row + i0));
      float4 m1 = __ldg(reinterpret_cast<const float4*>(row + i1));
      xv0.x += m0.x; xv0.y += m0.y; xv0.z += m0.z; xv0.w += m0.w;
      xv1.x += m1.x; xv1.y += m1.y; xv1.z += m1.z; xv1.w += m1.w;
    }
    *reinterpret_cast<float4*>(gX + i0) = xv0;
    *reinterpret_cast<float4*>(gX + i1) = xv1;
    float e = fmaf(xv0.x, xv0.x, fmaf(xv0.y, xv0.y, fmaf(xv0.z, xv0.z, xv0.w * xv0.w)));
    e = fmaf(xv1.x, xv1.x, fmaf(xv1.y, xv1.y, fmaf(xv1.z, xv1.z, fmaf(xv1.w, xv1.w, e))));
    float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
    uint2 gp0 = __ldg(reinterpret_cast<const uint2*>(gain + i0));
    uint2 gp1 = __ldg(reinterpret_cast<const uint2*>(gain + i1));
    *reinterpret_cast<uint2*>(gXg + i0) = make_uint2(
        f32x2_to_bf16x2(xv0.x * scale * bf16_lo(gp0.x), xv0.y * scale * bf16_hi(gp0.x)),
        f32x2_to_bf16x2(xv0.z * scale * bf16_lo(gp0.y), xv0.w * scale * bf16_hi(gp0.y)));
    *reinterpret_cast<uint2*>(gXg + i1) = make_uint2(
        f32x2_to_bf16x2(xv1.x * scale * bf16_lo(gp1.x), xv1.y * scale * bf16_hi(gp1.x)),
        f32x2_to_bf16x2(xv1.z * scale * bf16_lo(gp1.y), xv1.w * scale * bf16_hi(gp1.y)));
    return;
  }

  float e = 0.0f;
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      float4 mv = __ldg(reinterpret_cast<const float4*>(gMoe + static_cast<uint64_t>(k) * hidden + i));
      xv.x += mv.x; xv.y += mv.y; xv.z += mv.z; xv.w += mv.w;
    }
    *reinterpret_cast<float4*>(gX + i) = xv;
    e = fmaf(xv.x, xv.x, e);
    e = fmaf(xv.y, xv.y, e);
    e = fmaf(xv.z, xv.z, e);
    e = fmaf(xv.w, xv.w, e);
  }
  float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    uint2 gp = __ldg(reinterpret_cast<const uint2*>(gain + i));
    *reinterpret_cast<uint2*>(gXg + i) = make_uint2(
        f32x2_to_bf16x2(xv.x * scale * bf16_lo(gp.x), xv.y * scale * bf16_hi(gp.x)),
        f32x2_to_bf16x2(xv.z * scale * bf16_lo(gp.y), xv.w * scale * bf16_hi(gp.y)));
  }
}

// ============================================================================
// 4c. hopper_dec_moe_flash_att_split: GQA-8 coalesced Split-K FlashDecoding
//     Processes all 8 qHeads sharing 1 kvHead in a single CTA (8x less KV reads).
//     32 splits along pos -> grid = kvHeads * 32 (128 CTAs on Qwen3-Coder-30B-A3B).
//     3-stage cp.async pipeline (sK: 24 KiB, sV: 30 KiB, sScore/sProb: 2 KiB = 56 KiB).
//     p[0]=c, p[1]=most, p[2]=kDim, p[3]=gqaLog2
//     g[0]=pos, g[1]=slotElemOff
//     split_va layout: (h * 32 + split) * 130 floats = (m, l, o[0..127])
//     grid = kvHeads * 32, block = 256 (1 warp per qHead in GQA-8 group)
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_dec_moe_flash_att_split(
    uint64_t p_va, uint64_t g_va,
    uint64_t q_va, uint64_t kc_va, uint64_t vc_va, uint64_t split_va) {
  constexpr uint32_t TILE = 32;
  constexpr uint32_t STAGES = 3;
  constexpr uint32_t SV_STRIDE = 40; // 80 B/row (16B-aligned, reduces bank conflicts)
  constexpr uint32_t K_STAGE_ELEMS = TILE * 128u;
  constexpr uint32_t V_STAGE_ELEMS = 128u * SV_STRIDE;
  constexpr uint32_t K_STAGE_BYTES = K_STAGE_ELEMS * 2u; // 8 KiB
  constexpr uint32_t V_STAGE_BYTES = V_STAGE_ELEMS * 2u; // 10 KiB
  constexpr float kScaleLog2 = 0.08838834764831845f * 1.4426950408889634f;

  __shared__ __align__(16) uint16_t sK[STAGES * K_STAGE_ELEMS]; // 24 KiB
  __shared__ __align__(16) uint16_t sV[STAGES * V_STAGE_ELEMS]; // 30 KiB
  __shared__ float sScore[8][32];                               // 1 KiB
  __shared__ float sProb[8][32];                                // 1 KiB

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  const uint32_t* g = reinterpret_cast<const uint32_t*>(g_va);
  uint32_t pos = g[0];
  uint32_t total = pos + 1u;
  uint32_t total_tiles = (total + 31u) >> 5;
  uint32_t tiles_per_split = (total_tiles + 31u) >> 5;
  uint32_t kvh = blockIdx.x >> 5;
  uint32_t split = blockIdx.x & 31u;
  uint32_t t_start = split * tiles_per_split;
  uint32_t t_end = t_start + tiles_per_split;
  if (t_end > total_tiles) t_end = total_tiles;

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  uint32_t d0 = lane * 4u;
  uint32_t h = (kvh << 3) + warp;
  float* dst = reinterpret_cast<float*>(split_va) + static_cast<uint64_t>(h * 32u + split) * 130u;

  if (t_start >= t_end) {
    if (lane == 0u) {
      dst[0] = -1e30f;
      dst[1] = 0.0f;
    }
    *reinterpret_cast<float2*>(dst + 2u + d0) = make_float2(0.0f, 0.0f);
    *reinterpret_cast<float2*>(dst + 2u + d0 + 2u) = make_float2(0.0f, 0.0f);
    return;
  }

  uint64_t c_base = static_cast<uint64_t>(p[0]) + static_cast<uint64_t>(g[1]);
  uint32_t most = p[1];
  uint32_t kDim = p[2];

  float4 qv = *reinterpret_cast<const float4*>(reinterpret_cast<const float*>(q_va) + h * 128u + d0);
  const uint16_t* gKc = reinterpret_cast<const uint16_t*>(kc_va) + c_base + kvh * 128u;
  const uint16_t* gVc = reinterpret_cast<const uint16_t*>(vc_va) + c_base
      + static_cast<uint64_t>(kvh * 128u) * most;

  uint32_t sKBase = smem_addr(sK);
  uint32_t sVBase = smem_addr(sV);
  bool most_aligned8 = ((most & 7u) == 0u);

  auto issue_kv = [&](uint32_t stage, uint32_t tile_idx) {
    uint32_t kp0 = tile_idx << 5;
    uint32_t tn = (kp0 + 32u <= total) ? 32u : (total - kp0);
    if (tn == 32u && most_aligned8) {
      uint32_t kDst = sKBase + stage * K_STAGE_BYTES;
      uint32_t vDst = sVBase + stage * V_STAGE_BYTES;
      #pragma unroll
      for (uint32_t i = 0; i < 2; i++) {
        uint32_t ch = tid + i * 256u; // 0..511
        uint32_t row = ch >> 4;       // 0..31
        uint32_t col16 = ch & 15u;    // 0..15 (8 BF16 = 16 B)
        cp_async_cg_16_pred(kDst + row * 256u + (col16 << 4),
                            gKc + static_cast<uint64_t>(kp0 + row) * kDim + (col16 << 3), 16);
      }
      #pragma unroll
      for (uint32_t i = 0; i < 2; i++) {
        uint32_t ch = tid + i * 256u; // 0..511
        uint32_t d = ch >> 2;         // 0..127
        uint32_t j8 = ch & 3u;        // 0..3 (8 BF16 = 16 B)
        cp_async_cg_16_pred(vDst + d * (SV_STRIDE * 2u) + (j8 << 4),
                            gVc + static_cast<uint64_t>(d) * most + kp0 + (j8 << 3), 16);
      }
      cp_async_commit();
    } else {
      uint16_t* kStage = sK + stage * K_STAGE_ELEMS;
      uint16_t* vStage = sV + stage * V_STAGE_ELEMS;
      #pragma unroll
      for (uint32_t i = 0; i < 2; i++) {
        uint32_t ch = tid + i * 256u;
        uint32_t row = ch >> 4;
        uint32_t col16 = ch & 15u;
        uint4 kv = (row < tn)
            ? __ldg(reinterpret_cast<const uint4*>(gKc + static_cast<uint64_t>(kp0 + row) * kDim + (col16 << 3)))
            : make_uint4(0u, 0u, 0u, 0u);
        *reinterpret_cast<uint4*>(kStage + row * 128u + (col16 << 3)) = kv;
      }
      #pragma unroll
      for (uint32_t i = 0; i < 2; i++) {
        uint32_t ch = tid + i * 256u;
        uint32_t d = ch >> 2;
        uint32_t j0 = (ch & 3u) << 3;
        #pragma unroll
        for (uint32_t u = 0; u < 8u; u++) {
          uint32_t j = j0 + u;
          vStage[d * SV_STRIDE + j] = (j < tn)
              ? __ldg(gVc + static_cast<uint64_t>(d) * most + kp0 + j)
              : static_cast<uint16_t>(0u);
        }
      }
      cp_async_commit();
    }
  };

  uint32_t n_tiles = t_end - t_start;
  issue_kv(0u, t_start);
  if (1u < n_tiles) issue_kv(1u, t_start + 1u);

  float m = -1e30f;
  float l = 0.0f;
  float o0 = 0.0f, o1 = 0.0f, o2 = 0.0f, o3 = 0.0f;

  uint32_t rd = 0u;
  uint32_t wr = 2u;
  for (uint32_t it = 0; it < n_tiles; it++) {
    uint32_t t = t_start + it;
    uint32_t kp0 = t << 5;
    uint32_t tn = (kp0 + 32u <= total) ? 32u : (total - kp0);

    if (it + 1u < n_tiles) cp_async_wait<1>();
    else cp_async_wait<0>();
    __syncthreads();

    if (it + 2u < n_tiles) issue_kv(wr, t + 2u);

    const uint16_t* kPtr = sK + rd * K_STAGE_ELEMS + d0;
    if (tn == 32u) {
      #pragma unroll 4
      for (uint32_t j = 0; j < 32u; j++) {
        uint2 pk = *reinterpret_cast<const uint2*>(kPtr + j * 128u);
        float dot = fmaf(qv.x, bf16_lo(pk.x), fmaf(qv.y, bf16_hi(pk.x), fmaf(qv.z, bf16_lo(pk.y), qv.w * bf16_hi(pk.y))));
        float sc = warp_sum(dot) * kScaleLog2;
        if (lane == 0u) sScore[warp][j] = sc;
      }
    } else {
      for (uint32_t j = 0; j < tn; j++) {
        uint2 pk = *reinterpret_cast<const uint2*>(kPtr + j * 128u);
        float dot = fmaf(qv.x, bf16_lo(pk.x), fmaf(qv.y, bf16_hi(pk.x), fmaf(qv.z, bf16_lo(pk.y), qv.w * bf16_hi(pk.y))));
        float sc = warp_sum(dot) * kScaleLog2;
        if (lane == 0u) sScore[warp][j] = sc;
      }
    }
    __syncwarp();

    float my_sc = (lane < tn) ? sScore[warp][lane] : -1e30f;
    float tile_m = warp_max(my_sc);
    float m_new = fmaxf(m, tile_m);
    float alpha = (l > 0.0f) ? fast_exp2(m - m_new) : 0.0f;
    float pw = (lane < tn) ? fast_exp2(my_sc - m_new) : 0.0f;
    float tile_l = warp_sum(pw);
    sProb[warp][lane] = pw;
    __syncwarp();

    m = m_new;
    l = fmaf(l, alpha, tile_l);
    o0 *= alpha; o1 *= alpha; o2 *= alpha; o3 *= alpha;

    const uint16_t* v0 = sV + rd * V_STAGE_ELEMS + (d0 + 0u) * SV_STRIDE;
    const uint16_t* v1 = v0 + SV_STRIDE;
    const uint16_t* v2 = v1 + SV_STRIDE;
    const uint16_t* v3 = v2 + SV_STRIDE;
    if (tn == 32u) {
      #pragma unroll
      for (uint32_t j = 0; j < 32u; j += 4u) {
        float4 pv = *reinterpret_cast<const float4*>(&sProb[warp][j]);
        uint2 w0 = *reinterpret_cast<const uint2*>(v0 + j);
        uint2 w1 = *reinterpret_cast<const uint2*>(v1 + j);
        uint2 w2 = *reinterpret_cast<const uint2*>(v2 + j);
        uint2 w3 = *reinterpret_cast<const uint2*>(v3 + j);
        o0 = fmaf(pv.x, bf16_lo(w0.x), fmaf(pv.y, bf16_hi(w0.x), fmaf(pv.z, bf16_lo(w0.y), fmaf(pv.w, bf16_hi(w0.y), o0))));
        o1 = fmaf(pv.x, bf16_lo(w1.x), fmaf(pv.y, bf16_hi(w1.x), fmaf(pv.z, bf16_lo(w1.y), fmaf(pv.w, bf16_hi(w1.y), o1))));
        o2 = fmaf(pv.x, bf16_lo(w2.x), fmaf(pv.y, bf16_hi(w2.x), fmaf(pv.z, bf16_lo(w2.y), fmaf(pv.w, bf16_hi(w2.y), o2))));
        o3 = fmaf(pv.x, bf16_lo(w3.x), fmaf(pv.y, bf16_hi(w3.x), fmaf(pv.z, bf16_lo(w3.y), fmaf(pv.w, bf16_hi(w3.y), o3))));
      }
    } else {
      for (uint32_t j = 0; j < tn; j++) {
        float pv = sProb[warp][j];
        o0 = fmaf(pv, bf16_to_f32(v0[j]), o0);
        o1 = fmaf(pv, bf16_to_f32(v1[j]), o1);
        o2 = fmaf(pv, bf16_to_f32(v2[j]), o2);
        o3 = fmaf(pv, bf16_to_f32(v3[j]), o3);
      }
    }

    if (++rd == STAGES) rd = 0u;
    if (++wr == STAGES) wr = 0u;
  }

  if (lane == 0u) {
    dst[0] = m;
    dst[1] = l;
  }
  *reinterpret_cast<float2*>(dst + 2u + d0) = make_float2(o0, o1);
  *reinterpret_cast<float2*>(dst + 2u + d0 + 2u) = make_float2(o2, o3);
}

// ============================================================================
// 4d. hopper_dec_moe_flash_att_reduce: merge 32 splits per qHead -> BF16 att
//     p[0]=qHeads
//     grid = qHeads, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_dec_moe_flash_att_reduce(
    uint64_t p_va, uint64_t split_va, uint64_t att_va) {
  (void)p_va;
  __shared__ float sSc[32];
  __shared__ float sInvGl;
  uint32_t h = blockIdx.x;
  uint32_t d = threadIdx.x;
  const float* src = reinterpret_cast<const float*>(split_va) + static_cast<uint64_t>(h * 32u) * 130u;

  if (d < 32u) {
    float ms = src[d * 130u + 0u];
    float ls = src[d * 130u + 1u];
    float gm = warp_max((ls > 0.0f) ? ms : -1e30f);
    float sc = (ls > 0.0f) ? fast_exp2(ms - gm) : 0.0f;
    float gl = warp_sum(ls * sc);
    sSc[d] = sc;
    if (d == 0u) sInvGl = (gl > 0.0f) ? (1.0f / gl) : 0.0f;
  }
  __syncthreads();

  float acc = 0.0f;
  #pragma unroll 8
  for (uint32_t s = 0; s < 32u; s++) {
    acc = fmaf(src[s * 130u + 2u + d], sSc[s], acc);
  }
  reinterpret_cast<uint16_t*>(att_va)[h * 128u + d] = f32_to_bf16(acc * sInvGl);
}

// ============================================================================
// 5. hopper_pre_fp8_gemm: Y_fp32[n, M] = X_bf16[n, K] @ dequant(W_fp8[M, K])^T
//    BM=128 (2 warpgroups), BN=64, BK=64, 3 stages (72 KiB smem), 128B swizzle.
//    Upgraded to 16-byte uint4 FP8 loads overlapped with wgmma_m64n64k16_bf16.
//    p[0]=wOff, p[1]=scaleOff, p[2]=M, p[3]=K
//    grid = (M / 128) * (prefillBatch / 64), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_fp8_gemm(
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
  uint32_t M = p[2];
  uint32_t K = p[3];

  uint32_t nTiles = (n + 63u) >> 6;
  uint32_t maxNTiles = gridDim.x / (M >> 7);
  uint32_t g = blockIdx.x;
  uint32_t tileM = g / maxNTiles;
  uint32_t tileN = g - tileM * maxNTiles;
  if (tileN >= nTiles) return;

  uint32_t mBase = tileM * BM;
  uint32_t tBase = tileN * BN;
  uint32_t kTiles = K >> 6;
  uint32_t kBlocks = K >> 7;

  const uint8_t* gW = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(mBase) * K;
  const float* gScale = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
      + static_cast<uint64_t>(tileM) * kBlocks;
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

  uint32_t wRow0 = tid >> 2;             // 0..63
  uint32_t wRow1 = wRow0 + 64u;          // 64..127
  uint32_t wCol16 = tid & 3u;            // 0..3 (16 FP8 -> 2 swizzled 16B BF16 chunks)
  const uint8_t* wSrc0 = gW + static_cast<uint64_t>(wRow0) * K + (wCol16 << 4);
  const uint8_t* wSrc1 = gW + static_cast<uint64_t>(wRow1) * K + (wCol16 << 4);

  uint32_t xRow0 = tid >> 3;             // 0..31
  uint32_t xRow1 = xRow0 + 32u;          // 32..63
  uint32_t xCol = tid & 7u;              // 0..7
  uint32_t xSwz = xCol ^ (xRow0 & 7u);
  uint32_t xSOff0 = xRow0 * 128u + (xSwz << 4);
  uint32_t xSOff1 = xRow1 * 128u + (xSwz << 4);
  int xSz0 = (tBase + xRow0 < n) ? 16 : 0;
  int xSz1 = (tBase + xRow1 < n) ? 16 : 0;
  const uint8_t* xSrc0 = gX + static_cast<uint64_t>(xRow0) * kRowBytes + (xCol << 4);
  const uint8_t* xSrc1 = gX + static_cast<uint64_t>(xRow1) * kRowBytes + (xCol << 4);

  auto load_stage_w = [&](uint32_t stage, uint32_t kt) {
    float sc = __ldg(gScale + (kt >> 1));
    uint32_t kOff = kt << 6;
    uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wSrc0 + kOff));
    uint4 fw1 = __ldg(reinterpret_cast<const uint4*>(wSrc1 + kOff));
    uint8_t* dstStage = reinterpret_cast<uint8_t*>(sW) + stage * W_STAGE_BYTES;
    store_e4m3x16_scaled_bf16_sw128(dstStage, wRow0, wCol16, fw0, sc);
    store_e4m3x16_scaled_bf16_sw128(dstStage, wRow1, wCol16, fw1, sc);
  };

  auto issue_stage_x = [&](uint32_t stage, uint32_t kt) {
    uint32_t xDst = sXBase + stage * X_STAGE_BYTES;
    uint32_t kOff = kt << 7;
    cp_async_cg_16_pred(xDst + xSOff0, xSrc0 + kOff, xSz0);
    cp_async_cg_16_pred(xDst + xSOff1, xSrc1 + kOff, xSz1);
    cp_async_commit();
  };

  load_stage_w(0, 0);
  issue_stage_x(0, 0);
  if (1u < kTiles) {
    load_stage_w(1, 1);
    issue_stage_x(1, 1);
  }
  __syncthreads();

  float d[32];
  #pragma unroll
  for (int i = 0; i < 32; i++) d[i] = 0.0f;

  uint32_t wgWOff = wg * 64u * 128u;
  uint32_t rd = 0u;
  uint32_t wr = 2u;
  for (uint32_t kt = 0; kt < kTiles; kt++) {
    if (kt + 1u < kTiles) cp_async_wait<1>();
    else cp_async_wait<0>();
    __syncthreads();

    uint32_t aBase = sWBase + rd * W_STAGE_BYTES + wgWOff;
    uint32_t bBase = sXBase + rd * X_STAGE_BYTES;
    wgmma_fence();
    #pragma unroll
    for (uint32_t k = 0; k < 4; k++) {
      wgmma_m64n64k16_bf16(d, make_gmma_desc_sw128(aBase + k * 32u),
                              make_gmma_desc_sw128(bBase + k * 32u));
    }
    wgmma_commit();

    uint32_t pf_kt = kt + 2u;
    if (pf_kt < kTiles) {
      wgmma_wait<1>();
      __syncthreads();
      load_stage_w(wr, pf_kt);
      issue_stage_x(wr, pf_kt);
    }
    if (++rd == STAGES) rd = 0u;
    if (++wr == STAGES) wr = 0u;
  }
  wgmma_wait<0>();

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
// 6. hopper_pre_moe_router: batched router (1 CTA per token)
//    p[0]=routerOff, p[1]=numExperts (128), p[2]=hidden (2048)
//    topk_va layout: 64 bytes/tok = uint32_t ids[8] (+0), float weights[8] (+32)
//    grid = prefillBatch (256), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_moe_router(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va, uint64_t xn_va, uint64_t topk_va) {
  __shared__ float slog[128];
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t hidden = p[2];
  const uint8_t* wBase = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2));
  const uint16_t* xRow = reinterpret_cast<const uint16_t*>(xn_va) + static_cast<uint64_t>(t) * hidden;
  uint32_t* outIds = reinterpret_cast<uint32_t*>(topk_va + static_cast<uint64_t>(t) * 64ull);
  float* outWeights = reinterpret_cast<float*>(topk_va + static_cast<uint64_t>(t) * 64ull + 32ull);
  router_topk8_128(wBase, hidden, xRow, outIds, outWeights, slog);
}

// ============================================================================
// 7. hopper_pre_moe_bucket: deterministic atomic-free expert bucketing
//    bucket_va layout:
//      +0:    uint32_t counts[128]
//      +512:  uint32_t offsets[129]
//      +1024: uint2 sorted[n * 8]  (.x = (tok << 3) | slot_k, .y = bits(weight))
//    grid = 1, block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_pre_moe_bucket(
    uint64_t p_va, uint64_t ctrl_va, uint64_t topk_va, uint64_t bucket_va) {
  (void)p_va;
  __shared__ uint32_t sCounts[128];
  __shared__ uint32_t sOffsets[129];

  uint32_t e = threadIdx.x;
  uint32_t n = reinterpret_cast<const uint32_t*>(ctrl_va)[1];
  uint32_t* gCounts = reinterpret_cast<uint32_t*>(bucket_va);
  uint32_t* gOffsets = reinterpret_cast<uint32_t*>(bucket_va + 512ull);
  uint2* gSorted = reinterpret_cast<uint2*>(bucket_va + 1024ull);

  uint32_t c = 0u;
  for (uint32_t t = 0; t < n; t++) {
    const uint32_t* ids = reinterpret_cast<const uint32_t*>(topk_va + static_cast<uint64_t>(t) * 64ull);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      if (ids[k] == e) c++;
    }
  }
  sCounts[e] = c;
  gCounts[e] = c;
  __syncthreads();

  if (e == 0u) {
    uint32_t acc = 0u;
    sOffsets[0] = 0u;
    gOffsets[0] = 0u;
    for (uint32_t i = 0; i < 128u; i++) {
      acc += sCounts[i];
      sOffsets[i + 1u] = acc;
      gOffsets[i + 1u] = acc;
    }
  }
  __syncthreads();

  uint32_t pos = sOffsets[e];
  for (uint32_t t = 0; t < n; t++) {
    const uint8_t* rec = reinterpret_cast<const uint8_t*>(topk_va + static_cast<uint64_t>(t) * 64ull);
    const uint32_t* ids = reinterpret_cast<const uint32_t*>(rec);
    const float* wts = reinterpret_cast<const float*>(rec + 32);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      if (ids[k] == e) {
        gSorted[pos++] = make_uint2((t << 3) | k, __float_as_uint(wts[k]));
      }
    }
  }
}

// ============================================================================
// 8. hopper_pre_moe_gateup_silu: 2-stage double-buffered WGMMA (m64n64k16)
//    sW[0] = gate, sW[1] = up (16 KiB); sX[0..1] = double-buffered BF16 (16 KiB).
//    At prefillBatch=1024 (avg 64 tok/expert), BN=64 cuts weight reloads 2x vs BN=32.
//    16-byte uint4 FP8 loads overlap up load with gate WGMMA and next_kt x/gate
//    loads with up WGMMA. Skips empty experts immediately.
//    p[0]=expGateUpOff, p[1]=expGateUpScaleOff, p[2]=moeMlp (768), p[3]=hidden (2048)
//    grid = 128 * (moeMlp / 64), block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128, 4)
void hopper_pre_moe_gateup_silu(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va,
    uint64_t xn_va, uint64_t bucket_va, uint64_t moe_h_va) {
  (void)ctrl_va;
  constexpr uint32_t W_STAGE_BYTES = 64u * 64u * 2u; // 8 KiB
  constexpr uint32_t X_STAGE_BYTES = 64u * 64u * 2u; // 8 KiB
  __shared__ __align__(1024) uint16_t sW[2 * 64 * 64]; // 16 KiB (0=gate, 1=up)
  __shared__ __align__(1024) uint16_t sX[2 * 64 * 64]; // 16 KiB
  __shared__ uint32_t sTok[64];

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t moeMlp = p[2];
  uint32_t hidden = p[3];
  uint32_t tilesM = moeMlp >> 6;
  uint32_t e = blockIdx.x / tilesM;
  uint32_t tileM = blockIdx.x - e * tilesM;

  uint32_t cnt = reinterpret_cast<const uint32_t*>(bucket_va)[e];
  if (cnt == 0u) return;
  uint32_t start = reinterpret_cast<const uint32_t*>(bucket_va + 512ull)[e];
  const uint2* gSorted = reinterpret_cast<const uint2*>(bucket_va + 1024ull) + start;

  uint32_t mBase = tileM * 64u;
  uint32_t mBlk = mBase >> 7;
  uint32_t kTiles = hidden >> 6;
  uint32_t kBlocks = hidden >> 7;
  uint32_t mBlocks = moeMlp >> 7;

  const uint8_t* wExp = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + static_cast<uint64_t>(e) * (2ull * static_cast<uint64_t>(moeMlp) * hidden);
  const uint8_t* gGate = wExp + static_cast<uint64_t>(mBase) * hidden;
  const uint8_t* gUp   = wExp + static_cast<uint64_t>(mBase + moeMlp) * hidden;

  const float* sExp = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
      + static_cast<uint64_t>(e) * (2u * mBlocks * kBlocks);
  const float* gSGate = sExp + mBlk * kBlocks;
  const float* gSUp   = sExp + (mBlocks + mBlk) * kBlocks;

  const uint16_t* gXn = reinterpret_cast<const uint16_t*>(xn_va);
  uint16_t* gH = reinterpret_cast<uint16_t*>(moe_h_va) + static_cast<uint64_t>(start) * moeMlp;

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  uint32_t sWBase = smem_addr(sW);
  uint32_t sXBase = smem_addr(sX);
  uint8_t* sWBytes = reinterpret_cast<uint8_t*>(sW);

  uint32_t wRow0 = tid >> 2;             // 0..31
  uint32_t wRow1 = wRow0 + 32u;          // 32..63
  uint32_t wCol16 = tid & 3u;            // 0..3
  const uint8_t* gSrc0 = gGate + static_cast<uint64_t>(wRow0) * hidden + (wCol16 << 4);
  const uint8_t* gSrc1 = gGate + static_cast<uint64_t>(wRow1) * hidden + (wCol16 << 4);
  const uint8_t* uSrc0 = gUp   + static_cast<uint64_t>(wRow0) * hidden + (wCol16 << 4);
  const uint8_t* uSrc1 = gUp   + static_cast<uint64_t>(wRow1) * hidden + (wCol16 << 4);

  uint32_t xRow0 = tid >> 3;             // 0..15
  uint32_t xCol = tid & 7u;              // 0..7
  uint32_t xSwz = xCol ^ (xRow0 & 7u);
  uint32_t xSOffBase = xRow0 * 128u + (xSwz << 4);

  auto load_w = [&](uint32_t stage, const uint8_t* src0, const uint8_t* src1, float sc, uint32_t kt) {
    uint32_t kOff = kt << 6;
    uint4 fw0, fw1;
    ldg2_u4(src0 + kOff, src1 + kOff, fw0, fw1);
    uint8_t* dst = sWBytes + stage * W_STAGE_BYTES;
    store_e4m3x16_scaled_bf16_sw128(dst, wRow0, wCol16, fw0, sc);
    store_e4m3x16_scaled_bf16_sw128(dst, wRow1, wCol16, fw1, sc);
  };

  uint32_t row0 = mBase + warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;

  for (uint32_t chunk = 0; chunk < cnt; chunk += 64u) {
    uint32_t bn = cnt - chunk;
    if (bn > 64u) bn = 64u;

    if (tid < 64u) {
      sTok[tid] = (tid < bn) ? (gSorted[chunk + tid].x >> 3) : 0u;
    }
    __syncthreads();

    auto issue_x = [&](uint32_t stage, uint32_t kt) {
      uint32_t dst = sXBase + stage * X_STAGE_BYTES;
      uint32_t kOff = (kt << 6) + (xCol << 3);
      #pragma unroll
      for (uint32_t i = 0; i < 4; i++) {
        uint32_t xr = xRow0 + i * 16u;
        int sz = (xr < bn) ? 16 : 0;
        cp_async_cg_16_pred(dst + xSOffBase + i * 2048u,
                            gXn + static_cast<uint64_t>(sTok[xr]) * hidden + kOff, sz);
      }
      cp_async_commit();
    };

    float dg[32];
    float du[32];
    #pragma unroll
    for (int i = 0; i < 32; i++) { dg[i] = 0.0f; du[i] = 0.0f; }

    issue_x(0u, 0u);
    load_w(0u, gSrc0, gSrc1, __ldg(gSGate), 0u);

    for (uint32_t kt = 0; kt < kTiles; kt++) {
      uint32_t xs = kt & 1u;
      uint32_t xns = xs ^ 1u;
      uint32_t next_kt = kt + 1u;

      cp_async_wait<0>();
      __syncthreads();

      uint32_t xb = sXBase + xs * X_STAGE_BYTES;
      wgmma_fence();
      #pragma unroll
      for (uint32_t k = 0; k < 4; k++) {
        wgmma_m64n64k16_bf16(dg, make_gmma_desc_sw128(sWBase + k * 32u),
                                make_gmma_desc_sw128(xb + k * 32u));
      }
      wgmma_commit();

      wgmma_wait<1>();
      __syncthreads();
      if (next_kt < kTiles) issue_x(xns, next_kt);
      load_w(1u, uSrc0, uSrc1, __ldg(gSUp + (kt >> 1)), kt);
      __syncthreads();

      wgmma_fence();
      #pragma unroll
      for (uint32_t k = 0; k < 4; k++) {
        wgmma_m64n64k16_bf16(du, make_gmma_desc_sw128(sWBase + W_STAGE_BYTES + k * 32u),
                                make_gmma_desc_sw128(xb + k * 32u));
      }
      wgmma_commit();

      if (next_kt < kTiles) {
        wgmma_wait<1>();
        __syncthreads();
        load_w(0u, gSrc0, gSrc1, __ldg(gSGate + (next_kt >> 1)), next_kt);
      }
    }
    wgmma_wait<0>();

    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      uint32_t t0 = j * 8u + col_base;
      uint32_t t1 = t0 + 1u;
      if (t0 < bn) {
        float g0 = dg[j * 4u + 0u], u0 = du[j * 4u + 0u];
        float g1 = dg[j * 4u + 2u], u1 = du[j * 4u + 2u];
        gH[static_cast<uint64_t>(chunk + t0) * moeMlp + row0] = f32_to_bf16((g0 / (1.0f + __expf(-g0))) * u0);
        gH[static_cast<uint64_t>(chunk + t0) * moeMlp + row1] = f32_to_bf16((g1 / (1.0f + __expf(-g1))) * u1);
      }
      if (t1 < bn) {
        float g0 = dg[j * 4u + 1u], u0 = du[j * 4u + 1u];
        float g1 = dg[j * 4u + 3u], u1 = du[j * 4u + 3u];
        gH[static_cast<uint64_t>(chunk + t1) * moeMlp + row0] = f32_to_bf16((g0 / (1.0f + __expf(-g0))) * u0);
        gH[static_cast<uint64_t>(chunk + t1) * moeMlp + row1] = f32_to_bf16((g1 / (1.0f + __expf(-g1))) * u1);
      }
    }
    if (chunk + 64u < cnt) __syncthreads();
  }
}

// ============================================================================
// 9. hopper_pre_moe_down: 3-stage pipelined WGMMA (m64n64k16)
//    sW = 3 * 8 KiB (24 KiB), sX = 3 * 8 KiB (24 KiB) -> 48 KiB smem.
//    16-byte uint4 FP8 loads overlap pf_kt=kt+2 load with WGMMA(kt) via wgmma_wait<1>.
//    Deterministic scatter to moe_out[(tok * 8 + slot_k) * hidden + row] (zero atomics).
//    p[0]=expDownOff, p[1]=expDownScaleOff, p[2]=hidden (2048), p[3]=moeMlp (768)
//    grid = 128 * (hidden / 64), block = 128
// ============================================================================
extern "C" __global__ __launch_bounds__(128)
void hopper_pre_moe_down(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va,
    uint64_t moe_h_va, uint64_t bucket_va, uint64_t moe_out_va) {
  (void)ctrl_va;
  constexpr uint32_t STAGES = 3;
  constexpr uint32_t W_STAGE_BYTES = 64u * 64u * 2u; // 8 KiB
  constexpr uint32_t X_STAGE_BYTES = 64u * 64u * 2u; // 8 KiB
  __shared__ __align__(1024) uint16_t sW[STAGES * 64 * 64]; // 24 KiB
  __shared__ __align__(1024) uint16_t sX[STAGES * 64 * 64]; // 24 KiB

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t hidden = p[2];
  uint32_t moeMlp = p[3];
  uint32_t tilesM = hidden >> 6;
  uint32_t e = blockIdx.x / tilesM;
  uint32_t tileM = blockIdx.x - e * tilesM;

  uint32_t cnt = reinterpret_cast<const uint32_t*>(bucket_va)[e];
  if (cnt == 0u) return;
  uint32_t start = reinterpret_cast<const uint32_t*>(bucket_va + 512ull)[e];
  const uint2* gSorted = reinterpret_cast<const uint2*>(bucket_va + 1024ull) + start;

  uint32_t mBase = tileM * 64u;
  uint32_t mBlk = mBase >> 7;
  uint32_t kTiles = moeMlp >> 6;
  uint32_t kBlocks = moeMlp >> 7;
  uint32_t mBlocks = hidden >> 7;

  const uint8_t* gW = reinterpret_cast<const uint8_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2))
      + (static_cast<uint64_t>(e) * hidden + mBase) * moeMlp;
  const float* gS = reinterpret_cast<const float*>(w_va + (static_cast<uint64_t>(p[1]) << 2))
      + (static_cast<uint64_t>(e) * mBlocks + mBlk) * kBlocks;

  const uint16_t* gH = reinterpret_cast<const uint16_t*>(moe_h_va) + static_cast<uint64_t>(start) * moeMlp;
  float* gOut = reinterpret_cast<float*>(moe_out_va);

  uint32_t tid = threadIdx.x;
  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  uint32_t sWBase = smem_addr(sW);
  uint32_t sXBase = smem_addr(sX);
  uint8_t* sWBytes = reinterpret_cast<uint8_t*>(sW);

  uint32_t wRow0 = tid >> 2;             // 0..31
  uint32_t wRow1 = wRow0 + 32u;          // 32..63
  uint32_t wCol16 = tid & 3u;            // 0..3
  const uint8_t* wSrc0 = gW + static_cast<uint64_t>(wRow0) * moeMlp + (wCol16 << 4);
  const uint8_t* wSrc1 = gW + static_cast<uint64_t>(wRow1) * moeMlp + (wCol16 << 4);

  uint32_t xRow0 = tid >> 3;             // 0..15
  uint32_t xCol = tid & 7u;              // 0..7
  uint32_t xSwz = xCol ^ (xRow0 & 7u);
  uint32_t xSOffBase = xRow0 * 128u + (xSwz << 4);

  auto load_w = [&](uint32_t stage, float sc, uint32_t kt) {
    uint32_t kOff = kt << 6;
    uint4 fw0 = __ldg(reinterpret_cast<const uint4*>(wSrc0 + kOff));
    uint4 fw1 = __ldg(reinterpret_cast<const uint4*>(wSrc1 + kOff));
    uint8_t* dst = sWBytes + stage * W_STAGE_BYTES;
    store_e4m3x16_scaled_bf16_sw128(dst, wRow0, wCol16, fw0, sc);
    store_e4m3x16_scaled_bf16_sw128(dst, wRow1, wCol16, fw1, sc);
  };

  uint32_t row0 = mBase + warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;

  for (uint32_t chunk = 0; chunk < cnt; chunk += 64u) {
    uint32_t bn = cnt - chunk;
    if (bn > 64u) bn = 64u;

    auto issue_x = [&](uint32_t stage, uint32_t kt) {
      uint32_t dst = sXBase + stage * X_STAGE_BYTES;
      uint32_t kOff = (kt << 6) + (xCol << 3);
      #pragma unroll
      for (uint32_t i = 0; i < 4; i++) {
        uint32_t xr = xRow0 + i * 16u;
        uint32_t rIdx = (xr < bn) ? (chunk + xr) : chunk;
        int sz = (xr < bn) ? 16 : 0;
        cp_async_cg_16_pred(dst + xSOffBase + i * 2048u,
                            gH + static_cast<uint64_t>(rIdx) * moeMlp + kOff, sz);
      }
      cp_async_commit();
    };

    float d[32];
    #pragma unroll
    for (int i = 0; i < 32; i++) d[i] = 0.0f;

    load_w(0u, __ldg(gS), 0u);
    issue_x(0u, 0u);
    if (1u < kTiles) {
      load_w(1u, __ldg(gS), 1u);
      issue_x(1u, 1u);
    }
    __syncthreads();

    uint32_t rd = 0u;
    uint32_t wr = 2u;
    for (uint32_t kt = 0; kt < kTiles; kt++) {
      if (kt + 1u < kTiles) cp_async_wait<1>();
      else cp_async_wait<0>();
      __syncthreads();

      uint32_t aBase = sWBase + rd * W_STAGE_BYTES;
      uint32_t bBase = sXBase + rd * X_STAGE_BYTES;
      wgmma_fence();
      #pragma unroll
      for (uint32_t k = 0; k < 4; k++) {
        wgmma_m64n64k16_bf16(d, make_gmma_desc_sw128(aBase + k * 32u),
                                make_gmma_desc_sw128(bBase + k * 32u));
      }
      wgmma_commit();

      uint32_t pf_kt = kt + 2u;
      if (pf_kt < kTiles) {
        wgmma_wait<1>();
        __syncthreads();
        load_w(wr, __ldg(gS + (pf_kt >> 1)), pf_kt);
        issue_x(wr, pf_kt);
      }
      if (++rd == STAGES) rd = 0u;
      if (++wr == STAGES) wr = 0u;
    }
    wgmma_wait<0>();

    #pragma unroll
    for (uint32_t j = 0; j < 8; j++) {
      uint32_t t0 = j * 8u + col_base;
      uint32_t t1 = t0 + 1u;
      if (t0 < bn) {
        uint2 rec = gSorted[chunk + t0];
        float rw = __uint_as_float(rec.y);
        uint64_t dst = static_cast<uint64_t>(rec.x) * hidden;
        gOut[dst + row0] = d[j * 4u + 0u] * rw;
        gOut[dst + row1] = d[j * 4u + 2u] * rw;
      }
      if (t1 < bn) {
        uint2 rec = gSorted[chunk + t1];
        float rw = __uint_as_float(rec.y);
        uint64_t dst = static_cast<uint64_t>(rec.x) * hidden;
        gOut[dst + row0] = d[j * 4u + 1u] * rw;
        gOut[dst + row1] = d[j * 4u + 3u] * rw;
      }
    }
    if (chunk + 64u < cnt) __syncthreads();
  }
}

// ============================================================================
// 10. hopper_pre_moe_reduce_add_rms: sum 8 expert outputs + residual + RMSNorm
//     p[0]=normOff (uint32 words), p[1]=hidden, p[2]=bits(1/hidden), p[3]=topK (8)
//     grid = prefillBatch (256), block = 256
// ============================================================================
extern "C" __global__ __launch_bounds__(256)
void hopper_pre_moe_reduce_add_rms(
    uint64_t w_va, uint64_t p_va, uint64_t ctrl_va,
    uint64_t moe_out_va, uint64_t x_va, uint64_t xn_va) {
  __shared__ float ssum[8];
  const uint32_t* ctrl = reinterpret_cast<const uint32_t*>(ctrl_va);
  uint32_t t = blockIdx.x;
  if (t >= ctrl[1]) return;

  const uint32_t* p = reinterpret_cast<const uint32_t*>(p_va);
  uint32_t hidden = p[1];
  float inv_h = __uint_as_float(p[2]);
  const uint16_t* gain = reinterpret_cast<const uint16_t*>(w_va + (static_cast<uint64_t>(p[0]) << 2));
  const float* gMoe = reinterpret_cast<const float*>(moe_out_va) + static_cast<uint64_t>(t) * 8ull * hidden;
  float* gX = reinterpret_cast<float*>(x_va) + static_cast<uint64_t>(t) * hidden;
  uint16_t* gXn = reinterpret_cast<uint16_t*>(xn_va) + static_cast<uint64_t>(t) * hidden;
  uint32_t tid = threadIdx.x;

  if (hidden == 2048u) {
    uint32_t i0 = tid * 4u;
    uint32_t i1 = i0 + 1024u;
    float4 xv0 = *reinterpret_cast<const float4*>(gX + i0);
    float4 xv1 = *reinterpret_cast<const float4*>(gX + i1);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      const float* row = gMoe + static_cast<uint64_t>(k) * 2048u;
      float4 m0 = __ldg(reinterpret_cast<const float4*>(row + i0));
      float4 m1 = __ldg(reinterpret_cast<const float4*>(row + i1));
      xv0.x += m0.x; xv0.y += m0.y; xv0.z += m0.z; xv0.w += m0.w;
      xv1.x += m1.x; xv1.y += m1.y; xv1.z += m1.z; xv1.w += m1.w;
    }
    *reinterpret_cast<float4*>(gX + i0) = xv0;
    *reinterpret_cast<float4*>(gX + i1) = xv1;
    float e = fmaf(xv0.x, xv0.x, fmaf(xv0.y, xv0.y, fmaf(xv0.z, xv0.z, xv0.w * xv0.w)));
    e = fmaf(xv1.x, xv1.x, fmaf(xv1.y, xv1.y, fmaf(xv1.z, xv1.z, fmaf(xv1.w, xv1.w, e))));
    float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
    uint2 gp0 = __ldg(reinterpret_cast<const uint2*>(gain + i0));
    uint2 gp1 = __ldg(reinterpret_cast<const uint2*>(gain + i1));
    *reinterpret_cast<uint2*>(gXn + i0) = make_uint2(
        f32x2_to_bf16x2(xv0.x * scale * bf16_lo(gp0.x), xv0.y * scale * bf16_hi(gp0.x)),
        f32x2_to_bf16x2(xv0.z * scale * bf16_lo(gp0.y), xv0.w * scale * bf16_hi(gp0.y)));
    *reinterpret_cast<uint2*>(gXn + i1) = make_uint2(
        f32x2_to_bf16x2(xv1.x * scale * bf16_lo(gp1.x), xv1.y * scale * bf16_hi(gp1.x)),
        f32x2_to_bf16x2(xv1.z * scale * bf16_lo(gp1.y), xv1.w * scale * bf16_hi(gp1.y)));
    return;
  }

  float e = 0.0f;
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    #pragma unroll
    for (uint32_t k = 0; k < 8u; k++) {
      float4 mv = __ldg(reinterpret_cast<const float4*>(gMoe + static_cast<uint64_t>(k) * hidden + i));
      xv.x += mv.x; xv.y += mv.y; xv.z += mv.z; xv.w += mv.w;
    }
    *reinterpret_cast<float4*>(gX + i) = xv;
    e = fmaf(xv.x, xv.x, e);
    e = fmaf(xv.y, xv.y, e);
    e = fmaf(xv.z, xv.z, e);
    e = fmaf(xv.w, xv.w, e);
  }
  float scale = fast_rsqrt(block_sum_256(e, ssum) * inv_h + 1e-6f);
  for (uint32_t i = tid * 4u; i < hidden; i += 1024u) {
    float4 xv = *reinterpret_cast<const float4*>(gX + i);
    uint2 gp = __ldg(reinterpret_cast<const uint2*>(gain + i));
    *reinterpret_cast<uint2*>(gXn + i) = make_uint2(
        f32x2_to_bf16x2(xv.x * scale * bf16_lo(gp.x), xv.y * scale * bf16_hi(gp.x)),
        f32x2_to_bf16x2(xv.z * scale * bf16_lo(gp.y), xv.w * scale * bf16_hi(gp.y)));
  }
}
