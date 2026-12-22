// Hopper sm_90a bare-metal QMD v4.0 proof-of-life kernels.
// Compiled offline with: nvcc -arch=sm_90a -cubin -O3 -Xptxas=-v smoke.cu -o smoke.cubin
// All arguments are 64-bit GPU virtual addresses (zero host runtime, zero local spills).
#include <stdint.h>

// Helper: convert generic/shared pointer to 32-bit CTA shared memory offset.
__device__ __forceinline__ uint32_t smem_addr(const void* ptr) {
  return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}

// Helper: encode Hopper WGMMA shared memory matrix descriptor (128B swizzle, K-major).
// Base must be 128B-aligned; row width = 128B (64 bf16); 8-row group stride = 1024B.
__device__ __forceinline__ uint64_t make_gmma_desc_sw128(uint32_t smem_byte_addr) {
  uint64_t desc = 0;
  uint64_t start = static_cast<uint64_t>((smem_byte_addr & 0x3ffffu) >> 4);
  uint64_t lbo = 16ull >> 4;    // 16B (1 core-matrix)
  uint64_t sbo = 1024ull >> 4;  // 8 rows * 128B/row
  uint64_t layout_type = 1ull;  // 128B swizzle
  desc |= start;
  desc |= lbo << 16;
  desc |= sbo << 32;
  desc |= layout_type << 62;
  return desc;
}

__device__ __forceinline__ void cp_async_cg_16(uint32_t smem_dst, const void* gmem_src) {
  asm volatile("cp.async.cg.shared.global [%0], [%1], 16;\n" :: "r"(smem_dst), "l"(gmem_src));
}

__device__ __forceinline__ void cp_async_commit() {
  asm volatile("cp.async.commit_group;\n" ::: "memory");
}

template <int N>
__device__ __forceinline__ void cp_async_wait() {
  asm volatile("cp.async.wait_group %0;\n" :: "n"(N) : "memory");
}

// 1) Shared memory smoke test: exercises > 48 KiB Hopper carveout (64 KiB static smem).
//    Input: 128 uint32 words at in_va. Output: out[i] = in[127 - i] + in[i] + in[(i + 17) & 127].
//    Writes a sentinel into the high end (> 48 KiB) of shared memory and reads it back
//    across __syncthreads() to prove the full > 48 KiB allocation is live.
extern "C" __global__ __launch_bounds__(128)
void sm90_smem_smoke(uint64_t in_va, uint64_t out_va) {
  __shared__ __align__(128) uint32_t buf[16384]; // 64 KiB (> 48 KiB legacy limit!)
  const uint32_t* in = reinterpret_cast<const uint32_t*>(in_va);
  uint32_t* out = reinterpret_cast<uint32_t*>(out_va);
  uint32_t tid = threadIdx.x;
  buf[tid] = in[tid];
  buf[15360u + tid] = in[tid] ^ 0x5a5a0000u; // at 60 KiB offset (> 48 KiB!)
  __syncthreads();
  uint32_t hi = buf[15360u + (127u - tid)] ^ 0x5a5a0000u;
  out[tid] = buf[127u - tid] + hi + buf[(tid + 17u) & 127u];
}

// 2) WGMMA BF16 m64n64k16 smoke test (1 warpgroup = 128 threads, 4 K-steps = K=64).
//    A is [64, 64] BF16 row-major (non-symmetric), B is [64, 64] BF16 row-major (N x K).
//    Computes C[64, 64] FP32 = A @ B^T using cp.async.cg + 128B swizzle + wgmma.mma_async.
extern "C" __global__ __launch_bounds__(128)
void sm90_wgmma_smoke(uint64_t a_va, uint64_t b_va, uint64_t c_va) {
  __shared__ __align__(1024) uint16_t sA[64 * 64]; // 8 KiB
  __shared__ __align__(1024) uint16_t sB[64 * 64]; // 8 KiB

  const uint8_t* gA = reinterpret_cast<const uint8_t*>(a_va);
  const uint8_t* gB = reinterpret_cast<const uint8_t*>(b_va);
  float* gC = reinterpret_cast<float*>(c_va);

  uint32_t tid = threadIdx.x;
  uint32_t baseA = smem_addr(sA);
  uint32_t baseB = smem_addr(sB);

  // 64 rows * 8 chunks of 16B = 512 chunks -> 4 chunks per thread.
  // Swizzled physical chunk = col_chunk ^ (row & 7).
  #pragma unroll
  for (uint32_t i = 0; i < 4; i++) {
    uint32_t chunk = tid + i * 128u;
    uint32_t row = chunk >> 3;
    uint32_t col_chunk = chunk & 7u;
    uint32_t swz_chunk = col_chunk ^ (row & 7u);
    uint32_t g_off = row * 128u + (col_chunk << 4);
    uint32_t s_off = row * 128u + (swz_chunk << 4);
    cp_async_cg_16(baseA + s_off, gA + g_off);
    cp_async_cg_16(baseB + s_off, gB + g_off);
  }
  cp_async_commit();
  cp_async_wait<0>();
  __syncthreads();

  float d[32];
  #pragma unroll
  for (int i = 0; i < 32; i++) d[i] = 0.0f;

  asm volatile("fence.proxy.async.shared::cta;\n" ::: "memory");
  asm volatile("wgmma.fence.sync.aligned;\n" ::: "memory");

  #pragma unroll
  for (uint32_t k = 0; k < 4; k++) {
    uint64_t descA = make_gmma_desc_sw128(baseA + k * 32u);
    uint64_t descB = make_gmma_desc_sw128(baseB + k * 32u);
    asm volatile(
      "{\n"
      "wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16 "
      "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,"
      "%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, "
      "%32, %33, 1, 1, 1, 0, 0;\n"
      "}\n"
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
  asm volatile("wgmma.commit_group.sync.aligned;\n" ::: "memory");
  asm volatile("wgmma.wait_group.sync.aligned 0;\n" ::: "memory");

  uint32_t warp = tid >> 5;
  uint32_t lane = tid & 31u;
  uint32_t row0 = warp * 16u + (lane >> 2);
  uint32_t row1 = row0 + 8u;
  uint32_t col_base = (lane & 3u) * 2u;

  #pragma unroll
  for (uint32_t j = 0; j < 8; j++) {
    uint32_t col = j * 8u + col_base;
    gC[row0 * 64u + col + 0u] = d[j * 4u + 0u];
    gC[row0 * 64u + col + 1u] = d[j * 4u + 1u];
    gC[row1 * 64u + col + 0u] = d[j * 4u + 2u];
    gC[row1 * 64u + col + 1u] = d[j * 4u + 3u];
  }
}
