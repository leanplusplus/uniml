/*
The processor's own instructions for AES and for multiplying without carries, for
Uniml/Crypto/Quick.lean. Two loops and a question, and no decision in them: which key, which
counter, what is hashed in which order, and whether a tag is right are all worked out in Lean.
Nothing here reads what the bytes mean. Nothing here branches on a byte or uses one as an address,
so the time taken does not depend on keys or data.

Uniml/Crypto/Aes.lean and Gcm.lean do the same in Lean alone, slowly. `lake exe crypto-check` holds
this file to them. The same file is built into the image and into the ordinary processes.
*/
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

static inline void wipe_bytes(void *p, size_t n) {
    volatile uint8_t *v = (volatile uint8_t *)p;
    for (size_t i = 0; i < n; i++) v[i] = 0;
    __asm__ __volatile__("" : : "r"(v) : "memory");
}

#if defined(__x86_64__)
#define WITH __attribute__((target("aes,pclmul,sse2")))

typedef long long two __attribute__((vector_size(16), aligned(1), may_alias));
typedef uint32_t u32_u __attribute__((aligned(1), may_alias));
typedef uint64_t u64_u __attribute__((aligned(1), may_alias));

/* Whether the processor has both instructions. */
uint8_t uniml_cipher_there(lean_obj_arg unit) {
    (void)unit;
    uint32_t eax = 1, ebx, ecx = 0, edx;
    __asm__ volatile("cpuid" : "+a"(eax), "=b"(ebx), "+c"(ecx), "=d"(edx));
    (void)ebx;
    (void)edx;
    return (ecx & (1u << 25)) != 0 && (ecx & (1u << 1)) != 0;
}

/* One block through AES-256, the fifteen round keys given one after another. */
WITH static inline two block(const uint8_t *keys, two in) {
    two state = in ^ *(const two *)keys;
    for (int round = 1; round < 14; round++)
        state = __builtin_ia32_aesenc128(state, *(const two *)(keys + 16 * round));
    return __builtin_ia32_aesenclast128(state, *(const two *)(keys + 16 * 14));
}

WITH static inline two ctr_block(uint64_t nonce_lo, uint64_t nonce_hi, uint32_t ctr) {
    uint64_t hi = nonce_hi | ((uint64_t)__builtin_bswap32(ctr) << 32);
    return (two){(long long)nonce_lo, (long long)hi};
}

/* `data` with the key stream laid over it: block i of the stream is AES of the twelve bytes of
`nonce` and then first + i as four bytes, most significant first. `keys` is 240 bytes and `nonce`
12, or nothing is done. Processes 8 blocks at a time (4-way and 1-block tails) to hide AESENC
latency. */
WITH lean_obj_res uniml_aes_ctr(b_lean_obj_arg keys, b_lean_obj_arg nonce, uint32_t first, lean_obj_arg data) {
    if (lean_sarray_size(keys) != 240 || lean_sarray_size(nonce) != 12) return data;
    if (!lean_is_exclusive(data)) {
        size_t size = lean_sarray_size(data);
        lean_object *own = lean_alloc_sarray(1, size, size);
        for (size_t i = 0; i < size; i++) lean_sarray_cptr(own)[i] = lean_sarray_cptr(data)[i];
        lean_dec_ref(data);
        data = own;
    }
    const uint8_t *k = lean_sarray_cptr(keys);
    const uint8_t *np = lean_sarray_cptr(nonce);
    uint8_t *at = lean_sarray_cptr(data);
    size_t size = lean_sarray_size(data);
    uint64_t nonce_buf[2];
    nonce_buf[0] = *(const u64_u *)np;
    nonce_buf[1] = (uint64_t)*(const u32_u *)(np + 8);
    two rk0 = *(const two *)k;
    two rk14 = *(const two *)(k + 16 * 14);
    size_t done = 0;
    for (; size - done >= 128; done += 128, first += 8u) {
        two s0 = ctr_block(nonce_buf[0], nonce_buf[1], first + 0u) ^ rk0;
        two s1 = ctr_block(nonce_buf[0], nonce_buf[1], first + 1u) ^ rk0;
        two s2 = ctr_block(nonce_buf[0], nonce_buf[1], first + 2u) ^ rk0;
        two s3 = ctr_block(nonce_buf[0], nonce_buf[1], first + 3u) ^ rk0;
        two s4 = ctr_block(nonce_buf[0], nonce_buf[1], first + 4u) ^ rk0;
        two s5 = ctr_block(nonce_buf[0], nonce_buf[1], first + 5u) ^ rk0;
        two s6 = ctr_block(nonce_buf[0], nonce_buf[1], first + 6u) ^ rk0;
        two s7 = ctr_block(nonce_buf[0], nonce_buf[1], first + 7u) ^ rk0;
        for (int round = 1; round < 14; round++) {
            two rk = *(const two *)(k + 16 * round);
            s0 = __builtin_ia32_aesenc128(s0, rk);
            s1 = __builtin_ia32_aesenc128(s1, rk);
            s2 = __builtin_ia32_aesenc128(s2, rk);
            s3 = __builtin_ia32_aesenc128(s3, rk);
            s4 = __builtin_ia32_aesenc128(s4, rk);
            s5 = __builtin_ia32_aesenc128(s5, rk);
            s6 = __builtin_ia32_aesenc128(s6, rk);
            s7 = __builtin_ia32_aesenc128(s7, rk);
        }
        *(two *)(at + done + 0)   ^= __builtin_ia32_aesenclast128(s0, rk14);
        *(two *)(at + done + 16)  ^= __builtin_ia32_aesenclast128(s1, rk14);
        *(two *)(at + done + 32)  ^= __builtin_ia32_aesenclast128(s2, rk14);
        *(two *)(at + done + 48)  ^= __builtin_ia32_aesenclast128(s3, rk14);
        *(two *)(at + done + 64)  ^= __builtin_ia32_aesenclast128(s4, rk14);
        *(two *)(at + done + 80)  ^= __builtin_ia32_aesenclast128(s5, rk14);
        *(two *)(at + done + 96)  ^= __builtin_ia32_aesenclast128(s6, rk14);
        *(two *)(at + done + 112) ^= __builtin_ia32_aesenclast128(s7, rk14);
    }
    for (; size - done >= 64; done += 64, first += 4u) {
        two s0 = ctr_block(nonce_buf[0], nonce_buf[1], first + 0u) ^ rk0;
        two s1 = ctr_block(nonce_buf[0], nonce_buf[1], first + 1u) ^ rk0;
        two s2 = ctr_block(nonce_buf[0], nonce_buf[1], first + 2u) ^ rk0;
        two s3 = ctr_block(nonce_buf[0], nonce_buf[1], first + 3u) ^ rk0;
        for (int round = 1; round < 14; round++) {
            two rk = *(const two *)(k + 16 * round);
            s0 = __builtin_ia32_aesenc128(s0, rk);
            s1 = __builtin_ia32_aesenc128(s1, rk);
            s2 = __builtin_ia32_aesenc128(s2, rk);
            s3 = __builtin_ia32_aesenc128(s3, rk);
        }
        *(two *)(at + done + 0)  ^= __builtin_ia32_aesenclast128(s0, rk14);
        *(two *)(at + done + 16) ^= __builtin_ia32_aesenclast128(s1, rk14);
        *(two *)(at + done + 32) ^= __builtin_ia32_aesenclast128(s2, rk14);
        *(two *)(at + done + 48) ^= __builtin_ia32_aesenclast128(s3, rk14);
    }
    for (; done < size; done += 16, first += 1u) {
        two stream = block(k, ctr_block(nonce_buf[0], nonce_buf[1], first));
        if (size - done >= 16) {
            *(two *)(at + done) ^= stream;
        } else {
            uint8_t sbuf[16];
            *(two *)sbuf = stream;
            for (size_t i = 0; done + i < size; i++) at[done + i] ^= sbuf[i];
            wipe_bytes(sbuf, sizeof(sbuf));
        }
    }
    wipe_bytes(nonce_buf, sizeof(nonce_buf));
    return data;
}

WITH static inline void product(uint64_t a, uint64_t b, uint64_t *high, uint64_t *low) {
    two x = {(long long)a, 0}, y = {(long long)b, 0};
    two r = __builtin_ia32_pclmulqdq128(x, y, 0);
    *low = (uint64_t)r[0];
    *high = (uint64_t)r[1];
}

static inline uint64_t word(const uint8_t *at) {
    return __builtin_bswap64(*(const u64_u *)at);
}

WITH static inline two ghash_load(const uint8_t *at) {
    return (two){(long long)word(at + 8), (long long)word(at)};
}

/* Shift the unreduced 256-bit product (x3:x2:x1:x0) left by one bit (reflected GF(2^128)
representation) and reduce modulo x^128 + x^7 + x^2 + x + 1. */
static inline void ghash_reduce(uint64_t x3, uint64_t x2, uint64_t x1, uint64_t x0,
                                uint64_t *yh, uint64_t *yl) {
    x3 = x3 << 1 | x2 >> 63;
    x2 = x2 << 1 | x1 >> 63;
    x1 = x1 << 1 | x0 >> 63;
    x0 = x0 << 1;
    uint64_t d = x1 ^ x0 << 63 ^ x0 << 62 ^ x0 << 57;
    *yh = x3 ^ d ^ d >> 1 ^ d >> 2 ^ d >> 7;
    *yl = x2 ^ x0 ^ (x0 >> 1 | d << 63) ^ (x0 >> 2 | d << 62) ^ (x0 >> 7 | d << 57);
}

/* y times h in the field the tag is worked out in, both as two words, the first eight bytes of a
block in the high one with the first byte most significant. The whole product, moved up one bit
because the field's bits run the other way, and then brought back under the field's polynomial. */
WITH static void times(uint64_t *yh, uint64_t *yl, uint64_t hh, uint64_t hl) {
    uint64_t lowh, lowl, highh, highl, oneh, onel, otherh, otherl;
    product(*yl, hl, &lowh, &lowl);
    product(*yh, hh, &highh, &highl);
    product(*yl, hh, &oneh, &onel);
    product(*yh, hl, &otherh, &otherl);
    uint64_t x0 = lowl, x1 = lowh ^ onel ^ otherl, x2 = highl ^ oneh ^ otherh, x3 = highh;
    ghash_reduce(x3, x2, x1, x0, yh, yl);
}

/* The running value `y` taken on through `data`, sixteen bytes at a time, a short last piece
filled out with zeros: for each, y becomes (y xor piece) times h. `h` and `y` are 16 bytes, or what
comes back is 16 zeros. Uses 8-way aggregated Karatsuba PCLMULQDQ (one reduction per 128 bytes). */
WITH lean_obj_res uniml_ghash(b_lean_obj_arg h, b_lean_obj_arg y, b_lean_obj_arg data) {
    lean_object *out = lean_alloc_sarray(1, 16, 16);
    uint8_t *to = lean_sarray_cptr(out);
    for (int i = 0; i < 16; i++) to[i] = 0;
    if (lean_sarray_size(h) != 16 || lean_sarray_size(y) != 16) return out;
    uint64_t hh = word(lean_sarray_cptr(h)), hl = word(lean_sarray_cptr(h) + 8);
    uint64_t yh = word(lean_sarray_cptr(y)), yl = word(lean_sarray_cptr(y) + 8);
    const uint8_t *at = lean_sarray_cptr(data);
    size_t size = lean_sarray_size(data);
    size_t done = 0;
    if (size >= 128) {
        two hp[8], hx[8];
        uint64_t ph = hh, pl = hl;
        hp[0] = (two){(long long)pl, (long long)ph};
        hx[0] = (two){(long long)(pl ^ ph), 0};
        for (int i = 1; i < 8; i++) {
            times(&ph, &pl, hh, hl);
            hp[i] = (two){(long long)pl, (long long)ph};
            hx[i] = (two){(long long)(pl ^ ph), 0};
        }
        for (; size - done >= 128; done += 128) {
            two b7 = ghash_load(at + done + 112);
            two b7x = b7 ^ __builtin_shufflevector(b7, b7, 1, 0);
            two lo  = __builtin_ia32_pclmulqdq128(b7,  hp[0], 0x00);
            two hi  = __builtin_ia32_pclmulqdq128(b7,  hp[0], 0x11);
            two mid = __builtin_ia32_pclmulqdq128(b7x, hx[0], 0x00);

            #define GHASH_TERM(blk_vec, idx) do { \
                two _a = (blk_vec); \
                two _ax = _a ^ __builtin_shufflevector(_a, _a, 1, 0); \
                lo  ^= __builtin_ia32_pclmulqdq128(_a,  hp[idx], 0x00); \
                hi  ^= __builtin_ia32_pclmulqdq128(_a,  hp[idx], 0x11); \
                mid ^= __builtin_ia32_pclmulqdq128(_ax, hx[idx], 0x00); \
            } while (0)

            GHASH_TERM(ghash_load(at + done + 96), 1);
            GHASH_TERM(ghash_load(at + done + 80), 2);
            GHASH_TERM(ghash_load(at + done + 64), 3);
            GHASH_TERM(ghash_load(at + done + 48), 4);
            GHASH_TERM(ghash_load(at + done + 32), 5);
            GHASH_TERM(ghash_load(at + done + 16), 6);
            two b0 = ghash_load(at + done + 0) ^ (two){(long long)yl, (long long)yh};
            GHASH_TERM(b0, 7);

            #undef GHASH_TERM

            two m = mid ^ lo ^ hi;
            uint64_t x0 = (uint64_t)lo[0];
            uint64_t x1 = (uint64_t)lo[1] ^ (uint64_t)m[0];
            uint64_t x2 = (uint64_t)hi[0] ^ (uint64_t)m[1];
            uint64_t x3 = (uint64_t)hi[1];
            ghash_reduce(x3, x2, x1, x0, &yh, &yl);
        }
        wipe_bytes(hp, sizeof(hp));
        wipe_bytes(hx, sizeof(hx));
    }
    for (; size - done >= 16; done += 16) {
        yh ^= word(at + done);
        yl ^= word(at + done + 8);
        times(&yh, &yl, hh, hl);
    }
    if (done < size) {
        uint8_t piece[16] = {0};
        for (size_t i = 0; done + i < size; i++) piece[i] = at[done + i];
        yh ^= word(piece);
        yl ^= word(piece + 8);
        wipe_bytes(piece, sizeof(piece));
        times(&yh, &yl, hh, hl);
    }
    for (int i = 0; i < 8; i++) {
        to[i] = (uint8_t)(yh >> (56 - 8 * i));
        to[8 + i] = (uint8_t)(yl >> (56 - 8 * i));
    }
    return out;
}

/* Whether the processor has Intel SHA extensions (SHA-NI: CPUID leaf 7, subleaf 0, EBX bit 29). */
uint8_t uniml_sha256_there(lean_obj_arg unit) {
    (void)unit;
    uint32_t eax = 0, ebx = 0, ecx = 0, edx = 0;
    __asm__ volatile("cpuid" : "+a"(eax), "=b"(ebx), "+c"(ecx), "=d"(edx));
    if (eax < 7) return 0;
    eax = 7; ecx = 0;
    __asm__ volatile("cpuid" : "+a"(eax), "=b"(ebx), "+c"(ecx), "=d"(edx));
    return (ebx & (1u << 29)) != 0;
}

#define WITH_SHA __attribute__((target("sha,sse4.1,ssse3")))
typedef int i32x4 __attribute__((vector_size(16), aligned(1), may_alias));
typedef unsigned int u32x4 __attribute__((vector_size(16), aligned(1), may_alias));
typedef char i8x16 __attribute__((vector_size(16), aligned(1), may_alias));

static inline uint32_t load32be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static inline void store32be(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24);
    p[1] = (uint8_t)(x >> 16);
    p[2] = (uint8_t)(x >> 8);
    p[3] = (uint8_t)x;
}

static inline i32x4 add4(i32x4 a, i32x4 b) {
    return (i32x4)((u32x4)a + (u32x4)b);
}

/* Hardware SHA-NI compression of `count` 64-byte blocks from `data[off .. off + 64*count]`.
`state32` holds 8 big-endian uint32 words (a..h). Used only for public weight/firmware hashing. */
WITH_SHA lean_obj_res uniml_sha256_blocks(b_lean_obj_arg state32, b_lean_obj_arg data, size_t count, size_t off) {
    lean_object *out = lean_alloc_sarray(1, 32, 32);
    uint8_t *dst = lean_sarray_cptr(out);
    if (lean_sarray_size(state32) != 32) {
        for (int i = 0; i < 32; i++) dst[i] = 0;
        return out;
    }
    const uint8_t *sp = lean_sarray_cptr(state32);
    int a = (int)load32be(sp + 0),  b = (int)load32be(sp + 4),  c = (int)load32be(sp + 8),  d = (int)load32be(sp + 12);
    int e = (int)load32be(sp + 16), f = (int)load32be(sp + 20), g = (int)load32be(sp + 24), h = (int)load32be(sp + 28);
    if (off + count * 64 > lean_sarray_size(data)) {
        for (int i = 0; i < 32; i++) dst[i] = sp[i];
        return out;
    }
    const uint8_t *ptr = lean_sarray_cptr(data) + off;
    i32x4 abef = {f, e, b, a};
    i32x4 cdgh = {h, g, d, c};
    const i8x16 bswap32 = {3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12};

    static const uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };

    for (size_t i = 0; i < count; i++, ptr += 64) {
        i32x4 abef_save = abef;
        i32x4 cdgh_save = cdgh;
        i32x4 msg0 = (i32x4)__builtin_ia32_pshufb128(*(const i8x16 *)(ptr + 0),  bswap32);
        i32x4 msg1 = (i32x4)__builtin_ia32_pshufb128(*(const i8x16 *)(ptr + 16), bswap32);
        i32x4 msg2 = (i32x4)__builtin_ia32_pshufb128(*(const i8x16 *)(ptr + 32), bswap32);
        i32x4 msg3 = (i32x4)__builtin_ia32_pshufb128(*(const i8x16 *)(ptr + 48), bswap32);

        /* Rounds 0..3 */
        i32x4 msg = add4(msg0, *(const i32x4 *)(K + 0));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);

        /* Rounds 4..7 */
        msg = add4(msg1, *(const i32x4 *)(K + 4));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);
        msg0 = __builtin_ia32_sha256msg1(msg0, msg1);

        /* Rounds 8..11 */
        msg = add4(msg2, *(const i32x4 *)(K + 8));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);
        msg1 = __builtin_ia32_sha256msg1(msg1, msg2);

        /* Rounds 12..15 */
        msg = add4(msg3, *(const i32x4 *)(K + 12));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        i32x4 tmp = __builtin_shufflevector(msg2, msg3, 1, 2, 3, 4);
        msg0 = add4(msg0, tmp);
        msg0 = __builtin_ia32_sha256msg2(msg0, msg3);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);
        msg2 = __builtin_ia32_sha256msg1(msg2, msg3);

        /* Rounds 16..63 */
        #define SHA_STEP(m0, m1, m2, m3, koff) do { \
            msg = add4(m0, *(const i32x4 *)(K + (koff))); \
            cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg); \
            tmp = __builtin_shufflevector(m3, m0, 1, 2, 3, 4); \
            m1 = add4(m1, tmp); \
            m1 = __builtin_ia32_sha256msg2(m1, m0); \
            msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1); \
            abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg); \
            m3 = __builtin_ia32_sha256msg1(m3, m0); \
        } while (0)

        SHA_STEP(msg0, msg1, msg2, msg3, 16);
        SHA_STEP(msg1, msg2, msg3, msg0, 20);
        SHA_STEP(msg2, msg3, msg0, msg1, 24);
        SHA_STEP(msg3, msg0, msg1, msg2, 28);
        SHA_STEP(msg0, msg1, msg2, msg3, 32);
        SHA_STEP(msg1, msg2, msg3, msg0, 36);
        SHA_STEP(msg2, msg3, msg0, msg1, 40);
        SHA_STEP(msg3, msg0, msg1, msg2, 44);
        SHA_STEP(msg0, msg1, msg2, msg3, 48);

        /* Rounds 52..55 */
        msg = add4(msg1, *(const i32x4 *)(K + 52));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        tmp = __builtin_shufflevector(msg0, msg1, 1, 2, 3, 4);
        msg2 = add4(msg2, tmp);
        msg2 = __builtin_ia32_sha256msg2(msg2, msg1);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);

        /* Rounds 56..59 */
        msg = add4(msg2, *(const i32x4 *)(K + 56));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        tmp = __builtin_shufflevector(msg1, msg2, 1, 2, 3, 4);
        msg3 = add4(msg3, tmp);
        msg3 = __builtin_ia32_sha256msg2(msg3, msg2);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);

        /* Rounds 60..63 */
        msg = add4(msg3, *(const i32x4 *)(K + 60));
        cdgh = __builtin_ia32_sha256rnds2(cdgh, abef, msg);
        msg = __builtin_shufflevector(msg, msg, 2, 3, 0, 1);
        abef = __builtin_ia32_sha256rnds2(abef, cdgh, msg);

        #undef SHA_STEP

        abef = add4(abef, abef_save);
        cdgh = add4(cdgh, cdgh_save);
    }

    store32be(dst + 0,  (uint32_t)abef[3]);
    store32be(dst + 4,  (uint32_t)abef[2]);
    store32be(dst + 8,  (uint32_t)cdgh[3]);
    store32be(dst + 12, (uint32_t)cdgh[2]);
    store32be(dst + 16, (uint32_t)abef[1]);
    store32be(dst + 20, (uint32_t)abef[0]);
    store32be(dst + 24, (uint32_t)cdgh[1]);
    store32be(dst + 28, (uint32_t)cdgh[0]);
    return out;
}
#else
/* Non-x86-64 fallback: `Quick.lean` sees `0` and uses pure-Lean `Gcm.lean`; `Sha256Stream` uses pure Lean. */
uint8_t uniml_cipher_there(lean_obj_arg unit) {
    (void)unit;
    return 0;
}

lean_obj_res uniml_aes_ctr(b_lean_obj_arg keys, b_lean_obj_arg nonce, uint32_t first, lean_obj_arg data) {
    (void)keys;
    (void)nonce;
    (void)first;
    return data;
}

lean_obj_res uniml_ghash(b_lean_obj_arg h, b_lean_obj_arg y, b_lean_obj_arg data) {
    (void)h;
    (void)y;
    (void)data;
    lean_object *out = lean_alloc_sarray(1, 16, 16);
    uint8_t *to = lean_sarray_cptr(out);
    for (int i = 0; i < 16; i++) to[i] = 0;
    return out;
}

uint8_t uniml_sha256_there(lean_obj_arg unit) {
    (void)unit;
    return 0;
}

lean_obj_res uniml_sha256_blocks(b_lean_obj_arg state32, b_lean_obj_arg data, size_t count, size_t off) {
    (void)data;
    (void)count;
    (void)off;
    lean_object *out = lean_alloc_sarray(1, 32, 32);
    uint8_t *dst = lean_sarray_cptr(out);
    size_t n = lean_sarray_size(state32);
    for (size_t i = 0; i < 32; i++) dst[i] = i < n ? lean_sarray_cptr(state32)[i] : 0;
    return out;
}
#endif
