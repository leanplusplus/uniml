# uniml

A unified Lean 4 unikernel (AWS Nitro Enclaves bare-metal + Intel TDX/UEFI), minimal runtime and
proofs, `@[secret]`/`@*`/stack-allocated constant-time cryptography, and confidential GPU/ML
inference stack — with no Linux, no C library, no NVIDIA driver, and no CUDA in the guest.

> **Supersedes `cluck` and `silo-os`.** Both `posix4e/cluck` and `posix4e/silo-os` are deprecated
> in favor of `leanplusplus/uniml` (branch `port/lean4-4pr-stack`). This repository unifies the minimal
> runtime, proofs, Nitro bare-metal and UEFI/TDX boot layers, `Fast.Bytes`, `Tls`, `Uniml.Crypto`,
> and GPU/ML inference into one self-contained package with a smaller surface area (dropping the
> GCE/auction and EVM components).

On an Intel TDX trust domain with a passed-through NVIDIA H100 NVL in confidential mode,
**Qwen3-Coder-30B-A3B-Instruct-FP8** (48L, 128-expert top-8 MoE, `[128,128]` block-scaled FP8) and
**Qwen3-4B-Instruct-2507** (36L dense BF16) — as well as legacy **Qwen3-4B** / **Qwen3-0.6B** — run
from a ~4.0 MB bare-metal Lean 4 EFI image with a `32,768`-token BF16 KV cache (2-slot LRU prefix
cache on the primary model), read-only modern Virtio-PCI `virtio-blk` weight loading (`'L'` with
3-chunk spot-check readback by default), 8-way Karatsuba `PCLMULQDQ` GHASH / 8-way `AES-256-CTR`,
and offline-compiled Hopper `sm_90a` `WGMMA` prefill (`B = 1024` MoE / `B = 256` dense), GQA-8
32-split FlashDecoding, and 128-expert FP8 MoE kernels baked directly as `RTMR1`-measured SASS
words. Prompts, streamed delta chunks (`sealed-chunk:`), multi-turn OS shell sessions (`'o'`), and
final attested answers are sealed end-to-end with HPKE (RFC 9180) to an ephemeral X25519 key vouched
for by both an Intel TDX Quote v4 and the card's signed SPDM P-384 attestation.

- **Results & overview:** [`docs/index.html`](docs/index.html)
- **Measured runs, timings, and what was not run:** [`TODO.md`](TODO.md)
- **What is trusted, verified, and left unchecked:** [`THREAT_MODEL.md`](THREAT_MODEL.md)
- **Lean toolchain (`leanplusplus/lean4:v4.38.0-lnpp.4`):** targets the Lean++ zero-copy systems
  compiler toolchain (`Init.System.Volatile`, `Init.Data.MutByteSlice`, `Init.Data.ByteSpan`,
  linear `@* DmaBuf`, `compiler.unboxScalars`, `compiler.scalarizeLoops`, and `@[secret]`
  constant-time verification).

## Architecture (4 layers)

Layer import boundaries and zero sibling-repository references are enforced by
`scripts/check-boundaries` (106 Lean modules checked):

| Layer | Modules / Paths | Boundary rule | Contents |
| --- | --- | --- | --- |
| **Layer 0** | `Mini`, `Runtime`, `Proofs`, `Platform`, `Secret`, `SelfTest`, `BigTest`, `rt/` | Imports none of `Kernel`, `Fast`, `Tls`, `Demo`, `Uniml` | Minimal runtime in Lean (`Runtime/`) and printed C (`Mini/`), proofs (`Proofs.lean`), freestanding C runtime (`rt/`, with hosted shims under `rt/hosted/` including `rt/hosted/second.c`), `Platform.lean`, constant-time `Secret.lean`, and runtime self-tests (`RtTest`, `BigTest`, `Mini*`) |
| **Layer 1** | `Kernel`, `Demo`, `Relay`, `OsMain`, `TdxMain`, `MkImage`, `Ask`, `ProbeMain`, `boot/`, `verify/` | Imports none of `Uniml`, `Tls`, `Fast` | AWS Nitro bare-metal (`boot/{boot.h,checks.c,early.c,entry.S,link.ld,linux.S,setup.S,setup.ld,tests}`, virtio-mmio, vsock, NSM, `silo-os`), UEFI/TDX (`boot/efi/*`, virtio-net/gVNIC, IPv4/IPv6/TCP/UDP/DNS, TDX report & quote, `tdx-os`; retains `Kernel/Net/Flat.lean` while dropping `FlatHttp`/`FlatWire`), demo service, and attestation verifiers |
| **Layer 2** | `Fast` (`Fast.Bytes` only), `Tls`, `Uniml.Crypto` | Imports none of `Kernel`, `Uniml.Gpu`, `Uniml.Model`, `Uniml.Text` | Zero-EVM cryptography: fast byte access (`Fast/Bytes.lean`), TLS/HPKE (`Tls/`, `Tls/{vectors,hpke,handshakes}.txt`, `TlsTest.lean`), and SPDM/GSP crypto (`Uniml/Crypto/{Aes,Gcm,Hkdf384,P384,Pss,Quick}.lean`) |
| **Layer 3** | `Uniml.Gpu`, `Uniml.Model`, `Uniml.Text`, `Uniml.Proof`, `Uniml.HwSecond`, `Uniml.HwBlock`, `Uniml.VirtioBlk`, `boot/{hw.c,cipher.c}` | Top application layer | H100 Lean driver (SPDM 1.1, encrypted GSP RPC queues, 6-level page tables, compute/copy-engine channels), read-only modern Virtio-PCI `virtio-blk` weight loader, Qwen3-Coder-30B-A3B-FP8 / Qwen3-4B-2507 / Qwen3-4B / Qwen3-0.6B job scheduler and Hopper `sm_90a` kernels, BPE tokenizer, `UNIMLKEY1`/`UNIMLANS2` attestation statements over `Tls.Hpke`, and 4-slot PCI + 8-way AES-NI/PCLMUL glue |

## What is trusted, and what is not

A user trusts Intel's TDX trust domain (or AWS Nitro Enclaves for the bare-metal target), the
measured Lean image (and the offline Mesa compilation of the 13 decode and 10 batched-prefill embedded shaders for GPU builds),
and NVIDIA's H100 with its signed closed GSP firmware on the card's SPDM attestation. The host, its
operating system, and its operator are not trusted with prompts or answers in confidential mode.

In ordinary GPU mode (`mode = 0`), nothing sent to the card is private from the host: results are
"proven what ran in the guest", not private. `THREAT_MODEL.md` states the exact guarantees and
remaining gaps (no default RIM comparison unless `--gpu-rim` is supplied, no cert revocation or
date checks, `MRTD` not computed from `OVMF.fd`, and unaddressed length/timing/doorbell side
channels).

## Hosted build and tests

With [elan](https://github.com/leanprover/elan) and the `leanplusplus/lean4:v4.38.0-lnpp.4` toolchain configured in
`lean-toolchain`:

```sh
scripts/check-boundaries            # enforce layer boundaries and zero forbidden refs
lake build Mini.Run Proofs Kernel.VsockProofs && lake build
python3 scripts/check-zerocopy-ir.py # verify 0-alloc unboxed/scalarized C IR & inline Volatile MMIO

.lake/build/bin/mini-test
.lake/build/bin/rt-test
.lake/build/bin/big-test
.lake/build/bin/kernel-test
.lake/build/bin/driver-test
.lake/build/bin/vsock-test
.lake/build/bin/nsm-test
.lake/build/bin/net-tcp-test
.lake/build/bin/net-route-test
.lake/build/bin/net-dns-test
.lake/build/bin/demo-test
.lake/build/bin/tls-test            # checks Tls/{vectors,hpke,handshakes}.txt + 828 bit-flips
.lake/build/bin/crypto-check        # AES-256-GCM, HKDF-SHA-384, P-384, RSA-PSS
.lake/build/bin/model-check         # SHA-256, statement (v1/v2/key), and HPKE
.lake/build/bin/crypto-check-efi    # hosted run of all 46 @[secret] primitives
```

`TlsTest.lean` keeps `compiler.ownership.check` enabled on all library modules, with
`set_option compiler.ownership.check false in` scoped strictly to `converse` and `main`
(`TODO(lean4#12)`).

## Cross-building and running images

On non-Linux-x86_64 hosts (such as macOS), set the cross-toolchain overrides:

```sh
export SILO_LINUX_TOOLCHAIN=/path/to/cross-lean4-stack-v4
export SILO_LLVM_BIN=/path/to/llvm/bin
export SILO_CLANG="$SILO_LLVM_BIN/clang"
export SILO_CLANG_INC=/path/to/lean-linux/include/clang
# optional: SILO_LD
```

### UEFI / Intel TDX (`build-efi`, `run-efi`, `test-efi`)

`scripts/build-efi` builds relocatable UEFI applications against the unified minimal runtime and
automatically retains secret symbols (`-u <sym>`) and runs `lean-bincheck sail-audit --strict` on
`image.elf`:

- `tdx-os` links `boot/efi/hw.c` (single PCI device) → `.lake/build/efi/<profile>/BOOTX64.EFI`
- GPU and crypto executables (`gpu-boot`, `gpu-probe`, `crypto-check-efi`) link `boot/hw.c` (two
  PCI devices) and `boot/cipher.c` → `.lake/build/efi/<profile>/<executable>/BOOTX64.EFI`

```sh
scripts/build-efi dev tdx-os
scripts/build-efi tdx tdx-os
scripts/build-efi dev crypto-check-efi
scripts/build-efi tdx crypto-check-efi
scripts/build-efi tdx gpu-probe
scripts/build-efi tdx gpu-boot

# Test tdx-os under QEMU/OVMF (dev) or TDX hardware (tdx)
scripts/test-efi dev
scripts/test-efi tdx --reportdata <64-byte-hex> --quote uniml-tdx.quote
```

### AWS Nitro bare-metal (`build-bare`, `run-qemu`, `build-eif`)

`scripts/build-bare` builds bare x86-64 images for Linux boot protocol loaders (Nitro Enclaves)
and PVH loaders (`.lake/build/bare/<name>.bzImage` and `.lake/build/bare/<name>.elf`), compiling
with `-mno-implicit-float -fno-vectorize -fno-slp-vectorize`, retaining secret symbols (`-u <sym>`),
and running `lean-bincheck sail-audit --strict` when `image.secret.json` contains symbols:

```sh
scripts/build-bare hello && scripts/run-qemu .lake/build/bare/hello.bzImage
scripts/build-bare faultcheck && scripts/check-protection bzImage
scripts/build-bare silo-os
scripts/run-qemu --microvm .lake/build/bare/silo-os.bzImage 300 \
  -device vhost-vsock-device,guest-cid=16 &
.lake/build/bin/sim-test --socket socat - VSOCK-CONNECT:16:5005

# Package a Nitro Enclave EIF and record PCR measurements
scripts/build-eif silo-os "silo.heartbeat=3:9000"
verify/verify-attestation --document document.bin --nonce <nonce-hex> --pcrs silo-os.pcrs.json
```

## Constant-time & secret-wipe audits (`ct-audit-x86` and `image.elf`)

All `@[secret]` primitives across `Secret`, `Tls`, and `Uniml.Crypto` are audited at the x86-64
ELF64 machine-code level with `lean-bincheck sail-audit --strict` (zero `@[secret scrub]` wrappers
and zero `lean4` compiler edits). All three audited x86-64 ELF64 binaries — `uniml_ct_audit` and
both `dev` and `tdx` `crypto-check-efi` `image.elf` images — pass **46/46 CLEAN, 0 FAIL**:

| Module | Symbols | Audited functions |
| --- | ---: | --- |
| `Secret` | 3 | `selectBit`, `selectMask`, `ctEq4` |
| `Tls.X25519` | 16 | `copy`, `carry`, `add`, `sub`, `getLimb`, `setLimb`, `mulLoop`, `mul`, `square`, `mulSmall`, `select01..89`, `selectBit` |
| `Tls.ChaCha20` | 4 | `rotl`, `doubleRound`, `addWords`, `blockWords` (direct 16×`UInt32` `Words`) |
| `Tls.Poly1305` | 4 | `carryAcc`, `polyRowLoop`, `step`, `finalize` |
| `Uniml.Crypto.Aes` | 12 | `double`, `times___lam__0`, `times`, `turn`, `sub`, `mix`, `SecretBlock.{xor, shiftRows, round, finalRound, consumeWipe (wiped 16/16 B), tempStackRound}` |
| `Uniml.Crypto.Gcm` | 3 | `Wide.{ctEq, consumeWipe (wiped 16/16 B)}`, `times` |
| `Uniml.Crypto.P384` | 4 | `ctMaskSelect`, `SecretScalar384.{ctEq, consumeWipe (wiped 48/48 B), tempStackEq}` |
| **Total** | **46** | **46 CLEAN, 0 FAIL** (`Secret` 3 + `Tls` 24 + `Uniml.Crypto` 19) |

Run the standalone strict audit and its fail-closed negative control inside `ct-audit-x86/`:

```sh
cd ct-audit-x86
lake clean
# Positive target: 46 CLEAN, 0 FAIL | overall: PASSED
LEAN_CC="$PWD/x86_64_elf_cc.py" LAKE_SECRET_AUDIT=strict PATH="/nonexistent" lake build uniml_ct_audit

# Negative control: 0 CLEAN, 1 FAIL (silo_ct_same_leak: secret-branch, unwiped-stack-spill)
# Must exit non-zero post-link and delete the resulting binary.
LEAN_CC="$PWD/x86_64_elf_cc.py" LAKE_SECRET_AUDIT=strict PATH="/nonexistent" lake build uniml_ct_audit_leak
```

## Confidential H100 inference

To run `gpu-boot` on hardware you need an Intel TDX host, QEMU with TDX support, TDVF firmware, a
TDX quoting service (`SILO_TDX_QGS`), and an NVIDIA H100 bound to `vfio-pci`:

```sh
SILO_GPU=0000:0d:00.0 SILO_TDVF=/path/to/OVMF.fd \
  SILO_TDX_QGS=/var/run/tdx-qgs/qgs.socket \
  scripts/run-gpu gpu-boot
```

### Sealed Q&A in confidential mode

With the H100 in confidential mode and confidential first-stage images extracted by
`scripts/cc-images` (weights made by `trial/qwen/flatten.py`, tokenizer by `scripts/pack-tokenizer`):

```sh
CHALLENGE=$(head -c 32 /dev/urandom | xxd -p -c 64)
UNIML_FMC=cc-fmc.bin UNIML_LOADER=cc-boot.bin \
  UNIML_WEIGHTS=qwen3-0.6b.bf16 UNIML_TOKENS=tokens.bin \
  UNIML_SEAL=1 UNIML_CHALLENGE="$CHALLENGE" UNIML_NEW=120 \
  UNIML_PROVE="Explain in three sentences why the sky is blue." \
  UNIML_IMAGE=.lake/build/efi/tdx/gpu-boot/BOOTX64.EFI \
  UNIML_VERIFIER=/path/to/check-quote.mjs \
  UNIML_ANSWER_OUT=answer.txt UNIML_REPLY_KEY_OUT=reply.key \
  scripts/send-firmware /lib/firmware/nvidia
```

`scripts/send-firmware` fetches the guest's attested X25519 sealing key (`'k'`, `UNIMLKEY1`) and
verifies the TDX quote (when `UNIML_VERIFIER` points to a Node `check-quote.mjs` verifier; or verify
saved quotes offline with `verify/verify-tdx-quote`), `RTMR1`, `mode = 1`,
weights/tokenizer/`.fwimage` hashes, NVIDIA `L1 -> L2 -> L3 -> IK -> AK` P-384 certificate chain,
and 64-block SPDM P-384 measurement signature via `scripts/check-answer --key` before sealing and
sending the prompt (`'e'`). To re-verify a saved sealed answer offline:

```sh
scripts/check-answer "$CHALLENGE" 120 "Explain in three sentences why the sky is blue." answer.txt \
  --require-cc --reply-key "$(cat reply.key)" \
  --weights qwen3-0.6b.bf16 --tokens tokens.bin \
  --firmware-gsp /lib/firmware/nvidia/ga102/gsp/gsp-570.144.bin.zst \
  --image .lake/build/efi/tdx/gpu-boot/BOOTX64.EFI \
  --quote-out answer.quote --verifier /path/to/check-quote.mjs
```

### Interactive Confidential OS (`'k'` / `'o'`)

Once `gpu-boot` has firmware, weights (Qwen3-4B via 64-bit `'W'` or Qwen3-0.6B via `'w'`), and
tokenizer loaded, it supports multi-turn HPKE-sealed OS sessions over `'o'` (`4,096`-position KV
cache with exact stop-token rewind):

- **Browser terminal ([`docs/os.html`](docs/os.html)) + untrusted relay (`scripts/os-server.py`)**:
  `scripts/os-server.py --listen 127.0.0.1:8080 --landing os` serves `docs/` and forwards only raw
  `'k'`, `'e'`, and `'o'` frames to `127.0.0.1:5035` under a serialization lock (`503` when busy).
  The browser runs 7-step Intel TDX quote verification, NVIDIA P-384 SPDM chain
  (`L1 -> L2 -> L3 -> IK -> AK`) and 64-block measurement verification, and RFC 9180 HPKE seal/open
  locally via WebCrypto (`docs/verify.js`, `docs/seal.js`, `docs/os.js`).
- **Interactive CLI shell (`scripts/os-shell.py`)**: runs an interactive `'k'` + multi-turn `'o'`
  terminal using `scripts/send-firmware` HPKE and `scripts/check-answer --require-cc` verification on
  every turn.
- **One-shot CC launcher (`scripts/launch-public-os.sh`)**: acquires `/data/gpu-trial/card.lock`,
  enables H100 CC mode, boots `gpu-boot` with QGS quoting, loads Qwen3-4B (or `--model 0.6b`),
  starts `scripts/os-server.py` (and optional `cloudflared` tunnel), and restores `CC mode is off`
  on exit.

### Structured multi-turn `'o'` mode & OpenAI-compatible proxy (`scripts/openai-proxy.py`)

For stateless OpenAI-compatible clients running inside a GPU-less VM (such as an `opencode` VM
reaching the host relay at `http://10.0.2.2:8080`), `uniml` keeps HTTP and JSON out of the unikernel
TCB by pairing a compact binary `'o'` mode with a client-side attesting proxy:

- **Offline Hopper `sm_90a` kernels (`trial/hopper/`, `trial/cubin-lean.py`, `Uniml/Model/QwenHopper*.lean`)**:
  compiled offline with CUDA 13.1.80 `nvcc -arch=sm_90a -cubin -O3` (zero CUDA runtime, zero NVIDIA
  driver, zero local/stack spills, zero relocations) and extracted directly into Lean `Program`
  definitions (`RTMR1`-measured SASS words) for Hopper QMD v4.0 (`c[0][0x210]` parameter bank):
  - **Prefill (`B = 256`, `QwenHopperPrograms.lean`)**: 9 zero-spill kernels including 3-stage
    `cp.async.cg` + 128B-swizzled `HGMMA.64x64x16` BF16 GEMMs and FlashAttention-2 (removing the
    64 MiB `preS` matrix); `verifyBatch` (`B <= 16`) uses the same path for optional speculative
    verification.
  - **Decode (`B = 1`, `QwenHopperDecodePrograms.lean`)**: 8 zero-spill fused kernels including
    `block = 256` 4-way-unrolled BF16 GEMVs (`8` rows/CTA), fused `hopper_dec_gemv_silu`
    (reading `x` once for gate+up), and 2-stage coalesced 8-split FlashDecoding
    (`hopper_dec_flash_att_split` + `hopper_dec_flash_att_reduce`: `256` CTAs on `Qwen3-4B`,
    `128` CTAs on `Qwen3-0.6B`, lockstep warp-0 online softmax, 4-way prefetched `KC`, coalesced `VC`
    along `pos`).
  - **FP8 MoE (`QwenHopperMoePrograms.lean`)**: 14 zero-spill Hopper `sm_90a` kernels for
    `Qwen3-Coder-30B-A3B-Instruct-FP8` (`[128,128]` block-scaled FP8 `e4m3fn` 16 B `uint4` GEMV/GEMM
    with 3-stage `HGMMA.64x64x16` prefill, split BF16 128-expert top-8 router, `grid = 1536`
    gate+up+SwiGLU and `grid = 2048` down with fused reduce+residual+RMSNorm, `prefillBatch = 1024`
    with atomic-free deterministic bucketing and `BN = 64` `HGMMA.64x64x16` 2-stage gate+up /
    3-stage down prefill, and GQA-8 32-split 3-stage `cp.async.cg` decode FlashDecoding sharing
    each KV head across all 8 query heads in `moeAttSplit`).
  - **Fast weight loading (`Uniml/VirtioBlk.lean`, `Uniml/HwBlock.lean`, `boot/hw.c`, `boot/cipher.c`, `Uniml/Sha256Stream.lean`, `Uniml/Gpu/Copy.lean`)**:
    modern read-only Virtio-PCI `virtio-blk` loader (`'L'` frame, `qSize = 64`, 16 pipelined 1 MiB
    reads per notify into a 16 MiB DMA buffer, TCP `'w'`/`'W'`/`'v'`/`'V'` fallback via
    `--tcp-weights`), 3-chunk spot-check HBM3 readback by default (first/middle/last chunks; full
    re-hash via `--full-readback`), hardware Intel `SHA-NI` hashing (strictly outside `@[secret]`
    code), and 8-way aggregated Karatsuba `PCLMULQDQ` GHASH + 8-way interleaved `AES-256-CTR`
    (freestanding `clang -O2` 16 MiB microbench: GHASH `712 -> 7,445 MiB/s`, AES-CTR `1,561 ->
    4,329 MiB/s`, combined `489 -> 2,737 MiB/s`, 5.60×). On H100 NVL CC via `virtio-blk`:
    - `31.18 GB` `qwen3-coder-30b-a3b.fp8` loads + decrypts + hashes in **`80.9 s` (`367 MiB/s`)**
      (down from `310 s` / `95 MiB/s`, **3.83×**) with 3-chunk spot-check in **`56 ms`** (down from
      `61.0 s`, **1,089×**).
    - `8.05 GB` `qwen3-4b-2507.bf16` loads + decrypts + hashes in **`21.1 s` (`364 MiB/s`)**
      (down from `~80 s` TCP) with 3-chunk spot-check in **`65 ms`**.
  - **Measured live H100 NVL CC performance** (end-to-end through `opencode` -> `openai-proxy.py` ->
    `os-server.py` -> TDX `gpu-boot`, including HPKE open, chunk sealing every 8 tokens, `UNIMLANS2`,
    TDX Quote v4, and NVIDIA SPDM P-384 verification):

    | Workload | Baseline TTFT / Decode | Tuned TTFT / Decode | Notes |
    | --- | ---: | ---: | --- |
    | `Qwen3-Coder-30B-A3B-FP8` short (`in = 17`, `out = 224`) | `— / ~67 tok/s` | **`0.034 s` / `200 tok/s`** | `5.00 ms/tok` at `pos = 244` |
    | `Qwen3-Coder-30B-A3B-FP8` cold `3,051`-tok (`out = 205`) | `1.084 s` / `67.3 tok/s` | **`0.371 s` / `170 tok/s`** | **`8,223 tok/s` prefill** (2.92×), 2.53× decode |
    | `Qwen3-Coder-30B-A3B-FP8` warm Turn 2 (`cached = 3049`, `out = 256`) | `0.117 s` / `66.9 tok/s` | **`0.044 s` / `173 tok/s`** | 2.66× TTFT, 2.59× decode |
    | `Qwen3-Coder-30B-A3B-FP8` cold `10,230`-tok (`out = 212`) | `3.429 s` / `49.1 tok/s` | **`1.355 s` / `127 tok/s`** | **`7,549 tok/s` prefill** (2.48×), 2.59× decode; `ORCHID-8831` recall |
    | `Qwen3-4B-Instruct-2507` short (`in = 20`, `out = 256`) | `0.032 s` / `188.9 tok/s` | **`0.021 s` / `200 tok/s`** | `pos = 275` (`809 tok/s` warm prefill) |
    | `Qwen3-4B-Instruct-2507` cold `3,034`-tok (`out = 119`) | `0.224 s` / `148.6 tok/s` | **`0.183 s` / `152 tok/s`** | **`16,579 tok/s` prefill** |
    | `opencode run --model uniml/qwen3-coder-30b-a3b` | — | **`0.32 s` T1 / `0.41 s` T2** | XML `<tool_call>` (`Read note.txt` -> `CEDAR-9042`), `--continue` (`cached = 3995`, `2409-RADEC`) |
    | 2-slot LRU isolation (`docs/os.html` non-streaming `'o'`) | — | **`cached = 509`, `0.034 s` TTFT** | Slot 0 preserved while raw `'o'` (`flags = 0x01`) ran in slot 1 |

- **Structured `'o'` mode, cooperative HPKE streaming & dual-model 2-slot LRU KV caching (`GpuBoot.lean`, `Kernel/Net/Serve.lean`)**:
  extends the HPKE-sealed `'o'` frame (256 KiB cap in `GpuBoot.lean` and `scripts/os-server.py`) with a
  `u16` LE message count (`1..256`) and `u8 role || u32 len LE || utf8` entries for roles `0..3`
  (`system`/`user`/`assistant`/`tool`), reusing the longest common prefix across a 2-slot LRU
  `32,768`-position BF16 KV cache on the primary model (so `docs/os.html` and `opencode` do not evict
  each other) and a 1-slot `32,768`-position BF16 KV cache on the secondary model while keeping the
  full `UNIMLANS2` statement unchanged. Non-thinking models (`Qwen3-Coder-30B-A3B-FP8`,
  `Qwen3-4B-Instruct-2507`) omit `<think>` tokens (`151667`/`151668`). Optional secondary model weights
  (`'v'` / 64-bit `'V'` frame, e.g. `qwen3-4b-2507` alongside `qwen3-coder-30b-a3b`) run on an isolated
  `Runner` and KV cache via `flags` bit 4 (`0x10`, `0x19` with reset+structured). Setting `flags` bit 5
  (`0x20`) enables cooperative chunked streaming (`sealed-chunk: <hex>`, `info = "uniml sealed chunk v1"`,
  `aad = challenge || u32le(seq)`, UTF-8-boundary aligned, `batch = 8`) driven by
  `Service.step`/`Service.active` (keeping half-closed TCP connections open until finalization),
  followed by the attested `sealed-answer:`. Opt-in speculative decoding (`flags` bit 6, `0x40`) is
  available on dense primary models with `verifyCmd`.
- **Client-side proxy (`scripts/openai-proxy.py`)**: standalone Python 3 (`stdlib` +
  `cryptography`, no `node`) that natively verifies Intel TDX Quote v4 and NVIDIA H100 SPDM P-384
  attestation, seals/unseals `'k'`/`'o'` frames and `/api/os/stream` `sealed-chunk:` lines through
  `scripts/os-server.py` (verifying concatenated streamed bytes equal attested `UNIMLANS2` `text`
  byte-for-byte, with automatic re-key and busy retries), compacts verbose tool schema descriptions by
  default (`--no-compact-tools` to disable), enforces a `28,000`-token / `32,768`-position context
  budget, and serves `/health` and `http://127.0.0.1:8080/v1/{models,chat/completions}` (non-streaming,
  live SSE streaming, and both Qwen3-Coder XML `<function=...><parameter=...>` and JSON `<tool_call>`
  formatting/parsing). Supports full 6-digest measurement pinning (`--expected-rtmr1`,
  `--expected-mrtd`, `--expected-weights`, `--expected-small-weights`, `--expected-tokens`,
  `--expected-firmware`, plus matching `UNIML_EXPECTED_*` env vars), reported under `pinned` in
  `/health`. Covered by `scripts/test-openai-proxy.py`.
- **Host deploy helper (`scripts/deploy-tdx2-uniml.sh`)**: independently computes `RTMR1` from
  `BOOTX64.EFI` via `scripts/check-answer`'s Authenticode SHA-384, stages `uniml` into
  `/var/lib/vms/uniml/` on `tdx2`, restarts `vm-uniml.service` (loading `30b-coder` + `4b-2507` via
  `virtio-blk` with 3-chunk spot-check readback by default), and updates
  `uniml-openai-proxy.service` inside the `opencode` VM with all six pinned digests.

### Ordinary mode and stand-alone checks

In ordinary mode, `scripts/send-firmware /lib/firmware/nvidia` starts the card, runs the channel,
copy-engine, and three compiled-shader trials, and (with `UNIML_WEIGHTS`, `UNIML_TOKENS`, and
`UNIML_PROVE` + `UNIML_CHALLENGE`) answers with a cleartext `UNIMLANS2` (`mode = 0`) statement and
TDX quote.

`gpu-probe` reads only (PCI devices, BAR windows, identity registers, shared memory test).
`lake exe firmware-check fmc.bin bootloader.bin gsp.bin` checks firmware file parsing without a card.

## Layout

| Path | What |
| --- | --- |
| `Mini/`, `Runtime/`, `Proofs.lean`, `Platform.lean`, `Secret.lean` | Layer 0: minimal runtime (in Lean and printed C), proofs, platform interface, and constant-time primitives |
| `Kernel/`, `Demo/`, `OsMain.lean`, `TdxMain.lean`, `MkImage.lean`, `Ask.lean`, `Relay.lean`, `ProbeMain.lean` | Layer 1: AWS Nitro bare-metal and UEFI/TDX drivers, networking (`Kernel/Net/`, retaining `Flat.lean`; `FlatHttp`/`FlatWire` dropped), demo service, and entrypoints |
| `Fast/Bytes.lean`, `Tls/`, `TlsTest.lean`, `Uniml/Crypto/` | Layer 2 (zero EVM): fast byte access, TLS/HPKE (`vectors.txt`, `hpke.txt`, `handshakes.txt`), and SPDM/GSP cryptography (`Aes`, `Gcm`, `Hkdf384`, `P384`, `Pss`, `Quick`) |
| `Uniml/HwSecond.lean`, `Uniml/Gpu/`, `Uniml/Model/`, `Uniml/Text/`, `Uniml/Proof.lean`, `Uniml/Sha256*.lean` | Layer 3: second PCI device, H100 driver, Qwen3-4B/0.6B scheduler and Hopper `sm_90a` kernels, BPE tokenizer, SHA-256, and `UNIMLKEY1`/`UNIMLANS2` HPKE sealing (incl. `sealChunk?`) |
| `GpuBoot.lean`, `GpuProbe.lean`, `FirmwareCheck.lean`, `ModelCheck.lean`, `CryptoCheck.lean`, `CryptoCheckEfi.lean` | Layer 3 executables and offline/freestanding checks |
| `rt/`, `boot/` | Freestanding minimal runtime (`rt/hosted/second.c` for hosted second-PCI-device shims), Nitro boot stub, `boot/efi/*`, and `boot/{hw.c,cipher.c}` |
| `ct-audit-x86/` | Standalone strict x86-64 ELF64 `lean-bincheck sail-audit` harness for all 46 `@[secret]` primitives plus `uniml_ct_audit_leak` negative control |
| `verify/`, `third_party/` | Off-host AWS Nitro attestation verifier, TDX quote verifier (`verify/verify-tdx-quote`), and Nitro EIF build support |
| `scripts/` | Unified `build-efi`, `build-bare`, `build-eif`, `build-min`, `check-boundaries`, `run-efi`, `test-efi`, `tdx-quote`, `run-qemu`, `run-gpu`, `send-firmware`, `check-answer`, `os-server.py`, `os-shell.py`, `openai-proxy.py`, `test-openai-proxy.py`, `launch-public-os.sh`, `cc-*`, `pack-tokenizer`, `fuzz-alloc` |
| `docs/` | Overview & benchmarks (`docs/index.html`), interactive Confidential OS terminal (`docs/os.html`), and browser TDX/NVIDIA/HPKE verifier (`docs/os.js`, `docs/verify.js`, `docs/seal.js`) |
| `trial/` | Reference Linux benchmarks, Mesa two-line Hopper patch (`trial/mesa-hopper.patch`), offline `sm_90a` `.cubin` extractor (`trial/cubin-lean.py`) and kernels (`trial/hopper/`), shader sources (`trial/qwen-fast/`, `trial/qwen-prefill/`), and confidential-mode protocol map (`trial/cc/README.md`) |

## Licence

AGPL-3.0. See [`LICENSE`](LICENSE).
