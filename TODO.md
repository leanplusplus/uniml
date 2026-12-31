# Status

Where the work stands, newest findings first under each heading. Every number has a date, a machine
and a command. What was not run is said.

## The aim

Private inference with proof: Qwen on a graphics card, driven from the unikernel in a trust domain,
prompts sealed to the guest's key, the quote covering the guest program and a hash of the weights. On
the graphics card and not the processor, and fast.

The hard part is "private". With the card in its ordinary mode everything the guest sends it crosses
memory the host reads. Privacy needs the card's confidential mode, in which the guest checks the card's
own attestation and encrypts everything to it. The handshake is in NVIDIA's open kernel source. How
programs are launched in that mode is not published, the open Linux driver leaves it out, and we know
of nobody outside NVIDIA who has done it. So the private end state may not be reachable with a driver
of our own. The work is ordered to find that out cheaply.

## The machine

One host with Intel TDX (two Xeon Gold 6526Y, Linux 7.0, QEMU 10.2.1) and one NVIDIA H100 with 94 GB
(PCI 10de:2321), bound to `vfio-pci` and passed through whole to one guest at a time.

## Done

- **Upgraded `uniml` to `leanplusplus/lean4:v4.38.0-lnpp.4` with zero-copy data-plane, `ByteSpan`, scalar unboxing, and scalarized hot loops.**
  2026-12-30, macOS ARM64 host + Linux `x86_64` CI (GitHub Actions `ubuntu-24.04` + QEMU/OVMF).
  - **Inline `Init.System.Volatile` MMIO & pause:** Retired `silo_hw_load16`/`store16`/`load32`/`store32`/`read_direct`/`write_direct`/`pause`/`load_into` from `boot/hw.c`, `boot/efi/hw.c`, `rt/bare/hw.c`, `rt/hosted/{platform,second}.c`, and `Mini/Shims.lean`; inlined `Volatile.{load16,store16,load32,store32,fence,cpuPause}` in `Kernel/Hw.lean`, `Kernel/Net/{VirtioNet,Gvnic}.lean`, and `Uniml/Gpu/Rm.lean` (keeping UEFI `PciIo`, DMA arena setup, and TDX `%cr3` page-table setup in C).
  - **`Init.Data.MutByteSlice`, `@* DmaBuf`, and `Init.Data.ByteSpan`:** Eliminated `(List.range width).foldl` per-descriptor allocations in `Kernel/Virtq.lean` & `Kernel/Vsock.lean` and 8-`set!` `set64` in `Uniml/Gpu/Bytes.lean`; unified big-endian wire helpers into `Kernel/Net/Address.lean`; replaced `Gvnic` & `VirtioNet` descriptor `scratch : ByteArray` bounce copies with direct `MutByteSlice` + `@* DmaBuf` access; upgraded `Tls/Wire.lean` (`Tls.Cursor := ByteSpan`), `Tls/Client.lean`, and `Tls/Http.lean` to zero-copy `ByteSpan` views over `@& ByteArray`.
  - **`compiler.unboxScalars` & `compiler.scalarizeLoops`:** Replaced `Tls/ChaCha20.lean`'s 8×`UInt64` `pack32`/`lo32`/`hi32` workaround with 16×`UInt32` `@[secret] Words` and unboxed `Keystream` (`16 == maxUnboxFields`, 0 `lean_alloc_ctor` across all active ChaCha20 C IR); replaced bit-packed returns in `Runtime/Utf8.lean` (`read : ... → Option UInt32`, `write : UInt32 → UInt32 × UInt8`, with `Runtime/Utf8Proofs.lean` updated directly), `Gvnic.{takeEach,doneEach,await,awaitNewer}`, `VirtioNet.await`, and `Flat.{find,measure}`; collapsed the 4-Mpps high-arity `partial def` loops (`Gvnic.giveNewer` 17-arg, `VirtioNet.giveEach` 15-arg, `Gvnic.giveEach` 13-arg, `Gvnic.takeNewer` 12-arg) to `while` + `let mut` loops verified at **0 `lean_alloc_ctor` / 0 heap `lean_box_*`** in `scripts/check-zerocopy-ir.py`. Removed `set_option compiler.ownership.check false` in `Uniml/Gpu/Channel.lean` (now passes with `compiler.ownership.check true`; `Uniml/Gpu/Rm.lean`'s 3 `TODO(lean4#12)` overrides remain needed for `forIn'.loop` / merge cases).
  - **Verification:** `scripts/check-boundaries`, `lake build Mini.Run Proofs Kernel.VsockProofs && lake build`, `python3 scripts/check-zerocopy-ir.py`, all 15 hosted tests + `-min` diffs, `ct-audit-x86` (**46/46 CLEAN, 0 FAIL** + negative control `uniml_ct_audit_leak` failed closed), bare-metal `build-bare` + `check-protection bzImage`, and UEFI `build-efi` + live QEMU/OVMF `scripts/test-efi dev`.
  - **Not run:** Live Intel TDX + H100 hardware inference run (no hardware access during toolchain/zero-copy upgrade; verified via hosted unit/crypto/model checks, freestanding `build-efi tdx gpu-boot`, and QEMU/OVMF `test-efi dev`).

All on 2026-12-02.

- **Compiled programs run on the card from the unikernel, in a trust domain, and answer right.**
  The same run again, carried on. Three small compute shaders (`trial/vkmini/run.sh` writes them:
  copy each number; double it and add one; add each number and the seven after it, going round at the
  end, which has a loop and a division), compiled by Mesa's compiler on a Linux VM and kept in the
  image as numbers (`Uniml/Gpu/Programs.lean`, 12, 14 and 139 instructions). The guest puts a
  program, its tables, 4,096 input numbers and a 384-byte description of the job in memory shared
  with the card, tells the compute engine to schedule it, and waits for a mark the card writes when
  the engine is idle again. All 4,096 results of each program are compared with what whole-number
  arithmetic in Lean says they must be, bit for bit: all right. From launch to done, 30 or 31
  microseconds each, about 18 of which are the two register writes that go by way of the host. One
  run. One thing learnt on the way: the card remembers a program by its address, and a second
  program written over the first at the same address ran as the first.
- **Qwen3-0.6B answers from the unikernel, in a trust domain, with the reference's ids.** 2026-12-02,
  same machine, card in its ordinary mode: not private. No Linux and no NVIDIA software in the guest.
  `gpu-boot` is sent the firmware, the weights (1,192,431,616 bytes, flattened by
  `trial/qwen/flatten.py`; in card memory in 17 s, SHA-256 `dd0a6884...a60e` as the script printed
  it, read back the same) and the packed tokenizer, then a prompt. `Uniml/Model/Qwen.lean` queues 342
  compute jobs for a token once and sends the queue again for each token; the guest writes the
  position and reads back one number, the token the card picked. The thirteen programs are in
  `Uniml/Model/QwenPrograms.lean`, compiled by Mesa from `trial/qwen-fast/*.comp`. (The first set,
  `trial/qwen`, was eleven programs and 427 jobs a token. It gave the same ids at 195 to 215 tokens
  a second.)
  The reference prompt's 23 ids in, 128 out with the end tokens never picked, as the reference was
  made: **all 128 are PyTorch's in 32-bit floats**, and the first 66 are the bf16 reference's
  (`trial/ref-0.6B.json`), which is also where PyTorch in 32-bit floats leaves the bf16 list. Five runs
  over five starts with the faster set, 2026-12-03, the same ids each time. Asked in text "Explain
  in three sentences why the sky is blue.", it answered in three sentences about scattering; the
  text goes through the Lean tokenizer both ways.
  Speed, 2026-12-03, the faster set: 331 to 423 tokens a second generated (331, 423, 388, 415 and
  407 in five starts). The first prompt after a start is taken in at 175 to 181 tokens a second,
  a second prompt of 23 on the same start at 500, and its 59 more tokens came at 457: the card is
  slow for its first moments of work after sitting idle. The same programs driven from Linux
  through Mesa gave 259 to 269 from a fresh process and 323 once the card was up to speed.
  llama.cpp on this model on this card gave 633 with CUDA and 311 over Mesa (tables below). So
  this is between a half and two thirds of CUDA.
  The first runs of the first set gave 100. What made the difference was where things the card
  reads lie. A job that
  read even one number from memory shared with the host took up to 20 microseconds longer, more
  the more of the card's processors took part; and a job whose description and program were in
  shared memory took 3 microseconds longer again. All of it is now in card memory, written through
  the card's memory opening: the table of parameters, the position, the token, the programs, the
  descriptions. Pages of 2 MiB for the weights and the arrays made no difference that could be
  measured. What the faster set changed is in `trial/qwen-fast/README.md`: fewer jobs a layer
  (the norm and the adding up of a row's parts folded into their neighbours), four numbers to a
  load, the attention's positions shared among 8 threads, the token picked in three short steps,
  and two loads of weights asked for at a time. The launcher did not change.
  Each kind of job, 200 times over in one sending at position 149, in microseconds a job, beside
  the same from Linux from submission to done (`trial/qwen-fast/README.md`):

  | Job | Groups | From the unikernel | From Linux through Mesa |
  | --- | --- | --- | --- |
  | embed | 16 | 2.7 | 2.3 |
  | matvec_n for q, k, v | 257 | 5.1 | 5.0 |
  | sum_norm | 64 | 3.6 | 3.5 |
  | qk_rope | 48 | 6.2 | 6.0 |
  | att_scores | 38 | 7.4 | 7.3 |
  | att_mix | 256 | 4.9 | 4.8 |
  | att_join | 32 | 3.1 | 2.9 |
  | matvec_o for `o_proj` | 128 | 4.7 | 4.6 |
  | x_add | 16 | 3.6 | 3.5 |
  | matvec_n for the MLP's first half | 385 | 5.8 | 5.6 |
  | silu | 48 | 4.0 | 3.9 |
  | matvec_d for `down_proj` | 128 | 5.8 | 5.7 |
  | x_add | 16 | 3.7 | 3.5 |
  | matvec_n for the logits | 9497 | 101.9 | 98.3 |
  | sum_norm into the logits | 2374 | 5.7 | 7.9 |
  | amax1, amax2, amax2 | 38, 1, 1 | 5.7, 5.1, 4.6 | 8.9, 7.8, 6.5 |

  The table adds up to 1.74 ms a token. A token took 2.4 to 2.6 ms in the runs that were up to
  speed. In the table a job reads the same weights 200 times and finds them near at hand; in a
  token each matrix is read once. On Linux that difference was 0.2 ms for the layers' matvecs,
  and the rest was not tracked down.
  97 in 100 parts of a token's time is the card working; the guest's own part is the rest.
  Two things were wrong on the way, neither with a fault. A program with branches that threads of a
  group take differently needs the job description to say how many branch registers it uses, and
  ours said none. And the engine has to be told to forget what it has read before each job that
  reads what another wrote; Mesa does that at every barrier.
- **An answer comes with a quote, and the quote checks out.** 2026-12-02, in a trust domain on
  this box, card in ordinary mode. A question sent with 32 random bytes in front (`UNIML_PROVE`,
  `UNIML_CHALLENGE` to `scripts/send-firmware`) came back with the text, a statement (the weights'
  hash, the tokenizer's hash, the 23 tokens in, the 45 out, the text) and a quote the guest itself
  asked the host for. `scripts/check-answer` on what came back: the quote carries SHA-256 of the
  question with its challenge and SHA-256 of the statement; the two hashes in the statement are
  those of the files on disk; the quote verifies up to Intel's root for a trust domain not in debug
  mode (the unikernel's `evm/demo/check-quote.mjs`, all seven steps); and RTMR1 in the quote is what
  replaying the firmware's three measurements gives from the image file on disk. Against the same
  answer with the question, the challenge, the limit or one byte of the text changed, the checker
  fails each time, and it fails when the weights file named is another. `Uniml/Proof.lean` has the
  layout; `lake exe model-check` holds the Lean to bytes worked out apart in Python.
  What this does not show: MRTD and RTMR0 are printed and not worked out from the firmware file, so
  which firmware started the image is still taken on our word for this box. Nobody asked Intel
  whether the processor's certificate is revoked or its firmware out of date. And the statement is
  the guest's word for what it sent the card and what came back: the card in this mode vouches for
  nothing. Two runs, two questions, each on a start of its own.
- **The cryptography the card's key exchange needs, in Lean, checked without a card.** 2026-12-02,
  as an ordinary process (`lake exe crypto-check`). AES-256 one block (FIPS 197's example); AES-256
  in Galois/Counter Mode (the mode's published cases 13 and 14, and 200 bytes with 37 beside them
  against Python's `cryptography`; opening refuses when one bit of the tag, the hidden bytes, the
  data beside, the nonce or the key is changed); HMAC-SHA-384 (RFC 4231's second case) and
  HKDF-SHA-384 (against the same package); the P-384 exchange (the base point, two public halves
  and the shared secret from both sides against the same package; a point off the curve and
  coordinates not below the prime refused). `Uniml/Crypto/`. No secret decides a branch or an
  address in any of it, by how it is written; nothing measures that. SHA-384 and certificates are
  the unikernel's own, built from its source in place (`lakefile.lean`).
  Not yet used by anything: nothing in an image calls it. AES here is slow by design (no table,
  some tens of microseconds a block), right for messages to the firmware and wrong for weights.
- **Qwen's tokenizer in Lean gives the reference's ids.** 2026-12-02, as an ordinary process
  (`lake exe model-check tokens.bin reference.txt`), not yet in the guest. `Uniml/Text/` cuts text as
  the model's `tokenizer.json` says (its pattern written out by hand; there is no regular expression
  engine), joins byte pairs, and finds the model's control words. The vocabulary and the 151,387 joins
  come as one flat file (`scripts/pack-tokenizer`, 4 MB), not in the image. Against the Hugging Face
  tokenizer on 76 texts (English, punctuation, numbers, runs of spaces and line breaks, Chinese,
  Japanese, Korean, emoji, accents, code, the chat template, an empty text, a long word): the same ids
  for 75, and the ids give back the text. The other one is not composed text (Unicode NFC) and is
  refused: composing is not done here, and text is checked with the standard's quick test instead, so
  that we never tokenize something other than what the reference would have seen.
- **Weights go from the network into card memory, hashed on the way, and come back the same.**
  2026-12-02, same machine. `scripts/send-firmware` with `UNIML_WEIGHTS` naming a file sends it after
  the rest. The guest takes it 16 MiB at a time into memory shared with the card, hashes what arrived
  (SHA-256, in Lean), and has the card copy each piece into its own memory with the compiled program
  that copies. Nothing of it stays in the guest's heap. At the end the card copies all of it back, piece
  by piece, and the guest hashes that too. A 64 MiB file of random bytes: the hash is the file's
  (`sha256sum` on the host), and what came back from card memory hashes the same. In at 72 MiB a second
  with the hashing, back at 258. The file was a test file, not a model's weights.
  Two things learnt, both about what the card remembers by address. It kept the table that names a
  job's arrays, and ran a later job over the arrays of an earlier one, off the end of them. And its
  threads kept what they had read: when the guest had put new bytes in the same shared memory, some
  groups of threads (20 to 180 of 65,536) copied the old. The runner now starts each sending with the
  command that has the engine forget both (`computeForget`).
  The firmware's word of a fault is now read: which channel, what kind, what address. That is how the
  first of the two was found.
- **The unikernel has the card's compute engine do something, in a trust domain.** The same run as
  the start below, carried on (`gpu-boot`, the `c` request, which `scripts/send-firmware` sends
  after the start). In Lean: page tables for an address space of our own, written into card memory;
  a channel in it; the memory the engine keeps a channel's state in, handed to the firmware; a ring
  and a list of commands in memory shared with the card. Two lists were sent. One does nothing, and
  the card took it. The other binds the compute engine and tells it to write sixteen bytes we chose
  to an address that we mapped to shared memory: the bytes were there within a millisecond. This is
  the open Linux driver's order of requests, taken from a trace of it on this card and firmware.
  Before a channel can use the engine the firmware has to work out the engine's starting state,
  which takes a throwaway channel: 247 ms. The channel we keep: 117 ms. One run.
- **The processor reaches card memory itself.** The card shows its memory through a megabyte of its
  registers. Asked of the host four bytes at a time, as the trust domain's firmware does for every
  register, a megabyte took 2,385 ms to zero. The guest's page tables had that megabyte marked as
  the domain's own memory; with it marked shared (`Hw.openDirect`, in `boot/hw.c`) the processor
  writes it directly: 47 ms a megabyte. Only that megabyte is opened. Every other register still
  goes by way of the firmware.
- **The unikernel starts the card's firmware, in a trust domain.** `gpu-boot` under
  `scripts/run-gpu`, then `scripts/send-firmware /lib/firmware/nvidia` (firmware 570.144, the files
  Ubuntu ships for the open driver). The guest claims a virtio network card and the H100 together,
  takes the three files over its own TCP (60.6 MB, the largest straight into memory shared with the
  card), hands the first to the card's security processor, which accepts it, and waits. The card's
  main processor comes up running the firmware and the firmware says so through the message queues.
  Asked what it has, it answers "NVIDIA H100 NVL" and one stretch of usable memory of 95,572 MiB;
  the card's own register says 95,830 MiB. From the request to the answer took 1,944, 1,932 and
  1,928 ms in three runs. Each run was a fresh guest; QEMU resets the card between guests.

  This is the card being driven with no Linux and no NVIDIA driver in the guest: under 900 lines of
  Lean after the open Linux driver's start-up path. The card is in its ordinary mode, so none of it
  is private.

  While starting, the firmware logs one failed check of its own, naming
  `NV_PGC6_AON_SECURE_SCRATCH_GROUP_05_0_GFW_BOOT_PROGRESS`. It comes up all the same. We have not
  looked at whether the open Linux driver sees the same.
- **Network card and graphics card work together in the unikernel.** The same runs: both claimed,
  each with its own shared memory, and 60 MB arrives over one while the other is held.

- **The unikernel finds the card in a trust domain.** `gpu-probe` under `scripts/run-gpu`, with the
  firmware told to leave 256 GiB above 4 GiB for address ranges. It sees 8 PCI devices and claims the
  card as a second device beside the place a network card has. 256 MiB of memory is shared with the
  card, which took 1.7e9 and 2.3e9 processor ticks to set up in two runs. The windows are 16 MiB,
  128 GiB and 32 MiB. Boot register 0 reads `180000a1` and boot register 42 reads `180a1000`, the
  values Linux reads from the same card in an ordinary VM. One register read through the firmware
  cost 21,000 and 28,000 ticks in those runs. The first and last pages of the shared memory hold what
  is written to them. It reads only: nothing is started on the card. The second of the two runs was
  the image built from this repository.
- **The speed to beat.** An ordinary Linux VM, not a trust domain, the card in its ordinary mode,
  NVIDIA's driver 580.196.07, CUDA 13.0 and llama.cpp, weights as 16-bit floats,
  `llama-bench -ngl 99 -p 512 -n 128 -r 3`:

  | Model | Prompt tokens a second | Generated tokens a second |
  | --- | --- | --- |
  | Qwen3-0.6B | 55,600 (varied by half between runs) | 633 |
  | Qwen3-4B | 23,600 | 213 |

- **A reference answer to match.** PyTorch on the same VM, Qwen3-0.6B, greedy: the prompt's 23 token
  ids and the ids generated from it are in `trial/ref-0.6B.json` (`trial/ref_torch.py` made it). A
  model run from the unikernel has to produce the same ids.
- **The open Linux driver starts this card.** Linux 7.0 with nouveau and the firmware files
  `nvidia/gh100/gsp/{gsp,fmc,bootloader}-570.144.bin` in an ordinary VM: "NVIDIA GH100 (180000a1)",
  "gsp: RM version: 570.144", 95,830 MiB, about two seconds from probe to ready. This is the sequence
  a driver in Lean follows (nouveau's `fsp/gh100.c`, `gsp/gh100.c`, `gsp/rm/r535`, `r570`).
- **Qwen runs on this card with no NVIDIA software but the card's firmware.** An ordinary Linux VM,
  the open kernel driver, Mesa's open Vulkan driver and compiler at commit `c9fd312` with the two
  changes in `trial/mesa-hopper.patch`, and llama.cpp's Vulkan backend. Both models answer a question
  sensibly, and Qwen3-4B's first 300 characters are the same as from a run on no card at all.
  llama.cpp's comparison of single operations against the processor passes every case of the nine
  operations tried (ADD, ABS, MUL_MAT, RMS_NORM, SILU, ROPE, SOFT_MAX, GET_ROWS, CPY: 4,728 cases).
  `trial/opencheck.sh` is the run. Speed, same benchmark as above, two runs:

  | Model | Prompt tokens a second | Generated tokens a second | Generated, against CUDA |
  | --- | --- | --- | --- |
  | Qwen3-0.6B | 7,500 and 9,250 | 311 and 311 | 0.49 |
  | Qwen3-4B | 1,960 and 1,930 | 100 and 100 | 0.47 |

  Prompt speed is much further behind CUDA's than generation is: roughly a sixth and a twelfth.

  This is with two things switched off that still go wrong (below). It shows that programs for this
  card can be had from an open compiler, and how a job is launched on it.

## What Mesa gets wrong on this chip family, and how it was found

Mesa says it does not support Hopper cards and has to be forced
(`NVK_I_WANT_A_BROKEN_VULKAN_DRIVER=1`). Out of the box, at 25.2.8 and at the head alike, nothing it
sends the card runs: the smallest job there is, a program that writes 42 to every element of a buffer
(`trial/vkmini`), leaves the buffer untouched, without an error anywhere. llama.cpp over it "ran" at
296 and 265 generated tokens a second and answered with nonsense: the speed and output of jobs that
did nothing.

To find out why, we recorded what NVIDIA's own library sends this card for a three-element add
(tinygrad's ioctl tracer, taught Hopper's channel class), decoded the job description it uploads
(`trial/qmd_decode.py`) and set it beside Mesa's. And we compiled the same small kernels with
NVIDIA's compiler for this chip (`trial/sass.sh`) and set the instruction encodings beside Mesa's.

- **Fixed: the job description does not say what kind of job it is.** From version 4 of the format,
  which this chip family uses, a field gives the kind, and zero means a queue. NVIDIA sends "a grid
  of thread blocks". Mesa leaves zero, and the card takes the job and does nothing. One line.
- **Fixed: a branch's target is encoded the old way.** On this chip family (instruction set version
  90) the target is stored in two pieces. Mesa does that from version 100 on. A program with any
  branch jumped into nowhere and the card reported "Illegal Instruction Encoding". One number.
- **Worked around: uniform registers.** With Mesa's compiler using them, a variable integer division
  still stops with "Illegal Instruction Encoding". `NAK_DEBUG=nougpr` turns them off. Which
  instruction it is has not been found. NVIDIA's compiler, for the same division, uses none of the
  uniform-register instructions Mesa emits there.
- **Worked around: the card's matrix units.** With llama.cpp using them, 90 of 2,882 matrix-multiply
  cases give wrong numbers; with them off, none. Qwen3 answers sensibly either way, and is a little
  slower with them on for generation and twice as fast for the prompt (Qwen3-0.6B 293 generated and
  15,100 prompt tokens a second, Qwen3-4B 98 and 3,810). Not looked into.
- Square root and exponential give bits that differ from the software Vulkan driver's. No fault is
  reported and llama.cpp's checks, which allow a tolerance, pass. Taken to be rounding; not checked.

Other differences between NVIDIA's job and Mesa's turned out not to matter for a job to run: the
code-version field of the job description (NVIDIA sets 0x90, Mesa 0), the group field, and telling
the compute engine the instruction-set version (NVIDIA does, Mesa does not).

The two fixes are Mesa's to have. They have not been sent anywhere.

tinygrad's own NVIDIA driver does not run this card either. It does not list the chip family; with
its lists widened it starts, and its first copy hangs, with Mesa's compiler and with NVIDIA's alike.
Not pursued.

## The card's confidential mode

Tried on 2026-12-02 and switched off again afterwards. The mode is set from the host with NVIDIA's
`gpu-admin-tools` as root (`--set-cc-mode=on --reset-after-cc-mode-switch`, and `off` the same way)
and survives until it is set back. Both directions worked.

- **8K context and multi-mode sealed `'o'` (`osMode` `0..3`) verified on Qwen3-4B in ordinary and confidential mode.**
  2026-12-04, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321, host TDX QGS quoting service), `bash /data/gpu-trial/cc-os8k-try.sh 87`
  (`CC mode is off` verified afterwards).
  - What changed (`Uniml/Model/Qwen.lean`, `GpuBoot.lean`, `THREAT_MODEL.md`, `TODO.md`):
    - `Qwen.fresh` raises the default and upper `most` limit from `4096` to `8192` and moves
      `vcAt` from `at_ + 0x60000000` to `at_ + 0x80000000` (1.5 GiB above `kcAt := at_ + 0x20000000`,
      so Qwen3-4B's 1.125 GiB `kc`/`vc` caches have zero overlap; `s` uses 1 MiB of its 2 MiB `large`
      page at `+0x08000000`, `Runner.baked` uses 219,112 B of its 256 KiB region).
    - `GpuBoot.lean` adds `osMode : UInt8 := 0` to `Machine`, `osAppPrompt`, and `osKernelPrompt`,
      and decodes `flags` bits `2:1` (`(flags >>> 1) &&& 3`) in `'o'` (`0` = Linux bash shell,
      `1` = HTML5 GUI app synthesizer, `2` = neural OS kernel, `3` = custom prompt split on first
      `0x00` byte into system/user parts; rejecting empty user bytes), keeping bit 0 (`reset`)
      and `UNIMLANS2` / `REPORTDATA` / `pos=<used>/8192; ` / HPKE envelopes unchanged.
  - Observed numbers (`cc-os8k-try.sh 87`, zero runtime firmware asserts):
    - `lake build gpu-boot`, `scripts/build-efi tdx gpu-boot`, `lake exe model-check`, and
      `lake exe crypto-check` all passed.
    - Ordinary-mode Qwen3-4B (weights in 111,440 ms at 68 MiB/s, readback 29,006 ms): **128 of 128
      PyTorch fp32 AND bf16 ids**, 23 prompt tokens in 236 ms (97 tok/s), 127 more in 606 ms
      (**209 tokens a second**).
    - Confidential-mode Qwen3-4B (`mode = 1`, weights via CE decrypt in 139,422 ms at 55 MiB/s,
      encrypted readback 62,726 ms, set up in 68 ms / 438 jobs):
      - Reference prompt: **128 of 128 PyTorch fp32 AND bf16 ids**, 23 prompt tokens in 596 ms
        (38 tok/s), 127 more in 623 ms (**203 tokens a second**).
      - `'k'` + 7-turn sealed `'o'` session across `osMode` `0..3` verified via
        `os-shell.py verify_os_turn` (TDX quote, `RTMR1`, NVIDIA P-384 chain & 64-block measurement
        sig, `'k'` baseline pinning, zero plaintext/`statement:` on wire):
        - Turn 1 (`osMode=0, reset=1, flags=1`, `pwd && ls -la`): 99 in, 56 out, `pos=155/8192`, 650 ms / 323 ms (170 tok/s).
        - Turn 2 (`osMode=0, reset=0, flags=0`, `echo "secret42" > note.txt && ls`): 25 in, 28 out, `pos=208/8192`, 280 ms / 163 ms (165 tok/s).
        - Turn 3 (`osMode=0, reset=0, flags=0`, `cat note.txt`): 17 in, 3 out, `pos=228/8192`, 250 ms / 102 ms, `secret42`.
        - Turn 4 (`osMode=1, reset=1, flags=3, max_new=768`, scientific calculator): 187 in, 768 out, `pos=954/8192`, 998 ms (187 tok/s) / 4,278 ms (179 tok/s), self-contained `<!doctype html>` output (2,565 chars, zero markdown fences).
        - Turn 5 (`osMode=1, reset=0, flags=2, max_new=768`, dark/light toggle + history): 23 in, 768 out, `pos=1744/8192`, 249 ms / 4,876 ms (157 tok/s), self-contained `<!doctype html>` refinement (2,341 chars).
        - Turn 6 (`osMode=2, reset=1, flags=5, max_new=256`, `Remember x = 42...`): 84 in, 56 out, `pos=140/8192` (clean KV reset), 623 ms / 322 ms (170 tok/s).
        - Turn 7 (`osMode=3, reset=1, flags=7, max_new=120`, custom `0x00` split `"Reply with ONLY the exact token 918273.\x00hello"`): 32 in, 6 out, `pos=38/8192`, 335 ms / 80 ms, `918273`.
    - Tightened `osAppPrompt` polish pass (`cc-os-polish-try.sh 88` on `GpuBoot.lean`, `lake build gpu-boot`, `scripts/build-efi tdx gpu-boot`, `lake exe model-check`, `lake exe crypto-check`, `CC mode is off` verified afterwards; `osAppPrompt` enforces compact comment-free HTML5 `< 1,400` tokens, `#121514`/`#1a1e1c`/`#e9ebe7`/`#43c59e` palette, zero `alert()`/`confirm()`/`prompt()`, zero external URLs/fences, and mentions `window.unimlOS.ask` + `window.unimlOS.openApp`):
      - Weights streamed via CE decrypt in 159,871 ms at 47 MiB/s (encrypted readback 70,487 ms, set up in 69 ms / 438 jobs).
      - `'k'` (`scripts/check-answer --require-cc`) + 3 real Suggested Apps (`osMode=1, reset=1, flags=3, max_new=2560`, all verified via `os-shell.py verify_os_turn` with zero cleartext/`statement:` on wire, ending cleanly with `</script>` and `</html>`, zero `alert(`/confirm/prompt/fences):
        - *Retro Snake*: 256 in, 1,440 out (`pos=1696/8192`), 1,366 ms (187 tok/s) / 8,625 ms (166 tok/s), 4,791 chars.
        - *Compound Interest + Chart*: 260 in, 1,095 out (`pos=1355/8192`), 1,406 ms (184 tok/s) / 6,399 ms (170 tok/s), 3,755 chars.
        - *Unit Converter*: 259 in, 1,053 out (`pos=1312/8192`), 1,460 ms (177 tok/s) / 6,116 ms (172 tok/s), 3,479 chars.
    - **`unimlOS` v2 hybrid flagship apps, capability-gated `/home/user` VFS, sandbox `localStorage` & runtime error capture (`cc-os-polish-try.sh 89` + `test-os-web.mjs`, `CC mode is off` verified afterwards)**:
      - Updated `osAppPrompt` in `GpuBoot.lean` to enforce normal-flow flex HUD/stage/footer layout (no overlapping `position: fixed` overlays), safe idle/velocity state checks, dynamic speed scaling, and `localStorage` / `window.unimlOS.kvGet`/`kvSet`/`fs` usage; rebuilt `BOOTX64.EFI` (`lake build gpu-boot` 161 jobs, `scripts/build-efi tdx gpu-boot`, `lake exe model-check`, `lake exe crypto-check`).
      - Extended `docs/os.js` (`normalizeVfsPath`, `VFS_MAX_FILE_BYTES`, `buildSandboxedAppDoc` `localStorage`/`sessionStorage` shim mirrored to parent, `unimlOS:runtimeError` telemetry, and `window.unimlOS.fs.{list,read,write,rm}`), added curated `docs/os-apps.js` flagship apps (`Neon Snake`, `Neural Synth`, workspace-backed `AI Notes & Writer`, and `Neural Files` explorer with `"Build App from File"`), and updated `docs/os.html` (in-browser VFS, capability permission prompts for untrusted iframes, `"Auto-Fix with AI"` error banner, `"Save"` to `/home/user/apps/*.html` + pinned desktop icons, live dock window taskbar + `"Cascade"`, VFS-aware Terminal & Assistant, and updated `THREAT_MODEL.md` / `docs/index.html`).
      - `node /data/gpu-trial/test-os-web.mjs` and `python3 /data/gpu-trial/test-seal-python.py` passed all checks (including `normalizeVfsPath` traversal rejection, sandbox `localStorage`/`fs` shim injection, and all 4 `os-apps.js` catalog entries).
      - `cc-os-polish-try.sh 89` (`CC mode is off` restored afterwards): weights arrived in 146,901 ms at 52 MiB/s (readback 63,001 ms, set up in 67 ms); `'k'` (`RTMR1` `9fb30d2eb0fde7ec...`, `mode = 1`) and all 3 Suggested Apps passed `verify_os_turn --require-cc` under 2,560 tokens with zero cleartext on wire (`Retro Snake` 490 in / 1,428 out / `pos=1918/8192` / 159 tok/s; `Compound Interest + Chart` 436 in / 1,588 out / `pos=2024/8192` / 159 tok/s; `Unit Converter` 435 in / 1,739 out / `pos=2174/8192` / 157 tok/s).
  - Not run: Qwen3-4B KV fill from position 2,175 to 8,192 (or chunked `> 1,333`-token prompts on
    4B); official NVIDIA RIM comparison for firmware `570.144`.

- **Qwen3-4B runs end-to-end in ordinary and confidential mode at 209 / 202 tokens a second with 128/128 reference IDs.**
  2026-12-03, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321, host TDX QGS quoting service), `bash /data/gpu-trial/cc-qwen4b-try.sh 86`
  (`CC mode is off` verified afterwards).
  - What changed (`Uniml/Model/QwenPrograms.lean`, `Uniml/Model/Qwen.lean`, `GpuBoot.lean`,
    `scripts/send-firmware`, `trial/qwen/flatten.py`, `THREAT_MODEL.md`, `TODO.md`):
    - Added `matvecN4B` (`QUADS=320, PARTS=16, NORM`), `matvecO4B` (`QUADS=512, PARTS=32`), and
      `matvecD4B` (`QUADS=1216, PARTS=32`) to `Uniml/Model/QwenPrograms.lean` (compiled via pinned
      patched Mesa `c9fd3120` + `trial/mesa-hopper.patch`, `NAK_DEBUG=nougpr,print`).
    - Added `Qwen.Config` (`qwen3_0_6b`, `qwen3_4b`), moved `mx` out of `small` to `at_ + 0x0c000000`
      (`524,288` B for 4B), parameterized `ensureScores` by `qHeads` and `pickJob` by layer count,
      and switched `Qwen.fresh` to per-layer `w` buffer bindings (`wLayer l` / `wNext l`) so all
      byte offsets inside NAK (`ishl %idx, 4` before `u2u64`) stay under 202 MiB for 7.5+ GiB
      weights.
    - Added 64-bit `'W'` weight-upload frame in `GpuBoot.lean` and `scripts/send-firmware` (used
      for weights `>= 4 GiB`, 600 s default socket timeout), raised `World.floor` to `32 <<< 30`,
      and matched `(weightsBytes, weightsHash)` in `modelReady`.
  - Observed numbers (`cc-qwen4b-try.sh 86`, zero runtime firmware asserts):
    - `lake build gpu-boot`, `scripts/build-efi tdx gpu-boot`, `lake exe model-check`, and
      `lake exe crypto-check` all passed.
    - Ordinary-mode Qwen3-0.6B regression: **128 of 128 PyTorch fp32 ids** (66 of 128 bf16) at
      181 prompt (127 ms) / **335 generated tokens a second** (378 ms; weights 19,792 ms at
      57 MiB/s, readback 4,366 ms).
    - Ordinary-mode Qwen3-4B (8,045,436,928 B, SHA-256 `b7148744...359f`, arrived in 128,601 ms
      at 59 MiB/s, readback 30,721 ms): **128 of 128 PyTorch fp32 AND bf16 ids** (`/data/gpu-trial/qwen4b/ref-4B.json`),
      23 prompt tokens in 260 ms (88 tok/s), 127 more in 606 ms (**209 tokens a second**).
    - Confidential-mode Qwen3-4B (`mode = 1`, weights streamed via CE decrypt in 143,064 ms at
      53 MiB/s, encrypted readback 66,526 ms, set up in 60 ms / 438 jobs):
      - Reference prompt: **128 of 128 PyTorch fp32 AND bf16 ids**, 23 prompt tokens in 581 ms
        (39 tok/s), 127 more in 627 ms (**202 tokens a second**, matching CUDA CC 209 tok/s).
      - `'k'` + 3-turn sealed `'o'` OS session verified via `verify_os_turn --require-cc`
        (TDX quote, `RTMR1`, NVIDIA P-384 chain & 64-block measurement sig, `'k'` baseline pinning):
        - Turn 1 (`flags=1`, `pwd && ls -la`): 99 in, 56 out, `pos=155/4096`, 631 ms / 324 ms (169 tok/s), `/home/user` listing.
        - Turn 2 (`flags=0`, `echo "secret42" > note.txt && ls`): 25 in, 28 out, `pos=208/4096`, 295 ms / 193 ms (139 tok/s), `secret42\n-rw-r--r-- 1 user user 8 Nov  6 00:00 note.txt`.
        - Turn 3 (`flags=0`, `cat note.txt`): 17 in, 3 out, `pos=228/4096`, 218 ms / 82 ms, `secret42`.
  - Not run: Qwen3-4B past position 228 (or chunked `> 1,333`-token prompts on 4B); verifying the
    64 H100 measurement blocks against a published NVIDIA RIM file; Qwen3-8B.

- **4K context, exact multi-turn KV cache, and 5-turn sealed `'o'` OS session verified on H100 in confidential mode.**
  2026-12-03, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321, host TDX QGS quoting service), `bash /data/gpu-trial/cc-os-try.sh 84 300`
  (`CC mode is off` verified afterwards).
  - What changed (`Uniml/Model/Qwen.lean`, `Uniml/Gpu/Runner.lean`, `GpuBoot.lean`,
    `THREAT_MODEL.md`, `TODO.md`):
    - `Qwen.fresh` defaults to `most := 4096`: moves attention scores `s` out of `small` into its
      own 2 MiB `large` page (`at_ + 0x08000000`), separates `kcAt` (`at_ + 0x20000000`) and
      `vcAt` (`at_ + 0x60000000`) by 1 GiB (448 MiB each at 4096), and chunks `Qwen.promptFirst`
      into `<= 1300`-token ring slices (`<= 3902` ring entries) with copy-engine mark sync in
      confidential mode so prompts over 1,333 tokens never overflow the 4,096-entry channel ring.
    - `Runner` bumps `bakedAt := 0x1a0000`, `bakedBytes := 0x40000` (256 KiB for 4K `posCmds`),
      and `slots := 853` (`0x100000 .. 0x19ff00`, zero overlap).
    - `Qwen.generateMore` rewinds `m.position` to `batchStart + j + 1` when `stop tok` hits at
      batch index `j < b` (discarding speculative KV entries written past the stop token) and
      returns `(stopped, lastTok)` so continuation turns feed an un-fed `lastTok` if a prior
      turn hit `maxNew`.
    - `GpuBoot.lean` tracks `osStarted` and `osNeedsToken` on `Machine`, adds `reset` parameter
      to `generate` (keeping `'i'`/`'p'`/`'a'`/`'e'` resetting `position := 0`), and adds sealed
      multi-turn OS session command `'o'` (`u32 maxNew || u8 flags || utf8 cmd`, bit 0 = reset),
      prepending `pos=<used>/<most>; ` to the sealed `pace` string inside `sealed-answer:`.
  - Observed numbers (`cc-os-try.sh 84 300`, zero runtime firmware asserts):
    - `lake build gpu-boot`, `scripts/build-efi tdx gpu-boot`, `lake exe model-check`, and
      `lake exe crypto-check` all passed.
    - Ordinary-mode regression: **128 of 128 PyTorch fp32 ids** (66 of 128 bf16) at 179 prompt /
      **413 generated tokens a second**, plus a 1,500-token chunked `'i'` prompt in 3,619 ms
      (414 tokens a second).
    - Confidential mode (`mode = 1`, weights 56–59 MiB/s ordinary / 44 MiB/s CC on run 83, model set up
      in 38 ms): `'k'` quote + NVIDIA P-384 chain + 64-block measurement signature verified; 5
      consecutive sealed `'o'` turns all verified via `check-answer --require-cc` primitives
      (TDX quote, `RTMR1`, NVIDIA P-384 SPDM chain & measurement sig, `'k'` baseline pinning,
      zero plaintext command/output on wire):
      - Turn 1 (`flags=1`, `pwd && ls -la`): 99 in, 6 out, `pos=105/4096`, 622 ms / 45 ms (`111` tok/s), output `/home/user`.
      - Turn 2 (`flags=0`, `echo "secret42" > note.txt && ls`): 25 in, 10 out, `pos=140/4096`, 151 ms / 57 ms (`157` tok/s), output `/home/user/secret42`.
      - Turn 3 (`flags=0`, `cat note.txt`): 17 in, 10 out, `pos=167/4096`, 40 ms / 38 ms (`236` tok/s), output `/home/user/secret42`.
      - Turn 4 (`flags=0`, `max_new=3`, `echo "cutoff_test"`): 20 in, 3 out, `pos=189/4096` (hit `maxNew`, saved `osNeedsToken`), 96 ms / 15 ms (`133` tok/s).
      - Turn 5 (`flags=0`, `echo "resumed_ok"`): 21 in (fed `osNeedsToken` + turn boundary), 3 out, `pos=213/4096`, 133 ms / 77 ms.
    - Confidential-mode 1,400-token chunked `'i'` prompt (testing `promptFirst` chunking and
      `att_scores` bucket resize past 1,024 in CC mode): 1,400 tokens in and first out in 3,376 ms
      (414 tokens a second).
  - Not run: verifying the 64 H100 measurement blocks against a published NVIDIA RIM file;
    filling the KV cache all the way from 1,400 to 4,096 positions; browser live click-through
    against QEMU (verified via Node mock/capture suite `test-os-web.mjs`).

- **Sealed Q&A with dual TDX + H100 attestation verified end-to-end in confidential mode.**
  2026-12-03, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321, host TDX QGS quoting service), `bash /data/gpu-trial/cc-prove-try.sh 78 240`
  (`CC mode is off` verified afterwards).
  - What changed (`Uniml/Gpu/Exchange.lean`, `Uniml/Gpu/Start.lean`, `Uniml/Proof.lean`,
    `GpuBoot.lean`, `ModelCheck.lean`, `lakefile.lean`, `scripts/check-answer`,
    `scripts/send-firmware`):
    - `Exchange.Keys` keeps raw `chainBytes` and `Exchange.CardProof` stores the card's SPDM
      certificate chain, signed measurement transcript, 96-byte P-384 signature, and 64 DMTF
      measurement blocks; `Start.start` now fails hard in confidential mode if measurements fail
      and keeps `cardProof` in `Running`.
    - `GpuBoot.lean` hashes `.fwimage` (`SHA-256 574c85de...5c28`) in `settle`, draws an ephemeral
      X25519 key pair at boot (`Platform.random 32`, `Tls.X25519.publicKey`), serves `'k'`
      (`UNIMLKEY1`, 202 B) and `'e'` (HPKE-sealed prompt & answer using silo-os's RFC 9180
      `Tls.Hpke`, zero new C code, `mini-print` `secret.c` linked via `lakefile.lean`), and
      upgrades `'a'` to `UNIMLANS2` (carrying mode, challenge, weights, tokenizer, GSP firmware,
      GPU chain, and GPU measurement hashes).
    - `scripts/send-firmware` (`UNIML_SEAL=1`) fetches `'k'`, runs `scripts/check-answer --key`
      (requiring `mode = 1` unless `UNIML_ALLOW_ORDINARY=1`) before sending any prompt, seals the
      question (`info = "uniml sealed question v1"`), and verifies + decrypts `sealed-answer:`
      (`info = "uniml sealed answer v1"`, `aad = challenge`).
    - `scripts/check-answer` verifies `UNIMLKEY1`, `UNIMLANS2` (cleartext and sealed), legacy
      `UNIMLANS1`, `--require-cc`, `--firmware-gsp`, `--gpu-rim`, NVIDIA's pinned P-384 chain
      (`L1 -> L2 -> L3 -> IK -> AK` with CA constraints and issuer/subject matching), and the AK
      P-384 ECDSA measurement signature over strict SPDM 1.1 / DMTF framing.
  - Confidential-mode proof run 78 (`cc-prove-try.sh 78 240`, zero runtime firmware asserts):
    - `'k'` quote (5,243 B) and `'e'` quote (5,243 B) both verified up to Intel's SGX Root CA for
      a non-debug trust domain (`check-quote.mjs`); `RTMR1` matched `BOOTX64.EFI` Authenticode
      SHA-384 (`79b1ff3a...b9c`) replay.
    - Real H100 certificate chain (1,542 B, 2 card certs) verified up to `NVIDIA Device Identity CA`;
      64-block SPDM P-384 measurement signature (27 non-zero blocks, SHA-384 `accc682b1d29f70c...`)
      verified; weights, tokenizer, and GSP `.fwimage` (`574c85de...5c28`) hashes all matched.
    - Raw `cc-prove-78.ans.txt` verified to carry zero plaintext prompt/answer/statement; opened
      under `--reply-key` to a sensible three-sentence Rayleigh-scattering answer (23 tokens in,
      60 out; cold first prompt 375 ms, 59 more in 237 ms).
    - Tampering real H100 `gpu-chain`, `gpu-signed`, `gpu-signature`, or passing a wrong
      `--reply-key` all failed verification as expected.
  - Ordinary-mode proof and regression (2026-12-03, same machine):
    - `bash /data/gpu-trial/prove-try.sh 79`: `UNIMLANS2` (`mode = 0`), TDX quote + `RTMR1` +
      weights/tokens/GSP `.fwimage` hashes all held; `--require-cc`, tampered question, and
      tampered challenge all failed.
    - `bash /data/gpu-trial/rebuild-try.sh 80`: **128 of 128 PyTorch fp32 ids** (66 of 128 bf16)
      at 179 prompt / **382 generated tokens a second** (`copyTrial` 29 / 22 us).
    - `lake build`, `lake exe model-check` (v1, v2, key, and HPKE cross-checked against Python),
      `lake exe crypto-check`, and `python3 /data/gpu-trial/test-seal-python.py` (all 221 OpenSSL
      HPKE vectors + synthetic chain/measurement/RIM + mock TCP server e2e) all passed.
  - Not run: verifying the 64 H100 measurement blocks against a published NVIDIA RIM file
    (`--gpu-rim` tested against synthetic records only); certificate OCSP/CRL revocation or
    validity-date checks; MRTD worked out from `OVMF.fd`; two sealed answers on one start; a
    long context past position 255 in confidential mode.
- **Qwen3-0.6B runs end-to-end in confidential mode from the unikernel, past 333 tokens a second.**
  2026-12-03, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321), two consecutive starts: `bash /data/gpu-trial/cc-qwen-try.sh 75 240 "Explain in three sentences why the sky is blue."`
  and `bash /data/gpu-trial/cc-qwen-try.sh 76 120 "Explain in three sentences why the sky is blue."`
  (`CC mode is off` verified afterwards on both).
  - What changed (`Uniml/Gpu/Copy.lean`, `Uniml/Gpu/Channel.lean`, `Uniml/Gpu/Rm.lean`,
    `Uniml/Gpu/Compute.lean`, `Uniml/Gpu/Runner.lean`, `Uniml/Model/Qwen.lean`, `GpuBoot.lean`):
    - `carry` (`0x20800afa`) now marks card-memory surfaces uncached (`cpuCacheAttrib = 1`),
      matching NVIDIA's driver and avoiding stale firmware D-cache hits (`0x25` errors); `cardPut`
      no longer needs 128-byte splitting on previously touched pages.
    - Both the compute and copy channels place their method pages (`mthdbufMem`) in protected card
      memory in confidential mode.
    - `Copier.send` deciphers buffers from shared staging memory straight into protected card
      memory (`0xc8b5` `SET_SECURE_COPY_MODE = 1`, `Lce00_h2d_user` with mask 0), confirmed by a
      32-byte enciphered sentinel. Qwen's 1,192,431,616-byte weights stream in via 2 MiB chunks
      and are read back encrypted via `Copier.bring` and hashed again.
    - `Qwen.fresh` zeroes its 2 MiB small-array page, bakes static command lists (`body`, `all`,
      per-position `0x005c` writes, per-slot `Programs.copy` token-save jobs) into card memory
      once, flushes global-only caches (`0x0010`) between inner jobs while keeping `0x1010` on job
      0, and buckets `att_scores` resizes to multiples of 256 positions (64 groups). Prompts run in
      one `Channel.runMany` submission; generation batches up to 64 tokens (`through = true`) or 16
      tokens (`through = false`) with one `Copier.bring` per batch.
  - Confidential-mode numbers (runs 75 and 76, zero firmware asserts):
    - `copyTrial`: 16,384 bytes enciphered in and out twice in 3,761 / 3,634 us (run 75) and
      3,641 / 3,624 us (run 76). `programTrial`: all three shaders 4,096/4,096 right in 9.6 to
      10.0 ms.
    - Weights (1,192,431,616 B, SHA-256 `dd0a6884...a60e`): arrived and decrypted into protected
      card memory in 20,031 ms (56 MiB/s, run 75) and 22,251 ms (51 MiB/s, run 76); read back
      encrypted and hashed in 9,344 ms and 10,283 ms: the same both times.
    - Model set up in 29 ms (run 75) and 34 ms (run 76).
    - Reference prompt (23 ids in, 128 out): **128 of 128 PyTorch fp32 ids** (66 of 128 bf16) on
      both starts; 127 generated tokens in 321 ms (**395 tokens a second**, run 75) and 359 ms
      (**353 tokens a second**, run 76); cold first prompt 365 ms / 367 ms.
    - Text prompt ("Explain in three sentences why the sky is blue.", second prompt on the same
      start, `batch = 16`): sensible three-sentence Rayleigh-scattering answer; 23 prompt tokens in
      50 ms (**460 tokens a second**, run 75) and 49 ms (**469 tokens a second**, run 76); 59
      generated tokens in 148 ms (**398 tokens a second**, both runs).
  - Ordinary-mode regression (`bash /data/gpu-trial/rebuild-try.sh 74` and `77`, 2026-12-03, same
    machine): 128 of 128 PyTorch fp32 ids (66 of 128 bf16) on both starts; 179 prompt / **403
    generated tokens a second** (run 74) and 179 prompt / **335 generated tokens a second** (run
    77, copy channel 13 ms, `copyTrial` 42 / 34 us, model set up in 107 ms). `lake build`, `lake
    exe crypto-check`, and `lake exe model-check` passed.
  - Not run: long contexts past position 255 in confidential mode (triggering the `att_scores`
    bucket resize); `askProved` (`'a'`) or sealed prompts/answers (`'k'`/`'e'`) in confidential
    mode; folding the card's measurements and certificate chain into the quote; key rotation or
    counter rollover; tampering with ciphertext/tags in transit.
- **Results come out of confidential mode by the card's enciphering copy engine, with no wait.**
  2026-12-03, `gpu-boot` in a trust domain on this machine (Intel TDX host, NVIDIA H100 NVL
  10de:2321), `bash /data/gpu-trial/cc-build-run.sh 71 150` (`CC mode is off` verified afterwards).
  - Setup (`Uniml/Gpu/Copy.lean`, `Uniml/Gpu/Channel.lean`): before making an enciphering copy
    channel on the third copy engine (`0xb`, run list 1, class `0xc8b5`), control `0x20802a0d`
    sets the physical-to-logical copy-engine mapping for confidential mode so the firmware prepares
    the engines' key slots (without it, channel allocation fails with status `0x40` and five
    firmware asserts). Control `0x20800ae2` derives the engine's keys and returns the 12-byte
    nonce masks; the channel is allocated with the confidential flag, starting nonce blocks and a
    shared page for notes (`errorNotifierMem`). What the card enciphers opens under `Lce00_d2h_user`
    with mask index 1 and a pre-incremented 32-bit counter.
  - Numbers (run 71, clean run with zero firmware asserts, `started in 2934 ms`, starting state
    154 ms, compute channel 73 ms): copy channel made in 35 ms; `copyTrial` brought 16,384 bytes
    out of card memory, enciphered and opened here, twice, in 9,362 and 3,586 microseconds;
    `programTrial` ran all three compiled programs over 4,096 numbers with the copy engine waiting
    for the compute channel's semaphore mark and bringing the results out enciphered (no 300 ms
    wait, no firmware read of results) — all 4,096 numbers right in each, in 9,482, 14,058 and
    14,244 microseconds from launch to the numbers opened here.
  - Ordinary-mode regression (`bash /data/gpu-trial/rebuild-try.sh 72`, 2026-12-03, same machine):
    copy channel made in 8 ms; `copyTrial` 16,384 bytes twice in 36 and 29 microseconds; all three
    compiled programs all 4,096 right (84, 69 and 64 microseconds) and identical to what the copy
    engine brought out; Qwen3-0.6B weights 1,192,431,616 bytes (SHA-256 `dd0a6884...a60e`) in
    17,609 ms and read back the same in 4,132 ms; 23 tokens in and first out in 130 ms (176
    tokens a second), 127 more in 301 ms (421 tokens a second), 128 of 128 PyTorch fp32 ids and
    66 of 128 bf16 ids. `lake build`, `lake exe crypto-check`, and `lake exe model-check` passed.
  - Not run: copy-engine decryption into card memory (host-to-card); Qwen in confidential mode;
    moving `mthdbufMem` into card memory; key rotation or counter rollover; tearing down or
    faulting an enciphering copy channel; tampering with ciphertext or tag in transit.
- **Compiled programs run on the card in confidential mode, from the unikernel, and answer right.**
  2026-12-03, `gpu-boot` in a trust domain, card in confidential mode, after the start, the key
  exchange and the measurements below. The same trial as in ordinary mode: a channel with page
  tables of our own, a list of commands that does nothing, the compute engine writing 16 bytes
  we sent, and the three compiled programs over 4,096 numbers, every number checked. All right,
  one run of the finished code (thirteen starts on the way to it). The engine's starting state
  took 153 ms, the channel 72 ms.
  - How. The channel is an ordinary compute channel, made as in ordinary mode, without the flag
    NVIDIA's source has for channels that carry enciphered work. What differs is where things
    live: the ring, the put pointer, the command lists, the programs, the job descriptions, the
    numbers and the results are all in card memory, none in memory shared with the host. They get
    there by the firmware's request for moving bytes, enciphered on the way. The doorbell is
    still a register write the host sees. NVIDIA's published source does not show a compute
    launch in this mode; this is what the card took.
  - Three things about the firmware's request for moving bytes (control `0x20800afa`, firmware
    570.144) that the source does not say, each seen on the card more than once:
    1. A read leaves what it read enciphered in card memory. Set 4,096 bytes to `5a`, read 32,
       read the same 32 again: the second read gives the bytes that crossed the first time.
       Five runs, the same each time.
    2. A large write to a page that bytes have crossed to or from before is refused (status
       `0x25`), the firmware sends a "recovery" event, and it answers nothing after. Seen in
       six runs, with 4,096 bytes and once with 2,048. Writes of up to 216 bytes to such pages were taken
       every time, some eighty of them a run. To pages nothing had crossed, 2,048, 4,096, 16,384
       and 65,536 bytes were taken. We do not know where between 216 and 2,048 the line is, nor
       why there is one.
    3. The firmware reads beneath the card's cache. Read straight after the mark that says the
       engine is idle, 32 to 192 of the 4,096 numbers a program had written were still what was
       there before (nine reads, all wrong). Read 100 ms and 200 ms later: wrong still (one
       read each). Read 250, 300, 500 and 1,000 ms later: all right (eight reads). A flush
       command in the list, the firmware's
       own request to flush (`0x20800a6d`) and the card's flush register (`0x0010f810`, which
       reads zero from our side) did not change that.
  - So our side keeps its own copy of every page it writes in this mode, sends only the bytes
    that changed, never reads back what it wrote, and waits 300 ms before reading what a program
    wrote (`Uniml/Gpu/Rm.lean`). A request to the firmware is about 1 ms. That is slow and not
    yet fit for a token at a time: results should come out by the card's copy engine enciphering
    them into shared memory, as NVIDIA's own code does (`trial/cc/README.md`, 6.7).
  - Not run: Qwen in this mode. Anything wrong on purpose. What the host can learn from the
    doorbell and the timing.
- **The card says what it runs, signed, and its memory is reached by way of the firmware.**
  2026-12-02, one run, card in confidential mode, after the start below.
  - Measurements. Once the firmware is up, a request for all the card's measurements with 32
    random bytes of ours goes to the card's side of the exchange (the firmware passes it on,
    control `0x20800ad9`). 64 measurements of 48 bytes come back, 27 of them not zero, with a
    signature by the key in the card's certificate over our request and its answer. The
    signature holds. 143 ms. Asked before the firmware was up, the same request got no answer.
    We do not know what the values ought to be: nothing here holds them against what NVIDIA
    publishes for its firmware, and they are not yet in the answer's quote.
  - Card memory. The megabyte of registers that shows card memory in ordinary mode reads
    `bad0ac00` in this mode, and a word written through it does not arrive. The firmware's own
    request for moving bytes (control `0x20800afa`) works for an address we chose at the top of
    the card's memory: 4,096 bytes set and read back, 64 bytes written and read back the same,
    hidden on the way under two more of the agreed keys. Each request took about 40 ms, nearly
    all of it our own AES in Lean over the 4 KiB slot a request and its answer take.
  So page tables, a channel's ring and a program can be put in card memory in this mode.
  The cipher was then made quick (`boot/cipher.c`, `Uniml/Crypto/Quick.lean`: the mode's two inner
  loops on the processor's AES instructions, held to the Lean mode by `crypto-check`; a megabyte
  sealed in 14 ms as an ordinary process). The same trial again, one run: about 1 ms a request,
  and the measurements in 32 ms. That 1 ms is now the firmware's and the queue's, not the cipher's.
- **The firmware comes up in confidential mode from the unikernel, in a trust domain.** 2026-12-02,
  the run after the one below. Once keys are agreed, `Uniml/Gpu/Queue.lean` hides every message to
  the firmware and opens every message from it (AES-256 in Galois/Counter Mode, a key for each
  direction made from the exchange's secret, the count of messages as the nonce). The first two
  requests go hidden, the card is told the keys are in use, the first-stage image lets go, and the
  firmware says it is up, 2 s after the exchange. Asked what it has, in a hidden request, it
  answers "NVIDIA H100 NVL". Five of its own notes arrived before that and opened. One run.
  Ordinary mode after the same change: Qwen's 128 ids still PyTorch's, 210 tokens a second.
  The register that gives the card's memory size reads zero in this mode; the firmware's own
  description names four stretches, all marked protected, and the first (95,580 MiB) is free.
- **The unikernel agrees keys with the card, in a trust domain.** 2026-12-02, card in confidential
  mode, `gpu-boot` sent the two images NVIDIA's driver uses for this mode (`scripts/cc-images` takes
  them out of the driver's published source) in place of the ordinary first two. The guest hands
  the card's first-stage image a buffer; 373 ms later the card says it waits for a key exchange;
  the exchange (SPDM 1.1, `Uniml/Gpu/Exchange.lean`) takes 708 ms:
  - the card sends two certificates (595 and 897 bytes). The first is signed by the certificate
    NVIDIA's driver has built in for this family of cards, the second by the first;
  - the card signs the exchange with the key in its second certificate, and the signature holds;
  - both sides work out the same secret (the card's check value is what our keys give);
  - the card asks for our certificate and a signature. Both are NVIDIA's driver's, private key and
    all, out of its published source (`scripts/cc-constants`). The card takes them.
  One run, right the first time it was tried whole. `trial/cc/README.md` is the map it was written
  from. `lake exe crypto-check` holds the pieces without a card: the signature we make verifies in
  Python's `cryptography`, a hidden message is the bytes that package gives, and the built-in
  certificates are signed one by the next.
  What this does not show. Which card it is: nothing in the certificates is tied to this card, and
  dates and revocation are not looked at. What the card runs: its measurements were not asked for.
  The older entries below are from before this.

- **This card and host can do it.** The reference guest started as a trust domain (same disk, same
  driver 580.196.07, the firmware Ubuntu builds for TDX), with the card in confidential mode:
  `nvidia-smi conf-compute` says "CC status: ON", "CC Environment: PRODUCTION", "DevTools Mode: OFF".
  After `conf-compute -srs 1`, CUDA runs.
- **It costs little speed with NVIDIA's own stack.** Same benchmark, one run:

  | Model | Prompt tokens a second | Generated tokens a second | Generated, against ordinary mode |
  | --- | --- | --- | --- |
  | Qwen3-0.6B | 52,600 (varied by a third) | 560 | 0.88 |
  | Qwen3-4B | 21,600 (varied by half) | 209 | 0.98 |

  So the ceiling for a private Qwen on this card is close to the ordinary one.
- **The driver must keep the card open.** With nothing holding it, the first `nvidia-smi` sets the
  card up and tears it down, and every later attempt fails ("Cannot attach gpu") until the guest is
  started again. NVIDIA's persistence daemon with `--uvm-persistence-mode` holds it. A driver of our
  own is one program that never lets go, so this suits it.
- **A trust domain refuses the card in ordinary mode, with NVIDIA's driver.** "GPU confidential
  compute capability is not enabled", and no device. That is their driver's rule, not the card's:
  the unikernel reads the card in a trust domain in either mode.
- **The open Linux driver stops at firmware start-up in this mode.** nouveau loads firmware 570.144
  and fails in `r535_gsp_init` ("gsp: init failed, -5") well under a second later. This is where a
  driver in Lean has to do something nouveau does not.
- **The unikernel's probe reads the same in this mode**: the same identity registers, the same
  windows, the shared memory holds.

- **Our own start gets one step into this mode, and we know the next.** `gpu-boot` with the card in
  confidential mode, using the second signature the firmware file carries for it
  (`.fwsignature_cc_gh100`; the open Linux driver uses the ordinary one): the card's security
  processor accepts the first-stage image, as in ordinary mode. Then nothing: the four registers the
  ordinary start watches all read zero for four seconds, and the register that gives the card's
  memory size reads zero too. NVIDIA's open kernel source (`kernel_gsp_gh100.c`, release 570.144)
  says what it does at this point: it hands the first-stage image a buffer for a key exchange (SPDM),
  waits for a register to say the card's side of that is ready, does the exchange, derives keys,
  queues its first requests encrypted, and only then does the firmware go on. We passed no buffer.
  So the next piece of confidential mode is that exchange, from Lean: P-384, AES-256-GCM, SHA-384
  and the card's certificate chain. One try, 2026-12-02.

Not done here: the card's attestation report was not fetched or checked, and nothing was measured
about what the host can see in this mode. We take NVIDIA's word for what the mode protects.

## Not run

- The card's measurements held against NVIDIA's published RIM: they are folded into the TDX quote
  and their P-384 chain and signature are verified in `scripts/check-answer`, and `--gpu-rim` is
  implemented and unit-tested, but no official NVIDIA RIM file for firmware 570.144 was compared.
- Qwen in confidential mode filling KV cache all the way from 1,745 to 8,192 positions (1,400-token
  chunked prompt + multi-turn `'o'` to position 213 ran on 0.6B in confidential mode, multi-turn `'o'`
  reached position 1,744/8,192 on Qwen3-4B in confidential mode, and a 1,500-token prompt ran on
  0.6B in ordinary mode, exercising `att_scores` bucket resizes past 255 and 1,024).
- In confidential mode: a second channel, a channel taken down, a program that faults.
- A hidden message to the firmware that is wrong on purpose (a bit changed, one sent twice), to
  see that the firmware refuses it; and what our side does when one from the firmware does not
  open, beyond stopping.
- The key exchange with anything wrong on purpose: a certificate changed, a card that answers
  late, a second exchange on one start. One good run is all there is.
- A start with anything wrong on purpose: a file with a bad signature, a card already started.
- A program that needs memory of its own (a stack, or memory a thread group shares), or reads
  anything but two arrays. The three that ran need neither.
- Qwen from the unikernel past 1,744 positions (8,192-position caches are laid out and tested up to
  1,744 tokens on Qwen3-4B in confidential mode, plus 1,500 tokens in ordinary mode / 1,400 tokens on 0.6B).
- Each stage's numbers from the unikernel against PyTorch's. Only the ids were compared. Stage by
  stage was done on Linux with the same encodings (`trial/qwen-fast/README.md`).
- A bf16 run of our own, to see whether it follows the bf16 reference past the 66th id.
- Two sealed answers with proof on one start; a host with no quoting service, or one
  that takes the request and never finishes; MRTD and RTMR0 worked out from the firmware.
- The tokenizer on texts chosen to break it. The 76 were written by hand. Unicode
  here is 16.0; the reference's regular expression library may be on another version, and a letter
  new in one of them would be cut differently.
- A channel taken down again, a second channel, or anything going wrong on a channel: a bad
  address, a bad command. We do not yet hear of faults except as the firmware's notes.
- Pages larger than 4 KiB in our tables, and more than a few megabytes mapped.
- What nouveau does after the firmware is up that is skipped here: telling the card of a page to
  flush writes through, and its interrupts. Nothing has needed them yet.
- The open stack inside a trust domain. The Qwen runs above were in an ordinary VM.
- The reference token ids against the open stack's output. The check so far is the text.
- More than two runs of the open stack's benchmark, or more than one of CUDA's (each run is
  llama-bench's three repetitions).

## Next, in order

1. Find the uniform-register instruction the card rejects, and why some matrix-unit results are
   wrong. Neither blocks the next steps.
2. Qwen from Lean in ordinary mode, made honest and quick. The answer in a quote is done (above);
   left of honest: the question and answer sealed to a key the quote vouches for, as the unikernel
   does for transactions, and MRTD worked out from the firmware. Speed is part done: fewer jobs,
   wider loads and a quick token pick took it from 195 to 215 tokens a second to 331 to 423 (above).
   Left of speed: 342 jobs cost about 0.6 ms a token before any work is done, and weights that
   are not near at hand cost more than the tables show. Then a model worth using, and a long
   context. Test: the reference ids still, and tokens a second against llama.cpp's 311 over Mesa
   and 633 with CUDA.
3. Confidential mode from Lean. Done: the start with the mode's own images, the key exchange,
   the firmware up with every message to and from it hidden, the card's measurements fetched
   and their signature checked, card memory reached by way of the firmware (`cpuCacheAttrib = 1`),
   the cipher made quick, a compute channel and compiled programs launched and right, enciphering
   copy-engine transfer both ways (`Copier.send` and `Copier.bring`), `mthdbufMem` in card memory,
   Qwen3-0.6B (353 to 398 tok/s) and Qwen3-4B (202 tok/s) running end-to-end with 128/128 PyTorch
   fp32 ids, and end-to-end HPKE-sealed Q&A (`'k'`/`'e'`/`'o'`) with 4K multi-turn KV cache, GPU
   certificate chain, 64 signed measurements, and GSP `.fwimage` hash folded into the TDX quote
   and verified in `scripts/check-answer` / `scripts/os-shell.py`.
   Next: comparing the 64 H100 measurement blocks against NVIDIA's published RIM, MRTD from OVMF,
   and Qwen3-8B.
4. Speed, against the tables above.
