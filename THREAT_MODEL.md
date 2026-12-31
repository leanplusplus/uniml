# Threat model

This file changes with the code. It says what is true of the code as it is, then what the project is
aiming at, and keeps the two apart.

## As the code is

The guest is silo-os at the commit `lakefile.lean` names, with one file of its C swapped (`boot/hw.c`)
and Lean added (`Uniml/`). Everything silo-os's own `THREAT_MODEL.md` says of the EFI target in a trust
domain holds here, with these additions.

- **A second device can be claimed.** A program may take one more PCI device from the firmware than
  silo-os allows, with six windows and an arena of shared memory of its own, up to 1 GiB. Lean still
  never gets a pointer: registers are reached by window and offset, and bytes go in and out of an arena
  only at addresses that were handed out.
- **The two arenas are not kept apart by the C.** An address that belongs to either arena is accepted
  by the copy functions whichever device the caller had in mind. Keeping a network card's memory and a
  graphics card's memory apart is the Lean driver's business.
- **A passed-through card is the host's hardware.** The firmware turns every register access into a
  call to the host. The arena is memory the host can read and change at any time. What is copied out of
  it is the host's word and nothing more.
- **One stretch of a window can be opened to the processor.** `Hw.openDirect` has the C in
  `boot/hw.c` change the firmware's page tables, which the guest runs on: the pages of that stretch
  are marked shared with the host, large pages broken up first, in at most four tables of the
  guest's own, and returns the physical base address of the opened 1 MiB BAR0 aperture (or `0` on
  failure). It reads which bit means "shared" from a page of the arena. A wrong edit here could
  map anything, so this is the most delicate C in the image; it takes an address only inside a window
  of a claimed device, and whole pages. Once `Hw.openDirect` returns that base address, `Uniml/Gpu/Rm.lean`
  reads and writes the opened 1 MiB aperture directly with Lean's inline `Init.System.Volatile`
  (`Volatile.load32`/`store32`) with no per-word C shim. `gpu-boot` opens one megabyte, the card's
  view of its own memory. What is read there is the host's word like every other register, only sooner.
- **Hot data-plane MMIO and DMA descriptor rings run directly in Lean via `Init.System.Volatile`,
  `Init.Data.MutByteSlice`, and linear `@* DmaBuf`.** `Kernel/Hw.lean` inlines `Volatile.load16`,
  `Volatile.store16` + `Volatile.fence`, `Volatile.load32`, `Volatile.store32`, and
  `Volatile.cpuPause` directly (retiring the C `silo_hw_load16`/`store16`/`load32`/`store32`/
  `read_direct`/`write_direct`/`pause` shims from `boot/hw.c`, `boot/efi/hw.c`, `rt/bare/hw.c`,
  and `Mini/Shims.lean`), while keeping UEFI `PciIo` setup, DMA arena allocation, and TDX `%cr3`
  page-table editing in C. `Kernel/Net/{VirtioNet,Gvnic}.lean`, `Kernel/Virtq.lean`,
  `Kernel/Virtio.lean`, and `Uniml/VirtioBlk.lean` access DMA descriptor rings directly via
  `MutByteSlice` and track owned TX/RX buffer physical addresses via linear `@* DmaBuf` handles,
  eliminating descriptor scratch `ByteArray` bounce copies while preserving the same shared-DMA
  trust boundary (the host can still read or modify any byte in shared DMA memory at any time).
- **The card's tables and a channel's memory are in card memory, which the guest cannot check.** The
  driver writes page tables and reads them back through the card. A host that answers falsely can
  make the card map what it likes for the card's own work. In ordinary mode that gives it nothing it
  did not have: it can read and change everything the card touches anyway.
- **Nothing sent to a card in its ordinary mode is private.** That will be so for prompts, weights and
  answers alike once a model runs. The quote still says which program ran. It says nothing about who
  else saw the data.
- **Weights are not in the image. Their hash is.** Whoever can reach the port can send weights,
  once (32-bit `'w'` or 64-bit `'W'` for models over 4 GiB). The guest does not trust the sender:
  it hashes the bytes as they arrive, and the model runs only if `(bytes, hash)` matches a known
  configuration in `Uniml/Model/Qwen.lean` (Qwen3-0.6B or Qwen3-4B), and the tokenizer's file
  likewise (`tokensHash`). So the image's measurement says which weights and which vocabulary can
  run. The check that reads them back from card memory shows the way there loses nothing. It does
  not show the card keeps them: card memory is the card's.
- **An answer can be asked for with proof, and sealed to a key the quote vouches for.**
  At boot `gpu-boot` draws an ephemeral 32-byte X25519 secret key from `Platform.random` (kept in
  guest memory, never passed through `Nat` or `Int`). Asking for the key with a 32-byte challenge
  (`'k'`) returns a 202-byte `UNIMLKEY1` statement (the public key, card mode `0` or `1`, and
  SHA-256 hashes of weights, tokenizer, GSP `.fwimage`, GPU SPDM certificate chain, and GPU signed
  measurement transcript), raw GPU evidence lines in confidential mode, and a TDX report and quote
  (`Uniml/Proof.lean`, `Kernel/Quote.lean` in silo-os).
  A question asked for proof in the clear (`'a'`) or sealed (`'e'`, `'o'`) produces a `UNIMLANS2`
  statement carrying `mode`, the 32-byte challenge, all five hashes, the tokens in and out, and
  the text, with `REPORTDATA = SHA-256(asked) ++ SHA-256(statement)`.
  For `'e'` and `'o'`, requests and replies are sealed with silo-os's RFC 9180 HPKE Base (`Tls.Hpke`:
  X25519, HKDF-SHA-256, ChaCha20-Poly1305; zero new C code, using silo-os's `mini-print`
  constant-time `secret.c` for hosted executables and bare-metal EFI alike). The question travels
  sealed to the guest's attested X25519 key (`info = "uniml sealed question v1"`, empty AAD)
  carrying the 32-byte challenge and a fresh client reply X25519 public key; the answer
  (`pace || statementV2`) travels back sealed to that reply key (`info = "uniml sealed answer v1"`,
  `aad = challenge`), so no prompt, token IDs, answer text, pace, or cleartext statement crosses
  the wire. Because the 32-byte secret challenge is embedded inside `statementV2`,
  `REPORTDATA[32..64]` is hiding even for low-entropy answers.
  For `'o'` (multi-turn sealed OS session, `u32 maxNew || u8 flags || utf8 cmd`), bit 0 of
  `flags` resets the KV cache to position 0 (`osStarted`); bits `2:1` select `osMode` (`0` = Ubuntu
  bash shell, `1` = self-contained HTML5 GUI app, `2` = neural OS kernel, `3` = custom prompt split
  on the first `0x00` byte into system and user prompts). Without bit 0, the session appends to
  the existing KV cache (`osNeedsToken` + turn boundary) up to the 8,192-position limit, rewinding
  speculative batch positions past a stop token in `Qwen.generateMore`. `went` in `statementV2`
  records the tokens fed on that turn, and `pace` starts with `pos=<used>/<most>; `.
  The browser desktop (`docs/os.html`, `docs/os.js`, `docs/os-apps.js`) isolates all generated and
  flagship HTML5 apps inside `<iframe sandbox="allow-scripts" referrerpolicy="no-referrer">` (opaque origin,
  no `allow-same-origin`, `SANDBOX_CSP = "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data: blob:; media-src data: blob:;"`).
  Apps have no access to parent HPKE keys, quotes, or DOM, and receive a scoped `localStorage`/`sessionStorage`
  shim plus a `bridgeToken`-checked `window.unimlOS` `postMessage` bridge (`ask`, `openApp`, `kvGet`/`kvSet`, `fs.{list,read,write,rm}`).
  Untrusted generated apps must pass an inline user capability prompt before `fs` or `openApp` syscalls run;
  paths are normalized under `/home/user` (`normalizeVfsPath`, rejecting `..`, NUL bytes, and >256 KiB writes),
  and the workspace VFS stays strictly in the user's browser storage (never exposed to `scripts/os-server.py`).
  `scripts/send-firmware` with `UNIML_SEAL=1` fetches `'k'` and runs `scripts/check-answer --key`
  (requiring `mode = 1` by default) before sealing and sending the prompt. `scripts/check-answer`
  is Python and not in the image; it trusts the quote verifier it is pointed at, verifies `RTMR1`
  from the EFI image, verifies NVIDIA's pinned `L1 -> L2 -> L3 -> IK -> AK` P-384 certificate
  chain (CA `BasicConstraints` and issuer/subject chaining) and AK P-384 ECDSA measurement
  signature in confidential mode, and takes `MRTD` and `RTMR0` as it finds them. In ordinary mode
  (`mode = 0`) the card vouches for nothing and `--require-cc` fails. The quote is the host's to
  make or withhold; a host that withholds it leaves the report, which only this machine can check.
  Reports are made only of keys and answers the guest produced.
- **The tokenizer's vocabulary is a file, like the weights.** Text is cut by Lean in the image, with
  Unicode tables that `scripts/unicode-classes` wrote. Which bytes join into which id comes from a
  file made by `scripts/pack-tokenizer`, to be hashed on arrival as the weights are. A wrong file
  gives wrong ids, not a wrong program: every number read from it is checked against its size. Text
  from a user is tokenized with `plainIds`, which never yields the model's control words, however the
  text is written.
- **The key exchange with the card says less than it seems to.** In confidential mode `gpu-boot`
  agrees keys with the card (`Uniml/Gpu/Exchange.lean`). What is checked: the card's certificates
  are signed, one by the next, from a certificate of NVIDIA's that is in the image
  (`SpdmConstants.third`, taken from NVIDIA's driver source), and the key in the last one signed
  this exchange. So the other end holds a key NVIDIA certified for a card of this family. Not
  checked: which card (nothing ties a certificate to the card in this machine), dates, revocation,
  and what the card is running, since its measurements are not asked for. A card of the same
  family in somebody else's hands, or a key taken out of one, would pass. This is what NVIDIA's own
  driver checks at this point and no more; the measurements are the next thing to add.
  The certificates are read by the unikernel's X.509 reader before anything vouches for them: they
  are the host's bytes as much as the card's until the signature holds.
  Our side proves nothing. The card asks for a certificate and an RSA signature, and both come
  from a key pair whose private half NVIDIA publishes in its driver source. It is in the image
  (`SpdmConstants.privateExponent`) and is no secret. `Uniml/Crypto/Pss.lean` signs with it on
  `Nat`s, in time that depends on the key, which is right only because the key is public; that
  code must never be given a secret key.
  The secret number of our half of the exchange is 48 bytes of the processor's randomness
  (`Platform.random`), taken as they come.
- **The card's measurements and certificate chain are folded into the quote, and checked up to
  NVIDIA's root.** In confidential mode `Start.start` fails if fetching or verifying the card's
  measurements (`0x20800ad9`, `Exchange.measurements`) fails. The raw SPDM certificate chain and
  signed 64-block measurement transcript are kept in `Running.cardProof`, hashed into `UNIMLKEY1`
  and `UNIMLANS2` statements covered by the TDX quote, and returned alongside the quote.
  `scripts/check-answer` verifies the full P-384 chain (`NVIDIA Device Identity CA` L1 -> L2 -> L3
  -> IK -> AK, with CA constraints and issuer/subject matching) and the AK P-384 ECDSA signature
  over `SHA-384(gpu-signed)` and parses all 64 DMTF measurement blocks. Still not checked by
  default: OCSP/CRL revocation, certificate validity dates, board-level serial binding, and
  comparing the 64 measurement digests against NVIDIA's published RIM unless `--gpu-rim` is
  supplied.
- **Card memory in confidential mode goes through the firmware and the enciphering copy engine.**
  The guest cannot read or write card memory directly there. Small writes (page tables, job
  descriptions, baked command lists, ring entries, put pointers) ask the firmware (`0x20800afa`,
  with card-memory surfaces marked uncached), and the bytes cross shared memory under keys from the
  exchange, so the host sees their length and timing and not their contents; the firmware is
  trusted with all of it. Bulk data (model weights) and program/token results move on a separate
  enciphering copy-engine channel (`Uniml/Gpu/Copy.lean`): the firmware sets up the copy engines'
  mapping and key slots (`0x20802a0d`) and returns nonce masks (`0x20800ae2`). Weights are
  enciphered in private guest memory under `Lce00_h2d_user` (mask 0) and deciphered by the copy
  engine straight into protected card memory in 2 MiB chunks, with a 32-byte enciphered sentinel
  confirming each chunk; readback verification and token results come out under `Lce00_d2h_user`
  (mask 1), behind the compute channel's semaphore mark. Both channels' method pages (`mthdbufMem`)
  now live in protected card memory in confidential mode; only the copy channel's error/key-rotation
  notifier page (`errorNotifierMem`, which the firmware expects in system memory) remains in shared
  memory. The host still sees ciphertext, tags, lengths, timing, and doorbells.
- **Messages to the firmware, card data, and sealed prompts/answers are hidden in confidential
  mode.** After the SPDM exchange every GSP queue message either way is under AES-256-GCM with
  keys only the guest and the card have; weights, activations, command lists, and picked tokens
  stay in protected card memory or cross shared memory encrypted under copy-engine AES-256-GCM
  keys; and prompts, OS commands, and answers using `'k'`/`'e'`/`'o'` cross TCP inside RFC 9180 HPKE
  envelopes bound to the TDX quote and GPU attestation evidence (browser relay `scripts/os-server.py`
  forwards only `'k'`, `'e'`, `'o'` frames and rejects cleartext endpoints). Cleartext endpoints
  (`'i'`, `'p'`, `'a'`) remain available in `gpu-boot` for testing and do not hide prompts or
  answers on the network.
- **The cipher's inner loops are C on the processor's instructions.** AES-256 in Galois/Counter
  Mode in Lean alone takes about 50 microseconds a block, which made each request to the firmware
  in confidential mode cost 40 ms. `boot/cipher.c` does the two inner loops with the processor's
  AES and carry-less multiply instructions: about 250 times quicker. It is 120 lines of C that
  handle key material and bytes from outside the guest, which the rules otherwise keep out of C.
  The case for it: it only does arithmetic on them, block after block, with no branch or address
  that depends on a byte; everything that decides anything is still in Lean; the Lean mode is kept
  and `crypto-check` compares the two over every length from 0 to 70 bytes and one of 5,000; and
  the card itself opens what the quick one seals. What is trusted that was not: that file, the C
  compiler's handling of it, and the processor's AES instructions. Where a processor lacks the
  instructions the Lean mode is used.
- **Cryptography for the card's key exchange is written here.** It is in the `gpu-boot` image now.
  `Uniml/Crypto/`: AES-256 in Galois/Counter Mode, HMAC and HKDF over SHA-384, and the exchange on
  P-384. They are here because the card's firmware speaks nothing else and nobody else's library may
  go in the image. They are held to published examples and to an independent implementation
  (`crypto-check`), which shows they compute the right thing on those inputs and nothing more. They
  are written so that no secret decides a branch or a memory address: AES works its S-box out
  instead of looking it up, the tag's multiplication and the curve's ladder choose under masks, the
  secret number is never a `Nat`. Nothing checks that property; the unikernel has a checker for its
  small language (`Mini/Constant.lean`) that this code is not written in. What Lean's compiler and
  the C compiler make of it is not examined either.
- **The unikernel's own cryptography is built from its source in place.** SHA-384, signature
  checking and certificate reading are silo-os's `evm/Tls`, compiled by this repository's
  `lakefile.lean` from the checkout Lake makes, at the pinned commit. No copy is kept, so there is
  nothing to drift; the cost is that this repository's build reaches into another package's
  directory.
- **The SHA-256 is the unikernel's too**, built in place the same way; `Uniml/Sha256.lean` only
  gives it this project's name. It was a copy before the in-place build existed.
- **What a job runs and over what is kept in card memory.** The programs, each job's description
  and its list of arrays are written into card memory once and used for every token after. The guest
  does not read them back before each use. They are the card's to keep, as the weights are: a card or
  a host that changed them would change the answer, and in the card's ordinary mode nothing here
  would notice.
- **Programs for the card are in the image but are not Lean.** `Uniml/Gpu/Programs.lean` holds
  them as numbers, so the measurement covers them and a quote names exactly which ran. What the
  numbers mean is not checked by anything here: they are what Mesa's compiler made of the source
  printed beside them, on a build machine, and whoever relies on a quote trusts that compiler and
  that build, or compiles the source again and compares. The source is small enough to read.
- **The card's firmware is NVIDIA's, closed, and not in the image.** `gpu-boot` is sent three files
  over TCP by whoever can reach its port, and hands them to the card. It checks their shape and
  one checksum guarding against a damaged file, and computes SHA-256 of the settled `.fwimage`
  section to fold into `UNIMLKEY1` and `UNIMLANS2` statements (checked via `--firmware-gsp`). It
  is the card's own security processor that checks NVIDIA's signature on the first image, and that
  one which checks the rest; in confidential mode the card's signed SPDM measurements attest what
  it actually booted. The firmware runs on the card, not in the guest, and what it writes into the
  shared queues is read as untrusted bytes, lengths checked.
- **Anyone who can reach the port can ask the model anything, and can use it up.** There is no
  check of who is asking, no limit on how much, and one question is answered at a time. A question
  or OS session can use at most the 8,192 positions the caches hold (a multi-turn `'o'` session keeps
  prior turns in the KV cache until `flags & 1` or a non-`'o'` request resets `position := 0`).
- **Anyone who can reach the port can start the card, set up a channel and send weights, once each.** There is no check of who is asking.
  This is a trial program. It is never in an image that serves anything.
- **The guest tells the firmware where the card is.** The addresses of the card's windows and its
  place on the bus go to the firmware as the guest's firmware (TDVF) reported them. They are
  numbers from the host's side and are passed on as such.

## What the project is aiming at

A user seals a prompt to the guest's key and gets a sealed answer and a quote.

Trusted, if this is reached:

- Intel's processor and its TDX module, as for any trust domain.
- The guest image: silo-os, the code here, and the programs that run on the card.
- NVIDIA's card and its firmware, which is closed and about 52 MB compressed. The guest would check
  the card's own attestation and encrypt everything it sends, so the trust rests on NVIDIA's keys and
  on that firmware doing what NVIDIA says.

Not trusted: the host machine, its operating system, its hypervisor and whoever runs them.

Two things in that list are weaker than the rest of silo-os and we say so plainly.

- **The card's programs are not Lean.** They are compiled on a build machine by a compiler we did not
  write and carried in the image as bytes. The image measurement covers the bytes. It does not cover
  what the compiler did to produce them.
- **Work runs in confidential mode with a driver of our own, by a way NVIDIA does not document.**
  Small compiled programs, Qwen3-0.6B, and Qwen3-4B have run there and answered right (`TODO.md`). The compute
  channel is an ordinary compute channel with its ring, put pointer, method page (`mthdbufMem`),
  baked command lists, programs, job descriptions, weights, caches, and results all in protected
  card memory, written via the firmware (`0x20800afa`) or copy-engine decrypt (`Uniml/Gpu/Copy.lean`),
  and results brought out via copy-engine encrypt. NVIDIA's published source shows no compute launch
  in this mode, so nothing says this is the way it is meant to be done, or that a later firmware
  will take it. What the host still sees: every doorbell, so when and how often work is sent;
  the size and timing of every request to the firmware and copy engine; ciphertext and tags crossing
  shared memory; the copy channel's `errorNotifierMem` page in shared memory; and the card's
  registers, which it can read and write as before. What nobody has checked: that the card in this
  mode keeps the host out of card memory. We saw only that the register window reads `bad0ac00`.
  For the rest we have NVIDIA's word. With `'k'`/`'e'`/`'o'` in confidential mode, prompts and answers
  are HPKE-sealed end-to-end and both the guest's TDX quote and the card's NVIDIA-chained
  measurement attestation are bound together and verified, subject to the remaining unchecked
  items noted above (cert revocation/dates, default RIM comparison, MRTD from OVMF, and wire
  length/timing side channels).
- **In confidential mode a read of card memory changes it.** The firmware leaves what it read
  enciphered. Our side is written around that (`Uniml/Gpu/Rm.lean`): it never reads what it
  wrote. A mistake there does not leak anything, but it would silently hand a program wrong
  numbers. The trial's programs check every number; the model's check is the reference ids.

## Not addressed

Side channels on the card, timing of answers, and the length of prompts and answers on the wire.
