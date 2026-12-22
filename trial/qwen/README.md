# Qwen3-0.6B as eleven compute shaders

A whole greedy decode of Qwen3-0.6B, written as eleven small Vulkan compute shaders and a C program
that launches them. It is here to prove the shaders right on Linux, and to get their compiled
encodings out of Mesa's compiler, before the unikernel launches them itself.

The shaders are written for a launcher that knows very little. Every shader takes storage buffers
and nothing else. Every launch is a row of thread groups. No shader needs memory of its own. The
program that drives them does no floating point: it binds buffers, counts groups, writes the
position, and reads one whole number back for each token. The next token is picked on the card.

The numbers below are from ordinary Linux guests. The same encodings have since been launched from
the unikernel in a trust domain, and gave the same 128 ids (`TODO.md` at the top of the repository).

## Results

All on 2026-12-02, in the trial's Linux VMs, with the reference prompt of 23 tokens and 128 new
tokens (`run.sh`). The same shaders and the same program on both drivers.

| | Software driver (lavapipe, 8 processor threads) | H100 over Mesa's NVK |
| --- | --- | --- |
| First ids equal to PyTorch's in 32-bit floats | 128 of 128 | 128 of 128 |
| First ids equal to `new_ids` in `trial/ref-0.6B.json` | 66 of 128 | 66 of 128 |
| Generated tokens a second, three runs | 9.0, 8.6, 8.6 | 168.1, 159.2, 163.9 |

The reference ids were made in bf16 and ours in 32-bit floats. PyTorch itself, run in 32-bit floats
on the processor, also leaves the bf16 list after 66 ids (`ref-dump.py` says so), and our ids are
its ids for all 128. So the 67th id differs between bf16 and 32-bit arithmetic, not between
PyTorch and the shaders. We did not make a bf16 run of our own.

NVK was run with `NAK_DEBUG=nougpr`, on Mesa at `c9fd312` with `trial/mesa-hopper.patch`. The
kernel log showed no fault from the card in any run. lavapipe says the largest storage buffer it
takes is 128 MB. The weights are one buffer of 1.19 GB and it ran all the same.

Largest difference from PyTorch at each stage, over the prompt's 23 positions and all layers. In
the first pair of columns every launch was fed PyTorch's values, so the difference is that
shader's own. In the second pair the run was left alone, so differences add up along it.

| Stage (launch that wrote it) | Largest value | Own, lavapipe | Own, H100 | Added up, lavapipe | Added up, H100 |
| --- | --- | --- | --- | --- | --- |
| embedding (embed) | 0.112 | 0 | 0 | 0 | 0 |
| first norm (rmsnorm) | 326 | 4.6e-05 | 3.1e-05 | 3.7e-04 | 4.0e-04 |
| q, k, v (matvec, sum_parts) | 133 | 1.3e-04 | 1.3e-04 | 2.4e-04 | 2.6e-04 |
| q and the two caches (qk_rope) | 518 | 6.1e-05 | 9.2e-05 | 3.7e-04 | 3.1e-04 |
| scores (att_scores) | 47.2 | 1.7e-05 | 1.7e-05 | 8.0e-05 | 6.5e-05 |
| attention output (att_mix) | 37.3 | 5.7e-06 | 7.6e-06 | 1.5e-04 | 2.0e-04 |
| x after attention (matvec, sum_parts) | 8160 | 3.1e-05 | 3.1e-05 | 4.9e-04 | 1.5e-03 |
| second norm (rmsnorm) | 487 | 3.1e-05 | 6.1e-05 | 1.1e-04 | 2.2e-04 |
| MLP middle (matvec, silu_mul) | 4210 | 9.8e-04 | 9.8e-04 | 1.3e-03 | 1.7e-03 |
| x after the MLP (matvec, sum_parts) | 8160 | 9.8e-04 | 9.8e-04 | 9.8e-04 | 3.4e-03 |
| final norm (rmsnorm) | 79 | 1.1e-05 | 1.5e-05 | 1.2e-04 | 1.4e-04 |
| logits (matvec, sum_parts) | 36.5 | 3.8e-05 | 3.8e-05 | 6.5e-05 | 7.1e-05 |
| largest of each 256 (argmax1) | | 0 wrong | 0 wrong | 0 wrong | 0 wrong |
| token (argmax2) | | 0 wrong | 0 wrong | 0 wrong | 0 wrong |

Every difference is a few parts in ten million of the largest value at its stage, which is what
32-bit sums in a different order give. The partial sums that matvec and sumsq write were compared
with the same sums done on the processor in C from the same inputs. On lavapipe all of them are
equal bit for bit. On the card matvec's differ by at most 1.9e-06 where the largest is 19.5, and
sumsq's by 8 where the largest is 6.65e+07: the card fuses a multiply and an add into one
rounding. On the card only every 4099th of matvec's partial sums was compared, because reading its
memory back is slow.

What one launch costs on the H100, from 200 of the same launch in one submission, at position 149:

| Launch | Microseconds |
| --- | --- |
| embed | 3.8 |
| sumsq | 4.2 |
| rmsnorm | 5.8 |
| matvec for q, k, v | 9.7 |
| sum_parts into `QKV` | 9.2 |
| qk_rope | 7.6 |
| att_scores | 15.6 |
| att_mix | 23.7 |
| matvec for `o_proj` | 9.2 |
| sum_parts added to `X` | 9.2 |
| matvec for `gate_proj` and `up_proj` | 12.0 |
| silu_mul | 14.8 |
| matvec for `down_proj` | 11.6 |
| matvec for the logits | 170.1 |
| sum_parts into `LOGITS` | 11.2 |
| argmax1 | 48.5 |
| argmax2 | 69.4 |

A layer is about 150 microseconds at that position and a token about 4.6 ms. A token measured
6.0 ms, so about a quarter of the time is Vulkan's and the submission's, not the shaders'. A launch
that does almost nothing costs about 4 microseconds, and there are 427 launches a token.

Known limits:

- att_mix goes over the positions one after another in each thread. It took 23.7 microseconds at
  position 149 and will take in proportion more further on, 28 times a token. A long context
  needs it split among threads the way matvec is.
- argmax1 and argmax2 are also one thread going along a list. They cost 0.12 ms a token together.
- The reference prompt is the only one run. The longest context run is 150 positions.
- From the unikernel only the ids were compared, not each stage.

## Files

| File | What |
| --- | --- |
| `*.comp` | The eleven shaders |
| `qwen-vk.c` | The Vulkan program that runs them: greedy decoding with a key and value cache |
| `run.sh` | Inside the VM: compiles everything, runs the reference prompt, counts matching ids |
| `flatten.py` | Makes the flat weights file from the Hugging Face safetensors file |
| `layout.txt` | What `flatten.py` printed: every tensor's name, shape, byte offset and byte length |
| `ref-dump.py` | PyTorch in 32-bit floats: every stage's values for the reference prompt |
| `tok-ref.py` | Token ids from the Hugging Face tokenizer for 76 test strings |
| `nak-words.sh` | Inside the VM, with the card: gets each shader's encoding out of Mesa's compiler |
| `nak-words.txt` | What it printed |

Large files are not in the repository. On the trial host they are in `/data/gpu-trial/qwen/`:
the flat weights `qwen3-0.6b.bf16`, the tokenizer's files, `tok-ref.json`, `ref-dump.bin` and
`ref-dump.json`.

## The model

From the model's `config.json`, and checked by `flatten.py` and `ref-dump.py` against the tensors:
28 layers, hidden size 1024, 16 query heads and 8 key and value heads of 128 (two query heads share
one key head), an MLP of 3072 with a SiLU gate (`down(silu(gate(x)) * up(x))`), RMSNorm with
epsilon 1e-6 before attention and before the MLP, rotary position encoding with base 1,000,000, a
vocabulary of 151,936. Qwen3 also applies an RMSNorm to q and to k over each head (`q_norm`,
`k_norm`, 128 gains each) before the rotation. No tensor has a bias.

The output embedding is tied to the token embedding. The safetensors file does hold a tensor
called `lm_head.weight`, and `flatten.py` checks that it is byte for byte the token embedding
before leaving it out.

## The weights file

`flatten.py` writes one file with no header: 1,192,431,616 bytes, SHA-256
`dd0a68846f5c83726e351ebd4407e8206a5c296ac75a5d73ac1f2d1a7cd6a60e`. Every weight is the two bytes of
its bf16 value as stored. Matrices are row after row in PyTorch's `[out, in]` layout. Every tensor
is padded with zeros to a multiple of 4096 bytes. `layout.txt` lists all 310 tensors. The pattern:

| Tensor | Shape | Byte offset | Word offset |
| --- | --- | --- | --- |
| token embedding | 151936 x 1024 | 0 | 0 |
| layer `l` | | 311164928 + 31473664 `l` | 77791232 + 7868416 `l` |
| final `norm.weight` | 1024 | 1192427520 | 298106880 |

Inside a layer:

| Tensor | Shape | Byte offset in the layer | Word offset in the layer |
| --- | --- | --- | --- |
| `input_layernorm.weight` | 1024 | 0 | 0 |
| `q_proj` | 2048 x 1024 | 4096 | 1024 |
| `k_proj` | 1024 x 1024 | 4198400 | 1049600 |
| `v_proj` | 1024 x 1024 | 6295552 | 1573888 |
| `o_proj` | 1024 x 2048 | 8392704 | 2098176 |
| `q_norm.weight` | 128 | 12587008 | 3146752 |
| `k_norm.weight` | 128 | 12591104 | 3147776 |
| `post_attention_layernorm.weight` | 1024 | 12595200 | 3148800 |
| `gate_proj` | 3072 x 1024 | 12599296 | 3149824 |
| `up_proj` | 3072 x 1024 | 18890752 | 4722688 |
| `down_proj` | 1024 x 3072 | 25182208 | 6295552 |

A word is 32 bits and holds two weights, the earlier one in the low half. The shaders see the whole
file as one array of words and are told word offsets (byte offset / 4). A weight is widened by
putting its 16 bits in the top half of a word and reading that as a float: bf16 is the top half of
a 32-bit float. All arithmetic is in 32-bit floats.

`q_proj`, `k_proj` and `v_proj` need no padding, so they lie back to back and are used as one
matrix of 4096 rows: one launch does all three projections. `gate_proj` and `up_proj` are used the
same way, as one matrix of 6144 rows.

## The buffers

`M` is the number of positions the caches have room for (`--maxpos`, 1024 unless told otherwise).

| Name | Elements | Bytes | What it holds |
| --- | --- | --- | --- |
| `W` | uint, 298107904 | 1192431616 | The weights file, whole |
| `P` | uint, 4 x 454 | 7264 | The parameter table: one row of four numbers for each launch (below) |
| `G` | uint, 80 | 320 | `G[0]`: the position of the token being run. `G[16..79]`: the rotation table (below) |
| `T` | uint, 1 | 4 (we allocate 16) | The token going in. Then the token the card picked |
| `X` | float, 1024 | 4096 | The hidden state |
| `SS` | float, 64 | 256 | The squares of `X` added up in 64 parts, for the norm |
| `XN` | float, 1024 | 4096 | A normed copy of `X` |
| `PART` | float, 32 x 151936 | 19447808 | A matvec's partial sums: 32 for each row, as `[part][row]` |
| `QKV` | float, 4096 | 16384 | q (2048), k (1024), v (1024) straight from their projections |
| `Q` | float, 2048 | 8192 | q, normed and rotated |
| `KC` | float, 28 x M x 1024 | 114688 M | The key cache: `[layer][position][1024]` |
| `VC` | float, 28 x M x 1024 | 114688 M | The value cache, the same shape |
| `S` | float, M x 16 | 64 M | Attention scores: `[position][query head]` |
| `ATT` | float, 2048 | 8192 | Attention's output before `o_proj` |
| `H` | float, 3072 | 12288 | The middle of the MLP |
| `LOGITS` | float, 151936 | 607744 | The logits |
| `BV` | float, 640 | 2560 | The largest logit of each 256 (594 used) |
| `BI` | uint, 640 | 2560 | Where it is |

The driving program writes `W`, `P` and `G[16..79]` once. For each token it writes `G[0]`. For a
prompt token it writes `T[0]`. After a token's launches it reads `T[0]`. It touches nothing else.
No buffer needs to be cleared first: everything is written before it is read.

### The parameter table

`P` is rows of four 32-bit numbers. A launch binds one row, 16 bytes, where the shader has its
`P`. So a shader always reads `p[0]`, `p[1]`, `p[2]`, and which launch it is decides what they say.
The row's number is the launch's number: layer `l`'s fifteen launches have rows `16 l` to
`16 l + 14`, and the last six have rows 448 to 453. Launches of shaders with no `P` leave their row
unused. With `w = 77791232 + 7868416 l` (the layer's word offset in `W`) and `c = l * M * 1024`
(the layer's first element in the caches):

| Row | Launch | `p[0]` | `p[1]` | `p[2]` |
| --- | --- | --- | --- | --- |
| `16 l + 1` | rmsnorm before attention | `w` | | |
| `16 l + 2` | matvec for q, k, v | `w + 1024` | 512 | 4096 |
| `16 l + 3` | sum_parts into `QKV` | 4096 | 0 | |
| `16 l + 4` | qk_rope | `w + 3146752` | `w + 3147776` | `c` |
| `16 l + 5` | att_scores | `c` | | |
| `16 l + 6` | att_mix | `c` | | |
| `16 l + 7` | matvec for `o_proj` | `w + 2098176` | 1024 | 1024 |
| `16 l + 8` | sum_parts added to `X` | 1024 | 1 | |
| `16 l + 10` | rmsnorm before the MLP | `w + 3148800` | | |
| `16 l + 11` | matvec for `gate_proj` and `up_proj` | `w + 3149824` | 512 | 6144 |
| `16 l + 13` | matvec for `down_proj` | `w + 6295552` | 1536 | 1024 |
| `16 l + 14` | sum_parts added to `X` | 1024 | 1 | |
| 449 | the final rmsnorm | 298106880 | | |
| 450 | matvec for the logits | 0 | 512 | 151936 |
| 451 | sum_parts into `LOGITS` | 151936 | 0 | |
| 452 | argmax1 | 151936 | a token never to pick, or 0xffffffff | another, or 0xffffffff |
| 453 | argmax2 | 594 | | |

Empty cells are zero and not read. A matvec's `p[1]` is the words in a row of its matrix, which is
half the columns.

### The rotation table

`G[16 + j]`, for `j` = 0 to 63, is the angle that pair `j` of a head turns by for each position,
as a fraction of a full turn scaled by 2^32: `round(theta_j / (2 pi) * 2^32)` with
`theta_j = 1000000 ^ (-j / 64)` as Hugging Face computes it in 32-bit floats. `ref-dump.py` prints
the table. The shader multiplies it by the position as whole numbers, lets the product wrap, and
only then goes to floats, so the angle is as good at position 4000 as at position 4.

    0x28be60dc 0x20d53d40 0x1a754bd2 0x1552354d 0x112e7446 0x0dd875b9 0x0b284683 0x08fdb500
    0x073ed00c 0x05d6afb8 0x04b47b39 0x03ca9f2f 0x030e2b01 0x02764dd6 0x01fbecf1 0x01994ecf
    0x0149d669 0x0109cc08 0x00d630c1 0x00ac9a8c 0x008b1762 0x007015ee 0x005a52c7 0x0048c950
    0x003aa782 0x002f4421 0x002616cc 0x001eb19a 0x0018bbfd 0x0013ee95 0x00100fe0 0x000cf186
    0x000a6e2d 0x000867be 0x0006c5f7 0x0005754d 0x00046601 0x00038b62 0x0002db35 0x00024d3d
    0x0001dad5 0x00017ea4 0x00013459 0x0000f87b 0x0000c83c 0x0000a15c 0x00008207 0x000068c8
    0x00005470 0x0000440b 0x000036d5 0x00002c30 0x0000239b 0x00001cb2 0x0000171f 0x000012a2
    0x00000f04 0x00000c1a 0x000009c0 0x000007dc 0x00000655 0x0000051a 0x0000041d 0x00000350

## The shaders

All eleven are `#version 450`, set 0 only, storage buffers only, each buffer block one unsized
array of `float` or `uint`. Every launch is (groups, 1, 1). A group is 64 threads
(`local_size_x = 64`), except in matvec, where it is 256. None uses push constants, uniform blocks,
shared memory, barriers, local arrays or `.length()`. A thread's number is
`gl_GlobalInvocationID.x`.

Bindings are listed in order from binding 0. "in" is read, "out" is written.

**embed**: the token's row of the embedding matrix, widened. 16 groups (1024 threads, one for each
value).

0. `W`, uint, in: the weights
1. `T`, uint, in: `tok[0]` is the token id
2. `X`, float, out: the hidden state

**sumsq**: the first half of an RMSNorm. Thread `j` adds up the squares of `x[16 j]` to
`x[16 j + 15]`. 1 group (64 threads).

0. `X`, float, in: 1024 values
1. `SS`, float, out: 64 sums

**rmsnorm**: the second half. `y = x / sqrt(mean(x * x) + 1e-6) * gain`, with the mean taken from
the 64 sums. 16 groups (1024 threads). Every thread adds the 64 up for itself, so no thread waits
for another.

0. `W`, uint, in: the weights
1. `P`, uint, in: `p[0]` is the word offset of the 1024 gains
2. `SS`, float, in: the 64 sums
3. `X`, float, in: 1024 values
4. `XN`, float, out: 1024 values

**matvec**: a bf16 matrix times a vector, as far as 32 partial sums for each row. Thread `t` is
part `t % 32` of row `t / 32`. It takes every 32nd word of its row and writes its sum to
`part[(t % 32) * rows + t / 32]`. **Groups of 256: launch rows / 8 of them.** That is 512 for q, k,
v (4096 rows), 128 for `o_proj` and for `down_proj` (1024 rows), 768 for `gate_proj` and `up_proj`
(6144 rows), 18992 for the logits (151936 rows). The words in a row must be a multiple of 64.

0. `W`, uint, in: the weights
1. `P`, uint, in: `p[0]` is the matrix's word offset, `p[1]` the words in a row (columns / 2),
   `p[2]` the rows
2. the vector, float, in: one value for each column (`XN`, `ATT` or `H`)
3. `PART`, float, out: 32 values for each row

Splitting a row among threads is what makes this fast. One thread going along a whole row takes as
long as the row is wide while most of the card sits idle. Our first version did that and took
20.8 ms a token.

**sum_parts**: adds up a row's 32 partial sums. If `p[1]` is not zero the sum is added to what the
result holds, which is the residual add. One thread for each row: rows / 64 groups. That is 64
into `QKV`, 16 into `X`, 2374 into `LOGITS`.

0. `P`, uint, in: `p[0]` is the rows, `p[1]` is 0 to write the sum and 1 to add it
1. `PART`, float, in
2. the result, float, out, or in and out when adding (`QKV`, `X` or `LOGITS`)

**silu_mul**: the middle of the MLP, after the matvec over `gate_proj` and `up_proj`:
`h[r] = silu(gate[r]) * up[r]`, each of the two a sum of 32 parts, with
`silu(v) = v / (1 + exp(-v))`. 48 groups (3072 threads).

0. `PART`, float, in: rows 0 to 3071 are gate, 3072 to 6143 are up
1. `H`, float, out

**qk_rope**: takes q, k and v from their projections to where attention wants them. q and k get an
RMSNorm over each head of 128, then the rotation for this position. q goes to `Q`. k and v go into
the caches at this layer and position. 64 groups (4096 threads, one for each value of `QKV`).

0. `W`, uint, in: the weights
1. `P`, uint, in: `p[0]` is the word offset of `q_norm`'s gains, `p[1]` of `k_norm`'s, `p[2]` the
   layer's first element in the caches
2. `G`, uint, in: `g[0]` the position, `g[16..79]` the rotation table
3. `QKV`, float, in
4. `Q`, float, out
5. `KC`, float, out: 1024 values at element `p[2] + 1024 * position`
6. `VC`, float, out: the same place

**att_scores**: the newest token's q against every cached key, before the softmax:
`s[16 t + h] = q[head h] . k[position t][head h / 2] / sqrt(128)` for every position `t` up to
and with this one. One thread for each score: **`position / 4 + 1` groups** (whole-number
division). It is the only launch whose size changes. Threads past the last position do nothing.

0. `P`, uint, in: `p[0]` is the layer's first element in the caches
1. `G`, uint, in: `g[0]` the position
2. `Q`, float, in
3. `KC`, float, in
4. `S`, float, out

**att_mix**: the softmax of each head's scores and the weighted sum of cached values. 32 groups
(2048 threads, one for each value of the result). Each thread does its head's softmax for itself,
going over the positions one after another, so this launch takes longer as the context grows.

0. `P`, uint, in: `p[0]` is the layer's first element in the caches
1. `G`, uint, in: `g[0]` the position
2. `S`, float, in
3. `VC`, float, in
4. `ATT`, float, out

**argmax1**: thread `j` finds the largest of logits `256 j` to `256 j + 255` and where it is. 10
groups (594 threads have work). Up to two tokens can be named that are never picked.

0. `P`, uint, in: `p[0]` is the number of logits, `p[1]` and `p[2]` tokens never to pick
1. `LOGITS`, float, in
2. `BV`, float, out
3. `BI`, uint, out

**argmax2**: one thread goes through the 594 pairs and writes the index of the largest: the next
token. 1 group. Threads 1 to 63 do nothing.

0. `P`, uint, in: `p[0]` is the number of pairs
1. `BV`, float, in
2. `BI`, uint, in
3. `T`, uint, out: `tok[0]` is the token picked

Of equal logits the lowest index wins, in both halves.

## One token

Before the launches the driving program writes the position into `G[0]`. For a prompt token it
writes the token into `T[0]`. For a generated token `T[0]` already holds it: the card wrote it.

| # | Shader | Row of `P` | Buffers bound, in binding order | Groups |
| --- | --- | --- | --- | --- |
| 1 | embed | | `W T X` | 16 |
| | then for each layer `l` = 0 to 27: | | | |
| 2 | sumsq | | `X SS` | 1 |
| 3 | rmsnorm | `16 l + 1` | `W P SS X XN` | 16 |
| 4 | matvec | `16 l + 2` | `W P XN PART` | 512 of 256 |
| 5 | sum_parts | `16 l + 3` | `P PART QKV` | 64 |
| 6 | qk_rope | `16 l + 4` | `W P G QKV Q KC VC` | 64 |
| 7 | att_scores | `16 l + 5` | `P G Q KC S` | position / 4 + 1 |
| 8 | att_mix | `16 l + 6` | `P G S VC ATT` | 32 |
| 9 | matvec | `16 l + 7` | `W P ATT PART` | 128 of 256 |
| 10 | sum_parts | `16 l + 8` | `P PART X` | 16 |
| 11 | sumsq | | `X SS` | 1 |
| 12 | rmsnorm | `16 l + 10` | `W P SS X XN` | 16 |
| 13 | matvec | `16 l + 11` | `W P XN PART` | 768 of 256 |
| 14 | silu_mul | | `PART H` | 48 |
| 15 | matvec | `16 l + 13` | `W P H PART` | 128 of 256 |
| 16 | sum_parts | `16 l + 14` | `P PART X` | 16 |
| | then, if the next token is wanted: | | | |
| 17 | sumsq | | `X SS` | 1 |
| 18 | rmsnorm | 449 | `W P SS X XN` | 16 |
| 19 | matvec | 450 | `W P XN PART` | 18992 of 256 |
| 20 | sum_parts | 451 | `P PART LOGITS` | 2374 |
| 21 | argmax1 | 452 | `P LOGITS BV BI` | 10 |
| 22 | argmax2 | 453 | `P BV BI T` | 1 |

That is 427 launches for a token whose successor is wanted, and 421 for a prompt token before the
last. Each launch reads what the one before it wrote, so they must run in order. `P` is always
bound as 16 bytes starting at 16 times the row. Every other buffer is bound whole.

After launch 22 the driving program reads `T[0]`. That is the new token. To carry on it adds one
to the position and starts again at launch 1 without touching `T`. To stop at the model's own end
it compares the token with 151645 and 151643.

## How it was checked

`ref-dump.py` computes the forward pass for the reference prompt (`trial/ref-0.6B.json`, 23
tokens) twice in PyTorch, in 32-bit floats on the processor: once with the Hugging Face model and
once by hand in the same steps as the shaders. It stops unless the two agree, then writes every
intermediate value of the second. `qwen-vk --check` runs each launch alone and compares what it
wrote with that. With `--isolated` each launch's output is then replaced by PyTorch's, so the next
launch works from the reference's inputs and its difference is its own. PyTorch has no partial
sums, so what matvec and sumsq write is compared with the same sums done on the processor in C
from the inputs the card had.

`run.sh` runs the reference prompt and sets the ids against two lists: `new_ids` in
`trial/ref-0.6B.json`, made by PyTorch in bf16 on the card with NVIDIA's software, and the ids
PyTorch gives in 32-bit floats (`ref-dump.json`).

Both lists were made with a fixed number of new tokens (`min_new_tokens`), and Hugging Face does
that by never picking an end token before the count is reached. In this run the plain greedy
choice for the 61st new token is the end token 151645, and the reference has another token there.
So `run.sh` gives `--never 151645 --never 151643`, which argmax1 carries out on the card.

## What a launcher of its own must also do

`qwen-vk` puts a memory barrier after every launch, as Vulkan asks when one launch reads what
another wrote. Mesa turns the barrier into one command to the compute engine (method 0x1698, with
the bits for data and for constants): forget what your threads have read and the tables you have
kept. The engine keeps both by address. A launcher that leaves the command out gets no fault and
wrong numbers: the unikernel's first run of these shaders picked token 0 every time. It now sends
the command before every launch.

## What NAK made of them

`nak-words.txt` has, for each shader, the source, the number of instructions, the registers it
needs, the memory of its own it wants (none), the encoded instructions, and which words of the
constant tables it reads. Its last line is the Mesa commit. `c[0x1]` is the table of bindings:
binding `b`'s address is the two words at `16 b` and `16 b + 4`.

| Shader | Threads in a group | Instructions | Registers | Memory of its own (SLM, shared) | Reads from `c[0x1]` |
| --- | --- | --- | --- | --- | --- |
| embed | 64 | 21 | 24 | 0, 0 | 0x0 to 0x24 (3 bindings) |
| sumsq | 64 | 110 | 24 | 0, 0 | 0x0 to 0x14 (2 bindings) |
| rmsnorm | 64 | 110 | 24 | 0, 0 | 0x0 to 0x44 (5 bindings) |
| matvec | 256 | 89 | 32 | 0, 0 | 0x0 to 0x34 (4 bindings) |
| sum_parts | 64 | 207 | 24 | 0, 0 | 0x0 to 0x24 (3 bindings) |
| silu_mul | 64 | 332 | 24 | 0, 0 | 0x0 to 0x14 (2 bindings) |
| qk_rope | 64 | 734 | 24 | 0, 0 | 0x0 to 0x64 (7 bindings) |
| att_scores | 64 | 1179 | 24 | 0, 0 | 0x0 to 0x44 (5 bindings) |
| att_mix | 64 | 149 | 32 | 0, 0 | 0x0 to 0x44 (5 bindings) |
| argmax1 | 64 | 53 | 24 | 0, 0 | 0x0 to 0x34 (4 bindings) |
| argmax2 | 64 | 34 | 24 | 0, 0 | 0x0 to 0x34 (4 bindings) |

Every shader reads exactly the two address words of each of its bindings from `c[0x1]`, and never
the size word after them. Every shader reads word 0 of `c[0x0]` and nothing else there. No shader
reads any other table. NAK reports no spills for any of them.

Four things differ from the three small programs the unikernel ran first:

- qk_rope and att_scores are long (734 and 1179 instructions) because the compiler unrolled their
  loops of 32 turns.
- matvec has 256 threads to a group, and matvec and att_mix want 32 registers, not 24.
- matvec, qk_rope and argmax1 have loops or branches that not all threads of a group take alike,
  and for those the compiler uses the card's instructions for threads parting and meeting again
  (`bclear`, `bssy`, `bsync`). These keep their state in branch registers, and the job description
  has to say how many a program uses: 2 for matvec, 1 for qk_rope, 2 for argmax1. Mesa takes the
  number from a count the compiler keeps and does not print, so `branch-registers.sh` reads it off
  the listing. With 0 there the three ran without a fault and gave wrong numbers.
- Instructions the three small programs did not have: the card's function unit (`mufu`: `rsq` in
  rmsnorm and qk_rope, `exp2` and `rcp` in silu_mul and att_mix, `sin` and `cos` in qk_rope), fused
  multiply and add (`ffma`), whole-number multiply and add (`imad`), whole number to float
  (`i2f`), float minimum and maximum (`fmnmx`), and selects (`sel`).
