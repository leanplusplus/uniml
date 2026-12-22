# Qwen3-0.6B as thirteen faster compute programs

This is the shader set of `trial/qwen` made faster. It does the same thing: Qwen3-0.6B, greedy
decoding, one token at a time with a key and value cache, as a string of small compute launches
that a launcher with no floating point can queue. The weights file is the same one, bound whole.
`trial/qwen` is not changed. We call it the present set below.

A token is 342 launches here, where the present set needs 427. A layer is 12 launches, not 15.

## Results

All on the H100 through NVK (`NAK_DEBUG=nougpr`), the reference prompt of 23 tokens, 128 tokens
generated, both sets measured in the same hour.

| | Present set | This set | This set, `-DNARROW` |
| --- | --- | --- | --- |
| Launches a token | 427 | 342 | 342 |
| Table sum for a token at position 149, timed with recording (the present README's "4.6 ms") | 4.58 ms | 2.24 to 2.29 ms | 2.73 ms |
| The same from submission to done | not printed | 1.71 ms | 2.20 ms |
| The same with each layer launch going round the 28 layers | not printed | 1.90 ms | 2.38 ms |
| A token's launches in order, 20 tokens in one submission, submission to done | not printed | 2.46 to 2.47 ms | 2.95 ms |
| Generated tokens a second, a fresh process each run | 166.3, 173.1, 162.6 | 258.6, 269.4, 262.0 | 258.2 |
| Generated tokens a second, run again in the same process | 175.4, 174.2, 174.2 (processes straight after each other) | 323.3, 323.9, 322.7 | 280.9, 290.6, 291.5 |
| Ids the same as PyTorch in 32-bit floats (`fp32_new_ids`) | 128 of 128 | 128 of 128 | 128 of 128 |
| Ids the same as the bf16 reference (`new_ids`) | first 66 | first 66 | first 66 |

The ids were the same on lavapipe and on the H100, in every run, for both builds.

Which number is "the time of a token" depends on what is counted, so here is what each is.

- The table sum is how the present README got its 4.6 ms: each launch 200 times in one submission,
  the time of one, added up over a token. It flatters the matvecs, because a launch that reads
  the same weights 200 times finds them near at hand after the first time.
- "Round the layers" repairs that for the layers: each launch is timed together with the same
  launch of the other 27 layers, so no weights are read twice in a row.
- "In order" is a real token's 342 launches, 20 tokens in one submission. It is the honest one.
  It is 0.56 ms more than the round-the-layers sum. We did not find where all of that goes. The
  layers alone in order take 2.02 ms and the last five launches alone 0.13 ms, which is 0.3 ms
  less than both together, so some of it is the card reading 1.19 GB of weights in one token
  where each test alone reads less.
- Tokens a second has the submission and the wait for each token on top: 2.57 ms a token from
  submission to done, against 2.47 ms when 20 tokens share a submission.

The card is slow for its first seconds of work after it has sat idle. A launch that does nothing
took 4.5 microseconds then, and 1.8 once the card was up to speed. A fresh process that generates
128 tokens is over before that, which is why the fresh runs are slower than the runs repeated in
the same process (`--again`). The present set shows the same, less strongly.

What one launch costs at position 149, in microseconds, this set, default build:

| Launch | Groups | With recording | Submission to done | Round the layers |
| --- | --- | --- | --- | --- |
| embed | 16 | 3.8 | 2.3 | 2.3 |
| matvec_n for q, k, v | 257 | 6.6 | 5.0 | 6.7 |
| sum_norm into `QKV` and `VC` | 64 | 6.8 | 3.5 | 3.5 |
| qk_rope | 48 | 7.5 | 6.0 | 5.9 |
| att_scores | 38 | 8.8 | 7.3 | 7.3 |
| att_mix | 256 | 6.2 | 4.8 | 5.1 |
| att_join | 32 | 4.5 | 2.9 | 2.9 |
| matvec_o for `o_proj` | 128 | 6.1 | 4.6 | 6.1 |
| x_add | 16 | 5.0 | 3.5 | 3.5 |
| matvec_n for `gate_proj` and `up_proj` | 385 | 7.2 | 5.6 | 7.6 |
| silu | 48 | 5.5 | 3.9 | 3.9 |
| matvec_d for `down_proj` | 128 | 7.2 | 5.7 | 7.3 |
| x_add | 16 | 5.2 | 3.5 | 3.5 |
| matvec_n for the logits | 9497 | 100.1 | 98.3 | 98.3 |
| sum_norm into `LOGITS` | 2374 | 9.6 | 7.9 | 7.9 |
| amax1 | 38 | 10.4 | 8.9 | 8.9 |
| amax2, second step | 1 | 9.4 | 7.8 | 7.8 |
| amax2, third step | 1 | 8.0 | 6.5 | 6.5 |

The same for the `-DNARROW` build, submission to done: embed 2.3, matvec_n 6.8, sum_norm 3.8,
qk_rope 7.0, att_scores 10.1, att_mix 5.1, att_join 3.2, matvec_o 6.4, x_add 4.3, matvec_n 8.3,
silu 4.3, matvec_d 8.4, x_add 4.4, logits 140.4, sum_norm 11.9, amax1 9.4, amax2 9.0 and 6.2.

The present set the same day, with recording, in its own harness: embed 3.9, sumsq 4.3,
rmsnorm 5.8, matvec 9.7, sum_parts 9.2, qk_rope 7.6, att_scores 15.5, att_mix 24.1, matvec 9.3,
sum_parts 9.2, sumsq 4.2, rmsnorm 5.7, matvec 12.0, silu_mul 14.9, matvec 11.6, sum_parts 9.2,
logits 170.0, sum_parts 11.1, argmax1 49.0, argmax2 70.3.

A launch that does nothing costs 1.8 microseconds from submission to done, of which about 1.3 is
the barrier after it. So 342 launches cost 0.6 ms a token before any work is done.

## Wide loads: read this first

The present set keeps to buffer blocks that hold one array of `float` or `uint`. The
default build of this set does not. In the shaders that read many words, the
arrays are declared `vec4` or `uvec4`, so that one load brings four words.

Why: the compiler joins four one-word loads into one only when it knows the address is a
multiple of 16 bytes. For `float` and `uint` arrays it knows that only when the index is a
constant. For an index worked out at run time it never joins them, and masking the index does not
help. With a `vec4` array every element is 16 bytes, and one load of 16 bytes comes out.

What it changes for a launcher: nothing in how buffers are bound. The buffers, their contents and
the address words in `c[0x1]` are the same. Two things must hold, and they hold in the present
set already, whose shaders use 16-byte loads at fixed offsets: every buffer starts at an address
that is a multiple of 16 bytes, and every buffer's size is a multiple of 16 bytes.

For a launcher that needs one-word arrays, `bash build.sh narrow` compiles every shader
with `-DNARROW`. Then every array is of `float` or `uint` and every load is one word. The sums
are done in the same order, and the results on lavapipe are the same bits. It costs 19 percent
of a token: 2.95 ms against 2.47 ms in order, 291 tokens a second against 324.

## Files

- `embed.comp`, `matvec.comp`, `sum_norm.comp`, `qk_rope.comp`, `att_scores.comp`,
  `att_mix.comp`, `att_join.comp`, `x_add.comp`, `silu.comp`, `amax1.comp`, `amax2.comp`: the
  shaders. `matvec.comp` is compiled three times, so there are thirteen programs.
- `build.sh`: compiles them into `spv/`, or into `spv-narrow/` with `narrow`.
- `qwen-vk.c`, `run.sh`: the harness for Linux and the script that runs the reference prompt and
  counts matching ids. `run.sh cpu ...` is lavapipe. `NARROW=1` in the environment picks the
  one-word build.
- `nak-words.sh`, `branch-registers.sh`: what the compiler made of each program.
  `nak-words.txt` is their output for the default build, `nak-words-narrow.txt` for `-DNARROW`.
  The whole compiler print of each program is not kept here; `nak-words.sh` makes it again.
- `exp/`: the experiments. `bench.c` times single launches and strings of launches from a list.
  `mv.comp`, `mv2.comp`, `mv3.comp`, `pf.comp`, `sum.comp`, `att_mix_single.comp` and the rest
  are variants that were measured. `old/` holds copies of the present set for timing on the same
  day. `out/` to `out4/` hold what the four sessions on the card printed. The two scripts that
  start the VM and copy files to it belong to the machine this was run on and are not kept here.

The model, the weights file and the rotation table are as in `trial/qwen/README.md` and
`trial/qwen/layout.txt`. Nothing about them changed.

## How this set differs from the present one

1. The RMSNorm has no launch of its own. The norm is `x * gain * scale`, with one `scale` for the
   whole vector. Whoever writes the hidden state `X` (embed, x_add) also writes `XG`, the hidden
   state times the gains of the norm that comes next. The matvec reads `XG`. A matvec is linear,
   so `scale` is applied to the row sums afterwards, by the launch that adds a row's parts up.
2. The sum of squares that `scale` needs has no launch of its own. The matvec launch gets one
   more group. Its first 32 threads add up the squares of `X` in 32 parts, into `SS`.
3. Adding a row's parts up has no launch of its own. The launch that needs the row does it:
   sum_norm (which also applies `scale` and files v into its cache), x_add, silu.
4. A matvec's parts are kept `[row][part]`, so that a reader takes four parts in one load.
5. The value cache is kept turned round, `[layer][element][position]`, and the scores
   `[head][position]`, so that the attention mix takes four positions in one load.
6. The attention mix is two launches. In the first, 8 threads share the positions for each
   value. The second joins the eight. One thread going along all positions was the slowest
   thing in a layer.
7. The token pick is three short steps, each thread looking at 64 entries, where the present set
   had two long ones.
8. A matvec thread asks for two loads of weights before it uses either.

## The buffers

Sizes for caches of M = 1024 positions. Every size is a multiple of 16 bytes.

| Name | Bytes | Elements | What |
| --- | --- | --- | --- |
| `W` | 1192431616 | uint | the weights file, whole |
| `P` | 10944 | uint | the parameter table: 8 words for each of the 342 launches |
| `G` | 320 | uint | `G[0]`: the position. `G[16..79]`: the rotation table, as in the present set |
| `T` | 16 | uint | `T[0]`: the token going in, then the token picked |
| `X` | 4096 | float | the hidden state, 1024 |
| `XG` | 4096 | float | the hidden state times the next norm's gains |
| `SS` | 128 | float | the squares of `X`, added up in 32 parts |
| `PART` | 9723904 | float | a matvec's partial sums, `[row][part]`. The logits need 151936 rows of 16 |
| `QKV` | 12288 | float | q (2048) then k (1024), straight from their projections |
| `Q` | 8192 | float | q, normed and rotated |
| `KC` | 117440512 | float | the key cache, `[layer][position][1024]`: 28 * M * 1024 |
| `VC` | 117440512 | float | the value cache, `[layer][1024][position]`: 28 * 1024 * M |
| `S` | 65536 | float | the attention scores, `[head][position]`: 16 * M |
| `MX` | 262144 | float | att_mix's chunks: for each of 2048 values, 8 chunks of 4 floats |
| `ATT` | 8192 | float | the attention's result before `o_proj`, 2048 |
| `H` | 12288 | float | the MLP's middle, 3072 |
| `LOGITS` | 607744 | float | 151936 |
| `BV`, `BI` | 9728 each | float, uint | amax1's largest values and their indices, 2432 |
| `BV2`, `BI2` | 256 each | float, uint | the second step's, 64 |

M must be a multiple of 4. Nothing has to be cleared between prompts: no launch reads a cache
slot past the present position.

### The parameter table

`P` has one row of 8 words (32 bytes) for each launch of a token, in the order of the launches.
Launch number i binds `P` at byte offset 32 i, so in every shader `p[0]` is the first word of its
own row. The rows never change after they are filled. Words not named are 0. The one float in the
table is 1 / 1024, which goes in as its bits, 0x3a800000.

Offsets into the weights are in 32-bit words, as in `layout.txt`: layer l starts at word
w = 77791232 + 7868416 l. Inside a layer: first norm's gains 0, q, k and v projections 1024,
`o_proj` 2098176, q_norm's gains 3146752, k_norm's gains 3147776, second norm's gains 3148800,
`gate_proj` and `up_proj` 3149824, `down_proj` 6295552. The final norm's gains are at 298106880.
Layer l's caches start at element c = l * M * 1024.

## The shaders

Every shader is `#version 450`, set 0 only, storage buffers only, one array in each block, at
most 6 bindings. A launch is (groups, 1, 1). No shader uses shared memory or a barrier between
its threads. The element type given is the default build's. With `-DNARROW` every `vec4` is
`float` and every `uvec4` is `uint`.

**embed** (groups of 64, hidden / 64 = 16 groups). The embedding row of token `T[0]`, widened
from bf16, and the same times the first norm's gains.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `W` | uint | in |
| 1 | `P` | uint | `p[0]`: word offset of layer 0's first norm gains. `p[1]`: hidden size |
| 2 | `T` | uint | in: `T[0]` |
| 3 | `X` | float | out |
| 4 | `XG` | float | out |

**matvec** (groups of 256). A bf16 matrix times a vector, as far as PARTS partial sums a row.
Thread t is part t % PARTS of row t / PARTS. It takes every PARTS-th group of four words of its
row, two loads at a time, with 8 running sums, and writes `part[row * PARTS + part]`. It is
compiled three times, because the number of loads a thread makes is fixed when it is compiled:

| Program | Flags | Row width | Loads a thread | Used for |
| --- | --- | --- | --- | --- |
| `matvec_n` | `-DQUADS=128 -DPARTS=16 -DNORM` | 1024 | 8 | q, k, v. gate and up. The logits |
| `matvec_o` | `-DQUADS=256 -DPARTS=32` | 2048 | 8 | `o_proj` |
| `matvec_d` | `-DQUADS=384 -DPARTS=32` | 3072 | 12 | `down_proj` |

Groups: rows * PARTS / 256. With `NORM`, ONE MORE GROUP. Its first 32 threads write `ss[j]`, the
sum of the squares of `x[j * 4 p[2] ..]`, 4 `p[2]` values each. Its other threads do nothing.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `W` | uvec4 | in |
| 1 | `P` | uint | `p[0]`: word offset of the matrix, a multiple of 4. `p[1]`: rows. `p[2]` (`NORM`): hidden size / 128 = 8 |
| 2 | `XG`, `ATT` or `H` | vec4 | in: one value for each column |
| 3 | `PART` | float | out |
| 4 | `X` | vec4 | `NORM` only. in |
| 5 | `SS` | float | `NORM` only. out |

**sum_norm** (groups of 64, rows / 64 groups). For row r: adds its 16 parts up and multiplies by
`scale = 1 / sqrt(sum(SS) * p[3] + 1e-6)`. Rows below `p[0]` go to `y[r]`. The rest are v and go
to the value cache at `vc[p[1] + (r - p[0]) * p[2] + g[0]]`.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: rows that go to y. `p[1]`: the layer's first element in the value cache. `p[2]`: M. `p[3]`: bits of 1 / hidden size |
| 1 | `G` | uint | `g[0]`: the position |
| 2 | `SS` | float | in |
| 3 | `PART` | vec4 | in |
| 4 | `QKV` or `LOGITS` | float | out |
| 5 | `VC` | float | out. Bound for the logits too, where nothing is written to it |

**qk_rope** (groups of 64, (2048 + 1024) / 64 = 48 groups). The RMSNorm of each head of q and of
k (128 values, its own gains), then the rotation for the position. q goes to `Q`, value i of k
into the key cache at `kc[p[2] + g[0] * p[4] + i]`. Sums in the same order as the present set's.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `W` | uint | in |
| 1 | `P` | uint | `p[0]`: word offset of q_norm's gains. `p[1]`: of k_norm's. `p[2]`: the layer's first element in the key cache. `p[3]`: values of q, 2048. `p[4]`: values of k, 1024 |
| 2 | `G` | uint | `g[0]`: the position. `g[16..79]`: the rotation table |
| 3 | `QKV` | vec4 | in |
| 4 | `Q` | float | out |
| 5 | `KC` | float | out |

**att_scores** (groups of 64, position / 4 + 1 groups: the one count that depends on the
position). Thread i is head i % 16 of position i / 16. It writes
`s[h * p[1] + t] = q[head h] . k[position t, key head h >> p[4]] / sqrt(128)`.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: the layer's first element in the key cache. `p[1]`: M. `p[2]`: values of k, 1024. `p[3]`: log2 of the query heads, 4. `p[4]`: log2 of the query heads that share a key head, 1 |
| 1 | `G` | uint | `g[0]`: the position |
| 2 | `Q` | vec4 | in |
| 3 | `KC` | vec4 | in |
| 4 | `S` | float | out |

**att_mix** (groups of 64, 2048 * 8 / 64 = 256 groups). Thread i is chunk i % 8 of value i / 8.
It takes its own run of the positions, four at a time, and does a softmax over them alone: the
largest score m, then den = sum(exp(score - m)) and num = sum(exp(score - m) * value). It writes
m, den, num to `mx[4 i ..]`. How long a run is depends on `g[0]`. The group count does not.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: the layer's first element in the value cache. `p[1]`: M. `p[2]`: log2 of the query heads that share a value head, 1 |
| 1 | `G` | uint | `g[0]`: the position |
| 2 | `S` | vec4 | in |
| 3 | `VC` | vec4 | in |
| 4 | `MX` | float | out |

**att_join** (groups of 64, 2048 / 64 = 32 groups). For each value, with m the largest of its 8
chunks' m: `att = sum(num_c * exp(m_c - m)) / sum(den_c * exp(m_c - m))`. No parameters.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `MX` | vec4 | in |
| 1 | `ATT` | float | out |

**x_add** (groups of 64, hidden / 64 = 16 groups). For row r: adds its 32 parts up, adds that to
`x[r]`, and writes `xg[r] = x[r] * gain[r]` for the norm that comes next.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `W` | uint | in |
| 1 | `P` | uint | `p[0]`: word offset of the next norm's gains |
| 2 | `PART` | vec4 | in |
| 3 | `X` | float | in and out |
| 4 | `XG` | float | out |

**silu** (groups of 64, 3072 / 64 = 48 groups). For row r: g = the 16 parts of row r added up
times `scale`, u = the same for row r + `p[0]`. `h[r] = g / (1 + exp(-g)) * u`.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: the MLP's width, 3072. `p[3]`: bits of 1 / hidden size |
| 1 | `SS` | float | in |
| 2 | `PART` | vec4 | in |
| 3 | `H` | float | out |

**amax1** (groups of 64, 38 groups). Thread j writes the largest of logits 64 j .. 64 j + 63 and
its index. Of equals the lowest index wins. Threads past the last logit write the lowest float.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: how many logits, a multiple of 64. `p[1]`, `p[2]`: two tokens never picked, 0xffffffff for none |
| 1 | `LOGITS` | vec4 | in |
| 2 | `BV` | float | out |
| 3 | `BI` | uint | out |

**amax2** (groups of 64, 1 group, launched twice). Thread j below `p[1]` writes the largest of
entries 64 j .. 64 j + 63 and the index that came with it. Of equals the earliest wins.

| Binding | Buffer | Type | |
| --- | --- | --- | --- |
| 0 | `P` | uint | `p[0]`: entries coming in. `p[1]`: threads that write |
| 1 | `BV`, then `BV2` | vec4 | in |
| 2 | `BI`, then `BI2` | uvec4 | in |
| 3 | `BV2`, then `BV` | float | out |
| 4 | `BI2`, then `T` | uint | out. In the third step this is the token, `T[0]` |

## One token

The token is in `T[0]` and its position in `G[0]`. The launcher queues this list once and
replays it. Between tokens it changes only `G[0]`, the group count of the att_scores launches
(position / 4 + 1), and for a prompt token `T[0]`. A barrier follows every launch: each reads
what the one before it wrote.

w and c are layer l's places in the weights and in the caches, as above. M is 1024.

| Row | Program | Buffers bound, in order | Row of `P` | Groups |
| --- | --- | --- | --- | --- |
| 0 | embed | `W P T X XG` | 77791232, 1024 | 16 |
| | **for each layer l = 0..27, rows 1 + 12 l to 12 + 12 l:** | | | |
| +0 | matvec_n | `W P XG PART X SS` | w + 1024, 4096, 8 | 257 |
| +1 | sum_norm | `P G SS PART QKV VC` | 3072, c, M, 0x3a800000 | 64 |
| +2 | qk_rope | `W P G QKV Q KC` | w + 3146752, w + 3147776, c, 2048, 1024 | 48 |
| +3 | att_scores | `P G Q KC S` | c, M, 1024, 4, 1 | position / 4 + 1 |
| +4 | att_mix | `P G S VC MX` | c, M, 1 | 256 |
| +5 | att_join | `MX ATT` | none | 32 |
| +6 | matvec_o | `W P ATT PART` | w + 2098176, 1024 | 128 |
| +7 | x_add | `W P PART X XG` | w + 3148800 | 16 |
| +8 | matvec_n | `W P XG PART X SS` | w + 3149824, 6144, 8 | 385 |
| +9 | silu | `P SS PART H` | 3072, 0, 0, 0x3a800000 | 48 |
| +10 | matvec_d | `W P H PART` | w + 6295552, 1024 | 128 |
| +11 | x_add | `W P PART X XG` | w + 7868416, or 298106880 in layer 27 | 16 |
| | **then:** | | | |
| 337 | matvec_n | `W P XG PART X SS` | 0, 151936, 8 | 9497 |
| 338 | sum_norm | `P G SS PART LOGITS VC` | 151936, 0, 0, 0x3a800000 | 2374 |
| 339 | amax1 | `P LOGITS BV BI` | 151936, never, never | 38 |
| 340 | amax2 | `P BV BI BV2 BI2` | 2432, 64 | 1 |
| 341 | amax2 | `P BV2 BI2 BV T` | 64, 1 | 1 |

The last x_add of a layer writes `XG` with the next layer's first norm gains, and in layer 27
with the final norm's. A prompt token before the last needs rows 0 to 336 only. Running all 342
for it does no harm: `T[0]` is overwritten by the next prompt token.

## What a launcher must do differently from the present set

- Thirteen programs, 342 launches, the list above. Branch registers: 1 for qk_rope, amax1 and
  amax2, 0 for the rest (`nak-words.txt`).
- The buffer list above replaces the present one. `XG`, `MX`, `BV2` and `BI2` are new. `SS` is
  32 floats. There is no buffer for the normed vector.
- `P` is bound a row at a time: 32 bytes at byte offset 32 times the launch's number.
- `G` is bound in sum_norm, qk_rope, att_scores and att_mix.
- A `matvec_n` launch has one more group than rows * 16 / 256.
- Buffers start on 16-byte boundaries and their sizes are multiples of 16 (see "Wide loads").
- Only att_scores has a group count that depends on the position, as before.

## How it was checked

`run.sh` runs the reference prompt and sets the ids against both references. `qwen-vk --check`
runs every launch on the prompt's 23 positions alone and compares its output with PyTorch's
dump (`ref-dump.bin`), once with every launch fed the reference's inputs (`--isolated`) and once
with the differences adding up along the run. What PyTorch has no counterpart for (the partial
sums, the sums of squares, `XG`, the steps of the token pick) is compared with the same thing
done on the processor from the card's own inputs.

Largest differences on the H100, isolated and added up: q, k, v 1.5e-4 and 3.0e-4 (values to
133). Scores 1.7e-5 and 6.7e-5 (to 47). `ATT` 7.6e-6 and 1.7e-4 (to 37). `H` 9.8e-4 and 1.5e-3
(to 4210). `X` after `down_proj` 1.5e-3 and 3.4e-3 (to 8160). Logits 3.8e-5 and 9.1e-5 (to 36.5).
These are the present set's sizes. The token pick was never wrong. On lavapipe the partial sums
and the sums of squares are the processor's to the bit. On the H100 they differ in the last
place, because the card fuses a multiply and an add.

## What was tried, and what each change measured

Microseconds from submission to done for one launch out of 200 of the same, at position 149,
unless said otherwise. "Kept" means it is in this set.

| Change | Measured | Kept |
| --- | --- | --- |
| Four words in one load (`vec4` arrays) | matvec for q, k, v 4.7 against 6.7 with one-word loads. Logits 103 against 130 to 179. A token in order 2.47 ms against 2.95 | yes, with `-DNARROW` as the other build |
| Joining one-word loads by masking the index | the compiler drops the mask, and joins nothing at an index it does not know | not possible |
| Parts of a row for a row of 1024 | 1 part 37, 4 parts 10.4, 8 parts 6.4, 16 parts 4.7, 32 parts 4.3. Logits: 8 parts 127, 16 parts 103, 32 parts 108 | 16. The reader of 32 parts is 1.0 slower than of 16 |
| Parts of a row for `o_proj` and `down_proj` | 32 parts 4.3 and 5.4. 64 parts 3.7 and 4.7, but the reader then adds 64 | 32 |
| Group size 64, 128 or 256 for matvec | no difference | 256 |
| Sum of squares as one more group of the matvec | 0.1 more than the matvec alone. A launch of its own was 2.5 | yes |
| Gains folded into the writer of `X`, scale applied after the matvec | removes the rmsnorm launch, 3.9 each, twice a layer | yes |
| A row's parts added up by the launch that needs the row | removes sum_parts, 7.5 to 7.8 each, three times a layer. The readers cost 3.5 to 3.9 | yes |
| One matvec program for all widths, loop length from `P` | q, k, v 4.6 against 4.5. `o_proj` 4.7 against 4.5. Logits 106 against 102 | no |
| Two rows to a thread, half the threads | q, k, v 4.7 against 4.5. Logits 104 against 102 | no |
| Scores and values turned round, four positions a load, one thread a value | att_scores 7.3 against 14.0. att_mix 15.7 against 22.1 | the layouts yes. The one-thread mix no (`exp/att_mix_single.comp`) |
| Positions shared among 8 threads, then a join | 4.7 + 2.9 = 7.2 as a pair, against 15.7. At position 999: 19.6 against 91, and 134 for the present set | yes |
| The same with 4 or 16 threads | 4: 8.2, and 37.4 at position 999. 16: 7.2, and 14.3 at position 999 | 8. For long contexts 16 is better: `-DCHUNKS=16` in both shaders, `MX` twice the size, 512 groups |
| Token pick in three steps of 64 | 8.9 + 7.8 + 6.5 against 46.5 + 60.9 | yes |
| A layer's four matvecs, going round the 28 layers | 31.4 a layer, against 18.9 when the same layer is read each time | this is what a real token pays |
| The same with more parts a row (32 and 64, or 64 throughout) | 32.2 and 30.3 | no |
| The same with fewer (8 and 16) | 49.5 | no |
| The same with two loads of weights asked for before either is used | 26.2. A token in order 2.46 ms against 2.62. 324 tokens a second against 311 | yes |
| The same with four asked for | 26.6 | no |
| A launch that only reads the next matrix, running beside each matvec with no barrier between | 36.6, and 38.0 reading every 128 bytes | no |
| No barrier at all between launches | a launch that does nothing 0.45 against 1.8 | no: every launch reads what the one before wrote |

Not tried: dropping the qk_rope launch by moving the head norms into att_scores and att_mix.
Shorter sums in qk_rope, att_scores and amax2, which are each a few microseconds above a launch
that does nothing. Several tokens in one submission.

## Constants that would change for Qwen3-4B

Hidden 2560, 36 layers, 32 query heads, 8 key heads, head 128, MLP 9728. Sizes that cost nothing
to pass are in `P` already: hidden size, rows, row counts of q and k, the MLP's width, the number
of logits, log2 of the heads and of the heads that share, M, 1 / hidden size, hidden size / 128.

What is fixed in the sources:

- The row width of a matvec, as `QUADS` (columns / 8) on the compile line, with `PARTS`.
  QUADS / PARTS must be an even whole number. For 4B: 320 for rows of 2560, 512 for `o_proj`,
  1216 for `down_proj`. With 16, 32 and 32 parts a thread makes 20, 16 and 38 loads.
- The parts a reader adds up: 16 in `sum_norm.comp` and `silu.comp`, 32 in `x_add.comp`. They
  must be the `PARTS` of the matvec before them.
- The head size 128: in `qk_rope.comp`, `att_scores.comp` (1 / sqrt(128)) and `att_mix.comp`.
  It is 128 in 4B too.
- The 32 sums of squares and the 8 chunks of the mix. Both can stay.

In the harness: the constants at the top of `qwen-vk.c`, the offsets into the weights, and the
group counts, which follow from them. att_scores would be launched position / 2 + 1 groups.

## What NAK made of them

Mesa commit c9fd3120489a590314d2d15469622edcd15ba9be with `trial/mesa-hopper.patch`,
`NAK_DEBUG=nougpr`. Every program: SLM size 0, Shared size 0, and from `c[0x0]` only word 0.
From `c[0x1]` each reads the two address words of each of its bindings and nothing else.

| Program | Instructions | Encoded words | GPRs | Branch registers | `-DNARROW`: instructions, GPRs |
| --- | --- | --- | --- | --- | --- |
| embed | 37 | 129 | 24 | 0 | 37, 24 |
| matvec_n | 287 | 1004 | 40 | 0 | 587, 40 |
| matvec_o | 251 | 878 | 40 | 0 | 539, 40 |
| matvec_d | 363 | 1270 | 40 | 0 | 795, 40 |
| sum_norm | 103 | 360 | 24 | 0 | 151, 24 |
| qk_rope | 353 | 1235 | 24 | 1 | 778, 32 |
| att_scores | 415 | 1452 | 32 | 0 | 1189, 24 |
| att_mix | 148 | 518 | 32 | 0 | 183, 32 |
| att_join | 112 | 392 | 32 | 0 | 178, 32 |
| x_add | 90 | 315 | 24 | 0 | 186, 24 |
| silu | 130 | 455 | 24 | 0 | 223, 24 |
| amax1 | 604 | 2114 | 24 | 1 | 794, 24 |
| amax2 | 376 | 1316 | 32 | 1 | 699, 32 |

## What was not run

- All numbers here are from Linux through NVK. The set has since run from the unikernel in a
  trust domain, with the same ids: `TODO.md` has those runs and their per-job table.
- Qwen3-4B was not run.
- Only the reference prompt was run, to position 150. The attention launches were timed at
  position 999 with made-up cache contents, but no generation went that far.
- The per-stage comparison on the H100 covers the prompt's 23 positions, and of a matvec's
  partial sums every 4099th, because reading memory back from the card is slow.
- The 0.56 ms between the per-launch sum and a token in order was not tracked down. We did not
  test whether larger pages for the weights would shrink it.
