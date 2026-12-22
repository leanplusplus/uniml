# Reference values for every stage of the forward pass, for qwen-vk's --check.
# Runs in the reference VM with PyTorch on the processor, in 32-bit floats.
#   python ref-dump.py /path/to/Qwen3-0.6B ../ref-0.6B.json ref-dump.bin ref-dump.json
#
# It computes the forward pass twice. Once with the Hugging Face model, as the truth. Once by hand
# from the weights, in the same steps as the shaders, so that every intermediate value has a name.
# The two must agree (the script stops if they do not), and the second is what gets written.
#
# ref-dump.bin is 32-bit little-endian floats, one record for each prompt position p = 0..P-1.
# P is the number of prompt tokens. A record is, in order:
#   emb     [1024]     the token's embedding
#   then for each layer 0..27:
#     xn1   [1024]     input_layernorm(x)
#     qkv   [4096]     q_proj (2048), k_proj (1024), v_proj (1024) of xn1
#     qr    [2048]     q after q_norm and RoPE
#     kr    [1024]     k after k_norm and RoPE
#     sc    [16 * P]   attention scores before softmax, sc[t * 16 + head] for t <= p, zero after
#     att   [2048]     attention output, 16 heads of 128, before o_proj
#     xa    [1024]     x after the attention residual
#     xn2   [1024]     post_attention_layernorm(xa)
#     hm    [3072]     silu(gate_proj(xn2)) * up_proj(xn2)
#     xo    [1024]     x after the MLP residual
#   xf      [1024]     the final norm of x
#   logits  [151936]
# ref-dump.json holds P, the prompt ids, the argmax of the logits at every position, the ids that
# greedy decoding gives in 32-bit floats (128 of them) with how many agree with the ids in
# ref-0.6B.json, which were made in bf16 on the card, and the rotation table for qk_rope.comp.
import sys, json, math, torch
from transformers import AutoModelForCausalLM

path, ref_json, out_bin, out_json = sys.argv[1:5]
ref = json.load(open(ref_json))
ids = ref["prompt_ids"]
P = len(ids)

torch.manual_seed(0)
model = AutoModelForCausalLM.from_pretrained(path, dtype=torch.float32).eval()
cfg = model.config
L, H, NH, NKV, HD = cfg.num_hidden_layers, cfg.hidden_size, cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim
assert (L, H, NH, NKV, HD, cfg.intermediate_size, cfg.vocab_size) == (28, 1024, 16, 8, 128, 3072, 151936)
assert cfg.rms_norm_eps == 1e-6 and cfg.rope_theta == 1000000 and cfg.hidden_act == "silu"
assert model.lm_head.weight is model.model.embed_tokens.weight or \
    torch.equal(model.lm_head.weight, model.model.embed_tokens.weight)
sd = model.state_dict()

def rms(x, g, eps=1e-6):
    return x * torch.rsqrt(x.pow(2).mean(-1, keepdim=True) + eps) * g

# The 64 rotation speeds, in radians a position, as Hugging Face computes them in 32-bit floats.
inv = 1.0 / (cfg.rope_theta ** (torch.arange(0, HD, 2, dtype=torch.float32) / HD))
# The same as fractions of a turn scaled by 2^32, rounded: the table the qk_rope shader is given.
rope_turns = [int(round(float(v) / (2 * math.pi) * 2 ** 32)) for v in inv.double()]

def rope(x, pos):
    # x: [P, heads, 128]. The first half pairs with the second half, as Hugging Face does it.
    ang = pos[:, None].float() * inv[None, :]
    c, s = torch.cat([ang.cos(), ang.cos()], -1)[:, None, :], torch.cat([ang.sin(), ang.sin()], -1)[:, None, :]
    rot = torch.cat([-x[..., HD // 2:], x[..., :HD // 2]], -1)
    return x * c + rot * s

rec = {}
with torch.no_grad():
    t = torch.tensor([ids])
    hf = model(t, output_hidden_states=True)
    pos = torch.arange(P)
    x = sd["model.embed_tokens.weight"][ids]
    rec["emb"] = x.clone()
    worst = 0.0
    for l in range(L):
        p = "model.layers.%d." % l
        xn1 = rms(x, sd[p + "input_layernorm.weight"])
        q = xn1 @ sd[p + "self_attn.q_proj.weight"].T
        k = xn1 @ sd[p + "self_attn.k_proj.weight"].T
        v = xn1 @ sd[p + "self_attn.v_proj.weight"].T
        qr = rope(rms(q.view(P, NH, HD), sd[p + "self_attn.q_norm.weight"]), pos)
        kr = rope(rms(k.view(P, NKV, HD), sd[p + "self_attn.k_norm.weight"]), pos)
        vv = v.view(P, NKV, HD)
        # sc[p, t, h] = qr[p, h] . kr[t, h // 2] / sqrt(128)
        kx = kr.repeat_interleave(NH // NKV, dim=1)
        vx = vv.repeat_interleave(NH // NKV, dim=1)
        sc = torch.einsum("phd,thd->pth", qr, kx) / math.sqrt(HD)
        mask = (pos[None, :] <= pos[:, None])[:, :, None]
        w = torch.softmax(sc.masked_fill(~mask, float("-inf")), dim=1)
        att = torch.einsum("pth,thd->phd", w, vx).reshape(P, NH * HD)
        xa = x + att @ sd[p + "self_attn.o_proj.weight"].T
        xn2 = rms(xa, sd[p + "post_attention_layernorm.weight"])
        g = xn2 @ sd[p + "mlp.gate_proj.weight"].T
        u = xn2 @ sd[p + "mlp.up_proj.weight"].T
        hm = torch.nn.functional.silu(g) * u
        xo = xa + hm @ sd[p + "mlp.down_proj.weight"].T
        rec[l] = dict(xn1=xn1, qkv=torch.cat([q, k, v], -1), qr=qr.reshape(P, -1), kr=kr.reshape(P, -1),
                      sc=sc.masked_fill(~mask, 0.0).reshape(P, P * NH), att=att, xa=xa, xn2=xn2, hm=hm, xo=xo)
        x = xo
        # Hugging Face gives the last layer's hidden state with the final norm already applied.
        mine = x if l < L - 1 else rms(x, sd["model.norm.weight"])
        d = (mine - hf.hidden_states[l + 1][0]).abs().max().item()
        worst = max(worst, d / hf.hidden_states[l + 1][0].abs().max().item())
    xf = rms(x, sd["model.norm.weight"])
    logits = xf @ sd["model.embed_tokens.weight"].T
    dl = (logits - hf.logits[0]).abs().max().item()
    print("by hand against Hugging Face: worst hidden state difference %.3g of the largest value, logits differ by at most %.3g" % (worst, dl), file=sys.stderr)
    assert worst < 1e-4 and dl < 1e-2
    assert torch.equal(logits.argmax(-1), hf.logits[0].argmax(-1))

    with open(out_bin, "wb") as f:
        for p_ in range(P):
            parts = [rec["emb"][p_]]
            for l in range(L):
                r = rec[l]
                parts += [r[n][p_] for n in ("xn1", "qkv", "qr", "kr", "sc", "att", "xa", "xn2", "hm", "xo")]
            parts += [xf[p_], logits[p_]]
            f.write(torch.cat([a.reshape(-1) for a in parts]).numpy().astype("<f4").tobytes())

    new = len(ref["new_ids"])
    gen = model.generate(t, max_new_tokens=new, min_new_tokens=new, do_sample=False)[0, P:].tolist()
    agree = 0
    while agree < new and gen[agree] == ref["new_ids"][agree]:
        agree += 1
    print("greedy in 32-bit floats: the first %d of %d ids agree with the bf16 reference" % (agree, new), file=sys.stderr)
    json.dump({"P": P, "prompt_ids": ids, "argmax": logits.argmax(-1).tolist(), "fp32_new_ids": gen,
               "fp32_agrees_with_bf16_reference": agree, "rope_turns": rope_turns,
               "record_floats": 1024 + L * (1024 + 4096 + 2048 + 1024 + 16 * P + 2048 + 1024 + 1024 + 3072 + 1024) + 1024 + 151936},
              open(out_json, "w"))
