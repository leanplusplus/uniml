# Turns Hugging Face safetensors (single file or sharded model.safetensors.index.json) of a Qwen3
# model into one flat file of raw tensor data.
#   python3 flatten.py /path/to/Qwen3-0.6B/model.safetensors out.bf16 [layout.txt]
#   python3 flatten.py --config /path/to/config.json /path/to/model.safetensors.index.json out.bf16 [layout.txt]
#   python3 flatten.py --model qwen3-4b /path/to/Qwen3-4B out.bf16 [layout.txt]
# Needs only the Python standard library.
#
# The flat file has no header. The reader knows the architecture, so it knows the order:
#   the token embedding [VOCAB, HIDDEN];
#   then for each layer 0..LAYERS-1: input_layernorm.weight [HIDDEN],
#   q_proj [HEADS * HEAD_DIM, HIDDEN], k_proj [KV_HEADS * HEAD_DIM, HIDDEN],
#   v_proj [KV_HEADS * HEAD_DIM, HIDDEN], o_proj [HIDDEN, HEADS * HEAD_DIM],
#   q_norm.weight [HEAD_DIM], k_norm.weight [HEAD_DIM],
#   post_attention_layernorm.weight [HIDDEN], gate_proj [MLP, HIDDEN],
#   up_proj [MLP, HIDDEN], down_proj [HIDDEN, MLP];
#   then the final norm.weight [HIDDEN].
# Every weight is kept as the two bytes of its bf16 value, little-endian, exactly as stored.
# Matrices are row-major in PyTorch's [out, in] layout. Each tensor is padded with zero bytes to a
# multiple of 4096 bytes, so each starts on a page. q_proj, k_proj and v_proj need no padding and
# so lie back to back as one [(HEADS + 2 * KV_HEADS) * HEAD_DIM, HIDDEN] matrix. gate_proj and
# up_proj do the same as one [2 * MLP, HIDDEN] matrix. The shaders use both facts.
#
# The output embedding (lm_head.weight) is not written. The model ties it to the token embedding.
# This script checks that the two tensors in the source are the same bytes and stops if they are not.
import argparse, hashlib, json, os, struct, sys

PAGE = 4096
PRESETS = {
    "qwen3-0.6b": (28, 1024, 16, 8, 128, 3072, 151936),
    "qwen3-4b":   (36, 2560, 32, 8, 128, 9728, 151936),
    "qwen3-4b-2507": (36, 2560, 32, 8, 128, 9728, 151936),
}

def dims_from_config(path):
    cfg = json.load(open(path))
    return (
        int(cfg["num_hidden_layers"]),
        int(cfg["hidden_size"]),
        int(cfg["num_attention_heads"]),
        int(cfg["num_key_value_heads"]),
        int(cfg["head_dim"]),
        int(cfg["intermediate_size"]),
        int(cfg["vocab_size"]),
    )

def flatten_moe_fp8(src_dir, dst_path, layout_path):
    """Flattens Qwen3-Coder-30B-A3B-Instruct-FP8 into one 4 KiB-aligned file."""
    cfg_path = os.path.join(src_dir, "config.json") if os.path.isdir(src_dir) else os.path.join(os.path.dirname(src_dir), "config.json")
    cfg = json.load(open(cfg_path))
    layers = int(cfg["num_hidden_layers"])
    hidden = int(cfg["hidden_size"])
    q_heads = int(cfg["num_attention_heads"])
    kv_heads = int(cfg["num_key_value_heads"])
    head_dim = int(cfg["head_dim"])
    num_experts = int(cfg["num_experts"])
    moe_mlp = int(cfg["moe_intermediate_size"])
    vocab = int(cfg["vocab_size"])
    q_dim = q_heads * head_dim
    k_dim = kv_heads * head_dim
    if hidden % 128 != 0 or q_dim % 128 != 0 or k_dim % 128 != 0 or moe_mlp % 128 != 0:
        sys.exit("flatten_moe_fp8: all projected dims must be multiples of 128")
    q_blk, k_blk, h_blk, m_blk = q_dim // 128, k_dim // 128, hidden // 128, moe_mlp // 128

    store = SafetensorsStore(src_dir)
    used = set()
    lines = ["%-64s %-18s %-8s %13s %12s" % ("name", "shape", "dtype", "byte offset", "byte length")]
    layer_offsets = {}
    off = 0
    sha = hashlib.sha256()

    def expect_read(name, dtype, shape, elem_bytes):
        if name not in store:
            sys.exit("missing tensor: %s" % name)
        t = store.info(name)
        if t["dtype"] != dtype or t["shape"] != shape:
            sys.exit("%s: expected %s %s, found %s %s" % (name, dtype, shape, t["dtype"], t["shape"]))
        data = store.read(name)
        count = 1
        for d in shape:
            count *= d
        if len(data) != count * elem_bytes:
            sys.exit("%s: wrong byte length %d != %d" % (name, len(data), count * elem_bytes))
        used.add(name)
        return data

    def read_scale_f32(name, shape):
        if name not in store:
            sys.exit("missing tensor: %s" % name)
        t = store.info(name)
        if t["shape"] != shape:
            sys.exit("%s: expected shape %s, found %s" % (name, shape, t["shape"]))
        count = 1
        for d in shape:
            count *= d
        data = store.read(name)
        used.add(name)
        if t["dtype"] == "F32":
            if len(data) != count * 4:
                sys.exit("%s: wrong byte length %d != %d" % (name, len(data), count * 4))
            return data
        if t["dtype"] == "BF16":
            if len(data) != count * 2:
                sys.exit("%s: wrong byte length %d != %d" % (name, len(data), count * 2))
            out_buf = bytearray(count * 4)
            out_buf[2::4] = data[0::2]
            out_buf[3::4] = data[1::2]
            return bytes(out_buf)
        sys.exit("%s: expected F32 or BF16 %s, found %s %s" % (name, shape, t["dtype"], t["shape"]))

    def write_aligned(out, label, shape, dtype, chunks):
        nonlocal off
        start = off
        total = 0
        for c in chunks:
            out.write(c)
            sha.update(c)
            total += len(c)
        pad = b"\0" * (-total % PAGE)
        if pad:
            out.write(pad)
            sha.update(pad)
        off += total + len(pad)
        lines.append("%-64s %-18s %-8s %13d %12d" % (label, "x".join(map(str, shape)), dtype, start, total))
        return start

    try:
        with open(dst_path, "wb") as out:
            emb = expect_read("model.embed_tokens.weight", "BF16", [vocab, hidden], 2)
            write_aligned(out, "model.embed_tokens.weight", [vocab, hidden], "BF16", [emb])
            layer_base = None
            layer_stride = None
            for l in range(layers):
                p = "model.layers.%d." % l
                l_start = off
                if layer_base is None:
                    layer_base = l_start
                cur = {}
                cur["input_norm"] = write_aligned(
                    out, p + "input_layernorm.weight", [hidden], "BF16",
                    [expect_read(p + "input_layernorm.weight", "BF16", [hidden], 2)]) - l_start
                qkv_w = [
                    expect_read(p + "self_attn.q_proj.weight", "F8_E4M3", [q_dim, hidden], 1),
                    expect_read(p + "self_attn.k_proj.weight", "F8_E4M3", [k_dim, hidden], 1),
                    expect_read(p + "self_attn.v_proj.weight", "F8_E4M3", [k_dim, hidden], 1),
                ]
                cur["qkv_proj"] = write_aligned(out, p + "qkv_proj.weight", [q_dim + 2 * k_dim, hidden], "F8_E4M3", qkv_w) - l_start
                qkv_s = [
                    read_scale_f32(p + "self_attn.q_proj.weight_scale_inv", [q_blk, h_blk]),
                    read_scale_f32(p + "self_attn.k_proj.weight_scale_inv", [k_blk, h_blk]),
                    read_scale_f32(p + "self_attn.v_proj.weight_scale_inv", [k_blk, h_blk]),
                ]
                cur["qkv_scale"] = write_aligned(out, p + "qkv_proj.scale", [q_blk + 2 * k_blk, h_blk], "F32", qkv_s) - l_start
                cur["o_proj"] = write_aligned(
                    out, p + "self_attn.o_proj.weight", [hidden, q_dim], "F8_E4M3",
                    [expect_read(p + "self_attn.o_proj.weight", "F8_E4M3", [hidden, q_dim], 1)]) - l_start
                cur["o_scale"] = write_aligned(
                    out, p + "self_attn.o_proj.weight_scale_inv", [h_blk, q_blk], "F32",
                    [read_scale_f32(p + "self_attn.o_proj.weight_scale_inv", [h_blk, q_blk])]) - l_start
                cur["q_norm"] = write_aligned(
                    out, p + "self_attn.q_norm.weight", [head_dim], "BF16",
                    [expect_read(p + "self_attn.q_norm.weight", "BF16", [head_dim], 2)]) - l_start
                cur["k_norm"] = write_aligned(
                    out, p + "self_attn.k_norm.weight", [head_dim], "BF16",
                    [expect_read(p + "self_attn.k_norm.weight", "BF16", [head_dim], 2)]) - l_start
                cur["post_norm"] = write_aligned(
                    out, p + "post_attention_layernorm.weight", [hidden], "BF16",
                    [expect_read(p + "post_attention_layernorm.weight", "BF16", [hidden], 2)]) - l_start
                cur["router"] = write_aligned(
                    out, p + "mlp.gate.weight", [num_experts, hidden], "BF16",
                    [expect_read(p + "mlp.gate.weight", "BF16", [num_experts, hidden], 2)]) - l_start

                gu_w_chunks = []
                gu_s_chunks = []
                dn_w_chunks = []
                dn_s_chunks = []
                for e in range(num_experts):
                    ep = p + "mlp.experts.%d." % e
                    gu_w_chunks.append(expect_read(ep + "gate_proj.weight", "F8_E4M3", [moe_mlp, hidden], 1))
                    gu_w_chunks.append(expect_read(ep + "up_proj.weight", "F8_E4M3", [moe_mlp, hidden], 1))
                    gu_s_chunks.append(read_scale_f32(ep + "gate_proj.weight_scale_inv", [m_blk, h_blk]))
                    gu_s_chunks.append(read_scale_f32(ep + "up_proj.weight_scale_inv", [m_blk, h_blk]))
                    dn_w_chunks.append(expect_read(ep + "down_proj.weight", "F8_E4M3", [hidden, moe_mlp], 1))
                    dn_s_chunks.append(read_scale_f32(ep + "down_proj.weight_scale_inv", [h_blk, m_blk]))
                cur["exp_gateup"] = write_aligned(out, p + "experts_gateup.weight", [num_experts, 2 * moe_mlp, hidden], "F8_E4M3", gu_w_chunks) - l_start
                cur["exp_gateup_scale"] = write_aligned(out, p + "experts_gateup.scale", [num_experts, 2 * m_blk, h_blk], "F32", gu_s_chunks) - l_start
                cur["exp_down"] = write_aligned(out, p + "experts_down.weight", [num_experts, hidden, moe_mlp], "F8_E4M3", dn_w_chunks) - l_start
                cur["exp_down_scale"] = write_aligned(out, p + "experts_down.scale", [num_experts, h_blk, m_blk], "F32", dn_s_chunks) - l_start
                stride = off - l_start
                if layer_stride is None:
                    layer_stride = stride
                    layer_offsets = cur
                elif stride != layer_stride or cur != layer_offsets:
                    sys.exit("layer %d layout mismatch vs layer 0" % l)

            final_norm_at = write_aligned(
                out, "model.norm.weight", [hidden], "BF16",
                [expect_read("model.norm.weight", "BF16", [hidden], 2)])
            lm_head_at = write_aligned(
                out, "lm_head.weight", [vocab, hidden], "BF16",
                [expect_read("lm_head.weight", "BF16", [vocab, hidden], 2)])

        left = sorted(set(store.keys()) - used)
        if left:
            sys.exit("tensors in the source file that the flat file leaves out: %s" % left)
    finally:
        store.close()

    lines.append("")
    lines.append("total bytes: %d" % off)
    lines.append("sha256: %s" % sha.hexdigest())
    lines.append("layerBaseBytes: %d" % layer_base)
    lines.append("layerStrideBytes: %d" % layer_stride)
    lines.append("finalNormByteOff: %d" % final_norm_at)
    lines.append("lmHeadByteOff: %d" % lm_head_at)
    for k, v in layer_offsets.items():
        lines.append("off.%s: %d bytes (%d words)" % (k, v, v // 4))
    lines.append("each tensor is padded with zero bytes to a multiple of %d" % PAGE)
    text = "\n".join(lines) + "\n"
    sys.stdout.write(text)
    if layout_path:
        open(layout_path, "w").write(text)

def wanted(dims):
    """The tensors in file order, as (name in the safetensors file, shape)."""
    layers, hidden, heads, kv_heads, head_dim, mlp, vocab = dims
    yield "model.embed_tokens.weight", [vocab, hidden]
    for l in range(layers):
        p = "model.layers.%d." % l
        yield p + "input_layernorm.weight", [hidden]
        yield p + "self_attn.q_proj.weight", [heads * head_dim, hidden]
        yield p + "self_attn.k_proj.weight", [kv_heads * head_dim, hidden]
        yield p + "self_attn.v_proj.weight", [kv_heads * head_dim, hidden]
        yield p + "self_attn.o_proj.weight", [hidden, heads * head_dim]
        yield p + "self_attn.q_norm.weight", [head_dim]
        yield p + "self_attn.k_norm.weight", [head_dim]
        yield p + "post_attention_layernorm.weight", [hidden]
        yield p + "mlp.gate_proj.weight", [mlp, hidden]
        yield p + "mlp.up_proj.weight", [mlp, hidden]
        yield p + "mlp.down_proj.weight", [hidden, mlp]
    yield "model.norm.weight", [hidden]

class SafetensorsStore:
    """Reads tensors from either a single .safetensors file or a sharded .index.json."""
    def __init__(self, path):
        if os.path.isdir(path):
            idx = os.path.join(path, "model.safetensors.index.json")
            single = os.path.join(path, "model.safetensors")
            path = idx if os.path.exists(idx) else single
        self.files = {}
        self.meta = {}
        if path.endswith(".index.json"):
            base_dir = os.path.dirname(os.path.abspath(path))
            index = json.load(open(path))
            shards = sorted(set(index["weight_map"].values()))
            for shard in shards:
                self._load_shard(os.path.join(base_dir, shard))
        else:
            self._load_shard(path)

    def _load_shard(self, path):
        f = open(path, "rb")
        n = struct.unpack("<Q", f.read(8))[0]
        head = json.loads(f.read(n))
        base = 8 + n
        self.files[path] = f
        for name, info in head.items():
            if name == "__metadata__":
                continue
            if name in self.meta:
                sys.exit("duplicate tensor %s across shards" % name)
            self.meta[name] = (f, base, info)

    def __contains__(self, name):
        return name in self.meta

    def keys(self):
        return self.meta.keys()

    def info(self, name):
        return self.meta[name][2]

    def read(self, name):
        f, base, info = self.meta[name]
        a, b = info["data_offsets"]
        f.seek(base + a)
        return f.read(b - a)

    def close(self):
        for f in self.files.values():
            f.close()

def main():
    ap = argparse.ArgumentParser(description="Flatten Qwen3 safetensors into one 4 KiB-aligned bf16 file.")
    ap.add_argument("--config", help="Hugging Face config.json for model dimensions")
    ap.add_argument("--model", choices=sorted(list(PRESETS) + ["qwen3-coder-30b-a3b-fp8"]), help="Built-in model preset (default: qwen3-0.6b)")
    ap.add_argument("src", help="Path to model.safetensors, model.safetensors.index.json, or model directory")
    ap.add_argument("dst", help="Output .bf16/.fp8 file path")
    ap.add_argument("layout", nargs="?", help="Optional layout summary file path")
    args = ap.parse_args()

    if args.config and args.model:
        sys.exit("pass at most one of --config and --model")
    if args.model == "qwen3-coder-30b-a3b-fp8":
        return flatten_moe_fp8(args.src, args.dst, args.layout)
    if args.config:
        dims = dims_from_config(args.config)
    elif args.model:
        dims = PRESETS[args.model]
    else:
        dims = PRESETS["qwen3-0.6b"]

    store = SafetensorsStore(args.src)
    try:
        # Tied output embedding if identical; otherwise append lm_head.weight after model.norm.weight.
        untied = False
        if "lm_head.weight" in store:
            same = hashlib.sha256(store.read("lm_head.weight")).digest() == \
                   hashlib.sha256(store.read("model.embed_tokens.weight")).digest()
            if same:
                tied = "lm_head.weight is in the source file and is byte for byte the token embedding"
            else:
                untied = True
                tied = "lm_head.weight is untied and appended after model.norm.weight"
        else:
            tied = "lm_head.weight is not in the source file: the token embedding is the only copy"

        used = set()
        lines = ["%-52s %-14s %12s %12s" % ("name", "shape", "byte offset", "byte length")]
        lm_head_off = 0
        with open(args.dst, "wb") as out:
            sha = hashlib.sha256()
            off = 0
            tensor_list = list(wanted(dims))
            if untied:
                tensor_list.append(("lm_head.weight", [dims[6], dims[1]]))
            for name, shape in tensor_list:
                if name not in store:
                    sys.exit("missing tensor: %s" % name)
                t = store.info(name)
                if t["dtype"] != "BF16" or t["shape"] != shape:
                    sys.exit("%s: expected BF16 %s, found %s %s" % (name, shape, t["dtype"], t["shape"]))
                data = store.read(name)
                count = 1
                for d in shape:
                    count *= d
                if len(data) != 2 * count:
                    sys.exit("%s: wrong length" % name)
                if name == "lm_head.weight":
                    lm_head_off = off
                pad = b"\0" * (-len(data) % PAGE)
                out.write(data); out.write(pad)
                sha.update(data); sha.update(pad)
                lines.append("%-52s %-14s %12d %12d" % (name, "x".join(map(str, shape)), off, len(data)))
                off += len(data) + len(pad)
                used.add(name)

        left = sorted(set(store.keys()) - used - (set() if untied else {"lm_head.weight"}))
        if left:
            sys.exit("tensors in the source file that the flat file leaves out: %s" % left)
    finally:
        store.close()

    lines.append("")
    lines.append("total bytes: %d" % off)
    lines.append("sha256: %s" % sha.hexdigest())
    if untied:
        lines.append("lmHeadByteOff: %d" % lm_head_off)
    lines.append(tied)
    lines.append("each tensor is padded with zero bytes to a multiple of %d" % PAGE)
    text = "\n".join(lines) + "\n"
    sys.stdout.write(text)
    if args.layout:
        open(args.layout, "w").write(text)

if __name__ == "__main__":
    main()
