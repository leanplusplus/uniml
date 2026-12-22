# Reference run with PyTorch: greedy decoding, token ids printed, tokens a second measured.
import sys, time, json, torch
from transformers import AutoTokenizer, AutoModelForCausalLM
path, new = sys.argv[1], int(sys.argv[2])
tok = AutoTokenizer.from_pretrained(path)
model = AutoModelForCausalLM.from_pretrained(path, torch_dtype=torch.bfloat16).cuda().eval()
prompt = "Explain in three sentences why the sky is blue."
text = tok.apply_chat_template([{"role": "user", "content": prompt}], tokenize=False, add_generation_prompt=True, enable_thinking=False)
ids = tok(text, return_tensors="pt").input_ids.cuda()
out = {}
with torch.no_grad():
    for run in range(3):
        torch.cuda.synchronize(); t = time.time()
        gen = model.generate(ids, max_new_tokens=new, min_new_tokens=new, do_sample=False)
        torch.cuda.synchronize(); dt = time.time() - t
        out[f"run{run}_tok_per_s"] = round(new / dt, 1)
out["prompt_ids"] = ids[0].tolist()
out["new_ids"] = gen[0, ids.shape[1]:].tolist()
out["text"] = tok.decode(gen[0, ids.shape[1]:])
out["vram_mb"] = torch.cuda.max_memory_allocated() // 2**20
print(json.dumps(out))
