# Reference token ids for the tokenizer written in Lean to match.
# Runs in the reference VM, where the Hugging Face files of Qwen/Qwen3-0.6B are.
#   python tok-ref.py /path/to/Qwen3-0.6B > tok-ref.json
# Output: a JSON list of {"text": ..., "ids": [...]}. No special tokens are added by the
# tokenizer itself. The ones in the chat strings are written out in the text, as a prompt has them.
import sys, json
from transformers import AutoTokenizer

tok = AutoTokenizer.from_pretrained(sys.argv[1])

chat = "<|im_start|>user\n%s<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"

texts = [
    # Plain English.
    "",
    "a",
    "Hello",
    "Hello, world!",
    "The quick brown fox jumps over the lazy dog.",
    "Explain in three sentences why the sky is blue.",
    "It's a dog's life, isn't it? They're here; we've gone.",
    "MiXeD cAsE and ALLCAPS and lowercase",
    "e.g. i.e. etc. Mr. Smith vs. Dr. Jones",
    # Punctuation.
    "!!! ??? ... --- ___ *** ((())) [[]] {{}}",
    "\"double\" 'single' `back` \u201ccurly\u201d \u2018curly\u2019",
    "a,b;c:d/e\\f|g&h^i%j$k#l@m~n",
    "wait... what?! no-way; yes/no (maybe) [sic] {x}",
    # Numbers.
    "0 1 2 3 10 42 100 1000 65536 4294967296",
    "3.14159 2.71828 -1 +1 1e6 1E-6 0x1F 0b1010 1,000,000",
    "2026-12-02 20:19:05 +0100",
    "12345678901234567890123456789012345678901234567890",
    "1/2 3/4 50% $9.99 #1 No.7",
    # Spaces.
    " leading space",
    "trailing space ",
    "  two leading and two trailing  ",
    "double  space  between  words",
    "many     spaces          here",
    " ",
    "   ",
    "                ",
    # Newlines and tabs.
    "\n",
    "\n\n",
    "\n\n\n\n",
    "line one\nline two\nline three",
    "paragraph one\n\nparagraph two\n\n\nparagraph three",
    "windows\r\nline\r\nends",
    "\tone tab",
    "col1\tcol2\tcol3\n1\t2\t3",
    "mixed \t \n \t\t\n  \n end",
    "ends with newline\n",
    " \n",
    # CJK and other scripts.
    "\u4f60\u597d\uff0c\u4e16\u754c\uff01",
    "\u4eca\u5929\u5929\u6c14\u600e\u4e48\u6837\uff1f\u6211\u60f3\u53bb\u516c\u56ed\u6563\u6b65\u3002",
    "\u3053\u3093\u306b\u3061\u306f\u4e16\u754c\u3002\u30ab\u30bf\u30ab\u30ca\u3082\u3042\u308b\u3002",
    "\uc548\ub155\ud558\uc138\uc694 \uc138\uacc4",
    "English \u4e2d\u6587 mixed \u65e5\u672c\u8a9e text 123",
    "\u041f\u0440\u0438\u0432\u0435\u0442, \u043c\u0438\u0440! \u039a\u03b1\u03bb\u03b7\u03bc\u03ad\u03c1\u03b1 \u03ba\u03cc\u03c3\u03bc\u03b5",
    "\u0645\u0631\u062d\u0628\u0627 \u0628\u0627\u0644\u0639\u0627\u0644\u0645 \u05e9\u05dc\u05d5\u05dd \u05e2\u05d5\u05dc\u05dd",
    "\u0928\u092e\u0938\u094d\u0924\u0947 \u0926\u0941\u0928\u093f\u092f\u093e \u0e2a\u0e27\u0e31\u0e2a\u0e14\u0e35\u0e0a\u0e32\u0e27\u0e42\u0e25\u0e01",
    # Emoji and symbols.
    "\U0001F600",
    "I \u2764\ufe0f pizza \U0001F355 and \U0001F680 rockets!",
    "\U0001F468\u200d\U0001F469\u200d\U0001F467\u200d\U0001F466 family \U0001F44D\U0001F3FD thumbs \U0001F1EB\U0001F1F7 flag",
    "\u2192 \u2190 \u2191 \u2193 \u2264 \u2265 \u2260 \u221e \u03c0 \u221a2 \u00b1 \u00d7 \u00f7 \u00b0C \u20ac \u00a3 \u00a5",
    # Accented Latin, in composed and decomposed form.
    "caf\u00e9 na\u00efve r\u00e9sum\u00e9 pi\u00f1ata \u00fcber stra\u00dfe fa\u00e7ade",
    "cafe\u0301 nai\u0308ve (combining marks)",
    "\u00c5ngstr\u00f6m \u0141\u00f3d\u017a \u010cesk\u00e9 Bud\u011bjovice Tr\u1ea7n H\u01b0ng \u0110\u1ea1o",
    # Code.
    "def f(x):\n    return x * 2 + 1\n\nprint(f(3))",
    "for (int i = 0; i < n; i++) {\n\tsum += a[i];\n}",
    "theorem foo (n : Nat) : n + 0 = n := by simp",
    "{\"key\": [1, 2.5, null, true], \"nested\": {\"a\": \"b\"}}",
    "SELECT * FROM users WHERE id = 42; -- comment",
    "https://example.com/path/to/page?query=1&other=two#frag",
    "user@example.com C:\\Windows\\System32 /usr/local/bin ~/.config",
    "<div class=\"a\">text &amp; more</div><!-- note -->",
    "snake_case camelCase PascalCase kebab-case SCREAMING_SNAKE",
    # The chat template and its special tokens.
    chat % "Hello",
    chat % "Explain in three sentences why the sky is blue.",
    "<|im_start|>system\nYou are a helpful assistant.<|im_end|>\n<|im_start|>user\nHi  there\n<|im_end|>\n<|im_start|>assistant\n",
    "<|im_start|>user\nWhat is 2+2?<|im_end|>\n<|im_start|>assistant\n<think>\nSimple sum.\n</think>\n\n4<|im_end|>\n",
    "<|endoftext|>",
    "<|im_start|><|im_end|><|endoftext|><think></think>",
    "text<|im_end|>text <|im_start|> text",
    "<tool_call>\n{\"name\": \"f\", \"arguments\": {}}\n</tool_call><tool_response>ok</tool_response>",
    "<|im_start| > not special <|im_end |> <think > < /think> <|unknown|>",
    "<|vision_start|><|image_pad|><|vision_end|><|fim_prefix|>a<|fim_suffix|>b<|fim_middle|>",
    # One very long word, and odd bytes.
    "Pneumonoultramicroscopicsilicovolcanoconiosis" * 4,
    "a" * 300,
    "antidisestablishmentarianism's supercalifragilisticexpialidocious",
    "\u00a0non\u00a0breaking\u00a0space\u3000ideographic\u2003em\u200bzero",
    "\x00\x01\x1f\x7f control bytes",
]

out = [{"text": t, "ids": tok(t, add_special_tokens=False).input_ids} for t in texts]
json.dump(out, sys.stdout, ensure_ascii=True, indent=0)
