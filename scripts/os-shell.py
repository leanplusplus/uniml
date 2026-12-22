#!/usr/bin/env python3
"""Interactive sealed & dual-attested CLI terminal for uniml's Confidential LLM OS ('k' / 'o').

    scripts/os-shell.py [--guest 127.0.0.1:5035] [--max-new 256]
                        [--weights FILE] [--tokens FILE] [--firmware-gsp FILE]
                        [--image BOOTX64.EFI] [--firmware OVMF.fd]
                        [--verifier check-quote.mjs] [--gpu-rim FILE]
                        [--allow-ordinary] [--verbose] [--cmd COMMAND ...]

Connects to a running gpu-boot guest, verifies the 'k' attested X25519 sealing key
(TDX quote + NVIDIA H100 P-384 SPDM chain & 64-block measurements, requiring CC mode = 1
unless --allow-ordinary is given), and then runs an interactive multi-turn session using
HPKE-sealed 'o' frames with per-turn verification via scripts/check-answer logic.

Commands inside the shell:
  /reset        Start a fresh OS session on the next turn (sets flags bit 0 = 1)
  /max N        Set max new tokens per turn (default 256)
  /rekey        Re-fetch and re-verify the guest's 'k' attested sealing key
  /help         Show available shell commands
  /quit         Exit
"""
import argparse
import hashlib
import importlib.machinery
import importlib.util
import os
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(SCRIPTS_DIR)


def _load_script(name, path):
    loader = importlib.machinery.SourceFileLoader(name, path)
    spec = importlib.util.spec_from_loader(name, loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


send_fw = _load_script("uniml_send_firmware", os.path.join(SCRIPTS_DIR, "send-firmware"))
check_ans = _load_script("uniml_check_answer", os.path.join(SCRIPTS_DIR, "check-answer"))


def parse_host_port(spec):
    host, _, port_s = spec.rpartition(":")
    return (host or "127.0.0.1"), int(port_s)


def verify_key(host, port, args):
    """Fetches 'k' attested sealing key and checks it with scripts/check-answer."""
    key_challenge = os.urandom(32)
    resp = send_fw.exchange(host, port, b"k" + (32).to_bytes(4, "big") + key_challenge)

    tmp_files = []
    try:
        fd, key_path = tempfile.mkstemp(prefix="uniml-os-key-", suffix=".txt")
        os.close(fd)
        tmp_files.append(key_path)
        with open(key_path, "w") as f:
            f.write(resp)

        cmd = [sys.executable, os.path.join(SCRIPTS_DIR, "check-answer"), "--key", key_challenge.hex(), key_path]
        if not args.allow_ordinary:
            cmd.append("--require-cc")
        if args.weights:
            cmd += ["--weights", args.weights]
        if args.tokens:
            cmd += ["--tokens", args.tokens]
        if args.firmware_gsp:
            cmd += ["--firmware-gsp", args.firmware_gsp]
        if args.image:
            cmd += ["--image", args.image]
        if args.firmware:
            cmd += ["--firmware", args.firmware]
        if args.gpu_rim:
            cmd += ["--gpu-rim", args.gpu_rim]
        if args.verifier:
            fd_q, q_path = tempfile.mkstemp(prefix="uniml-os-kquote-", suffix=".bin")
            os.close(fd_q)
            tmp_files.append(q_path)
            cmd += ["--quote-out", q_path, "--verifier", args.verifier]

        res = subprocess.run(cmd, text=True, capture_output=True)
        if args.verbose or res.returncode != 0:
            if res.stdout:
                sys.stdout.write(res.stdout)
            if res.stderr:
                sys.stderr.write(res.stderr)
            sys.stdout.flush()
        if res.returncode != 0:
            raise RuntimeError("key attestation failed; refusing to send commands")

        key_stmt = send_fw.hex_field(resp, "key-statement")
        if key_stmt is None or len(key_stmt) != 202:
            raise RuntimeError("missing or malformed 202-byte UNIMLKEY1 key-statement")
        ks = check_ans.read_key_statement(key_stmt)
        return ks
    finally:
        for p in tmp_files:
            try:
                os.unlink(p)
            except OSError:
                pass


def verify_os_turn(ans_resp, challenge, question_body, reply_sk, ks, args):
    """Verifies an 'o' sealed answer per turn using check-answer primitives (--require-cc)."""
    lines = ans_resp.splitlines()
    report = check_ans.field(lines, "report")
    quote = check_ans.field(lines, "quote")
    if report is None and quote is None:
        raise RuntimeError("neither report nor quote in answer")

    sealed_answer = check_ans.field(lines, "sealed-answer")
    if sealed_answer is None or len(sealed_answer) < 48:
        preview = " | ".join(lines[:3])
        raise RuntimeError(f"missing or malformed sealed-answer ({preview})")

    plain = check_ans.hpke_open(reply_sk, sealed_answer[:32], check_ans.INFO_ANSWER, challenge, sealed_answer[32:])
    pace_bytes, stmt_bytes = check_ans.read_reply_plain(plain)
    pace = pace_bytes.decode("utf-8", "replace")

    asked = challenge + question_body
    want = hashlib.sha256(asked).digest() + hashlib.sha256(stmt_bytes).digest()

    good = True
    checks_log = []

    def say(ok, what):
        nonlocal good
        good = good and ok
        checks_log.append(f"  {'holds' if ok else 'FAILS'}  {what}")

    for name, r, q in (("report", report, None), ("quote", None, quote)):
        if r is None and q is None:
            continue
        data, _ = check_ans.measurements(r, q)
        say(data == want, f"the {name} carries the hashes of this command and this statement")

    st = check_ans.read_statement(stmt_bytes)
    if st["version"] < 2:
        say(False, "UNIMLANS2 statement required")
    else:
        say(st["challenge"] == challenge, "the statement carries this challenge")
        if ks is not None:
            say(st["mode"] == ks["mode"], "the statement GPU mode matches 'k' key attestation")
            say(st["weights"] == ks["weights"], "the statement weights hash matches 'k' key attestation")
            say(st["tokens"] == ks["tokens"], "the statement tokens hash matches 'k' key attestation")
            say(st["firmware"] == ks["firmware"], "the statement GSP firmware hash matches 'k' key attestation")

    for label, path, value, hasher in (
        ("weights", args.weights, st["weights"], check_ans.sha256_file),
        ("tokenizer", args.tokens, st["tokens"], check_ans.sha256_file),
        ("GSP firmware", args.firmware_gsp, st["firmware"], check_ans.extract_fwimage_sha256),
    ):
        if path:
            say(value is not None and hasher(path) == value, f"the {label} hash is that of {path}")

    require_cc = not args.allow_ordinary
    if st["version"] >= 2:
        # Capture check_gpu_evidence output cleanly unless verbose
        if args.verbose:
            check_ans.check_gpu_evidence(say, st["mode"], st["gpu_chain_hash"], st["gpu_meas_hash"], lines, require_cc, args.gpu_rim)
        else:
            import io, contextlib
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                check_ans.check_gpu_evidence(say, st["mode"], st["gpu_chain_hash"], st["gpu_meas_hash"], lines, require_cc, args.gpu_rim)

    tmp_quote = None
    try:
        if args.verifier:
            fd_q, tmp_quote = tempfile.mkstemp(prefix="uniml-os-quote-", suffix=".bin")
            os.close(fd_q)
        check_ns = argparse.Namespace(
            quote_out=tmp_quote,
            verifier=args.verifier,
            firmware=args.firmware,
            image=args.image,
        )
        if args.verbose:
            check_ans.check_quote_and_measurements(say, report, quote, want, check_ns)
        else:
            import io, contextlib
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                check_ans.check_quote_and_measurements(say, report, quote, want, check_ns)
    finally:
        if tmp_quote:
            try:
                os.unlink(tmp_quote)
            except OSError:
                pass

    if args.verbose:
        for line in checks_log:
            print(line)
    if not good:
        raise RuntimeError("per-turn attestation check FAILED:\n" + "\n".join(checks_log))

    return {
        "text": st["text"].decode("utf-8", "replace"),
        "pace": pace,
        "went": len(st["went"]),
        "came": len(st["came"]),
        "mode": st["mode"],
    }


def run_turn(host, port, ks, cmd_text, max_new, reset, args):
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey

    seal_pub = ks["seal_pub"]
    challenge = os.urandom(32)
    reply_sk = os.urandom(32)
    reply_pub = X25519PrivateKey.from_private_bytes(reply_sk).public_key().public_bytes_raw()
    ephem_sk = os.urandom(32)
    flags = 1 if reset else 0
    question_body = struct.pack("<IB", max_new, flags) + cmd_text.encode("utf-8")
    inner = challenge + reply_pub + question_body
    enc, ct = send_fw.hpke_seal(ephem_sk, seal_pub, check_ans.INFO_QUESTION, b"", inner)
    sealed_req = enc + ct
    ans_resp = send_fw.exchange(host, port, b"o" + len(sealed_req).to_bytes(4, "big") + sealed_req)
    return verify_os_turn(ans_resp, challenge, question_body, reply_sk, ks, args)


def main():
    default_verifier = None
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--guest", default=os.environ.get("UNIML_GUEST", "127.0.0.1:5035"))
    p.add_argument("--max-new", type=int, default=int(os.environ.get("UNIML_NEW", "256")))
    p.add_argument("--weights", default=os.environ.get("UNIML_WEIGHTS"))
    p.add_argument("--tokens", default=os.environ.get("UNIML_TOKENS"))
    p.add_argument("--firmware-gsp", default=os.environ.get("UNIML_FIRMWARE_GSP"))
    p.add_argument("--image", default=os.environ.get("UNIML_IMAGE"))
    p.add_argument("--firmware", default=os.environ.get("UNIML_FIRMWARE"))
    p.add_argument("--verifier", default=os.environ.get("UNIML_VERIFIER", default_verifier if default_verifier and os.path.exists(default_verifier) else None))
    p.add_argument("--gpu-rim", default=os.environ.get("UNIML_GPU_RIM"))
    p.add_argument("--allow-ordinary", action="store_true", help="allow mode=0 ordinary GPU mode (local dev only)")
    p.add_argument("--verbose", action="store_true", help="print full check-answer details every turn")
    p.add_argument("--cmd", action="append", help="run non-interactive command(s) and exit")
    args = p.parse_args()

    host, port = parse_host_port(args.guest)
    print(f"uniml-os: attesting guest at {host}:{port} ({'ordinary allowed' if args.allow_ordinary else 'require-cc'})...")
    ks = verify_key(host, port, args)
    seal_pub = ks["seal_pub"]
    print(
        f"uniml-os: verified seal-pub {seal_pub.hex()[:16]}... | mode={ks['mode']} | "
        f"weights={ks['weights'].hex()[:12]}... | tokens={ks['tokens'].hex()[:12]}..."
    )

    reset_next = True
    max_new = args.max_new

    if args.cmd:
        for cmd_text in args.cmd:
            res = run_turn(host, port, ks, cmd_text, max_new, reset_next, args)
            reset_next = False
            print(f"user@uniml:~$ {cmd_text}")
            print(res["text"])
            print(f"[verified mode={res['mode']} | {res['went']} in, {res['came']} out | {res['pace']}]")
        return

    print("Type commands to send HPKE-sealed ('o'). Commands: /reset, /max N, /rekey, /help, /quit")
    while True:
        try:
            line = input("user@uniml:~$ ")
        except EOFError:
            print()
            break
        except KeyboardInterrupt:
            print()
            continue
        cmd_text = line.strip()
        if not cmd_text:
            continue
        if cmd_text in ("/quit", "/exit"):
            break
        if cmd_text == "/help":
            print("  /reset   reset OS session on next command (flags=1)")
            print("  /max N   set max tokens per turn")
            print("  /rekey   re-fetch and re-verify guest 'k' key")
            print("  /quit    exit")
            continue
        if cmd_text == "/reset":
            reset_next = True
            print("[next turn will reset the OS session]")
            continue
        if cmd_text.startswith("/max "):
            try:
                max_new = int(cmd_text.split(None, 1)[1])
                print(f"[max_new={max_new}]")
            except ValueError:
                print("[invalid integer]")
            continue
        if cmd_text == "/rekey":
            ks = verify_key(host, port, args)
            seal_pub = ks["seal_pub"]
            print(f"[rekeyed seal-pub {seal_pub.hex()[:16]}... mode={ks['mode']}]")
            continue

        try:
            res = run_turn(host, port, ks, cmd_text, max_new, reset_next, args)
            reset_next = False
            print(res["text"])
            print(f"[verified mode={res['mode']} | {res['went']} in, {res['came']} out | {res['pace']}]")
        except Exception as exc:
            print(f"ERROR: {exc}", file=sys.stderr)


if __name__ == "__main__":
    main()
