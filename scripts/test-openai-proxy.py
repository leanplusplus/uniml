#!/usr/bin/env python3
"""Self-test suite for scripts/openai-proxy.py and scripts/os-server.py.

Covers:
  1. RFC 9180 HPKE Base compatibility against Tls/hpke.txt (Uniml/Proof.lean).
  2. Structured multi-turn 'o' binary encoding (flags=0x09) and os.html (0x01).
  3. OpenAI content-part arrays, tool messages, tools injection, Qwen3 <tool_call>
     parsing, stop sequences, NFC normalization, and context budget trimming.
  4. Native Python Intel TDX Quote v4 verifier (valid chain + negative tests).
  5. Native Python NVIDIA H100 SPDM P-384 verifier (pinned L1->L2->L3 check,
     valid synthetic chain + negative tests).
  6. End-to-end local harness: mock gpu-boot TCP server + real scripts/os-server.py
     + real scripts/openai-proxy.py (--skip-tdx-quote --allow-ordinary), covering
     /health, /v1/models, multi-turn stream=false, SSE stream=true with usage,
     tools/<tool_call>, tampered answer HTTP 502, automatic re-key on key rotation,
     and os.html-compatible flags=0x01 + >64 KiB frame forwarding via os-server.py.
"""
from __future__ import annotations

from datetime import datetime, timedelta, timezone
import hashlib
import importlib.util
import json
import os
import socket
import struct
import subprocess
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.request

from cryptography import x509
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
from cryptography.x509.oid import NameOID

SCRIPTS_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(SCRIPTS_DIR)
PROXY_PATH = os.path.join(SCRIPTS_DIR, "openai-proxy.py")
OS_SERVER_PATH = os.path.join(SCRIPTS_DIR, "os-server.py")
HPKE_VECTORS_PATH = os.path.join(REPO_ROOT, "Tls", "hpke.txt")

QWEN4B_WEIGHTS_HASH = bytes.fromhex("b71487445a0a1b44e70e706c85b6093f082452da0e3748b8b591cdb0c471359f")
QWEN06B_WEIGHTS_HASH = bytes.fromhex("dd0a68846f5c83726e351ebd4407e8206a5c296ac75a5d73ac1f2d1a7cd6a60e")
TEST_TOKENS_HASH = hashlib.sha256(b"mock-tokens").digest()
TEST_FW_HASH = hashlib.sha256(b"mock-fw").digest()


def _load_proxy():
    spec = importlib.util.spec_from_file_location("uniml_openai_proxy", PROXY_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


proxy = _load_proxy()


def _free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def _wait_http(url: str, timeout: float = 10.0) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            with urllib.request.urlopen(url, timeout=1.0) as resp:
                if resp.status == 200:
                    return
        except Exception:
            time.sleep(0.05)
    raise RuntimeError(f"timed out waiting for {url}")


def _http_json(url: str, method: str = "GET", body: dict | None = None) -> tuple[int, dict]:
    data = json.dumps(body).encode("utf-8") if body is not None else None
    headers = {"Content-Type": "application/json"} if data is not None else {}
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=15.0) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8", "replace")
        return exc.code, json.loads(raw) if raw.startswith("{") else {"raw": raw}


def _raw_sig_from_der(der_sig: bytes, coord_size: int) -> bytes:
    r, s = decode_dss_signature(der_sig)
    return r.to_bytes(coord_size, "big") + s.to_bytes(coord_size, "big")


def _push32(v: int) -> bytes:
    return struct.pack("<I", v)


def _encode_statement_v2(
    mode: int,
    challenge: bytes,
    weights: bytes,
    tokens: bytes,
    firmware: bytes,
    gpu_chain_hash: bytes,
    gpu_meas_hash: bytes,
    went: list[int],
    came: list[int],
    text: bytes,
) -> bytes:
    parts = [
        b"UNIMLANS2",
        bytes([mode]),
        challenge,
        weights,
        tokens,
        firmware,
        gpu_chain_hash,
        gpu_meas_hash,
        _push32(len(went)),
        *[struct.pack("<I", t) for t in went],
        _push32(len(came)),
        *[struct.pack("<I", t) for t in came],
        _push32(len(text)),
        text,
    ]
    return b"".join(parts)


def _make_fake_report(report_data: bytes, rtmr1: bytes | None = None) -> bytes:
    buf = bytearray(1024)
    buf[128:192] = report_data
    buf[528:576] = b"\x11" * 48  # MRTD
    if rtmr1 is not None:
        buf[528 + 48 * 5:528 + 48 * 6] = rtmr1
    else:
        buf[528 + 48 * 5:528 + 48 * 6] = b"\x22" * 48
    return bytes(buf)


def _unhex_vec(tok: str) -> bytes:
    return b"" if tok == "-" else bytes.fromhex(tok)


def test_hpke_vectors() -> None:
    # Test against the official OpenSSL vectors shared with Tls/Hpke.lean.
    checked = 0
    with open(HPKE_VECTORS_PATH, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if parts[0] != "hpke":
                continue
            sk, pub, enc, info, aad, ct, want = (_unhex_vec(x) for x in parts[1:8])
            if want[:1] == b"\x01":
                got = proxy.hpke_open(sk, enc, info, aad, ct, recipient_pub=pub)
                assert got == want[1:], f"HPKE vector mismatch on line {checked + 1}"
            else:
                try:
                    proxy.hpke_open(sk, enc, info, aad, ct, recipient_pub=pub)
                except Exception:
                    pass
                else:
                    raise AssertionError(f"HPKE negative vector unexpectedly opened on line {checked + 1}")
            checked += 1
    assert checked >= 10, f"expected >=10 HPKE vectors, got {checked}"

    # Round-trip with uniml's exact INFO_QUESTION and INFO_ANSWER strings.
    r_sk = os.urandom(32)
    r_pub = X25519PrivateKey.from_private_bytes(r_sk).public_key().public_bytes_raw()
    eph = os.urandom(32)
    msg = b"uniml structured roundtrip"
    enc, ct = proxy.hpke_seal(eph, r_pub, proxy.INFO_QUESTION, b"", msg)
    assert proxy.hpke_open(r_sk, enc, proxy.INFO_QUESTION, b"", ct) == msg
    challenge = os.urandom(32)
    enc2, ct2 = proxy.hpke_seal(os.urandom(32), r_pub, proxy.INFO_ANSWER, challenge, msg)
    assert proxy.hpke_open(r_sk, enc2, proxy.INFO_ANSWER, challenge, ct2) == msg
    print(f"[PASS] HPKE compatibility ({checked} Tls/hpke.txt vectors + uniml round-trip)")


def _decode_structured_body(body: bytes) -> tuple[int, int, list[tuple[int, bytes]]]:
    max_new, flags, count = struct.unpack_from("<IBH", body, 0)
    at = 7
    msgs: list[tuple[int, bytes]] = []
    for _ in range(count):
        role, length = struct.unpack_from("<BI", body, at)
        at += 5
        msgs.append((role, body[at:at + length]))
        at += length
    assert at == len(body), "trailing bytes in structured body"
    return max_new, flags, msgs


def test_encoding_and_openai_helpers() -> None:
    # Content-part arrays, developer role, assistant tool_calls, tool role, NFC normalization.
    nfd_user = unicodedata.normalize("NFD", "cafe\u0301")
    tools = [{
        "type": "function",
        "function": {
            "name": "get_weather",
            "description": "Get weather",
            "parameters": {"type": "object", "properties": {"city": {"type": "string"}}, "required": ["city"]},
        },
    }]
    conv = proxy.convert_openai_messages(
        [
            {"role": "developer", "content": "Be brief."},
            {"role": "user", "content": [{"type": "text", "text": "Hi"}, {"type": "text", "text": nfd_user}]},
            {
                "role": "assistant",
                "content": None,
                "tool_calls": [{"id": "c1", "type": "function", "function": {"name": "get_weather", "arguments": '{"city":"NYC"}'}}],
            },
            {"role": "tool", "content": '{"temp":72}'},
        ],
        tools=tools,
    )
    assert conv[0][0] == 0 and "Be brief." in conv[0][1] and "<tools>" in conv[0][1]
    assert conv[1] == (1, "Hi\n" + unicodedata.normalize("NFC", nfd_user))
    assert conv[2][0] == 2 and '<tool_call>\n{"name":"get_weather","arguments":{"city":"NYC"}}\n</tool_call>' == conv[2][1]
    assert conv[3] == (1, '<tool_response>\n{"temp":72}\n</tool_response>')

    # Wire encoding: flags=0x09 (reset + structured)
    wire = proxy.encode_structured_body(256, conv)
    max_new, flags, decoded = _decode_structured_body(wire)
    assert max_new == 256 and flags == 0x09
    assert len(decoded) == 4
    assert decoded[1][0] == 1 and decoded[1][1] == conv[1][1].encode("utf-8")

    # Non-structured os.html format keeps bit 3 clear (flags=0x01)
    os_html_wire = struct.pack("<IB", 128, 0x01) + b"ls -la"
    assert os_html_wire[4] == 0x01 and (os_html_wire[4] & 0x08) == 0

    # Qwen3 tool call parsing
    rem, calls = proxy.parse_qwen_tool_calls(
        'Checking now.\n<tool_call>\n{"name": "get_weather", "arguments": {"city": "Boston"}}\n</tool_call>'
    )
    assert rem == "Checking now."
    assert len(calls) == 1
    assert calls[0]["type"] == "function"
    assert calls[0]["function"]["name"] == "get_weather"
    assert json.loads(calls[0]["function"]["arguments"]) == {"city": "Boston"}

    # Stop sequence truncation
    cut, stopped = proxy.apply_stop_sequences("hello world END ignored", ["STOP", "END"])
    assert cut == "hello world " and stopped is True

    # Context trimming keeps system + latest message
    big_msgs = [(0, "sys")] + [(1 if i % 2 == 0 else 2, "x" * 2000) for i in range(20)] + [(1, "FINAL_Q")]
    trimmed = proxy.trim_messages(big_msgs, max_tokens=2000, max_bytes=12000)
    assert trimmed[0] == (0, "sys") and trimmed[-1] == (1, "FINAL_Q")
    assert len(trimmed) < len(big_msgs)

    # Compact tool schemas drop verbose descriptions while preserving names, types, enums, and required
    verbose_tools = [{
        "type": "function",
        "function": {
            "name": "edit_file",
            "description": "Performs exact edits to files on disk. " + ("Detailed usage guidance and examples. " * 20),
            "parameters": {
                "$schema": "https://json-schema.org/draft/2020-12/schema",
                "type": "object",
                "title": "EditFileArgs",
                "additionalProperties": False,
                "required": ["path", "mode"],
                "properties": {
                    "path": {"type": "string", "description": "Absolute path to the file. " + ("More details here. " * 12)},
                    "mode": {"type": "string", "enum": ["replace", "append"], "description": "How to edit. " + ("Extra note. " * 10)},
                },
            },
        },
    }]
    full_txt = proxy._format_tools_prompt(verbose_tools, compact=False)
    compact_txt = proxy._format_tools_prompt(verbose_tools, compact=True)
    assert len(compact_txt) < len(full_txt) * 0.5, f"expected >50% shrink: {len(compact_txt)} vs {len(full_txt)}"
    assert '"edit_file"' in compact_txt
    assert '"required":["path","mode"]' in compact_txt
    assert '"enum":["replace","append"]' in compact_txt
    assert '"additionalProperties"' not in compact_txt and '"$schema"' not in compact_txt

    # Secondary model wire encoding: flags=0x19 (reset + structured + small)
    small_wire = proxy.encode_structured_body(128, conv, use_small=True)
    s_max, s_flags, _ = _decode_structured_body(small_wire)
    assert s_max == 128 and s_flags == 0x19

    # Qwen3-Coder XML tool prompt, history formatting, and XML <tool_call> parsing
    xml_conv = proxy.convert_openai_messages(
        [
            {"role": "user", "content": "Read foo.txt"},
            {
                "role": "assistant",
                "content": "Reading now.",
                "tool_calls": [{
                    "id": "c_xml",
                    "type": "function",
                    "function": {"name": "write_file", "arguments": '{"path":"a.py","line":42,"ok":true,"tags":["x","y"]}'},
                }],
            },
            {"role": "tool", "content": "done"},
        ],
        tools=tools,
        tool_format="xml",
    )
    assert xml_conv[0][0] == 0
    assert "<function>\n<name>get_weather</name>" in xml_conv[0][1]
    assert "<parameter>\n<name>city</name>\n<type>string</type>\n</parameter>" in xml_conv[0][1]
    assert "<function=example_function_name>" in xml_conv[0][1]
    assert "<function=write_file>\n<parameter=path>\na.py\n</parameter>" in xml_conv[2][1]
    assert "<parameter=line>\n42\n</parameter>" in xml_conv[2][1]
    assert '<parameter=tags>\n["x","y"]\n</parameter>' in xml_conv[2][1]

    xml_out = (
        "Let me edit and read.\n"
        "<tool_call>\n"
        "<function=edit_file>\n"
        "<parameter=path>\n/tmp/demo.py\n</parameter>\n"
        "<parameter=content>\nline1\nline2\n</parameter>\n"
        "<parameter=offset>\n10\n</parameter>\n"
        "<parameter=create>\ntrue\n</parameter>\n"
        "<parameter=meta>\n{\"k\":1}\n</parameter>\n"
        "</function>\n"
        "</tool_call>\n"
        "<tool_call>\n"
        "<function=read_file>\n"
        "<parameter=path>\nREADME.md\n</parameter>\n"
        "</function>\n"
        "</tool_call>"
    )
    xrem, xcalls = proxy.parse_qwen_tool_calls(xml_out)
    assert xrem == "Let me edit and read."
    assert len(xcalls) == 2
    assert xcalls[0]["function"]["name"] == "edit_file"
    args0 = json.loads(xcalls[0]["function"]["arguments"])
    assert args0 == {
        "path": "/tmp/demo.py",
        "content": "line1\nline2",
        "offset": 10,
        "create": True,
        "meta": {"k": 1},
    }
    assert xcalls[1]["function"]["name"] == "read_file"
    assert json.loads(xcalls[1]["function"]["arguments"]) == {"path": "README.md"}

    print("[PASS] Structured encoding, OpenAI message/tool/stop/trim helpers")


def _make_cert(subject_cn: str, key: ec.EllipticCurvePrivateKey, issuer_name: x509.Name, issuer_key: ec.EllipticCurvePrivateKey, *, is_ca: bool) -> x509.Certificate:
    now = datetime.now(timezone.utc)
    subject = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, subject_cn)])
    builder = (
        x509.CertificateBuilder()
        .subject_name(subject)
        .issuer_name(issuer_name)
        .public_key(key.public_key())
        .serial_number(x509.random_serial_number())
        .not_valid_before(now - timedelta(days=1))
        .not_valid_after(now + timedelta(days=30))
        .add_extension(x509.BasicConstraints(ca=is_ca, path_length=None), critical=True)
    )
    return builder.sign(issuer_key, hashes.SHA256() if isinstance(issuer_key.curve, ec.SECP256R1) else hashes.SHA384())


def _build_synthetic_tdx_quote(
    report_data: bytes,
    *,
    td_debug: bool = False,
    rtmr2: bytes | None = None,
    rtmr3: bytes | None = None,
    qe_debug: bool = False,
) -> tuple[bytes, bytes, bytes]:
    root_sk = ec.generate_private_key(ec.SECP256R1())
    inter_sk = ec.generate_private_key(ec.SECP256R1())
    pck_sk = ec.generate_private_key(ec.SECP256R1())
    ak_sk = ec.generate_private_key(ec.SECP256R1())

    root_name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "Test SGX Root")])
    root_cert = _make_cert("Test SGX Root", root_sk, root_name, root_sk, is_ca=True)
    inter_cert = _make_cert("Test PCK Inter", inter_sk, root_cert.subject, root_sk, is_ca=True)
    pck_cert = _make_cert("Test PCK Leaf", pck_sk, inter_cert.subject, inter_sk, is_ca=False)

    pem_chain = (
        pck_cert.public_bytes(serialization.Encoding.PEM)
        + inter_cert.public_bytes(serialization.Encoding.PEM)
        + root_cert.public_bytes(serialization.Encoding.PEM)
    )

    header = bytearray(48)
    struct.pack_into("<HHI", header, 0, 4, 2, 0x81)
    body = bytearray(584)
    if td_debug:
        body[120] = 1
    body[136:184] = b"\xAA" * 48  # MRTD
    body[376:424] = b"\xBB" * 48  # RTMR1
    if rtmr2 is not None:
        body[424:472] = rtmr2
    if rtmr3 is not None:
        body[472:520] = rtmr3
    body[520:584] = report_data
    prefix = bytes(header) + bytes(body)
    quote_sig = _raw_sig_from_der(ak_sk.sign(prefix, ec.ECDSA(hashes.SHA256())), 32)
    ak_xy = ak_sk.public_key().public_bytes(
        serialization.Encoding.X962,
        serialization.PublicFormat.UncompressedPoint,
    )[1:]
    assert len(ak_xy) == 64

    auth = b"qe-auth-data"
    qe_signer = os.urandom(32)
    qe_report = bytearray(384)
    qe_report[48:56] = bytes([0x13 if qe_debug else 0x11] + [0] * 7)
    qe_report[128:160] = qe_signer
    struct.pack_into("<HH", qe_report, 256, 2, 1)
    qe_report[320:352] = hashlib.sha256(ak_xy + auth).digest()
    qe_sig = _raw_sig_from_der(pck_sk.sign(bytes(qe_report), ec.ECDSA(hashes.SHA256())), 32)

    cert_data = (
        struct.pack("<HI", 5, len(pem_chain))
        + pem_chain
    )
    qe_block = (
        struct.pack("<HI", 6, 384 + 64 + 2 + len(auth) + len(cert_data))
        + bytes(qe_report)
        + qe_sig
        + struct.pack("<H", len(auth))
        + auth
        + cert_data
    )
    sig_data = quote_sig + ak_xy + qe_block
    quote = prefix + struct.pack("<I", len(sig_data)) + sig_data
    root_spki = root_sk.public_key().public_bytes(
        serialization.Encoding.DER,
        serialization.PublicFormat.SubjectPublicKeyInfo,
    )
    return quote, root_spki, qe_signer


def _expect_attest_fail(fn, label: str) -> None:
    try:
        fn()
    except proxy.AttestationError:
        return
    raise AssertionError(f"expected AttestationError for: {label}")


def test_tdx_quote_verifier() -> None:
    rd = os.urandom(64)
    quote, root_spki, qe_signer = _build_synthetic_tdx_quote(rd)

    # Positive check against synthetic root & QE signer (including pinned MRTD and RTMR1)
    fields = proxy.verify_tdx_quote(
        quote,
        rd,
        expected_mrtd=b"\xAA" * 48,
        expected_rtmr1=b"\xBB" * 48,
        intel_root_spki=root_spki,
        qe_signer=qe_signer,
    )
    assert fields["MRTD"] == b"\xAA" * 48
    assert fields["RTMR1"] == b"\xBB" * 48

    # Pinned MRTD mismatch (1-bit flip)
    bad_mrtd = bytearray(b"\xAA" * 48)
    bad_mrtd[0] ^= 0x01
    _expect_attest_fail(
        lambda: proxy.verify_tdx_quote(quote, rd, expected_mrtd=bytes(bad_mrtd), intel_root_spki=root_spki, qe_signer=qe_signer),
        "mismatched MRTD",
    )
    # Pinned RTMR1 mismatch (1-bit flip)
    bad_rtmr1 = bytearray(b"\xBB" * 48)
    bad_rtmr1[0] ^= 0x01
    _expect_attest_fail(
        lambda: proxy.verify_tdx_quote(quote, rd, expected_rtmr1=bytes(bad_rtmr1), intel_root_spki=root_spki, qe_signer=qe_signer),
        "mismatched RTMR1",
    )

    # Pinned production Intel Root CA must reject synthetic root
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(quote, rd), "unpinned synthetic root")
    # Truncated
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(quote[:500], rd, intel_root_spki=root_spki, qe_signer=qe_signer), "truncated quote")
    # Bad signature (flip byte in quote signature)
    bad_sig = bytearray(quote)
    bad_sig[636] ^= 0x01
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(bytes(bad_sig), rd, intel_root_spki=root_spki, qe_signer=qe_signer), "bad quote sig")
    # Wrong REPORTDATA
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(quote, os.urandom(64), intel_root_spki=root_spki, qe_signer=qe_signer), "wrong reportdata")
    # Debug TD
    q_dbg, r_dbg, s_dbg = _build_synthetic_tdx_quote(rd, td_debug=True)
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(q_dbg, rd, intel_root_spki=r_dbg, qe_signer=s_dbg), "TD debug bit set")
    # Debug QE
    q_qdbg, r_qdbg, s_qdbg = _build_synthetic_tdx_quote(rd, qe_debug=True)
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(q_qdbg, rd, intel_root_spki=r_qdbg, qe_signer=s_qdbg), "QE debug bit set")
    # Non-zero RTMR2
    q_r2, r_r2, s_r2 = _build_synthetic_tdx_quote(rd, rtmr2=b"\x01" * 48)
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(q_r2, rd, intel_root_spki=r_r2, qe_signer=s_r2), "non-zero RTMR2")
    # Non-zero RTMR3
    q_r3, r_r3, s_r3 = _build_synthetic_tdx_quote(rd, rtmr3=b"\x02" * 48)
    _expect_attest_fail(lambda: proxy.verify_tdx_quote(q_r3, rd, intel_root_spki=r_r3, qe_signer=s_r3), "non-zero RTMR3")

    print("[PASS] Native Python TDX Quote v4 verifier (positive + 8 negative tests)")


def test_nvidia_spdm_verifier() -> None:
    # Verify real pinned NVIDIA L1 -> L2 -> L3 DER certs parse and verify cleanly.
    l1 = x509.load_der_x509_certificate(proxy.NVIDIA_L1_DER)
    l2 = x509.load_der_x509_certificate(proxy.NVIDIA_L2_DER)
    l3 = x509.load_der_x509_certificate(proxy.NVIDIA_L3_DER)
    l1.public_key().verify(l1.signature, l1.tbs_certificate_bytes, ec.ECDSA(l1.signature_hash_algorithm))
    l1.public_key().verify(l2.signature, l2.tbs_certificate_bytes, ec.ECDSA(l2.signature_hash_algorithm))
    l2.public_key().verify(l3.signature, l3.tbs_certificate_bytes, ec.ECDSA(l3.signature_hash_algorithm))

    # Build synthetic P-384 chain L1 -> IK -> AK and SPDM 1.1 MEASUREMENTS transcript.
    root_sk = ec.generate_private_key(ec.SECP384R1())
    ik_sk = ec.generate_private_key(ec.SECP384R1())
    ak_sk = ec.generate_private_key(ec.SECP384R1())
    root_name = x509.Name([x509.NameAttribute(NameOID.COMMON_NAME, "Synth NV Root")])
    root_cert = _make_cert("Synth NV Root", root_sk, root_name, root_sk, is_ca=True)
    ik_cert = _make_cert("Synth IK", ik_sk, root_cert.subject, root_sk, is_ca=True)
    ak_cert = _make_cert("Synth AK", ak_sk, ik_cert.subject, ik_sk, is_ca=False)
    bad_ik_cert = _make_cert("Synth Non-CA IK", ik_sk, root_cert.subject, root_sk, is_ca=False)

    root_der = root_cert.public_bytes(serialization.Encoding.DER)
    card_ders = ik_cert.public_bytes(serialization.Encoding.DER) + ak_cert.public_bytes(serialization.Encoding.DER)
    spdm_chain = struct.pack("<HH", 52 + len(card_ders), 0) + bytes(48) + card_ders
    bad_chain_ders = bad_ik_cert.public_bytes(serialization.Encoding.DER) + ak_cert.public_bytes(serialization.Encoding.DER)
    bad_spdm_chain = struct.pack("<HH", 52 + len(bad_chain_ders), 0) + bytes(48) + bad_chain_ders

    # Single DMTF SHA-384 measurement block
    digest = hashlib.sha384(b"h100-measurement").digest()
    val_hdr = bytes([0x01]) + struct.pack("<H", len(digest))
    blk_val = val_hdr + digest
    block = bytes([1, 0x01]) + struct.pack("<H", len(blk_val)) + blk_val
    req = bytes([0x11, 0xE0, 0x01, 0xFF]) + bytes(33)
    ans = bytes([0x11, 0x60, 0x00, 0x00, 1]) + struct.pack("<I", len(block))[:3] + block + bytes(32) + struct.pack("<H", 0)
    signed_bytes = req + ans
    sig_bytes = _raw_sig_from_der(ak_sk.sign(signed_bytes, ec.ECDSA(hashes.SHA384())), 48)

    chain_hash = hashlib.sha256(spdm_chain).digest()
    meas_hash = hashlib.sha256(signed_bytes + sig_bytes).digest()
    lines = [
        f"gpu-chain: {spdm_chain.hex()}",
        f"gpu-signed: {signed_bytes.hex()}",
        f"gpu-signature: {sig_bytes.hex()}",
    ]

    num_blocks, nonzero = proxy.verify_gpu_evidence(1, chain_hash, meas_hash, lines, anchors=[root_der])
    assert num_blocks == 1 and nonzero == 1

    # Negative: mode=0 rejected when confidential mode required
    _expect_attest_fail(
        lambda: proxy.verify_gpu_evidence(0, bytes(32), bytes(32), [], allow_ordinary=False),
        "mode=0 rejected",
    )
    # Negative: bad chain hash
    _expect_attest_fail(
        lambda: proxy.verify_gpu_evidence(1, bytes(32), meas_hash, lines, anchors=[root_der]),
        "bad chain hash",
    )
    # Negative: bad measurement hash
    _expect_attest_fail(
        lambda: proxy.verify_gpu_evidence(1, chain_hash, bytes(32), lines, anchors=[root_der]),
        "bad meas hash",
    )
    # Negative: tampered signature (with updated meas hash to hit ECDSA check)
    bad_sig = bytearray(sig_bytes)
    bad_sig[0] ^= 0xFF
    bad_sig_b = bytes(bad_sig)
    bad_lines = [
        f"gpu-chain: {spdm_chain.hex()}",
        f"gpu-signed: {signed_bytes.hex()}",
        f"gpu-signature: {bad_sig_b.hex()}",
    ]
    _expect_attest_fail(
        lambda: proxy.verify_gpu_evidence(1, chain_hash, hashlib.sha256(signed_bytes + bad_sig_b).digest(), bad_lines, anchors=[root_der]),
        "tampered AK signature",
    )
    # Negative: intermediate missing BasicConstraints CA=true
    _expect_attest_fail(
        lambda: proxy.verify_gpu_evidence(1, hashlib.sha256(bad_spdm_chain).digest(), meas_hash, [
            f"gpu-chain: {bad_spdm_chain.hex()}",
            f"gpu-signed: {signed_bytes.hex()}",
            f"gpu-signature: {sig_bytes.hex()}",
        ], anchors=[root_der]),
        "intermediate CA=false",
    )

    print("[PASS] Native Python NVIDIA H100 SPDM verifier (pinned L1-L3 + positive + 5 negative tests)")


class MockGpuBoot:
    def __init__(self, port: int) -> None:
        self.port = port
        self.lock = threading.Lock()
        self.rotate_key()
        self.received_os: list[dict] = []
        self.tamper_next = False
        self.wrong_weights_next = False
        self.next_reply_text = "Mock reply."
        self.stop_ev = threading.Event()
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", port))
        self.sock.listen(16)
        self.sock.settimeout(0.2)
        self.thread = threading.Thread(target=self._serve, daemon=True)

    def rotate_key(self) -> None:
        with self.lock:
            self.seal_sk = os.urandom(32)
            self.seal_pub = X25519PrivateKey.from_private_bytes(self.seal_sk).public_key().public_bytes_raw()

    def start(self) -> None:
        self.thread.start()

    def close(self) -> None:
        self.stop_ev.set()
        self.sock.close()
        self.thread.join(timeout=3.0)

    def _serve(self) -> None:
        while not self.stop_ev.is_set():
            try:
                conn, _ = self.sock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._handle, args=(conn,), daemon=True).start()

    def _recv_exact(self, conn: socket.socket, n: int) -> bytes:
        out = bytearray()
        while len(out) < n:
            chunk = conn.recv(n - len(out))
            if not chunk:
                break
            out.extend(chunk)
        return bytes(out)

    def _handle(self, conn: socket.socket) -> None:
        with conn:
            hdr = self._recv_exact(conn, 5)
            if len(hdr) != 5:
                return
            kind = hdr[0:1]
            length = struct.unpack(">I", hdr[1:5])[0]
            body = self._recv_exact(conn, length)
            if len(body) != length:
                return
            resp = self._dispatch(kind, body)
            conn.sendall(resp.encode("utf-8"))

    def _dispatch(self, kind: bytes, body: bytes) -> str:
        with self.lock:
            seal_sk = self.seal_sk
            seal_pub = self.seal_pub
        if kind == b"k":
            ks = b"UNIMLKEY1" + seal_pub + b"\x00" + QWEN4B_WEIGHTS_HASH + TEST_TOKENS_HASH + TEST_FW_HASH + bytes(32) + bytes(32)
            rd = hashlib.sha256(b"UNIMLKEY1" + body).digest() + hashlib.sha256(ks).digest()
            rep = _make_fake_report(rd)
            return f"key-statement: {ks.hex()}\nreport: {rep.hex()}\n"
        if kind == b"o":
            try:
                plain = proxy.hpke_open(seal_sk, body[:32], proxy.INFO_QUESTION, b"", body[32:], recipient_pub=seal_pub)
            except Exception:
                return "refused: sealed question did not open\n"
            challenge = plain[:32]
            reply_pub = plain[32:64]
            qbody = plain[64:]
            max_new, flags = struct.unpack_from("<IB", qbody, 0)
            if flags & 0x08:
                _, _, msgs = _decode_structured_body(qbody)
                self.received_os.append({"len": len(body), "max_new": max_new, "flags": flags, "msgs": msgs})
            else:
                self.received_os.append({"len": len(body), "max_new": max_new, "flags": flags, "raw": qbody[5:]})
            with self.lock:
                reply_text = self.next_reply_text.encode("utf-8")
                tamper = self.tamper_next
                self.tamper_next = False
                wrong_weights = self.wrong_weights_next
                self.wrong_weights_next = False
            went = [151644, 8948, 198, 151645]
            came = [10, 20, 30]
            stmt_challenge = os.urandom(32) if tamper else challenge
            use_small = bool(flags & 0x10)
            weights_hash = QWEN06B_WEIGHTS_HASH if use_small else QWEN4B_WEIGHTS_HASH
            if wrong_weights:
                weights_hash = QWEN4B_WEIGHTS_HASH if use_small else QWEN06B_WEIGHTS_HASH
            stmt = _encode_statement_v2(
                0, stmt_challenge, weights_hash, TEST_TOKENS_HASH, TEST_FW_HASH,
                bytes(32), bytes(32), went, came, reply_text,
            )
            pace = b"pos=7/8192; 4 tokens in"
            enc, ct = proxy.hpke_seal(os.urandom(32), reply_pub, proxy.INFO_ANSWER, challenge, _push32(len(pace)) + pace + stmt)
            rd = hashlib.sha256(challenge + qbody).digest() + hashlib.sha256(stmt).digest()
            rep = _make_fake_report(rd)
            out_lines = []
            if flags & 0x20:
                mid = max(1, len(reply_text) // 2) if reply_text else 0
                parts = [reply_text[:mid], reply_text[mid:]] if mid else [reply_text]
                for seq_i, part in enumerate(parts):
                    aad = challenge + struct.pack("<I", seq_i)
                    cenc, cct = proxy.hpke_seal(os.urandom(32), reply_pub, proxy.INFO_CHUNK, aad, part)
                    blob = bytearray(cenc + cct)
                    if getattr(self, "tamper_chunk_next", False) and seq_i == 0:
                        self.tamper_chunk_next = False
                        blob[-1] ^= 1
                    out_lines.append(f"sealed-chunk: {bytes(blob).hex()}\n")
            out_lines.append(f"sealed-answer: {(enc + ct).hex()}\nreport: {rep.hex()}\n")
            return "".join(out_lines)
        return "not something this takes\n"


def test_e2e_harness() -> None:
    guest_port = _free_port()
    relay_port = _free_port()
    proxy_port = _free_port()
    guest = MockGpuBoot(guest_port)
    guest.start()

    os_server_proc = None
    proxy_proc = None
    try:
        os_server_proc = subprocess.Popen(
            [sys.executable, OS_SERVER_PATH, "--listen", f"127.0.0.1:{relay_port}", "--guest", f"127.0.0.1:{guest_port}", "--quiet"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
        )
        _wait_http(f"http://127.0.0.1:{relay_port}/api/health")

        proxy_proc = subprocess.Popen(
            [
                sys.executable, PROXY_PATH,
                "--listen", f"127.0.0.1:{proxy_port}",
                "--relay", f"http://127.0.0.1:{relay_port}",
                "--expected-small-weights", QWEN06B_WEIGHTS_HASH.hex(),
                "--skip-tdx-quote", "--allow-ordinary", "--quiet",
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
        )
        _wait_http(f"http://127.0.0.1:{proxy_port}/health")

        # 1. /health and /v1/models (dual model: qwen3-4b + qwen3-0.6b)
        st, health = _http_json(f"http://127.0.0.1:{proxy_port}/health")
        assert st == 200 and health["ok"] is True and health["attested"] is True
        assert health["model"] == "qwen3-4b" and health["small_model"] == "qwen3-0.6b"
        assert health["pinned"] == {
            "mrtd": False,
            "rtmr1": False,
            "weights": False,
            "small_weights": True,
            "tokens": False,
            "firmware": False,
        }, health["pinned"]
        st, models = _http_json(f"http://127.0.0.1:{proxy_port}/v1/models")
        assert st == 200 and [m["id"] for m in models["data"]] == ["qwen3-4b", "qwen3-0.6b"]
        st, model_one = _http_json(f"http://127.0.0.1:{proxy_port}/v1/models/qwen3-4b")
        assert st == 200 and model_one["id"] == "qwen3-4b"
        st, model_small = _http_json(f"http://127.0.0.1:{proxy_port}/v1/models/qwen3-0.6b")
        assert st == 200 and model_small["id"] == "qwen3-0.6b"

        # 2. Multi-turn non-streaming completion
        guest.next_reply_text = "Second answer referencing Alice."
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={
                "model": "qwen3-4b",
                "max_tokens": 64,
                "messages": [
                    {"role": "system", "content": "You are helpful."},
                    {"role": "user", "content": "My name is Alice."},
                    {"role": "assistant", "content": "Hi Alice!"},
                    {"role": "user", "content": "What is my name?"},
                ],
            },
        )
        assert st == 200, resp
        assert resp["choices"][0]["message"]["content"] == "Second answer referencing Alice."
        assert resp["choices"][0]["finish_reason"] == "stop"
        assert resp["usage"] == {"prompt_tokens": 4, "completion_tokens": 3, "total_tokens": 7}
        rec = guest.received_os[-1]
        assert rec["flags"] == 0x09 and rec["max_new"] == 64
        assert rec["msgs"] == [
            (0, b"You are helpful."),
            (1, b"My name is Alice."),
            (2, b"Hi Alice!"),
            (1, b"What is my name?"),
        ]

        # 3. Streaming SSE completion with include_usage (cooperative sealed-chunk path, flags=0x29)
        guest.next_reply_text = "Streamed OK."
        req = urllib.request.Request(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            data=json.dumps({
                "model": "qwen3-4b",
                "stream": True,
                "stream_options": {"include_usage": True},
                "messages": [{"role": "user", "content": "Stream test"}],
            }).encode("utf-8"),
            method="POST",
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=15.0) as sresp:
            assert sresp.headers.get("Content-Type", "").startswith("text/event-stream")
            sse_body = sresp.read().decode("utf-8")
        assert guest.received_os[-1]["flags"] == 0x29
        data_lines = [ln[6:] for ln in sse_body.splitlines() if ln.startswith("data: ")]
        assert data_lines[-1] == "[DONE]"
        chunks = [json.loads(ln) for ln in data_lines[:-1]]
        joined = "".join(c["choices"][0]["delta"].get("content", "") for c in chunks if c["choices"])
        assert joined == "Streamed OK."
        assert any(c.get("usage", {}).get("total_tokens") == 7 for c in chunks)

        # 3b. Tampered sealed-chunk rejected before emitting SSE content (HTTP 502)
        guest.next_reply_text = "Should not pass"
        guest.tamper_chunk_next = True
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={"model": "qwen3-4b", "stream": True, "messages": [{"role": "user", "content": "bad chunk"}]},
        )
        assert st == 502, f"expected 502 for tampered sealed-chunk, got {st}: {resp}"

        # 4. Tools request returning Qwen3 <tool_call>
        guest.next_reply_text = '<tool_call>\n{"name":"echo","arguments":{"msg":"ping"}}\n</tool_call>'
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={
                "model": "qwen3-4b",
                "tools": [{"type": "function", "function": {"name": "echo", "parameters": {"type": "object"}}}],
                "messages": [{"role": "user", "content": "Echo ping"}],
            },
        )
        assert st == 200, resp
        assert resp["choices"][0]["finish_reason"] == "tool_calls"
        tcs = resp["choices"][0]["message"]["tool_calls"]
        assert len(tcs) == 1 and tcs[0]["function"]["name"] == "echo"
        assert json.loads(tcs[0]["function"]["arguments"]) == {"msg": "ping"}

        # 5. Tampered sealed-answer (wrong challenge in UNIMLANS2) rejected with HTTP 502
        guest.tamper_next = True
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={"model": "qwen3-4b", "messages": [{"role": "user", "content": "tamper"}]},
        )
        assert st == 502, f"expected 502 for tampered answer, got {st}: {resp}"

        # 5b. Secondary model routing (flags=0x19) and pinned small weights enforcement
        guest.next_reply_text = "Short title"
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={"model": "qwen3-0.6b", "max_tokens": 16, "messages": [{"role": "user", "content": "title?"}]},
        )
        assert st == 200 and resp["model"] == "qwen3-0.6b" and resp["choices"][0]["message"]["content"] == "Short title"
        assert guest.received_os[-1]["flags"] == 0x19

        guest.wrong_weights_next = True
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={"model": "qwen3-0.6b", "max_tokens": 16, "messages": [{"role": "user", "content": "wrong weights"}]},
        )
        assert st == 502, f"expected 502 for wrong small weights hash, got {st}: {resp}"

        # 6. Automatic re-key when mock guest rotates X25519 key
        guest.rotate_key()
        guest.next_reply_text = "After key rotation."
        st, resp = _http_json(
            f"http://127.0.0.1:{proxy_port}/v1/chat/completions",
            method="POST",
            body={"model": "qwen3-4b", "messages": [{"role": "user", "content": "rekey"}]},
        )
        assert st == 200 and resp["choices"][0]["message"]["content"] == "After key rotation."

        # 7. Direct os.html-style 'o' frame (flags=0x01) + >64 KiB frame through os-server.py
        with guest.lock:
            cur_pub = guest.seal_pub
        for label, payload in (("os.html", b"pwd"), ("large-90k", b"A" * 90000)):
            chal = os.urandom(32)
            rsk = os.urandom(32)
            rpub = X25519PrivateKey.from_private_bytes(rsk).public_key().public_bytes_raw()
            qbody = struct.pack("<IB", 64, 0x01) + payload
            enc, ct = proxy.hpke_seal(os.urandom(32), cur_pub, proxy.INFO_QUESTION, b"", chal + rpub + qbody)
            req = urllib.request.Request(
                f"http://127.0.0.1:{relay_port}/api/o",
                data=enc + ct,
                method="POST",
                headers={"Content-Type": "application/octet-stream"},
            )
            with urllib.request.urlopen(req, timeout=15.0) as oresp:
                raw_out = json.loads(oresp.read().decode("utf-8"))["raw"]
            assert "sealed-answer: " in raw_out, f"{label} failed: {raw_out}"
            assert guest.received_os[-1]["flags"] == 0x01
            assert guest.received_os[-1]["raw"] == payload

        print("[PASS] End-to-end harness (mock gpu-boot + os-server.py + openai-proxy.py)")
    finally:
        for proc in (proxy_proc, os_server_proc):
            if proc is not None and proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=5.0)
                except subprocess.TimeoutExpired:
                    proc.kill()
        guest.close()


def main() -> None:
    test_hpke_vectors()
    test_encoding_and_openai_helpers()
    test_tdx_quote_verifier()
    test_nvidia_spdm_verifier()
    test_e2e_harness()
    print("ALL openai-proxy tests PASSED")


if __name__ == "__main__":
    main()
