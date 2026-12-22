#!/usr/bin/env python3
"""Standalone HPKE + dual-attested OpenAI-compatible proxy for uniml (ClaudeVM).

Runs inside a GPU-less client VM (for example, an opencode VM pointing at
--relay http://10.0.2.2:8080) using only the Python standard library and
`cryptography` (zero Node.js dependency).

On every session key fetch ('k') and every chat completion ('o'), this proxy
locally verifies:
  1. Intel TDX Quote v4 (ECDSA P-256 signature chain pinned to Intel's SGX
     Provisioning Certification Root CA, TD QE identity, non-debug TD and QE,
     zero RTMR2/RTMR3, and exact REPORTDATA binding).
  2. NVIDIA H100 Confidential Computing SPDM 1.1 evidence (L1 -> L2 -> L3 ->
     device chain P-384 signatures, BasicConstraints, validity window, raw
     96-byte AK signature over SHA-384(gpu-signed), DMTF measurement blocks,
     and SHA-256 bindings to the statement; requires mode=1 unless
     --allow-ordinary is explicitly passed for local dev).
  3. RFC 9180 HPKE Base sealing (X25519, HKDF-SHA-256, ChaCha20-Poly1305)
     matching Uniml/Proof.lean and scripts/check-answer.

Requests are encoded using GpuBoot.lean's structured multi-turn 'o' format
(flags = 0x09: bit 0 reset, bit 3 structured), keeping HTTP/JSON/OpenAI parsing
completely outside the unikernel TCB.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import hmac
import json
import math
import os
import re
import secrets
import signal
import socket
import struct
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any

# --- Protocol constants (matching Uniml/Proof.lean & docs/verify.js) ---

TAG_ANS2 = b"UNIMLANS2"
TAG_KEY1 = b"UNIMLKEY1"
INFO_QUESTION = b"uniml sealed question v1"
INFO_ANSWER = b"uniml sealed answer v1"
INFO_CHUNK = b"uniml sealed chunk v1"

FLAG_RESET = 0x01
FLAG_STRUCTURED = 0x08
FLAG_SMALL_MODEL = 0x10
STRUCTURED_FLAGS = FLAG_RESET | FLAG_STRUCTURED  # 0x09
STRUCTURED_SMALL_FLAGS = FLAG_RESET | FLAG_STRUCTURED | FLAG_SMALL_MODEL  # 0x19

ROLE_SYSTEM = 0
ROLE_USER = 1
ROLE_ASSISTANT = 2
ROLE_TOOL = 3

MAX_STRUCTURED_MESSAGES = 256
MAX_SEALED_FRAME = 262144
MAX_PROMPT_TOKENS = 28000
MAX_BODY_BYTES = 240 * 1024
MAX_CONTEXT_POS = 32768

KNOWN_MODELS = {
    "b71487445a0a1b44e70e706c85b6093f082452da0e3748b8b591cdb0c471359f": "qwen3-4b",
    "8da964b74d8a8867d89404c3603156eb70d6ade0d64fb946b3f5d9069c8df107": "qwen3-4b-2507",
    "f1f96a35129ca0b4f6eb6d4b5f95e601888d15da854dd44a60a5c4fb9b107d4f": "qwen3-coder-30b-a3b",
    "dd0a68846f5c83726e351ebd4407e8206a5c296ac75a5d73ac1f2d1a7cd6a60e": "qwen3-0.6b",
}

# Intel SGX Provisioning Certification Root CA (SPKI DER, P-256) from docs/verify.js.
INTEL_ROOT_SPKI_DER = bytes.fromhex(
    "3059301306072a8648ce3d020106082a8648ce3d030107034200040ba9c4c0c0c86193a3fe23d6b02cda10a8bbd4e88e48"
    "b4458561a36e705525f567918e2edc88e40d860bd0cc4ee26aacc988e505a953558c453f6b0904ae7394"
)
TD_QE_SIGNER = bytes.fromhex("dc9e2a7c6f948f17474e34a7fc43ed030f7c1563f1babddf6340c82e0e54a8c5")
TD_QE_PRODUCT = 2
TD_QE_FLAGS_MASK = bytes([0xFB] + [0xFF] * 7)
TD_QE_FLAGS_WANTED = bytes([0x11] + [0x00] * 7)

# NVIDIA GH100 built-in certificates (DER, from Uniml/Gpu/SpdmConstants.lean / scripts/check-answer).
NVIDIA_L1_DER = bytes.fromhex(
    "3082020b30820190a00302010202102d3670b1ca100411c1fec0e82a065b54300a06082a8648ce3d0403033035312230"
    "2006035504030c194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e564944"
    "49413020170d3231313130353030303030305a180f39393939313233313233353935395a30353122302006035504030c"
    "194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e56494449413076301006"
    "072a8648ce3d020106052b81040022036200040e4c14a33bf8a5626658db4129607e4cbf4519c4412716f4d0d917c497"
    "8005bdeabeaefd57bc66082d718a4f8b6052e1516ee8a7c422b84de857071bb58fd395bea0cfa1c63ee7c80d6bd63901"
    "d91cbbd187d3857dc16b5cceaf238ff8c27dbda3633061300f0603551d130101ff040530030101ff300e0603551d0f01"
    "01ff040403020106301d0603551d0e041604145785ff83f263cc657d68b73a5bf48d4acbfb495f301f0603551d230418"
    "301680145785ff83f263cc657d68b73a5bf48d4acbfb495f300a06082a8648ce3d04030303690030660231008f785337"
    "4c04ac29055a4fef12d2c3bdbbdecf5460a913d77f238d884fb93751438b491feabc9ca754e0f5bd02955dfd023100be"
    "118e79598a0306fb36c0f007d46c382db73050df1009f7fc6c5995e19c63091af85974cb14704a8db7e77864815b00"
)
NVIDIA_L2_DER = bytes.fromhex(
    "3082028a30820210a00302010202104c255ede3bd001bf3f4a3b605fca898a300a06082a8648ce3d0403033035312230"
    "2006035504030c194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e564944"
    "49413020170d3232303131323030303030305a180f39393939313233313233353935395a303d311e301c06035504030c"
    "154e5649444941204748313030204964656e74697479311b3019060355040a0c124e564944494120436f72706f726174"
    "696f6e3076301006072a8648ce3d020106052b8104002203620004fa983eb4352e20b95920b939c20db660427d3a1e9c"
    "c8f72cbf722f81159c5782de64ad694c2a100c8a65674138aac2c6dc6d38a71b1b321c5baa48b3f69aa54d5dabb6e560"
    "4a622a9d26245358d65ec3d2f6854b08613c5512e5d49beac8ec54a381da3081d7300f0603551d130101ff0405300301"
    "01ff300e0603551d0f0101ff040403020106303b0603551d1f043430323030a02ea02c862a687474703a2f2f63726c2e"
    "6e6469732e6e76696469612e636f6d2f63726c2f6c312d726f6f742e63726c303706082b06010505070101042b302930"
    "2706082b06010505073001861b687474703a2f2f6f6373702e6e6469732e6e76696469612e636f6d301d0603551d0e04"
    "1604140742a0eb039c80607ba14161994dae25f7c29b1e301f0603551d230418301680145785ff83f263cc657d68b73a"
    "5bf48d4acbfb495f300a06082a8648ce3d0403030368003065023100f210867bde171608acfcc1a95893d88df849f4b8"
    "2465859e4ff551c7668099a9fbb97aac7fc2e2ac709ed61281e62b95023076342ea1f1e785dd512f4f4e04edf8e7ae89"
    "0bd6d8028b13ffce9c0a88e21a384b9da97d849387d274bf96b6daa1ce5a"
)
NVIDIA_L3_DER = bytes.fromhex(
    "308202aa3082022fa00302010202106afe7184f92232c8df7b242261776e56300a06082a8648ce3d040303303d311e30"
    "1c06035504030c154e5649444941204748313030204964656e74697479311b3019060355040a0c124e56494449412043"
    "6f72706f726174696f6e3020170d3232303330313030303030305a180f39393939313233313233353935395a30533127"
    "302506035504030c1e4e56494449412047483130302050726f766973696f6e6572204943412031311b3019060355040a"
    "0c124e564944494120436f72706f726174696f6e310b30090603550406130255533076301006072a8648ce3d02010605"
    "2b8104002203620004cd4756aa39f53a55e12df14e280153821a86f90df3178c604816d9b14132598082deb2a313d367"
    "a3cf19a41431f393a8d0f92a3f6770a0c54d4d032fe5cbf2f632da4ef4935d9c0dd8740713dbbbc7b04862b5a2d2c1b7"
    "e6ad4824d48e18ee4ba381db3081d8300f0603551d130101ff040530030101ff300e0603551d0f0101ff040403020106"
    "303c0603551d1f043530333031a02fa02d862b687474703a2f2f63726c2e6e6469732e6e76696469612e636f6d2f6372"
    "6c2f6c322d67683130302e63726c303706082b06010505070101042b3029302706082b06010505073001861b68747470"
    "3a2f2f6f6373702e6e6469732e6e76696469612e636f6d301d0603551d0e041604142968cb162cd0779572a2791003e6"
    "9eba0ccc0a94301f0603551d230418301680140742a0eb039c80607ba14161994dae25f7c29b1e300a06082a8648ce3d"
    "0403030369003066023100cad010abe3d0cd278f18879c2edfcf1b6627c317102c8944b85357c69a925916109b3831fa"
    "991c1c331a7a10e6b266e6023100d8293c8d736171585ba11ed74213796ce12ed22277a1744ad364dba117299ce1838c"
    "e9594b59363f08cfab7ac8e3ab14"
)

HPKE_KEM_SUITE = b"KEM" + struct.pack(">H", 0x0020)
HPKE_SUITE = b"HPKE" + struct.pack(">HHH", 0x0020, 0x0001, 0x0003)

PEM_CERT_RE = re.compile(
    rb"-----BEGIN CERTIFICATE-----[A-Za-z0-9+/=\s]+-----END CERTIFICATE-----"
)
TOOL_CALL_RE = re.compile(r"<tool_call>(.*?)</tool_call>", re.DOTALL)
XML_FUNCTION_RE = re.compile(r"<function=([^>\s]+)\s*>(.*?)</function>", re.DOTALL)
XML_PARAMETER_RE = re.compile(r"<parameter=([^>\s]+)\s*>(.*?)</parameter>", re.DOTALL)
JSON_NUM_RE = re.compile(r"^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?$")


class AttestationError(ValueError):
    """Raised when key, answer, TDX quote, or H100 CC SPDM verification fails."""


class RelayError(RuntimeError):
    """Raised when communication with os-server.py or the guest TCP port fails."""


# --- RFC 9180 HPKE Base (X25519, HKDF-SHA-256, ChaCha20-Poly1305) ---

def _hkdf_extract(salt: bytes, ikm: bytes) -> bytes:
    return hmac.new(salt if salt else bytes(32), ikm, hashlib.sha256).digest()


def _hkdf_expand(prk: bytes, info: bytes, length: int) -> bytes:
    out = bytearray()
    t = b""
    counter = 1
    while len(out) < length:
        if counter > 255:
            raise ValueError("HKDF expand length too large")
        t = hmac.new(prk, t + info + bytes([counter]), hashlib.sha256).digest()
        out.extend(t)
        counter += 1
    return bytes(out[:length])


def _labeled_extract(suite: bytes, salt: bytes, label: bytes, ikm: bytes) -> bytes:
    return _hkdf_extract(salt, b"HPKE-v1" + suite + label + ikm)


def _labeled_expand(suite: bytes, prk: bytes, label: bytes, info: bytes, length: int) -> bytes:
    return _hkdf_expand(prk, struct.pack(">H", length) + b"HPKE-v1" + suite + label + info, length)


def _hpke_keys(dh: bytes, enc: bytes, recipient_pub: bytes, info: bytes) -> tuple[bytes, bytes]:
    if dh == bytes(32):
        raise ValueError("all-zero X25519 shared secret")
    eae_prk = _labeled_extract(HPKE_KEM_SUITE, b"", b"eae_prk", dh)
    shared = _labeled_expand(HPKE_KEM_SUITE, eae_prk, b"shared_secret", enc + recipient_pub, 32)
    psk_id_hash = _labeled_extract(HPKE_SUITE, b"", b"psk_id_hash", b"")
    info_hash = _labeled_extract(HPKE_SUITE, b"", b"info_hash", info)
    context = b"\x00" + psk_id_hash + info_hash
    secret = _labeled_extract(HPKE_SUITE, shared, b"secret", b"")
    key = _labeled_expand(HPKE_SUITE, secret, b"key", context, 32)
    nonce = _labeled_expand(HPKE_SUITE, secret, b"base_nonce", context, 12)
    return key, nonce


def hpke_seal(ephemeral_priv: bytes, recipient_pub: bytes, info: bytes, aad: bytes, plain: bytes) -> tuple[bytes, bytes]:
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

    if len(ephemeral_priv) != 32 or len(recipient_pub) != 32:
        raise ValueError("X25519 keys must be 32 bytes")
    sk = X25519PrivateKey.from_private_bytes(ephemeral_priv)
    enc = sk.public_key().public_bytes_raw()
    dh = sk.exchange(X25519PublicKey.from_public_bytes(recipient_pub))
    key, nonce = _hpke_keys(dh, enc, recipient_pub, info)
    return enc, ChaCha20Poly1305(key).encrypt(nonce, plain, aad)


def hpke_open(secret_priv: bytes, enc: bytes, info: bytes, aad: bytes, sealed: bytes, recipient_pub: bytes | None = None) -> bytes:
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

    if len(secret_priv) != 32 or len(enc) != 32 or len(sealed) < 16:
        raise ValueError("invalid HPKE lengths")
    sk = X25519PrivateKey.from_private_bytes(secret_priv)
    pub = sk.public_key().public_bytes_raw() if recipient_pub is None else recipient_pub
    dh = sk.exchange(X25519PublicKey.from_public_bytes(enc))
    key, nonce = _hpke_keys(dh, enc, pub, info)
    return ChaCha20Poly1305(key).decrypt(nonce, sealed, aad)


# --- Binary parsing helpers ---

def _u16(b: bytes, at: int) -> int:
    return struct.unpack_from("<H", b, at)[0]


def _u32(b: bytes, at: int) -> int:
    return struct.unpack_from("<I", b, at)[0]


def _hex_field(lines: list[str], name: str) -> bytes | None:
    prefix = name + ": "
    for line in lines:
        if line.startswith(prefix):
            return bytes.fromhex(line[len(prefix):].strip())
    return None


def _cert_not_before(cert: Any) -> datetime:
    if hasattr(cert, "not_valid_before_utc"):
        return cert.not_valid_before_utc
    return cert.not_valid_before.replace(tzinfo=timezone.utc)


def _cert_not_after(cert: Any) -> datetime:
    if hasattr(cert, "not_valid_after_utc"):
        return cert.not_valid_after_utc
    return cert.not_valid_after.replace(tzinfo=timezone.utc)


def _der_element_bounds(data: bytes, at: int) -> tuple[int, int, int]:
    """Returns (tag, body_offset, end_offset) for a DER TLV starting at `at`."""
    if at + 2 > len(data):
        raise AttestationError("DER element cut short")
    tag = data[at]
    length = data[at + 1]
    body = at + 2
    if length & 0x80:
        count = length & 0x7F
        if count == 0 or count > 3 or body + count > len(data):
            raise AttestationError("unsupported DER length")
        length = 0
        for _ in range(count):
            length = (length << 8) | data[body]
            body += 1
    end = body + length
    if end > len(data):
        raise AttestationError("DER element runs past end")
    return tag, body, end


def read_key_statement(s: bytes) -> dict[str, Any]:
    if not s.startswith(TAG_KEY1) or len(s) != 202:
        raise AttestationError(f"not a 202-byte UNIMLKEY1 key statement ({len(s)} bytes)")
    at = len(TAG_KEY1)
    seal_pub = s[at:at + 32]; at += 32
    mode = s[at]; at += 1
    weights = s[at:at + 32]; at += 32
    tokens = s[at:at + 32]; at += 32
    firmware = s[at:at + 32]; at += 32
    gpu_chain_hash = s[at:at + 32]; at += 32
    gpu_meas_hash = s[at:at + 32]
    return {
        "seal_pub": seal_pub,
        "mode": mode,
        "weights": weights,
        "tokens": tokens,
        "firmware": firmware,
        "gpu_chain_hash": gpu_chain_hash,
        "gpu_meas_hash": gpu_meas_hash,
    }


def read_reply_plain(plain: bytes) -> tuple[bytes, bytes]:
    if len(plain) < 4:
        raise AttestationError("sealed reply too short")
    pace_len = _u32(plain, 0)
    if 4 + pace_len > len(plain):
        raise AttestationError("sealed reply pace length out of range")
    return plain[4:4 + pace_len], plain[4 + pace_len:]


def read_statement_v2(s: bytes) -> dict[str, Any]:
    if not s.startswith(TAG_ANS2):
        raise AttestationError("expected UNIMLANS2 statement")
    at = len(TAG_ANS2)
    if len(s) < at + 1 + 6 * 32 + 12:
        raise AttestationError("UNIMLANS2 statement truncated")
    mode = s[at]; at += 1
    challenge = s[at:at + 32]; at += 32
    weights = s[at:at + 32]; at += 32
    tokens = s[at:at + 32]; at += 32
    firmware = s[at:at + 32]; at += 32
    gpu_chain_hash = s[at:at + 32]; at += 32
    gpu_meas_hash = s[at:at + 32]; at += 32
    lists: list[list[int]] = []
    for _ in range(2):
        if at + 4 > len(s):
            raise AttestationError("statement token list truncated")
        n = _u32(s, at)
        if at + 4 + 4 * n > len(s):
            raise AttestationError("statement token list runs past end")
        lists.append(list(struct.unpack_from(f"<{n}I", s, at + 4)))
        at += 4 + 4 * n
    if at + 4 > len(s):
        raise AttestationError("statement text length truncated")
    n = _u32(s, at)
    if at + 4 + n != len(s):
        raise AttestationError("statement lengths do not add up")
    text = s[at + 4:at + 4 + n]
    return {
        "version": 2,
        "mode": mode,
        "challenge": challenge,
        "weights": weights,
        "tokens": tokens,
        "firmware": firmware,
        "gpu_chain_hash": gpu_chain_hash,
        "gpu_meas_hash": gpu_meas_hash,
        "went": lists[0],
        "came": lists[1],
        "text": text,
    }


def extract_reportdata_and_regs(report: bytes | None, quote: bytes | None) -> tuple[bytes, dict[str, bytes]]:
    names = ["MRTD", "MRCONFIGID", "MROWNER", "MROWNERCONFIG", "RTMR0", "RTMR1", "RTMR2", "RTMR3"]
    if quote is not None:
        if len(quote) < 48 + 584:
            raise AttestationError("TDX quote too short")
        body = quote[48:632]
        regs = {n: body[136 + 48 * i:184 + 48 * i] for i, n in enumerate(names)}
        return body[520:584], regs
    if report is None or len(report) != 1024:
        raise AttestationError("report is not 1024 bytes")
    regs = {n: report[528 + 48 * i:576 + 48 * i] for i, n in enumerate(names)}
    return report[128:192], regs


# --- Native Python Intel TDX Quote v4 verifier (matching docs/verify.js) ---

def _verify_ecdsa_raw(pub: Any, raw_sig: bytes, coord_size: int, message: bytes, hash_alg: Any) -> None:
    from cryptography.hazmat.primitives.asymmetric import ec
    from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature

    if len(raw_sig) != 2 * coord_size:
        raise AttestationError(f"ECDSA signature is {len(raw_sig)} bytes, expected {2 * coord_size}")
    r = int.from_bytes(raw_sig[:coord_size], "big")
    s = int.from_bytes(raw_sig[coord_size:], "big")
    pub.verify(encode_dss_signature(r, s), message, ec.ECDSA(hash_alg))


def _check_sig_hash(cert: Any) -> Any:
    from cryptography.hazmat.primitives import hashes

    alg = cert.signature_hash_algorithm
    if not isinstance(alg, (hashes.SHA256, hashes.SHA384, hashes.SHA512)):
        raise AttestationError(f"unsupported certificate signature hash: {alg!r}")
    return alg


def _require_p256(cert: Any, label: str) -> Any:
    from cryptography.hazmat.primitives.asymmetric import ec

    pub = cert.public_key()
    if not isinstance(pub, ec.EllipticCurvePublicKey) or not isinstance(pub.curve, ec.SECP256R1):
        raise AttestationError(f"{label} does not carry a P-256 key")
    return pub


def verify_tdx_quote(
    quote: bytes,
    wanted_report_data: bytes,
    *,
    expected_mrtd: bytes | None = None,
    expected_rtmr1: bytes | None = None,
    intel_root_spki: bytes = INTEL_ROOT_SPKI_DER,
    qe_signer: bytes = TD_QE_SIGNER,
    now: datetime | None = None,
) -> dict[str, bytes]:
    """Verifies an Intel TDX Quote v4 byte-for-byte matching docs/verify.js."""
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec

    if len(wanted_report_data) != 64:
        raise AttestationError("wanted REPORTDATA must be 64 bytes")
    if len(quote) < 636:
        raise AttestationError("TDX quote shorter than 636 bytes")

    version = _u16(quote, 0)
    key_type = _u16(quote, 2)
    tee = _u32(quote, 4)
    if version != 4 or key_type != 2 or tee != 0x81:
        raise AttestationError(
            f"not an Intel TDX v4 ECDSA-P256 quote (version={version}, keyType={key_type}, tee=0x{tee:x})"
        )

    body = quote[48:632]
    fields = {
        "teeTcbSvn": body[0:16],
        "mrSeam": body[16:64],
        "tdAttributes": body[120:128],
        "xfam": body[128:136],
        "MRTD": body[136:184],
        "mrConfigId": body[184:232],
        "mrOwner": body[232:280],
        "mrOwnerConfig": body[280:328],
        "RTMR0": body[328:376],
        "RTMR1": body[376:424],
        "RTMR2": body[424:472],
        "RTMR3": body[472:520],
        "reportData": body[520:584],
    }

    sig_size = _u32(quote, 632)
    sig_end = 636 + sig_size
    if sig_end > len(quote):
        raise AttestationError("TDX quote signature data cut short")

    p = 636
    if p + 128 + 6 > sig_end:
        raise AttestationError("TDX quote attestation key or certification header cut short")
    signature = quote[p:p + 64]
    attestation_key = quote[p + 64:p + 128]
    p += 128

    cert_data_type = _u16(quote, p)
    if cert_data_type != 6:
        raise AttestationError(f"unexpected TDX certification data type {cert_data_type}")
    p += 6

    if p + 448 + 2 > sig_end:
        raise AttestationError("TDX quote QE report or signature cut short")
    qe_report = quote[p:p + 384]
    qe_signature = quote[p + 384:p + 448]
    p += 448

    auth_size = _u16(quote, p)
    if p + 2 + auth_size + 6 > sig_end:
        raise AttestationError("TDX quote QE auth data or PCK header cut short")
    auth = quote[p + 2:p + 2 + auth_size]
    p += 2 + auth_size

    pck_data_type = _u16(quote, p)
    if pck_data_type != 5:
        raise AttestationError(f"no PCK certificate chain in quote (type={pck_data_type})")
    chain_size = _u32(quote, p + 2)
    if p + 6 + chain_size > sig_end:
        raise AttestationError("TDX quote PCK certificate chain cut short")
    chain_bytes = quote[p + 6:p + 6 + chain_size]

    pem_blocks = PEM_CERT_RE.findall(chain_bytes)
    if len(pem_blocks) != 3:
        raise AttestationError(f"expected 3 PCK chain certificates, found {len(pem_blocks)}")
    try:
        pck, intermediate, root = (x509.load_pem_x509_certificate(b) for b in pem_blocks)
    except Exception as exc:
        raise AttestationError(f"failed to parse PCK PEM certificate chain: {exc}") from exc

    # 1. Quote body signed by the attestation key (raw P-256 X||Y).
    try:
        ak_pub = ec.EllipticCurvePublicKey.from_encoded_point(ec.SECP256R1(), b"\x04" + attestation_key)
        _verify_ecdsa_raw(ak_pub, signature, 32, quote[0:632], hashes.SHA256())
    except AttestationError:
        raise
    except Exception as exc:
        raise AttestationError(f"TDX quote signature verification failed: {exc}") from exc

    # 2. Quoting enclave report endorses SHA-256(attestationKey || auth).
    endorsed = hashlib.sha256(attestation_key + auth).digest()
    if not hmac.compare_digest(endorsed, qe_report[320:352]) or qe_report[352:384] != bytes(32):
        raise AttestationError("TD QE report does not endorse quote attestation key")

    # 3. Quoting enclave identity: Intel TD QE, non-debug.
    qe_flags = qe_report[48:56]
    if (
        not hmac.compare_digest(qe_report[128:160], qe_signer)
        or _u16(qe_report, 256) != TD_QE_PRODUCT
        or any((qe_flags[i] & TD_QE_FLAGS_MASK[i]) != TD_QE_FLAGS_WANTED[i] for i in range(8))
    ):
        raise AttestationError("quoting enclave is not Intel's non-debug TD QE")

    # 4. QE report signed by PCK leaf certificate.
    pck_pub = _require_p256(pck, "PCK leaf certificate")
    inter_pub = _require_p256(intermediate, "PCK intermediate certificate")
    root_pub = _require_p256(root, "PCK root certificate")
    try:
        _verify_ecdsa_raw(pck_pub, qe_signature, 32, qe_report, hashes.SHA256())
    except Exception as exc:
        raise AttestationError(f"TD QE report signature under PCK failed: {exc}") from exc

    # 5. PCK -> intermediate -> root chain + validity + Intel SGX Root CA pin.
    try:
        if pck.issuer != intermediate.subject:
            raise AttestationError("PCK issuer does not match intermediate subject")
        inter_pub.verify(pck.signature, pck.tbs_certificate_bytes, ec.ECDSA(_check_sig_hash(pck)))
        if intermediate.issuer != root.subject:
            raise AttestationError("intermediate issuer does not match root subject")
        root_pub.verify(intermediate.signature, intermediate.tbs_certificate_bytes, ec.ECDSA(_check_sig_hash(intermediate)))
        if root.issuer != root.subject:
            raise AttestationError("root certificate is not self-issued")
        root_pub.verify(root.signature, root.tbs_certificate_bytes, ec.ECDSA(_check_sig_hash(root)))
    except AttestationError:
        raise
    except Exception as exc:
        raise AttestationError(f"PCK certificate chain verification failed: {exc}") from exc

    check_time = now if now is not None else datetime.now(timezone.utc)
    for label, cert in (("PCK", pck), ("intermediate", intermediate), ("root", root)):
        if not (_cert_not_before(cert) <= check_time <= _cert_not_after(cert)):
            raise AttestationError(f"{label} certificate is outside its validity window")

    root_spki = root_pub.public_bytes(
        serialization.Encoding.DER,
        serialization.PublicFormat.SubjectPublicKeyInfo,
    )
    if not hmac.compare_digest(root_spki, intel_root_spki):
        raise AttestationError("PCK root key does not match Intel SGX Provisioning Certification Root CA")

    # 6. TD attributes & measurements & REPORTDATA binding.
    if (body[120] & 1) != 0:
        raise AttestationError(f"trust domain is in debug mode (tdAttributes={fields['tdAttributes'].hex()})")
    if fields["RTMR2"] != bytes(48):
        raise AttestationError(f"RTMR2 is non-zero ({fields['RTMR2'].hex()})")
    if fields["RTMR3"] != bytes(48):
        raise AttestationError(f"RTMR3 is non-zero ({fields['RTMR3'].hex()})")
    if expected_mrtd is not None and not hmac.compare_digest(fields["MRTD"], expected_mrtd):
        raise AttestationError("MRTD does not match --expected-mrtd")
    if expected_rtmr1 is not None and not hmac.compare_digest(fields["RTMR1"], expected_rtmr1):
        raise AttestationError("RTMR1 does not match --expected-rtmr1")
    if not hmac.compare_digest(fields["reportData"], wanted_report_data):
        raise AttestationError("TDX quote REPORTDATA does not match expected binding")

    return fields


# --- Native Python NVIDIA H100 SPDM P-384 verifier (matching scripts/check-answer) ---

def parse_spdm_cert_chain(chain: bytes) -> list[bytes]:
    if len(chain) < 52:
        raise AttestationError("SPDM certificate chain shorter than 52 bytes")
    declared_len = _u16(chain, 0)
    if declared_len != len(chain):
        raise AttestationError(f"SPDM certificate chain length header {declared_len} != actual {len(chain)}")
    at = 52
    certs: list[bytes] = []
    while at < len(chain):
        tag, _, end = _der_element_bounds(chain, at)
        if tag != 0x30:
            raise AttestationError(f"non-DER SEQUENCE byte after certificate {len(certs)}")
        certs.append(chain[at:end])
        at = end
    if not certs:
        raise AttestationError("SPDM certificate chain contains no certificates")
    return certs


def verify_gpu_chain(
    chain_bytes: bytes,
    *,
    anchors: list[bytes] | None = None,
    now: datetime | None = None,
) -> tuple[Any, list[bytes]]:
    from cryptography import x509
    from cryptography.hazmat.primitives.asymmetric import ec

    anchor_ders = anchors if anchors is not None else [NVIDIA_L1_DER, NVIDIA_L2_DER, NVIDIA_L3_DER]
    card_ders = parse_spdm_cert_chain(chain_bytes)
    full_ders = list(anchor_ders) + card_ders
    try:
        certs = [x509.load_der_x509_certificate(der) for der in full_ders]
    except Exception as exc:
        raise AttestationError(f"failed to parse NVIDIA SPDM DER certificate: {exc}") from exc

    check_time = now if now is not None else datetime.now(timezone.utc)
    prev_pub = certs[0].public_key()
    for i, cert in enumerate(certs):
        pub = cert.public_key()
        if not isinstance(pub, ec.EllipticCurvePublicKey) or not isinstance(pub.curve, ec.SECP384R1):
            raise AttestationError(f"GPU certificate {i} does not carry a P-384 key")
        if i == 0:
            if cert.issuer != cert.subject:
                raise AttestationError("NVIDIA root certificate is not self-issued")
        else:
            if cert.issuer != certs[i - 1].subject:
                raise AttestationError(f"GPU certificate {i} issuer does not match parent subject")
        if i < len(certs) - 1:
            try:
                bc = cert.extensions.get_extension_for_class(x509.BasicConstraints).value
            except x509.ExtensionNotFound as exc:
                raise AttestationError(f"GPU CA certificate {i} missing BasicConstraints") from exc
            if not bc.ca:
                raise AttestationError(f"GPU intermediate certificate {i} does not have BasicConstraints CA=true")
        if not (_cert_not_before(cert) <= check_time <= _cert_not_after(cert)):
            raise AttestationError(f"GPU certificate {i} is outside its validity window")
        try:
            prev_pub.verify(cert.signature, cert.tbs_certificate_bytes, ec.ECDSA(_check_sig_hash(cert)))
        except AttestationError:
            raise
        except Exception as exc:
            raise AttestationError(f"GPU certificate {i} signature verification failed: {exc}") from exc
        prev_pub = pub
    return prev_pub, card_ders


def verify_gpu_measurements(ak_pub: Any, signed_bytes: bytes, signature_bytes: bytes) -> tuple[int, dict[int, tuple[int, bytes]]]:
    from cryptography.hazmat.primitives import hashes

    if len(signature_bytes) != 96:
        raise AttestationError(f"GPU measurement signature is {len(signature_bytes)} bytes, expected 96")
    try:
        _verify_ecdsa_raw(ak_pub, signature_bytes, 48, signed_bytes, hashes.SHA384())
    except AttestationError:
        raise
    except Exception as exc:
        raise AttestationError(f"AK P-384 signature over SHA-384(gpu-signed) failed: {exc}") from exc

    if len(signed_bytes) < 37 + 8:
        raise AttestationError("gpu-signed transcript too short")
    if signed_bytes[0:4] != bytes([0x11, 0xE0, 0x01, 0xFF]):
        raise AttestationError("gpu-signed does not begin with SPDM 1.1 GET_MEASUREMENTS")
    ans = signed_bytes[37:]
    if ans[0] != 0x11 or ans[1] != 0x60:
        raise AttestationError("gpu-signed answer is not SPDM 1.1 MEASUREMENTS")
    num_blocks = ans[4]
    rec_len = ans[5] | (ans[6] << 8) | (ans[7] << 16)
    if 8 + rec_len + 32 + 2 > len(ans):
        raise AttestationError("SPDM measurement record or nonce/opaque header runs past end")
    opaque_len = _u16(ans, 8 + rec_len + 32)
    if 8 + rec_len + 32 + 2 + opaque_len != len(ans):
        raise AttestationError("SPDM MEASUREMENTS length mismatch")
    record = ans[8:8 + rec_len]
    blocks: dict[int, tuple[int, bytes]] = {}
    at = 0
    for b in range(num_blocks):
        if at + 4 > len(record):
            raise AttestationError(f"SPDM measurement record truncated before block {b + 1}")
        idx = record[at]
        spec = record[at + 1]
        if spec != 0x01:
            raise AttestationError(f"block {idx} has specification {spec:#x}, expected 0x01 (DMTF)")
        size = _u16(record, at + 2)
        if size < 3 or at + 4 + size > len(record):
            raise AttestationError(f"malformed measurement block {idx}")
        val_type = record[at + 4]
        val_size = _u16(record, at + 5)
        if val_size != size - 3:
            raise AttestationError(f"block {idx} DMTF value size {val_size} != {size - 3}")
        if idx in blocks:
            raise AttestationError(f"duplicate measurement block index {idx}")
        blocks[idx] = (val_type, record[at + 7:at + 4 + size])
        at += 4 + size
    if at != len(record):
        raise AttestationError("trailing bytes in SPDM measurement record")
    if len(blocks) != num_blocks:
        raise AttestationError(f"parsed {len(blocks)} blocks, header declared {num_blocks}")
    return num_blocks, blocks


def verify_gpu_evidence(
    mode: int,
    want_chain_hash: bytes,
    want_meas_hash: bytes,
    lines: list[str],
    *,
    allow_ordinary: bool = False,
    anchors: list[bytes] | None = None,
    now: datetime | None = None,
) -> tuple[int, int]:
    if mode not in (0, 1):
        raise AttestationError(f"invalid GPU mode byte {mode}")
    if mode == 0:
        if not allow_ordinary:
            raise AttestationError("GPU ran in ordinary mode (mode=0); confidential mode (mode=1) required")
        return 0, 0

    gpu_chain = _hex_field(lines, "gpu-chain")
    gpu_signed = _hex_field(lines, "gpu-signed")
    gpu_sig = _hex_field(lines, "gpu-signature")
    if gpu_chain is None or gpu_signed is None or gpu_sig is None:
        raise AttestationError("missing GPU attestation evidence (gpu-chain, gpu-signed, gpu-signature)")
    if not hmac.compare_digest(hashlib.sha256(gpu_chain).digest(), want_chain_hash):
        raise AttestationError("gpu-chain SHA-256 does not match statement")
    if not hmac.compare_digest(hashlib.sha256(gpu_signed + gpu_sig).digest(), want_meas_hash):
        raise AttestationError("SHA-256(gpu-signed || gpu-signature) does not match statement")
    ak_pub, _ = verify_gpu_chain(gpu_chain, anchors=anchors, now=now)
    num_blocks, blocks = verify_gpu_measurements(ak_pub, gpu_signed, gpu_sig)
    nonzero = sum(1 for _, v in blocks.values() if any(b != 0 for b in v))
    return num_blocks, nonzero


# --- OpenAI message conversion, Qwen3 tool-calling, context trimming ---

def _nfc(text: str) -> str:
    return unicodedata.normalize("NFC", text)


def _extract_content_text(content: Any) -> str:
    if content is None:
        return ""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        parts: list[str] = []
        for item in content:
            if isinstance(item, str):
                parts.append(item)
            elif isinstance(item, dict):
                ptype = item.get("type")
                if ptype in ("text", "input_text") or (ptype is None and "text" in item):
                    text = item.get("text")
                    if isinstance(text, str):
                        parts.append(text)
        return "\n".join(parts)
    return str(content)


def _format_tool_calls_xml(tool_calls: list[Any], *, tool_format: str = "json") -> str:
    blocks: list[str] = []
    for tc in tool_calls:
        if not isinstance(tc, dict):
            continue
        fn = tc.get("function") if isinstance(tc.get("function"), dict) else tc
        name = fn.get("name", "")
        raw_args = fn.get("arguments", {})
        if isinstance(raw_args, str):
            try:
                args_obj = json.loads(raw_args) if raw_args.strip() else {}
            except json.JSONDecodeError:
                args_obj = raw_args
        else:
            args_obj = raw_args
        if tool_format == "xml" and isinstance(args_obj, dict):
            lines = ["<tool_call>", f"<function={name}>"]
            for ak, av in args_obj.items():
                if isinstance(av, (dict, list)):
                    rendered = json.dumps(av, ensure_ascii=False, separators=(",", ":"))
                else:
                    rendered = str(av)
                lines.append(f"<parameter={ak}>\n{rendered}\n</parameter>")
            lines.append("</function>")
            lines.append("</tool_call>")
            blocks.append("\n".join(lines))
        else:
            payload = json.dumps({"name": name, "arguments": args_obj}, ensure_ascii=False, separators=(",", ":"))
            blocks.append(f"<tool_call>\n{payload}\n</tool_call>")
    return "\n".join(blocks)


def _trim_text(text: str, limit: int) -> str:
    collapsed = re.sub(r"\s+", " ", text).strip()
    if len(collapsed) <= limit:
        return collapsed
    cut = collapsed[:limit]
    dot = cut.rfind(". ")
    if dot >= int(limit * 0.55):
        return cut[:dot + 1]
    space = cut.rfind(" ")
    if space >= int(limit * 0.55):
        return cut[:space].rstrip(",;:") + "..."
    return cut.rstrip() + "..."


def _compact_schema(schema: Any, *, depth: int = 0) -> Any:
    if not isinstance(schema, dict) or depth > 6:
        return schema
    out: dict[str, Any] = {}
    for key in ("type", "enum", "required", "const"):
        if key in schema:
            out[key] = schema[key]
    if "description" in schema and isinstance(schema["description"], str):
        limit = 100 if depth == 0 else 80
        trimmed = _trim_text(schema["description"], limit)
        if trimmed:
            out["description"] = trimmed
    if "properties" in schema and isinstance(schema["properties"], dict):
        out["properties"] = {
            k: _compact_schema(v, depth=depth + 1)
            for k, v in schema["properties"].items()
        }
    if "items" in schema:
        out["items"] = _compact_schema(schema["items"], depth=depth + 1)
    for key in ("anyOf", "oneOf"):
        if key in schema and isinstance(schema[key], list):
            out[key] = [_compact_schema(item, depth=depth + 1) for item in schema[key]]
    if "default" in schema:
        dval = schema["default"]
        if not isinstance(dval, str) or len(dval) <= 32:
            if not isinstance(dval, (dict, list)) or len(json.dumps(dval)) <= 64:
                out["default"] = dval
    return out


def _compact_tool(tool: Any) -> Any:
    if not isinstance(tool, dict):
        return tool
    fn = tool.get("function")
    if isinstance(fn, dict):
        cfn: dict[str, Any] = {}
        if "name" in fn:
            cfn["name"] = fn["name"]
        if isinstance(fn.get("description"), str):
            trimmed = _trim_text(fn["description"], 160)
            if trimmed:
                cfn["description"] = trimmed
        if "parameters" in fn:
            cfn["parameters"] = _compact_schema(fn["parameters"], depth=0)
        return {"type": tool.get("type", "function"), "function": cfn}
    return tool


def _render_xml_extra_keys(d: dict[str, Any], handled: set[str]) -> str:
    out = ""
    for k, v in d.items():
        if k in handled:
            continue
        if isinstance(v, (dict, list)):
            out += f"\n<{k}>{json.dumps(v, ensure_ascii=False, separators=(',', ':'))}</{k}>"
        else:
            out += f"\n<{k}>{v}</{k}>"
    return out


def _format_tools_prompt(tools: list[Any], *, compact: bool = True, tool_format: str = "json") -> str:
    processed = [_compact_tool(t) for t in tools] if compact else tools
    if tool_format == "xml":
        chunks: list[str] = []
        for t in processed:
            if not isinstance(t, dict):
                continue
            fn = t.get("function") if isinstance(t.get("function"), dict) else t
            if not isinstance(fn, dict):
                continue
            parts = [f"<function>\n<name>{fn.get('name', '')}</name>"]
            if isinstance(fn.get("description"), str) and fn["description"].strip():
                parts.append(f"\n<description>{fn['description'].strip()}</description>")
            parts.append("\n<parameters>")
            params = fn.get("parameters")
            if isinstance(params, dict):
                props = params.get("properties")
                if isinstance(props, dict):
                    for pname, pfields in props.items():
                        parts.append(f"\n<parameter>\n<name>{pname}</name>")
                        if isinstance(pfields, dict):
                            if "type" in pfields:
                                parts.append(f"\n<type>{pfields['type']}</type>")
                            if isinstance(pfields.get("description"), str) and pfields["description"].strip():
                                parts.append(f"\n<description>{pfields['description'].strip()}</description>")
                            parts.append(_render_xml_extra_keys(pfields, {"name", "type", "description"}))
                        parts.append("\n</parameter>")
                parts.append(_render_xml_extra_keys(params, {"type", "properties"}))
            parts.append("\n</parameters>")
            parts.append(_render_xml_extra_keys(fn, {"type", "name", "description", "parameters"}))
            parts.append("\n</function>")
            chunks.append("".join(parts))
        joined = "\n".join(chunks)
        return (
            "# Tools\n\n"
            "You have access to the following functions:\n\n"
            f"<tools>\n{joined}\n</tools>\n\n"
            "If you choose to call a function ONLY reply in the following format with NO suffix:\n\n"
            "<tool_call>\n"
            "<function=example_function_name>\n"
            "<parameter=example_parameter_1>\n"
            "value_1\n"
            "</parameter>\n"
            "<parameter=example_parameter_2>\n"
            "This is the value for the second parameter\n"
            "that can span\n"
            "multiple lines\n"
            "</parameter>\n"
            "</function>\n"
            "</tool_call>\n\n"
            "<IMPORTANT>\n"
            "Reminder:\n"
            "- Function calls MUST follow the specified format: an inner <function=...></function> block must be nested within <tool_call></tool_call> XML tags\n"
            "- Required parameters MUST be specified\n"
            "- You may provide optional reasoning for your function call in natural language BEFORE the function call, but NOT after\n"
            "- If there is no function call available, answer the question like normal with your current knowledge and do not tell the user about function calls\n"
            "</IMPORTANT>"
        )
    compact_lines = [json.dumps(t, ensure_ascii=False, separators=(",", ":")) for t in processed]
    joined = "\n".join(compact_lines)
    return (
        "# Tools\n\n"
        "You may call one or more functions to assist with the user query.\n\n"
        "You are provided with function signatures within <tools></tools> XML tags:\n"
        f"<tools>\n{joined}\n</tools>\n\n"
        "For each function call, return a json object with function name and arguments within <tool_call></tool_call> XML tags:\n"
        "<tool_call>\n"
        '{"name": <function-name>, "arguments": <args-json-object>}\n'
        "</tool_call>"
    )


def convert_openai_messages(
    messages: list[dict[str, Any]],
    tools: list[Any] | None = None,
    tool_choice: Any = None,
    *,
    compact_tools: bool = True,
    tool_format: str = "json",
) -> list[tuple[int, str]]:
    """Converts OpenAI messages (+ optional tools) into (wire_role, nfc_text) pairs."""
    if not isinstance(messages, list) or not messages:
        raise ValueError("messages must be a non-empty list")

    out: list[tuple[int, str]] = []
    for msg in messages:
        if not isinstance(msg, dict):
            raise ValueError("each message must be an object")
        role_name = str(msg.get("role", "")).lower()
        text = _extract_content_text(msg.get("content"))

        if role_name in ("system", "developer"):
            out.append((ROLE_SYSTEM, _nfc(text)))
        elif role_name == "user":
            out.append((ROLE_USER, _nfc(text)))
        elif role_name == "assistant":
            tc_list = msg.get("tool_calls")
            if isinstance(tc_list, list) and tc_list:
                xml = _format_tool_calls_xml(tc_list, tool_format=tool_format)
                text = f"{text}\n{xml}".strip() if text.strip() else xml
            out.append((ROLE_ASSISTANT, _nfc(text)))
        elif role_name == "tool":
            out.append((ROLE_USER, _nfc(f"<tool_response>\n{text}\n</tool_response>")))
        else:
            raise ValueError(f"unsupported message role: {role_name!r}")

    if tools and tool_choice != "none":
        tools_prompt = _nfc(_format_tools_prompt(tools, compact=compact_tools, tool_format=tool_format))
        if out and out[0][0] == ROLE_SYSTEM:
            existing = out[0][1]
            merged = f"{existing}\n\n{tools_prompt}" if existing.strip() else tools_prompt
            out[0] = (ROLE_SYSTEM, merged)
        else:
            if tool_format == "xml":
                tools_prompt = (
                    "You are Qwen, a helpful AI assistant that can interact with a computer to solve tasks.\n\n"
                    + tools_prompt
                )
            out.insert(0, (ROLE_SYSTEM, tools_prompt))

    return out


def _estimate_tokens(messages: list[tuple[int, str]]) -> int:
    total = 8  # assistant opener overhead
    for _, text in messages:
        total += math.ceil(len(text.encode("utf-8")) / 3) + 12
    return total


def _serialized_structured_size(encoded: list[tuple[int, bytes]]) -> int:
    return 2 + sum(5 + len(data) for _, data in encoded)


def _truncate_utf8(text: str, max_bytes: int) -> str:
    raw = text.encode("utf-8")
    if len(raw) <= max_bytes:
        return text
    return raw[:max_bytes].decode("utf-8", errors="ignore")


def trim_messages(
    messages: list[tuple[int, str]],
    *,
    max_tokens: int = MAX_PROMPT_TOKENS,
    max_bytes: int = MAX_BODY_BYTES,
) -> list[tuple[int, str]]:
    """Trims oldest middle turns while keeping leading system message(s) and latest turn."""
    msgs = list(messages)
    if len(msgs) > MAX_STRUCTURED_MESSAGES:
        sys_head = 1 if msgs and msgs[0][0] == ROLE_SYSTEM else 0
        keep_tail = MAX_STRUCTURED_MESSAGES - sys_head
        msgs = msgs[:sys_head] + msgs[-keep_tail:]

    sys_head = 1 if msgs and msgs[0][0] == ROLE_SYSTEM else 0

    def fits(cur: list[tuple[int, str]]) -> bool:
        encoded = [(r, t.encode("utf-8")) for r, t in cur]
        return (
            _estimate_tokens(cur) <= max_tokens
            and _serialized_structured_size(encoded) <= max_bytes
            and len(cur) <= MAX_STRUCTURED_MESSAGES
        )

    while not fits(msgs) and len(msgs) > sys_head + 1:
        # Preserve the latest turn (and preceding assistant message if latest is tool_response) when possible.
        drop_idx = sys_head
        if drop_idx >= len(msgs) - 1:
            break
        msgs.pop(drop_idx)

    # If still too big with only system + last message (or last message alone), truncate longest body.
    while not fits(msgs):
        longest_idx = max(range(len(msgs)), key=lambda i: len(msgs[i][1].encode("utf-8")))
        cur_bytes = len(msgs[longest_idx][1].encode("utf-8"))
        if cur_bytes <= 128:
            break
        new_len = max(128, int(cur_bytes * 0.7))
        role, text = msgs[longest_idx]
        msgs[longest_idx] = (role, _truncate_utf8(text, new_len))

    return msgs


def encode_structured_body(
    max_new: int,
    messages: list[tuple[int, str]],
    *,
    use_small: bool = False,
    stream: bool = False,
) -> bytes:
    """Encodes GpuBoot.lean's structured 'o' body (flags = 0x09, |0x10 small, |0x20 stream)."""
    if max_new <= 0:
        raise ValueError("max_new must be positive")
    if not messages or len(messages) > MAX_STRUCTURED_MESSAGES:
        raise ValueError(f"structured message count must be 1..{MAX_STRUCTURED_MESSAGES}")
    flags = (STRUCTURED_SMALL_FLAGS if use_small else STRUCTURED_FLAGS) | (0x20 if stream else 0)
    parts = [struct.pack("<IBH", max_new, flags, len(messages))]
    for role, text in messages:
        if role not in (ROLE_SYSTEM, ROLE_USER, ROLE_ASSISTANT, ROLE_TOOL):
            raise ValueError(f"invalid wire role {role}")
        data = text.encode("utf-8")
        parts.append(struct.pack("<BI", role, len(data)))
        parts.append(data)
    return b"".join(parts)


def apply_stop_sequences(text: str, stop: Any) -> tuple[str, bool]:
    if not stop:
        return text, False
    seqs = [stop] if isinstance(stop, str) else [s for s in stop if isinstance(s, str) and s]
    earliest: int | None = None
    for seq in seqs:
        idx = text.find(seq)
        if idx != -1 and (earliest is None or idx < earliest):
            earliest = idx
    if earliest is None:
        return text, False
    return text[:earliest], True


def _coerce_xml_param(raw: str) -> Any:
    val = re.sub(r"^\r?\n", "", raw)
    val = re.sub(r"\r?\n$", "", val)
    stripped = val.strip()
    if stripped in ("true", "false", "null") or stripped.startswith(("{", "[")) or JSON_NUM_RE.match(stripped):
        try:
            return json.loads(stripped)
        except json.JSONDecodeError:
            pass
    return val


def parse_qwen_tool_calls(text: str) -> tuple[str, list[dict[str, Any]]]:
    calls: list[dict[str, Any]] = []
    spans: list[tuple[int, int]] = []
    for match in TOOL_CALL_RE.finditer(text):
        inner = match.group(1).strip()
        fn_match = XML_FUNCTION_RE.search(inner)
        if fn_match:
            fn_name = fn_match.group(1).strip()
            if not fn_name:
                continue
            args_obj: dict[str, Any] = {}
            for pm in XML_PARAMETER_RE.finditer(fn_match.group(2)):
                pk = pm.group(1).strip()
                if pk:
                    args_obj[pk] = _coerce_xml_param(pm.group(2))
            calls.append({
                "id": f"call_{secrets.token_hex(8)}",
                "type": "function",
                "function": {
                    "name": fn_name,
                    "arguments": json.dumps(args_obj, ensure_ascii=False, separators=(",", ":")),
                },
            })
            spans.append(match.span())
            continue
        try:
            obj = json.loads(inner)
        except json.JSONDecodeError:
            continue
        if not isinstance(obj, dict) or not isinstance(obj.get("name"), str) or not obj["name"]:
            continue
        args_val = obj.get("arguments", {})
        args_str = args_val if isinstance(args_val, str) else json.dumps(args_val, ensure_ascii=False, separators=(",", ":"))
        calls.append({
            "id": f"call_{secrets.token_hex(8)}",
            "type": "function",
            "function": {
                "name": obj["name"],
                "arguments": args_str,
            },
        })
        spans.append(match.span())

    if not spans:
        return text, []

    pieces: list[str] = []
    pos = 0
    for start, end in spans:
        pieces.append(text[pos:start])
        pos = end
    pieces.append(text[pos:])
    return "".join(pieces).strip(), calls


# --- Transport & attested client ---

def parse_host_port(spec: str, default_host: str = "127.0.0.1", default_port: int = 8080) -> tuple[str, int]:
    if ":" not in spec:
        return default_host, int(spec)
    host, _, port_s = spec.rpartition(":")
    return (host or default_host), int(port_s)


class AttestedUnimlClient:
    """Maintains an attested UNIMLKEY1 session and performs HPKE-sealed 'o' exchanges."""

    def __init__(
        self,
        *,
        relay_url: str | None = "http://10.0.2.2:8080",
        guest: str | None = None,
        model_id: str | None = None,
        small_model_id: str | None = None,
        timeout: float = 180.0,
        busy_wait: float = 90.0,
        allow_ordinary: bool = False,
        skip_tdx_quote: bool = False,
        expected_mrtd: bytes | None = None,
        expected_rtmr1: bytes | None = None,
        expected_weights: bytes | None = None,
        expected_small_weights: bytes | None = None,
        expected_tokens: bytes | None = None,
        expected_firmware: bytes | None = None,
    ) -> None:
        self.relay_url = relay_url.rstrip("/") if relay_url else None
        self.guest = guest
        self.guest_addr = parse_host_port(guest, default_port=5035) if guest else None
        self.model_id_override = model_id
        self.timeout = timeout
        self.busy_wait = busy_wait
        self.allow_ordinary = allow_ordinary
        self.skip_tdx_quote = skip_tdx_quote
        self.expected_mrtd = expected_mrtd
        self.expected_rtmr1 = expected_rtmr1
        self.expected_weights = expected_weights
        self.expected_small_weights = expected_small_weights
        self.expected_tokens = expected_tokens
        self.expected_firmware = expected_firmware
        if expected_small_weights is not None:
            self.small_model_id: str | None = small_model_id or KNOWN_MODELS.get(expected_small_weights.hex(), "uniml-small")
        else:
            self.small_model_id = None

        self._lock = threading.Lock()
        self._ks: dict[str, Any] | None = None
        self._quote_regs: dict[str, bytes] | None = None

    def _model_id_for_weights(self, weights: bytes | None) -> str:
        if weights is not None and self.expected_small_weights is not None and self.small_model_id:
            if hmac.compare_digest(weights, self.expected_small_weights):
                return self.small_model_id
        if self.model_id_override:
            return self.model_id_override
        if weights is not None:
            return KNOWN_MODELS.get(weights.hex(), "uniml-local")
        return "uniml-local"

    def current_model_id(self) -> str:
        with self._lock:
            weights = self._ks["weights"] if self._ks else None
        return self._model_id_for_weights(weights)

    def available_model_ids(self) -> list[str]:
        primary = self.current_model_id()
        out = [primary]
        if self.small_model_id and self.small_model_id != primary:
            out.append(self.small_model_id)
        return out

    def is_small_model(self, requested_model: str | None) -> bool:
        if not self.small_model_id or not requested_model:
            return False
        req = requested_model.strip()
        return req == self.small_model_id or req.endswith(f"/{self.small_model_id}") or req == "small"

    def _check_expected_hashes(self, weights: bytes, tokens: bytes, firmware: bytes) -> None:
        if self.expected_weights is not None and not hmac.compare_digest(weights, self.expected_weights):
            raise AttestationError("weights hash does not match --expected-weights")
        if self.expected_tokens is not None and not hmac.compare_digest(tokens, self.expected_tokens):
            raise AttestationError("tokenizer hash does not match --expected-tokens")
        if self.expected_firmware is not None and not hmac.compare_digest(firmware, self.expected_firmware):
            raise AttestationError("GSP firmware hash does not match --expected-firmware")

    def _verify_quote_or_report(self, lines: list[str], want_report_data: bytes) -> dict[str, bytes]:
        quote = _hex_field(lines, "quote")
        report = _hex_field(lines, "report")
        if quote is None and report is None:
            raise AttestationError("response contains neither quote nor report")
        if not self.skip_tdx_quote:
            if quote is None:
                raise AttestationError("response has no TDX quote (refusing report-only attestation)")
            return verify_tdx_quote(
                quote,
                want_report_data,
                expected_mrtd=self.expected_mrtd,
                expected_rtmr1=self.expected_rtmr1,
            )
        data, regs = extract_reportdata_and_regs(report, quote)
        if not hmac.compare_digest(data, want_report_data):
            raise AttestationError("REPORTDATA does not match expected binding")
        if self.expected_mrtd is not None and not hmac.compare_digest(regs["MRTD"], self.expected_mrtd):
            raise AttestationError("MRTD does not match --expected-mrtd")
        if self.expected_rtmr1 is not None and not hmac.compare_digest(regs["RTMR1"], self.expected_rtmr1):
            raise AttestationError("RTMR1 does not match --expected-rtmr1")
        return regs

    def _tcp_exchange(self, kind: bytes, body: bytes) -> str:
        assert self.guest_addr is not None
        host, port = self.guest_addr
        frame = kind + struct.pack(">I", len(body)) + body
        with socket.create_connection((host, port), timeout=self.timeout) as sock:
            sock.settimeout(self.timeout)
            sock.sendall(frame)
            sock.shutdown(socket.SHUT_WR)
            chunks: list[bytes] = []
            while True:
                chunk = sock.recv(65536)
                if not chunk:
                    break
                chunks.append(chunk)
        return b"".join(chunks).decode("utf-8", "replace")

    def _http_post_with_busy_retry(self, path: str, data: bytes, content_type: str) -> str:
        assert self.relay_url is not None
        url = f"{self.relay_url}{path}"
        deadline = time.monotonic() + self.busy_wait
        delay = 0.5
        while True:
            req = urllib.request.Request(
                url,
                data=data,
                method="POST",
                headers={"Content-Type": content_type, "Content-Length": str(len(data))},
            )
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    payload = json.loads(resp.read().decode("utf-8"))
                    if not isinstance(payload, dict) or not isinstance(payload.get("raw"), str):
                        raise RelayError(f"relay returned malformed JSON for {path}")
                    return payload["raw"]
            except urllib.error.HTTPError as exc:
                err_body = exc.read().decode("utf-8", "replace")
                if exc.code == 503 and time.monotonic() < deadline:
                    time.sleep(min(delay, max(0.1, deadline - time.monotonic())))
                    delay = min(3.0, delay + 0.5)
                    continue
                raise RelayError(f"relay {path} returned HTTP {exc.code}: {err_body[:300]}") from exc
            except urllib.error.URLError as exc:
                raise RelayError(f"relay {path} unreachable: {exc.reason}") from exc
            except (OSError, json.JSONDecodeError, UnicodeDecodeError) as exc:
                raise RelayError(f"relay {path} error: {exc}") from exc

    def _tcp_stream_lines(self, kind: bytes, body: bytes):
        assert self.guest_addr is not None
        host, port = self.guest_addr
        frame = kind + struct.pack(">I", len(body)) + body
        with socket.create_connection((host, port), timeout=self.timeout) as sock:
            sock.settimeout(self.timeout)
            sock.sendall(frame)
            sock.shutdown(socket.SHUT_WR)
            buf = b""
            while True:
                chunk = sock.recv(65536)
                if not chunk:
                    break
                buf += chunk
                while b"\n" in buf:
                    line, buf = buf.split(b"\n", 1)
                    yield line.decode("utf-8", "replace").rstrip("\r")
            if buf:
                yield buf.decode("utf-8", "replace").rstrip("\r")

    def _http_stream_lines_with_busy_retry(self, path: str, data: bytes, content_type: str):
        assert self.relay_url is not None
        url = f"{self.relay_url}{path}"
        deadline = time.monotonic() + self.busy_wait
        delay = 0.5
        while True:
            req = urllib.request.Request(
                url,
                data=data,
                method="POST",
                headers={"Content-Type": content_type, "Content-Length": str(len(data))},
            )
            try:
                resp = urllib.request.urlopen(req, timeout=self.timeout)
                break
            except urllib.error.HTTPError as exc:
                err_body = exc.read().decode("utf-8", "replace")
                if exc.code == 503 and time.monotonic() < deadline:
                    time.sleep(min(delay, max(0.1, deadline - time.monotonic())))
                    delay = min(3.0, delay + 0.5)
                    continue
                raise RelayError(f"relay {path} returned HTTP {exc.code}: {err_body[:300]}") from exc
            except urllib.error.URLError as exc:
                raise RelayError(f"relay {path} unreachable: {exc.reason}") from exc
            except OSError as exc:
                raise RelayError(f"relay {path} error: {exc}") from exc
        with resp:
            while True:
                line = resp.readline()
                if not line:
                    break
                yield line.decode("utf-8", "replace").rstrip("\r\n")

    def _send_os_stream(self, sealed_req: bytes):
        if len(sealed_req) > MAX_SEALED_FRAME:
            raise ValueError(f"sealed request exceeds {MAX_SEALED_FRAME} bytes ({len(sealed_req)})")
        if self.guest_addr is not None:
            return self._tcp_stream_lines(b"o", sealed_req)
        return self._http_stream_lines_with_busy_retry("/api/os/stream", sealed_req, "application/octet-stream")

    def _send_key(self, challenge: bytes) -> str:
        if self.guest_addr is not None:
            return self._tcp_exchange(b"k", challenge)
        body = json.dumps({"challenge": challenge.hex()}).encode("utf-8")
        return self._http_post_with_busy_retry("/api/key", body, "application/json")

    def _send_os(self, sealed_req: bytes) -> str:
        if len(sealed_req) > MAX_SEALED_FRAME:
            raise ValueError(f"sealed request exceeds {MAX_SEALED_FRAME} bytes ({len(sealed_req)})")
        if self.guest_addr is not None:
            return self._tcp_exchange(b"o", sealed_req)
        return self._http_post_with_busy_retry("/api/o", sealed_req, "application/octet-stream")

    def ensure_key(self, *, stale_pub: bytes | None = None, force: bool = False) -> tuple[dict[str, Any], dict[str, bytes]]:
        with self._lock:
            if not force and self._ks is not None and self._quote_regs is not None:
                if stale_pub is None or self._ks["seal_pub"] != stale_pub:
                    return self._ks, self._quote_regs

            challenge = os.urandom(32)
            raw_resp = self._send_key(challenge)
            lines = raw_resp.splitlines()
            key_stmt = _hex_field(lines, "key-statement")
            if key_stmt is None:
                preview = " | ".join(lines[:3])
                raise AttestationError(f"missing key-statement in 'k' response ({preview})")
            want = hashlib.sha256(TAG_KEY1 + challenge).digest() + hashlib.sha256(key_stmt).digest()
            regs = self._verify_quote_or_report(lines, want)
            ks = read_key_statement(key_stmt)
            self._check_expected_hashes(ks["weights"], ks["tokens"], ks["firmware"])
            verify_gpu_evidence(
                ks["mode"],
                ks["gpu_chain_hash"],
                ks["gpu_meas_hash"],
                lines,
                allow_ordinary=self.allow_ordinary,
            )
            self._ks = ks
            self._quote_regs = regs
            return ks, regs

    def health(self) -> dict[str, Any]:
        error: str | None = None
        ks: dict[str, Any] | None = None
        regs: dict[str, bytes] | None = None
        with self._lock:
            ks = self._ks
            regs = self._quote_regs
        if ks is None:
            try:
                ks, regs = self.ensure_key()
            except Exception as exc:
                error = str(exc)
        attested = ks is not None and regs is not None
        out: dict[str, Any] = {
            "ok": attested,
            "attested": attested,
            "model": self._model_id_for_weights(ks["weights"] if ks else None),
            "small_model": self.small_model_id,
            "mode": ks["mode"] if ks else None,
            "seal_pub_prefix": ks["seal_pub"].hex()[:16] if ks else None,
            "mrtd": regs["MRTD"].hex() if regs else None,
            "rtmr1": regs["RTMR1"].hex() if regs else None,
            "pinned": {
                "mrtd": self.expected_mrtd is not None,
                "rtmr1": self.expected_rtmr1 is not None,
                "weights": self.expected_weights is not None,
                "small_weights": self.expected_small_weights is not None,
                "tokens": self.expected_tokens is not None,
                "firmware": self.expected_firmware is not None,
            },
            "relay": f"tcp://{self.guest}" if self.guest else self.relay_url,
        }
        if error:
            out["error"] = error
        return out

    def _verify_os_reply(
        self,
        raw_resp: str,
        challenge: bytes,
        question_body: bytes,
        reply_sk: bytes,
        ks: dict[str, Any],
        *,
        use_small: bool = False,
    ) -> tuple[dict[str, Any], dict[str, bytes], str]:
        lines = raw_resp.splitlines()
        sealed_answer = _hex_field(lines, "sealed-answer")
        if sealed_answer is None or len(sealed_answer) < 48:
            preview = " | ".join(lines[:3])
            raise AttestationError(f"missing or malformed sealed-answer ({preview})")
        try:
            plain = hpke_open(reply_sk, sealed_answer[:32], INFO_ANSWER, challenge, sealed_answer[32:])
        except Exception as exc:
            raise AttestationError(f"failed to open sealed answer: {exc}") from exc
        pace_bytes, stmt_bytes = read_reply_plain(plain)
        pace = pace_bytes.decode("utf-8", "replace")

        want = hashlib.sha256(challenge + question_body).digest() + hashlib.sha256(stmt_bytes).digest()
        regs = self._verify_quote_or_report(lines, want)

        st = read_statement_v2(stmt_bytes)
        if not hmac.compare_digest(st["challenge"], challenge):
            raise AttestationError("statement challenge mismatch")
        if st["mode"] != ks["mode"]:
            raise AttestationError("statement GPU mode does not match 'k' key attestation")
        if use_small:
            if self.expected_small_weights is None:
                raise AttestationError("secondary model requested without --expected-small-weights pin")
            if not hmac.compare_digest(st["weights"], self.expected_small_weights):
                raise AttestationError("statement small weights hash does not match --expected-small-weights")
            if self.expected_tokens is not None and not hmac.compare_digest(st["tokens"], self.expected_tokens):
                raise AttestationError("tokenizer hash does not match --expected-tokens")
            if self.expected_firmware is not None and not hmac.compare_digest(st["firmware"], self.expected_firmware):
                raise AttestationError("GSP firmware hash does not match --expected-firmware")
        else:
            if not hmac.compare_digest(st["weights"], ks["weights"]):
                raise AttestationError("statement weights hash does not match 'k' key attestation")
            self._check_expected_hashes(st["weights"], st["tokens"], st["firmware"])
        if not hmac.compare_digest(st["tokens"], ks["tokens"]):
            raise AttestationError("statement tokens hash does not match 'k' key attestation")
        if not hmac.compare_digest(st["firmware"], ks["firmware"]):
            raise AttestationError("statement GSP firmware hash does not match 'k' key attestation")
        verify_gpu_evidence(
            st["mode"],
            st["gpu_chain_hash"],
            st["gpu_meas_hash"],
            lines,
            allow_ordinary=self.allow_ordinary,
        )
        return st, regs, pace

    def chat_structured(
        self,
        messages: list[tuple[int, str]],
        max_new: int,
        *,
        use_small: bool = False,
    ) -> tuple[dict[str, Any], dict[str, bytes], str]:
        from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey

        ks, _ = self.ensure_key()
        cur_msgs = trim_messages(messages)
        rekeyed = False
        retrimmed = False

        while True:
            question_body = encode_structured_body(max_new, cur_msgs, use_small=use_small)
            challenge = os.urandom(32)
            reply_sk = os.urandom(32)
            reply_pub = X25519PrivateKey.from_private_bytes(reply_sk).public_key().public_bytes_raw()
            ephem_sk = os.urandom(32)
            inner = challenge + reply_pub + question_body
            enc, ct = hpke_seal(ephem_sk, ks["seal_pub"], INFO_QUESTION, b"", inner)
            raw_resp = self._send_os(enc + ct)

            if "sealed question did not open" in raw_resp and not rekeyed:
                rekeyed = True
                ks, _ = self.ensure_key(stale_pub=ks["seal_pub"])
                continue

            if "positions there is room for" in raw_resp and not retrimmed:
                retrimmed = True
                cur_msgs = trim_messages(
                    cur_msgs,
                    max_tokens=int(MAX_PROMPT_TOKENS * 0.6),
                    max_bytes=int(MAX_BODY_BYTES * 0.6),
                )
                continue

            return self._verify_os_reply(raw_resp, challenge, question_body, reply_sk, ks, use_small=use_small)

    def chat_structured_stream(
        self,
        messages: list[tuple[int, str]],
        max_new: int,
        *,
        use_small: bool = False,
    ):
        """Yields `("chunk", utf8_bytes)` as sealed chunks arrive, then `("done", (st, regs, pace))`
        after verifying the final `UNIMLANS2` + TDX quote + GPU SPDM proof and checking that the
        concatenated streamed bytes equal `st["text"]` byte-for-byte."""
        from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey

        ks, _ = self.ensure_key()
        cur_msgs = trim_messages(messages)
        rekeyed = False
        retrimmed = False

        while True:
            question_body = encode_structured_body(max_new, cur_msgs, use_small=use_small, stream=True)
            challenge = os.urandom(32)
            reply_sk = os.urandom(32)
            reply_pub = X25519PrivateKey.from_private_bytes(reply_sk).public_key().public_bytes_raw()
            ephem_sk = os.urandom(32)
            inner = challenge + reply_pub + question_body
            enc, ct = hpke_seal(ephem_sk, ks["seal_pub"], INFO_QUESTION, b"", inner)

            seq = 0
            acc = bytearray()
            other_lines: list[str] = []
            saw_chunk = False
            retry = False
            for line in self._send_os_stream(enc + ct):
                if not saw_chunk and "sealed question did not open" in line and not rekeyed:
                    rekeyed = True
                    ks, _ = self.ensure_key(stale_pub=ks["seal_pub"])
                    retry = True
                    break
                if not saw_chunk and "positions there is room for" in line and not retrimmed:
                    retrimmed = True
                    cur_msgs = trim_messages(
                        cur_msgs,
                        max_tokens=int(MAX_PROMPT_TOKENS * 0.6),
                        max_bytes=int(MAX_BODY_BYTES * 0.6),
                    )
                    retry = True
                    break
                if line.startswith("sealed-chunk:"):
                    saw_chunk = True
                    raw_hex = line[len("sealed-chunk:"):].strip()
                    try:
                        blob = bytes.fromhex(raw_hex)
                        if len(blob) < 48:
                            raise ValueError("sealed-chunk too short")
                        aad = challenge + struct.pack("<I", seq)
                        chunk_bytes = hpke_open(reply_sk, blob[:32], INFO_CHUNK, aad, blob[32:])
                    except Exception as exc:
                        raise AttestationError(f"failed to open sealed-chunk {seq}: {exc}") from exc
                    seq += 1
                    acc.extend(chunk_bytes)
                    if chunk_bytes:
                        yield ("chunk", chunk_bytes)
                else:
                    other_lines.append(line)
            if retry:
                continue

            st, regs, pace = self._verify_os_reply(
                "\n".join(other_lines),
                challenge,
                question_body,
                reply_sk,
                ks,
                use_small=use_small,
            )
            if bytes(acc) != st["text"]:
                raise AttestationError(
                    f"streamed chunk bytes ({len(acc)}) do not match attested UNIMLANS2 text ({len(st['text'])})"
                )
            yield ("done", (st, regs, pace))
            return


# --- OpenAI HTTP server ---

def _model_card(model_id: str) -> dict[str, Any]:
    return {
        "id": model_id,
        "object": "model",
        "created": 1700000000,
        "owned_by": "uniml",
        "root": model_id,
    }


def make_handler(
    client: AttestedUnimlClient,
    default_max_tokens: int = 1024,
    compact_tools: bool = True,
    quiet: bool = False,
):
    class Handler(BaseHTTPRequestHandler):
        server_version = "uniml-openai-proxy"
        protocol_version = "HTTP/1.1"

        def log_message(self, fmt: str, *args: Any) -> None:
            if not quiet:
                sys.stderr.write("%s %s\n" % (time.strftime("%H:%M:%S"), fmt % args))

        def _cors_headers(self) -> None:
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")

        def _send_json(self, status: int, obj: dict[str, Any]) -> None:
            body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
            self.close_connection = True
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("Connection", "close")
            self._cors_headers()
            self.end_headers()
            self.wfile.write(body)

        def _send_error(self, status: int, message: str, err_type: str = "invalid_request_error") -> None:
            self._send_json(status, {"error": {"message": message, "type": err_type}})

        def _send_sse(self, events: list[dict[str, Any]]) -> None:
            self.close_connection = True
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("X-Accel-Buffering", "no")
            self.send_header("Connection", "close")
            self._cors_headers()
            self.end_headers()
            for ev in events:
                line = f"data: {json.dumps(ev, ensure_ascii=False)}\n\n".encode("utf-8")
                self.wfile.write(line)
            self.wfile.write(b"data: [DONE]\n\n")
            self.wfile.flush()

        def do_OPTIONS(self) -> None:
            self.send_response(204)
            self.send_header("Content-Length", "0")
            self._cors_headers()
            self.end_headers()

        def do_GET(self) -> None:
            path = self.path.split("?", 1)[0]
            if path == "/health":
                return self._send_json(200, client.health())
            if path == "/v1/models":
                mids = client.available_model_ids()
                return self._send_json(200, {"object": "list", "data": [_model_card(m) for m in mids]})
            if path.startswith("/v1/models/"):
                requested = path[len("/v1/models/"):]
                mids = client.available_model_ids()
                if requested in mids:
                    return self._send_json(200, _model_card(requested))
                return self._send_error(404, f"model {requested!r} not found", "not_found_error")
            return self._send_error(404, "not found", "not_found_error")

        def do_POST(self) -> None:
            path = self.path.split("?", 1)[0]
            if path != "/v1/chat/completions":
                return self._send_error(404, "not found", "not_found_error")

            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                return self._send_error(400, "invalid Content-Length")
            if length <= 0 or length > 8 * 1024 * 1024:
                return self._send_error(400, "invalid request body size")
            raw_body = self.rfile.read(length)
            if len(raw_body) != length:
                return self._send_error(400, "truncated request body")

            try:
                req = json.loads(raw_body.decode("utf-8"))
                if not isinstance(req, dict):
                    raise ValueError("request body must be a JSON object")
                tools = req.get("tools")
                if tools is not None and not isinstance(tools, list):
                    raise ValueError("tools must be a list")
                tool_choice = req.get("tool_choice")
                req_model = req.get("model")
                use_small = client.is_small_model(str(req_model) if req_model is not None else None)
                target_model_id = (
                    client.small_model_id
                    if (use_small and client.small_model_id)
                    else client._model_id_for_weights(
                        (client._ks["weights"] if client._ks else None) or client.expected_weights
                    )
                )
                tool_format = (
                    "xml"
                    if ("coder" in target_model_id.lower() or "coder" in str(req_model or "").lower())
                    else "json"
                )
                messages = convert_openai_messages(
                    req.get("messages"),
                    tools=tools,
                    tool_choice=tool_choice,
                    compact_tools=compact_tools,
                    tool_format=tool_format,
                )
                raw_max = req.get("max_completion_tokens")
                if raw_max is None:
                    raw_max = req.get("max_tokens")
                if raw_max is None:
                    max_new = default_max_tokens
                else:
                    max_new = int(raw_max)
                    if max_new <= 0:
                        raise ValueError("max_tokens must be positive")
                max_new = min(max_new, MAX_CONTEXT_POS)
                stream = bool(req.get("stream", False))
                stream_options = req.get("stream_options") if isinstance(req.get("stream_options"), dict) else {}
                include_usage = bool(stream_options.get("include_usage", False))
                stop = req.get("stop")
            except (ValueError, TypeError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                return self._send_error(400, str(exc))

            t_start = time.monotonic()
            stream = bool(req.get("stream", False))
            if stream:
                cid = f"chatcmpl-{secrets.token_hex(12)}"
                created = int(time.time())
                model_id = (
                    client.small_model_id
                    if (use_small and client.small_model_id)
                    else client._model_id_for_weights(client._ks["weights"] if client._ks else None)
                )
                stop_seqs = [stop] if isinstance(stop, str) else ([s for s in stop if isinstance(s, str)] if isinstance(stop, list) else [])
                tool_active = bool(tools and tool_choice != "none")
                headers_sent = False
                buf_text = ""
                held_for_tool = False
                stopped_early = False
                final_res: tuple[dict[str, Any], dict[str, bytes], str] | None = None

                def _emit_sse(obj: dict[str, Any]) -> None:
                    self.wfile.write(f"data: {json.dumps(obj, ensure_ascii=False)}\n\n".encode("utf-8"))
                    self.wfile.flush()

                def _open_sse() -> None:
                    nonlocal headers_sent
                    if headers_sent:
                        return
                    headers_sent = True
                    self.close_connection = True
                    self.send_response(200)
                    self.send_header("Content-Type", "text/event-stream; charset=utf-8")
                    self.send_header("Cache-Control", "no-cache")
                    self.send_header("X-Accel-Buffering", "no")
                    self.send_header("Connection", "close")
                    self._cors_headers()
                    self.end_headers()
                    _emit_sse({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "choices": [{"index": 0, "delta": {"role": "assistant", "content": ""}, "finish_reason": None}],
                    })

                try:
                    for ev_kind, ev_val in client.chat_structured_stream(messages, max_new, use_small=use_small):
                        if ev_kind == "chunk":
                            part = ev_val.decode("utf-8", "replace")
                            if not part:
                                continue
                            if stop_seqs or tool_active:
                                buf_text += part
                                if tool_active and ("<tool_call" in buf_text or held_for_tool):
                                    held_for_tool = True
                                    continue
                                if stop_seqs:
                                    cut, stopped_early = apply_stop_sequences(buf_text, stop)
                                    if stopped_early:
                                        continue
                                safe_len = len(buf_text) - (12 if tool_active else 0)
                                if safe_len > 0:
                                    to_emit = buf_text[:safe_len]
                                    buf_text = buf_text[safe_len:]
                                    _open_sse()
                                    _emit_sse({
                                        "id": cid,
                                        "object": "chat.completion.chunk",
                                        "created": created,
                                        "model": model_id,
                                        "choices": [{"index": 0, "delta": {"content": to_emit}, "finish_reason": None}],
                                    })
                            else:
                                _open_sse()
                                _emit_sse({
                                    "id": cid,
                                    "object": "chat.completion.chunk",
                                    "created": created,
                                    "model": model_id,
                                    "choices": [{"index": 0, "delta": {"content": part}, "finish_reason": None}],
                                })
                        else:
                            final_res = ev_val
                except AttestationError as exc:
                    if not headers_sent:
                        return self._send_error(502, f"attestation failed: {exc}", "attestation_error")
                    _emit_sse({"error": {"message": f"attestation failed: {exc}", "type": "attestation_error"}})
                    self.wfile.write(b"data: [DONE]\n\n")
                    self.wfile.flush()
                    return
                except RelayError as exc:
                    if not headers_sent:
                        return self._send_error(502, str(exc), "relay_error")
                    _emit_sse({"error": {"message": str(exc), "type": "relay_error"}})
                    self.wfile.write(b"data: [DONE]\n\n")
                    self.wfile.flush()
                    return
                except Exception as exc:
                    if not headers_sent:
                        return self._send_error(502, f"proxy error: {exc}", "proxy_error")
                    _emit_sse({"error": {"message": f"proxy error: {exc}", "type": "proxy_error"}})
                    self.wfile.write(b"data: [DONE]\n\n")
                    self.wfile.flush()
                    return

                assert final_res is not None
                st, regs, pace = final_res
                wall_s = time.monotonic() - t_start
                model_id = client.small_model_id if (use_small and client.small_model_id) else client._model_id_for_weights(st["weights"])
                fingerprint = f"tdx-{regs['MRTD'].hex()[:8]}-gpu-{st['mode']}"
                usage = {
                    "prompt_tokens": len(st["went"]),
                    "completion_tokens": len(st["came"]),
                    "total_tokens": len(st["went"]) + len(st["came"]),
                }
                if not quiet:
                    sys.stderr.write(
                        f"{time.strftime('%H:%M:%S')} stream model={model_id} msgs={len(messages)} "
                        f"in={len(st['went'])} out={len(st['came'])} wall={wall_s:.2f}s pace={pace}\n"
                    )
                _open_sse()
                tool_calls: list[dict[str, Any]] = []
                if tool_active and buf_text:
                    rem_text, _ = apply_stop_sequences(buf_text, stop)
                    content_tail, tool_calls = parse_qwen_tool_calls(rem_text)
                    if content_tail:
                        _emit_sse({
                            "id": cid,
                            "object": "chat.completion.chunk",
                            "created": created,
                            "model": model_id,
                            "system_fingerprint": fingerprint,
                            "choices": [{"index": 0, "delta": {"content": content_tail}, "finish_reason": None}],
                        })
                    if tool_calls:
                        delta_tcs = [
                            {"index": i, "id": tc["id"], "type": "function", "function": tc["function"]}
                            for i, tc in enumerate(tool_calls)
                        ]
                        _emit_sse({
                            "id": cid,
                            "object": "chat.completion.chunk",
                            "created": created,
                            "model": model_id,
                            "system_fingerprint": fingerprint,
                            "choices": [{"index": 0, "delta": {"tool_calls": delta_tcs}, "finish_reason": None}],
                        })
                elif buf_text:
                    rem_text, _ = apply_stop_sequences(buf_text, stop)
                    if rem_text:
                        _emit_sse({
                            "id": cid,
                            "object": "chat.completion.chunk",
                            "created": created,
                            "model": model_id,
                            "system_fingerprint": fingerprint,
                            "choices": [{"index": 0, "delta": {"content": rem_text}, "finish_reason": None}],
                        })
                finish_reason = "tool_calls" if tool_calls else ("length" if len(st["came"]) >= max_new else "stop")
                _emit_sse({
                    "id": cid,
                    "object": "chat.completion.chunk",
                    "created": created,
                    "model": model_id,
                    "system_fingerprint": fingerprint,
                    "choices": [{"index": 0, "delta": {}, "finish_reason": finish_reason}],
                })
                if include_usage:
                    _emit_sse({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "system_fingerprint": fingerprint,
                        "choices": [],
                        "usage": usage,
                    })
                self.wfile.write(b"data: [DONE]\n\n")
                self.wfile.flush()
                return

            try:
                st, regs, pace = client.chat_structured(messages, max_new, use_small=use_small)
            except AttestationError as exc:
                return self._send_error(502, f"attestation failed: {exc}", "attestation_error")
            except RelayError as exc:
                return self._send_error(502, str(exc), "relay_error")
            except Exception as exc:
                return self._send_error(502, f"proxy error: {exc}", "proxy_error")
            wall_s = time.monotonic() - t_start

            raw_text = st["text"].decode("utf-8", "replace")
            raw_text, _stopped = apply_stop_sequences(raw_text, stop)

            tool_calls: list[dict[str, Any]] = []
            if tools and tool_choice != "none":
                content_text, tool_calls = parse_qwen_tool_calls(raw_text)
            else:
                content_text = raw_text

            if tool_calls:
                finish_reason = "tool_calls"
            elif len(st["came"]) >= max_new:
                finish_reason = "length"
            else:
                finish_reason = "stop"

            model_id = client.small_model_id if (use_small and client.small_model_id) else client._model_id_for_weights(st["weights"])
            if not quiet:
                sys.stderr.write(
                    f"{time.strftime('%H:%M:%S')} chat model={model_id} msgs={len(messages)} "
                    f"in={len(st['went'])} out={len(st['came'])} wall={wall_s:.2f}s pace={pace}\n"
                )
            created = int(time.time())
            cid = f"chatcmpl-{secrets.token_hex(12)}"
            fingerprint = f"tdx-{regs['MRTD'].hex()[:8]}-gpu-{st['mode']}"
            usage = {
                "prompt_tokens": len(st["went"]),
                "completion_tokens": len(st["came"]),
                "total_tokens": len(st["went"]) + len(st["came"]),
            }

            if stream:
                events: list[dict[str, Any]] = []
                if tool_calls:
                    events.append({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "system_fingerprint": fingerprint,
                        "choices": [{"index": 0, "delta": {"role": "assistant"}, "finish_reason": None}],
                    })
                    if content_text:
                        events.append({
                            "id": cid,
                            "object": "chat.completion.chunk",
                            "created": created,
                            "model": model_id,
                            "system_fingerprint": fingerprint,
                            "choices": [{"index": 0, "delta": {"content": content_text}, "finish_reason": None}],
                        })
                    delta_tcs = [
                        {
                            "index": i,
                            "id": tc["id"],
                            "type": "function",
                            "function": tc["function"],
                        }
                        for i, tc in enumerate(tool_calls)
                    ]
                    events.append({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "system_fingerprint": fingerprint,
                        "choices": [{"index": 0, "delta": {"tool_calls": delta_tcs}, "finish_reason": None}],
                    })
                else:
                    events.append({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "system_fingerprint": fingerprint,
                        "choices": [{"index": 0, "delta": {"role": "assistant", "content": ""}, "finish_reason": None}],
                    })
                    if content_text:
                        chunk_size = 64
                        for start in range(0, len(content_text), chunk_size):
                            events.append({
                                "id": cid,
                                "object": "chat.completion.chunk",
                                "created": created,
                                "model": model_id,
                                "system_fingerprint": fingerprint,
                                "choices": [{
                                    "index": 0,
                                    "delta": {"content": content_text[start:start + chunk_size]},
                                    "finish_reason": None,
                                }],
                            })
                events.append({
                    "id": cid,
                    "object": "chat.completion.chunk",
                    "created": created,
                    "model": model_id,
                    "system_fingerprint": fingerprint,
                    "choices": [{"index": 0, "delta": {}, "finish_reason": finish_reason}],
                })
                if include_usage:
                    events.append({
                        "id": cid,
                        "object": "chat.completion.chunk",
                        "created": created,
                        "model": model_id,
                        "system_fingerprint": fingerprint,
                        "choices": [],
                        "usage": usage,
                    })
                return self._send_sse(events)

            message: dict[str, Any] = {
                "role": "assistant",
                "content": (content_text or None) if tool_calls else content_text,
            }
            if tool_calls:
                message["tool_calls"] = tool_calls
            return self._send_json(200, {
                "id": cid,
                "object": "chat.completion",
                "created": created,
                "model": model_id,
                "system_fingerprint": fingerprint,
                "choices": [{
                    "index": 0,
                    "message": message,
                    "finish_reason": finish_reason,
                }],
                "usage": usage,
            })

    return Handler


def _parse_hex32(val: str | None, name: str) -> bytes | None:
    if not val:
        return None
    raw = bytes.fromhex(val.strip())
    if len(raw) != 32:
        raise ValueError(f"{name} must be 32 bytes (64 hex chars)")
    return raw


def _parse_hex48(val: str | None, name: str) -> bytes | None:
    if not val:
        return None
    raw = bytes.fromhex(val.strip())
    if len(raw) != 48:
        raise ValueError(f"{name} must be 48 bytes (96 hex chars)")
    return raw


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--listen", default=os.environ.get("UNIML_OPENAI_LISTEN", "127.0.0.1:8080"),
                   help="HOST:PORT to listen on (default 127.0.0.1:8080)")
    p.add_argument("--relay", default=os.environ.get("UNIML_RELAY_URL", "http://10.0.2.2:8080"),
                   help="uniml os-server.py HTTP relay URL (default http://10.0.2.2:8080)")
    p.add_argument("--guest", default=os.environ.get("UNIML_GUEST"),
                   help="optional direct guest TCP HOST:PORT (overrides --relay)")
    p.add_argument("--model-id", default=os.environ.get("UNIML_MODEL_ID"),
                   help="override advertised primary model id")
    p.add_argument("--small-model-id", default=os.environ.get("UNIML_SMALL_MODEL_ID"),
                   help="override advertised secondary model id")
    p.add_argument("--default-max-tokens", type=int, default=1024)
    p.add_argument("--no-compact-tools", action="store_true",
                   help="send full verbatim tool descriptions instead of compacting them")
    p.add_argument("--timeout", type=float, default=180.0)
    p.add_argument("--busy-wait", type=float, default=90.0)
    p.add_argument("--allow-ordinary", action="store_true",
                   help="allow GPU ordinary mode=0 (local dev only)")
    p.add_argument("--skip-tdx-quote", action="store_true",
                   help="skip TDX Quote v4 signature chain verification (test-only)")
    p.add_argument("--expected-mrtd", default=os.environ.get("UNIML_EXPECTED_MRTD"),
                   help="expected 48-byte MRTD in hex")
    p.add_argument("--expected-rtmr1", default=os.environ.get("UNIML_EXPECTED_RTMR1"),
                   help="expected 48-byte RTMR1 in hex")
    p.add_argument("--expected-weights", default=os.environ.get("UNIML_EXPECTED_WEIGHTS"),
                   help="expected 32-byte primary weights SHA-256 in hex")
    p.add_argument("--expected-small-weights", default=os.environ.get("UNIML_EXPECTED_SMALL_WEIGHTS"),
                   help="expected 32-byte secondary (small) weights SHA-256 in hex")
    p.add_argument("--expected-tokens", default=os.environ.get("UNIML_EXPECTED_TOKENS"),
                   help="expected 32-byte tokenizer SHA-256 in hex")
    p.add_argument("--expected-firmware", default=os.environ.get("UNIML_EXPECTED_FIRMWARE"),
                   help="expected 32-byte GSP firmware SHA-256 in hex")
    p.add_argument("--quiet", action="store_true")
    args = p.parse_args()

    client = AttestedUnimlClient(
        relay_url=None if args.guest else args.relay,
        guest=args.guest,
        model_id=args.model_id,
        small_model_id=args.small_model_id,
        timeout=args.timeout,
        busy_wait=args.busy_wait,
        allow_ordinary=args.allow_ordinary,
        skip_tdx_quote=args.skip_tdx_quote,
        expected_mrtd=_parse_hex48(args.expected_mrtd, "--expected-mrtd"),
        expected_rtmr1=_parse_hex48(args.expected_rtmr1, "--expected-rtmr1"),
        expected_weights=_parse_hex32(args.expected_weights, "--expected-weights"),
        expected_small_weights=_parse_hex32(args.expected_small_weights, "--expected-small-weights"),
        expected_tokens=_parse_hex32(args.expected_tokens, "--expected-tokens"),
        expected_firmware=_parse_hex32(args.expected_firmware, "--expected-firmware"),
    )

    try:
        health = client.health()
        if not args.quiet:
            if health["attested"]:
                print(
                    f"uniml openai-proxy: attested model={health['model']} mode={health['mode']} "
                    f"seal_pub={health['seal_pub_prefix']}... mrtd={health['mrtd'][:16]}...",
                    flush=True,
                )
            else:
                print(f"uniml openai-proxy: initial attestation deferred ({health.get('error')})", flush=True)
    except Exception as exc:
        if not args.quiet:
            print(f"uniml openai-proxy: initial attestation deferred ({exc})", flush=True)

    bind_host, bind_port = parse_host_port(args.listen, default_host="127.0.0.1", default_port=8080)
    server = ThreadingHTTPServer(
        (bind_host, bind_port),
        make_handler(
            client,
            default_max_tokens=args.default_max_tokens,
            compact_tools=not args.no_compact_tools,
            quiet=args.quiet,
        ),
    )
    signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
    print(
        f"uniml openai-proxy: listening on http://{bind_host}:{bind_port}/v1 "
        f"-> {('tcp://' + args.guest) if args.guest else args.relay}",
        flush=True,
    )
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
