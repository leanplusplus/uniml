#!/usr/bin/env python3
"""Untrusted HTTP relay and static file server for uniml's Confidential LLM OS.

    scripts/os-server.py [--listen 127.0.0.1:8080] [--guest 127.0.0.1:5035]
                         [--landing index|os] [--model-hint qwen3-4b]

Serves docs/ and forwards ONLY raw 'k', 'e', and 'o' TCP frames to the running
gpu-boot guest on 127.0.0.1:5035. Firmware loading, weight upload, and cleartext
endpoints ('i', 'p', 'a', 'f', 'b', 'g', 's', 'c', 'w', 't', 'q') are never
exposed or forwarded by this relay.

All concurrent guest connections are serialized by a lock with bounded queue
depth and timeout, returning HTTP 503 when the guest is busy serving another
visitor. The browser verifies every key, prompt, reply, Intel TDX quote, and
NVIDIA H100 P-384 SPDM attestation locally; this process is untrusted.
"""
import argparse
import json
import os
import signal
import socket
import struct
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOCS_DIR = os.path.realpath(os.path.join(ROOT, "docs"))
ALLOWED_FRAMES = frozenset({b"k", b"e", b"o"})
MAX_SEALED_FRAME = 262144

MIME_TYPES = {
    ".html": "text/html; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".json": "application/json; charset=utf-8",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".txt": "text/plain; charset=utf-8",
}


class BusyError(RuntimeError):
    """Raised when the guest queue is full or the lock wait times out."""


class GuestRelay:
    """Serializes single-frame 'k'/'e'/'o' exchanges with the guest TCP port."""

    def __init__(self, host, port, timeout=180, busy_timeout=15.0, max_queue=8, health_ttl=2.0):
        self.host = host
        self.port = port
        self.timeout = timeout
        self.busy_timeout = busy_timeout
        self.health_ttl = health_ttl
        self._lock = threading.Lock()
        self._queue_sem = threading.BoundedSemaphore(max(1, max_queue))
        self._health_lock = threading.Lock()
        self._last_probe_ts = 0.0
        self._last_probe_ok = False

    def is_busy(self):
        return self._lock.locked()

    def _record_probe(self, ok):
        with self._health_lock:
            self._last_probe_ts = time.monotonic()
            self._last_probe_ok = ok

    def check_reachable(self):
        now = time.monotonic()
        with self._health_lock:
            if now - self._last_probe_ts < self.health_ttl:
                return self._last_probe_ok
        if not self._lock.acquire(blocking=False):
            return True
        try:
            try:
                with socket.create_connection((self.host, self.port), timeout=0.5):
                    ok = True
            except OSError:
                ok = False
            self._record_probe(ok)
            return ok
        finally:
            self._lock.release()

    def exchange_frame(self, kind, body):
        if kind not in ALLOWED_FRAMES:
            raise ValueError(f"forbidden frame kind: {kind!r}")
        if kind == b"k":
            if len(body) != 32:
                raise ValueError("key challenge must be 32 bytes")
        else:
            if not 48 <= len(body) <= MAX_SEALED_FRAME:
                raise ValueError(f"sealed frame body must be 48..{MAX_SEALED_FRAME} bytes")
        frame = kind + struct.pack(">I", len(body)) + body

        if not self._queue_sem.acquire(blocking=False):
            raise BusyError("guest queue is full; please retry shortly")
        try:
            acquired = self._lock.acquire(timeout=self.busy_timeout)
            if not acquired:
                raise BusyError("guest is busy serving another visitor; please retry")
            try:
                with socket.create_connection((self.host, self.port), timeout=self.timeout) as sock:
                    sock.settimeout(self.timeout)
                    sock.sendall(frame)
                    sock.shutdown(socket.SHUT_WR)
                    chunks = []
                    while True:
                        chunk = sock.recv(65536)
                        if not chunk:
                            break
                        chunks.append(chunk)
                self._record_probe(True)
                return b"".join(chunks).decode("utf-8", "replace")
            except OSError:
                self._record_probe(False)
                raise
            finally:
                self._lock.release()
        finally:
            self._queue_sem.release()

    def stream_frame(self, kind, body):
        if kind != b"o":
            raise ValueError(f"streaming only allows 'o' frames, got {kind!r}")
        if not 48 <= len(body) <= MAX_SEALED_FRAME:
            raise ValueError(f"sealed frame body must be 48..{MAX_SEALED_FRAME} bytes")
        frame = kind + struct.pack(">I", len(body)) + body

        if not self._queue_sem.acquire(blocking=False):
            raise BusyError("guest queue is full; please retry shortly")
        try:
            acquired = self._lock.acquire(timeout=self.busy_timeout)
            if not acquired:
                raise BusyError("guest is busy serving another visitor; please retry")
            try:
                with socket.create_connection((self.host, self.port), timeout=self.timeout) as sock:
                    sock.settimeout(self.timeout)
                    sock.sendall(frame)
                    sock.shutdown(socket.SHUT_WR)
                    while True:
                        chunk = sock.recv(65536)
                        if not chunk:
                            break
                        yield chunk
                self._record_probe(True)
            except OSError:
                self._record_probe(False)
                raise
            finally:
                self._lock.release()
        finally:
            self._queue_sem.release()


def make_handler(relay, docs_dir=DOCS_DIR, landing="index", model_hint="", quiet=False):
    real_docs = os.path.realpath(docs_dir)
    landing_file = "os.html" if landing == "os" else "index.html"

    class Handler(BaseHTTPRequestHandler):
        server_version = "uniml-os-relay"
        protocol_version = "HTTP/1.1"

        def log_message(self, fmt, *args):
            if not quiet:
                sys.stderr.write("%s %s\n" % (time.strftime("%H:%M:%S"), fmt % args))

        def _send(self, status, content_type, body, cors=False, head_only=False, content_length=None):
            if status >= 400:
                self.close_connection = True
            length = len(body) if content_length is None else content_length
            self.send_response(status)
            if content_type:
                self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(length))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            if status >= 400:
                self.send_header("Connection", "close")
            if cors:
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Methods", "GET, HEAD, POST, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type")
            self.end_headers()
            if not head_only and body:
                self.wfile.write(body)

        def _json(self, status, obj, cors=True, head_only=False):
            self._send(
                status,
                "application/json; charset=utf-8",
                json.dumps(obj).encode("utf-8"),
                cors=cors,
                head_only=head_only,
            )

        def _serve_file(self, rel_path, head_only=False):
            candidate = os.path.realpath(os.path.join(real_docs, rel_path.lstrip("/")))
            if candidate != real_docs and not candidate.startswith(real_docs + os.sep):
                return self._json(403, {"error": "forbidden"}, cors=False, head_only=head_only)
            if not os.path.isfile(candidate):
                return self._json(404, {"error": "not found"}, cors=False, head_only=head_only)
            _, ext = os.path.splitext(candidate)
            mime = MIME_TYPES.get(ext.lower(), "application/octet-stream")
            if head_only:
                return self._send(200, mime, b"", head_only=True, content_length=os.path.getsize(candidate))
            with open(candidate, "rb") as f:
                self._send(200, mime, f.read())

        def do_OPTIONS(self):
            self._send(204, "text/plain; charset=utf-8", b"", cors=True)

        def _handle_read(self, head_only=False):
            path = self.path.split("?", 1)[0]
            if path == "/favicon.ico":
                return self._send(204, None, b"", head_only=True)
            if path == "/":
                return self._serve_file(landing_file, head_only=head_only)
            if path == "/os":
                return self._serve_file("os.html", head_only=head_only)
            if path == "/api/health":
                reachable = relay.check_reachable()
                return self._json(200, {
                    "ok": reachable,
                    "guestReachable": reachable,
                    "busy": relay.is_busy(),
                    "modelHint": model_hint,
                    "landing": landing,
                }, head_only=head_only)
            if path == "/api/info":
                reachable = relay.check_reachable()
                return self._json(200, {
                    "ok": reachable,
                    "guestReachable": reachable,
                    "busy": relay.is_busy(),
                    "modelHint": model_hint,
                    "landing": landing,
                    "guest": f"{relay.host}:{relay.port}",
                    "allowed_frames": ["k", "e", "o"],
                    "untrusted_relay": True,
                }, head_only=head_only)
            if path.startswith("/api/"):
                return self._json(404, {"error": "not found"}, head_only=head_only)
            return self._serve_file(path, head_only=head_only)

        def do_HEAD(self):
            self._handle_read(head_only=True)

        def do_GET(self):
            self._handle_read(head_only=False)

        def do_POST(self):
            path = self.path.split("?", 1)[0]
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                return self._json(400, {"error": "invalid Content-Length"})

            if path == "/api/key":
                if not 0 < length <= 512:
                    return self._json(400, {"error": "expected small JSON challenge"})
                try:
                    raw = self.rfile.read(length)
                    data = json.loads(raw.decode("utf-8"))
                    challenge = bytes.fromhex(str(data["challenge"]).strip())
                    if len(challenge) != 32:
                        raise ValueError("challenge must be 32 bytes")
                except (ValueError, KeyError, TypeError, UnicodeDecodeError) as exc:
                    return self._json(400, {"error": str(exc)})
                try:
                    resp = relay.exchange_frame(b"k", challenge)
                    return self._json(200, {"raw": resp})
                except BusyError as exc:
                    return self._json(503, {"error": str(exc), "busy": True})
                except (OSError, ValueError) as exc:
                    return self._json(502, {"error": str(exc)})

            if path == "/api/os/stream":
                if not 48 <= length <= MAX_SEALED_FRAME:
                    return self._json(400, {"error": f"sealed frame must be 48..{MAX_SEALED_FRAME} bytes"})
                body = self.rfile.read(length)
                if len(body) != length:
                    return self._json(400, {"error": "truncated request body"})
                try:
                    gen = relay.stream_frame(b"o", body)
                    first = next(gen, b"")
                except BusyError as exc:
                    return self._json(503, {"error": str(exc), "busy": True})
                except (OSError, ValueError) as exc:
                    return self._json(502, {"error": str(exc)})
                self.close_connection = True
                self.send_response(200)
                self.send_header("Content-Type", "text/plain; charset=utf-8")
                self.send_header("Transfer-Encoding", "chunked")
                self.send_header("Cache-Control", "no-store")
                self.send_header("X-Accel-Buffering", "no")
                self.send_header("X-Content-Type-Options", "nosniff")
                self.send_header("Connection", "close")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.end_headers()
                try:
                    def _write_chunk(b):
                        if b:
                            self.wfile.write(f"{len(b):x}\r\n".encode("ascii") + b + b"\r\n")
                            self.wfile.flush()
                    _write_chunk(first)
                    for part in gen:
                        _write_chunk(part)
                    self.wfile.write(b"0\r\n\r\n")
                    self.wfile.flush()
                except OSError:
                    pass
                return

            if path in ("/api/e", "/api/o"):
                kind = path[-1:].encode("ascii")
                if not 48 <= length <= MAX_SEALED_FRAME:
                    return self._json(400, {"error": f"sealed frame must be 48..{MAX_SEALED_FRAME} bytes"})
                body = self.rfile.read(length)
                if len(body) != length:
                    return self._json(400, {"error": "truncated request body"})
                try:
                    resp = relay.exchange_frame(kind, body)
                    return self._json(200, {"raw": resp})
                except BusyError as exc:
                    return self._json(503, {"error": str(exc), "busy": True})
                except (OSError, ValueError) as exc:
                    return self._json(502, {"error": str(exc)})

            if path.startswith("/api/"):
                return self._json(403, {"error": "only 'k', 'e', and 'o' frames are allowed"})
            return self._json(404, {"error": "not found"})

    return Handler


def parse_host_port(spec, default_host="127.0.0.1", default_port=5035):
    if ":" not in spec:
        return default_host, int(spec)
    host, _, port_s = spec.rpartition(":")
    return (host or default_host), int(port_s)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--listen", default=os.environ.get("UNIML_HTTP_LISTEN"), help="HOST:PORT to listen on")
    p.add_argument("--bind", default=os.environ.get("UNIML_HTTP_BIND", "127.0.0.1"))
    p.add_argument("--port", type=int, default=int(os.environ.get("UNIML_HTTP_PORT", "8080")))
    p.add_argument("--guest", default=os.environ.get("UNIML_GUEST", "127.0.0.1:5035"))
    p.add_argument("--landing", choices=("index", "os"), default=os.environ.get("UNIML_LANDING", "index"))
    p.add_argument("--model-hint", default=os.environ.get("UNIML_MODEL_HINT", ""))
    p.add_argument("--timeout", type=int, default=int(os.environ.get("UNIML_TIMEOUT", "180")))
    p.add_argument("--busy-timeout", type=float, default=float(os.environ.get("UNIML_BUSY_TIMEOUT", "15.0")))
    p.add_argument("--max-queue", type=int, default=int(os.environ.get("UNIML_MAX_QUEUE", "8")))
    p.add_argument("--quiet", action="store_true")
    args = p.parse_args()

    if args.listen:
        bind_host, bind_port = parse_host_port(args.listen, default_host=args.bind, default_port=args.port)
    else:
        bind_host, bind_port = args.bind, args.port

    guest_host, guest_port = parse_host_port(args.guest)
    relay = GuestRelay(
        guest_host, guest_port,
        timeout=args.timeout,
        busy_timeout=args.busy_timeout,
        max_queue=args.max_queue,
    )
    server = ThreadingHTTPServer(
        (bind_host, bind_port),
        make_handler(relay, landing=args.landing, model_hint=args.model_hint, quiet=args.quiet),
    )
    signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
    print(
        f"uniml os-server: serving {DOCS_DIR} (landing={args.landing}) at http://{bind_host}:{bind_port}/ "
        f"-> guest {guest_host}:{guest_port} ('k','e','o' only)",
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
