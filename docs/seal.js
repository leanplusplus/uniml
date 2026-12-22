// RFC 9180 HPKE Base (X25519, HKDF-SHA-256, ChaCha20-Poly1305) for uniml.
//
// Adapted from cluck-site/docs/seal.js and extended with hpkeOpen() / openWith() so the browser
// can both seal prompts ("uniml sealed question v1") and open replies ("uniml sealed answer v1")
// matching Uniml/Proof.lean and scripts/send-firmware byte-for-byte.
//
// Uses WebCrypto crypto.subtle for X25519 and HMAC-SHA-256, and pure JS RFC 8439 ChaCha20-Poly1305.
// Runs in both browsers (window) and Node (globalThis).
"use strict";

(function (scope) {
  const subtle = crypto.subtle;
  const text = (s) => new TextEncoder().encode(s);
  const concat = (...parts) => {
    const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
    let at = 0;
    for (const p of parts) { out.set(p, at); at += p.length; }
    return out;
  };
  const hmac = async (key, data) => {
    const k = await subtle.importKey("raw", key.length ? key : new Uint8Array(32), { name: "HMAC", hash: "SHA-256" }, false, ["sign"]);
    return new Uint8Array(await subtle.sign("HMAC", k, data));
  };

  // ---- ChaCha20 (RFC 8439, 2.3)

  const rotl = (x, n) => ((x << n) | (x >>> (32 - n))) >>> 0;
  function quarter(s, a, b, c, d) {
    s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl(s[d] ^ s[a], 16);
    s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl(s[b] ^ s[c], 12);
    s[a] = (s[a] + s[b]) >>> 0; s[d] = rotl(s[d] ^ s[a], 8);
    s[c] = (s[c] + s[d]) >>> 0; s[b] = rotl(s[b] ^ s[c], 7);
  }
  function block(key, counter, nonce) {
    const view = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
    const start = new Uint32Array(16);
    start.set([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]);
    for (let i = 0; i < 8; i++) start[4 + i] = view(key).getUint32(4 * i, true);
    start[12] = counter >>> 0;
    for (let i = 0; i < 3; i++) start[13 + i] = view(nonce).getUint32(4 * i, true);
    const s = start.slice();
    for (let round = 0; round < 10; round++) {
      quarter(s, 0, 4, 8, 12); quarter(s, 1, 5, 9, 13); quarter(s, 2, 6, 10, 14); quarter(s, 3, 7, 11, 15);
      quarter(s, 0, 5, 10, 15); quarter(s, 1, 6, 11, 12); quarter(s, 2, 7, 8, 13); quarter(s, 3, 4, 9, 14);
    }
    const out = new Uint8Array(64);
    for (let i = 0; i < 16; i++) view(out).setUint32(4 * i, (s[i] + start[i]) >>> 0, true);
    return out;
  }
  function chacha20(key, counter, nonce, data) {
    const out = new Uint8Array(data.length);
    for (let at = 0; at < data.length; at += 64) {
      const stream = block(key, counter + (at / 64), nonce);
      for (let i = 0; i < 64 && at + i < data.length; i++) out[at + i] = data[at + i] ^ stream[i];
    }
    return out;
  }

  // ---- Poly1305 (RFC 8439, 2.5)

  function poly1305(key, message) {
    const number = (bytes) => bytes.reduceRight((n, b) => (n << 8n) | BigInt(b), 0n);
    const r = number(key.subarray(0, 16)) & 0x0ffffffc0ffffffc0ffffffc0fffffffn;
    const s = number(key.subarray(16, 32));
    const p = (1n << 130n) - 5n;
    let acc = 0n;
    for (let at = 0; at < message.length; at += 16) {
      const piece = message.subarray(at, Math.min(at + 16, message.length));
      acc = ((acc + number(piece) + (1n << BigInt(8 * piece.length))) * r) % p;
    }
    let tag = (acc + s) & ((1n << 128n) - 1n);
    const out = new Uint8Array(16);
    for (let i = 0; i < 16; i++) { out[i] = Number(tag & 0xffn); tag >>= 8n; }
    return out;
  }

  // ---- ChaCha20-Poly1305 AEAD (RFC 8439, 2.8)

  function poly1305Tag(key, nonce, aad, ciphertext) {
    const pad = (n) => new Uint8Array((16 - (n % 16)) % 16);
    const u64le = (n) => {
      const b = new Uint8Array(8);
      new DataView(b.buffer).setBigUint64(0, BigInt(n), true);
      return b;
    };
    const otk = block(key, 0, nonce).subarray(0, 32);
    return poly1305(otk, concat(
      aad, pad(aad.length),
      ciphertext, pad(ciphertext.length),
      u64le(aad.length), u64le(ciphertext.length)
    ));
  }

  function sealWith(key, nonce, aad, plain) {
    const hidden = chacha20(key, 1, nonce, plain);
    const tag = poly1305Tag(key, nonce, aad, hidden);
    return concat(hidden, tag);
  }

  function openWith(key, nonce, aad, sealed) {
    if (sealed.length < 16) throw new Error("sealed payload shorter than 16-byte tag");
    const hidden = sealed.subarray(0, sealed.length - 16);
    const tag = sealed.subarray(sealed.length - 16);
    const expected = poly1305Tag(key, nonce, aad, hidden);
    let diff = 0;
    for (let i = 0; i < 16; i++) diff |= expected[i] ^ tag[i];
    if (diff !== 0) throw new Error("AEAD authentication tag mismatch");
    return chacha20(key, 1, nonce, hidden);
  }

  // ---- X25519 key helpers (browser + Node WebCrypto)

  const PKCS8_X25519_PREFIX = new Uint8Array([
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
    0x03, 0x2b, 0x65, 0x6e, 0x04, 0x22, 0x04, 0x20,
  ]);

  function fromBase64Url(s) {
    const b64 = s.replace(/-/g, "+").replace(/_/g, "/") + "===".slice((s.length + 3) % 4);
    const raw = atob(b64);
    return Uint8Array.from(raw, (c) => c.charCodeAt(0));
  }

  async function importX25519Secret(secretBytes) {
    if (!(secretBytes instanceof Uint8Array) || secretBytes.length !== 32) {
      throw new Error("X25519 secret key must be 32 bytes");
    }
    const privateKey = await subtle.importKey(
      "pkcs8", concat(PKCS8_X25519_PREFIX, secretBytes),
      { name: "X25519" }, true, ["deriveBits"]
    );
    const jwk = await subtle.exportKey("jwk", privateKey);
    const publicKeyBytes = fromBase64Url(jwk.x);
    const publicKey = await subtle.importKey("raw", publicKeyBytes, { name: "X25519" }, true, []);
    return { privateKey, publicKey, publicKeyBytes };
  }

  async function generateX25519KeyPair() {
    const pair = await subtle.generateKey({ name: "X25519" }, true, ["deriveBits"]);
    const publicKeyBytes = new Uint8Array(await subtle.exportKey("raw", pair.publicKey));
    return { privateKey: pair.privateKey, publicKey: pair.publicKey, publicKeyBytes };
  }

  async function resolveKeyPair(keyOrBytes) {
    if (keyOrBytes instanceof Uint8Array) return importX25519Secret(keyOrBytes);
    if (keyOrBytes && keyOrBytes.privateKey) {
      if (keyOrBytes.publicKeyBytes) return keyOrBytes;
      if (keyOrBytes.publicKey) {
        const publicKeyBytes = new Uint8Array(await subtle.exportKey("raw", keyOrBytes.publicKey));
        return { privateKey: keyOrBytes.privateKey, publicKey: keyOrBytes.publicKey, publicKeyBytes };
      }
      return { privateKey: keyOrBytes.privateKey, publicKey: null, publicKeyBytes: null };
    }
    throw new Error("expected X25519 KeyPair or 32-byte Uint8Array");
  }

  // ---- HPKE Base mode (RFC 9180, 4.1, 5.1, 5.2): X25519 + HKDF-SHA-256 + ChaCha20-Poly1305.

  const two = (n) => new Uint8Array([(n >> 8) & 255, n & 255]);
  const KEM = concat(text("KEM"), two(0x0020));
  const SUITE = concat(text("HPKE"), two(0x0020), two(0x0001), two(0x0003));
  const labeledExtract = (suite, salt, label, material) =>
    hmac(salt, concat(text("HPKE-v1"), suite, text(label), material));

  async function labeledExpand(suite, key, label, info, length) {
    const labeledInfo = concat(two(length), text("HPKE-v1"), suite, text(label), info);
    const out = new Uint8Array(length);
    let t = new Uint8Array(0);
    let at = 0;
    for (let counter = 1; at < length; counter++) {
      if (counter > 255) throw new Error("labeledExpand length too large");
      t = await hmac(key, concat(t, labeledInfo, new Uint8Array([counter])));
      const take = Math.min(t.length, length - at);
      out.set(t.subarray(0, take), at);
      at += take;
    }
    return out;
  }

  async function hpkeKeys(dh, enc, recipientPub, info) {
    if (dh.every((b) => b === 0)) throw new Error("all-zero X25519 shared secret");
    const eaePrk = await labeledExtract(KEM, new Uint8Array(0), "eae_prk", dh);
    const shared = await labeledExpand(KEM, eaePrk, "shared_secret", concat(enc, recipientPub), 32);
    const pskIdHash = await labeledExtract(SUITE, new Uint8Array(0), "psk_id_hash", new Uint8Array(0));
    const infoHash = await labeledExtract(SUITE, new Uint8Array(0), "info_hash", info);
    const context = concat(new Uint8Array([0]), pskIdHash, infoHash);
    const secret = await labeledExtract(SUITE, shared, "secret", new Uint8Array(0));
    const key = await labeledExpand(SUITE, secret, "key", context, 32);
    const nonce = await labeledExpand(SUITE, secret, "base_nonce", context, 12);
    return { key, nonce };
  }

  // Seals `plain` to 32-byte X25519 `recipient`. Returns `enc(32B) || ct`.
  // `ephemeral` (optional, for deterministic tests) may be a CryptoKeyPair or 32-byte Uint8Array secret.
  async function hpkeSeal(recipient, info, aad, plain, ephemeral) {
    if (!(recipient instanceof Uint8Array) || recipient.length !== 32) {
      throw new Error("recipient X25519 public key must be 32 bytes");
    }
    const pair = ephemeral ? await resolveKeyPair(ephemeral) : await generateX25519KeyPair();
    const enc = pair.publicKeyBytes;
    const theirs = await subtle.importKey("raw", recipient, { name: "X25519" }, false, []);
    const dh = new Uint8Array(await subtle.deriveBits({ name: "X25519", public: theirs }, pair.privateKey, 256));
    const { key, nonce } = await hpkeKeys(dh, enc, recipient, info);
    return concat(enc, sealWith(key, nonce, aad, plain));
  }

  // Opens `(enc, sealed)` under `recipientKey` (CryptoKeyPair or 32-byte secret Uint8Array).
  async function hpkeOpen(recipientKey, enc, info, aad, sealed, recipientPubOpt) {
    if (!(enc instanceof Uint8Array) || enc.length !== 32) throw new Error("enc must be 32 bytes");
    if (!(sealed instanceof Uint8Array) || sealed.length < 16) throw new Error("sealed ciphertext too short");
    const pair = await resolveKeyPair(recipientKey);
    const pub = recipientPubOpt || pair.publicKeyBytes;
    if (!pub || pub.length !== 32) throw new Error("recipient public key must be 32 bytes");
    const theirs = await subtle.importKey("raw", enc, { name: "X25519" }, false, []);
    const dh = new Uint8Array(await subtle.deriveBits({ name: "X25519", public: theirs }, pair.privateKey, 256));
    const { key, nonce } = await hpkeKeys(dh, enc, pub, info);
    return openWith(key, nonce, aad, sealed);
  }

  // Opens an `enc(32B) || ct` envelope.
  async function hpkeOpenEnvelope(recipientKey, envelope, info, aad, recipientPubOpt) {
    if (!(envelope instanceof Uint8Array) || envelope.length < 32 + 16) {
      throw new Error("HPKE envelope shorter than 48 bytes");
    }
    return hpkeOpen(recipientKey, envelope.subarray(0, 32), info, aad, envelope.subarray(32), recipientPubOpt);
  }

  scope.UnimlSeal = {
    hpkeSeal,
    hpkeOpen,
    hpkeOpenEnvelope,
    sealWith,
    openWith,
    generateX25519KeyPair,
    importX25519Secret,
  };
})(typeof window !== "undefined" ? window : globalThis);
