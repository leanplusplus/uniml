// Verifies Intel TDX quotes (version 4, ECDSA P-256) and NVIDIA H100 SPDM P-384 certificate
// chains and signed measurement transcripts using only WebCrypto (crypto.subtle).
//
// Adapted from cluck-site/docs/verify.js and extended with NVIDIA GH100 SPDM verification
// matching Uniml/Gpu/SpdmConstants.lean and scripts/check-answer.
//
// Runs in both browsers (window) and Node (globalThis).
"use strict";

(function (scope) {
  // Intel SGX Provisioning Certification Root CA (SPKI, P-256).
  const INTEL_ROOT_KEY =
    "3059301306072a8648ce3d020106082a8648ce3d030107034200040ba9c4c0c0c86193a3fe23d6b02cda10a8bbd4e88e48" +
    "b4458561a36e705525f567918e2edc88e40d860bd0cc4ee26aacc988e505a953558c453f6b0904ae7394";
  const TD_QE_SIGNER = "dc9e2a7c6f948f17474e34a7fc43ed030f7c1563f1babddf6340c82e0e54a8c5";
  const TD_QE_PRODUCT = 2;

  // NVIDIA GH100 built-in certificates (DER, from Uniml/Gpu/SpdmConstants.lean):
  // L1: NVIDIA Device Identity CA (527 B)
  // L2: NVIDIA GH100 Identity (654 B)
  // L3: NVIDIA GH100 Provisioner ICA 1 (686 B)
  const NVIDIA_L1_HEX =
    "3082020b30820190a00302010202102d3670b1ca100411c1fec0e82a065b54300a06082a8648ce3d0403033035312230" +
    "2006035504030c194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e564944" +
    "49413020170d3231313130353030303030305a180f39393939313233313233353935395a30353122302006035504030c" +
    "194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e56494449413076301006" +
    "072a8648ce3d020106052b81040022036200040e4c14a33bf8a5626658db4129607e4cbf4519c4412716f4d0d917c497" +
    "8005bdeabeaefd57bc66082d718a4f8b6052e1516ee8a7c422b84de857071bb58fd395bea0cfa1c63ee7c80d6bd63901" +
    "d91cbbd187d3857dc16b5cceaf238ff8c27dbda3633061300f0603551d130101ff040530030101ff300e0603551d0f01" +
    "01ff040403020106301d0603551d0e041604145785ff83f263cc657d68b73a5bf48d4acbfb495f301f0603551d230418" +
    "301680145785ff83f263cc657d68b73a5bf48d4acbfb495f300a06082a8648ce3d04030303690030660231008f785337" +
    "4c04ac29055a4fef12d2c3bdbbdecf5460a913d77f238d884fb93751438b491feabc9ca754e0f5bd02955dfd023100be" +
    "118e79598a0306fb36c0f007d46c382db73050df1009f7fc6c5995e19c63091af85974cb14704a8db7e77864815b00";
  const NVIDIA_L2_HEX =
    "3082028a30820210a00302010202104c255ede3bd001bf3f4a3b605fca898a300a06082a8648ce3d0403033035312230" +
    "2006035504030c194e564944494120446576696365204964656e74697479204341310f300d060355040a0c064e564944" +
    "49413020170d3232303131323030303030305a180f39393939313233313233353935395a303d311e301c06035504030c" +
    "154e5649444941204748313030204964656e74697479311b3019060355040a0c124e564944494120436f72706f726174" +
    "696f6e3076301006072a8648ce3d020106052b8104002203620004fa983eb4352e20b95920b939c20db660427d3a1e9c" +
    "c8f72cbf722f81159c5782de64ad694c2a100c8a65674138aac2c6dc6d38a71b1b321c5baa48b3f69aa54d5dabb6e560" +
    "4a622a9d26245358d65ec3d2f6854b08613c5512e5d49beac8ec54a381da3081d7300f0603551d130101ff0405300301" +
    "01ff300e0603551d0f0101ff040403020106303b0603551d1f043430323030a02ea02c862a687474703a2f2f63726c2e" +
    "6e6469732e6e76696469612e636f6d2f63726c2f6c312d726f6f742e63726c303706082b06010505070101042b302930" +
    "2706082b06010505073001861b687474703a2f2f6f6373702e6e6469732e6e76696469612e636f6d301d0603551d0e04" +
    "1604140742a0eb039c80607ba14161994dae25f7c29b1e301f0603551d230418301680145785ff83f263cc657d68b73a" +
    "5bf48d4acbfb495f300a06082a8648ce3d0403030368003065023100f210867bde171608acfcc1a95893d88df849f4b8" +
    "2465859e4ff551c7668099a9fbb97aac7fc2e2ac709ed61281e62b95023076342ea1f1e785dd512f4f4e04edf8e7ae89" +
    "0bd6d8028b13ffce9c0a88e21a384b9da97d849387d274bf96b6daa1ce5a";
  const NVIDIA_L3_HEX =
    "308202aa3082022fa00302010202106afe7184f92232c8df7b242261776e56300a06082a8648ce3d040303303d311e30" +
    "1c06035504030c154e5649444941204748313030204964656e74697479311b3019060355040a0c124e56494449412043" +
    "6f72706f726174696f6e3020170d3232303330313030303030305a180f39393939313233313233353935395a30533127" +
    "302506035504030c1e4e56494449412047483130302050726f766973696f6e6572204943412031311b3019060355040a" +
    "0c124e564944494120436f72706f726174696f6e310b30090603550406130255533076301006072a8648ce3d02010605" +
    "2b8104002203620004cd4756aa39f53a55e12df14e280153821a86f90df3178c604816d9b14132598082deb2a313d367" +
    "a3cf19a41431f393a8d0f92a3f6770a0c54d4d032fe5cbf2f632da4ef4935d9c0dd8740713dbbbc7b04862b5a2d2c1b7" +
    "e6ad4824d48e18ee4ba381db3081d8300f0603551d130101ff040530030101ff300e0603551d0f0101ff040403020106" +
    "303c0603551d1f043530333031a02fa02d862b687474703a2f2f63726c2e6e6469732e6e76696469612e636f6d2f6372" +
    "6c2f6c322d67683130302e63726c303706082b06010505070101042b3029302706082b06010505073001861b68747470" +
    "3a2f2f6f6373702e6e6469732e6e76696469612e636f6d301d0603551d0e041604142968cb162cd0779572a2791003e6" +
    "9eba0ccc0a94301f0603551d230418301680140742a0eb039c80607ba14161994dae25f7c29b1e300a06082a8648ce3d" +
    "0403030369003066023100cad010abe3d0cd278f18879c2edfcf1b6627c317102c8944b85357c69a925916109b3831fa" +
    "991c1c331a7a10e6b266e6023100d8293c8d736171585ba11ed74213796ce12ed22277a1744ad364dba117299ce1838c" +
    "e9594b59363f08cfab7ac8e3ab14";

  const hex = (bytes) => Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
  const unhex = (given) => {
    const digits = String(given).trim().replace(/^0x/, "");
    if (!/^([0-9a-fA-F]{2})*$/.test(digits)) throw new Error("not hexadecimal: " + String(given).slice(0, 24));
    return Uint8Array.from(digits.match(/../g) || [], (pair) => parseInt(pair, 16));
  };
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const sha256 = async (bytes) => new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
  const sha384 = async (bytes) => new Uint8Array(await crypto.subtle.digest("SHA-384", bytes));
  const concat = (...parts) => {
    const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
    let at = 0;
    for (const p of parts) { out.set(p, at); at += p.length; }
    return out;
  };

  // ---- Minimal DER / X.509 parser

  function element(bytes, at) {
    if (at + 2 > bytes.length) throw new Error("certificate cut short");
    const tag = bytes[at];
    let length = bytes[at + 1], body = at + 2;
    if (length & 0x80) {
      const count = length & 0x7f;
      if (count === 0 || count > 3 || body + count > bytes.length) throw new Error("unsupported DER length");
      length = 0;
      for (let i = 0; i < count; i++) length = length * 256 + bytes[body++];
    }
    if (body + length > bytes.length) throw new Error("certificate cut short");
    return { tag, at, body, end: body + length };
  }

  function inside(bytes, parent) {
    const out = [];
    for (let at = parent.body; at < parent.end;) {
      const e = element(bytes, at);
      out.push(e);
      at = e.end;
    }
    return out;
  }

  const slice = (bytes, e) => bytes.subarray(e.at, e.end);

  function time(bytes, e) {
    const s = String.fromCharCode(...bytes.subarray(e.body, e.end));
    const m = e.tag === 0x17 ? /^(\d\d)(\d\d)(\d\d)(\d\d)(\d\d)(\d\d)Z$/.exec(s)
                             : /^(\d{4})(\d\d)(\d\d)(\d\d)(\d\d)(\d\d)Z$/.exec(s);
    if (!m) throw new Error("unreadable date in certificate");
    const year = e.tag === 0x17 ? (Number(m[1]) < 50 ? 2000 : 1900) + Number(m[1]) : Number(m[1]);
    return Date.UTC(year, Number(m[2]) - 1, Number(m[3]), Number(m[4]), Number(m[5]), Number(m[6]));
  }

  // ASN.1 SEQUENCE { INTEGER r, INTEGER s } -> fixed 2*coordSize raw bytes.
  function rawSignature(bytes, coordSize = 32) {
    const seq = element(bytes, 0);
    if (seq.tag !== 0x30 || seq.end !== bytes.length) throw new Error("malformed ECDSA signature ASN.1");
    const parts = inside(bytes, seq);
    if (parts.length !== 2 || parts[0].tag !== 0x02 || parts[1].tag !== 0x02) {
      throw new Error("expected two INTEGERs in ECDSA signature");
    }
    const fixed = (e) => {
      let v = bytes.subarray(e.body, e.end);
      while (v.length > coordSize && v[0] === 0) v = v.subarray(1);
      if (v.length > coordSize) throw new Error("signature coordinate too long");
      const out = new Uint8Array(coordSize);
      out.set(v, coordSize - v.length);
      return out;
    };
    return concat(fixed(parts[0]), fixed(parts[1]));
  }

  function commonName(bytes, name) {
    const oid = [0x06, 0x03, 0x55, 0x04, 0x03];
    for (let i = name.body; i + 7 < name.end; i++) {
      if (oid.every((b, k) => bytes[i + k] === b)) {
        const textEl = element(bytes, i + 5);
        return new TextDecoder().decode(bytes.subarray(textEl.body, textEl.end));
      }
    }
    return "(no name)";
  }

  function signatureHashName(bytes, sigAlg) {
    const algFields = inside(bytes, sigAlg);
    if (!algFields.length || algFields[0].tag !== 0x06) throw new Error("missing signature algorithm OID");
    const oidHex = hex(bytes.subarray(algFields[0].body, algFields[0].end));
    if (oidHex === "2a8648ce3d040302") return "SHA-256";
    if (oidHex === "2a8648ce3d040303") return "SHA-384";
    if (oidHex === "2a8648ce3d040304") return "SHA-512";
    throw new Error("unsupported signature algorithm OID " + oidHex);
  }

  function parseBasicConstraints(bytes, fields) {
    const extWrap = fields.find((f) => f.tag === 0xa3);
    if (!extWrap) return { hasBasicConstraints: false, isCA: false };
    const extSeqs = inside(bytes, extWrap);
    if (extSeqs.length !== 1 || extSeqs[0].tag !== 0x30) throw new Error("malformed X.509 extensions");
    for (const ext of inside(bytes, extSeqs[0])) {
      const parts = inside(bytes, ext);
      if (parts.length < 2 || parts[0].tag !== 0x06) continue;
      if (hex(bytes.subarray(parts[0].body, parts[0].end)) === "551d13") {
        const valOctet = parts[parts.length - 1];
        if (valOctet.tag !== 0x04) throw new Error("malformed BasicConstraints octet string");
        const bcSeq = element(bytes, valOctet.body);
        if (bcSeq.tag !== 0x30) throw new Error("malformed BasicConstraints sequence");
        const bcFields = inside(bytes, bcSeq);
        const isCA = bcFields.length >= 1 && bcFields[0].tag === 0x01 && bytes[bcFields[0].body] !== 0;
        return { hasBasicConstraints: true, isCA };
      }
    }
    return { hasBasicConstraints: false, isCA: false };
  }

  function certificate(bytes, coordSize = 32) {
    const outer = element(bytes, 0);
    if (outer.tag !== 0x30 || outer.end !== bytes.length) throw new Error("malformed certificate DER");
    const [tbs, sigAlg, signature] = inside(bytes, outer);
    const fields = inside(bytes, tbs);
    if (fields[0].tag !== 0xa0) throw new Error("not a version 3 certificate");
    const [, , , issuer, validity, subject, key] = fields;
    const [notBefore, notAfter] = inside(bytes, validity);
    if (signature.tag !== 0x03 || bytes[signature.body] !== 0) {
      throw new Error("unexpected certificate signature BIT STRING");
    }
    const { hasBasicConstraints, isCA } = parseBasicConstraints(bytes, fields);
    return {
      signed: slice(bytes, tbs),
      sigHash: signatureHashName(bytes, sigAlg),
      signature: rawSignature(bytes.subarray(signature.body + 1, signature.end), coordSize),
      issuer: slice(bytes, issuer),
      subject: slice(bytes, subject),
      key: slice(bytes, key),
      name: commonName(bytes, subject),
      notBefore: time(bytes, notBefore),
      notAfter: time(bytes, notAfter),
      hasBasicConstraints,
      isCA,
    };
  }

  function certificates(pem) {
    const out = [];
    const block = /-----BEGIN CERTIFICATE-----([A-Za-z0-9+/=\s]+)-----END CERTIFICATE-----/g;
    for (let m; (m = block.exec(pem));) {
      out.push(certificate(Uint8Array.from(atob(m[1].replace(/\s+/g, "")), (c) => c.charCodeAt(0)), 32));
    }
    return out;
  }

  async function signedBy(keyInfo, signature, message, curve = "P-256", hash = "SHA-256") {
    const key = await crypto.subtle.importKey(
      "spki", keyInfo, { name: "ECDSA", namedCurve: curve }, false, ["verify"]
    );
    return crypto.subtle.verify({ name: "ECDSA", hash }, key, signature, message);
  }

  const pointKey = (xy) => concat(
    Uint8Array.from(INTEL_ROOT_KEY.slice(0, 54).match(/../g), (h) => parseInt(h, 16)),
    xy
  );

  // ---- Intel TDX quote (version 4, ECDSA P-256)

  const u16 = (b, at) => b[at] | (b[at + 1] << 8);
  const u32 = (b, at) => (b[at] | (b[at + 1] << 8) | (b[at + 2] << 16) | (b[at + 3] << 24)) >>> 0;

  async function verifyQuote(quote, now = Date.now()) {
    const steps = [];
    const step = (title, ok, detail) => { steps.push({ title, ok: Boolean(ok), detail }); return ok; };
    const fields = {};
    try {
      if (quote.length < 636) throw new Error("too short to be a quote");
      const version = u16(quote, 0), keyType = u16(quote, 2), tee = u32(quote, 4);
      if (!step("It is an Intel TDX quote", version === 4 && keyType === 2 && tee === 0x81,
                `version ${version}, key type ${keyType}, TEE type 0x${tee.toString(16)}, ${quote.length} bytes`)) {
        return { fields, steps };
      }
      const body = quote.subarray(48, 632);
      const at = (from, size) => hex(body.subarray(from, from + size));
      Object.assign(fields, {
        teeTcbSvn: at(0, 16), mrSeam: at(16, 48), tdAttributes: at(120, 8), xfam: at(128, 8),
        MRTD: at(136, 48), mrConfigId: at(184, 48), mrOwner: at(232, 48), mrOwnerConfig: at(280, 48),
        RTMR0: at(328, 48), RTMR1: at(376, 48), RTMR2: at(424, 48), RTMR3: at(472, 48),
        reportData: at(520, 64),
      });

      const size = u32(quote, 632);
      if (636 + size > quote.length) throw new Error("signature data cut short");
      let p = 636;
      const signature = quote.subarray(p, p + 64), attestationKey = quote.subarray(p + 64, p + 128);
      p += 128;
      if (u16(quote, p) !== 6) throw new Error("unexpected certification data type " + u16(quote, p));
      p += 6;
      const qeReport = quote.subarray(p, p + 384), qeSignature = quote.subarray(p + 384, p + 448);
      p += 448;
      const authSize = u16(quote, p);
      const auth = quote.subarray(p + 2, p + 2 + authSize);
      p += 2 + authSize;
      if (u16(quote, p) !== 5) throw new Error("no PCK certificate chain in the quote");
      const chainSize = u32(quote, p + 2);
      if (p + 6 + chainSize > quote.length) throw new Error("certificate chain cut short");
      const chain = certificates(new TextDecoder().decode(quote.subarray(p + 6, p + 6 + chainSize)));
      if (chain.length !== 3) throw new Error(`expected three certificates, found ${chain.length}`);
      const [pck, intermediate, root] = chain;
      fields.certificates = chain.map((c) => c.name);

      step("The quote is signed by its attestation key",
           await signedBy(pointKey(attestationKey), signature, quote.subarray(0, 632)),
           "ECDSA P-256 over the quote's header and the trust domain's report, " +
           `key ${hex(attestationKey).slice(0, 24)}…`);

      const endorsed = await sha256(concat(attestationKey, auth));
      step("A quoting enclave vouches for that key",
           same(endorsed, qeReport.subarray(320, 352)) && qeReport.subarray(352, 384).every((b) => b === 0),
           "the enclave's own report carries SHA-256 of the attestation key: " + hex(endorsed).slice(0, 24) + "…");

      const flags = qeReport.subarray(48, 56);
      const mask = [0xfb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
      const wanted = [0x11, 0, 0, 0, 0, 0, 0, 0];
      step("That enclave is Intel's TD quoting enclave, not in debug",
           hex(qeReport.subarray(128, 160)) === TD_QE_SIGNER && u16(qeReport, 256) === TD_QE_PRODUCT &&
           wanted.every((w, i) => (flags[i] & mask[i]) === w),
           `signer ${hex(qeReport.subarray(128, 160)).slice(0, 24)}…, product ${u16(qeReport, 256)}, ` +
           `version ${u16(qeReport, 258)}`);

      step("The enclave's report is signed by this processor's certified key",
           await signedBy(pck.key, qeSignature, qeReport), `certificate "${pck.name}"`);

      const links = [
        await signedBy(intermediate.key, pck.signature, pck.signed, "P-256", pck.sigHash) && same(pck.issuer, intermediate.subject),
        await signedBy(root.key, intermediate.signature, intermediate.signed, "P-256", intermediate.sigHash) && same(intermediate.issuer, root.subject),
        await signedBy(root.key, root.signature, root.signed, "P-256", root.sigHash) && same(root.issuer, root.subject),
      ];
      const current = chain.every((c) => c.notBefore <= now && now <= c.notAfter);
      const pinned = hex(root.key) === INTEL_ROOT_KEY;
      step("Its certificate chain ends at Intel's SGX root key",
           links.every(Boolean) && current && pinned,
           chain.map((c) => `"${c.name}"`).join(" ← ") +
           (current ? "" : "; a certificate is outside its dates") +
           (pinned ? "; root key as published by Intel" : "; ROOT KEY IS NOT INTEL'S"));

      step("The trust domain is not in debug mode", (body[120] & 1) === 0,
           "TD attributes " + fields.tdAttributes);
    } catch (error) {
      step("The quote could be read", false, String(error.message || error));
    }
    return { fields, steps };
  }

  // ---- NVIDIA H100 SPDM P-384 certificate chain & measurement signature

  const NVIDIA_L1_DER = unhex(NVIDIA_L1_HEX);
  const NVIDIA_L2_DER = unhex(NVIDIA_L2_HEX);
  const NVIDIA_L3_DER = unhex(NVIDIA_L3_HEX);

  function parseSpdmCertChain(chainBytes) {
    if (!(chainBytes instanceof Uint8Array) || chainBytes.length < 52) {
      throw new Error("SPDM certificate chain shorter than 52 bytes");
    }
    const declaredLen = u16(chainBytes, 0);
    if (declaredLen !== chainBytes.length) {
      throw new Error(`SPDM certificate chain length header ${declaredLen} != actual ${chainBytes.length}`);
    }
    const certs = [];
    let at = 52;
    while (at < chainBytes.length) {
      if (at + 4 > chainBytes.length || chainBytes[at] !== 0x30) {
        throw new Error(`non-DER bytes after certificate ${certs.length}`);
      }
      const e = element(chainBytes, at);
      certs.push(chainBytes.subarray(e.at, e.end));
      at = e.end;
    }
    if (certs.length === 0) throw new Error("SPDM certificate chain contains no certificates");
    return certs;
  }

  async function verifyGpuChain(chainBytes, now = Date.now(), customAnchors = null) {
    const anchors = customAnchors || [NVIDIA_L1_DER, NVIDIA_L2_DER, NVIDIA_L3_DER];
    const cardDers = parseSpdmCertChain(chainBytes);
    const fullDers = [...anchors, ...cardDers];
    const certs = fullDers.map((der) => certificate(der, 48));

    let prevKeyInfo = certs[0].key;
    for (let i = 0; i < certs.length; i++) {
      const cert = certs[i];
      // Verify SPKI is a valid ECDSA P-384 key by importing it into WebCrypto.
      await crypto.subtle.importKey("spki", cert.key, { name: "ECDSA", namedCurve: "P-384" }, false, ["verify"]);
      if (i === 0) {
        if (!same(cert.issuer, cert.subject)) throw new Error("NVIDIA root certificate is not self-issued");
      } else {
        if (!same(cert.issuer, certs[i - 1].subject)) {
          throw new Error(`certificate ${i} (${cert.name}) issuer does not match parent subject`);
        }
      }
      if (i < certs.length - 1) {
        if (!cert.hasBasicConstraints || !cert.isCA) {
          throw new Error(`CA certificate ${i} (${cert.name}) missing BasicConstraints CA=true`);
        }
      }
      if (now !== null && !(cert.notBefore <= now && now <= cert.notAfter)) {
        throw new Error(`certificate ${i} (${cert.name}) is outside its validity window`);
      }
      const sigOk = await signedBy(prevKeyInfo, cert.signature, cert.signed, "P-384", cert.sigHash);
      if (!sigOk) throw new Error(`certificate ${i} (${cert.name}) signature verification failed`);
      prevKeyInfo = cert.key;
    }

    return {
      akKeyInfo: certs[certs.length - 1].key,
      akName: certs[certs.length - 1].name,
      certNames: certs.map((c) => c.name),
      cardCertCount: cardDers.length,
    };
  }

  async function verifyGpuMeasurements(akKeyInfo, signedBytes, signatureBytes) {
    if (!(signatureBytes instanceof Uint8Array) || signatureBytes.length !== 96) {
      throw new Error(`GPU measurement signature is ${signatureBytes ? signatureBytes.length : 0} bytes, expected 96`);
    }
    const sigOk = await signedBy(akKeyInfo, signatureBytes, signedBytes, "P-384", "SHA-384");
    if (!sigOk) throw new Error("AK P-384 ECDSA signature over SHA-384(gpu-signed) failed");

    if (!(signedBytes instanceof Uint8Array) || signedBytes.length < 37 + 8) {
      throw new Error("gpu-signed transcript too short");
    }
    if (signedBytes[0] !== 0x11 || signedBytes[1] !== 0xe0 || signedBytes[2] !== 0x01 || signedBytes[3] !== 0xff) {
      throw new Error("gpu-signed does not begin with SPDM 1.1 GET_MEASUREMENTS");
    }
    const ans = signedBytes.subarray(37);
    if (ans[0] !== 0x11 || ans[1] !== 0x60) {
      throw new Error("gpu-signed answer is not SPDM 1.1 MEASUREMENTS");
    }
    const numBlocks = ans[4];
    const recLen = ans[5] | (ans[6] << 8) | (ans[7] << 16);
    if (8 + recLen + 32 + 2 > ans.length) {
      throw new Error("measurement record or nonce/opaque header runs past end of answer");
    }
    const opaqueLen = u16(ans, 8 + recLen + 32);
    if (8 + recLen + 32 + 2 + opaqueLen !== ans.length) {
      throw new Error(`SPDM MEASUREMENTS length mismatch: expected ${8 + recLen + 32 + 2 + opaqueLen}, got ${ans.length}`);
    }
    const record = ans.subarray(8, 8 + recLen);
    const blocks = new Map();
    let at = 0;
    for (let b = 0; b < numBlocks; b++) {
      if (at + 4 > record.length) throw new Error(`measurement record truncated before block ${b + 1}`);
      const idx = record[at];
      const spec = record[at + 1];
      if (spec !== 0x01) throw new Error(`block ${idx} specification 0x${spec.toString(16)} != 0x01 (DMTF)`);
      const size = u16(record, at + 2);
      if (size < 3 || at + 4 + size > record.length) throw new Error(`malformed measurement block ${idx}`);
      const valType = record[at + 4];
      const valSize = u16(record, at + 5);
      if (valSize !== size - 3) throw new Error(`block ${idx} DMTF value size ${valSize} != ${size - 3}`);
      if (blocks.has(idx)) throw new Error(`duplicate measurement block index ${idx}`);
      const val = record.subarray(at + 7, at + 4 + size);
      blocks.set(idx, { valType, val });
      at += 4 + size;
    }
    if (at !== record.length) throw new Error(`trailing bytes in measurement record (${record.length - at})`);
    if (blocks.size !== numBlocks) throw new Error(`parsed ${blocks.size} blocks, header declared ${numBlocks}`);

    let nonzeroBlocks = 0;
    for (const { val } of blocks.values()) {
      if (val.some((b) => b !== 0)) nonzeroBlocks++;
    }
    const signedSha384 = hex(await sha384(signedBytes));
    return { numBlocks, nonzeroBlocks, blocks, signedSha384 };
  }

  scope.TdxQuote = { verifyQuote, sha256, sha384, hex, unhex, concat, same };
  scope.NvidiaSpdm = {
    verifyGpuChain,
    verifyGpuMeasurements,
    parseSpdmCertChain,
    L1_DER: NVIDIA_L1_DER,
    L2_DER: NVIDIA_L2_DER,
    L3_DER: NVIDIA_L3_DER,
  };
})(typeof window !== "undefined" ? window : globalThis);
