// Browser & Node client for uniml's Confidential LLM OS ('k', 'e', 'o').
//
// Requires verify.js (TdxQuote, NvidiaSpdm) and seal.js (UnimlSeal) loaded first.
// The HTTP relay (scripts/os-server.py) is treated as untrusted: every sealing key, prompt,
// reply, Intel TDX quote, and NVIDIA H100 P-384 SPDM attestation is verified locally.
"use strict";

(function (scope) {
  const { verifyQuote, sha256, hex, unhex, concat, same } = scope.TdxQuote;
  const { verifyGpuChain, verifyGpuMeasurements } = scope.NvidiaSpdm;
  const { hpkeSeal, hpkeOpenEnvelope, generateX25519KeyPair } = scope.UnimlSeal;

  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8", { fatal: false });
  const text = (s) => encoder.encode(s);

  const TAG_KEY1 = text("UNIMLKEY1");
  const TAG_ANS2 = text("UNIMLANS2");
  const INFO_QUESTION = text("uniml sealed question v1");
  const INFO_ANSWER = text("uniml sealed answer v1");
  const ZERO_HASH = "00".repeat(32);

  // Known Qwen3 models + GSP 570.144 reference SHA-256 digests (from Uniml/Model/Qwen.lean).
  const REFERENCE_HASHES = {
    weights: "dd0a68846f5c83726e351ebd4407e8206a5c296ac75a5d73ac1f2d1a7cd6a60e",
    tokens: "0172b9664abd7f48ac1c2ecd18277cc66825a6c85676ce64ac1c49d43d227a0a",
    firmware: "574c85ded65d056b79c68d4ec849e7360066f521031122b2184744da21e55c28",
  };

  const KNOWN_MODELS = {
    "qwen3-0.6b": {
      id: "qwen3-0.6b",
      name: "Qwen3-0.6B",
      weights: REFERENCE_HASHES.weights,
      tokens: REFERENCE_HASHES.tokens,
      firmware: REFERENCE_HASHES.firmware,
    },
    "qwen3-4b": {
      id: "qwen3-4b",
      name: "Qwen3-4B",
      weights: "b71487445a0a1b44e70e706c85b6093f082452da0e3748b8b591cdb0c471359f",
      tokens: REFERENCE_HASHES.tokens,
      firmware: REFERENCE_HASHES.firmware,
    },
  };

  function identifyModel(weightsHex) {
    const w = String(weightsHex || "").trim().toLowerCase();
    if (!w || w === ZERO_HASH) return { id: "unloaded", name: "No weights loaded" };
    for (const model of Object.values(KNOWN_MODELS)) {
      if (model.weights && model.weights === w) return model;
    }
    return { id: "custom", name: "Custom model" };
  }

  const u32le = (b, at) => (b[at] | (b[at + 1] << 8) | (b[at + 2] << 16) | (b[at + 3] << 24)) >>> 0;
  const push32le = (n) => new Uint8Array([n & 255, (n >>> 8) & 255, (n >>> 16) & 255, (n >>> 24) & 255]);

  function parseResponseFields(rawOrFields) {
    if (rawOrFields && typeof rawOrFields !== "string") return rawOrFields;
    const lines = String(rawOrFields || "").split(/\r?\n/);
    const out = { _lines: lines };
    const names = [
      "key-statement",
      "sealed-answer",
      "statement",
      "gpu-chain",
      "gpu-signed",
      "gpu-signature",
      "report",
      "quote",
    ];
    for (const name of names) {
      const prefix = name + ": ";
      const line = lines.find((l) => l.startsWith(prefix));
      if (line) out[name] = unhex(line.slice(prefix.length).trim());
    }
    return out;
  }

  function parseKeyStatement(bytes) {
    if (!(bytes instanceof Uint8Array) || bytes.length !== 202) {
      throw new Error(`key-statement must be 202 bytes (got ${bytes ? bytes.length : 0})`);
    }
    if (!same(bytes.subarray(0, 9), TAG_KEY1)) {
      throw new Error("key-statement does not begin with UNIMLKEY1");
    }
    let at = 9;
    const sealPub = bytes.subarray(at, at + 32); at += 32;
    const mode = bytes[at++];
    const weights = bytes.subarray(at, at + 32); at += 32;
    const tokens = bytes.subarray(at, at + 32); at += 32;
    const firmware = bytes.subarray(at, at + 32); at += 32;
    const gpuChainHash = bytes.subarray(at, at + 32); at += 32;
    const gpuMeasHash = bytes.subarray(at, at + 32);
    return { sealPub, mode, weights, tokens, firmware, gpuChainHash, gpuMeasHash };
  }

  function parseStatementV2(bytes) {
    if (!(bytes instanceof Uint8Array) || bytes.length < 9 + 1 + 6 * 32 + 12) {
      throw new Error("UNIMLANS2 statement truncated");
    }
    if (!same(bytes.subarray(0, 9), TAG_ANS2)) {
      throw new Error("statement does not begin with UNIMLANS2");
    }
    let at = 9;
    const mode = bytes[at++];
    const challenge = bytes.subarray(at, at + 32); at += 32;
    const weights = bytes.subarray(at, at + 32); at += 32;
    const tokens = bytes.subarray(at, at + 32); at += 32;
    const firmware = bytes.subarray(at, at + 32); at += 32;
    const gpuChainHash = bytes.subarray(at, at + 32); at += 32;
    const gpuMeasHash = bytes.subarray(at, at + 32); at += 32;

    const readIds = () => {
      if (at + 4 > bytes.length) throw new Error("statement token list truncated");
      const count = u32le(bytes, at);
      at += 4;
      if (at + 4 * count > bytes.length) throw new Error("statement token list runs past end");
      const ids = new Array(count);
      for (let i = 0; i < count; i++) {
        ids[i] = u32le(bytes, at);
        at += 4;
      }
      return ids;
    };

    const went = readIds();
    const came = readIds();
    if (at + 4 > bytes.length) throw new Error("statement text length truncated");
    const textLen = u32le(bytes, at);
    at += 4;
    if (at + textLen !== bytes.length) throw new Error("statement text length mismatch");
    const textBytes = bytes.subarray(at, at + textLen);
    return {
      version: 2,
      mode,
      challenge,
      weights,
      tokens,
      firmware,
      gpuChainHash,
      gpuMeasHash,
      went,
      came,
      textBytes,
      text: decoder.decode(textBytes),
    };
  }

  function parseReplyPlain(plain) {
    if (!(plain instanceof Uint8Array) || plain.length < 4) {
      throw new Error("sealed reply plaintext truncated");
    }
    const paceLen = u32le(plain, 0);
    if (4 + paceLen > plain.length) throw new Error("sealed reply pace length out of range");
    const pace = decoder.decode(plain.subarray(4, 4 + paceLen));
    const statementBytes = plain.subarray(4 + paceLen);
    return { pace, statementBytes };
  }

  function parsePace(pace) {
    const m = /^pos=(\d+)\/(\d+);\s*(.*)$/.exec(pace);
    if (!m) return { pos: null, most: null, summary: pace };
    return { pos: Number(m[1]), most: Number(m[2]), summary: m[3] };
  }

  function normalizeHexOpt(v) {
    if (!v) return null;
    const cleaned = String(v).trim().toLowerCase().replace(/^0x/, "");
    return cleaned || null;
  }

  async function verifyQuoteAndGpu(steps, fields, params) {
    const {
      mode,
      gpuChainHash,
      gpuMeasHash,
      weights,
      tokens,
      firmware,
      reportDataWanted,
      allowOrdinary = false,
      expectedWeightsHash = null,
      expectedTokensHash = null,
      expectedFirmwareHash = null,
      expectedRtmr1 = null,
      expectedGpuRim = null,
      now = Date.now(),
    } = params;

    const add = (title, ok, detail) => steps.push({ title, ok: Boolean(ok), detail: String(detail || "") });

    // 1. Intel TDX quote (7 steps + REPORTDATA + RTMRs)
    let quoteFields = {};
    if (!(fields.quote instanceof Uint8Array) || fields.quote.length === 0) {
      add("A TDX quote is present", false, "no quote: line in guest response");
    } else {
      const qres = await verifyQuote(fields.quote, now);
      quoteFields = qres.fields || {};
      for (const s of qres.steps) add(s.title, s.ok, s.detail);
      if (qres.steps.length !== 7) {
        add("The TDX quote has all 7 verification steps", false, `only ${qres.steps.length} steps ran`);
      }
      const wantedHex = hex(reportDataWanted);
      add(
        "TDX REPORTDATA matches SHA-256(asked) || SHA-256(statement)",
        quoteFields.reportData === wantedHex,
        quoteFields.reportData === wantedHex
          ? wantedHex.slice(0, 32) + "…"
          : `expected ${wantedHex.slice(0, 24)}…, got ${String(quoteFields.reportData || "").slice(0, 24)}…`
      );
      add(
        "No second program or OS was measured after boot (RTMR2/RTMR3 zero)",
        /^0{96}$/.test(quoteFields.RTMR2 || "") && /^0{96}$/.test(quoteFields.RTMR3 || ""),
        "RTMR2 and RTMR3 are all zeros"
      );
      const wantRtmr1 = normalizeHexOpt(expectedRtmr1);
      if (wantRtmr1) {
        add(
          "TDX RTMR1 matches pinned BOOTX64.EFI measurement",
          quoteFields.RTMR1 === wantRtmr1,
          `RTMR1 ${String(quoteFields.RTMR1 || "").slice(0, 24)}…`
        );
      }
    }

    // 2. Artifact digests
    const checkHash = (label, gotBytes, wantOpt) => {
      const want = normalizeHexOpt(wantOpt);
      if (!want) return;
      const got = hex(gotBytes);
      add(
        `${label} SHA-256 matches expected digest`,
        got === want,
        got === want ? got.slice(0, 24) + "…" : `expected ${want.slice(0, 24)}…, got ${got.slice(0, 24)}…`
      );
    };
    checkHash("Model weights", weights, expectedWeightsHash);
    checkHash("Tokenizer", tokens, expectedTokensHash);
    checkHash("GSP firmware .fwimage", firmware, expectedFirmwareHash);

    // 3. Confidential mode & NVIDIA H100 P-384 SPDM attestation
    if (mode !== 0 && mode !== 1) {
      add("Statement mode byte is valid (0 or 1)", false, `got mode=${mode}`);
      return { quoteFields, gpu: null };
    }
    if (!allowOrdinary) {
      add(
        "NVIDIA H100 ran in Confidential Computing mode (mode = 1)",
        mode === 1,
        mode === 1 ? "mode = 1 (CC encrypted PCIe/FB)" : "mode = 0 (ordinary mode refused; toggle local dev override to allow)"
      );
    } else if (mode === 0) {
      if (expectedGpuRim) {
        add("H100 DMTF measurement blocks match pinned RIM", false, "cannot verify GPU RIM in ordinary mode (mode = 0)");
      } else {
        add(
          "GPU mode is ordinary (mode = 0, local dev override enabled)",
          true,
          "card vouches for nothing in ordinary mode"
        );
      }
      return { quoteFields, gpu: null };
    }
    if (mode !== 1) return { quoteFields, gpu: null };

    const gpuChain = fields["gpu-chain"];
    const gpuSigned = fields["gpu-signed"];
    const gpuSig = fields["gpu-signature"];
    if (!(gpuChain instanceof Uint8Array) || !(gpuSigned instanceof Uint8Array) || !(gpuSig instanceof Uint8Array)) {
      add("GPU attestation evidence (gpu-chain, gpu-signed, gpu-signature) present", false, "missing one or more gpu-* fields");
      return { quoteFields, gpu: null };
    }

    const gotChainHash = await sha256(gpuChain);
    add(
      "SHA-256(gpu-chain) matches statement",
      same(gotChainHash, gpuChainHash),
      hex(gotChainHash).slice(0, 24) + "…"
    );

    const gotMeasHash = await sha256(concat(gpuSigned, gpuSig));
    add(
      "SHA-256(gpu-signed || gpu-signature) matches statement",
      same(gotMeasHash, gpuMeasHash),
      hex(gotMeasHash).slice(0, 24) + "…"
    );

    let gpu = null;
    try {
      const chainInfo = await verifyGpuChain(gpuChain, now);
      add(
        "NVIDIA P-384 SPDM certificate chain verifies to Device Identity CA",
        true,
        chainInfo.certNames.join(" → ")
      );
      const measInfo = await verifyGpuMeasurements(chainInfo.akKeyInfo, gpuSigned, gpuSig);
      add(
        "H100 AK P-384 ECDSA signature verifies over SHA-384(gpu-signed)",
        true,
        `${measInfo.numBlocks} DMTF blocks (${measInfo.nonzeroBlocks} non-zero), SHA-384 ${measInfo.signedSha384.slice(0, 16)}…`
      );
      if (expectedGpuRim) {
        const mismatches = [];
        const entries = expectedGpuRim instanceof Map ? expectedGpuRim.entries() : Object.entries(expectedGpuRim);
        for (const [k, v] of entries) {
          const idx = Number(k);
          const wantVal = v instanceof Uint8Array ? v : unhex(v);
          const gotBlock = measInfo.blocks.get(idx);
          if (!gotBlock || !same(gotBlock.val, wantVal)) mismatches.push(idx);
        }
        add(
          "H100 DMTF measurement blocks match pinned RIM",
          mismatches.length === 0,
          mismatches.length === 0 ? "all pinned blocks match" : `mismatches at blocks: ${mismatches.join(", ")}`
        );
      }
      gpu = { ...chainInfo, ...measInfo };
    } catch (error) {
      add("NVIDIA H100 P-384 SPDM chain and measurement signature verify", false, String(error.message || error));
    }

    return { quoteFields, gpu };
  }

  async function verifyKeyResponse(rawOrFields, challenge, opts = {}) {
    if (!(challenge instanceof Uint8Array) || challenge.length !== 32) {
      throw new Error("key challenge must be 32 bytes");
    }
    const steps = [];
    let ks = null;
    let quoteFields = {};
    let gpu = null;

    try {
      const fields = parseResponseFields(rawOrFields);
      const ksBytes = fields["key-statement"];
      if (!(ksBytes instanceof Uint8Array)) {
        const preview = (fields._lines || []).slice(0, 3).join(" | ");
        throw new Error("missing key-statement" + (preview ? `: ${preview}` : ""));
      }
      ks = parseKeyStatement(ksBytes);
      steps.push({
        title: "Parsed 202-byte UNIMLKEY1 key statement",
        ok: true,
        detail: `seal-pub ${hex(ks.sealPub).slice(0, 24)}…, mode ${ks.mode}`,
      });

      const reportDataWanted = concat(await sha256(concat(TAG_KEY1, challenge)), await sha256(ksBytes));
      const res = await verifyQuoteAndGpu(steps, fields, {
        ...opts,
        mode: ks.mode,
        gpuChainHash: ks.gpuChainHash,
        gpuMeasHash: ks.gpuMeasHash,
        weights: ks.weights,
        tokens: ks.tokens,
        firmware: ks.firmware,
        reportDataWanted,
      });
      quoteFields = res.quoteFields;
      gpu = res.gpu;
    } catch (error) {
      steps.push({ title: "The key attestation response could be read", ok: false, detail: String(error.message || error) });
    }

    const good = steps.length >= 10 && steps.every((s) => s.ok);
    const weightsHex = ks ? hex(ks.weights) : null;
    return {
      good,
      steps,
      sealPub: good && ks ? ks.sealPub : null,
      mode: ks ? ks.mode : null,
      model: weightsHex ? identifyModel(weightsHex) : null,
      hashes: ks
        ? {
            sealPub: hex(ks.sealPub),
            weights: weightsHex,
            tokens: hex(ks.tokens),
            firmware: hex(ks.firmware),
            gpuChainHash: hex(ks.gpuChainHash),
            gpuMeasHash: hex(ks.gpuMeasHash),
          }
        : null,
      quoteFields,
      gpu,
      keyStatement: ks,
    };
  }

  async function verifyAnswerResponse(rawOrFields, params, opts = {}) {
    const { challenge, questionBody, replyKey } = params;
    if (!(challenge instanceof Uint8Array) || challenge.length !== 32) {
      throw new Error("challenge must be 32 bytes");
    }
    if (!(questionBody instanceof Uint8Array) || questionBody.length < 5) {
      throw new Error("questionBody must be >= 5 bytes");
    }
    const steps = [];
    let pace = "";
    let paceInfo = { pos: null, most: null, summary: "" };
    let st = null;
    let quoteFields = {};
    let gpu = null;

    try {
      const fields = parseResponseFields(rawOrFields);
      const sealedAnswer = fields["sealed-answer"];
      if (!(sealedAnswer instanceof Uint8Array)) {
        const preview = (fields._lines || []).slice(0, 3).join(" | ");
        throw new Error("missing sealed-answer" + (preview ? `: ${preview}` : ""));
      }
      if (!replyKey) throw new Error("missing replyKey to open sealed-answer");

      const plain = await hpkeOpenEnvelope(replyKey, sealedAnswer, INFO_ANSWER, challenge);
      const parsedReply = parseReplyPlain(plain);
      pace = parsedReply.pace;
      paceInfo = parsePace(pace);
      st = parseStatementV2(parsedReply.statementBytes);
      steps.push({
        title: "HPKE sealed-answer opens under ephemeral reply key (aad = challenge)",
        ok: true,
        detail: `${st.went.length} tokens in, ${st.came.length} tokens out`,
      });
      steps.push({
        title: "Statement carries the fresh 32-byte challenge",
        ok: same(st.challenge, challenge),
        detail: hex(st.challenge).slice(0, 24) + "…",
      });

      const asked = concat(challenge, questionBody);
      const reportDataWanted = concat(await sha256(asked), await sha256(parsedReply.statementBytes));
      const res = await verifyQuoteAndGpu(steps, fields, {
        ...opts,
        mode: st.mode,
        gpuChainHash: st.gpuChainHash,
        gpuMeasHash: st.gpuMeasHash,
        weights: st.weights,
        tokens: st.tokens,
        firmware: st.firmware,
        reportDataWanted,
      });
      quoteFields = res.quoteFields;
      gpu = res.gpu;
    } catch (error) {
      steps.push({ title: "The sealed answer could be opened and verified", ok: false, detail: String(error.message || error) });
    }

    const good = steps.length >= 11 && steps.every((s) => s.ok);
    const weightsHex = st ? hex(st.weights) : null;
    return {
      good,
      steps,
      pace,
      paceInfo,
      statement: st,
      text: good && st ? st.text : "",
      went: st ? st.went : [],
      came: st ? st.came : [],
      mode: st ? st.mode : null,
      model: weightsHex ? identifyModel(weightsHex) : null,
      hashes: st
        ? {
            weights: weightsHex,
            tokens: hex(st.tokens),
            firmware: hex(st.firmware),
            gpuChainHash: hex(st.gpuChainHash),
            gpuMeasHash: hex(st.gpuMeasHash),
          }
        : null,
      quoteFields,
      gpu,
    };
  }

  // Builds a sealed `'o'` OS command frame body (`enc(32B) || ct`).
  // Inner plaintext: `challenge(32B) || replyPub(32B) || u32le(maxNew) || u8(flags) || utf8(cmd)`.
  // `flags` bit 0 = reset KV session; bits 2:1 = osMode (0: Linux, 1: App, 2: Assistant, 3: Custom).
  async function buildOsRequest({
    sealPub,
    maxNew = 256,
    reset = false,
    osMode = 0,
    cmd,
    challenge,
    replyKeyPair,
    ephemeral,
  }) {
    const cmdText = String(cmd ?? "");
    const cmdBytes = text(cmdText);
    if (cmdBytes.length === 0) throw new Error("OS command must not be empty");
    if (!Number.isInteger(maxNew) || maxNew < 1 || maxNew > 8192) {
      throw new Error("maxNew must be between 1 and 8192");
    }
    if (!Number.isInteger(osMode) || osMode < 0 || osMode > 3) {
      throw new Error("osMode must be 0, 1, 2, or 3");
    }
    const ch = challenge || crypto.getRandomValues(new Uint8Array(32));
    const pair = replyKeyPair || await generateX25519KeyPair();
    const flags = (reset ? 1 : 0) | ((osMode & 3) << 1);
    const questionBody = concat(push32le(maxNew), new Uint8Array([flags]), cmdBytes);
    const inner = concat(ch, pair.publicKeyBytes, questionBody);
    const sealed = await hpkeSeal(sealPub, INFO_QUESTION, new Uint8Array(0), inner, ephemeral);
    if (sealed.length > 65536) throw new Error("sealed OS request exceeds 64 KiB frame limit");
    return { sealed, challenge: ch, replyKeyPair: pair, questionBody, maxNew, reset, osMode, flags, cmd: cmdText };
  }

  // ---- Generative GUI App extraction & sandboxed iframe wrapper

  function escapeHtmlText(s) {
    return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  }

  function analyzeHtmlApp(rawText) {
    let s = String(rawText ?? "").trim();
    // Strip markdown code fences (closed or truncated at maxNew)
    const fenced = /```(?:html?|HTML?)?[ \t]*\r?\n([\s\S]*?)```/i.exec(s);
    if (fenced) {
      s = fenced[1].trim();
    } else {
      s = s.replace(/^```(?:html?|HTML?)?[ \t]*\r?\n?/i, "").replace(/\r?\n?```\s*$/, "").trim();
    }

    const docIdx = s.search(/<!doctype\s+html\b|<html\b/i);
    if (docIdx >= 0) {
      s = s.slice(docIdx);
      const endMatch = /<\/html\s*>/gi;
      let lastEnd = -1;
      for (let m; (m = endMatch.exec(s));) lastEnd = m.index + m[0].length;
      if (lastEnd >= 0) {
        s = s.slice(0, lastEnd);
      }
      const scriptOpens = (s.match(/<script\b/gi) || []).length;
      const scriptCloses = (s.match(/<\/script\s*>/gi) || []).length;
      const hasHtmlClose = /<\/html\s*>/i.test(s);
      const truncated = (scriptOpens > scriptCloses) || !hasHtmlClose;

      let html = s;
      if (scriptOpens > scriptCloses) html += "\n<" + "/script>";
      if (/<body\b/i.test(html) && !/<\/body\s*>/i.test(html)) html += "\n</body>";
      if (!hasHtmlClose) html += "\n</html>";
      return { html, truncated };
    }

    const looksLikeHtml = /<(?:div|main|section|header|footer|canvas|svg|style|script|h1|h2|h3|p|table|form|button|input|ul|ol|body|head)\b/i.test(s);
    if (looksLikeHtml) {
      const scriptOpens = (s.match(/<script\b/gi) || []).length;
      const scriptCloses = (s.match(/<\/script\s*>/gi) || []).length;
      const truncated = scriptOpens > scriptCloses;
      const body = truncated ? (s + "\n<" + "/script>") : s;
      return {
        html: `<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n</head>\n<body>\n${body}\n</body>\n</html>`,
        truncated,
      };
    }

    return {
      html: `<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n</head>\n<body>\n<pre style="white-space:pre-wrap;font-family:ui-monospace,monospace;padding:16px;margin:0">${escapeHtmlText(s)}</pre>\n</body>\n</html>`,
      truncated: false,
    };
  }

  function extractHtmlApp(rawText) {
    return analyzeHtmlApp(rawText).html;
  }

  const SANDBOX_CSP =
    "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data: blob:; media-src data: blob:;";

  const VFS_MAX_FILE_BYTES = 262144;

  function normalizeVfsPath(rawPath, defaultDir = "/home/user") {
    let s = String(rawPath == null ? "" : rawPath).trim();
    if (s.includes("\0")) throw new Error("invalid NUL byte in path");
    if (!s || s === "~") return defaultDir;
    if (s.startsWith("~/")) s = "/home/user/" + s.slice(2);
    else if (!s.startsWith("/")) s = defaultDir.replace(/\/+$/, "") + "/" + s;
    const rawParts = s.split("/");
    const parts = [];
    for (const part of rawParts) {
      if (!part || part === ".") continue;
      if (part === "..") throw new Error("path traversal ('..') is not allowed");
      parts.push(part);
    }
    const norm = "/" + parts.join("/");
    if (norm !== "/home/user" && !norm.startsWith("/home/user/")) {
      throw new Error("path must reside within /home/user");
    }
    return norm;
  }

  function buildSandboxedAppDoc(rawHtml, bridgeToken, opts = {}) {
    let doc = analyzeHtmlApp(rawHtml).html;
    // Strip any model-supplied CSP meta tags so nothing can relax our strict CSP.
    doc = doc.replace(/<meta\b[^>]*http-equiv\s*=\s*(?:"content-security-policy"|'content-security-policy'|content-security-policy)[^>]*>/gi, "");

    const initialStorage = (opts && opts.initialStorage && typeof opts.initialStorage === "object") ? opts.initialStorage : {};
    const storageScope = String((opts && opts.storageScope) || "app");
    const cspTag = `<meta http-equiv="Content-Security-Policy" content="${SANDBOX_CSP}">`;
    const baseStyle = `<style>html,body{color-scheme:dark light;}body{background:#121514;color:#e9ebe7;}</style>`;
    const bridgeScript = `<script>(function(){` +
      `var T=${JSON.stringify(String(bridgeToken || ""))};` +
      `var SCOPE=${JSON.stringify(storageScope)};` +
      `var INIT_LS=${JSON.stringify(initialStorage)};` +
      `var pending=Object.create(null);var seq=0;` +
      `function callParent(msg,timeoutMs){` +
        `return new Promise(function(resolve,reject){` +
          `var id="u"+(++seq)+"-"+Math.random().toString(36).slice(2);` +
          `var t=setTimeout(function(){delete pending[id];reject(new Error("unimlOS syscall timed out"));},Number(timeoutMs)||180000);` +
          `pending[id]={resolve:resolve,reject:reject,t:t};` +
          `msg.id=id;msg.token=T;` +
          `window.parent.postMessage(msg,"*");` +
        `});` +
      `}` +
      `function makeMemStorage(kind,seed){` +
        `var store=Object.create(null);` +
        `if(seed&&typeof seed==="object"){Object.keys(seed).forEach(function(k){store[k]=String(seed[k]);});}` +
        `function sync(op,k,v){if(kind!=="local")return;try{window.parent.postMessage({type:"unimlOS:storage",token:T,scope:SCOPE,op:op,key:k,val:v},"*");}catch(_e){}}` +
        `return {` +
          `getItem:function(k){k=String(k);return Object.prototype.hasOwnProperty.call(store,k)?store[k]:null;},` +
          `setItem:function(k,v){k=String(k);var s=String(v);store[k]=s;sync("set",k,s);},` +
          `removeItem:function(k){k=String(k);delete store[k];sync("rm",k,null);},` +
          `clear:function(){store=Object.create(null);sync("clear","",null);},` +
          `key:function(i){var ks=Object.keys(store);return i>=0&&i<ks.length?ks[i]:null;},` +
          `get length(){return Object.keys(store).length;}` +
        `};` +
      `}` +
      `try{Object.defineProperty(window,"localStorage",{configurable:true,enumerable:true,value:makeMemStorage("local",INIT_LS)});}catch(_e){}` +
      `try{Object.defineProperty(window,"sessionStorage",{configurable:true,enumerable:true,value:makeMemStorage("session",null)});}catch(_e){}` +
      `function reportRuntimeError(msg,line,col,stack){` +
        `try{window.parent.postMessage({type:"unimlOS:runtimeError",token:T,message:String(msg||"Unknown error"),line:Number(line)||0,col:Number(col)||0,stack:stack?String(stack).slice(0,400):""},"*");}catch(_e){}` +
      `}` +
      `window.addEventListener("error",function(ev){` +
        `reportRuntimeError(ev.message||(ev.error&&ev.error.message)||"Script error",ev.lineno,ev.colno,ev.error&&ev.error.stack);` +
      `});` +
      `window.addEventListener("unhandledrejection",function(ev){` +
        `var r=ev.reason;reportRuntimeError(r&&r.message?r.message:String(r||"Unhandled rejection"),0,0,r&&r.stack);` +
      `});` +
      `window.addEventListener("message",function(ev){` +
        `if(ev.source!==window.parent)return;` +
        `var d=ev.data;if(!d||d.type!=="unimlOS:reply"||d.token!==T)return;` +
        `var p=pending[d.id];if(!p)return;delete pending[d.id];clearTimeout(p.t);` +
        `if(d.ok)p.resolve("value" in d?d.value:{text:d.text,pace:d.pace,pos:d.pos,most:d.most});` +
        `else p.reject(new Error(d.error||"unimlOS syscall failed"));` +
      `});` +
      `window.unimlOS=Object.freeze({` +
        `ask:function(prompt,opts){` +
          `opts=opts||{};` +
          `return callParent({type:"unimlOS:ask",prompt:String(prompt==null?"":prompt),maxNew:opts.maxNew||512,osMode:opts.osMode!=null?opts.osMode:2,reset:Boolean(opts.reset)},opts.timeoutMs);` +
        `},` +
        `openApp:function(prompt,title){` +
          `return callParent({type:"unimlOS:openApp",prompt:String(prompt==null?"":prompt),title:title?String(title):""},180000);` +
        `},` +
        `kvGet:function(key){` +
          `return callParent({type:"unimlOS:kv",op:"get",key:String(key==null?"":key)},10000);` +
        `},` +
        `kvSet:function(key,val){` +
          `return callParent({type:"unimlOS:kv",op:"set",key:String(key==null?"":key),val:val===undefined?null:val},10000);` +
        `},` +
        `fs:Object.freeze({` +
          `list:function(dir){return callParent({type:"unimlOS:fs",op:"list",path:dir==null?"/home/user":String(dir)},10000);},` +
          `read:function(path){return callParent({type:"unimlOS:fs",op:"read",path:String(path==null?"":path)},10000);},` +
          `write:function(path,content){return callParent({type:"unimlOS:fs",op:"write",path:String(path==null?"":path),content:String(content==null?"":content)},10000);},` +
          `rm:function(path){return callParent({type:"unimlOS:fs",op:"rm",path:String(path==null?"":path)},10000);}` +
        `})` +
      `});` +
      `function showToast(kind,msg){` +
        `try{` +
          `var root=document.body||document.documentElement;` +
          `var box=document.getElementById("__uniml_toast_stack");` +
          `if(!box){box=document.createElement("div");box.id="__uniml_toast_stack";` +
            `box.style.cssText="position:fixed;right:12px;bottom:12px;z-index:2147483647;display:flex;flex-direction:column;gap:6px;max-width:320px;font:13px/1.4 system-ui,sans-serif;";` +
            `root.appendChild(box);}` +
          `var card=document.createElement("div");` +
          `card.style.cssText="background:#1a1e1c;color:#e9ebe7;border:1px solid #43c59e;border-radius:10px;padding:9px 12px;box-shadow:0 8px 24px rgba(0,0,0,0.4);display:flex;gap:8px;align-items:flex-start;justify-content:space-between;";` +
          `var txt=document.createElement("span");txt.textContent=(kind?kind+": ":"")+String(msg==null?"":msg);` +
          `var x=document.createElement("button");x.type="button";x.textContent="×";` +
          `x.style.cssText="background:transparent;border:0;color:#9aa39d;font:700 15px/1 sans-serif;cursor:pointer;padding:0 2px;";` +
          `x.onclick=function(){card.remove();};` +
          `card.appendChild(txt);card.appendChild(x);box.appendChild(card);` +
          `setTimeout(function(){if(card.parentNode)card.remove();},4500);` +
        `}catch(_e){}` +
      `}` +
      `window.alert=function(m){showToast("",m);};` +
      `window.confirm=function(m){showToast("confirm",m);return true;};` +
      `window.prompt=function(m,d){showToast("prompt",m);return d==null?"":String(d);};` +
    `})();` + `<` + `/script>`;

    const injected = `${cspTag}\n${baseStyle}\n${bridgeScript}`;
    if (/<head\b[^>]*>/i.test(doc)) {
      return doc.replace(/<head\b[^>]*>/i, (m) => `${m}\n${injected}`);
    }
    if (/<html\b[^>]*>/i.test(doc)) {
      return doc.replace(/<html\b[^>]*>/i, (m) => `${m}\n<head>\n${injected}\n</head>`);
    }
    return `<!doctype html>\n<html>\n<head>\n${injected}\n</head>\n<body>\n${doc}\n</body>\n</html>`;
  }

  // Builds a sealed `'e'` single-turn prompt frame body (`enc(32B) || ct`).
  // Inner plaintext: `challenge(32B) || replyPub(32B) || u32le(maxNew) || utf8(question)`.
  async function buildAskRequest({ sealPub, maxNew = 120, question, challenge, replyKeyPair, ephemeral }) {
    const qText = String(question ?? "");
    const qBytes = text(qText);
    if (qBytes.length === 0) throw new Error("question must not be empty");
    const ch = challenge || crypto.getRandomValues(new Uint8Array(32));
    const pair = replyKeyPair || await generateX25519KeyPair();
    const questionBody = concat(push32le(maxNew), qBytes);
    const inner = concat(ch, pair.publicKeyBytes, questionBody);
    const sealed = await hpkeSeal(sealPub, INFO_QUESTION, new Uint8Array(0), inner, ephemeral);
    if (sealed.length > 65536) throw new Error("sealed prompt exceeds 64 KiB frame limit");
    return { sealed, challenge: ch, replyKeyPair: pair, questionBody, maxNew, question: qText };
  }

  // ---- Untrusted HTTP relay client (talks to scripts/os-server.py)

  function httpError(resp, data, fallback) {
    const err = new Error((data && data.error) || fallback);
    err.status = resp.status;
    err.busy = Boolean((data && data.busy) || resp.status === 503);
    return err;
  }

  async function relayInfo(relayBase, fetcher = fetch) {
    const base = String(relayBase || "").replace(/\/+$/, "");
    const resp = await fetcher(base + "/api/info", { cache: "no-store" });
    const data = await resp.json();
    if (!resp.ok) throw httpError(resp, data, `relay /api/info returned ${resp.status}`);
    return data;
  }

  async function relayHealth(relayBase, fetcher = fetch) {
    const base = String(relayBase || "").replace(/\/+$/, "");
    const resp = await fetcher(base + "/api/health", { cache: "no-store" });
    const data = await resp.json();
    if (!resp.ok) throw httpError(resp, data, `relay /api/health returned ${resp.status}`);
    return data;
  }

  async function fetchKey(relayBase, fetcher = fetch, challengeOpt = null) {
    const base = String(relayBase || "").replace(/\/+$/, "");
    const challenge = challengeOpt || crypto.getRandomValues(new Uint8Array(32));
    const resp = await fetcher(base + "/api/key", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ challenge: hex(challenge) }),
    });
    const data = await resp.json();
    if (!resp.ok) throw httpError(resp, data, `relay /api/key returned ${resp.status}`);
    return { raw: data.raw, challenge };
  }

  async function sendSealedFrame(relayBase, kind, sealedBytes, fetcher = fetch) {
    if (kind !== "e" && kind !== "o") throw new Error(`unsupported sealed frame kind: ${kind}`);
    const base = String(relayBase || "").replace(/\/+$/, "");
    const resp = await fetcher(base + "/api/" + kind, {
      method: "POST",
      headers: { "Content-Type": "application/octet-stream" },
      body: sealedBytes,
    });
    const data = await resp.json();
    if (!resp.ok) throw httpError(resp, data, `relay /api/${kind} returned ${resp.status}`);
    return data.raw;
  }

  scope.UnimlOs = {
    REFERENCE_HASHES,
    KNOWN_MODELS,
    ZERO_HASH,
    SANDBOX_CSP,
    identifyModel,
    parseResponseFields,
    parseKeyStatement,
    parseStatementV2,
    parseReplyPlain,
    parsePace,
    verifyKeyResponse,
    verifyAnswerResponse,
    buildOsRequest,
    buildAskRequest,
    analyzeHtmlApp,
    extractHtmlApp,
    buildSandboxedAppDoc,
    VFS_MAX_FILE_BYTES,
    normalizeVfsPath,
    relayInfo,
    relayHealth,
    fetchKey,
    sendSealedFrame,
  };
})(typeof window !== "undefined" ? window : globalThis);
