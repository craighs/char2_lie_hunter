/*!
 * example_js_browser_and_node.js
 * ============================================================================
 * Modern `fetch()` + HTTP `Range` Byte-Slice Client for Browser & Node.js 18+
 * (`char2_lie_hunter` / `CF-WASM-DB-STAGE17`, zero external npm dependencies)
 *
 * RED-TEAM / TRUTHMODE SAFEGUARDS:
 * 1. Exact Byte-Range Slicing: Requests `Range: bytes=start-end` against static
 *    `/assets/tensors/stage_XX.bin`, and safely handles both `206 Partial Content`
 *    and fallback `200 OK` responses without corrupting `DataView` offsets.
 * 2. WebCrypto SHA-256 Verification: Uses `globalThis.crypto.subtle.digest`
 *    (standard in modern browsers, Cloudflare Workers, and Node 18+) to verify
 *    `slice_sha256` BEFORE unpacking structure constants.
 * 3. BigInt Bitmask Jacobi Verifier: Uses native ES2020 `BigInt` (`1n << BigInt(k)`)
 *    for exact arbitrary-dimension (`d <= 512`) GF(2) vector arithmetic with
 *    zero 32-bit signed bitwise overflow bugs!
 * ============================================================================
 */

"use strict";

const TENSOR_MAGIC = "C2TNSR01";
const SLICE_FRAME_MAGIC = 0xC217;

async function sha256Hex(uint8Bytes) {
  if (globalThis.crypto && globalThis.crypto.subtle) {
    const digest = await globalThis.crypto.subtle.digest("SHA-256", uint8Bytes);
    return Array.from(new Uint8Array(digest))
      .map((b) => b.toString(16).padStart(2, "0"))
      .join("");
  }
  const nodeCrypto = require("crypto");
  return nodeCrypto.createHash("sha256").update(uint8Bytes).digest("hex");
}

function unpackC2TnsrArrayBuffer(arrayBuffer) {
  const bytes = new Uint8Array(arrayBuffer);
  let base = 0;
  if (bytes.byteLength >= 8) {
    const magic = String.fromCharCode.apply(null, Array.from(bytes.subarray(0, 8)));
    if (magic === TENSOR_MAGIC) {
      base = 16;
    }
  }
  if (bytes.byteLength < base + 16) {
    throw new Error("Truncated C2TNSR01 slice header");
  }

  const dv = new DataView(bytes.buffer, bytes.byteOffset + base, bytes.byteLength - base);
  const encoding = dv.getUint8(0);
  const superFlags = dv.getUint8(1);
  const dim = dv.getUint16(2, true);
  const evenDim = dv.getUint16(4, true);
  const oddDim = dv.getUint16(6, true);
  const nnzBrackets = dv.getUint32(8, true);
  const nnzSquaring = dv.getUint16(12, true);
  const sliceMagic = dv.getUint16(14, true);

  if (sliceMagic !== SLICE_FRAME_MAGIC) {
    throw new Error("Invalid C2TNSR01 slice magic: 0x" + sliceMagic.toString(16));
  }

  let cursor = 16;
  const triples = [];

  if (encoding === 0) {
    for (let t = 0; t < nnzBrackets; t++) {
      triples.push([dv.getUint8(cursor), dv.getUint8(cursor + 1), dv.getUint8(cursor + 2)]);
      cursor += 3;
    }
  } else if (encoding === 1) {
    for (let t = 0; t < nnzBrackets; t++) {
      triples.push([
        dv.getUint16(cursor, true),
        dv.getUint16(cursor + 2, true),
        dv.getUint16(cursor + 4, true)
      ]);
      cursor += 6;
    }
  } else if (encoding === 2) {
    const wordsPerCol = Math.ceil(dim / 64);
    for (let i = 0; i < dim; i++) {
      for (let j = i + 1; j < dim; j++) {
        for (let w = 0; w < wordsPerCol; w++) {
          let word = dv.getBigUint64(cursor, true);
          cursor += 8;
          let bitPos = 0;
          while (word !== 0n) {
            if ((word & 1n) === 1n) {
              const k = w * 64 + bitPos;
              if (k < dim) triples.push([i, j, k]);
            }
            word >>= 1n;
            bitPos += 1;
          }
        }
      }
    }
  } else {
    throw new Error("Unsupported encoding: " + encoding);
  }

  const squaringTerms = [];
  if ((superFlags & 1) !== 0 && nnzSquaring > 0) {
    for (let s = 0; s < nnzSquaring; s++) {
      squaringTerms.push([dv.getUint16(cursor, true), dv.getUint16(cursor + 2, true)]);
      cursor += 4;
    }
  }

  return {
    encoding,
    is_superalgebra: (superFlags & 1) !== 0,
    dim,
    even_dim: evenDim,
    odd_dim: oddDim,
    triples,
    squaring_terms: squaringTerms
  };
}

function verifyJacobiBigInt(tensor) {
  const d = tensor.dim;
  const ad = Array.from({ length: d }, () => Array(d).fill(0n));
  for (const [i, j, k] of tensor.triples) {
    const bit = 1n << BigInt(k);
    ad[i][j] ^= bit;
    ad[j][i] ^= bit;
  }

  function bracketVecBasis(mask, m) {
    let acc = 0n;
    let cur = mask;
    let idx = 0;
    while (cur !== 0n) {
      if ((cur & 1n) === 1n && idx !== m) {
        acc ^= ad[idx][m];
      }
      cur >>= 1n;
      idx += 1;
    }
    return acc;
  }

  let triplesChecked = 0;
  let errors = 0;
  for (let i = 0; i < d; i++) {
    for (let j = i + 1; j < d; j++) {
      const bij = ad[i][j];
      for (let k = j + 1; k < d; k++) {
        triplesChecked += 1;
        const t1 = bracketVecBasis(bij, k);
        const t2 = bracketVecBasis(ad[j][k], i);
        const t3 = bracketVecBasis(ad[i][k], j);
        if ((t1 ^ t2 ^ t3) !== 0n) {
          errors += 1;
        }
      }
    }
  }
  return { triplesChecked, errors };
}

async function fetchAlgebraViaStaticRange(baseUrl, algebraId) {
  const root = baseUrl.replace(/\/+$/, "");
  const idxResp = await fetch(root + "/api/v1/index.json", {
    headers: { Accept: "application/json" }
  });
  if (!idxResp.ok) {
    throw new Error("Failed loading /api/v1/index.json: HTTP " + idxResp.status);
  }
  const manifest = await idxResp.json();
  const rec = manifest.records.find((r) => r.id === algebraId || r.name === algebraId);
  if (!rec) {
    throw new Error("Algebra not found in manifest: " + algebraId);
  }

  const start = Number(rec.byte_offset);
  const endInc = start + Number(rec.byte_len) - 1;
  const rangeResp = await fetch(root + rec.vault_path, {
    headers: { Range: `bytes=${start}-${endInc}` }
  });
  if (!rangeResp.ok && rangeResp.status !== 206) {
    throw new Error("Vault fetch failed: HTTP " + rangeResp.status);
  }

  const rawAb = await rangeResp.arrayBuffer();
  const sliceAb =
    rangeResp.status === 206 || rawAb.byteLength === Number(rec.byte_len)
      ? rawAb
      : rawAb.slice(start, start + Number(rec.byte_len));

  const digest = await sha256Hex(new Uint8Array(sliceAb));
  if (rec.slice_sha256 && digest !== rec.slice_sha256) {
    throw new Error(`SHA-256 mismatch: expected ${rec.slice_sha256}, got ${digest}`);
  }

  const tensor = unpackC2TnsrArrayBuffer(sliceAb);
  const audit = verifyJacobiBigInt(tensor);
  return { record: rec, tensor, audit, sha256: digest, httpStatus: rangeResp.status };
}

if (typeof module === "object" && module.exports) {
  module.exports = {
    fetchAlgebraViaStaticRange,
    unpackC2TnsrArrayBuffer,
    verifyJacobiBigInt,
    sha256Hex
  };
}

if (typeof require === "function" && require.main === module) {
  const baseUrl = process.argv[2] || "http://127.0.0.1:8788";
  const target = process.argv[3] || "stage17b_shen_gs2_d14";
  fetchAlgebraViaStaticRange(baseUrl, target)
    .then((res) => {
      console.log("[JS Range Client OK]", {
        id: res.record.id,
        name: res.record.name,
        httpStatus: res.httpStatus,
        dim: res.tensor.dim,
        nnz: res.tensor.triples.length,
        jacobiTriples: res.audit.triplesChecked,
        jacobiErrors: res.audit.errors
      });
      if (res.audit.errors !== 0) process.exit(1);
    })
    .catch((err) => {
      console.error("[JS Range Client FAILED]", err);
      process.exit(1);
    });
}
