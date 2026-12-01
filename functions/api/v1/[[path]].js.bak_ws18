/*!
 * functions_api_v1_algebras.js
 * ============================================================================
 * Cloudflare Pages Functions Router for char2_lie_hunter (CF-WASM-DB-STAGE17)
 * Deployment Path: functions/api/v1/[[path]].js
 *
 * ZERO D1 / R2 / KV DEPENDENCIES:
 * - Reads static /api/v1/index.json (or binary /assets/catalog_index.bin) and
 *   byte-slices /assets/tensors/stage_XX.bin via context.env.ASSETS.fetch().
 * - Caches parsed catalog metadata in Worker isolate memory for sub-millisecond
 *   filtering across all 2,526 GF(2) Lie and superalgebra records.
 * - Synthesizes json, c2tnsr, sage, gap, magma, and rust exports on the fly!
 * - Exports both Cloudflare Pages `onRequest(context)` AND pure helper routines
 *   for offline Node.js CI/CD verification.
 * ============================================================================
 */

"use strict";

const TENSOR_MAGIC = "C2TNSR01";
const SLICE_FRAME_MAGIC = 0xC217;

let CACHED_INDEX_MANIFEST = null;

const CORS_HEADERS = {
  "Access-Control-Allow-Origin": "*",
  "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
  "Access-Control-Allow-Headers": "Content-Type, Range, Accept",
  "Access-Control-Expose-Headers": "Content-Length, Content-Range, X-Total-Count, X-Slice-SHA256"
};

function jsonResponse(payload, status, extraHeaders) {
  const body = JSON.stringify(payload, null, 2);
  return new Response(body, {
    status: status || 200,
    headers: Object.assign(
      {
        "Content-Type": "application/json; charset=utf-8",
        "Cache-Control": "public, max-age=300"
      },
      CORS_HEADERS,
      extraHeaders || {}
    )
  });
}

function parseBoolParam(val) {
  if (val === null || val === undefined || val === "") {
    return null;
  }
  const lc = String(val).trim().toLowerCase();
  if (lc === "true" || lc === "1" || lc === "yes") {
    return true;
  }
  if (lc === "false" || lc === "0" || lc === "no") {
    return false;
  }
  return null;
}

function parseIntParam(val) {
  if (val === null || val === undefined || val === "") {
    return null;
  }
  const n = Number(val);
  return Number.isFinite(n) ? Math.trunc(n) : null;
}

/**
 * Filter and sort catalog records using all 21 API v1 query parameters.
 */
function filterAndSortAlgebras(records, searchParams) {
  const get = (k) => {
    const v = searchParams.get(k);
    return v !== null ? v.trim() : null;
  };

  const idParam = get("id");
  const idSet = idParam
    ? new Set(
        idParam
          .split(",")
          .map((s) => s.trim())
          .filter(Boolean)
      )
    : null;

  const nameParam = get("name") ? get("name").toLowerCase() : null;
  const qParam = get("q") ? get("q").toLowerCase() : null;
  const dimExact = parseIntParam(get("dim"));
  const minDim = parseIntParam(get("min_dim"));
  const maxDim = parseIntParam(get("max_dim"));
  const stageExact = parseIntParam(get("stage"));
  const subStageParam = get("sub_stage") ? get("sub_stage").toLowerCase() : null;
  const familyParam = get("family") ? get("family").toLowerCase() : null;
  const mechParam = get("mechanism") ? get("mechanism").toLowerCase() : null;
  const isSuper = parseBoolParam(get("is_superalgebra"));
  const isCentralSimple = parseBoolParam(get("is_central_simple"));
  const centroidExact = parseIntParam(get("centroid_dim"));
  const derExact = parseIntParam(get("der_dim"));
  const minDerDim = parseIntParam(get("min_der_dim"));
  const maxDerDim = parseIntParam(get("max_der_dim"));
  const twoClosureExact = parseIntParam(get("two_closure_dim"));
  const q2Rad0 = parseBoolParam(get("q2_rad0"));
  const dnaParam = get("dna");

  const matched = [];
  for (let i = 0; i < records.length; i++) {
    const r = records[i];
    if (idSet && !idSet.has(r.id)) continue;
    if (nameParam && String(r.name || "").toLowerCase().indexOf(nameParam) === -1) continue;
    if (qParam) {
      const hay = [r.id, r.name, r.family, r.mechanism, r.sub_stage, r.dna]
        .join(" ")
        .toLowerCase();
      if (hay.indexOf(qParam) === -1) continue;
    }
    if (dimExact !== null && r.dim !== dimExact) continue;
    if (minDim !== null && r.dim < minDim) continue;
    if (maxDim !== null && r.dim > maxDim) continue;
    if (stageExact !== null && r.stage !== stageExact) continue;
    if (subStageParam && String(r.sub_stage || "").toLowerCase() !== subStageParam) continue;
    if (familyParam && String(r.family || "").toLowerCase().indexOf(familyParam) === -1) continue;
    if (mechParam && String(r.mechanism || "").toLowerCase().indexOf(mechParam) === -1) continue;
    if (isSuper !== null && Boolean(r.is_superalgebra) !== isSuper) continue;
    if (isCentralSimple !== null && Boolean(r.is_central_simple) !== isCentralSimple) continue;
    if (centroidExact !== null && r.centroid_dim !== centroidExact) continue;
    if (derExact !== null && r.der_dim !== derExact) continue;
    if (minDerDim !== null && r.der_dim < minDerDim) continue;
    if (maxDerDim !== null && r.der_dim > maxDerDim) continue;
    if (twoClosureExact !== null && r.two_closure_dim !== twoClosureExact) continue;
    if (q2Rad0 !== null && Boolean(r.q2_rad0) !== q2Rad0) continue;
    if (dnaParam && !String(r.dna || "").startsWith(dnaParam)) continue;
    matched.push(r);
  }

  const sortRaw = get("sort") || "dim";
  const desc = sortRaw.startsWith("-");
  const sortField = desc ? sortRaw.slice(1) : sortRaw;
  const allowedSort = new Set([
    "dim",
    "stage",
    "der_dim",
    "two_closure_dim",
    "centroid_dim",
    "nnz_brackets",
    "name",
    "id"
  ]);
  const key = allowedSort.has(sortField) ? sortField : "dim";

  matched.sort((a, b) => {
    const va = a[key];
    const vb = b[key];
    let cmp = 0;
    if (typeof va === "string" || typeof vb === "string") {
      cmp = String(va || "").localeCompare(String(vb || ""));
    } else {
      cmp = (va || 0) - (vb || 0);
    }
    if (cmp === 0) {
      cmp = String(a.id).localeCompare(String(b.id));
    }
    return desc ? -cmp : cmp;
  });

  const rawLimit = parseIntParam(get("limit"));
  const limit = rawLimit === null ? 100 : Math.min(Math.max(1, rawLimit), 2526);
  const rawOffset = parseIntParam(get("offset"));
  const offset = rawOffset === null ? 0 : Math.max(0, rawOffset);

  return {
    total_matches: matched.length,
    limit,
    offset,
    sort: sortRaw,
    items: matched.slice(offset, offset + limit)
  };
}

/**
 * Unpack either a standalone C2TNSR01 buffer or a raw 0xC217 slice ArrayBuffer.
 */
function unpackC2TensorBuffer(arrayBuffer) {
  const bytes = new Uint8Array(arrayBuffer);
  if (bytes.byteLength < 16) {
    throw new Error("Tensor buffer truncated (< 16 bytes)");
  }
  let pos = 0;
  const magicAscii = String.fromCharCode.apply(null, Array.from(bytes.subarray(0, 8)));
  if (magicAscii === TENSOR_MAGIC) {
    pos = 16;
  }
  if (pos + 16 > bytes.byteLength) {
    throw new Error("Tensor slice header truncated");
  }
  const dv = new DataView(bytes.buffer, bytes.byteOffset + pos, bytes.byteLength - pos);
  const encoding = dv.getUint8(0);
  const superFlags = dv.getUint8(1);
  const dim = dv.getUint16(2, true);
  const evenDim = dv.getUint16(4, true);
  const oddDim = dv.getUint16(6, true);
  const nnzBrackets = dv.getUint32(8, true);
  const nnzSquaring = dv.getUint16(12, true);
  const sliceMagic = dv.getUint16(14, true);

  if (sliceMagic !== SLICE_FRAME_MAGIC) {
    throw new Error(
      "Invalid C2TNSR01 slice magic: expected 0xC217, got 0x" + sliceMagic.toString(16)
    );
  }

  let cursor = 16;
  const triples = [];

  if (encoding === 0) {
    const needed = cursor + nnzBrackets * 3;
    if (needed > dv.byteLength) {
      throw new Error("SparseTriplesU8 payload truncated");
    }
    for (let t = 0; t < nnzBrackets; t++) {
      const i = dv.getUint8(cursor);
      const j = dv.getUint8(cursor + 1);
      const k = dv.getUint8(cursor + 2);
      triples.push([i, j, k]);
      cursor += 3;
    }
  } else if (encoding === 1) {
    const needed = cursor + nnzBrackets * 6;
    if (needed > dv.byteLength) {
      throw new Error("SparseTriplesU16 payload truncated");
    }
    for (let t = 0; t < nnzBrackets; t++) {
      const i = dv.getUint16(cursor, true);
      const j = dv.getUint16(cursor + 2, true);
      const k = dv.getUint16(cursor + 4, true);
      triples.push([i, j, k]);
      cursor += 6;
    }
  } else if (encoding === 2) {
    const wordsPerCol = Math.ceil(dim / 64);
    const numPairs = (dim * (dim - 1)) / 2;
    const needed = cursor + numPairs * wordsPerCol * 8;
    if (needed > dv.byteLength) {
      throw new Error("DenseBitPacked payload truncated");
    }
    for (let i = 0; i < dim; i++) {
      for (let j = i + 1; j < dim; j++) {
        for (let w = 0; w < wordsPerCol; w++) {
          const lo = dv.getUint32(cursor, true);
          const hi = dv.getUint32(cursor + 4, true);
          cursor += 8;
          if (lo !== 0) {
            for (let b = 0; b < 32; b++) {
              if ((lo >>> b) & 1) {
                const k = w * 64 + b;
                if (k < dim) triples.push([i, j, k]);
              }
            }
          }
          if (hi !== 0) {
            for (let b = 0; b < 32; b++) {
              if ((hi >>> b) & 1) {
                const k = w * 64 + 32 + b;
                if (k < dim) triples.push([i, j, k]);
              }
            }
          }
        }
      }
    }
  } else {
    throw new Error("Unsupported C2TNSR01 encoding byte: " + encoding);
  }

  const squaringTerms = [];
  if ((superFlags & 1) !== 0 && nnzSquaring > 0) {
    const neededSq = cursor + nnzSquaring * 4;
    if (neededSq > dv.byteLength) {
      throw new Error("Superalgebra squaring payload truncated");
    }
    for (let s = 0; s < nnzSquaring; s++) {
      const oddIdx = dv.getUint16(cursor, true);
      const evenK = dv.getUint16(cursor + 2, true);
      squaringTerms.push([oddIdx, evenK]);
      cursor += 4;
    }
  }

  return {
    encoding,
    is_superalgebra: (superFlags & 1) !== 0,
    dim,
    even_dim: evenDim,
    odd_dim: oddDim,
    nnz_brackets: triples.length,
    nnz_squaring: squaringTerms.length,
    triples,
    squaring_terms: squaringTerms,
    raw_slice: bytes.subarray(pos, pos + cursor)
  };
}

function wrapStandaloneC2Tnsr(stage, rawSliceBytes) {
  const out = new Uint8Array(16 + rawSliceBytes.byteLength);
  for (let i = 0; i < 8; i++) {
    out[i] = TENSOR_MAGIC.charCodeAt(i);
  }
  const dv = new DataView(out.buffer);
  dv.setUint8(8, stage & 0xff);
  dv.setUint8(9, 1);
  dv.setUint16(10, 16, true);
  dv.setUint32(12, 1, true);
  out.set(rawSliceBytes, 16);
  return out;
}

/**
 * Synthesize Computer Algebra System source code over GF(2).
 */
function synthesizeCasExport(record, unpacked, format) {
  const d = unpacked.dim;
  const triples = unpacked.triples;
  const sq = unpacked.squaring_terms;
  const grouped = new Map();
  for (let t = 0; t < triples.length; t++) {
    const [i, j, k] = triples[t];
    const key = i + "," + j;
    if (!grouped.has(key)) grouped.set(key, []);
    grouped.get(key).push(k);
  }

  if (format === "sage") {
    const lines = [
      "# SageMath GF(2) Structure-Constant Loader",
      "# Algebra: " + record.name + " (" + record.id + "), d = " + d + ", DNA = " + record.dna,
      "F = GF(2)",
      "names = [f'e{i}' for i in range(" + d + ")]",
      "sc_dict = {"
    ];
    for (const [ij, ks] of grouped.entries()) {
      const [iStr, jStr] = ij.split(",");
      const rhs = ks.map((k) => "'e" + k + "': F(1)").join(", ");
      lines.push("    ('e" + iStr + "', 'e" + jStr + "'): {" + rhs + "},");
    }
    lines.push("}");
    lines.push("L = LieAlgebra(F, sc_dict, names=names)");
    if (unpacked.is_superalgebra) {
      lines.push("# Z/2Z Superalgebra grading: even indices 0.." + (unpacked.even_dim - 1) + ", odd indices " + unpacked.even_dim + ".." + (d - 1));
      lines.push("ODD_BASIS_SQUARING = " + JSON.stringify(sq));
    }
    lines.push("print('Loaded', L, 'dimension =', L.dimension())");
    return { mime: "text/x-python; charset=utf-8", ext: "sage", body: lines.join("\n") + "\n" };
  }

  if (format === "gap") {
    const lines = [
      "# GAP 4 GF(2) Structure-Constant Loader (1-indexed basis)",
      "# Algebra: " + record.name + " (" + record.id + "), d = " + d + ", DNA = " + record.dna,
      "T := EmptySCTable(" + d + ", Zero(GF(2)), \"antisymmetric\");;"
    ];
    for (const [ij, ks] of grouped.entries()) {
      const [iStr, jStr] = ij.split(",");
      const i1 = Number(iStr) + 1;
      const j1 = Number(jStr) + 1;
      const flat = ks.map((k) => "One(GF(2)), " + (k + 1)).join(", ");
      lines.push("SetEntrySCTable(T, " + i1 + ", " + j1 + ", [ " + flat + " ]);;");
    }
    lines.push("L := LieAlgebraByStructureConstants(GF(2), T);;");
    if (unpacked.is_superalgebra) {
      lines.push("# Note: L above is the BGLLS desuperization F(g); odd basis squaring pairs (0-indexed): " + JSON.stringify(sq));
    }
    lines.push("Print(\"Loaded \", L, \" dim=\", Dimension(L), \"\\n\");");
    return { mime: "text/plain; charset=utf-8", ext: "gap", body: lines.join("\n") + "\n" };
  }

  if (format === "magma") {
    const tupleStrs = triples.map(
      ([i, j, k]) => "<" + (i + 1) + ", " + (j + 1) + ", " + (k + 1) + ", F!1>"
    );
    const revStrs = triples.map(
      ([i, j, k]) => "<" + (j + 1) + ", " + (i + 1) + ", " + (k + 1) + ", F!1>"
    );
    const allTuples = tupleStrs.concat(revStrs);
    const lines = [
      "// Magma GF(2) Structure-Constant Loader (1-indexed basis)",
      "// Algebra: " + record.name + " (" + record.id + "), d = " + d + ", DNA = " + record.dna,
      "F := GF(2);",
      "T := [",
      "  " + allTuples.join(",\n  "),
      "];",
      "L := LieAlgebra< F, " + d + " | T : Check := true >;",
      "printf \"Loaded %o of dim %o\\n\", L, Dimension(L);"
    ];
    return { mime: "text/plain; charset=utf-8", ext: "magma", body: lines.join("\n") + "\n" };
  }

  if (format === "rust") {
    const words = Math.ceil(d / 64);
    const tripleLit = triples.map(([i, j, k]) => "    (" + i + ", " + j + ", " + k + "),").join("\n");
    const sqLit = sq.map(([m, k]) => "    (" + m + ", " + k + "),").join("\n");
    const lines = [
      "// Generated GF(2) Tensor Module for " + record.name + " (" + record.id + ")",
      "pub const ALGEBRA_ID: &str = \"" + record.id + "\";",
      "pub const DIM: usize = " + d + ";",
      "pub const EVEN_DIM: usize = " + unpacked.even_dim + ";",
      "pub const ODD_DIM: usize = " + unpacked.odd_dim + ";",
      "pub const WORDS: usize = " + words + ";",
      "pub const TRIPLES: &[(u16, u16, u16)] = &[",
      tripleLit,
      "];",
      "pub const SQUARING_TERMS: &[(u16, u16)] = &[",
      sqLit,
      "];",
      "",
      "pub fn bracket(x: &[u64; WORDS], y: &[u64; WORDS]) -> [u64; WORDS] {",
      "    let mut out = [0u64; WORDS];",
      "    for &(i, j, k) in TRIPLES {",
      "        let xi = (x[(i as usize) >> 6] >> ((i as usize) & 63)) & 1;",
      "        let yj = (y[(j as usize) >> 6] >> ((j as usize) & 63)) & 1;",
      "        let xj = (x[(j as usize) >> 6] >> ((j as usize) & 63)) & 1;",
      "        let yi = (y[(i as usize) >> 6] >> ((i as usize) & 63)) & 1;",
      "        if (xi & yj) ^ (xj & yi) == 1 {",
      "            out[(k as usize) >> 6] ^= 1u64 << ((k as usize) & 63);",
      "        }",
      "    }",
      "    out",
      "}"
    ];
    return { mime: "text/x-rust; charset=utf-8", ext: "rs", body: lines.join("\n") + "\n" };
  }

  throw new Error("Unsupported format '" + format + "'. Expected json|c2tnsr|sage|gap|magma|rust");
}

async function loadIndexManifest(context) {
  if (CACHED_INDEX_MANIFEST) {
    return CACHED_INDEX_MANIFEST;
  }
  const assetFetcher =
    context && context.env && context.env.ASSETS ? context.env.ASSETS : { fetch: globalThis.fetch };
  const indexUrl = new URL("/api/v1/index.json", context.request.url);
  const resp = await assetFetcher.fetch(new Request(indexUrl.toString(), { method: "GET" }));
  if (!resp.ok) {
    throw new Error("Failed to load static /api/v1/index.json (HTTP " + resp.status + ")");
  }
  CACHED_INDEX_MANIFEST = await resp.json();
  return CACHED_INDEX_MANIFEST;
}

async function fetchTensorSlice(context, record) {
  const assetFetcher =
    context && context.env && context.env.ASSETS ? context.env.ASSETS : { fetch: globalThis.fetch };
  const vaultUrl = new URL(record.vault_path, context.request.url);
  const start = Number(record.byte_offset);
  const endInclusive = start + Number(record.byte_len) - 1;

  const resp = await assetFetcher.fetch(
    new Request(vaultUrl.toString(), {
      method: "GET",
      headers: { Range: "bytes=" + start + "-" + endInclusive }
    })
  );
  if (!resp.ok && resp.status !== 206) {
    throw new Error("Failed to read vault " + record.vault_path + " (HTTP " + resp.status + ")");
  }
  const buf = await resp.arrayBuffer();
  if (resp.status === 206 || buf.byteLength === Number(record.byte_len)) {
    return buf;
  }
  return buf.slice(start, start + Number(record.byte_len));
}

async function onRequest(context) {
  const req = context.request;
  if (req.method === "OPTIONS") {
    return new Response(null, { status: 204, headers: CORS_HEADERS });
  }
  if (req.method !== "GET" && req.method !== "HEAD") {
    return jsonResponse({ error: "Method not allowed; use GET or HEAD" }, 405);
  }

  const url = new URL(req.url);
  const path = url.pathname.replace(/\/+$/, "");

  try {
    if (path === "/api/v1/index.json") {
      const manifest = await loadIndexManifest(context);
      return jsonResponse(manifest, 200);
    }

    if (path === "/api/v1/algebras") {
      const manifest = await loadIndexManifest(context);
      const result = filterAndSortAlgebras(manifest.records || [], url.searchParams);
      return jsonResponse(
        {
          api_version: manifest.api_version || "1.0.0",
          catalog_total: manifest.total_records,
          distinct_simple_classes: manifest.distinct_simple_classes,
          query_matches: result.total_matches,
          limit: result.limit,
          offset: result.offset,
          sort: result.sort,
          items: result.items
        },
        200,
        { "X-Total-Count": String(result.total_matches) }
      );
    }

    const dlMatch = path.match(/^\/api\/v1\/algebras\/([^/]+)\/download$/);
    if (dlMatch) {
      const targetId = decodeURIComponent(dlMatch[1]);
      const format = (url.searchParams.get("format") || "json").trim().toLowerCase();
      const manifest = await loadIndexManifest(context);
      const record = (manifest.records || []).find((r) => r.id === targetId || r.name === targetId);
      if (!record) {
        return jsonResponse({ error: "Algebra not found: " + targetId }, 404);
      }

      const sliceBuf = await fetchTensorSlice(context, record);
      const unpacked = unpackC2TensorBuffer(sliceBuf);

      if (format === "c2tnsr") {
        const packet = wrapStandaloneC2Tnsr(record.stage, unpacked.raw_slice);
        return new Response(packet, {
          status: 200,
          headers: Object.assign(
            {
              "Content-Type": "application/octet-stream",
              "Content-Disposition": "attachment; filename=\"" + record.id + ".c2tnsr\"",
              "X-Slice-SHA256": record.slice_sha256 || ""
            },
            CORS_HEADERS
          )
        });
      }

      if (format === "json") {
        return jsonResponse(
          {
            metadata: record,
            tensor: {
              field: "GF(2)",
              dim: unpacked.dim,
              even_dim: unpacked.even_dim,
              odd_dim: unpacked.odd_dim,
              is_superalgebra: unpacked.is_superalgebra,
              nnz_brackets: unpacked.nnz_brackets,
              nnz_squaring: unpacked.nnz_squaring,
              triples: unpacked.triples,
              squaring_terms: unpacked.squaring_terms
            }
          },
          200,
          { "X-Slice-SHA256": record.slice_sha256 || "" }
        );
      }

      if (["sage", "gap", "magma", "rust"].includes(format)) {
        const rendered = synthesizeCasExport(record, unpacked, format);
        return new Response(rendered.body, {
          status: 200,
          headers: Object.assign(
            {
              "Content-Type": rendered.mime,
              "Content-Disposition":
                "attachment; filename=\"" + record.id + "." + rendered.ext + "\"",
              "X-Slice-SHA256": record.slice_sha256 || ""
            },
            CORS_HEADERS
          )
        });
      }

      return jsonResponse(
        {
          error: "Unsupported format '" + format + "'",
          supported_formats: ["json", "c2tnsr", "sage", "gap", "magma", "rust"]
        },
        400
      );
    }

    const proofMatch = path.match(/^\/api\/v1\/proofs\/([^/]+)$/);
    if (proofMatch) {
      const slug = decodeURIComponent(proofMatch[1]).replace(/\.json$/i, "");
      const assetFetcher =
        context && context.env && context.env.ASSETS
          ? context.env.ASSETS
          : { fetch: globalThis.fetch };
      const proofUrl = new URL("/api/v1/proofs/" + slug + ".json", req.url);
      const resp = await assetFetcher.fetch(new Request(proofUrl.toString(), { method: "GET" }));
      if (!resp.ok) {
        return jsonResponse({ error: "Proof family not found: " + slug }, 404);
      }
      const proofJson = await resp.json();
      return jsonResponse(proofJson, 200);
    }

    return jsonResponse(
      {
        error: "Unknown API v1 route: " + path,
        endpoints: [
          "/api/v1/algebras",
          "/api/v1/algebras/:id/download?format=json|c2tnsr|sage|gap|magma|rust",
          "/api/v1/proofs/:family",
          "/api/v1/index.json"
        ]
      },
      404
    );
  } catch (err) {
    return jsonResponse(
      { error: err && err.message ? err.message : "Internal API error" },
      500
    );
  }
}

if (typeof module === "object" && module.exports) {
  module.exports = {
    onRequest,
    filterAndSortAlgebras,
    unpackC2TensorBuffer,
    wrapStandaloneC2Tnsr,
    synthesizeCasExport,
    _resetCacheForTest: function () {
      CACHED_INDEX_MANIFEST = null;
    }
  };
}
