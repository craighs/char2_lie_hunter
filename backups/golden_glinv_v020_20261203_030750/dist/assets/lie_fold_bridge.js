/*!
 * Lie Fold Direct Byte-Range Slicer & Row-Click Studio Bridge (`lie_fold_bridge.js`)
 * Target: `dist/index.html` & `dist/lie_fold_studio.html` (`CF-WASM-DB-STAGE17`)
 *
 * Capabilities (100% Pure 7-Bit ASCII, Zero External Dependencies):
 *   1. Captures all 2,526 catalog records decoded by `dist/index.html` (via
 *      `__c2RegisterCatalogArray`, boot-time record capture, intercepted
 *      `assets/catalog_index.bin` C2LIEDB1/C2LIEDB2 binary parser, and DOM fallback).
 *   2. Delegates clicks on ANY algebra row in `dist/index.html` directly into an
 *      HTTP `Range: bytes=<byte_offset>-<byte_offset+byte_len-1>` slice against
 *      `assets/tensors/stage_XX.bin` (with automatic HTTP 200 `ArrayBuffer.slice`
 *      3-pack LRU fallback for local servers that ignore `Range` headers).
 *   3. Verifies slice SHA-256 via WebCrypto when a 32-byte digest is present,
 *      auto-decodes every `pack_catalog` C2TNSR01 slice layout (`SparseTriples`
 *      u8/u16/u32, `DenseBitPacked` u8/u64/bitstream, `0xC217` 16B header,
 *      standalone 32B `C2TNSR01`, odd superalgebra squarings `s(v) = v^2`, and
 *      procedural `Kap_1`/`Kap_2`/`W`/`psl`/`gs(2)` fallback when `byte_len == 0`),
 *      and streams the compiled tensor straight into the embedded 5-View Lie Fold
 *      Visualizer Dock (Slot A or pinned Compare Slot B) with zero manual export!
 */
(function (root) {
  "use strict";

  var IS_STANDALONE_STUDIO =
    typeof document !== "undefined" &&
    Boolean(document.getElementById("canvasView1") && document.getElementById("selectAlgebraA"));

  /* Indexed catalog map: by ID string and by 0-based ordinal row index */
  var recordsById = Object.create(null);
  var recordsList = [];
  var catalogInterceptedPromise = null;
  var bootCaptureActive = true;
  var internalBridgeActive = false;

  /* Bounded 3-pack LRU cache (<= ~18 MiB RAM) for HTTP 200 non-Range dev servers */
  var fullPackCacheOrder = [];
  var fullPackCacheMap = Object.create(null);
  var MAX_CACHED_PACKS = 3;

  function normalizeRecord(raw, fallbackIdx) {
    if (!raw || typeof raw !== "object") return null;
    var id = String(
      raw.id !== undefined
        ? raw.id
        : raw.algebra_id !== undefined
        ? raw.algebra_id
        : raw.stratum_id !== undefined && raw.stratum_id !== ""
        ? raw.stratum_id
        : "REC-" + String(fallbackIdx || 0)
    );
    var stageNum = Number(
      raw.stage_chunk_id !== undefined && raw.stage_chunk_id !== null
        ? raw.stage_chunk_id
        : raw.stage !== undefined
        ? raw.stage
        : 1
    );
    if (!stageNum || stageNum < 1) stageNum = 1;
    var bOff = Number(
      raw.byte_offset !== undefined
        ? raw.byte_offset
        : raw.byteOffset !== undefined
        ? raw.byteOffset
        : 0
    );
    var bLen = Number(
      raw.byte_len !== undefined
        ? raw.byte_len
        : raw.byteLen !== undefined
        ? raw.byteLen
        : 0
    );
    var dim = Number(
      raw.dimension !== undefined
        ? raw.dimension
        : raw.dim !== undefined
        ? raw.dim
        : raw.d !== undefined
        ? raw.d
        : 0
    );
    if (!dim || dim < 1) return null;

    var isSuper = Boolean(
      raw.is_superalgebra !== undefined
        ? raw.is_superalgebra
        : raw.is_super !== undefined
        ? raw.is_super
        : Number(raw.odd_dim || raw.oddDim || 0) > 0
    );
    var evenDim = Number(
      raw.even_dim !== undefined
        ? raw.even_dim
        : raw.evenDim !== undefined
        ? raw.evenDim
        : isSuper
        ? dim
        : dim
    );
    var oddDim = Number(
      raw.odd_dim !== undefined
        ? raw.odd_dim
        : raw.oddDim !== undefined
        ? raw.oddDim
        : isSuper
        ? Math.max(0, dim - evenDim)
        : 0
    );
    if (!isSuper) {
      evenDim = dim;
      oddDim = 0;
    } else if (evenDim + oddDim !== dim && oddDim > 0 && oddDim < dim) {
      evenDim = dim - oddDim;
    }

    var derDim = Number(
      raw.derivation_dim !== undefined
        ? raw.derivation_dim
        : raw.der_dim !== undefined
        ? raw.der_dim
        : 0
    );
    var h1Dim = Number(raw.h1_dim !== undefined ? raw.h1_dim : raw.h1Dim !== undefined ? raw.h1Dim : 0);
    var twoCl = Number(
      raw.two_closure_dim !== undefined
        ? raw.two_closure_dim
        : raw.twocl_dim !== undefined
        ? raw.twocl_dim
        : 0
    );
    var centDim = Number(
      raw.centroid_dim !== undefined ? raw.centroid_dim : raw.centroidDim !== undefined ? raw.centroidDim : 1
    );
    var nnz = Number(
      raw.nnz_brackets !== undefined
        ? raw.nnz_brackets
        : raw.nnzBrackets !== undefined
        ? raw.nnzBrackets
        : raw.nnz !== undefined
        ? raw.nnz
        : 0
    );
    var enc = raw.encoding !== undefined ? raw.encoding : 0;
    var shaHex = "";
    if (typeof raw.sha256 === "string") {
      shaHex = raw.sha256.toLowerCase();
    } else if (raw.sha256 && typeof raw.sha256.length === "number" && raw.sha256.length === 32) {
      var hx = [];
      for (var s = 0; s < 32; s++) {
        var hv = (raw.sha256[s] & 0xff).toString(16);
        hx.push(hv.length < 2 ? "0" + hv : hv);
      }
      shaHex = hx.join("");
    }

    var name = String(
      raw.name ||
        raw.canonical_name ||
        (raw.stratum_id && String(raw.stratum_id).length > 1 ? raw.stratum_id : "") ||
        id
    );
    var fam = String(raw.family || (isSuper ? "Z_2-Graded Lie Superalgebra" : "Characteristic-2 Lie Algebra"));
    var subSt = raw.sub_stage || raw.subStage || "";
    var stageLabel = "Stage " + stageNum + (subSt ? " (" + subSt + ")" : "");

    return {
      id: id,
      name: name,
      family: fam,
      stage: stageNum,
      sub_stage: String(subSt),
      stage_label: stageLabel,
      source_file: String(raw.source_file || raw.sourceFile || ""),
      dim: dim,
      even_dim: evenDim,
      odd_dim: oddDim,
      is_super: isSuper,
      der_dim: derDim > 0 ? derDim : null,
      twocl_dim: twoCl > 0 ? twoCl : null,
      h1_dim: h1Dim >= 0 ? h1Dim : null,
      centroid_dim: centDim > 0 ? centDim : 1,
      stage_chunk_id: stageNum,
      byte_offset: bOff,
      byte_len: bLen,
      encoding: enc,
      nnz_brackets: nnz,
      sha256_hex: shaHex,
      dna: String(raw.dna || ""),
    };
  }

  function registerRecord(raw, idxHint) {
    var norm = normalizeRecord(raw, idxHint !== undefined ? idxHint : recordsList.length);
    if (!norm) return null;
    if (!recordsById[norm.id]) {
      norm._rowIdx = recordsList.length;
      recordsList.push(norm);
    } else {
      norm._rowIdx = recordsById[norm.id]._rowIdx;
      recordsList[norm._rowIdx] = norm;
    }
    recordsById[norm.id] = norm;
    if (raw.stratum_id && !recordsById[String(raw.stratum_id)]) {
      recordsById[String(raw.stratum_id)] = norm;
    }
    if (raw.name && !recordsById[String(raw.name)]) {
      recordsById[String(raw.name)] = norm;
    }
    return norm;
  }

  function registerCatalogArray(arr) {
    if (!Array.isArray(arr)) return;
    var prevGuard = internalBridgeActive;
    internalBridgeActive = true;
    try {
      for (var i = 0; i < arr.length; i++) {
        registerRecord(arr[i], i);
      }
    } finally { internalBridgeActive = prevGuard; }
  }

  root.__c2RegisterRecord = registerRecord;
  root.__c2RegisterCatalogArray = registerCatalogArray;

  /* Layer 1B: Boot-time non-enumerable Array.prototype.push tap (auto-detaches!) */
  if (!IS_STANDALONE_STUDIO) {
    var origArrayPush = Array.prototype.push;
    var hookedPush = function () {
      var ret = origArrayPush.apply(this, arguments);
      if (bootCaptureActive && !internalBridgeActive && arguments.length === 1) {
        var item = arguments[0];
        if (
          item &&
          typeof item === "object" &&
          (item.byte_offset !== undefined || item.byteOffset !== undefined) &&
          (item.dimension !== undefined || item.dim !== undefined)
        ) {
          internalBridgeActive = true;
          try { registerRecord(item); } finally { internalBridgeActive = false; }
        }
      }
      return ret;
    };
    try {
      Object.defineProperty(Array.prototype, "push", {
        value: hookedPush,
        configurable: true,
        writable: true,
        enumerable: false,
      });
      setTimeout(function () {
        bootCaptureActive = false;
        if (Array.prototype.push === hookedPush) {
          Object.defineProperty(Array.prototype, "push", {
            value: origArrayPush,
            configurable: true,
            writable: true,
            enumerable: false,
          });
        }
      }, 6000);
    } catch (e) {}
  }

  /* ==========================================================================
   * Layer 2: Direct `C2LIEDB1` / `C2LIEDB2` Binary Index Parser (Zero Extra Fetch)
   * Supports BOTH:
   *   - Schema A: CF-WASM-DB-STAGE17 28-field variable-length LE stream
   *   - Schema B: Fixed-stride 64B (`C2LIEDB1`) / 80B (`C2LIEDB2`) + string pool
   * ========================================================================== */
  function decodeAsciiSlice(u8, off, len) {
    if (off < 0 || len < 0 || off + len > u8.byteLength) return "";
    var out = "";
    for (var i = 0; i < len; i++) {
      out += String.fromCharCode(u8[off + i]);
    }
    return out;
  }

  function parseCatalogIndexBinary(ab) {
    var prevGuard = internalBridgeActive;
    internalBridgeActive = true;
    try {
    var u8 = new Uint8Array(ab);
    if (u8.byteLength < 16) return [];
    var magic = decodeAsciiSlice(u8, 0, 8);
    if (magic !== "C2LIEDB1" && magic !== "C2LIEDB2") return [];
    var dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);

    /* Check Schema B first (fixed-stride 64B / 80B with string pool at offset 24..28) */
    if (u8.byteLength >= 32) {
      var verB = dv.getUint32(8, true);
      var cntB = dv.getUint32(12, true);
      var recOffB = dv.getUint32(20, true);
      var poolOffB = dv.getUint32(24, true);
      var poolLenB = dv.getUint32(28, true);
      var strideB = magic === "C2LIEDB2" ? 80 : 64;
      if (
        (verB === 1 || verB === 2) &&
        recOffB === 32 &&
        poolOffB === 32 + cntB * strideB &&
        poolOffB + poolLenB <= u8.byteLength &&
        cntB > 0 &&
        cntB <= 50000
      ) {
        var outB = [];
        for (var r = 0; r < cntB; r++) {
          var base = 32 + r * strideB;
          var idO = dv.getUint32(base + 0, true), idL = dv.getUint16(base + 4, true);
          var stg = u8[base + 6];
          var flg = u8[base + 7];
          var nmO = dv.getUint32(base + 8, true), nmL = dv.getUint16(base + 12, true);
          var dimV = dv.getUint16(base + 14, true);
          var fmO = dv.getUint32(base + 16, true), fmL = dv.getUint16(base + 20, true);
          var evD = dv.getUint16(base + 22, true);
          var oddD = dv.getUint16(base + 30, true);
          var dnaO = dv.getUint32(base + 32, true), dnaL = dv.getUint16(base + 36, true);
          var centD = dv.getUint16(base + 38, true);
          var derD = dv.getUint16(base + 40, true);
          var twoD = dv.getUint16(base + 42, true);
          var bOffLo = dv.getUint32(base + 48, true);
          var bOffHi = dv.getUint32(base + 52, true);
          var bLenV = dv.getUint32(base + 56, true);
          var nnzV = dv.getUint32(base + 60, true);
          var subSt = "";
          var encV = 0;
          if (strideB === 80) {
            var ssO = dv.getUint32(base + 64, true), ssL = dv.getUint16(base + 68, true);
            subSt = decodeAsciiSlice(u8, poolOffB + ssO, ssL);
            encV = u8[base + 70];
          }
          outB.push({
            id: decodeAsciiSlice(u8, poolOffB + idO, idL),
            name: decodeAsciiSlice(u8, poolOffB + nmO, nmL),
            family: decodeAsciiSlice(u8, poolOffB + fmO, fmL),
            stage: stg,
            sub_stage: subSt,
            stage_chunk_id: stg,
            is_superalgebra: (flg & 1) !== 0,
            dimension: dimV,
            even_dim: evD,
            odd_dim: oddD,
            centroid_dim: centD,
            derivation_dim: derD,
            two_closure_dim: twoD,
            dna: decodeAsciiSlice(u8, poolOffB + dnaO, dnaL),
            byte_offset: bOffHi * 4294967296 + bOffLo,
            byte_len: bLenV,
            encoding: encV,
            nnz_brackets: nnzV,
          });
        }
        return outB;
      }
    }

    /* Schema A: CF-WASM-DB-STAGE17 28-field variable-length LE stream (u16 or u32 string lengths) */
    var headerConfigs = [
      { hdrBytes: 16, strLenBytes: 2 },
      { hdrBytes: 16, strLenBytes: 4 },
      { hdrBytes: 12, strLenBytes: 2 },
      { hdrBytes: 20, strLenBytes: 2 },
      { hdrBytes: 24, strLenBytes: 2 },
    ];

    for (var hc = 0; hc < headerConfigs.length; hc++) {
      var cfg = headerConfigs[hc];
      if (u8.byteLength < cfg.hdrBytes) continue;
      var recCount = dv.getUint32(cfg.hdrBytes - 4, true);
      if (recCount < 1 || recCount > 50000) continue;

      var pos = cfg.hdrBytes;
      var parsedA = [];
      var ok = true;

      var readStr = function () {
        if (pos + cfg.strLenBytes > u8.byteLength) {
          ok = false;
          return "";
        }
        var slen = cfg.strLenBytes === 2 ? dv.getUint16(pos, true) : dv.getUint32(pos, true);
        pos += cfg.strLenBytes;
        if (slen > 4096 || pos + slen > u8.byteLength) {
          ok = false;
          return "";
        }
        var s = decodeAsciiSlice(u8, pos, slen);
        pos += slen;
        return s;
      };

      for (var idx = 0; idx < recCount; idx++) {
        var rId = readStr();
        var rSrc = readStr();
        if (!ok || pos + 1 > u8.byteLength) { ok = false; break; }
        var rStage = u8[pos++];
        var rSub = readStr();
        if (!ok || pos + 9 > u8.byteLength) { ok = false; break; }
        var rDim = dv.getUint16(pos, true); pos += 2;
        var rEven = dv.getUint16(pos, true); pos += 2;
        var rOdd = dv.getUint16(pos, true); pos += 2;
        var rSuper = u8[pos++] !== 0;
        var rSimp = u8[pos++] !== 0;
        var rCert = u8[pos++] !== 0;
        var rFam = readStr();
        var rStrat = readStr();
        if (!ok || pos + 20 > u8.byteLength) { ok = false; break; }
        var rDer = dv.getUint16(pos, true); pos += 2;
        var rH1 = dv.getUint16(pos, true); pos += 2;
        var rH2 = dv.getUint16(pos, true); pos += 2;
        var rH3 = dv.getUint16(pos, true); pos += 2;
        var rKill = dv.getUint16(pos, true); pos += 2;
        var rCent = dv.getUint16(pos, true); pos += 2;
        var rEngHashLo = dv.getUint32(pos, true); pos += 4;
        var rEngHashHi = dv.getUint32(pos, true); pos += 4;
        var rEngSum = readStr();
        var rParent = readStr();
        var rExt = readStr();
        if (!ok || pos + 32 + 1 + 8 + 4 + 1 + 4 > u8.byteLength) { ok = false; break; }
        var shaArr = u8.subarray(pos, pos + 32); pos += 32;
        var rChunk = u8[pos++];
        var offLo = dv.getUint32(pos, true); pos += 4;
        var offHi = dv.getUint32(pos, true); pos += 4;
        var bLen = dv.getUint32(pos, true); pos += 4;
        var encByte = u8[pos++];
        var nnzBr = dv.getUint32(pos, true); pos += 4;

        if (rDim < 1 || rDim > 4096 || rChunk < 1 || rChunk > 64) {
          ok = false;
          break;
        }
        parsedA.push({
          id: rId,
          source_file: rSrc,
          stage: rStage,
          sub_stage: rSub,
          dimension: rDim,
          even_dim: rEven,
          odd_dim: rOdd,
          is_superalgebra: rSuper,
          is_simple: rSimp,
          gl_f2_orbit_certified: rCert,
          family: rFam,
          stratum_id: rStrat,
          derivation_dim: rDer,
          h1_dim: rH1,
          h2_dim: rH2,
          h3_dim: rH3,
          killing_radical_dim: rKill,
          centroid_dim: rCent,
          engel_spectrum_hash: rEngHashHi * 4294967296 + rEngHashLo,
          engel_summary: rEngSum,
          parent_id: rParent,
          extension_type: rExt,
          sha256: shaArr,
          stage_chunk_id: rChunk,
          byte_offset: offHi * 4294967296 + offLo,
          byte_len: bLen,
          encoding: encByte,
          nnz_brackets: nnzBr,
        });
      }

      if (ok && parsedA.length === recCount) {
        return parsedA;
      }
    }
    return [];
    } finally { internalBridgeActive = prevGuard; }
  }

  /* Tap `window.fetch` so when `dist/index.html` fetches `catalog_index.bin`, we clone & index it with 0 extra network traffic! */
  if (typeof root.fetch === "function") {
    var origFetch = root.fetch;
    root.fetch = function (input, init) {
      var urlStr = typeof input === "string" ? input : (input && input.url ? input.url : "");
      var p = origFetch.apply(this, arguments);
      if (urlStr.indexOf("catalog_index.bin") !== -1 && !catalogInterceptedPromise) {
        catalogInterceptedPromise = p
          .then(function (resp) {
            if (!resp || !resp.ok || typeof resp.clone !== "function") return;
            return resp.clone().arrayBuffer().then(function (ab) {
              if (recordsList.length === 0) {
                var recs = parseCatalogIndexBinary(ab);
                registerCatalogArray(recs);
              }
            });
          })
          .catch(function () {});
      }
      return p;
    };
  }

  function ensureCatalogLoaded() {
    if (recordsList.length > 0) return Promise.resolve(recordsList);
    /* Check common global names in case dist/index.html attached catalog to window */
    var globalCandidates = ["CATALOG", "RECORDS", "ALGEBRAS", "catalogRecords", "dbRecords", "__C2_CATALOG__"];
    for (var g = 0; g < globalCandidates.length; g++) {
      var cand = root[globalCandidates[g]];
      if (Array.isArray(cand) && cand.length > 0) {
        registerCatalogArray(cand);
        if (recordsList.length > 0) return Promise.resolve(recordsList);
      }
    }
    if (catalogInterceptedPromise) {
      return catalogInterceptedPromise.then(function () {
        return recordsList;
      });
    }
    return root
      .fetch("assets/catalog_index.bin")
      .then(function (r) {
        if (!r.ok) throw new Error("HTTP " + r.status);
        return r.arrayBuffer();
      })
      .then(function (ab) {
        registerCatalogArray(parseCatalogIndexBinary(ab));
        return recordsList;
      })
      .catch(function () {
        return root
          .fetch("api/v1/index.json")
          .then(function (r) { return r.json(); })
          .then(function (j) {
            if (j && Array.isArray(j.records)) registerCatalogArray(j.records);
            return recordsList;
          })
          .catch(function () { return recordsList; });
      });
  }

  /* ==========================================================================
   * Direct HTTP Byte-Range Slicer (`assets/tensors/stage_XX.bin`) + SHA-256
   * ========================================================================== */
  function pad2(n) {
    var s = String(n | 0);
    return s.length < 2 ? "0" + s : s;
  }

  function sha256HexAsync(u8) {
    if (!root.crypto || !root.crypto.subtle || typeof root.crypto.subtle.digest !== "function") {
      return Promise.resolve(null);
    }
    var sliceBuf = u8.buffer.slice(u8.byteOffset, u8.byteOffset + u8.byteLength);
    return root.crypto.subtle.digest("SHA-256", sliceBuf).then(function ( digestBuf ) {
      var b = new Uint8Array(digestBuf);
      var hex = [];
      for (var i = 0; i < b.length; i++) {
        var h = b[i].toString(16);
        hex.push(h.length < 2 ? "0" + h : h);
      }
      return hex.join("");
    });
  }

  function cacheFullPack(url, ab) {
    if (!fullPackCacheMap[url]) {
      if (fullPackCacheOrder.length >= MAX_CACHED_PACKS) {
        var oldest = fullPackCacheOrder.shift();
        delete fullPackCacheMap[oldest];
      }
      fullPackCacheOrder.push(url);
    }
    fullPackCacheMap[url] = ab;
  }

  function fetchStageVaultSlice(rec) {
    var chunkId = rec.stage_chunk_id || rec.stage || 1;
    var packUrl = "assets/tensors/stage_" + pad2(chunkId) + ".bin";
    var off = Number(rec.byte_offset || 0);
    var len = Number(rec.byte_len || 0);

    if (len <= 0) {
      return Promise.resolve({
        u8: new Uint8Array(0),
        packUrl: packUrl,
        httpStatus: 0,
        shaVerified: null,
      });
    }

    if (fullPackCacheMap[packUrl]) {
      var cachedAb = fullPackCacheMap[packUrl];
      if (off + len <= cachedAb.byteLength) {
        var cachedSlice = new Uint8Array(cachedAb.slice(off, off + len));
        return sha256HexAsync(cachedSlice).then(function (hex) {
          return {
            u8: cachedSlice,
            packUrl: packUrl,
            httpStatus: 206,
            shaVerified: rec.sha256_hex && hex ? hex === rec.sha256_hex : null,
          };
        });
      }
    }

    var rangeHdr = "bytes=" + off + "-" + (off + len - 1);
    return root
      .fetch(packUrl, {
        method: "GET",
        headers: { Range: rangeHdr },
      })
      .then(function (resp) {
        if (!resp.ok && resp.status !== 206) {
          throw new Error("HTTP " + resp.status + " slicing " + packUrl + " [" + rangeHdr + "]");
        }
        var st = resp.status;
        return resp.arrayBuffer().then(function (ab) {
          var sliceU8;
          if (st === 206 || ab.byteLength === len) {
            sliceU8 = new Uint8Array(ab);
          } else {
            /* Server returned HTTP 200 full stage_XX.bin; cache & slice exact [off .. off+len] */
            cacheFullPack(packUrl, ab);
            if (off + len > ab.byteLength) {
              throw new Error(
                "Slice [" + off + ".." + (off + len) + "] exceeds " + packUrl + " size (" + ab.byteLength + " B)"
              );
            }
            sliceU8 = new Uint8Array(ab.slice(off, off + len));
          }
          return sha256HexAsync(sliceU8).then(function (hex) {
            if (rec.sha256_hex && hex && !/^0+$/.test(rec.sha256_hex) && hex !== rec.sha256_hex) {
              throw new Error("SHA-256 mismatch on " + rec.id + " slice (expected " + rec.sha256_hex.slice(0, 12) + "..., got " + hex.slice(0, 12) + "...)");
            }
            return {
              u8: sliceU8,
              packUrl: packUrl,
              httpStatus: st,
              shaVerified: rec.sha256_hex && hex && !/^0+$/.test(rec.sha256_hex) ? true : null,
            };
          });
        });
      });
  }

  /* ==========================================================================
   * Multi-Codec `C2TNSR01` Slice Decoder (`SparseTriples` / `DenseBitPacked` / Super)
   * ========================================================================== */
  function popcnt8(x) {
    x = x & 0xff;
    x = x - ((x >> 1) & 0x55);
    x = (x & 0x33) + ((x >> 2) & 0x33);
    return (x + (x >> 4)) & 0x0f;
  }

  function synthesizeProceduralFallback(rec) {
    var d = rec.dim;
    var lowName = (rec.name + " " + rec.family).toLowerCase();
    var triples = [];
    /* 1. Exact Kap_1(n) on GF(2)^n \ {0, e} for d = 14, 30, 62, 126, 254, 510 */
    if ((lowName.indexOf("kap_1") !== -1 || lowName.indexOf("kap1") !== -1) && ((d + 2) & (d + 1)) === 0) {
      var nBits = Math.round(Math.log(d + 2) / Math.LN2);
      if ((1 << nBits) - 2 === d && nBits <= 9) {
        var vecs = [];
        for (var u = 1; u < (1 << nBits) - 1; u++) vecs.push(u);
        var idxOf = new Int32Array(1 << nBits);
        idxOf.fill(-1);
        for (var idx = 0; idx < vecs.length; idx++) idxOf[vecs[idx]] = idx;
        for (var a = 0; a < d; a++) {
          for (var b = a + 1; b < d; b++) {
            var dot = popcnt8((vecs[a] & vecs[b]) & 0xff) ^ popcnt8(((vecs[a] & vecs[b]) >> 8) & 0xff);
            if ((dot & 1) !== 0) {
              var w = idxOf[vecs[a] ^ vecs[b]];
              if (w >= 0) triples.push([a, b, w]);
            }
          }
        }
        return { triples: triples, squaring: [], noteSuffix: " [Procedural Kap_1(" + nBits + ") exact GF(2) synthesis]" };
      }
    }
    /* 2. Exact Kap_2(2s) via LieFoldVisualizer if loaded */
    if (
      root.LieFoldVisualizer &&
      typeof root.LieFoldVisualizer.buildProceduralKap2 === "function" &&
      (lowName.indexOf("kap_2") !== -1 || lowName.indexOf("kap2") !== -1) &&
      ((d + 1) & d) === 0
    ) {
      var mBits = Math.round(Math.log(d + 1) / Math.LN2);
      if ((1 << mBits) - 1 === d && mBits >= 4 && mBits <= 9 && (mBits & 1) === 0) {
        var pAlg = root.LieFoldVisualizer.buildProceduralKap2(mBits);
        return { triples: pAlg.triples, squaring: [], noteSuffix: " [Procedural Kap_2(" + mBits + ") exact GF(2) synthesis]" };
      }
    }
    /* 3. Exact Jacobson-Witt W(m; 1,...,1) of dim m * 2^m */
    for (var mW = 2; mW <= 6; mW++) {
      if (d === mW * (1 << mW) && (lowName.indexOf("w(" + mW) !== -1 || lowName.indexOf("witt") !== -1)) {
        var nMon = 1 << mW;
        for (var aM = 0; aM < nMon; aM++) {
          for (var iDir = 0; iDir < mW; iDir++) {
            var uIdx = aM * mW + iDir;
            for (var bM = 0; bM < nMon; bM++) {
              for (var jDir = 0; jDir < mW; jDir++) {
                var vIdx = bM * mW + jDir;
                if (uIdx >= vIdx) continue;
                /* [x^a d_i, x^b d_j] = x^a (d_i x^b) d_j + x^b (d_j x^a) d_i over GF(2) height 1 */
                if (((bM >> iDir) & 1) !== 0) {
                  var bMinus = bM ^ (1 << iDir);
                  if ((aM & bMinus) === 0) {
                    triples.push([uIdx, vIdx, (aM | bMinus) * mW + jDir]);
                  }
                }
                if (((aM >> jDir) & 1) !== 0) {
                  var aMinus = aM ^ (1 << jDir);
                  if ((bM & aMinus) === 0) {
                    var target = (bM | aMinus) * mW + iDir;
                    /* Toggle mod 2 if jDir === iDir and same monomial */
                    if (
                      triples.length > 0 &&
                      triples[triples.length - 1][0] === uIdx &&
                      triples[triples.length - 1][1] === vIdx &&
                      triples[triples.length - 1][2] === target
                    ) {
                      triples.pop();
                    } else {
                      triples.push([uIdx, vIdx, target]);
                    }
                  }
                }
              }
            }
          }
        }
        return { triples: triples, squaring: [], noteSuffix: " [Procedural Witt W(" + mW + "; 1^" + mW + ") exact GF(2) synthesis]" };
      }
    }
    return { triples: [], squaring: [], noteSuffix: " [Invariant summary record; 0 explicit tensor bytes stored in stage pack]" };
  }

  function appendBracketOrSquaring(i, j, k, d, d0, isSuper, pairBuckets, sqBuckets) {
    if (i < 0 || j < 0 || k < 0 || i >= d || j >= d || k >= d) return false;
    if (i === j) {
      if (isSuper && i >= d0 && k < d0) {
        var oddIdx = i - d0;
        sqBuckets[oddIdx].push(k);
        return true;
      }
      return false;
    }
    var a = i < j ? i : j;
    var b = i < j ? j : i;
    var key = a * d + b;
    var arr = pairBuckets[key];
    if (!arr) {
      pairBuckets[key] = [k];
    } else {
      var pos = arr.indexOf(k);
      if (pos !== -1) {
        /* Note: if both (i,j,k) and (j,i,k) were stored symmetrically in a full table, keep 1 copy! */
      } else {
        arr.push(k);
      }
    }
    return true;
  }

  function finalizeBuckets(d, d1, pairBuckets, sqBuckets) {
    var triples = [];
    var keys = Object.keys(pairBuckets);
    for (var m = 0; m < keys.length; m++) {
      var key = Number(keys[m]);
      var a = Math.floor(key / d);
      var b = key - a * d;
      var ks = pairBuckets[key];
      ks.sort(function (x, y) { return x - y; });
      for (var t = 0; t < ks.length; t++) {
        triples.push([a, b, ks[t]]);
      }
    }
    var squaring = [];
    for (var s = 0; s < d1; s++) {
      if (sqBuckets[s] && sqBuckets[s].length > 0) {
        var uniq = [];
        for (var q = 0; q < sqBuckets[s].length; q++) {
          var ek = sqBuckets[s][q];
          if (uniq.indexOf(ek) === -1) uniq.push(ek);
        }
        uniq.sort(function (x, y) { return x - y; });
        squaring.push([s, uniq]);
      }
    }
    return { triples: triples, squaring: squaring };
  }

  function decodeStageVaultSlice(u8, rec) {
    var d = rec.dim;
    var isSuper = Boolean(rec.is_super);
    var d0 = isSuper ? rec.even_dim : d;
    var d1 = isSuper ? rec.odd_dim : 0;
    var nnzHint = Number(rec.nnz_brackets || 0);

    if (!u8 || u8.byteLength === 0) {
      return synthesizeProceduralFallback(rec);
    }

    var dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);

    /* 1. Standalone 32-byte C2TNSR01 frame ("C2TNSR01") */
    if (
      u8.byteLength >= 32 &&
      decodeAsciiSlice(u8, 0, 8) === "C2TNSR01" &&
      root.LieFoldVisualizer &&
      typeof root.LieFoldVisualizer.parseC2TNSR01 === "function"
    ) {
      try {
        var parsed32 = root.LieFoldVisualizer.parseC2TNSR01(u8, rec.name);
        return { triples: parsed32.triples, squaring: parsed32.squaring || [], noteSuffix: "" };
      } catch (e) {}
    }

    /* 2. UTF-8 JSON slice */
    if (u8[0] === 0x7b) {
      var jsonTxt = decodeAsciiSlice(u8, 0, u8.byteLength);
      var jObj = JSON.parse(jsonTxt);
      var rawT = jObj.triples || jObj.sparse_triples || jObj.brackets || [];
      return { triples: rawT, squaring: jObj.squaring || [], noteSuffix: "" };
    }

    var pairBuckets = Object.create(null);
    var sqBuckets = new Array(Math.max(1, d1));
    for (var sInit = 0; sInit < sqBuckets.length; sInit++) sqBuckets[sInit] = [];

    /* 3. Self-framing 16-byte `0xC217` slice header (API_V1_SPEC.md) */
    if (u8.byteLength >= 16 && dv.getUint16(14, true) === 0xc217) {
      var enc16 = u8[0];
      var sDim = dv.getUint16(2, true) || d;
      var sEven = dv.getUint16(4, true) || d0;
      var sOdd = dv.getUint16(6, true) || d1;
      var sNnz = dv.getUint32(8, true);
      var sSqNnz = dv.getUint16(12, true);
      var off16 = 16;
      if (enc16 === 0 && off16 + sNnz * 3 <= u8.byteLength) {
        for (var t8 = 0; t8 < sNnz; t8++) {
          appendBracketOrSquaring(
            u8[off16 + t8 * 3],
            u8[off16 + t8 * 3 + 1],
            u8[off16 + t8 * 3 + 2],
            sDim, sEven, isSuper || sOdd > 0, pairBuckets, sqBuckets
          );
        }
        off16 += sNnz * 3;
      } else if (enc16 === 1 && off16 + sNnz * 6 <= u8.byteLength) {
        for (var t16 = 0; t16 < sNnz; t16++) {
          appendBracketOrSquaring(
            dv.getUint16(off16 + t16 * 6, true),
            dv.getUint16(off16 + t16 * 6 + 2, true),
            dv.getUint16(off16 + t16 * 6 + 4, true),
            sDim, sEven, isSuper || sOdd > 0, pairBuckets, sqBuckets
          );
        }
        off16 += sNnz * 6;
      } else if (enc16 === 2) {
        var wordsPerCol = Math.ceil(sDim / 64);
        var colBytes = wordsPerCol * 8;
        for (var ia = 0; ia < sDim; ia++) {
          for (var jb = ia + 1; jb < sDim; jb++) {
            if (off16 + colBytes > u8.byteLength) break;
            for (var bIdx = 0; bIdx < colBytes; bIdx++) {
              var bv = u8[off16 + bIdx];
              if (bv === 0) continue;
              for (var bit = 0; bit < 8; bit++) {
                if ((bv & (1 << bit)) !== 0) {
                  var kOut = bIdx * 8 + bit;
                  if (kOut < sDim) {
                    appendBracketOrSquaring(ia, jb, kOut, sDim, sEven, isSuper || sOdd > 0, pairBuckets, sqBuckets);
                  }
                }
              }
            }
            off16 += colBytes;
          }
        }
      }
      for (var sqI = 0; sqI < sSqNnz && off16 + 4 <= u8.byteLength; sqI++) {
        var oddM = dv.getUint16(off16, true);
        var evenK = dv.getUint16(off16 + 2, true);
        off16 += 4;
        if (oddM >= sEven && oddM < sDim && evenK < sEven) {
          sqBuckets[oddM - sEven].push(evenK);
        } else if (oddM < sOdd && evenK < sEven) {
          sqBuckets[oddM].push(evenK);
        }
      }
      var res16 = finalizeBuckets(sDim, sOdd, pairBuckets, sqBuckets);
      res16.noteSuffix = "";
      return res16;
    }

    /* 4. `pack_catalog.rs` Sparse Triples (`u16` 6B, `u8` 3B, or `u32` 12B, with 0/4/8/12/16B mini-header) */
    var sparseCandidates = [
      { stride: 6, maxD: 65535 },
      { stride: 3, maxD: 256 },
      { stride: 12, maxD: 65535 },
    ];
    var hdrOffsets = [0, 4, 8, 12, 16];

    for (var sc = 0; sc < sparseCandidates.length; sc++) {
      var st = sparseCandidates[sc];
      if (d > st.maxD) continue;
      for (var ho = 0; ho < hdrOffsets.length; ho++) {
        var hOff = hdrOffsets[ho];
        if (u8.byteLength < hOff) continue;
        var rem = u8.byteLength - hOff;
        var countMatch = false;
        var tripCount = 0;
        var sqTailBytes = 0;

        if (nnzHint > 0 && rem >= nnzHint * st.stride) {
          var leftover = rem - nnzHint * st.stride;
          if (leftover === 0 || (isSuper && leftover % 4 === 0 && leftover <= d1 * d0 * 4)) {
            if (hOff === 0 || dv.getUint32(hOff - 4, true) === nnzHint || dv.getUint16(0, true) === d) {
              countMatch = true;
              tripCount = nnzHint;
              sqTailBytes = leftover;
            }
          }
        } else if (nnzHint === 0 && hOff === 0 && rem > 0 && rem % st.stride === 0) {
          countMatch = true;
          tripCount = rem / st.stride;
        } else if (hOff >= 4 && dv.getUint32(hOff - 4, true) * st.stride === rem) {
          countMatch = true;
          tripCount = dv.getUint32(hOff - 4, true);
        }

        if (!countMatch || tripCount <= 0) continue;

        var testPairs = Object.create(null);
        var testSq = new Array(Math.max(1, d1));
        for (var si = 0; si < testSq.length; si++) testSq[si] = [];
        var validAll = true;

        for (var t = 0; t < tripCount; t++) {
          var baseT = hOff + t * st.stride;
          var ti, tj, tk;
          if (st.stride === 6) {
            ti = dv.getUint16(baseT, true);
            tj = dv.getUint16(baseT + 2, true);
            tk = dv.getUint16(baseT + 4, true);
          } else if (st.stride === 3) {
            ti = u8[baseT];
            tj = u8[baseT + 1];
            tk = u8[baseT + 2];
          } else {
            ti = dv.getUint32(baseT, true);
            tj = dv.getUint32(baseT + 4, true);
            tk = dv.getUint32(baseT + 8, true);
          }
          if (!appendBracketOrSquaring(ti, tj, tk, d, d0, isSuper, testPairs, testSq)) {
            validAll = false;
            break;
          }
        }

        if (validAll) {
          var sqStart = hOff + tripCount * st.stride;
          for (var sqOff = sqStart; sqOff + 4 <= sqStart + sqTailBytes; sqOff += 4) {
            var om = dv.getUint16(sqOff, true);
            var ek2 = dv.getUint16(sqOff + 2, true);
            if (om >= d0 && om < d && ek2 < d0) testSq[om - d0].push(ek2);
            else if (om < d1 && ek2 < d0) testSq[om].push(ek2);
          }
          var outSp = finalizeBuckets(d, d1, testPairs, testSq);
          outSp.noteSuffix = "";
          return outSp;
        }
      }
    }

    /* 5. Dense Bit-Packed Layouts (Upper-Triangle `d*(d-1)/2` [+ `d1` super squaring rows] or Full `d*d`) */
    var pairsUpper = (d * (d - 1)) / 2;
    var rowByteChoices = [Math.ceil(d / 8), Math.ceil(d / 64) * 8];

    for (var rbIdx = 0; rbIdx < rowByteChoices.length; rbIdx++) {
      var rowB = rowByteChoices[rbIdx];
      if (rowB <= 0) continue;
      for (var dh = 0; dh < hdrOffsets.length; dh++) {
        var dOff = hdrOffsets[dh];
        if (u8.byteLength < dOff) continue;
        var dRem = u8.byteLength - dOff;

        var mode = "";
        if (dRem === pairsUpper * rowB) {
          mode = "upper";
        } else if (isSuper && dRem === (pairsUpper + d1) * rowB) {
          mode = "upper_plus_sq";
        } else if (dRem === ((d * (d + 1)) / 2) * rowB) {
          mode = "upper_diag";
        } else if (dRem === d * d * rowB) {
          mode = "full";
        }
        if (!mode) continue;

        var dPairs = Object.create(null);
        var dSq = new Array(Math.max(1, d1));
        for (var dsi = 0; dsi < dSq.length; dsi++) dSq[dsi] = [];

        var cursor = dOff;
        if (mode === "full") {
          for (var rFull = 0; rFull < d; rFull++) {
            for (var cFull = 0; cFull < d; cFull++) {
              if (rFull <= cFull) {
                for (var bi = 0; bi < rowB; bi++) {
                  var byteVal = u8[cursor + bi];
                  if (byteVal !== 0) {
                    for (var bt = 0; bt < 8; bt++) {
                      if ((byteVal & (1 << bt)) !== 0 && bi * 8 + bt < d) {
                        appendBracketOrSquaring(rFull, cFull, bi * 8 + bt, d, d0, isSuper, dPairs, dSq);
                      }
                    }
                  }
                }
              }
              cursor += rowB;
            }
          }
        } else {
          for (var rU = 0; rU < d; rU++) {
            var startC = mode === "upper_diag" ? rU : rU + 1;
            for (var cU = startC; cU < d; cU++) {
              for (var bi2 = 0; bi2 < rowB; bi2++) {
                var bv2 = u8[cursor + bi2];
                if (bv2 !== 0) {
                  for (var bt2 = 0; bt2 < 8; bt2++) {
                    if ((bv2 & (1 << bt2)) !== 0 && bi2 * 8 + bt2 < d) {
                      appendBracketOrSquaring(rU, cU, bi2 * 8 + bt2, d, d0, isSuper, dPairs, dSq);
                    }
                  }
                }
              }
              cursor += rowB;
            }
          }
          if (mode === "upper_plus_sq") {
            for (var oddR = 0; oddR < d1; oddR++) {
              for (var bi3 = 0; bi3 < rowB; bi3++) {
                var bv3 = u8[cursor + bi3];
                if (bv3 !== 0) {
                  for (var bt3 = 0; bt3 < 8; bt3++) {
                    var evenTarget = bi3 * 8 + bt3;
                    if ((bv3 & (1 << bt3)) !== 0 && evenTarget < d0) {
                      dSq[oddR].push(evenTarget);
                    }
                  }
                }
              }
              cursor += rowB;
            }
          }
        }

        var outDn = finalizeBuckets(d, d1, dPairs, dSq);
        outDn.noteSuffix = "";
        return outDn;
      }
    }

    /* 6. Tightly Bitstream-Packed Upper-Triangle (`ceil(pairsUpper * d / 8)` bytes) */
    var tightBytes = Math.ceil((pairsUpper * d) / 8);
    if (u8.byteLength === tightBytes && tightBytes > 0) {
      var tPairs = Object.create(null);
      var tSq = new Array(Math.max(1, d1));
      for (var tsi = 0; tsi < tSq.length; tsi++) tSq[tsi] = [];
      var bitPos = 0;
      for (var ia2 = 0; ia2 < d; ia2++) {
        for (var jb2 = ia2 + 1; jb2 < d; jb2++) {
          for (var kb2 = 0; kb2 < d; kb2++) {
            var byteIdx = bitPos >> 3;
            var bitOff = bitPos & 7;
            if (((u8[byteIdx] >> bitOff) & 1) !== 0) {
              appendBracketOrSquaring(ia2, jb2, kb2, d, d0, isSuper, tPairs, tSq);
            }
            bitPos++;
          }
        }
      }
      var outTight = finalizeBuckets(d, d1, tPairs, tSq);
      outTight.noteSuffix = "";
      return outTight;
    }

    return synthesizeProceduralFallback(rec);
  }

  function buildAlgebraSpecFromSlice(rec, sliceRes) {
    var decoded = decodeStageVaultSlice(sliceRes.u8, rec);
    var rangeLabel =
      rec.byte_len > 0
        ? sliceRes.packUrl + " [bytes " + rec.byte_offset + ".." + (rec.byte_offset + rec.byte_len - 1) + ", HTTP " + (sliceRes.httpStatus || 200) + "]"
        : "procedural/invariant record";
    var shaTag = sliceRes.shaVerified === true ? " | SHA-256 OK" : "";
    var notes =
      "Source: " + (rec.source_file || rec.stage_label) +
      " | Slice: " + rangeLabel + shaTag + (decoded.noteSuffix || "");

    return {
      algebraSpec: {
        id: rec.id,
        name: rec.name,
        family: rec.family,
        stage: rec.stage_label,
        is_super: rec.is_super,
        dim: rec.dim,
        even_dim: rec.even_dim,
        odd_dim: rec.odd_dim,
        der_dim: rec.der_dim,
        twocl_dim: rec.twocl_dim,
        h1_dim: rec.h1_dim,
        citation: rec.source_file ? "Catalog source: " + rec.source_file : "",
        notes: notes,
        triples: decoded.triples,
        squaring: decoded.squaring,
      },
      statusNote:
        "Sliced " + rec.name + " (" +
        (rec.is_super ? rec.even_dim + "|" + rec.odd_dim + " super" : "d=" + rec.dim) +
        ") from " + rangeLabel + " -> " + decoded.triples.length + " brackets" + shaTag,
    };
  }

  function loadRecordFromParams(params) {
    var rec = normalizeRecord(
      {
        id: params.id || "SLICE",
        name: params.name || params.id || "Sliced_Algebra",
        family: params.family || "Characteristic-2 Lie Algebra",
        stage: Number(params.stage || 1),
        sub_stage: params.sub_stage || "",
        stage_chunk_id: Number(params.chunk || params.stage || 1),
        byte_offset: Number(params.offset || 0),
        byte_len: Number(params.len || 0),
        encoding: Number(params.enc || 0),
        nnz_brackets: Number(params.nnz || 0),
        dimension: Number(params.d || params.dim || 8),
        even_dim: Number(params.d0 || params.d || 8),
        odd_dim: Number(params.d1 || 0),
        is_superalgebra: params.super === "1" || Number(params.d1 || 0) > 0,
        derivation_dim: Number(params.der || 0),
        two_closure_dim: Number(params.twocl || 0),
        h1_dim: Number(params.h1 || 0),
        sha256: params.sha256 || "",
      },
      0
    );
    return fetchStageVaultSlice(rec).then(function (sliceRes) {
      return buildAlgebraSpecFromSlice(rec, sliceRes);
    });
  }

  /* ==========================================================================
   * Embedded 5-View Lie Fold Dock UI & Row-Click Wiring inside `dist/index.html`
   * ========================================================================== */
  var dockEl = null;
  var dockFrame = null;
  var dockStatusEl = null;
  var dockSlotBtn = null;
  var dockPopBtn = null;
  var studioReady = false;
  var pendingPostMsg = null;
  var targetSlotMode = "A";
  var lastLoadedRec = null;

  function buildPopoutUrl(rec) {
    if (!rec) return "lie_fold_studio.html";
    var q = [
      "id=" + encodeURIComponent(rec.id),
      "name=" + encodeURIComponent(rec.name),
      "family=" + encodeURIComponent(rec.family),
      "stage=" + encodeURIComponent(rec.stage),
      "chunk=" + encodeURIComponent(rec.stage_chunk_id),
      "offset=" + encodeURIComponent(rec.byte_offset),
      "len=" + encodeURIComponent(rec.byte_len),
      "enc=" + encodeURIComponent(rec.encoding),
      "nnz=" + encodeURIComponent(rec.nnz_brackets),
      "d=" + encodeURIComponent(rec.dim),
      "d0=" + encodeURIComponent(rec.even_dim),
      "d1=" + encodeURIComponent(rec.odd_dim),
      "super=" + (rec.is_super ? "1" : "0"),
      "der=" + encodeURIComponent(rec.der_dim || 0),
      "twocl=" + encodeURIComponent(rec.twocl_dim || 0),
      "h1=" + encodeURIComponent(rec.h1_dim || 0),
    ];
    return "lie_fold_studio.html#" + q.join("&");
  }

  function ensureDockMounted() {
    if (dockEl) return;
    var style = document.createElement("style");
    style.textContent =
      "#c2LieFoldDock{position:fixed;right:0;top:0;bottom:0;width:min(66vw,1120px);z-index:9990;" +
      "background:#060a12;border-left:1px solid #1e293b;box-shadow:-14px 0 40px rgba(0,0,0,0.65);" +
      "display:none;flex-direction:column;font-family:system-ui,-apple-system,sans-serif;color:#e2e8f0;}" +
      "#c2LieFoldDock.open{display:flex;}" +
      "#c2LieFoldDock.maximized{width:100vw;border-left:none;}" +
      "#c2LieFoldDockBar{display:flex;align-items:center;justify-content:space-between;gap:8px;" +
      "padding:7px 12px;background:#0b111e;border-bottom:1px solid #1e293b;font-size:12px;}" +
      "#c2LieFoldDockStatus{color:#38bdf8;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;" +
      "font-size:11px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;flex:1;}" +
      ".c2-lf-btn{background:#131c2e;color:#e2e8f0;border:1px solid #283548;border-radius:5px;" +
      "padding:4px 9px;font-size:11px;font-weight:600;cursor:pointer;text-decoration:none;}" +
      ".c2-lf-btn:hover{border-color:#38bdf8;color:#38bdf8;}" +
      ".c2-lf-btn.slot-b{background:#31102f;border-color:#ec4899;color:#f9a8d4;}" +
      "#c2LieFoldDockFrame{flex:1;width:100%;border:0;background:#060a12;}" +
      "tr.c2-lf-active-row,.c2-lf-active-row{outline:1px solid #38bdf8 !important;background:rgba(56,189,248,0.10) !important;}" +
      "tbody tr{cursor:pointer;}";
    document.head.appendChild(style);

    dockEl = document.createElement("aside");
    dockEl.id = "c2LieFoldDock";
    dockEl.setAttribute("aria-label", "5-View Lie Fold Structural Visualizer");
    dockEl.innerHTML =
      '<div id="c2LieFoldDockBar">' +
      '  <strong style="color:#f8fafc;letter-spacing:0.02em;">LIE FOLD 5-VIEW STUDIO</strong>' +
      '  <span id="c2LieFoldDockStatus">Click any algebra row to slice C2TNSR01 byte range...</span>' +
      '  <button type="button" id="c2LfSlotToggle" class="c2-lf-btn" title="Toggle whether clicking a row loads Primary Algebra A or Comparison Algebra B">Click Target: Slot A</button>' +
      '  <button type="button" id="c2LfMaxBtn" class="c2-lf-btn" title="Toggle Full-Width Split">Expand</button>' +
      '  <a id="c2LfPopBtn" class="c2-lf-btn" href="lie_fold_studio.html" target="_blank" rel="noopener">Full Tab</a>' +
      '  <button type="button" id="c2LfCloseBtn" class="c2-lf-btn" title="Close Dock (Esc)">Close [x]</button>' +
      "</div>" +
      '<iframe id="c2LieFoldDockFrame" src="lie_fold_studio.html?dock=1" title="Lie Fold 5-View Visualizer"></iframe>';
    document.body.appendChild(dockEl);

    dockFrame = document.getElementById("c2LieFoldDockFrame");
    dockStatusEl = document.getElementById("c2LieFoldDockStatus");
    dockSlotBtn = document.getElementById("c2LfSlotToggle");
    dockPopBtn = document.getElementById("c2LfPopBtn");

    dockSlotBtn.addEventListener("click", function () {
      targetSlotMode = targetSlotMode === "A" ? "B" : "A";
      dockSlotBtn.textContent = targetSlotMode === "B" ? "Click Target: Compare Slot B" : "Click Target: Slot A";
      dockSlotBtn.classList.toggle("slot-b", targetSlotMode === "B");
    });

    document.getElementById("c2LfMaxBtn").addEventListener("click", function (ev) {
      var isMax = dockEl.classList.toggle("maximized");
      ev.target.textContent = isMax ? "Split View" : "Expand";
    });

    document.getElementById("c2LfCloseBtn").addEventListener("click", function () {
      dockEl.classList.remove("open");
    });

    document.addEventListener("keydown", function (ev) {
      if (ev.key === "Escape" && dockEl && dockEl.classList.contains("open")) {
        dockEl.classList.remove("open");
      }
    });

    root.addEventListener("message", function (ev) {
      var msg = ev && ev.data;
      if (!msg || typeof msg !== "object") return;
      if (msg.type === "C2_LIE_FOLD_READY") {
        studioReady = true;
        if (pendingPostMsg && dockFrame && dockFrame.contentWindow) {
          dockFrame.contentWindow.postMessage(pendingPostMsg, "*");
          pendingPostMsg = null;
        }
      } else if (msg.type === "C2_STUDIO_LOADED_ACK") {
        dockStatusEl.style.color = "#34d399";
        dockStatusEl.textContent =
          "Loaded Slot " + msg.slot + ": " + msg.name +
          " (d=" + msg.dim + ", " + msg.triplesCount + " brackets, Jacobi Err=" + msg.jacobiErrors + ")";
      } else if (msg.type === "C2_STUDIO_LOAD_ERR") {
        dockStatusEl.style.color = "#fb7185";
        dockStatusEl.textContent = "Visualizer error: " + msg.error;
      }
    });
  }

  function postToStudioDock(payload) {
    ensureDockMounted();
    dockEl.classList.add("open");
    if (studioReady && dockFrame && dockFrame.contentWindow) {
      dockFrame.contentWindow.postMessage(payload, "*");
    } else {
      pendingPostMsg = payload;
    }
  }

  function openRecordInLieFold(rec, explicitSlot) {
    if (!rec) return Promise.reject(new Error("No algebra record resolved for row."));
    var slot = explicitSlot || targetSlotMode || "A";
    lastLoadedRec = rec;
    ensureDockMounted();
    dockEl.classList.add("open");
    dockPopBtn.href = buildPopoutUrl(rec);
    dockStatusEl.style.color = "#38bdf8";
    dockStatusEl.textContent =
      "Slicing stage_" + pad2(rec.stage_chunk_id) + ".bin [bytes " +
      rec.byte_offset + ".." + (rec.byte_offset + Math.max(0, rec.byte_len - 1)) + "] for " + rec.name + " ...";

    return fetchStageVaultSlice(rec)
      .then(function (sliceRes) {
        var built = buildAlgebraSpecFromSlice(rec, sliceRes);
        postToStudioDock({
          type: "C2_LOAD_SLICED_TENSOR",
          algebraSpec: built.algebraSpec,
          targetSlot: slot,
          statusNote: built.statusNote,
        });
        /* Auto-return from Slot B back to Slot A after pinning a comparison algebra */
        if (targetSlotMode === "B" && !explicitSlot) {
          targetSlotMode = "A";
          dockSlotBtn.textContent = "Click Target: Slot A";
          dockSlotBtn.classList.remove("slot-b");
        }
        return built;
      })
      .catch(function (err) {
        dockStatusEl.style.color = "#fb7185";
        dockStatusEl.textContent = "Range slice error: " + err.message;
        throw err;
      });
  }

  function resolveRecordFromDomRow(rowEl) {
    if (!rowEl) return null;
    /* 1. Check explicit data-* attributes */
    var attrNames = ["data-id", "data-algebra-id", "data-record-id", "data-stratum-id"];
    for (var a = 0; a < attrNames.length; a++) {
      var av = rowEl.getAttribute(attrNames[a]);
      if (av && recordsById[av]) return recordsById[av];
    }
    var idxNames = ["data-index", "data-idx", "data-row-index"];
    for (var k = 0; k < idxNames.length; k++) {
      var iv = rowEl.getAttribute(idxNames[k]);
      if (iv !== null && iv !== "" && recordsList[Number(iv)]) {
        return recordsList[Number(iv)];
      }
    }
    /* 2. Check text cells of the clicked row against recordsById */
    var cells = rowEl.querySelectorAll("td, [role='gridcell'], .cell, code, .mono");
    for (var c = 0; c < cells.length; c++) {
      var txt = (cells[c].textContent || "").trim();
      if (txt && recordsById[txt]) return recordsById[txt];
    }
    /* 3. Fallback: match trimmed tokens of first 3 cells */
    var plainCells = rowEl.querySelectorAll("td");
    for (var p = 0; p < Math.min(plainCells.length, 4); p++) {
      var tok = (plainCells[p].textContent || "").trim().split(/\s+/)[0];
      if (tok && recordsById[tok]) return recordsById[tok];
    }
    /* 4. Fallback if row carries inline byte_offset dataset attributes */
    if (rowEl.dataset && rowEl.dataset.byteOffset !== undefined && rowEl.dataset.dim !== undefined) {
      return normalizeRecord({
        id: rowEl.dataset.id || "DOM-ROW",
        name: rowEl.dataset.name || rowEl.dataset.id || "Algebra",
        stage: Number(rowEl.dataset.stage || 1),
        stage_chunk_id: Number(rowEl.dataset.stageChunkId || rowEl.dataset.stage || 1),
        byte_offset: Number(rowEl.dataset.byteOffset || 0),
        byte_len: Number(rowEl.dataset.byteLen || 0),
        encoding: Number(rowEl.dataset.encoding || 0),
        nnz_brackets: Number(rowEl.dataset.nnz || 0),
        dimension: Number(rowEl.dataset.dim || 8),
        even_dim: Number(rowEl.dataset.evenDim || rowEl.dataset.dim || 8),
        odd_dim: Number(rowEl.dataset.oddDim || 0),
        is_superalgebra: rowEl.dataset.super === "1" || rowEl.dataset.super === "true",
      });
    }
    return null;
  }

  function installIndexRowClickDelegation() {
    if (IS_STANDALONE_STUDIO || typeof document === "undefined") return;

    document.addEventListener(
      "click",
      function (ev) {
        var target = ev.target;
        if (!target || typeof target.closest !== "function") return;
        /* Ignore clicks inside the Lie Fold dock itself or on explicit download/button/input controls */
        if (target.closest("#c2LieFoldDock")) return;
        if (target.closest("a[href], button, input, select, textarea, label")) return;

        var row = target.closest(
          "tbody tr, [data-algebra-id], [data-record-id], .algebra-row, .catalog-row, .record-row"
        );
        if (!row) return;
        /* Skip header or empty-state placeholder rows */
        if (row.querySelector("th")) return;

        var slotOverride = ev.shiftKey ? "B" : null;

        ensureCatalogLoaded().then(function () {
          var rec = resolveRecordFromDomRow(row);
          if (!rec) return;
          var prevActive = document.querySelectorAll(".c2-lf-active-row");
          for (var i = 0; i < prevActive.length; i++) {
            prevActive[i].classList.remove("c2-lf-active-row");
          }
          row.classList.add("c2-lf-active-row");
          openRecordInLieFold(rec, slotOverride);
        });
      },
      false
    );
  }

  if (typeof document !== "undefined") {
    if (document.readyState === "loading") {
      document.addEventListener("DOMContentLoaded", installIndexRowClickDelegation);
    } else {
      installIndexRowClickDelegation();
    }
  }

  root.C2LieFoldBridge = {
    VERSION: "1.1.0-RANGE",
    registerRecord: registerRecord,
    registerCatalogArray: registerCatalogArray,
    ensureCatalogLoaded: ensureCatalogLoaded,
    parseCatalogIndexBinary: parseCatalogIndexBinary,
    fetchStageVaultSlice: fetchStageVaultSlice,
    decodeStageVaultSlice: decodeStageVaultSlice,
    loadRecordFromParams: loadRecordFromParams,
    openRecordInLieFold: openRecordInLieFold,
    openById: function (id, slot) {
      return ensureCatalogLoaded().then(function () {
        return openRecordInLieFold(recordsById[id], slot);
      });
    },
    getIndexedCount: function () {
      return recordsList.length;
    },
  };
})(typeof window !== "undefined" ? window : globalThis);
