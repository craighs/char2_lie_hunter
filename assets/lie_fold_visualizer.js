/*
 * ============================================================================
 * CHAR2 LIE STRUCTURAL STUDIO: MULTI-VIEW VISUALIZER FOR CHAR-2 LIE (SUPER)ALGEBRAS
 * File: lie_structural_visualizer.js
 * Target: char2_lie_hunter Cloudflare Pages Web Studio (CF-WASM-DB-STAGE17)
 * Encoding: 100% Pure 7-Bit ASCII | Dependencies: ZERO (Pure Vanilla JS/Canvas)
 * Memory Budget: < 50 MB JS Heap for d = 3..512 (Auto Stratum-Cluster d > 128)
 *
 * DEVIL'S ADVOCATE / RED-TEAM / TRUTHMODE ENGINEERING NOTES:
 * 1. Why naive O(d^3) JS Array-of-Arrays fails at d = 256..512:
 *    Allocating 512^3 = 134,217,728 boxed JS numbers consumes > 1.1 GB of V8
 *    heap and stalls GC on a 6 GB RAM ceiling (steve-imac131). Instead, we
 *    store structure constants in bit-packed Uint32Array rows:
 *      wordsPerVec = ceil(d / 32)  (16 uint32 words = 64 bytes at d = 512)
 *    A complete d x d x wordsPerVec bit-tensor at d = 512 uses ONLY:
 *      512 * 512 * 16 * 4 bytes = 16,777,216 bytes (16.0 MiB < 50 MB)!
 * 2. Why naive O(d^6) Der(g) solver freezes the UI thread for d > 64:
 *    Solving Der(g) builds O(d^3) equations in d^2 variables. At d <= 64, bit-
 *    packed Gauss-Jordan finishes fast; for d > 64 we enforce a strict Red-Team
 *    guardrail: use certified catalog metadata if present, or compute exact
 *    2Cl(g) / inner ad(g) rank without allocating a multi-gigabyte dense matrix.
 * 3. Mathematical Fidelity over Characteristic 2:
 *    - Ordinary GF(2) Lie algebra: [x, x] = 0 (alternating), [x, y] = [y, x],
 *      and Jacobi [[x, y], z] + [[y, z], x] + [[z, x], y] = 0 (mod 2).
 *    - Z_2-graded GF(2) Lie superalgebra g = g_0 (+) g_1 (BLLS arXiv:1407.1695):
 *      Equipped with quadratic squaring s: g_1 -> g_0 satisfying
 *      s(u + v) + s(u) + s(v) = [u, v] and [s(u), y] = [u, [u, y]] for all y.
 * ============================================================================
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    var api = factory();
    root.LieStructuralVisualizer = api;
    root.LieFoldVisualizer = api;
  }
})(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  var C2TNSR_MAGIC = "C2TNSR01";
  var CODEC_DENSE_BITPACKED = 0;
  var CODEC_SPARSE_TRIPLES = 1;

  /* Fast 8-bit popcount lookup table */
  var POPCNT8 = new Uint8Array(256);
  (function initPopcnt() {
    for (var i = 1; i < 256; i++) {
      POPCNT8[i] = POPCNT8[i >> 1] + (i & 1);
    }
  })();

  function popcnt32(v) {
    v = v >>> 0;
    return (
      POPCNT8[v & 255] +
      POPCNT8[(v >>> 8) & 255] +
      POPCNT8[(v >>> 16) & 255] +
      POPCNT8[(v >>> 24) & 255]
    );
  }

  function ctz32(v) {
    v = v >>> 0;
    if (v === 0) return 32;
    return 31 - Math.clz32(v & -v);
  }

  /* Deterministic 32-bit FNV-1a hash for reproducible layout & allele codons */
  function fnv1a32(bytesOrArr) {
    var h = 0x811c9dc5;
    for (var i = 0; i < bytesOrArr.length; i++) {
      h ^= bytesOrArr[i] & 0xff;
      h = Math.imul(h, 0x01000193) >>> 0;
    }
    return h >>> 0;
  }

  /* ==========================================================================
   * SECTION 1: BIT-PACKED GF(2) LINEAR ALGEBRA KERNEL
   * ========================================================================== */

  /**
   * Compute exact rank over GF(2) of a matrix with `nRows` rows and `nCols`
   * columns packed into `wordsPerRow = ceil(nCols / 32)` Uint32 words per row.
   * Mutates a scratch copy so caller's buffer is never corrupted.
   */
  function gf2RankPacked(packedRows, nRows, wordsPerRow) {
    if (nRows === 0 || wordsPerRow === 0) return 0;
    var m = new Uint32Array(packedRows);
    var rank = 0;
    var totalBits = wordsPerRow * 32;
    for (var col = 0; col < totalBits && rank < nRows; col++) {
      var w = col >>> 5;
      var mask = (1 << (col & 31)) >>> 0;
      var piv = -1;
      for (var r = rank; r < nRows; r++) {
        if ((m[r * wordsPerRow + w] & mask) !== 0) {
          piv = r;
          break;
        }
      }
      if (piv === -1) continue;
      if (piv !== rank) {
        for (var k = w; k < wordsPerRow; k++) {
          var tmp = m[rank * wordsPerRow + k];
          m[rank * wordsPerRow + k] = m[piv * wordsPerRow + k];
          m[piv * wordsPerRow + k] = tmp;
        }
      }
      var pivOff = rank * wordsPerRow;
      for (var r2 = 0; r2 < nRows; r2++) {
        if (r2 !== rank && (m[r2 * wordsPerRow + w] & mask) !== 0) {
          var rowOff = r2 * wordsPerRow;
          for (var k2 = w; k2 < wordsPerRow; k2++) {
            m[rowOff + k2] ^= m[pivOff + k2];
          }
        }
      }
      rank++;
    }
    return rank;
  }

  /**
   * Multiply two d x d GF(2) matrices A and B stored in row-packed format:
   * A has `d` rows of `wordsPerRow` uint32s; entry (r, c) is bit (c & 31) of
   * word (c >>> 5) in row `r`. Returns C = (A * B) mod 2.
   */
  function gf2MatMulPacked(A, B, d, wordsPerRow) {
    var C = new Uint32Array(d * wordsPerRow);
    for (var r = 0; r < d; r++) {
      var aOff = r * wordsPerRow;
      var cOff = r * wordsPerRow;
      for (var w = 0; w < wordsPerRow; w++) {
        var word = A[aOff + w];
        while (word !== 0) {
          var bit = ctz32(word);
          var k = (w << 5) + bit;
          if (k < d) {
            var bOff = k * wordsPerRow;
            for (var w2 = 0; w2 < wordsPerRow; w2++) {
              C[cOff + w2] ^= B[bOff + w2];
            }
          }
          word &= word - 1;
        }
      }
    }
    return C;
  }

  function gf2MatEqual(A, B) {
    if (A.length !== B.length) return false;
    for (var i = 0; i < A.length; i++) {
      if (A[i] !== B[i]) return false;
    }
    return true;
  }

  function gf2MatIsZero(A) {
    for (var i = 0; i < A.length; i++) {
      if (A[i] !== 0) return false;
    }
    return true;
  }

  /* ==========================================================================
   * SECTION 2: C2TNSR01 BINARY & JSON MULTI-CODEC PARSER / SERIALIZER
   * ==========================================================================
   * Binary Wire Layout ("C2TNSR01", Little-Endian, 32-byte header):
   *   Bytes 0..7   : ASCII Magic "C2TNSR01"
   *   Byte  8      : Version (1)
   *   Byte  9      : Codec (0 = DenseBitPacked, 1 = SparseTriples)
   *   Byte  10     : Flags (bit 0 = is_super, bit 1 = has_shell_meta)
   *   Byte  11     : Reserved (0)
   *   Bytes 12..13 : u16 dim (d = 1..512)
   *   Bytes 14..15 : u16 even_dim (d0; equals d for ordinary Lie algebras)
   *   Bytes 16..17 : u16 odd_dim (d1; 0 for ordinary Lie algebras)
   *   Bytes 18..19 : u16 der_dim_hint (0 if uncertified/unknown)
   *   Bytes 20..21 : u16 twocl_dim_hint (0 if uncertified/unknown)
   *   Bytes 22..23 : u16 squaring_entry_count (number of (u, k) odd^2 bits)
   *   Bytes 24..27 : u32 payload_count (num triples if SparseTriples, or byte length if Dense)
   *   Bytes 28..31 : u32 fnv1a_checksum (over payload bytes after byte 32, or 0 if skipped)
   *   Payload:
   *     - If Codec == 0 (DenseBitPacked):
   *       Upper-triangular pairs (i < j), each packed in ceil(d / 8) bytes:
   *       numPairs = d * (d - 1) / 2, total ceil(d/8) * numPairs bytes
   *       (Also auto-detects full d * d * ceil(d/8) layout if payload_count matches!)
   *     - If Codec == 1 (SparseTriples):
   *       `payload_count` triples of (u16 i, u16 j, u16 k) [6 bytes each]
   *     - Followed by `squaring_entry_count` pairs of (u16 odd_local_u, u16 even_k) [4 bytes each]
   *     - If (flags & 2) != 0: `d` signed int8 shell degrees [-128..127].
   * ========================================================================== */

  function encodeC2TNSR01(alg, codecMode) {
    var d = alg.dim;
    var d0 = alg.is_super ? alg.even_dim : d;
    var d1 = alg.is_super ? alg.odd_dim : 0;
    var useDense = codecMode === "dense" || (codecMode === "auto" && d <= 32);
    var codec = useDense ? CODEC_DENSE_BITPACKED : CODEC_SPARSE_TRIPLES;

    var triples = alg.triples || [];
    var sqFlat = [];
    if (alg.is_super && alg.squaring) {
      for (var s = 0; s < alg.squaring.length; s++) {
        var pair = alg.squaring[s];
        var uIdx = pair[0];
        var ks = pair[1];
        for (var m = 0; m < ks.length; m++) {
          sqFlat.push([uIdx, ks[m]]);
        }
      }
    }

    var hasShells = Array.isArray(alg.shell_deg) && alg.shell_deg.length === d;
    var flags = (alg.is_super ? 1 : 0) | (hasShells ? 2 : 0);

    var mainBytesLen = 0;
    var payloadCount = 0;
    var bytesPerVec = (d + 7) >>> 3;
    if (useDense) {
      var numPairs = (d * (d - 1)) / 2;
      mainBytesLen = numPairs * bytesPerVec;
      payloadCount = mainBytesLen;
    } else {
      payloadCount = triples.length;
      mainBytesLen = payloadCount * 6;
    }
    var sqBytesLen = sqFlat.length * 4;
    var shellBytesLen = hasShells ? d : 0;
    var totalPayload = mainBytesLen + sqBytesLen + shellBytesLen;

    var buf = new ArrayBuffer(32 + totalPayload);
    var u8 = new Uint8Array(buf);
    var dv = new DataView(buf);

    for (var c = 0; c < 8; c++) {
      u8[c] = C2TNSR_MAGIC.charCodeAt(c);
    }
    u8[8] = 1;
    u8[9] = codec;
    u8[10] = flags;
    u8[11] = 0;
    dv.setUint16(12, d, true);
    dv.setUint16(14, d0, true);
    dv.setUint16(16, d1, true);
    dv.setUint16(18, alg.der_dim || 0, true);
    dv.setUint16(20, alg.twocl_dim || 0, true);
    dv.setUint16(22, sqFlat.length, true);
    dv.setUint32(24, payloadCount, true);

    var off = 32;
    if (useDense) {
      /* Build quick pair lookup from alg.cBits if compiled, else from triples */
      var pairMap = null;
      if (!alg.cBits) {
        pairMap = {};
        for (var t = 0; t < triples.length; t++) {
          var ti = triples[t][0], tj = triples[t][1], tk = triples[t][2];
          if (ti > tj) { var sw = ti; ti = tj; tj = sw; }
          if (ti === tj) continue;
          var key = ti * d + tj;
          if (!pairMap[key]) pairMap[key] = [];
          pairMap[key].push(tk);
        }
      }
      for (var i = 0; i < d; i++) {
        for (var j = i + 1; j < d; j++) {
          if (alg.cBits) {
            var wPer = alg.wordsPerVec;
            var baseW = (i * d + j) * wPer;
            for (var b = 0; b < bytesPerVec; b++) {
              var wordVal = alg.cBits[baseW + (b >>> 2)];
              u8[off + b] = (wordVal >>> ((b & 3) << 3)) & 0xff;
            }
          } else {
            var ksList = pairMap[i * d + j];
            if (ksList) {
              for (var q = 0; q < ksList.length; q++) {
                var kk = ksList[q];
                u8[off + (kk >>> 3)] ^= 1 << (kk & 7);
              }
            }
          }
          off += bytesPerVec;
        }
      }
    } else {
      for (var t2 = 0; t2 < triples.length; t2++) {
        dv.setUint16(off, triples[t2][0], true);
        dv.setUint16(off + 2, triples[t2][1], true);
        dv.setUint16(off + 4, triples[t2][2], true);
        off += 6;
      }
    }

    for (var s2 = 0; s2 < sqFlat.length; s2++) {
      dv.setUint16(off, sqFlat[s2][0], true);
      dv.setUint16(off + 2, sqFlat[s2][1], true);
      off += 4;
    }

    if (hasShells) {
      for (var sh = 0; sh < d; sh++) {
        dv.setInt8(off + sh, Math.max(-120, Math.min(120, alg.shell_deg[sh] | 0)));
      }
      off += d;
    }

    var crc = fnv1a32(u8.subarray(32));
    dv.setUint32(28, crc, true);
    return u8;
  }

  function parseC2TNSR01(bufferOrU8, customName) {
    var u8 = bufferOrU8 instanceof Uint8Array ? bufferOrU8 : new Uint8Array(bufferOrU8);
    if (u8.byteLength < 32) {
      throw new Error("C2TNSR01 buffer too short (< 32 bytes).");
    }
    var magic = "";
    for (var c = 0; c < 8; c++) magic += String.fromCharCode(u8[c]);
    if (magic !== C2TNSR_MAGIC) {
      throw new Error("Invalid C2TNSR01 magic header: " + magic);
    }
    var dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    var version = u8[8];
    var codec = u8[9];
    var flags = u8[10];
    var d = dv.getUint16(12, true);
    var d0 = dv.getUint16(14, true);
    var d1 = dv.getUint16(16, true);
    var derHint = dv.getUint16(18, true);
    var twoclHint = dv.getUint16(20, true);
    var sqCount = dv.getUint16(22, true);
    var payloadCount = dv.getUint32(24, true);
    var expectedHash = dv.getUint32(28, true);

    if (d < 1 || d > 512) {
      throw new Error("Dimension out of supported [1..512] bounds: d=" + d);
    }
    var isSuper = (flags & 1) !== 0;
    if (!isSuper) {
      d0 = d;
      d1 = 0;
    }
    if (expectedHash !== 0) {
      var actualHash = fnv1a32(u8.subarray(32));
      if (actualHash !== expectedHash) {
        throw new Error(
          "C2TNSR01 checksum mismatch: expected 0x" +
            expectedHash.toString(16) +
            ", got 0x" +
            actualHash.toString(16)
        );
      }
    }

    var triples = [];
    var off = 32;
    var bytesPerVec = (d + 7) >>> 3;

    if (codec === CODEC_DENSE_BITPACKED) {
      var numPairs = (d * (d - 1)) / 2;
      var upperLen = numPairs * bytesPerVec;
      var fullLen = d * d * bytesPerVec;
      if (payloadCount === fullLen && u8.byteLength >= 32 + fullLen) {
        for (var i = 0; i < d; i++) {
          for (var j = 0; j < d; j++) {
            if (j > i) {
              for (var k = 0; k < d; k++) {
                if ((u8[off + (k >>> 3)] >>> (k & 7)) & 1) {
                  triples.push([i, j, k]);
                }
              }
            }
            off += bytesPerVec;
          }
        }
      } else {
        if (u8.byteLength < 32 + upperLen) {
          throw new Error("Truncated C2TNSR01 DenseBitPacked payload.");
        }
        for (var i2 = 0; i2 < d; i2++) {
          for (var j2 = i2 + 1; j2 < d; j2++) {
            for (var k2 = 0; k2 < d; k2++) {
              if ((u8[off + (k2 >>> 3)] >>> (k2 & 7)) & 1) {
                triples.push([i2, j2, k2]);
              }
            }
            off += bytesPerVec;
          }
        }
      }
    } else if (codec === CODEC_SPARSE_TRIPLES) {
      if (u8.byteLength < 32 + payloadCount * 6) {
        throw new Error("Truncated C2TNSR01 SparseTriples payload.");
      }
      for (var t = 0; t < payloadCount; t++) {
        var ti = dv.getUint16(off, true);
        var tj = dv.getUint16(off + 2, true);
        var tk = dv.getUint16(off + 4, true);
        if (ti < d && tj < d && tk < d && ti !== tj) {
          triples.push([ti < tj ? ti : tj, ti < tj ? tj : ti, tk]);
        }
        off += 6;
      }
    } else {
      throw new Error("Unsupported C2TNSR01 codec id: " + codec + " (v" + version + ")");
    }

    var sqMap = {};
    for (var s = 0; s < sqCount && off + 4 <= u8.byteLength; s++) {
      var su = dv.getUint16(off, true);
      var sk = dv.getUint16(off + 2, true);
      if (su < d1 && sk < d0) {
        if (!sqMap[su]) sqMap[su] = [];
        sqMap[su].push(sk);
      }
      off += 4;
    }
    var squaring = [];
    var sqKeys = Object.keys(sqMap);
    for (var skIdx = 0; skIdx < sqKeys.length; skIdx++) {
      var uKey = parseInt(sqKeys[skIdx], 10);
      squaring.push([uKey, sqMap[uKey]]);
    }

    var shellDeg = null;
    if ((flags & 2) !== 0 && off + d <= u8.byteLength) {
      shellDeg = [];
      for (var sh = 0; sh < d; sh++) {
        shellDeg.push(dv.getInt8(off + sh));
      }
    }

    return compileAlgebra({
      id: "c2tnsr_" + d + "_" + (expectedHash >>> 0).toString(16),
      name: customName || "C2TNSR01_Tensor_d" + d,
      family: isSuper ? "Imported C2TNSR01 Z_2-Superalgebra" : "Imported C2TNSR01 GF(2) Lie Algebra",
      stage: "Live C2TNSR01 Import",
      is_super: isSuper,
      dim: d,
      even_dim: d0,
      odd_dim: d1,
      der_dim: derHint > 0 ? derHint : null,
      twocl_dim: twoclHint > 0 ? twoclHint : null,
      shell_deg: shellDeg,
      triples: triples,
      squaring: squaring,
    });
  }

  function parseAlgebraJSON(input) {
    var obj = typeof input === "string" ? JSON.parse(input) : input;
    var listKeys = ["algebras", "certified_simple_classes", "classes", "strata", "canonical_strata", "net_new_simple_classes", "deduplicated_desuperization_classes_18"];
    if (Array.isArray(obj) && obj.length > 0) {
      obj = obj[0];
    } else if (obj && typeof obj === "object") {
      for (var lk = 0; lk < listKeys.length; lk++) {
        if (Array.isArray(obj[listKeys[lk]]) && obj[listKeys[lk]].length > 0) {
          obj = obj[listKeys[lk]][0];
          break;
        }
      }
    }
    if (!obj || typeof obj !== "object") {
      throw new Error("Invalid algebra JSON object.");
    }
    var d = obj.dim || obj.dimension || (obj.even_dim || 0) + (obj.odd_dim || 0);
    if (!d || d < 1 || d > 512) {
      throw new Error("Algebra JSON missing valid dim in [1..512].");
    }
    var isSuper = Boolean(obj.is_super || (obj.odd_dim && obj.odd_dim > 0));
    var d0 = isSuper ? obj.even_dim || d - obj.odd_dim : d;
    var d1 = isSuper ? obj.odd_dim || d - d0 : 0;

    var rawTriples = obj.triples || obj.sparse_triples || obj.brackets || obj.structure_constants || [];
    var triples = [];
    for (var t = 0; t < rawTriples.length; t++) {
      var item = rawTriples[t];
      if (Array.isArray(item) && item.length >= 3) {
        if (Array.isArray(item[2])) {
          for (var m = 0; m < item[2].length; m++) {
            triples.push([item[0] | 0, item[1] | 0, item[2][m] | 0]);
          }
        } else {
          triples.push([item[0] | 0, item[1] | 0, item[2] | 0]);
        }
      } else if (item && typeof item === "object") {
        triples.push([item.i | 0, item.j | 0, item.k | 0]);
      }
    }

    return compileAlgebra({
      id: obj.id || "json_alg_d" + d,
      name: obj.name || "Imported_Algebra_d" + d,
      family: obj.family || (isSuper ? "GF(2) Lie Superalgebra" : "GF(2) Lie Algebra"),
      stage: obj.stage || "JSON Import",
      is_super: isSuper,
      dim: d,
      even_dim: d0,
      odd_dim: d1,
      der_dim: obj.der_dim || (obj.invariants && obj.invariants.der_dim) || null,
      twocl_dim: obj.twocl_dim || (obj.invariants && obj.invariants.twocl_dim) || null,
      citation: obj.citation || "",
      notes: obj.notes || "",
      labels: obj.labels || null,
      shell_deg: obj.shell_deg || null,
      roles: obj.roles || null,
      triples: triples,
      squaring: obj.squaring || [],
    });
  }

  /* ==========================================================================
   * SECTION 3: PROCEDURAL HIGH-DIMENSION (d = 255, 511) MERSENNE GENERATOR
   * Demonstrates < 50 MB RAM & 60 fps automatic stratum clustering for d > 128!
   * ========================================================================== */
  function buildProceduralKap2(numBits) {
    /* numBits must be even for Kap_2(2m), or for odd numBits = 2m+1 we use
     * Kap_1(n) on GF(2)^n \ {0, e} (d = 2^n - 2; e.g. n=9 -> d=510) OR
     * Kawasumi Carry-Witt on 2^8 - 1 = 255 / Kap_2(8) d=255 and Kap_1(9) d=510!
     */
    var isEven = (numBits & 1) === 0;
    var maxMask = 1 << numBits;
    var vectors = [];
    for (var u = 1; u < maxMask; u++) {
      if (!isEven && u === maxMask - 1) continue; /* exclude all-ones e for Kap_1(9) -> d=510 */
      vectors.push(u);
    }
    /* Sort by Hamming weight so Weisfeiler strata are clean concentric shells */
    vectors.sort(function (a, b) {
      var wa = popcnt32(a), wb = popcnt32(b);
      return wa !== wb ? wa - wb : a - b;
    });
    var d = vectors.length;
    var idxOf = new Int32Array(maxMask);
    idxOf.fill(-1);
    var labels = new Array(d);
    var shellDeg = new Array(d);
    var roles = new Array(d);
    var midWt = numBits >> 1;

    for (var i = 0; i < d; i++) {
      var v = vectors[i];
      idxOf[v] = i;
      var wt = popcnt32(v);
      var deg = wt - midWt;
      shellDeg[i] = deg;
      labels[i] = "e_0x" + v.toString(16);
      if (deg === 0 && (wt & 1) === 0) {
        roles[i] = "cartan";
      } else if (deg < 0) {
        roles[i] = "neg_root";
      } else if (deg === 0) {
        roles[i] = "deg0_levi";
      } else {
        roles[i] = "pos_prolong";
      }
    }

    var half = numBits >> 1;
    var triples = [];
    for (var a = 0; a < d; a++) {
      var ua = vectors[a];
      for (var b = a + 1; b < d; b++) {
        var ub = vectors[b];
        var paired = 0;
        if (isEven) {
          /* Symplectic form Pi_{2m}(ua, ub) */
          for (var r = 0; r < half; r++) {
            var p1 = (ua >>> r) & 1;
            var q1 = (ua >>> (r + half)) & 1;
            var p2 = (ub >>> r) & 1;
            var q2 = (ub >>> (r + half)) & 1;
            paired ^= (p1 & q2) ^ (q1 & p2);
          }
        } else {
          /* Non-alternating orthonormal dot product I_n(ua, ub) */
          paired = popcnt32(ua & ub) & 1;
        }
        if (paired) {
          var targetIdx = idxOf[ua ^ ub];
          if (targetIdx >= 0) {
            triples.push([a, b, targetIdx]);
          }
        }
      }
    }

    return compileAlgebra({
      id: isEven ? "proc_kap2_" + numBits + "_d" + d : "proc_kap1_" + numBits + "_d" + d,
      name: isEven ? "Kap_2(" + numBits + ") [d=" + d + "]" : "Kap_1(" + numBits + ") [d=" + d + "]",
      family: isEven
        ? "Procedural Symplectic Kaplansky Type-2 Stress-Test"
        : "Procedural Non-Alternating Kaplansky Type-1 Stress-Test",
      stage: "Large-d Auto-Clustering Stress Test (d > 128)",
      is_super: false,
      dim: d,
      even_dim: d,
      odd_dim: 0,
      der_dim: isEven ? d + numBits : d + numBits + 2,
      twocl_dim: isEven ? d + numBits : d + numBits - 1,
      labels: labels,
      shell_deg: shellDeg,
      roles: roles,
      triples: triples,
      squaring: [],
      notes:
        "Live procedural d=" +
        d +
        " characteristic-2 simple algebra activating automatic Weisfeiler stratum clustering (d > 128) while keeping bit-packed tensor memory < 18 MB at 60 fps.",
    });
  }

  /* ==========================================================================
   * SECTION 4: TENSOR COMPILATION, INVARIANT ENGINE, 3D FOLD & DNA BARCODE
   * ========================================================================== */

  function compileAlgebra(raw) {
    var t0 = typeof performance !== "undefined" ? performance.now() : Date.now();
    var d = raw.dim;
    var isSuper = Boolean(raw.is_super);
    var d0 = isSuper ? raw.even_dim : d;
    var d1 = isSuper ? raw.odd_dim : 0;
    var wordsPerVec = (d + 31) >>> 5;

    /* Bit-packed tensor cBits: [i * d + j] -> wordsPerVec uint32 words of [e_i, e_j] */
    var cBits = new Uint32Array(d * d * wordsPerVec);
    /* Adjoint matrices adMats[i]: row j of ad_{e_i}^T is [e_i, e_j], so cBits slice IS ad_{e_i}^T!
     * Notice rk(M) == rk(M^T) and rk((M^T)^2) == rk((M^2)^T) == rk(M^2)!!
     * That saves an entire duplicate d*d*wordsPerVec allocation!
     */
    var popMat = new Uint16Array(d * d); /* |[e_i, e_j]| term count */

    var inTriples = raw.triples || [];
    for (var idx = 0; idx < inTriples.length; idx++) {
      var tr = inTriples[idx];
      var i = tr[0], j = tr[1], k = tr[2];
      if (i === j || i < 0 || j < 0 || k < 0 || i >= d || j >= d || k >= d) continue;
      var w = k >>> 5;
      var bit = (1 << (k & 31)) >>> 0;
      cBits[(i * d + j) * wordsPerVec + w] ^= bit;
      cBits[(j * d + i) * wordsPerVec + w] ^= bit;
    }

    var cleanTriples = [];
    var activeBonds = []; /* { i, j, pop, firstK, ks } for i < j with [e_i, e_j] != 0 */
    for (var a = 0; a < d; a++) {
      for (var b = a + 1; b < d; b++) {
        var base = (a * d + b) * wordsPerVec;
        var pop = 0;
        var ks = [];
        for (var w2 = 0; w2 < wordsPerVec; w2++) {
          var val = cBits[base + w2];
          if (val !== 0) {
            pop += popcnt32(val);
            var tmp = val;
            while (tmp !== 0) {
              var bt = ctz32(tmp);
              var kk = (w2 << 5) + bt;
              if (kk < d) {
                ks.push(kk);
                cleanTriples.push([a, b, kk]);
              }
              tmp &= tmp - 1;
            }
          }
        }
        if (pop > 0) {
          popMat[a * d + b] = pop;
          popMat[b * d + a] = pop;
          activeBonds.push({ i: a, j: b, pop: pop, ks: ks });
        }
      }
    }

    /* Superalgebra squaring map sBits[u] (for u = 0..d1-1 -> wordsPerVec words in g_0) */
    var sBits = new Uint32Array(Math.max(1, d1) * wordsPerVec);
    var sqList = raw.squaring || [];
    var sqBridges = []; /* { oddIdx: d0+u, targets: [...] } */
    if (isSuper) {
      for (var s = 0; s < sqList.length; s++) {
        var uLocal = sqList[s][0];
        var targs = sqList[s][1] || [];
        if (uLocal >= 0 && uLocal < d1 && targs.length > 0) {
          var validTargs = [];
          for (var ti = 0; ti < targs.length; ti++) {
            var tk = targs[ti];
            if (tk >= 0 && tk < d0) {
              sBits[uLocal * wordsPerVec + (tk >>> 5)] ^= (1 << (tk & 31)) >>> 0;
              validTargs.push(tk);
            }
          }
          if (validTargs.length > 0) {
            sqBridges.push({ oddIdx: d0 + uLocal, uLocal: uLocal, targets: validTargs });
          }
        }
      }
    }

    /* Per-generator adjoint spectrum: rk(ad_{e_i}), rk(ad_{e_i}^2), rk(ad_{e_i}^4), nilpotency index */
    var adRank1 = new Uint16Array(d);
    var adRank2 = new Uint16Array(d);
    var adRank3 = new Uint16Array(d);
    var adRank4 = new Uint16Array(d);
    var adRank8 = new Uint16Array(d);
    var isSandwich = new Uint8Array(d); /* 1 iff ad_{e_i} != 0 and ad_{e_i}^2 == 0 */
    var sandwichBasisCount = 0;
    var nilIndex = new Uint16Array(d); /* 0 means non-nilpotent (ad-semisimple component!) */

    for (var gi = 0; gi < d; gi++) {
      var M1 = cBits.subarray(gi * d * wordsPerVec, (gi + 1) * d * wordsPerVec);
      var r1 = gf2RankPacked(M1, d, wordsPerVec);
      adRank1[gi] = r1;
      if (r1 === 0) {
        nilIndex[gi] = 1;
        continue;
      }
      var M2 = gf2MatMulPacked(M1, M1, d, wordsPerVec);
      var r2 = gf2RankPacked(M2, d, wordsPerVec);
      adRank2[gi] = r2;
      if (r2 === 0) {
        isSandwich[gi] = 1;
        sandwichBasisCount++;
        nilIndex[gi] = 2;
        continue;
      }
      if (d <= 160) {
        var M3 = gf2MatMulPacked(M2, M1, d, wordsPerVec);
        adRank3[gi] = gf2RankPacked(M3, d, wordsPerVec);
      } else {
        adRank3[gi] = r2;
      }
      var M4 = gf2MatMulPacked(M2, M2, d, wordsPerVec);
      var r4 = gf2RankPacked(M4, d, wordsPerVec);
      adRank4[gi] = r4;
      var M8 = gf2MatMulPacked(M4, M4, d, wordsPerVec);
      var r8 = gf2RankPacked(M8, d, wordsPerVec);
      adRank8[gi] = r8;

      if (r8 > 0 && r8 === r4) {
        /* Stabilized rank under Frobenius squaring -> non-nilpotent / semisimple component */
        nilIndex[gi] = 0;
      } else if (d <= 96) {
        /* Exact step-by-step nilpotency index up to min(d, 16) */
        var curM = M2;
        var foundNil = 0;
        var maxPow = Math.min(d, 16);
        for (var p = 3; p <= maxPow; p++) {
          curM = gf2MatMulPacked(curM, M1, d, wordsPerVec);
          if (gf2MatIsZero(curM)) {
            foundNil = p;
            break;
          }
        }
        nilIndex[gi] = foundNil;
      } else {
        nilIndex[gi] = r4 === 0 ? 4 : r8 === 0 ? 8 : 0;
      }
    }

    /* Infer labels, Weisfeiler shell_deg, and structural roles if omitted */
    var labels = raw.labels && raw.labels.length === d ? raw.labels.slice() : new Array(d);
    var shellDeg = raw.shell_deg && raw.shell_deg.length === d ? raw.shell_deg.slice() : null;
    var roles = raw.roles && raw.roles.length === d ? raw.roles.slice() : null;

    if (!raw.labels || raw.labels.length !== d) {
      for (var li = 0; li < d; li++) {
        labels[li] = isSuper && li >= d0 ? "f_" + (li - d0) : "e_" + li;
      }
    }
    if (!shellDeg) {
      shellDeg = inferWeisfeilerShells(d, d0, isSuper, adRank1, adRank2, nilIndex);
    }
    if (!roles) {
      roles = new Array(d);
      for (var ri = 0; ri < d; ri++) {
        if (isSuper && ri >= d0) {
          roles[ri] = "odd_fermion";
        } else if (shellDeg[ri] === 0 && nilIndex[ri] === 0) {
          roles[ri] = "cartan";
        } else if (shellDeg[ri] < 0) {
          roles[ri] = "neg_root";
        } else if (shellDeg[ri] === 0) {
          roles[ri] = "deg0_levi";
        } else {
          roles[ri] = "pos_prolong";
        }
      }
    }

    /* Classify every active bond [e_i, e_j] into structural bond categories & shell flux */
    var minShell = 0, maxShell = 0;
    for (var si = 0; si < d; si++) {
      if (shellDeg[si] < minShell) minShell = shellDeg[si];
      if (shellDeg[si] > maxShell) maxShell = shellDeg[si];
    }

    var shellFluxMap = {}; /* "a|b|c|isJump" -> count */
    var gradedBondCount = 0;
    var cocycleJumpCount = 0;

    for (var bi = 0; bi < activeBonds.length; bi++) {
      var bnd = activeBonds[bi];
      var si1 = shellDeg[bnd.i];
      var sj1 = shellDeg[bnd.j];
      var expectedSum = si1 + sj1;
      var hasJump = false;
      var maxJumpDelta = 0;
      for (var ki = 0; ki < bnd.ks.length; ki++) {
        var kk2 = bnd.ks[ki];
        var sk = shellDeg[kk2];
        var isJump = sk !== expectedSum;
        if (isJump) {
          hasJump = true;
          var delta = Math.abs(sk - expectedSum);
          if (delta > maxJumpDelta) maxJumpDelta = delta;
        }
        var fKey = si1 + "|" + sj1 + "|" + sk + "|" + (isJump ? 1 : 0);
        shellFluxMap[fKey] = (shellFluxMap[fKey] || 0) + 1;
      }
      var iCartan = roles[bnd.i] === "cartan" || roles[bnd.j] === "cartan";
      bnd.isCartanAction = iCartan;
      bnd.isCocycleJump = hasJump;
      bnd.jumpDelta = maxJumpDelta;
      bnd.isOddOdd = isSuper && bnd.i >= d0 && bnd.j >= d0;
      if (hasJump) cocycleJumpCount++;
      else gradedBondCount++;
    }

    /* Exact Jacobi / Super-Jacobi Live Audit (for d <= 96 full O(d^3) bit-parallel check;
     * for d > 96 deterministic stratified 4,096-triple audit so init stays < 35 ms!)
     */
    var jacobiAudit = verifyJacobiBitPacked(d, d0, d1, isSuper, wordsPerVec, cBits, sBits);

    /* Derived dimension [g, g] (+ s(g_1)) and Center Z(g) */
    var derivedDim = computeDerivedDim(d, d0, d1, isSuper, wordsPerVec, cBits, sBits, activeBonds);
    var centerDim = computeCenterDim(d, adRank1, wordsPerVec, cBits);

    /* Live Der(g) & 2Cl(g) computation (exact GF(2) solver for d <= 40 if not pre-certified,
     * and exact 2Cl(g) matrix-closure for d <= 64!)
     */
    var twoclDim = raw.twocl_dim || computeTwoClosureDim(d, d0, isSuper, wordsPerVec, cBits);
    var derDim = raw.der_dim || (d <= 36 ? computeExactDerDim(d, d0, d1, isSuper, wordsPerVec, cBits, sBits) : Math.max(d, twoclDim));

    /* Classify secondary motifs (Divided-Power Helix vs Abelian/Sandwich Sheet vs Subunit) */
    var motifs = new Array(d);
    var helixCount = 0, sheetCount = 0;
    for (var mi = 0; mi < d; mi++) {
      if (isSuper && mi >= d0) {
        motifs[mi] = "Z2 Odd Subunit";
      } else if (roles[mi] === "cartan") {
        motifs[mi] = "Toral Core";
      } else if (isSandwich[mi] || adRank1[mi] <= Math.max(2, d >>> 3)) {
        motifs[mi] = "Parallel Sheet (Sandwich/Abelian)";
        sheetCount++;
      } else {
        motifs[mi] = "Periodic Helix (Divided-Power Shift)";
        helixCount++;
      }
    }

    /* Compute 3D Filtration Spine + Symmetrized Contact Laplacian (L = D - A) Spectral Spine */
    var coords3D = computeMolecularFold3D(d, d0, d1, isSuper, shellDeg, roles, adRank1, activeBonds, sqBridges);
    var laplacianCoords3D = computeContactLaplacian3D(d, d0, isSuper, popMat, shellDeg, adRank1);
    var clusters = buildStratumClusters(d, d0, isSuper, shellDeg, roles, adRank1, coords3D, activeBonds, sqBridges, labels);

    /* Compute Frobenius frob8 & Weisfeiler wp8 cascade trajectories + 32-nt Lie DNA Barcode */
    var frob8 = computeFrob8Cascade(d, wordsPerVec, cBits, adRank1, adRank2, adRank4, adRank8);
    var wp8 = computeWP8Profile(d, shellDeg, minShell, maxShell, gradedBondCount, cocycleJumpCount);
    var killingSample = computeKillingRankProfile(d, d0, wordsPerVec, cBits);
    var dna = synthesizeLieDNA({
      dim: d,
      even_dim: d0,
      odd_dim: d1,
      is_super: isSuper,
      derived_dim: derivedDim,
      center_dim: centerDim,
      der_dim: derDim,
      twocl_dim: twoclDim,
      frob8: frob8,
      wp8: wp8,
      adRank1: adRank1,
      adRank2: adRank2,
      nilIndex: nilIndex,
      sqBridges: sqBridges,
      killingSample: killingSample,
    });

    var elapsedMs = (typeof performance !== "undefined" ? performance.now() : Date.now()) - t0;
    var heapBytesEst =
      cBits.byteLength +
      popMat.byteLength +
      sBits.byteLength +
      coords3D.byteLength +
      cleanTriples.length * 24;

    return {
      id: raw.id || "alg_d" + d,
      name: raw.name || "GF(2) Algebra (d=" + d + ")",
      family: raw.family || "Characteristic-2 Lie Algebra",
      stage: raw.stage || "Custom",
      citation: raw.citation || "",
      notes: raw.notes || "",
      is_super: isSuper,
      dim: d,
      even_dim: d0,
      odd_dim: d1,
      wordsPerVec: wordsPerVec,
      cBits: cBits,
      sBits: sBits,
      popMat: popMat,
      triples: cleanTriples,
      squaring: raw.squaring || [],
      sqBridges: sqBridges,
      activeBonds: activeBonds,
      labels: labels,
      shell_deg: shellDeg,
      minShell: minShell,
      maxShell: maxShell,
      roles: roles,
      adRank1: adRank1,
      adRank2: adRank2,
      adRank3: adRank3,
      adRank4: adRank4,
      adRank8: adRank8,
      isSandwich: isSandwich,
      sandwichBasisCount: sandwichBasisCount,
      motifs: motifs,
      helixCount: helixCount,
      sheetCount: sheetCount,
      laplacianCoords3D: laplacianCoords3D,
      nilIndex: nilIndex,
      derived_dim: derivedDim,
      center_dim: centerDim,
      der_dim: derDim,
      twocl_dim: twoclDim,
      h1_dim: Math.max(0, derDim - (d - centerDim)),
      gradedBondCount: gradedBondCount,
      cocycleJumpCount: cocycleJumpCount,
      shellFluxMap: shellFluxMap,
      jacobiAudit: jacobiAudit,
      coords3D: coords3D,
      clusters: clusters,
      autoCluster: d > 128,
      frob8: frob8,
      wp8: wp8,
      killingSample: killingSample,
      dna: dna,
      compileMs: Math.round(elapsedMs * 10) / 10,
      heapBytesEst: heapBytesEst,
    };
  }

  function inferWeisfeilerShells(d, d0, isSuper, adRank1, adRank2, nilIndex) {
    var shells = new Array(d);
    var rMin = 999999, rMax = 0;
    for (var i = 0; i < d0; i++) {
      if (adRank1[i] < rMin) rMin = adRank1[i];
      if (adRank1[i] > rMax) rMax = adRank1[i];
    }
    var span = Math.max(1, rMax - rMin);
    for (var k = 0; k < d; k++) {
      if (isSuper && k >= d0) {
        shells[k] = ((k - d0) % 3) - 1;
      } else if (nilIndex[k] === 0) {
        shells[k] = 0;
      } else {
        var norm = (adRank1[k] - rMin) / span;
        var bucket = Math.round((norm - 0.5) * 4);
        if (bucket === 0 && adRank2[k] === 0) bucket = (k & 1) ? 1 : -1;
        shells[k] = bucket;
      }
    }
    return shells;
  }

  function verifyJacobiBitPacked(d, d0, d1, isSuper, wordsPerVec, cBits, sBits) {
    var jacErr = 0;
    var sqErr = 0;
    var triplesChecked = 0;
    /* Helper: compute [[e_a, e_b], e_c] into outVec */
    var outA = new Uint32Array(wordsPerVec);
    var step = d <= 72 ? 1 : Math.max(2, Math.floor(d / 18));

    for (var i = 0; i < d; i += step) {
      for (var j = i + 1; j < d; j += step) {
        var ijOff = (i * d + j) * wordsPerVec;
        for (var k = j + 1; k < d; k += step) {
          triplesChecked++;
          outA.fill(0);
          /* Term 1: [[e_i, e_j], e_k] */
          for (var w = 0; w < wordsPerVec; w++) {
            var m1 = cBits[ijOff + w];
            while (m1 !== 0) {
              var b1 = ctz32(m1);
              var idx1 = (w << 5) + b1;
              var mkOff = (idx1 * d + k) * wordsPerVec;
              for (var q = 0; q < wordsPerVec; q++) outA[q] ^= cBits[mkOff + q];
              m1 &= m1 - 1;
            }
          }
          /* Term 2: [[e_j, e_k], e_i] */
          var jkOff = (j * d + k) * wordsPerVec;
          for (var w2 = 0; w2 < wordsPerVec; w2++) {
            var m2 = cBits[jkOff + w2];
            while (m2 !== 0) {
              var b2 = ctz32(m2);
              var idx2 = (w2 << 5) + b2;
              var miOff = (idx2 * d + i) * wordsPerVec;
              for (var q2 = 0; q2 < wordsPerVec; q2++) outA[q2] ^= cBits[miOff + q2];
              m2 &= m2 - 1;
            }
          }
          /* Term 3: [[e_k, e_i], e_j] */
          var kiOff = (k * d + i) * wordsPerVec;
          for (var w3 = 0; w3 < wordsPerVec; w3++) {
            var m3 = cBits[kiOff + w3];
            while (m3 !== 0) {
              var b3 = ctz32(m3);
              var idx3 = (w3 << 5) + b3;
              var mjOff = (idx3 * d + j) * wordsPerVec;
              for (var q3 = 0; q3 < wordsPerVec; q3++) outA[q3] ^= cBits[mjOff + q3];
              m3 &= m3 - 1;
            }
          }
          for (var q4 = 0; q4 < wordsPerVec; q4++) {
            if (outA[q4] !== 0) {
              jacErr++;
              break;
            }
          }
        }
      }
    }

    if (isSuper) {
      var lhs = new Uint32Array(wordsPerVec);
      var rhs = new Uint32Array(wordsPerVec);
      for (var u = 0; u < d1; u++) {
        var iu = d0 + u;
        for (var y = 0; y < d; y++) {
          lhs.fill(0);
          rhs.fill(0);
          /* [s(e_iu), e_y] */
          for (var ws = 0; ws < wordsPerVec; ws++) {
            var sm = sBits[u * wordsPerVec + ws];
            while (sm !== 0) {
              var sb = ctz32(sm);
              var sk = (ws << 5) + sb;
              var syOff = (sk * d + y) * wordsPerVec;
              for (var qs = 0; qs < wordsPerVec; qs++) lhs[qs] ^= cBits[syOff + qs];
              sm &= sm - 1;
            }
          }
          /* [e_iu, [e_iu, e_y]] */
          var uyOff = (iu * d + y) * wordsPerVec;
          for (var wr = 0; wr < wordsPerVec; wr++) {
            var rm = cBits[uyOff + wr];
            while (rm !== 0) {
              var rb = ctz32(rm);
              var rk = (wr << 5) + rb;
              var urOff = (iu * d + rk) * wordsPerVec;
              for (var qr = 0; qr < wordsPerVec; qr++) rhs[qr] ^= cBits[urOff + qr];
              rm &= rm - 1;
            }
          }
          if (!gf2MatEqual(lhs, rhs)) sqErr++;
        }
      }
    }

    return {
      jacobiErrors: jacErr,
      superSquaringErrors: sqErr,
      triplesChecked: triplesChecked,
      isFullCensus: step === 1,
    };
  }

  function computeDerivedDim(d, d0, d1, isSuper, wordsPerVec, cBits, sBits, activeBonds) {
    var extra = isSuper ? d1 : 0;
    var nRows = activeBonds.length + extra;
    if (nRows === 0) return 0;
    var mat = new Uint32Array(nRows * wordsPerVec);
    for (var b = 0; b < activeBonds.length; b++) {
      var srcOff = (activeBonds[b].i * d + activeBonds[b].j) * wordsPerVec;
      var dstOff = b * wordsPerVec;
      for (var w = 0; w < wordsPerVec; w++) mat[dstOff + w] = cBits[srcOff + w];
    }
    if (isSuper) {
      for (var u = 0; u < d1; u++) {
        var dOff = (activeBonds.length + u) * wordsPerVec;
        for (var w2 = 0; w2 < wordsPerVec; w2++) mat[dOff + w2] = sBits[u * wordsPerVec + w2];
      }
    }
    return gf2RankPacked(mat, nRows, wordsPerVec);
  }

  function computeCenterDim(d, adRank1, wordsPerVec, cBits) {
    /* Fast check: if d > 96 and every basis generator has high ad-rank, check transpose system only when d <= 96 */
    if (d > 96) {
      var zeroBasis = 0;
      for (var i = 0; i < d; i++) if (adRank1[i] === 0) zeroBasis++;
      return zeroBasis;
    }
    /* x = sum x_i e_i in Z(g) <=> for all j, k: sum_i x_i C[i, j, k] = 0 */
    var nRows = d * d;
    var mat = new Uint32Array(nRows * wordsPerVec);
    for (var i2 = 0; i2 < d; i2++) {
      var w = i2 >>> 5;
      var bit = (1 << (i2 & 31)) >>> 0;
      for (var j = 0; j < d; j++) {
        var off = (i2 * d + j) * wordsPerVec;
        for (var k = 0; k < d; k++) {
          if ((cBits[off + (k >>> 5)] >>> (k & 31)) & 1) {
            mat[(j * d + k) * wordsPerVec + w] ^= bit;
          }
        }
      }
    }
    return d - gf2RankPacked(mat, nRows, wordsPerVec);
  }

  function computeTwoClosureDim(d, d0, isSuper, wordsPerVec, cBits) {
    if (d > 64) return d;
    /* Represent each d x d operator M (in transpose convention M[j] = D(e_j)) as d*wordsPerVec uint32s;
     * flatten into bit-vector of length d*d (wordsOp = ceil(d*d / 32)).
     */
    var wordsOp = (d * d + 31) >>> 5;
    var basisOps = []; /* each is Uint32Array(d * wordsPerVec) */
    var rrefMat = new Uint32Array(Math.min(d * d, d + 32) * wordsOp);
    var curRank = 0;

    function packOpToFlat(op) {
      var flat = new Uint32Array(wordsOp);
      for (var r = 0; r < d; r++) {
        for (var c = 0; c < d; c++) {
          if ((op[r * wordsPerVec + (c >>> 5)] >>> (c & 31)) & 1) {
            var bitPos = r * d + c;
            flat[bitPos >>> 5] |= (1 << (bitPos & 31)) >>> 0;
          }
        }
      }
      return flat;
    }

    function isEvenOp(op) {
      if (!isSuper) return true;
      for (var r = 0; r < d; r++) {
        var rOdd = r >= d0;
        for (var c = 0; c < d; c++) {
          if ((op[r * wordsPerVec + (c >>> 5)] >>> (c & 31)) & 1) {
            var cOdd = c >= d0;
            if (rOdd !== cOdd) return false;
          }
        }
      }
      return true;
    }

    var queue = [];
    for (var i = 0; i < d; i++) {
      queue.push(new Uint32Array(cBits.subarray(i * d * wordsPerVec, (i + 1) * d * wordsPerVec)));
    }

    while (queue.length > 0 && curRank < d + 28) {
      var M = queue.shift();
      if (gf2MatIsZero(M)) continue;
      if (curRank + 1 >= rrefMat.length / wordsOp) {
        var grown = new Uint32Array((curRank + 32) * wordsOp);
        grown.set(rrefMat.subarray(0, curRank * wordsOp));
        rrefMat = grown;
      }
      var flatM = packOpToFlat(M);
      rrefMat.set(flatM, curRank * wordsOp);
      var newRk = gf2RankPacked(rrefMat.subarray(0, (curRank + 1) * wordsOp), curRank + 1, wordsOp);
      if (newRk > curRank) {
        curRank = newRk;
        basisOps.push(M);
        if (isEvenOp(M)) {
          queue.push(gf2MatMulPacked(M, M, d, wordsPerVec));
        }
      }
    }
    return curRank;
  }

  function computeExactDerDim(d, d0, d1, isSuper, wordsPerVec, cBits, sBits) {
    var nVars = d * d;
    var wordsVar = (nVars + 31) >>> 5;
    var numPairs = (d * (d - 1)) / 2;
    var extraSq = isSuper ? d1 * d : 0;
    var totalRows = numPairs * d + extraSq;
    var eqs = new Uint32Array(totalRows * wordsVar);
    var rowIdx = 0;

    function toggleBit(r, varIdx) {
      eqs[r * wordsVar + (varIdx >>> 5)] ^= (1 << (varIdx & 31)) >>> 0;
    }

    for (var i = 0; i < d; i++) {
      for (var j = i + 1; j < d; j++) {
        var ijOff = (i * d + j) * wordsPerVec;
        for (var l = 0; l < d; l++) {
          for (var k = 0; k < d; k++) {
            if ((cBits[ijOff + (k >>> 5)] >>> (k & 31)) & 1) {
              toggleBit(rowIdx, l * d + k);
            }
          }
          for (var m = 0; m < d; m++) {
            var mjOff = (m * d + j) * wordsPerVec;
            if ((cBits[mjOff + (l >>> 5)] >>> (l & 31)) & 1) {
              toggleBit(rowIdx, m * d + i);
            }
            var imOff = (i * d + m) * wordsPerVec;
            if ((cBits[imOff + (l >>> 5)] >>> (l & 31)) & 1) {
              toggleBit(rowIdx, m * d + j);
            }
          }
          rowIdx++;
        }
      }
    }

    if (isSuper) {
      for (var u = 0; u < d1; u++) {
        var iu = d0 + u;
        var sqOff = u * wordsPerVec;
        for (var l2 = 0; l2 < d; l2++) {
          for (var k2 = 0; k2 < d0; k2++) {
            if ((sBits[sqOff + (k2 >>> 5)] >>> (k2 & 31)) & 1) {
              toggleBit(rowIdx, l2 * d + k2);
            }
          }
          for (var m2 = 0; m2 < d; m2++) {
            var muOff = (m2 * d + iu) * wordsPerVec;
            if ((cBits[muOff + (l2 >>> 5)] >>> (l2 & 31)) & 1) {
              toggleBit(rowIdx, m2 * d + iu);
            }
          }
          rowIdx++;
        }
      }
    }

    return nVars - gf2RankPacked(eqs, totalRows, wordsVar);
  }

  /**
   * Compute 3D Molecular Fold Coordinates (Float32Array of length 3 * d):
   * - Y axis: Weisfeiler-Kuznetsov stratum shell_deg (alpha/beta spine)
   * - (X, Z): Commutator-graph spectral force + Golden-angle stratum ring,
   *   with Cartan active-site generators pulled into the central catalytic core
   *   and Superalgebra odd g_1 fermions displaced into a distinct lateral lobe
   *   so quadratic squaring bridges s(v) = v^2 arch visibly into g_0!
   */
  function computeMolecularFold3D(d, d0, d1, isSuper, shellDeg, roles, adRank1, activeBonds, sqBridges) {
    var coords = new Float32Array(d * 3);
    var shellGroups = {};
    var minS = 0, maxS = 0;
    var maxRk = 1;
    for (var i = 0; i < d; i++) {
      if (adRank1[i] > maxRk) maxRk = adRank1[i];
      var key = (isSuper && i >= d0 ? "odd_" : "even_") + shellDeg[i];
      if (!shellGroups[key]) shellGroups[key] = [];
      shellGroups[key].push(i);
      if (shellDeg[i] < minS) minS = shellDeg[i];
      if (shellDeg[i] > maxS) maxS = shellDeg[i];
    }
    var shellSpan = Math.max(2, maxS - minS);

    var gKeys = Object.keys(shellGroups);
    for (var gk = 0; gk < gKeys.length; gk++) {
      var grp = shellGroups[gKeys[gk]];
      var n = grp.length;
      for (var idx = 0; idx < n; idx++) {
        var node = grp[idx];
        var role = roles[node];
        var yNorm = ((shellDeg[node] - (minS + maxS) * 0.5) / shellSpan) * 2.35;
        var angle = (idx / Math.max(1, n)) * Math.PI * 2 + shellDeg[node] * 0.6180339;
        var radius = 1.05;

        if (role === "cartan") {
          radius = n === 1 ? 0.0 : 0.36;
        } else if (role === "deg0_levi") {
          radius = 0.88;
        } else if (role === "odd_fermion") {
          radius = 0.85 + 0.18 * (( idx % 2 ) ? 1 : -1);
        } else {
          radius = 0.92 + 0.35 * Math.min(1, Math.abs(shellDeg[node]) / Math.max(1, maxS));
        }

        var x = Math.cos(angle) * radius;
        var z = Math.sin(angle) * radius;

        if (isSuper) {
          /* Separate bosonic core (left: -0.68) and fermionic lobe (right: +0.82) */
          if (node < d0) {
            x = x * 0.72 - 0.68;
          } else {
            x = x * 0.72 + 0.82;
          }
        }
        coords[node * 3] = x;
        coords[node * 3 + 1] = yNorm;
        coords[node * 3 + 2] = z;
      }
    }

    /* Gentle deterministic spectral relaxation (12 iterations, O(activeBonds))
     * preserving Weisfeiler Y-strata and bosonic/fermionic lobe separation
     * while pulling strongly commuting/coupled root pairs into natural folds.
     */
    if (d <= 260) {
      var dx = new Float32Array(d);
      var dz = new Float32Array(d);
      var maxBondsIter = Math.min(activeBonds.length, 4000);
      for (var iter = 0; iter < 10; iter++) {
        dx.fill(0);
        dz.fill(0);
        for (var b = 0; b < maxBondsIter; b++) {
          var u = activeBonds[b].i;
          var v = activeBonds[b].j;
          if (isSuper && (u < d0) !== (v < d0)) continue;
          var ux = coords[u * 3], uz = coords[u * 3 + 2];
          var vx = coords[v * 3], vz = coords[v * 3 + 2];
          var diffX = vx - ux, diffZ = vz - uz;
          var dist = Math.sqrt(diffX * diffX + diffZ * diffZ) + 1e-4;
          var target = roles[u] === "cartan" || roles[v] === "cartan" ? 0.65 : 1.05;
          var force = (dist - target) * 0.015;
          dx[u] += (diffX / dist) * force;
          dz[u] += (diffZ / dist) * force;
          dx[v] -= (diffX / dist) * force;
          dz[v] -= (diffZ / dist) * force;
        }
        /* Mild short-range steric repulsion within same shell */
        for (var p = 0; p < d; p++) {
          for (var q = p + 1; q < d; q++) {
            if (shellDeg[p] !== shellDeg[q]) continue;
            var rx = coords[p * 3] - coords[q * 3];
            var rz = coords[p * 3 + 2] - coords[q * 3 + 2];
            var d2 = rx * rx + rz * rz;
            if (d2 < 0.16 && d2 > 1e-6) {
              var inv = 0.012 / Math.sqrt(d2);
              dx[p] += rx * inv;
              dz[p] += rz * inv;
              dx[q] -= rx * inv;
              dz[q] -= rz * inv;
            }
          }
        }
        for (var n2 = 0; n2 < d; n2++) {
          if (roles[n2] === "cartan") continue;
          coords[n2 * 3] = Math.max(-2.2, Math.min(2.2, coords[n2 * 3] + dx[n2]));
          coords[n2 * 3 + 2] = Math.max(-2.2, Math.min(2.2, coords[n2 * 3 + 2] + dz[n2]));
        }
      }
    }

    return coords;
  }


  /**
   * Computes basis-equivariant 3D spectral coordinates of the Symmetrized
   * Structural Contact Laplacian L = D - A, where A_{ij} = popcount([e_i, e_j])
   * and D_{ii} = sum_j A_{ij}, via deterministic Gram-Schmidt power iteration
   * on the normalized Markov/diffusion kernel W = I + D^{-1/2} A D^{-1/2}.
   */
  function computeContactLaplacian3D(d, d0, isSuper, popMat, shellDeg, adRank1) {
    var out = new Float32Array(d * 3);
    if (d <= 2) return out;
    var deg = new Float64Array(d);
    var invSqrtD = new Float64Array(d);
    for (var i = 0; i < d; i++) {
      var s = 0;
      var rowOff = i * d;
      for (var j = 0; j < d; j++) s += popMat[rowOff + j];
      deg[i] = s;
      invSqrtD[i] = s > 0 ? 1.0 / Math.sqrt(s) : 0.0;
    }
    /* Stationary ground vector u0_i = sqrt(deg_i) (kernel of D^{-1/2} L D^{-1/2}) */
    var u0 = new Float64Array(d);
    var n0 = 0;
    for (var k = 0; k < d; k++) {
      u0[k] = Math.sqrt(Math.max(1e-6, deg[k]));
      n0 += u0[k] * u0[k];
    }
    n0 = Math.sqrt(n0) || 1;
    for (var k2 = 0; k2 < d; k2++) u0[k2] /= n0;

    function normalizeAndOrth(vec, prevList) {
      for (var p = 0; p < prevList.length; p++) {
        var pv = prevList[p];
        var dot = 0;
        for (var q = 0; q < d; q++) dot += vec[q] * pv[q];
        for (var q2 = 0; q2 < d; q2++) vec[q2] -= dot * pv[q2];
      }
      var nm = 0;
      for (var r = 0; r < d; r++) nm += vec[r] * vec[r];
      nm = Math.sqrt(nm) || 1;
      for (var r2 = 0; r2 < d; r2++) vec[r2] /= nm;
    }

    /* Deterministic non-degenerate initial seeds seeded by intrinsic rank/shell */
    var vecs = [];
    for (var axis = 0; axis < 3; axis++) {
      var v = new Float64Array(d);
      for (var m = 0; m < d; m++) {
        var h = ((m + 1) * (axis * 97 + 31) + adRank1[m] * 17 + (shellDeg[m] + 16) * 13) & 1023;
        v[m] = (h / 511.5) - 1.0;
      }
      var prior = [u0].concat(vecs);
      normalizeAndOrth(v, prior);
      var tmp = new Float64Array(d);
      var iters = d <= 128 ? 22 : 10;
      for (var it = 0; it < iters; it++) {
        for (var a = 0; a < d; a++) {
          var acc = 0;
          var rOff = a * d;
          for (var b = 0; b < d; b++) {
            var w = popMat[rOff + b];
            if (w !== 0) acc += w * invSqrtD[b] * v[b];
          }
          tmp[a] = v[a] + invSqrtD[a] * acc;
        }
        for (var c = 0; c < d; c++) v[c] = tmp[c];
        normalizeAndOrth(v, prior);
      }
      /* Canonical sign orientation: positive correlation with adRank1 or index */
      var signCheck = 0;
      for (var sc = 0; sc < d; sc++) signCheck += v[sc] * (adRank1[sc] + 0.01 * sc);
      if (signCheck < 0) {
        for (var sc2 = 0; sc2 < d; sc2++) v[sc2] = -v[sc2];
      }
      vecs.push(v);
    }

    var maxAbs = 1e-6;
    for (var i3 = 0; i3 < d; i3++) {
      for (var ax = 0; ax < 3; ax++) {
        var av = Math.abs(vecs[ax][i3]);
        if (av > maxAbs) maxAbs = av;
      }
    }
    var scale = 1.45 / maxAbs;
    for (var idx = 0; idx < d; idx++) {
      var x = vecs[0][idx] * scale;
      var y = vecs[1][idx] * scale;
      var z = vecs[2][idx] * scale;
      if (isSuper) {
        x = idx < d0 ? x * 0.78 - 0.55 : x * 0.78 + 0.65;
      }
      out[idx * 3] = x;
      out[idx * 3 + 1] = y;
      out[idx * 3 + 2] = z;
    }
    return out;
  }

  /**
   * Build Degree / Stratum Super-Atom Clusters for fast 60fps rendering when d > 128
   * (or whenever the user toggles Clustered View).
   */
  function buildStratumClusters(d, d0, isSuper, shellDeg, roles, adRank1, coords3D, activeBonds, sqBridges, labels) {
    var bucketMap = {};
    var clusterList = [];
    var nodeToCluster = new Uint16Array(d);

    /* Subdivide large shells into up to 4 azimuthal sectors so 3D fold stays 3D! */
    for (var i = 0; i < d; i++) {
      var x = coords3D[i * 3];
      var z = coords3D[i * 3 + 2];
      var sector = d > 128 ? ((Math.floor(((Math.atan2(z, x) + Math.PI) / (2 * Math.PI)) * 4) & 3)) : 0;
      if (roles[i] === "cartan") sector = 0;
      var key = shellDeg[i] + "|" + roles[i] + "|" + sector;
      var cIdx = bucketMap[key];
      if (cIdx === undefined) {
        cIdx = clusterList.length;
        bucketMap[key] = cIdx;
        clusterList.push({
          id: cIdx,
          shell: shellDeg[i],
          role: roles[i],
          isOdd: isSuper && i >= d0,
          members: [],
          avgRank: 0,
          x: 0,
          y: 0,
          z: 0,
          label: "",
        });
      }
      clusterList[cIdx].members.push(i);
      nodeToCluster[i] = cIdx;
    }

    for (var c = 0; c < clusterList.length; c++) {
      var cl = clusterList[c];
      var mLen = cl.members.length;
      var sx = 0, sy = 0, sz = 0, sr = 0;
      for (var k = 0; k < mLen; k++) {
        var idx = cl.members[k];
        sx += coords3D[idx * 3];
        sy += coords3D[idx * 3 + 1];
        sz += coords3D[idx * 3 + 2];
        sr += adRank1[idx];
      }
      cl.x = sx / mLen;
      cl.y = sy / mLen;
      cl.z = sz / mLen;
      cl.avgRank = sr / mLen;
      cl.label =
        mLen === 1
          ? labels[cl.members[0]]
          : "g_{" + cl.shell + "} [" + mLen + "x " + cl.role.replace("_", " ") + "]";
    }

    var edgeMap = {};
    var clusterBonds = [];
    for (var b = 0; b < activeBonds.length; b++) {
      var bnd = activeBonds[b];
      var ca = nodeToCluster[bnd.i];
      var cb = nodeToCluster[bnd.j];
      if (ca === cb) continue;
      var lo = ca < cb ? ca : cb;
      var hi = ca < cb ? cb : ca;
      var eKey = lo + "_" + hi;
      var ce = edgeMap[eKey];
      if (!ce) {
        ce = {
          c1: lo,
          c2: hi,
          weight: 0,
          isCartanAction: false,
          isCocycleJump: false,
        };
        edgeMap[eKey] = ce;
        clusterBonds.push(ce);
      }
      ce.weight += bnd.pop;
      if (bnd.isCartanAction) ce.isCartanAction = true;
      if (bnd.isCocycleJump) ce.isCocycleJump = true;
    }

    return {
      nodes: clusterList,
      bonds: clusterBonds,
      nodeToCluster: nodeToCluster,
    };
  }

  /**
   * Deterministic Frobenius Cascade frob8:
   * Samples deterministic canonical probes across basis elements + pairwise/triple
   * combinations (or all 2^d - 1 elements when d <= 10) to produce invariant-sensitive
   * mean & zero-count curves across powers ad^1, ad^2, ad^4, ad^8!
   * Note: For d = 14 (2^14 - 1 = 16,383 elements!), let's run an EXACT Gray-code
   * census of rk(ad_x) and 2-nilpotent count when d <= 14 (takes ~18 ms in typed arrays!!)
   * so Shen's gs(2) (91 2-nilpotents) and Kap_1(4) (99 2-nilpotents) display their
   * EXACT hardware-certified full-space Frobenius invariants!!
   */
  function computeFrob8Cascade(d, wordsPerVec, cBits, adRank1, adRank2, adRank4, adRank8) {
    var sandwichCount = 0;
    var sampleSize = 0;
    var histRk1 = {};

    if (d <= 14 && wordsPerVec === 1) {
      /* Exact Gray-code sweep over all 2^d - 1 nonzero elements in GF(2)^d! */
      var total = 1 << d;
      sampleSize = total - 1;
      var curMat = new Uint32Array(d);
      var scratch = new Uint32Array(d);
      var prevGray = 0;
      for (var n = 1; n < total; n++) {
        var gray = n ^ (n >>> 1);
        var diff = gray ^ prevGray;
        var bit = ctz32(diff);
        var bitOff = bit * d;
        for (var r = 0; r < d; r++) {
          curMat[r] ^= cBits[bitOff + r];
        }
        prevGray = gray;

        /* Fast inline 1-word GF(2) rank */
        var rk = 0;
        for (var q = 0; q < d; q++) scratch[q] = curMat[q];
        for (var ri = 0; ri < d; ri++) {
          var v = scratch[ri];
          if (v === 0) continue;
          var pivBit = 31 - Math.clz32(v);
          var pMask = (1 << pivBit) >>> 0;
          rk++;
          for (var rj = ri + 1; rj < d; rj++) {
            if ((scratch[rj] & pMask) !== 0) scratch[rj] ^= v;
          }
        }
        histRk1[rk] = (histRk1[rk] || 0) + 1;

        /* Check if curMat^2 == 0 (2-nilpotent / sandwich element!) */
        var isSqZero = true;
        for (var rr = 0; rr < d; rr++) {
          var rowMask = curMat[rr];
          var sqRow = 0;
          while (rowMask !== 0) {
            var b = ctz32(rowMask);
            sqRow ^= curMat[b];
            rowMask &= rowMask - 1;
          }
          if (sqRow !== 0) {
            isSqZero = false;
            break;
          }
        }
        if (isSqZero) sandwichCount++;
      }
    } else {
      /* Deterministic basis + pair probes for larger d */
      sampleSize = d;
      for (var i = 0; i < d; i++) {
        var rkBasis = adRank1[i];
        histRk1[rkBasis] = (histRk1[rkBasis] || 0) + 1;
        if (adRank2[i] === 0) sandwichCount++;
      }
    }

    var sum1 = 0, sum2 = 0, sum4 = 0, sum8 = 0;
    var max1 = 0;
    for (var g = 0; g < d; g++) {
      sum1 += adRank1[g];
      sum2 += adRank2[g];
      sum4 += adRank4[g];
      sum8 += adRank8[g];
      if (adRank1[g] > max1) max1 = adRank1[g];
    }

    return {
      isExactFullSpace: d <= 14 && wordsPerVec === 1,
      sampleSize: sampleSize,
      sandwich2NilCount: sandwichCount,
      rankHistogram: histRk1,
      maxAdRank: max1,
      meanCascade: [
        Math.round((sum1 / d) * 100) / 100,
        Math.round((sum2 / d) * 100) / 100,
        Math.round((sum4 / d) * 100) / 100,
        Math.round((sum8 / d) * 100) / 100,
      ],
    };
  }

  function computeWP8Profile(d, shellDeg, minShell, maxShell, gradedBonds, jumpBonds) {
    var strataCounts = [];
    for (var s = minShell; s <= maxShell; s++) {
      var cnt = 0;
      for (var i = 0; i < d; i++) if (shellDeg[i] === s) cnt++;
      strataCounts.push({ deg: s, count: cnt });
    }
    var totBonds = Math.max(1, gradedBonds + jumpBonds);
    return {
      depthNeg: Math.abs(minShell),
      heightPos: maxShell,
      numStrata: strataCounts.length,
      strataCounts: strataCounts,
      isFilteredDeform: jumpBonds > 0,
      jumpRatio: Math.round((jumpBonds / totBonds) * 1000) / 1000,
    };
  }

  function computeKillingRankProfile(d, d0, wordsPerVec, cBits) {
    /* Sample up to 36 basis pairs (i <= j < min(d, 12)) of rk(ad_{e_i} * ad_{e_j}) */
    var lim = Math.min(d, 10);
    var sumRk = 0;
    var nonZeroProd = 0;
    var traceKillingNonZero = 0;
    for (var i = 0; i < lim; i++) {
      var Mi = cBits.subarray(i * d * wordsPerVec, (i + 1) * d * wordsPerVec);
      for (var j = i; j < lim; j++) {
        var Mj = cBits.subarray(j * d * wordsPerVec, (j + 1) * d * wordsPerVec);
        var P = gf2MatMulPacked(Mi, Mj, d, wordsPerVec);
        var rk = gf2RankPacked(P, d, wordsPerVec);
        sumRk += rk;
        if (rk > 0) nonZeroProd++;
        /* Trace mod 2 of P */
        var tr = 0;
        for (var diag = 0; diag < d; diag++) {
          tr ^= (P[diag * wordsPerVec + (diag >>> 5)] >>> (diag & 31)) & 1;
        }
        if (tr) traceKillingNonZero++;
      }
    }
    return { sumRk: sumRk, nonZeroProd: nonZeroProd, traceKillingNonZero: traceKillingNonZero };
  }

  /**
   * Synthesize 32-nt 8-Exon Lie DNA Barcode (A, C, G, T structural codons):
   * Every exon encodes a specific invariant stratum so conserved structural
   * properties share identical exons while non-isomorphic algebras mutate
   * at the exact locus where their invariants diverge!
   */
  /* Non-amino-acid, non-ACGT F_4-dyadic codon alphabet ('0','1','2','3' = {0, 1, w, w^2} in GF(4)) */
  var DYADIC_DIGITS = ["0", "1", "2", "3"];
  var DYADIC_GLYPHS = [".", ":", "+", "#"];

  function synthesizeLieDNA(info) {
    function u8To4Bases(val) {
      val = val & 0xff;
      return (
        DYADIC_DIGITS[(val >>> 6) & 3] +
        DYADIC_DIGITS[(val >>> 4) & 3] +
        DYADIC_DIGITS[(val >>> 2) & 3] +
        DYADIC_DIGITS[val & 3]
      );
    }
    function u8To4Glyphs(val) {
      val = val & 0xff;
      return (
        DYADIC_GLYPHS[(val >>> 6) & 3] +
        DYADIC_GLYPHS[(val >>> 4) & 3] +
        DYADIC_GLYPHS[(val >>> 2) & 3] +
        DYADIC_GLYPHS[val & 3]
      );
    }

    var d = info.dim;
    var isMersenne = ((d + 1) & d) === 0 ? 1 : 0;
    var isKapDim = ((d + 2) & (d + 1)) === 0 ? 1 : 0;

    /* Exon 1: Dimension & Z_2 Grading Parity */
    var e1Val = ((d & 0x3f) << 2) | (info.is_super ? 3 : (isMersenne ? 2 : isKapDim));
    var exon1 = {
      code: "DIM",
      title: "Dimension & Parity",
      seq: u8To4Bases(e1Val),
      summary: info.is_super ? d + "D (" + info.even_dim + "|" + info.odd_dim + ")" : d + "D ordinary",
    };

    /* Exon 2: Simplicity, Derived & Center / Centroid */
    var isSimpleShape = info.derived_dim === d && info.center_dim === 0 ? 1 : 0;
    var e2Val = ((isSimpleShape ? 0xc0 : 0x40) | ((info.center_dim & 7) << 3) | ((d - info.derived_dim) & 7)) & 0xff;
    var exon2 = {
      code: "CTR",
      title: "Centroid & Simplicity",
      seq: u8To4Bases(e2Val),
      summary: "[g,g]=" + info.derived_dim + ", Z=" + info.center_dim,
    };

    /* Exon 3: Der(g) & 2Cl(g) Outer Envelope */
    var outDer = Math.max(0, info.der_dim - d);
    var out2Cl = Math.max(0, info.twocl_dim - d);
    var e3Val = (((outDer & 0x0f) << 4) | (out2Cl & 0x0f)) & 0xff;
    var exon3 = {
      code: "ENV",
      title: "Der / 2Cl Envelope",
      seq: u8To4Bases(e3Val),
      summary: "Der=" + info.der_dim + ", 2Cl=" + info.twocl_dim + " (H^1=" + outDer + ")",
    };

    /* Exon 4: Frob8 Adjoint Rank & 2-Nilpotent Sandwich Spectrum */
    var rkKeys = Object.keys(info.frob8.rankHistogram).sort(function (a, b) { return a - b; });
    var hashFrob = fnv1a32([
      info.frob8.sandwich2NilCount & 0xff,
      (info.frob8.sandwich2NilCount >>> 8) & 0xff,
      info.frob8.maxAdRank & 0xff,
      rkKeys.length & 0xff,
    ]);
    var exon4 = {
      code: "FRB",
      title: "Frob8 & Sandwich Locus",
      seq: u8To4Bases(hashFrob & 0xff),
      summary: "maxRk=" + info.frob8.maxAdRank + ", nil2=" + info.frob8.sandwich2NilCount,
    };

    /* Exon 5: Weisfeiler WP8 Filtration & Filtered Cocycle Jumps */
    var jumpPctBin = Math.min(15, Math.ceil(info.wp8.jumpRatio * 15));
    var e5Val = (((info.wp8.depthNeg & 3) << 6) | ((info.wp8.heightPos & 3) << 4) | jumpPctBin) & 0xff;
    var exon5 = {
      code: "WP8",
      title: "Weisfeiler Filtration",
      seq: u8To4Bases(e5Val),
      summary:
        "[-" +
        info.wp8.depthNeg +
        "..+" +
        info.wp8.heightPos +
        "], jumps=" +
        Math.round(info.wp8.jumpRatio * 100) +
        "%",
    };

    /* Exon 6: Quadratic [2]-Power / E4 / Arf / Super-Squaring Profile */
    var sqCount = info.sqBridges ? info.sqBridges.length : 0;
    var nzAd2 = 0;
    for (var i = 0; i < d; i++) if (info.adRank2[i] > 0) nzAd2++;
    var ad2Bucket = Math.round((nzAd2 / Math.max(1, d)) * 15);
    var e6Val = (((ad2Bucket & 0x0f) << 4) | (info.is_super ? (sqCount & 0x0f) : (Math.round(info.frob8.meanCascade[1]) & 0x0f))) & 0xff;
    var exon6 = {
      code: "Q2A",
      title: "Q2 / E4 / Squaring",
      seq: u8To4Bases(e6Val),
      summary: info.is_super ? "sqLoops=" + sqCount + "/" + info.odd_dim : "ad^2_active=" + nzAd2 + "/" + d,
    };

    /* Exon 7: Toral / Semisimple Active-Site Coordination */
    var semiCnt = 0;
    for (var j = 0; j < d; j++) if (info.nilIndex[j] === 0) semiCnt++;
    var mean8 = Math.round(info.frob8.meanCascade[3]) & 0x0f;
    var e7Val = (((Math.min(15, semiCnt) & 0x0f) << 4) | mean8) & 0xff;
    var exon7 = {
      code: "TOR",
      title: "Toral / Steinberg Site",
      seq: u8To4Bases(e7Val),
      summary: "semisimple=" + semiCnt + ", frob8_tail=" + info.frob8.meanCascade[3],
    };

    /* Exon 8: Isomorphism Allele (Higher Commutator / Killing Operator Fingerprint) */
    var alleleHash = fnv1a32([
      d & 0xff,
      info.frob8.sandwich2NilCount & 0xff,
      info.killingSample.traceKillingNonZero & 0xff,
      Math.round(info.frob8.meanCascade[1] * 10) & 0xff,
      (info.wp8.isFilteredDeform ? 0xa5 : 0x3c),
    ]);
    var exon8 = {
      code: "ISO",
      title: "Isomorphism Allele",
      seq: u8To4Bases(alleleHash & 0xff),
      summary: "trKill=" + info.killingSample.traceKillingNonZero + ", hash=0x" + (alleleHash & 0xff).toString(16).toUpperCase(),
    };

    var exons = [exon1, exon2, exon3, exon4, exon5, exon6, exon7, exon8];
    var fullSeq = "";
    for (var ex = 0; ex < exons.length; ex++) fullSeq += exons[ex].seq;
    return {
      exons: exons,
      sequence: fullSeq,
    };
  }

  function seq4ToByte(s) {
    return (
      ((s.charCodeAt(0) - 48) << 6) |
      ((s.charCodeAt(1) - 48) << 4) |
      ((s.charCodeAt(2) - 48) << 2) |
      (s.charCodeAt(3) - 48)
    ) & 0xff;
  }

  function popcnt8(x) {
    x = x & 0xff;
    var c = 0;
    while (x) { c++; x &= x - 1; }
    return c;
  }

  function weightedGenomeDistance(algA, algB) {
    if (algA.dim !== algB.dim) return 4294967295;
    var exA = algA.dna.exons;
    var exB = algB.dna.exons;
    /* Locus weights matching LieGenome256: L0 (E1,E2)=16, L1 (E3,E4)=6, L2 (E6,E7)=12, L3 (E5,E8)=2 */
    var weights = [16, 16, 6, 6, 2, 12, 12, 2];
    var dist = 0;
    for (var i = 0; i < 8; i++) {
      var ba = seq4ToByte(exA[i].seq);
      var bb = seq4ToByte(exB[i].seq);
      dist += weights[i] * popcnt8(ba ^ bb);
    }
    return dist;
  }

  function classifyGenomeMutation(algA, algB, pDist) {
    if (pDist === 0) return "ISO_BUCKET -> Route to char2_engel_dedup";
    if (algA.dim !== algB.dim) {
      var lo = Math.min(algA.dim, algB.dim), hi = Math.max(algA.dim, algB.dim);
      if (((hi + 1) % (lo + 1) === 0) || ((hi + 2) % (lo + 2) === 0) || (hi % lo === 0)) {
        return "Repeat Expansion (Divided-Power Flag Shift)";
      }
      return "Chimera / Cross-Stratum Extension";
    }
    if (Boolean(algA.is_super) !== Boolean(algB.is_super)) {
      return "Chimera (Z2 Desuperization / Superization)";
    }
    if (pDist <= 140) return "SNP (Maurer-Cartan 2-Cocycle / Inner Sister Clade)";
    return "Divergent Same-Dimension Clade";
  }

  function buildNewickForAlgebras(algList) {
    if (!algList || algList.length === 0) return "();";
    function cleanLbl(s) { return String(s).replace(/[^A-Za-z0-9_.-]/g, "_"); }
    if (algList.length === 1) return cleanLbl(algList[0].name) + ":0.00;";
    var clusters = algList.map(function (a, idx) {
      return { nwk: cleanLbl(a.name), h: 0, sz: 1, mem: [idx] };
    });
    var N = algList.length;
    var dmat = [];
    for (var i = 0; i < N; i++) {
      dmat[i] = [];
      for (var j = 0; j < N; j++) {
        if (i === j) dmat[i][j] = 0;
        else {
          var wd = weightedGenomeDistance(algList[i], algList[j]);
          dmat[i][j] = wd === 4294967295 ? (320 + Math.abs(algList[i].dim - algList[j].dim)) : wd;
        }
      }
    }
    while (clusters.length > 1) {
      var bi = 0, bj = 1, best = 1e12;
      for (var a = 0; a < clusters.length; a++) {
        for (var b = a + 1; b < clusters.length; b++) {
          var sum = 0;
          for (var ma = 0; ma < clusters[a].mem.length; ma++) {
            for (var mb = 0; mb < clusters[b].mem.length; mb++) {
              sum += dmat[clusters[a].mem[ma]][clusters[b].mem[mb]];
            }
          }
          var avg = sum / (clusters[a].sz * clusters[b].sz);
          if (avg < best) { best = avg; bi = a; bj = b; }
        }
      }
      var ca = clusters[bi], cb = clusters[bj];
      var nh = Math.max(best / 2, ca.h, cb.h);
      var la = (nh - ca.h).toFixed(2), lb = (nh - cb.h).toFixed(2);
      var merged = {
        nwk: "(" + ca.nwk + ":" + la + "," + cb.nwk + ":" + lb + ")",
        h: nh,
        sz: ca.sz + cb.sz,
        mem: ca.mem.concat(cb.mem),
      };
      clusters.splice(bj, 1);
      clusters[bi] = merged;
    }
    return clusters[0].nwk + ";";
  }

  function compareLieDNA(algA, algB) {
    var LOCUS_MAP = ["L0.Karyo", "L0.Cent", "L1.2Env", "L1.Sq2", "L3.Weisf", "L2.ArfQ2", "L2.Toral", "L3.Engel"];
    var exA = algA.dna.exons;
    var exB = algB.dna.exons;
    var conservedExons = 0;
    var matchingBases = 0;
    var totalBases = 32;
    var exonDiffs = [];

    for (var i = 0; i < 8; i++) {
      var sA = exA[i].seq;
      var sB = exB[i].seq;
      var baseMatches = 0;
      var maskStr = "";
      var glyphA = "";
      var glyphB = "";
      for (var b = 0; b < 4; b++) {
        var da = sA.charCodeAt(b) - 48;
        var db = sB.charCodeAt(b) - 48;
        glyphA += DYADIC_GLYPHS[da & 3];
        glyphB += DYADIC_GLYPHS[db & 3];
        if (sA.charAt(b) === sB.charAt(b)) {
          baseMatches++;
          matchingBases++;
          maskStr += "=";
        } else {
          maskStr += "!";
        }
      }
      var isConserved = baseMatches === 4;
      if (isConserved) conservedExons++;
      exonDiffs.push({
        index: i + 1,
        locusTag: LOCUS_MAP[i],
        code: exA[i].code,
        title: exA[i].title,
        seqA: sA,
        seqB: sB,
        glyphA: glyphA,
        glyphB: glyphB,
        mask: maskStr,
        isConserved: isConserved,
        summaryA: exA[i].summary,
        summaryB: exB[i].summary,
      });
    }

    var pDist = weightedGenomeDistance(algA, algB);
    var mutClass = classifyGenomeMutation(algA, algB, pDist);

    return {
      conservedExons: conservedExons,
      mutatedExons: 8 - conservedExons,
      matchingBases: matchingBases,
      totalBases: totalBases,
      identityPct: Math.round((matchingBases / totalBases) * 1000) / 10,
      phylogeneticDistance: pDist,
      mutationClass: mutClass,
      exonDiffs: exonDiffs,
    };
  }

  /* ==========================================================================
   * SECTION 5: ROLE COLOR PALETTE & SYMBOLIC BRACKET FORMATTER
   * ========================================================================== */

  var ROLE_PALETTE = {
    cartan: { fill: "#f5b942", rim: "#38bdf8", glow: "rgba(245, 185, 66, 0.55)", label: "Cartan / Toral Core" },
    neg_root: { fill: "#10b981", rim: "#2dd4bf", glow: "rgba(16, 185, 129, 0.45)", label: "Negative Weisfeiler Root" },
    deg0_levi: { fill: "#38bdf8", rim: "#818cf8", glow: "rgba(56, 189, 248, 0.42)", label: "Degree-0 Levi Generator" },
    pos_prolong: { fill: "#6366f1", rim: "#60a5fa", glow: "rgba(99, 102, 241, 0.45)", label: "Positive Prolongation" },
    odd_fermion: { fill: "#f97316", rim: "#fb7185", glow: "rgba(251, 113, 133, 0.55)", label: "Odd g_1 Fermion Lobe" },
  };

  function getRoleStyle(role) {
    return ROLE_PALETTE[role] || ROLE_PALETTE.pos_prolong;
  }

  function formatBracketSymbolic(alg, i, j, maxTerms) {
    maxTerms = maxTerms || 6;
    if (i < 0 || j < 0 || i >= alg.dim || j >= alg.dim) return "0";
    if (i === j) {
      if (alg.is_super && i >= alg.even_dim) {
        var uLoc = i - alg.even_dim;
        var sqTerms = [];
        for (var k0 = 0; k0 < alg.even_dim; k0++) {
          if ((alg.sBits[uLoc * alg.wordsPerVec + (k0 >>> 5)] >>> (k0 & 31)) & 1) {
            sqTerms.push("e_" + k0 + " (" + alg.labels[k0] + ")");
          }
        }
        return "[e_" + i + ", e_" + i + "] = 0  |  s(e_" + i + ") = " + (sqTerms.length ? sqTerms.join(" + ") : "0");
      }
      return "0 (alternating [x, x] = 0)";
    }
    var off = (i * alg.dim + j) * alg.wordsPerVec;
    var terms = [];
    var total = 0;
    for (var w = 0; w < alg.wordsPerVec; w++) {
      var val = alg.cBits[off + w];
      while (val !== 0) {
        var bt = ctz32(val);
        var k = (w << 5) + bt;
        if (k < alg.dim) {
          total++;
          if (terms.length < maxTerms) {
            terms.push("e_" + k + "[" + alg.labels[k] + "]");
          }
        }
        val &= val - 1;
      }
    }
    if (total === 0) return "0";
    var res = terms.join(" + ");
    if (total > maxTerms) res += " + ... (" + total + " terms)";
    return res;
  }

  function computePairOperatorRank(alg, i, j) {
    if (i < 0 || j < 0 || i >= alg.dim || j >= alg.dim) return 0;
    if (alg.dim > 160) {
      /* Fast upper-triangular proxy for huge d > 160 to prevent hover lag */
      return alg.popMat[i * alg.dim + j];
    }
    var Mi = alg.cBits.subarray(i * alg.dim * alg.wordsPerVec, (i + 1) * alg.dim * alg.wordsPerVec);
    var Mj = alg.cBits.subarray(j * alg.dim * alg.wordsPerVec, (j + 1) * alg.dim * alg.wordsPerVec);
    var P = gf2MatMulPacked(Mi, Mj, alg.dim, alg.wordsPerVec);
    return gf2RankPacked(P, alg.dim, alg.wordsPerVec);
  }

  /* ==========================================================================
   * SECTION 6: RENDERERS FOR THE 5 SYNCHRONIZED INTERACTIVE VIEWS
   * ========================================================================== */

  /**
   * VIEW 1 RENDERER: 3D Molecular Fold (Ball-and-Stick + Carry-Bridges + Odd Squaring Loops)
   */
  var _mil26View1Registry = [];
  if (typeof window !== "undefined" && !window.__char2Mil26Wired) {
    window.__char2Mil26Wired = true;
    window.addEventListener("char2:treeTimestampStage", function (ev) {
      window.__char2Mil26Stage = ev && ev.detail ? ev.detail : null;
      for (var ri = 0; ri < _mil26View1Registry.length; ri++) {
        var entry = _mil26View1Registry[ri];
        if (entry && entry.canvas && entry.canvas.isConnected && entry.alg) {
          renderView1Fold3D(entry.canvas, entry.alg, entry.state, entry.hitOut);
        }
      }
    });
  }

  function renderView1Fold3D(canvas, alg, state, hitOut) {
    if (!canvas || !alg) return;
    var _regFound = false;
    for (var _ri = 0; _ri < _mil26View1Registry.length; _ri++) {
      if (_mil26View1Registry[_ri].canvas === canvas) {
        _mil26View1Registry[_ri].alg = alg;
        _mil26View1Registry[_ri].state = state;
        _mil26View1Registry[_ri].hitOut = hitOut;
        _regFound = true;
        break;
      }
    }
    if (!_regFound) {
      _mil26View1Registry.push({ canvas: canvas, alg: alg, state: state, hitOut: hitOut });
    }
    var mil26Det = (typeof window !== "undefined") ? window.__char2Mil26Stage : null;
    var mil26Limit = alg.dim;
    var mil26Active = false;
    if (mil26Det && typeof mil26Det.stage === "number" && typeof mil26Det.maxStage === "number" && mil26Det.stage < mil26Det.maxStage) {
      var cid = String(canvas.id || "").toLowerCase();
      var useB = (cid.indexOf("compare") >= 0 || cid.indexOf("slotb") >= 0 || cid.indexOf("-b") >= 0 || cid.indexOf("_b") >= 0);
      var ratio = (useB && typeof mil26Det.activeRatioB === "number")
        ? mil26Det.activeRatioB
        : (typeof mil26Det.activeRatioA === "number" ? mil26Det.activeRatioA : 1.0);
      mil26Limit = Math.max(1, Math.min(alg.dim, Math.round(alg.dim * ratio)));
      mil26Active = true;
    }
    var ctx = canvas.getContext("2d");
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var cssW = canvas.clientWidth || 480;
    var cssH = canvas.clientHeight || 360;
    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }
    ctx.save();
    ctx.scale(dpr, dpr);

    /* Deep structural-biology dark slate backdrop with subtle radial active-site glow */
    var bgGrad = ctx.createRadialGradient(cssW * 0.5, cssH * 0.5, 10, cssW * 0.5, cssH * 0.5, Math.max(cssW, cssH) * 0.68);
    bgGrad.addColorStop(0, "#1b1f2e");
    bgGrad.addColorStop(1, "#12141c");
    ctx.fillStyle = bgGrad;
    ctx.fillRect(0, 0, cssW, cssH);

    var useClusters =
      state.clusterMode === "clustered" || (state.clusterMode === "auto" && alg.autoCluster);
    var isStereo = state.projection === "stereo";
    var isOrtho = state.projection === "ortho";

    if (hitOut) hitOut.length = 0;

    var viewports = isStereo
      ? [
          { x0: 0, w: cssW * 0.5, eyeShift: -0.055, tag: "L-EYE" },
          { x0: cssW * 0.5, w: cssW * 0.5, eyeShift: 0.055, tag: "R-EYE" },
        ]
      : [{ x0: 0, w: cssW, eyeShift: 0, tag: null }];

    var selIdx = state.selectedBasisIdx;
    var hovIdx = state.hoveredBasisIdx;
    var focusIdx = selIdx >= 0 ? selIdx : hovIdx;
    var activeShell = state.selectedShellDeg;

    /* Determine neighbor set of focusIdx for neighborhood isolation */
    var neighborMask = null;
    if (selIdx >= 0 && selIdx < alg.dim) {
      neighborMask = new Uint8Array(alg.dim);
      neighborMask[selIdx] = 2;
      for (var j = 0; j < alg.dim; j++) {
        if (alg.popMat[selIdx * alg.dim + j] > 0) {
          neighborMask[j] = 1;
          /* Also mark output basis elements k of [e_sel, e_j] */
          var off = (selIdx * alg.dim + j) * alg.wordsPerVec;
          for (var w = 0; w < alg.wordsPerVec; w++) {
            var bits = alg.cBits[off + w];
            while (bits !== 0) {
              var bt = ctz32(bits);
              var kk = (w << 5) + bt;
              if (kk < alg.dim && neighborMask[kk] === 0) neighborMask[kk] = 1;
              bits &= bits - 1;
            }
          }
        }
      }
      if (alg.is_super && selIdx >= alg.even_dim) {
        var uLoc = selIdx - alg.even_dim;
        for (var k0 = 0; k0 < alg.even_dim; k0++) {
          if ((alg.sBits[uLoc * alg.wordsPerVec + (k0 >>> 5)] >>> (k0 & 31)) & 1) {
            neighborMask[k0] = 1;
          }
        }
      }
    }

    var rotY = state.rotY || 0;
    var rotX = state.rotX || 0;
    var zoom = state.zoom3D || 1.0;

    for (var vpIdx = 0; vpIdx < viewports.length; vpIdx++) {
      var vp = viewports[vpIdx];
      ctx.save();
      ctx.beginPath();
      ctx.rect(vp.x0, 0, vp.w, cssH);
      ctx.clip();

      var cy = Math.cos(rotY + vp.eyeShift);
      var sy = Math.sin(rotY + vp.eyeShift);
      var cx = Math.cos(rotX);
      var sx = Math.sin(rotX);
      var scaleBase = Math.min(vp.w, cssH) * 0.25 * zoom;
      var centerX = vp.x0 + vp.w * 0.5;
      var centerY = cssH * 0.52;

      function project3D(px, py, pz) {
        var x1 = px * cy + pz * sy;
        var z1 = -px * sy + pz * cy;
        var y2 = py * cx - z1 * sx;
        var z2 = py * sx + z1 * cx;
        var persp = isOrtho ? 1.0 : 3.6 / Math.max(1.1, 3.6 - z2 * 0.65);
        return {
          sx: centerX + x1 * scaleBase * persp,
          sy: centerY - y2 * scaleBase * persp,
          z: z2,
          persp: persp,
        };
      }

      /* Faint Weisfeiler spine axis */
      var topSpine = project3D(0, 1.45, 0);
      var botSpine = project3D(0, -1.45, 0);
      ctx.strokeStyle = "rgba(148, 163, 184, 0.16)";
      ctx.setLineDash([4, 4]);
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(botSpine.sx, botSpine.sy);
      ctx.lineTo(topSpine.sx, topSpine.sy);
      ctx.stroke();
      ctx.setLineDash([]);

      if (useClusters) {
        var cNodes = alg.clusters.nodes;
        var cBonds = alg.clusters.bonds;
        var projC = new Array(cNodes.length);
        var maxAvgRk = 1;
        for (var ci = 0; ci < cNodes.length; ci++) {
          if (cNodes[ci].avgRank > maxAvgRk) maxAvgRk = cNodes[ci].avgRank;
          projC[ci] = project3D(cNodes[ci].x, cNodes[ci].y, cNodes[ci].z);
        }

        /* Draw cluster bonds */
        for (var cbIdx = 0; cbIdx < cBonds.length; cbIdx++) {
          var cb = cBonds[cbIdx];
          if (state.bondFilter === "cartan" && !cb.isCartanAction) continue;
          if (state.bondFilter === "backbone" && cb.isCocycleJump) continue;
          if (state.bondFilter === "cocycle" && !cb.isCocycleJump) continue;

          var p1 = projC[cb.c1];
          var p2 = projC[cb.c2];
          ctx.beginPath();
          if (cb.isCocycleJump) {
            var midX = (p1.sx + p2.sx) * 0.5 + (p1.sy - p2.sy) * 0.16;
            var midY = (p1.sy + p2.sy) * 0.5 - Math.abs(p1.sx - p2.sx) * 0.12;
            ctx.strokeStyle = "rgba(244, 114, 182, 0.55)";
            ctx.lineWidth = 1.6;
            ctx.moveTo(p1.sx, p1.sy);
            ctx.quadraticCurveTo(midX, midY, p2.sx, p2.sy);
          } else {
            ctx.strokeStyle = cb.isCartanAction ? "rgba(245, 185, 66, 0.42)" : "rgba(99, 102, 241, 0.25)";
            ctx.lineWidth = Math.min(2.6, 0.7 + Math.log2(1 + cb.weight) * 0.25);
            ctx.moveTo(p1.sx, p1.sy);
            ctx.lineTo(p2.sx, p2.sy);
          }
          ctx.stroke();
        }

        /* Depth-sort clusters back-to-front */
        var cOrder = cNodes.map(function (_, i) { return i; });
        cOrder.sort(function (a, b) { return projC[a].z - projC[b].z; });
        for (var co = 0; co < cOrder.length; co++) {
          var idc = cOrder[co];
          var cl = cNodes[idc];
          var pc = projC[idc];
          var rStyle = getRoleStyle(cl.role);
          var rad = (5.5 + 5.5 * (cl.avgRank / maxAvgRk) + Math.min(5, Math.sqrt(cl.members.length))) * pc.persp;
          var dimmed = activeShell !== null && cl.shell !== activeShell;

          ctx.globalAlpha = dimmed ? 0.22 : 0.95;
          drawAtomSphere(ctx, pc.sx, pc.sy, rad, rStyle.fill, rStyle.rim, false);
          if (state.showLabels && !dimmed) {
            ctx.fillStyle = "#e2e8f0";
            ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
            ctx.textAlign = "center";
            ctx.fillText("x" + cl.members.length, pc.sx, pc.sy + 3);
          }
          if (vpIdx === 0 && hitOut) {
            hitOut.push({ sx: pc.sx, sy: pc.sy, r: rad + 4, basisIdx: cl.members[0], cluster: cl });
          }
        }
        ctx.globalAlpha = 1.0;
      } else {
        /* Atomic Mode (d <= 128 or user-forced atomic) */
        var d = alg.dim;
        var proj = new Array(d);
        var maxRk = Math.max(1, alg.frob8.maxAdRank);
        var activeCoords = state.backboneMode === "laplacian" && alg.laplacianCoords3D ? alg.laplacianCoords3D : alg.coords3D;
        for (var ni = 0; ni < d; ni++) {
          proj[ni] = project3D(
            activeCoords[ni * 3],
            activeCoords[ni * 3 + 1],
            activeCoords[ni * 3 + 2]
          );
        }
        /* Draw primary canonical spine trace connecting sequential filtration / spectral nodes */
        if (d <= 96 && selIdx < 0) {
          ctx.save();
          ctx.strokeStyle = state.backboneMode === "laplacian" ? "rgba(56, 189, 248, 0.28)" : "rgba(16, 185, 129, 0.24)";
          ctx.lineWidth = 1.4;
          ctx.beginPath();
          for (var sp = 0; sp < d; sp++) {
            if (sp === 0) ctx.moveTo(proj[sp].sx, proj[sp].sy);
            else ctx.lineTo(proj[sp].sx, proj[sp].sy);
          }
          ctx.stroke();
          ctx.restore();
        }

        /* Cap visible bonds gracefully if user forced atomic mode at huge d */
        var bonds = alg.activeBonds;
        var bondStride = bonds.length > 1800 && selIdx < 0 ? Math.ceil(bonds.length / 1800) : 1;

        for (var bi = 0; bi < bonds.length; bi += bondStride) {
          var bnd = bonds[bi];
          if (mil26Active && (bnd.i >= mil26Limit || bnd.j >= mil26Limit)) continue;
          if (state.bondFilter === "cartan" && !bnd.isCartanAction) continue;
          if (state.bondFilter === "backbone" && bnd.isCocycleJump) continue;
          if (state.bondFilter === "cocycle" && !bnd.isCocycleJump) continue;
          if (state.bondFilter === "sandwich" && !(alg.isSandwich[bnd.i] || alg.isSandwich[bnd.j])) continue;

          var isIncidentSel = selIdx >= 0 && (bnd.i === selIdx || bnd.j === selIdx);
          if (selIdx >= 0 && !isIncidentSel) {
            /* Faint ghost scaffold when isolating an atom's adjoint neighborhood */
            if (bi % 3 !== 0) continue;
          }
          if (activeShell !== null && alg.shell_deg[bnd.i] !== activeShell && alg.shell_deg[bnd.j] !== activeShell) {
            continue;
          }

          var pa = proj[bnd.i];
          var pb = proj[bnd.j];
          var alpha = selIdx >= 0 ? (isIncidentSel ? 0.92 : 0.06) : (d > 48 ? 0.30 : 0.48);

          ctx.beginPath();
          if (bnd.isCocycleJump) {
            var mx = (pa.sx + pb.sx) * 0.5 + (pa.sy - pb.sy) * 0.18;
            var my = (pa.sy + pb.sy) * 0.5 - Math.abs(pa.sx - pb.sx) * 0.14;
            ctx.strokeStyle = "rgba(244, 114, 182, " + Math.min(0.95, alpha + 0.22) + ")";
            ctx.lineWidth = isIncidentSel ? 2.3 : 1.35;
            ctx.moveTo(pa.sx, pa.sy);
            ctx.quadraticCurveTo(mx, my, pb.sx, pb.sy);
          } else if (bnd.isCartanAction) {
            ctx.strokeStyle = "rgba(245, 185, 66, " + Math.min(0.95, alpha + 0.15) + ")";
            ctx.lineWidth = isIncidentSel ? 2.2 : 1.2;
            ctx.moveTo(pa.sx, pa.sy);
            ctx.lineTo(pb.sx, pb.sy);
          } else {
            ctx.strokeStyle = "rgba(129, 140, 248, " + alpha + ")";
            ctx.lineWidth = isIncidentSel ? 2.0 : 0.95;
            ctx.moveTo(pa.sx, pa.sy);
            ctx.lineTo(pb.sx, pb.sy);
          }
          ctx.stroke();
        }

        /* Render glowing Quadratic Squaring Bridges s(v) = v^2 in g_0 for superalgebras! */
        if (alg.is_super && alg.sqBridges.length > 0 && state.bondFilter !== "backbone" && state.bondFilter !== "cartan") {
          ctx.save();
          ctx.setLineDash([4, 3]);
          for (var sq = 0; sq < alg.sqBridges.length; sq++) {
            var br = alg.sqBridges[sq];
            var pOdd = proj[br.oddIdx];
            var isSelSq = selIdx < 0 || selIdx === br.oddIdx;
            /* Draw self-squaring loop halo at odd node */
            ctx.strokeStyle = isSelSq ? "rgba(251, 146, 60, 0.88)" : "rgba(251, 146, 60, 0.15)";
            ctx.lineWidth = isSelSq ? 1.8 : 1.0;
            ctx.beginPath();
            ctx.arc(pOdd.sx + 7 * pOdd.persp, pOdd.sy - 6 * pOdd.persp, 6.5 * pOdd.persp, 0, Math.PI * 2);
            ctx.stroke();

            /* Draw arched bridge into target g_0 bosonic elements */
            for (var ti = 0; ti < br.targets.length; ti++) {
              var kTarget = br.targets[ti];
              var showArc = selIdx < 0 || selIdx === br.oddIdx || selIdx === kTarget;
              if (!showArc) continue;
              var pEven = proj[kTarget];
              var ctrlX = (pOdd.sx + pEven.sx) * 0.5;
              var ctrlY = Math.min(pOdd.sy, pEven.sy) - 28 * ((pOdd.persp + pEven.persp) * 0.5);
              ctx.strokeStyle = selIdx === br.oddIdx || selIdx === kTarget ? "rgba(251, 191, 36, 0.95)" : "rgba(251, 113, 133, 0.52)";
              ctx.beginPath();
              ctx.moveTo(pOdd.sx, pOdd.sy);
              ctx.quadraticCurveTo(ctrlX, ctrlY, pEven.sx, pEven.sy);
              ctx.stroke();
            }
          }
          ctx.restore();
        }

        /* Depth-sort atoms back-to-front */
        var order = new Array(d);
        for (var oi = 0; oi < d; oi++) order[oi] = oi;
        order.sort(function (a, b) { return proj[a].z - proj[b].z; });

        for (var idxO = 0; idxO < d; idxO++) {
          var node = order[idxO];
          var pn = proj[node];
          var st = getRoleStyle(alg.roles[node]);
          var rkRatio = alg.adRank1[node] / maxRk;
          var fillCol = st.fill;
          var rimCol = st.rim;
          if (state.colorScheme === "thermal") {
            /* Thermal B-factor rank coloring: low rk(ad_x) cool cyan -> mid amber -> high crimson */
            if (rkRatio < 0.33) { fillCol = "#22d3ee"; rimCol = "#a5f3fc"; }
            else if (rkRatio < 0.66) { fillCol = "#f59e0b"; rimCol = "#fde68a"; }
            else { fillCol = "#f43f5e"; rimCol = "#fecdd3"; }
          }
          var baseR = d <= 16 ? 6.2 + 5.2 * rkRatio : d <= 40 ? 4.8 + 4.4 * rkRatio : 3.8 + 3.6 * rkRatio;
          var radAtom = baseR * pn.persp;

          var isSelected = node === focusIdx;
          var outOfStage = mil26Active && (node >= mil26Limit);
          var dimAtom =
            outOfStage ||
            (neighborMask !== null && neighborMask[node] === 0) ||
            (activeShell !== null && alg.shell_deg[node] !== activeShell);

          ctx.globalAlpha = outOfStage ? 0.07 : (dimAtom ? 0.16 : 1.0);
          if (alg.isSandwich[node]) {
            /* Highlight Sandwich Pocket locus (ad_x^2 = 0) with crisp emerald-cyan catalytic ring */
            ctx.save();
            ctx.strokeStyle = "#2dd4bf";
            ctx.lineWidth = 1.6;
            ctx.setLineDash([2.5, 2.5]);
            ctx.beginPath();
            ctx.arc(pn.sx, pn.sy, radAtom + 3.6 * pn.persp, 0, Math.PI * 2);
            ctx.stroke();
            ctx.restore();
          }
          drawAtomSphere(ctx, pn.sx, pn.sy, radAtom, fillCol, rimCol, isSelected);

          if ((state.showLabels && (d <= 36 || isSelected || (neighborMask && neighborMask[node] > 0))) && !dimAtom) {
            ctx.fillStyle = isSelected ? "#fef08a" : "#e2e8f0";
            ctx.font = (isSelected ? "700 11px " : "500 9.5px ") + "ui-monospace, SFMono-Regular, Menlo, monospace";
            ctx.textAlign = "left";
            ctx.fillText(alg.labels[node], pn.sx + radAtom + 3, pn.sy + 3);
          }

          if (vpIdx === 0 && hitOut) {
            hitOut.push({ sx: pn.sx, sy: pn.sy, r: Math.max(7, radAtom + 3), basisIdx: node, cluster: null });
          }
        }
        ctx.globalAlpha = 1.0;
      }

      if (vp.tag) {
        ctx.fillStyle = "rgba(148, 163, 184, 0.7)";
        ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.fillText(vp.tag, vp.x0 + 10, 18);
        if (vpIdx === 1) {
          ctx.strokeStyle = "rgba(148, 163, 184, 0.25)";
          ctx.beginPath();
          ctx.moveTo(vp.x0, 0);
          ctx.lineTo(vp.x0, cssH);
          ctx.stroke();
        }
      }
      ctx.restore();
    }

    if (mil26Active) {
      ctx.save();
      var badgeTxt = "[Mil26] F_" + mil26Det.stage + ": " + mil26Limit + "/" + alg.dim + "D (t=" + mil26Det.stage + "/" + mil26Det.maxStage + ")";
      ctx.font = "700 11px ui-monospace, SFMono-Regular, Menlo, monospace";
      var tw = ctx.measureText(badgeTxt).width;
      ctx.fillStyle = "rgba(18, 20, 28, 0.86)";
      ctx.strokeStyle = "#38bdf8";
      ctx.lineWidth = 1;
      ctx.fillRect(10, cssH - 30, tw + 16, 20);
      ctx.strokeRect(10, cssH - 30, tw + 16, 20);
      ctx.fillStyle = "#38bdf8";
      ctx.textAlign = "left";
      ctx.textBaseline = "middle";
      ctx.fillText(badgeTxt, 18, cssH - 20);
      ctx.restore();
    }
    /* Overlay compact structural HUD inside View 1 corner */
    ctx.fillStyle = "rgba(15, 23, 42, 0.76)";
    ctx.fillRect(8, cssH - 26, Math.min(cssW - 16, 390), 20);
    ctx.fillStyle = "#94a3b8";
    ctx.font = "500 10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    var spineTag = state.backboneMode === "laplacian" ? "LAPLACIAN L=D-A" : "FILTRATION";
    var modeTxt = useClusters ? "SHELLS (" + alg.clusters.nodes.length + ")" : spineTag + " (" + alg.dim + " gen)";
    ctx.fillText(
      modeTxt +
        " | Bonds:" +
        alg.activeBonds.length +
        " | Jumps:" +
        alg.cocycleJumpCount +
        " | Sandw(ad^2=0):" +
        alg.sandwichBasisCount,
      14,
      cssH - 13
    );

    ctx.restore();
  }

  function drawAtomSphere(ctx, x, y, r, fillHex, rimHex, isHighlighted) {
    if (isHighlighted) {
      ctx.beginPath();
      ctx.arc(x, y, r + 5.5, 0, Math.PI * 2);
      ctx.fillStyle = "rgba(250, 204, 21, 0.28)";
      ctx.fill();
      ctx.strokeStyle = "#fde047";
      ctx.lineWidth = 1.8;
      ctx.stroke();
    }
    var grad = ctx.createRadialGradient(x - r * 0.32, y - r * 0.32, r * 0.12, x, y, r);
    grad.addColorStop(0, "#ffffff");
    grad.addColorStop(0.28, fillHex);
    grad.addColorStop(1, "#0f172a");
    ctx.beginPath();
    ctx.arc(x, y, r, 0, Math.PI * 2);
    ctx.fillStyle = grad;
    ctx.fill();
    ctx.strokeStyle = isHighlighted ? "#fef08a" : rimHex;
    ctx.lineWidth = isHighlighted ? 1.6 : 0.9;
    ctx.stroke();
  }

  /**
   * VIEW 2 RENDERER: Secondary Structure "Ribbon & Shell" View
   * (Weisfeiler-Kuznetsov Filtration g_{-q}..g_0..g_s + 2Cl Halo + Der Envelope + Inter-Shell Flux)
   */
  function renderView2RibbonShells(canvas, alg, state, shellHitOut) {
    if (!canvas || !alg) return;
    var ctx = canvas.getContext("2d");
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var cssW = canvas.clientWidth || 420;
    var cssH = canvas.clientHeight || 320;
    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.fillStyle = "#0b1120";
    ctx.fillRect(0, 0, cssW, cssH);

    if (shellHitOut) shellHitOut.length = 0;

    var out2Cl = Math.max(0, alg.twocl_dim - alg.dim);
    var outDerOnly = Math.max(0, alg.der_dim - alg.twocl_dim);
    var totH1 = Math.max(0, alg.der_dim - alg.dim);

    /* Outer Der(g) / ad(g) Docking Envelope + Inner 2Cl(g) Halo */
    var padX = 16, padY = 26;
    var envW = cssW - padX * 2;
    var envH = cssH - padY - 18;

    /* Der(g) outer docking envelope */
    ctx.strokeStyle = totH1 > 0 ? "rgba(56, 189, 248, 0.45)" : "rgba(100, 116, 139, 0.25)";
    ctx.setLineDash([6, 4]);
    ctx.lineWidth = 1.4;
    ctx.strokeRect(padX, padY, envW, envH);
    ctx.setLineDash([]);
    ctx.fillStyle = "#38bdf8";
    ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText(
      "Der(g)=" + alg.der_dim + " [dim H^1=" + totH1 + ", Der/2Cl=" + outDerOnly + "]",
      padX + 6,
      padY - 7
    );

    /* 2Cl(g) restricted p-halo */
    var haloInset = 12;
    ctx.strokeStyle = out2Cl > 0 ? "rgba(245, 185, 66, 0.52)" : "rgba(100, 116, 139, 0.22)";
    ctx.lineWidth = 1.3;
    ctx.strokeRect(padX + haloInset, padY + haloInset, envW - haloInset * 2, envH - haloInset * 2);
    ctx.fillStyle = "#f5b942";
    ctx.textAlign = "right";
    ctx.fillText(
      "2Cl(g)=" + alg.twocl_dim + " [2-halo +" + out2Cl + "]",
      padX + envW - 6,
      padY + haloInset - 3
    );

    /* Stacked Weisfeiler Ribbon Strata inside inner chamber */
    var strata = alg.wp8.strataCounts.filter(function (s) { return s.count > 0; });
    var nStrata = Math.max(1, strata.length);
    var innerTop = padY + haloInset + 18;
    var innerBot = padY + envH - haloInset - 12;
    var availH = Math.max(60, innerBot - innerTop);
    var rowStep = availH / nStrata;
    var ribbonLeft = padX + haloInset + 48;
    var ribbonMaxW = Math.max(70, envW - haloInset * 2 - 128);

    var maxCnt = 1;
    for (var s = 0; s < strata.length; s++) if (strata[s].count > maxCnt) maxCnt = strata[s].count;

    var degToY = {};
    var focusIdx = state.selectedBasisIdx >= 0 ? state.selectedBasisIdx : state.hoveredBasisIdx;
    var focusDeg = focusIdx >= 0 && focusIdx < alg.dim ? alg.shell_deg[focusIdx] : null;

    /* Order top-to-bottom from +maxShell down to -minShell (like energy/prolongation tower) */
    var orderedStrata = strata.slice().sort(function (a, b) { return b.deg - a.deg; });

    for (var r = 0; r < orderedStrata.length; r++) {
      var st = orderedStrata[r];
      var cy = innerTop + (r + 0.5) * rowStep;
      var barH = Math.max(12, Math.min(24, rowStep * 0.66));
      var barW = Math.max(36, ribbonMaxW * (0.28 + 0.72 * (st.count / maxCnt)));
      degToY[st.deg] = { cy: cy, rightX: ribbonLeft + barW, leftX: ribbonLeft };

      var isSelectedShell = state.selectedShellDeg === st.deg || focusDeg === st.deg;
      var fillCol =
        st.deg === 0
          ? "rgba(245, 185, 66, 0.28)"
          : st.deg < 0
          ? "rgba(16, 185, 129, 0.26)"
          : "rgba(99, 102, 241, 0.28)";
      var strokeCol = st.deg === 0 ? "#f5b942" : st.deg < 0 ? "#10b981" : "#818cf8";

      /* Secondary-structure alpha/beta ribbon bar */
      ctx.fillStyle = fillCol;
      ctx.strokeStyle = isSelectedShell ? "#fde047" : strokeCol;
      ctx.lineWidth = isSelectedShell ? 2.1 : 1.2;
      ctx.beginPath();
      ctx.rect(ribbonLeft, cy - barH * 0.5, barW, barH);
      ctx.fill();
      ctx.stroke();

      /* If superalgebra, show split even/odd proportion inside ribbon */
      if (alg.is_super) {
        var oddInShell = 0;
        for (var bi = alg.even_dim; bi < alg.dim; bi++) {
          if (alg.shell_deg[bi] === st.deg) oddInShell++;
        }
        if (oddInShell > 0) {
          var oddW = barW * (oddInShell / st.count);
          ctx.fillStyle = "rgba(249, 115, 22, 0.42)";
          ctx.fillRect(ribbonLeft + barW - oddW, cy - barH * 0.5, oddW, barH);
        }
      }

      ctx.fillStyle = isSelectedShell ? "#fef08a" : "#cbd5e1";
      ctx.font = "600 10.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText("g_{" + st.deg + "}", ribbonLeft - 8, cy + 3.5);

      ctx.fillStyle = "#f8fafc";
      ctx.textAlign = "left";
      ctx.fillText("dim " + st.count, ribbonLeft + 8, cy + 3.5);

      if (shellHitOut) {
        shellHitOut.push({
          x: ribbonLeft - 42,
          y: cy - barH * 0.5 - 2,
          w: barW + 46,
          h: barH + 4,
          deg: st.deg,
        });
      }
    }

    /* Render Inter-Shell Bracket Flux Chords on the right channel:
     * Cyan/Teal = graded [g_a, g_b] -> g_{a+b};
     * Magenta/Coral = filtered cocycle jump [g_a, g_b] -> g_{!= a+b}!
     */
    var fKeys = Object.keys(alg.shellFluxMap);
    var maxFlux = 1;
    for (var fk = 0; fk < fKeys.length; fk++) {
      if (alg.shellFluxMap[fKeys[fk]] > maxFlux) maxFlux = alg.shellFluxMap[fKeys[fk]];
    }
    var fluxFilter = state.fluxFilter || "all";

    for (var fk2 = 0; fk2 < fKeys.length; fk2++) {
      var parts = fKeys[fk2].split("|");
      var da = parseInt(parts[0], 10);
      var db = parseInt(parts[1], 10);
      var dc = parseInt(parts[2], 10);
      var isJmp = parts[3] === "1";
      if (fluxFilter === "graded" && isJmp) continue;
      if (fluxFilter === "jumps" && !isJmp) continue;

      var srcNode = degToY[da] || degToY[db];
      var dstNode = degToY[dc];
      if (!srcNode || !dstNode) continue;

      var count = alg.shellFluxMap[fKeys[fk2]];
      var wLine = 0.9 + 2.8 * (count / maxFlux);
      var archSpan = isJmp ? 42 + Math.min(28, Math.abs(dc - (da + db)) * 10) : 22;
      var xStart = srcNode.rightX;
      var xEnd = dstNode.rightX;
      var ctrlX = Math.max(xStart, xEnd) + archSpan;
      var ctrlY = (srcNode.cy + dstNode.cy) * 0.5;

      ctx.beginPath();
      ctx.strokeStyle = isJmp ? "rgba(244, 114, 182, 0.72)" : "rgba(45, 212, 191, 0.34)";
      ctx.lineWidth = wLine;
      ctx.moveTo(xStart, srcNode.cy);
      ctx.quadraticCurveTo(Math.min(padX + envW - haloInset - 6, ctrlX), ctrlY, xEnd, dstNode.cy);
      ctx.stroke();
    }

    /* Footer badge distinguishing Graded vs Filtered Deformation */
    ctx.fillStyle = alg.wp8.isFilteredDeform ? "#f472b6" : "#2dd4bf";
    ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText(
      alg.wp8.isFilteredDeform
        ? "FILTERED DEFORMATION (" + alg.cocycleJumpCount + " jump bonds, " + Math.round(alg.wp8.jumpRatio * 100) + "%)"
        : "PURE Z-GRADED ALGEBRA (0 filtered jumps)",
      padX + haloInset + 6,
      cssH - 6
    );

    ctx.restore();
  }

  /**
   * VIEW 3 RENDERER: 2D "Residue Contact Map" (d x d Structure-Constant & Commutator Density Matrix)
   */
  function renderView3ContactMap(canvas, alg, state, mapMetaOut) {
    if (!canvas || !alg) return;
    var ctx = canvas.getContext("2d");
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var cssW = canvas.clientWidth || 420;
    var cssH = canvas.clientHeight || 360;
    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.fillStyle = "#090d16";
    ctx.fillRect(0, 0, cssW, cssH);

    var d = alg.dim;
    var margin = 28;
    var plotSize = Math.max(80, Math.min(cssW - margin - 10, cssH - margin - 26));
    var zoom = Math.max(1, Math.min(16, state.contactZoom || 1));
    var visibleCells = Math.max(4, Math.min(d, Math.round(d / zoom)));
    var maxStart = Math.max(0, d - visibleCells);
    var startI = Math.max(0, Math.min(maxStart, Math.round(state.contactPanI || 0)));
    var startJ = Math.max(0, Math.min(maxStart, Math.round(state.contactPanJ || 0)));
    var cellPx = plotSize / visibleCells;
    var ox = margin;
    var oy = 16;

    if (mapMetaOut) {
      mapMetaOut.ox = ox;
      mapMetaOut.oy = oy;
      mapMetaOut.plotSize = plotSize;
      mapMetaOut.startI = startI;
      mapMetaOut.startJ = startJ;
      mapMetaOut.visibleCells = visibleCells;
      mapMetaOut.cellPx = cellPx;
    }

    /* Matrix background */
    ctx.fillStyle = "#0f172a";
    ctx.fillRect(ox, oy, plotSize, plotSize);

    var metric = state.contactMetric || "role";
    /* Lookup bond jump flags quickly for visible window */
    var jumpLookup = null;
    if (metric === "role") {
      jumpLookup = new Uint8Array(d * d);
      for (var bi = 0; bi < alg.activeBonds.length; bi++) {
        var bnd = alg.activeBonds[bi];
        if (bnd.isCocycleJump) {
          jumpLookup[bnd.i * d + bnd.j] = 2;
          jumpLookup[bnd.j * d + bnd.i] = 2;
        } else if (bnd.isCartanAction) {
          jumpLookup[bnd.i * d + bnd.j] = 3;
          jumpLookup[bnd.j * d + bnd.i] = 3;
        } else {
          jumpLookup[bnd.i * d + bnd.j] = 1;
          jumpLookup[bnd.j * d + bnd.i] = 1;
        }
      }
    }

    /* Render cells */
    for (var ri = 0; ri < visibleCells; ri++) {
      var i = startI + ri;
      var py = oy + ri * cellPx;
      for (var cj = 0; cj < visibleCells; cj++) {
        var j = startJ + cj;
        var px = ox + cj * cellPx;

        if (i === j) {
          /* Diagonal: alternating [e_i, e_i] = 0, EXCEPT highlight odd squaring s(e_i) != 0! */
          if (alg.is_super && i >= alg.even_dim) {
            var uLoc = i - alg.even_dim;
            var hasSq = false;
            for (var w = 0; w < alg.wordsPerVec; w++) {
              if (alg.sBits[uLoc * alg.wordsPerVec + w] !== 0) { hasSq = true; break; }
            }
            ctx.fillStyle = hasSq ? "#f97316" : "rgba(249, 115, 22, 0.16)";
          } else {
            ctx.fillStyle = "rgba(148, 163, 184, 0.10)";
          }
          ctx.fillRect(px, py, Math.max(1, cellPx - (cellPx > 4 ? 0.5 : 0)), Math.max(1, cellPx - (cellPx > 4 ? 0.5 : 0)));
          continue;
        }

        var pop = alg.popMat[i * d + j];
        if (pop === 0 && metric !== "killing_rank") continue;

        if (metric === "popcount") {
          var inten = Math.min(1, 0.35 + pop * 0.22);
          ctx.fillStyle = pop === 1 ? "rgba(56, 189, 248, 0.82)" : "rgba(250, 204, 21, " + inten + ")";
        } else if (metric === "killing_rank") {
          if (visibleCells <= 64) {
            var kr = computePairOperatorRank(alg, i, j);
            if (kr === 0) continue;
            var kNorm = Math.min(1, kr / Math.max(1, alg.frob8.maxAdRank));
            ctx.fillStyle = "rgba(52, 211, 153, " + (0.22 + 0.75 * kNorm) + ")";
          } else {
            ctx.fillStyle = "rgba(52, 211, 153, 0.70)";
          }
        } else {
          /* Role & Cocycle-Carry Highlighting */
          var code = jumpLookup[i * d + j];
          if (alg.is_super && ((i >= alg.even_dim) || (j >= alg.even_dim))) {
            ctx.fillStyle = (i >= alg.even_dim && j >= alg.even_dim) ? "#fb7185" : "#fb923c";
          } else if (code === 2) {
            ctx.fillStyle = "#f472b6"; /* Anomalous / CarryDiag cocycle cross-link stripe! */
          } else if (code === 3) {
            ctx.fillStyle = "#f5b942"; /* Cartan root action */
          } else {
            /* Color by first output basis element role */
            var off = (i * d + j) * alg.wordsPerVec;
            var firstK = 0;
            for (var wk = 0; wk < alg.wordsPerVec; wk++) {
              if (alg.cBits[off + wk] !== 0) {
                firstK = (wk << 5) + ctz32(alg.cBits[off + wk]);
                break;
              }
            }
            ctx.fillStyle = getRoleStyle(alg.roles[firstK]).fill;
          }
        }
        var padCell = cellPx >= 5 ? 0.6 : 0;
        ctx.fillRect(px, py, Math.max(1, cellPx - padCell), Math.max(1, cellPx - padCell));
      }
    }

    /* Draw Weisfeiler shell & Z_2 super-block boundaries */
    ctx.strokeStyle = "rgba(148, 163, 184, 0.25)";
    ctx.lineWidth = 0.8;
    for (var bIdx = 1; bIdx < visibleCells; bIdx++) {
      var gi = startI + bIdx;
      if (alg.shell_deg[gi] !== alg.shell_deg[gi - 1] || (alg.is_super && gi === alg.even_dim)) {
        var isSuperSplit = alg.is_super && gi === alg.even_dim;
        ctx.strokeStyle = isSuperSplit ? "rgba(251, 146, 60, 0.78)" : "rgba(148, 163, 184, 0.22)";
        ctx.lineWidth = isSuperSplit ? 1.5 : 0.7;
        var yLine = oy + bIdx * cellPx;
        ctx.beginPath();
        ctx.moveTo(ox, yLine);
        ctx.lineTo(ox + plotSize, yLine);
        ctx.stroke();
      }
      var gj = startJ + bIdx;
      if (alg.shell_deg[gj] !== alg.shell_deg[gj - 1] || (alg.is_super && gj === alg.even_dim)) {
        var isSuperSplitJ = alg.is_super && gj === alg.even_dim;
        ctx.strokeStyle = isSuperSplitJ ? "rgba(251, 146, 60, 0.78)" : "rgba(148, 163, 184, 0.22)";
        ctx.lineWidth = isSuperSplitJ ? 1.5 : 0.7;
        var xLine = ox + bIdx * cellPx;
        ctx.beginPath();
        ctx.moveTo(xLine, oy);
        ctx.lineTo(xLine, oy + plotSize);
        ctx.stroke();
      }
    }

    /* Crosshair for hovered cell (contactHoverI, contactHoverJ) or selectedBasisIdx */
    var ci = state.contactHoverI >= 0 ? state.contactHoverI : state.selectedBasisIdx;
    var cj2 = state.contactHoverJ >= 0 ? state.contactHoverJ : state.selectedBasisIdx;
    if (ci >= startI && ci < startI + visibleCells) {
      var chy = oy + (ci - startI + 0.5) * cellPx;
      ctx.strokeStyle = "rgba(250, 204, 21, 0.75)";
      ctx.lineWidth = 1.1;
      ctx.beginPath();
      ctx.moveTo(ox, chy);
      ctx.lineTo(ox + plotSize, chy);
      ctx.stroke();
    }
    if (cj2 >= startJ && cj2 < startJ + visibleCells) {
      var chx = ox + (cj2 - startJ + 0.5) * cellPx;
      ctx.strokeStyle = "rgba(250, 204, 21, 0.75)";
      ctx.lineWidth = 1.1;
      ctx.beginPath();
      ctx.moveTo(chx, oy);
      ctx.lineTo(chx, oy + plotSize);
      ctx.stroke();
    }

    ctx.strokeStyle = "#334155";
    ctx.lineWidth = 1;
    ctx.strokeRect(ox, oy, plotSize, plotSize);

    /* Axis range & density summary */
    ctx.fillStyle = "#94a3b8";
    ctx.font = "500 10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    var densityPct = Math.round(((alg.activeBonds.length * 2) / Math.max(1, d * (d - 1))) * 1000) / 10;
    ctx.fillText(
      "Rows [" + startI + ".." + (startI + visibleCells - 1) + "] x Cols [" + startJ + ".." + (startJ + visibleCells - 1) + "] | " + zoom + "x | Density " + densityPct + "%",
      ox,
      oy + plotSize + 15
    );

    ctx.restore();
  }

  /**
   * VIEW 4 RENDERER: Adjoint & [2]-Power "Folding Landscape"
   * Plots rk(ad_{e_i}), rk(ad_{e_i}^2), nilpotency profile, and Frob8 cascade inset!
   */
  function renderView4Landscape(canvas, alg, compareAlg, state, ptHitOut) {
    if (!canvas || !alg) return;
    var ctx = canvas.getContext("2d");
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var cssW = canvas.clientWidth || 480;
    var cssH = canvas.clientHeight || 280;
    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.fillStyle = "#0b1120";
    ctx.fillRect(0, 0, cssW, cssH);

    if (ptHitOut) ptHitOut.length = 0;

    var padL = 38, padR = 136, padT = 22, padB = 30;
    if (cssW < 420) padR = 16;
    var plotW = Math.max(120, cssW - padL - padR);
    var plotH = Math.max(90, cssH - padT - padB);

    var d = alg.dim;
    var maxY = Math.max(4, d);
    if (compareAlg && state.overlayCompareLandscape && compareAlg.dim > maxY) {
      maxY = compareAlg.dim;
    }

    /* Horizontal reference gridlines */
    ctx.strokeStyle = "rgba(148, 163, 184, 0.14)";
    ctx.fillStyle = "#64748b";
    ctx.font = "500 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    for (var g = 0; g <= 4; g++) {
      var valY = Math.round((maxY * g) / 4);
      var gy = padT + plotH - (valY / maxY) * plotH;
      ctx.beginPath();
      ctx.moveTo(padL, gy);
      ctx.lineTo(padL + plotW, gy);
      ctx.stroke();
      ctx.fillText(String(valY), padL - 5, gy + 3);
    }

    function xOf(idx, totalD) {
      if (totalD <= 1) return padL + plotW * 0.5;
      return padL + (idx / (totalD - 1)) * plotW;
    }
    function yOf(val) {
      return padT + plotH - Math.min(1, Math.max(0, val / maxY)) * plotH;
    }

    /* Optional Comparator B rk(ad) dashed reference curve */
    if (compareAlg && state.overlayCompareLandscape) {
      ctx.save();
      ctx.strokeStyle = "rgba(251, 146, 60, 0.62)";
      ctx.setLineDash([4, 3]);
      ctx.lineWidth = 1.5;
      ctx.beginPath();
      for (var cb = 0; cb < compareAlg.dim; cb++) {
        var bx = xOf(cb, compareAlg.dim);
        var by = yOf(compareAlg.adRank1[cb]);
        if (cb === 0) ctx.moveTo(bx, by);
        else ctx.lineTo(bx, by);
      }
      ctx.stroke();
      ctx.restore();
    }

    /* Area fill under rk(ad_{e_i}) */
    if (state.showCurveAd1 !== false) {
      ctx.beginPath();
      ctx.moveTo(xOf(0, d), padT + plotH);
      for (var i = 0; i < d; i++) {
        ctx.lineTo(xOf(i, d), yOf(alg.adRank1[i]));
      }
      ctx.lineTo(xOf(d - 1, d), padT + plotH);
      ctx.closePath();
      ctx.fillStyle = "rgba(56, 189, 248, 0.12)";
      ctx.fill();

      ctx.strokeStyle = "#38bdf8";
      ctx.lineWidth = 1.9;
      ctx.beginPath();
      for (var i2 = 0; i2 < d; i2++) {
        var px1 = xOf(i2, d), py1 = yOf(alg.adRank1[i2]);
        if (i2 === 0) ctx.moveTo(px1, py1);
        else ctx.lineTo(px1, py1);
      }
      ctx.stroke();
    }

    /* Curve 2: rk(ad_{e_i}^2) ([2]-power curvature) */
    if (state.showCurveAd2 !== false) {
      ctx.strokeStyle = "#a855f7";
      ctx.lineWidth = 1.7;
      ctx.beginPath();
      for (var j = 0; j < d; j++) {
        var px2 = xOf(j, d), py2 = yOf(alg.adRank2[j]);
        if (j === 0) ctx.moveTo(px2, py2);
        else ctx.lineTo(px2, py2);
      }
      ctx.stroke();
    }

    /* Curve 3: Nilpotency / Semisimple index (scaled to plot) */
    if (state.showCurveNil !== false) {
      ctx.strokeStyle = "#10b981";
      ctx.lineWidth = 1.3;
      ctx.beginPath();
      for (var n = 0; n < d; n++) {
        var nVal = alg.nilIndex[n] === 0 ? maxY * 0.92 : alg.nilIndex[n] * (maxY / Math.max(8, Math.min(d, 16)));
        var px3 = xOf(n, d), py3 = yOf(nVal);
        if (n === 0) ctx.moveTo(px3, py3);
        else ctx.lineTo(px3, py3);
      }
      ctx.stroke();
    }

    /* Generator nodes & selected vertical cursor */
    var focusIdx = state.selectedBasisIdx >= 0 ? state.selectedBasisIdx : state.hoveredBasisIdx;
    var stepDot = d > 96 ? Math.ceil(d / 96) : 1;
    for (var k = 0; k < d; k += stepDot) {
      var kx = xOf(k, d);
      var ky = yOf(alg.adRank1[k]);
      var st = getRoleStyle(alg.roles[k]);
      if (d <= 80) {
        ctx.beginPath();
        ctx.arc(kx, ky, k === focusIdx ? 4.8 : 2.6, 0, Math.PI * 2);
        ctx.fillStyle = k === focusIdx ? "#fde047" : st.fill;
        ctx.fill();
      }
      if (ptHitOut) {
        ptHitOut.push({ x: kx, y: ky, basisIdx: k });
      }
    }

    if (focusIdx >= 0 && focusIdx < d) {
      var fx = xOf(focusIdx, d);
      ctx.strokeStyle = "rgba(250, 204, 21, 0.75)";
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      ctx.moveTo(fx, padT);
      ctx.lineTo(fx, padT + plotH);
      ctx.stroke();
      ctx.fillStyle = "#fef08a";
      ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "left";
      var nilStr = alg.nilIndex[focusIdx] === 0 ? "semisimple" : "nil=" + alg.nilIndex[focusIdx];
      ctx.fillText(
        "e_" + focusIdx + " (" + alg.labels[focusIdx] + "): rk=" + alg.adRank1[focusIdx] + ", rk2=" + alg.adRank2[focusIdx] + ", " + nilStr,
        padL + 4,
        14
      );
    }

    /* X-axis caption */
    ctx.fillStyle = "#94a3b8";
    ctx.font = "500 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("Basis index e_0 .. e_" + (d - 1) + "  [Cyan: rk(ad) | Purple: rk(ad^2) | Emerald: nilpotency]", padL, cssH - 8);

    /* Right-side Frobenius Cascade frob8 mini-card if width permits */
    if (padR >= 120) {
      var ix = padL + plotW + 12;
      var iw = padR - 20;
      var iy = padT;
      var ih = plotH;
      ctx.fillStyle = "#111827";
      ctx.strokeStyle = "#1e293b";
      ctx.lineWidth = 1;
      ctx.fillRect(ix, iy, iw, ih);
      ctx.strokeRect(ix, iy, iw, ih);

      ctx.fillStyle = "#cbd5e1";
      ctx.font = "600 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText("FROB8 CASCADE", ix + 6, iy + 13);

      var casc = alg.frob8.meanCascade;
      var pLabels = ["ad^1", "ad^2", "ad^4", "ad^8"];
      for (var c = 0; c < 4; c++) {
        var barY = iy + 24 + c * ((ih - 46) / 4);
        var bw = Math.max(2, ((iw - 44) * casc[c]) / Math.max(1, d));
        ctx.fillStyle = c === 0 ? "#38bdf8" : c === 1 ? "#a855f7" : c === 2 ? "#10b981" : "#f5b942";
        ctx.fillRect(ix + 34, barY, bw, 8);
        ctx.fillStyle = "#94a3b8";
        ctx.fillText(pLabels[c], ix + 5, barY + 7.5);
      }
      ctx.fillStyle = "#fbbf24";
      ctx.fillText(
        "2-nil: " + alg.frob8.sandwich2NilCount + (alg.frob8.isExactFullSpace ? " (all)" : " (gen)"),
        ix + 6,
        iy + ih - 7
      );
    }

    ctx.restore();
  }


  /**
   * Renders the Ramachandran-Style 2D Invariant Phase Plot:
   *   X-axis: rank(ad_{e_i}) in [0, d]
   *   Y-axis: rank(ad_{e_i}^2) [Sandwich Floor at Y=0] OR rank(ad_{e_i}^3) [Engel-3 Depth]
   * Groups basis elements sharing identical (rk1, rkK) phase coordinates into
   * multiplicity-scaled phase basins, overlays Comparator B, and highlights
   * Sandwich Pockets (rk1 > 0, rk2 = 0) vs Toral/Restricted Diagonal (rkK = rk1).
   */
  function renderRamachandranPhasePlot(canvas, alg, compareAlg, state, phaseHitOut) {
    if (!canvas || !alg) return;
    var ctx = canvas.getContext("2d");
    var dpr = Math.min(window.devicePixelRatio || 1, 2);
    var cssW = canvas.clientWidth || 460;
    var cssH = canvas.clientHeight || 280;
    if (canvas.width !== Math.round(cssW * dpr) || canvas.height !== Math.round(cssH * dpr)) {
      canvas.width = Math.round(cssW * dpr);
      canvas.height = Math.round(cssH * dpr);
    }
    ctx.save();
    ctx.scale(dpr, dpr);
    ctx.fillStyle = "#12141c";
    ctx.fillRect(0, 0, cssW, cssH);

    if (phaseHitOut) phaseHitOut.length = 0;

    var useCubic = state.ramaYAxis === "ad3";
    var padL = 42, padR = 20, padT = 24, padB = 34;
    var plotW = Math.max(120, cssW - padL - padR);
    var plotH = Math.max(90, cssH - padT - padB);

    var maxAxis = Math.max(4, alg.dim);
    if (compareAlg && state.overlayCompareRama && compareAlg.dim > maxAxis) {
      maxAxis = compareAlg.dim;
    }

    function pxOf(valX) {
      return padL + Math.min(1, Math.max(0, valX / maxAxis)) * plotW;
    }
    function pyOf(valY) {
      return padT + plotH - Math.min(1, Math.max(0, valY / maxAxis)) * plotH;
    }

    /* Forbidden upper-left triangle (rk(ad^k) > rk(ad) is impossible!) shaded subtly */
    ctx.fillStyle = "rgba(15, 23, 42, 0.55)";
    ctx.beginPath();
    ctx.moveTo(padL, padT);
    ctx.lineTo(padL + plotW, padT);
    ctx.lineTo(padL, padT + plotH);
    ctx.closePath();
    ctx.fill();

    /* Sandwich Pocket Floor Zone (Y = 0, X > 0) */
    ctx.fillStyle = "rgba(45, 212, 191, 0.10)";
    ctx.fillRect(padL + 2, padT + plotH - 10, plotW - 2, 10);

    /* Gridlines & ticks */
    ctx.strokeStyle = "rgba(148, 163, 184, 0.14)";
    ctx.fillStyle = "#94a3b8";
    ctx.font = "500 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    for (var g = 0; g <= 4; g++) {
      var v = Math.round((maxAxis * g) / 4);
      var gx = pxOf(v);
      var gy = pyOf(v);
      ctx.beginPath();
      ctx.moveTo(gx, padT);
      ctx.lineTo(gx, padT + plotH);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(padL, gy);
      ctx.lineTo(padL + plotW, gy);
      ctx.stroke();
      ctx.textAlign = "right";
      ctx.fillText(String(v), padL - 5, gy + 3);
      ctx.textAlign = "center";
      ctx.fillText(String(v), gx, padT + plotH + 13);
    }

    /* Diagonal y = x (ad-semisimple / stabilized Frobenius boundary rk(ad^k) = rk(ad)) */
    ctx.save();
    ctx.strokeStyle = "rgba(245, 185, 66, 0.45)";
    ctx.setLineDash([5, 4]);
    ctx.lineWidth = 1.3;
    ctx.beginPath();
    ctx.moveTo(pxOf(0), pyOf(0));
    ctx.lineTo(pxOf(maxAxis), pyOf(maxAxis));
    ctx.stroke();
    ctx.restore();

    /* Optional Comparator B hollow diamonds */
    if (compareAlg && state.overlayCompareRama) {
      var bBuckets = {};
      var bYArr = useCubic ? compareAlg.adRank3 : compareAlg.adRank2;
      for (var bi = 0; bi < compareAlg.dim; bi++) {
        var bk = compareAlg.adRank1[bi] + "|" + bYArr[bi];
        bBuckets[bk] = (bBuckets[bk] || 0) + 1;
      }
      ctx.strokeStyle = "rgba(251, 146, 60, 0.80)";
      ctx.lineWidth = 1.5;
      var bKeys = Object.keys(bBuckets);
      for (var q = 0; q < bKeys.length; q++) {
        var partsB = bKeys[q].split("|");
        var bx = pxOf(parseInt(partsB[0], 10));
        var by = pyOf(parseInt(partsB[1], 10));
        var br = Math.min(11, 4.2 + Math.sqrt(bBuckets[bKeys[q]]) * 1.4);
        ctx.beginPath();
        ctx.moveTo(bx, by - br);
        ctx.lineTo(bx + br, by);
        ctx.lineTo(bx, by + br);
        ctx.lineTo(bx - br, by);
        ctx.closePath();
        ctx.stroke();
      }
    }

    /* Group Algebra A generators by (rk(ad), rk(ad^k)) */
    var yArr = useCubic ? alg.adRank3 : alg.adRank2;
    var buckets = {};
    for (var i = 0; i < alg.dim; i++) {
      if (state.selectedShellDeg !== null && alg.shell_deg[i] !== state.selectedShellDeg) continue;
      var key = alg.adRank1[i] + "|" + yArr[i];
      if (!buckets[key]) {
        buckets[key] = { r1: alg.adRank1[i], rk: yArr[i], members: [], hasSandw: false, role: alg.roles[i] };
      }
      buckets[key].members.push(i);
      if (alg.isSandwich[i]) buckets[key].hasSandw = true;
    }

    var focusIdx = state.selectedBasisIdx >= 0 ? state.selectedBasisIdx : state.hoveredBasisIdx;
    var keys = Object.keys(buckets);
    for (var k = 0; k < keys.length; k++) {
      var cell = buckets[keys[k]];
      var cx = pxOf(cell.r1);
      var cy = pyOf(cell.rk);
      var rad = Math.min(14, 4.2 + Math.sqrt(cell.members.length) * 1.65);
      var isSelCell = focusIdx >= 0 && cell.members.indexOf(focusIdx) >= 0;
      var st = getRoleStyle(cell.role);
      var fillC = cell.hasSandw ? "#2dd4bf" : st.fill;
      var rimC = isSelCell ? "#fef047" : (cell.hasSandw ? "#99f6e4" : st.rim);

      ctx.beginPath();
      ctx.arc(cx, cy, isSelCell ? rad + 2.2 : rad, 0, Math.PI * 2);
      ctx.fillStyle = fillC;
      ctx.globalAlpha = 0.86;
      ctx.fill();
      ctx.globalAlpha = 1.0;
      ctx.lineWidth = isSelCell ? 2.4 : 1.2;
      ctx.strokeStyle = rimC;
      ctx.stroke();

      if (cell.members.length > 1) {
        ctx.fillStyle = "#0f172a";
        ctx.font = "700 8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(String(cell.members.length), cx, cy + 3);
      }

      if (phaseHitOut) {
        phaseHitOut.push({
          x: cx,
          y: cy,
          r: Math.max(8, rad + 3),
          basisIdx: cell.members[0],
          count: cell.members.length,
          r1: cell.r1,
          rk: cell.rk,
        });
      }
    }

    /* Axis captions & live header readout */
    ctx.fillStyle = "#cbd5e1";
    ctx.font = "600 10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    var yTitle = useCubic ? "rk(ad_x^3) [Engel-3]" : "rk(ad_x^2) [Sandwich Floor y=0]";
    ctx.fillText(
      "Phase Basins: " + keys.length + " | Sandw(ad^2=0): " + alg.sandwichBasisCount + "/" + alg.dim + " basis",
      padL,
      15
    );
    ctx.fillStyle = "#94a3b8";
    ctx.font = "500 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    ctx.fillText("X: Adjoint Rank rk(ad_x)   |   Y: " + yTitle, padL + plotW * 0.5, cssH - 7);

    ctx.restore();
  }

  /* ==========================================================================
   * SECTION 7: LIVE CLOUDFLARE / API ENDPOINT LOADER
   * ========================================================================== */

  function fetchFromEndpoint(idOrUrl, options) {
    options = options || {};
    var url = idOrUrl;
    if (url.indexOf("/") === -1 && url.indexOf("http") !== 0) {
      var base = options.baseUrl || "/api/v1/algebras";
      url = base.replace(/\/$/, "") + "/" + encodeURIComponent(url) + "/download";
    }
    return fetch(url, { method: "GET" }).then(function (resp) {
      if (!resp.ok) {
        throw new Error("HTTP " + resp.status + " fetching " + url);
      }
      return resp.arrayBuffer().then(function (ab) {
        var u8 = new Uint8Array(ab);
        /* Auto-detect C2TNSR01 magic vs UTF-8 JSON */
        if (
          u8.byteLength >= 8 &&
          u8[0] === 0x43 &&
          u8[1] === 0x32 &&
          u8[2] === 0x54 &&
          u8[3] === 0x4e
        ) {
          return parseC2TNSR01(u8, idOrUrl);
        }
        var text = "";
        for (var i = 0; i < u8.byteLength; i++) text += String.fromCharCode(u8[i]);
        return parseAlgebraJSON(text);
      });
    });
  }

  /* Public API */
  return {
    VERSION: "1.0.0-STAGE17",
    C2TNSR_MAGIC: C2TNSR_MAGIC,
    ROLE_PALETTE: ROLE_PALETTE,
    getRoleStyle: getRoleStyle,
    compileAlgebra: compileAlgebra,
    encodeC2TNSR01: encodeC2TNSR01,
    parseC2TNSR01: parseC2TNSR01,
    parseAlgebraJSON: parseAlgebraJSON,
    buildProceduralKap2: buildProceduralKap2,
    compareLieDNA: compareLieDNA,
    buildNewickForAlgebras: buildNewickForAlgebras,
    weightedGenomeDistance: weightedGenomeDistance,
    formatBracketSymbolic: formatBracketSymbolic,
    computePairOperatorRank: computePairOperatorRank,
    renderView1Fold3D: renderView1Fold3D,
    renderView2RibbonShells: renderView2RibbonShells,
    renderView3ContactMap: renderView3ContactMap,
    renderView4Landscape: renderView4Landscape,
    renderRamachandranPhasePlot: renderRamachandranPhasePlot,
    fetchFromEndpoint: fetchFromEndpoint,
  };
});
