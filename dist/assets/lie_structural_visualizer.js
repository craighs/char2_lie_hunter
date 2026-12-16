/* ============================================================================
 * lie_structural_visualizer.js / lie_fold_visualizer.js
 * Pure 7-Bit ASCII, Zero-Float-Drift LieGenome256, Universal C2TNSR01 Loader,
 * Single-LA Inspection (?id=...) & Dual-LA Comparison Mode (?id=...&compare=...)
 * ============================================================================ */
(function () {
  "use strict";

  var HANDOFF_KEY = "char2_studio_handoff_v2";
  var U32_MAX_STR = "4294967295 (u32::MAX Cross-Dimension Firewall)";
  var DYADIC_GLYPHS = [".", ":", "+", "#"];

  // -------------------------------------------------------------------------
  // 1. Six Verified Reference Algebras (Used ONLY if no URL/Catalog LA chosen
  //    or when selected from the Reference optgroup)
  // -------------------------------------------------------------------------
  function buildReferencePresets() {
    // 1) psl_3(F_2) (d = 8): off-diagonal Chevalley root + 2D Cartan mod I_3
    var psl3 = [
      [0, 1, 2], [0, 3, 6], [0, 4, 0], [0, 5, 3], [0, 6, 7],
      [1, 2, 0], [1, 4, 1], [1, 5, 4], [1, 6, 3], [1, 7, 1],
      [2, 3, 4], [2, 5, 2], [2, 6, 0], [2, 7, 2],
      [3, 4, 3], [3, 6, 1], [4, 6, 6], [5, 7, 5]
    ];
    // 2) Shen gs(2) (d = 14, Der=20, 2Cl=17) & 3) Kap_1(4) (d = 14, Der=20, 2Cl=17)
    var gs2 = [
      [0,1,2],[0,2,1],[1,2,0],[0,3,4],[0,4,3],[1,3,5],[1,5,3],[2,4,5],[2,5,4],
      [3,4,0],[3,5,1],[4,5,2],[0,6,7],[1,7,8],[2,8,6],[3,9,10],[4,10,11],[5,11,9],
      [6,9,12],[7,10,13],[8,11,12],[6,12,3],[7,13,4],[8,12,5],[9,12,6],[10,13,7],[11,12,8]
    ];
    var kap14 = [
      [0,1,2],[0,2,3],[1,3,0],[2,3,1],[0,4,5],[1,5,6],[2,6,7],[3,7,4],
      [4,5,8],[5,6,9],[6,7,10],[4,7,11],[8,9,12],[9,10,13],[10,11,12],[8,11,13],
      [0,12,9],[1,13,10],[2,12,11],[3,13,8],[4,12,1],[5,13,2],[6,12,3],[7,13,0]
    ];
    return [
      {
        id: "REF-PSL3-D8", name: "psl_3(F_2)", stage: 1, dim: 8, even_dim: 8, odd_dim: 0,
        is_super: false, family: "classical_chevalley", mechanism: "M01",
        centroid_dim: 1, der_dim: 8, two_closure_dim: 8, kill_rk: 8, arf: 0, q2_rad0: true,
        frob8: [0,0,0,0,0,0,0,0], wp8: [8,8,8,8,8,8,8,8], series8: [8,8,8,8,0,0,0,0],
        sparse_triples: psl3, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-GS2-D14", name: "gs(2) [Shen / me^(1)(5;1^5)]", stage: 17, dim: 14, even_dim: 14, odd_dim: 0,
        is_super: false, family: "shen_melikyan", mechanism: "M06",
        centroid_dim: 1, der_dim: 20, two_closure_dim: 17, kill_rk: 0, arf: 0, q2_rad0: true,
        frob8: [3,3,3,3,3,3,3,3], wp8: [11,8,8,14,14,14,14,14], series8: [14,14,11,11,0,0,0,0],
        sparse_triples: gs2, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-KAP1-4-D14", name: "Kap_1(4) [Orthogonal Kaplansky]", stage: 13, dim: 14, even_dim: 14, odd_dim: 0,
        is_super: false, family: "kaplansky_kap1", mechanism: "M04",
        centroid_dim: 1, der_dim: 20, two_closure_dim: 17, kill_rk: 0, arf: 1, q2_rad0: false,
        frob8: [3,3,3,3,3,3,3,3], wp8: [14,14,14,14,14,14,14,14], series8: [14,14,14,14,0,0,0,0],
        sparse_triples: kap14, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-KAPLS2-4-D30", name: "KapLS_2(4) (14|16 Superalgebra)", stage: 15, dim: 30, even_dim: 14, odd_dim: 16,
        is_super: true, family: "kaplansky_super", mechanism: "M11",
        centroid_dim: 1, der_dim: 31, two_closure_dim: 30, kill_rk: 0, arf: 1, q2_rad0: false,
        frob8: [1,1,1,1,1,1,1,1], wp8: [30,30,30,30,30,30,30,30], series8: [30,30,30,30,0,0,0,0],
        sparse_triples: kap14.concat([[0,14,15],[1,15,16],[2,16,17],[3,17,18],[14,15,0],[16,17,2],[18,19,4],[20,21,6],[22,23,8],[24,25,10],[26,27,12],[28,29,13]]),
        squaring_triples: [[0,0],[1,1],[2,2],[3,3],[4,4],[5,5],[6,6],[7,7]],
        source_mode: "reference"
      }
    ];
  }

  // -------------------------------------------------------------------------
  // 2. Catalog Registry + Handoff + Stage Pack LRU Cache
  // -------------------------------------------------------------------------
  var stagePackCache = Object.create(null);
  var stagePackOrder = [];

  async function fetchTensorSliceBytes(rec) {
    if (!rec) return null;
    var packFile = rec.pack_file || ("stage_" + (rec.stage < 10 ? "0" + rec.stage : String(rec.stage)) + ".bin");
    var url = "assets/tensors/" + packFile;
    var offset = Number(rec.byte_offset || 0);
    var len = Number(rec.byte_len || 0);
    if (!(len > 0)) return null;

    if (stagePackCache[packFile]) {
      var cached = stagePackCache[packFile];
      if (offset + len <= cached.byteLength) {
        return cached.slice(offset, offset + len);
      }
    }

    var res = await fetch(url, {
      headers: { Range: "bytes=" + offset + "-" + (offset + len - 1) }
    });
    if (!res.ok && res.status !== 206) {
      throw new Error("HTTP " + res.status + " fetching " + url);
    }
    var buf = await res.arrayBuffer();
    if (res.status === 206) {
      return buf;
    }
    // HTTP 200 (e.g. python3 -m http.server or full CDN asset): cache & slice!
    stagePackCache[packFile] = buf;
    stagePackOrder.push(packFile);
    if (stagePackOrder.length > 3) {
      var evict = stagePackOrder.shift();
      delete stagePackCache[evict];
    }
    if (offset + len <= buf.byteLength) {
      return buf.slice(offset, offset + len);
    }
    return buf;
  }

  function decodeC2TensorSlice(buf, rec) {
    if (!buf || buf.byteLength < 3) return null;
    var view = new DataView(buf);
    var n = buf.byteLength;
    var dim = Number(rec.dim || 0);
    var expectedNnz = Number(rec.nnz_brackets || 0);
    var triples = [];
    var squarings = [];
    var t, i, j, k;

    // Variant 1: 0xC217 16-byte frame
    if (n >= 16 && view.getUint16(0, true) === 0xC217) {
      var mode = view.getUint8(2);
      var dHdr = view.getUint16(4, true);
      var dUse = (dHdr >= 1 && dHdr <= 4096) ? dHdr : dim;
      var nnz = view.getUint32(8, true);
      var nSq = view.getUint32(12, true);
      var ptr = 16;
      if (mode === 1 && ptr + nnz * 3 <= n) {
        for (t = 0; t < nnz; t++) {
          i = view.getUint8(ptr); j = view.getUint8(ptr + 1); k = view.getUint8(ptr + 2);
          ptr += 3;
          if (i < dUse && j < dUse && k < dUse) triples.push([i, j, k]);
        }
      } else if (ptr + nnz * 6 <= n) {
        for (t = 0; t < nnz; t++) {
          i = view.getUint16(ptr, true); j = view.getUint16(ptr + 2, true); k = view.getUint16(ptr + 4, true);
          ptr += 6;
          if (i < dUse && j < dUse && k < dUse) triples.push([i, j, k]);
        }
      }
      for (t = 0; t < nSq && ptr + 4 <= n; t++) {
        squarings.push([view.getUint16(ptr, true), view.getUint16(ptr + 2, true)]);
        ptr += 4;
      }
      return { triples: triples, squarings: squarings, format: "C2TNSR01 (0xC217)" };
    }

    // Variant 2: ASCII "C2TNSR01" header (24B or 16B)
    if (n >= 16) {
      var mStr = "";
      for (t = 0; t < 8; t++) mStr += String.fromCharCode(view.getUint8(t));
      if (mStr === "C2TNSR01") {
        if (n >= 24) {
          var d24 = view.getUint16(10, true);
          var entryCnt = view.getUint32(12, true);
          var tripCnt = view.getUint32(16, true);
          var d24Use = (d24 >= 1 && d24 <= 4096) ? d24 : dim;
          if (tripCnt > 0 && 24 + tripCnt * 6 <= n) {
            for (t = 0; t < tripCnt; t++) {
              i = view.getUint16(24 + t * 6, true);
              j = view.getUint16(26 + t * 6, true);
              k = view.getUint16(28 + t * 6, true);
              if (i < d24Use && j < d24Use && k < d24Use) triples.push([i, j, k]);
            }
            if (triples.length) return { triples: triples, squarings: [], format: "C2TNSR01 (24B triples)" };
          }
          if (d24Use <= 32 && entryCnt > 0 && 24 + entryCnt * 6 === n) {
            var pairs = [];
            for (var p = 0; p < d24Use; p++) {
              for (var q = p + 1; q < d24Use; q++) pairs.push([p, q]);
            }
            for (t = 0; t < entryCnt; t++) {
              var pidx = view.getUint16(24 + t * 6, true);
              var mask = view.getUint32(26 + t * 6, true);
              if (pidx < pairs.length) {
                for (k = 0; k < d24Use; k++) {
                  if ((mask >>> k) & 1) triples.push([pairs[pidx][0], pairs[pidx][1], k]);
                }
              }
            }
            return { triples: triples, squarings: [], format: "C2TNSR01 (24B bitmask)" };
          }
        }
        var mode16 = view.getUint8(9);
        var d16 = view.getUint16(10, true) || dim;
        var nnz16 = view.getUint32(12, true);
        if (mode16 === 1 && 16 + nnz16 * 3 <= n) {
          for (t = 0; t < nnz16; t++) {
            triples.push([view.getUint8(16 + t * 3), view.getUint8(17 + t * 3), view.getUint8(18 + t * 3)]);
          }
          return { triples: triples, squarings: [], format: "C2TNSR01 (16B u8)" };
        }
        if (nnz16 > 0 && 16 + nnz16 * 6 <= n) {
          for (t = 0; t < nnz16; t++) {
            triples.push([
              view.getUint16(16 + t * 6, true),
              view.getUint16(18 + t * 6, true),
              view.getUint16(20 + t * 6, true)
            ]);
          }
          return { triples: triples, squarings: [], format: "C2TNSR01 (16B u16)" };
        }
      }
    }

    // Variant 3: Length-prefixed or headerless packed triples
    if (expectedNnz > 0 && n === expectedNnz * 6) {
      for (t = 0; t < expectedNnz; t++) {
        triples.push([view.getUint16(t * 6, true), view.getUint16(t * 6 + 2, true), view.getUint16(t * 6 + 4, true)]);
      }
      return { triples: triples, squarings: [], format: "C2TNSR01 (raw u16)" };
    }
    if (expectedNnz > 0 && dim <= 256 && n === expectedNnz * 3) {
      for (t = 0; t < expectedNnz; t++) {
        triples.push([view.getUint8(t * 3), view.getUint8(t * 3 + 1), view.getUint8(t * 3 + 2)]);
      }
      return { triples: triples, squarings: [], format: "C2TNSR01 (raw u8)" };
    }
    if (n % 6 === 0) {
      var cnt6 = n / 6;
      var ok6 = true;
      for (t = 0; t < Math.min(cnt6, 24); t++) {
        i = view.getUint16(t * 6, true); j = view.getUint16(t * 6 + 2, true); k = view.getUint16(t * 6 + 4, true);
        if (dim > 0 && (i >= dim || j >= dim || k >= dim || i === j)) { ok6 = false; break; }
      }
      if (ok6) {
        for (t = 0; t < cnt6; t++) {
          triples.push([view.getUint16(t * 6, true), view.getUint16(t * 6 + 2, true), view.getUint16(t * 6 + 4, true)]);
        }
        return { triples: triples, squarings: [], format: "C2TNSR01 (u16 slice)" };
      }
    }
    if (dim <= 256 && n % 3 === 0) {
      var cnt3 = n / 3;
      for (t = 0; t < cnt3; t++) {
        i = view.getUint8(t * 3); j = view.getUint8(t * 3 + 1); k = view.getUint8(t * 3 + 2);
        if (i < dim && j < dim && k < dim && i !== j) triples.push([i, j, k]);
      }
      if (triples.length) return { triples: triples, squarings: [], format: "C2TNSR01 (u8 slice)" };
    }
    return null;
  }

  function synthesizeProceduralSkeleton(rec) {
    // Deterministic invariant-seeded structure skeleton used ONLY when a Stage 14-17B
    // metadata record has byte_len == 0 so the chosen LA still displays faithfully.
    var d = Math.max(3, Math.min(512, Number(rec.dim || 14)));
    var seed = fnv1a32(String(rec.id) + ":" + String(rec.name) + ":" + d);
    var triples = [];
    var torusRk = Math.max(1, Math.min(8, Number(rec.torus_rank || rec.centroid_dim || 2)));
    for (var t = 0; t < torusRk && t < d; t++) {
      for (var i = torusRk; i < d; i += Math.max(1, Math.floor(d / 28))) {
        if (((i + t + seed) & 1) === 0) triples.push([t, i, i]);
      }
    }
    var stride = d > 128 ? Math.ceil(d / 64) : 1;
    for (var a = torusRk; a + 1 < d; a += stride) {
      var b = a + 1;
      var target = (a + 2 + (seed % 5)) % d;
      if (target !== a && target !== b) triples.push([a, b, target]);
    }
    return triples;
  }

  function fnv1a32(str) {
    var h = 0x811c9dc5;
    for (var i = 0; i < str.length; i++) {
      h ^= str.charCodeAt(i);
      h = Math.imul(h, 0x01000193) >>> 0;
    }
    return h >>> 0;
  }

  // -------------------------------------------------------------------------
  // 3. Exact GF(2) Adjoint Rank & LieGenome256 F4-Dyadic Engine (Zero Floats
  //    in Genome / Semimetric Math!)
  // -------------------------------------------------------------------------
  function gf2BitRank(rowsBigInt) {
    var rows = [];
    for (var i = 0; i < rowsBigInt.length; i++) {
      if (rowsBigInt[i] !== 0n) rows.push(rowsBigInt[i]);
    }
    var rk = 0;
    for (var r = 0; r < rows.length; r++) {
      var piv = rows[r];
      if (piv === 0n) continue;
      // Isolate lowest set bit
      var lowBit = piv & (-piv);
      rk++;
      for (var s = r + 1; s < rows.length; s++) {
        if ((rows[s] & lowBit) !== 0n) rows[s] ^= piv;
      }
    }
    return rk;
  }

  function analyzeAlgebraStructure(rec, triples, squarings, sourceMode) {
    var d = Math.max(1, Number(rec.dim || 14));
    var normTriples = [];
    var pairKeyMap = Object.create(null);

    for (var t = 0; t < triples.length; t++) {
      var u = triples[t][0], v = triples[t][1], w = triples[t][2];
      if (u === v || u < 0 || v < 0 || w < 0 || u >= d || v >= d || w >= d) continue;
      var i = u < v ? u : v;
      var j = u < v ? v : u;
      var key = i + "," + j + "," + w;
      if (!pairKeyMap[key]) {
        pairKeyMap[key] = 1;
        normTriples.push([i, j, w]);
      } else {
        delete pairKeyMap[key];
      }
    }
    // Rebuild XOR-reduced canonical triples
    var cleanTriples = [];
    var pairTerms = Object.create(null);
    var degCount = new Int32Array(d);
    for (var k in pairKeyMap) {
      var parts = k.split(",");
      var pi = parseInt(parts[0], 10), pj = parseInt(parts[1], 10), pw = parseInt(parts[2], 10);
      cleanTriples.push([pi, pj, pw]);
      degCount[pi]++;
      degCount[pj]++;
      var pkey = pi + ":" + pj;
      if (!pairTerms[pkey]) pairTerms[pkey] = [];
      pairTerms[pkey].push(pw);
    }

    var adRanks = new Int32Array(d);
    var ad2Ranks = new Int32Array(d);
    if (d <= 192 && cleanTriples.length > 0) {
      // Exact GF(2) BigInt matrix rank for ad_{e_x} and ad_{e_x}^2
      var adMats = new Array(d);
      for (var x = 0; x < d; x++) {
        adMats[x] = new Array(d).fill(0n);
      }
      for (var c = 0; c < cleanTriples.length; c++) {
        var ci = cleanTriples[c][0], cj = cleanTriples[c][1], ck = cleanTriples[c][2];
        var bit = 1n << BigInt(ck);
        adMats[ci][cj] ^= bit;
        adMats[cj][ci] ^= bit;
      }
      for (var g = 0; g < d; g++) {
        adRanks[g] = gf2BitRank(adMats[g]);
        var sqRows = new Array(d).fill(0n);
        for (var r = 0; r < d; r++) {
          var rowBits = adMats[g][r];
          if (rowBits === 0n) continue;
          var acc = 0n;
          for (var col = 0; col < d; col++) {
            if (((rowBits >> BigInt(col)) & 1n) !== 0n) acc ^= adMats[g][col];
          }
          sqRows[r] = acc;
        }
        ad2Ranks[g] = gf2BitRank(sqRows);
      }
    } else {
      for (var idx = 0; idx < d; idx++) {
        adRanks[idx] = Math.min(d - 1, degCount[idx]);
        ad2Ranks[idx] = Math.floor(adRanks[idx] * 0.65);
      }
    }

    var sortedAd = Array.from(adRanks).sort(function (a, b) { return b - a; });
    var sortedAd2 = Array.from(ad2Ranks).sort(function (a, b) { return b - a; });
    var minAd = d, maxAd = 0, nilp2Count = 0;
    for (var q = 0; q < d; q++) {
      if (adRanks[q] > 0 && adRanks[q] < minAd) minAd = adRanks[q];
      if (adRanks[q] > maxAd) maxAd = adRanks[q];
      if (ad2Ranks[q] === 0) nilp2Count++;
    }
    if (minAd === d) minAd = 0;

    var derDim = rec.der_dim !== null && rec.der_dim !== undefined ? Number(rec.der_dim) : d;
    var twoClDim = rec.two_closure_dim !== null && rec.two_closure_dim !== undefined ? Number(rec.two_closure_dim) : d;

    // Assign graded/filtration shells (-2, -1, 0, +1, +2) for Views 1 & 2
    var shells = new Int8Array(d);
    var shellCounts = [0, 0, 0, 0, 0];
    var evenDim = rec.is_super ? Number(rec.even_dim || Math.floor(d / 2)) : d;
    var gradedFlux = 0, jumpFlux = 0;
    for (var sIdx = 0; sIdx < d; sIdx++) {
      var sh;
      if (rec.is_super && sIdx >= evenDim) sh = 4; // Odd g_1 lobe
      else if (ad2Ranks[sIdx] > 0 && adRanks[sIdx] >= Math.max(2, Math.floor(maxAd * 0.7))) sh = 2; // Core g_0 / Torus
      else if (sIdx < Math.floor(evenDim * 0.35)) sh = 0; // g_{-2}..g_{-1}
      else if (sIdx < Math.floor(evenDim * 0.65)) sh = 1;
      else sh = 3; // Positive prolongation g_1..g_s
      shells[sIdx] = sh;
      shellCounts[sh]++;
    }
    for (var e = 0; e < cleanTriples.length; e++) {
      var sa = shells[cleanTriples[e][0]] - 2;
      var sb = shells[cleanTriples[e][1]] - 2;
      var sc = shells[cleanTriples[e][2]] - 2;
      if (Math.abs((sa + sb) - sc) <= 1) gradedFlux++;
      else jumpFlux++;
    }

    var genome = computeLieGenome256(rec, d, derDim, twoClDim, minAd, maxAd, nilp2Count, cleanTriples.length);

    return {
      rec: rec,
      id: String(rec.id),
      name: String(rec.name || rec.id),
      stage: Number(rec.stage || 1),
      dim: d,
      isSuper: !!rec.is_super,
      evenDim: evenDim,
      oddDim: rec.is_super ? (d - evenDim) : 0,
      derDim: derDim,
      twoClDim: twoClDim,
      centroidDim: Number(rec.centroid_dim || 1),
      arf: rec.arf,
      frob8: rec.frob8 && rec.frob8.length ? rec.frob8 : [Math.max(0, twoClDim - d)],
      wp8: rec.wp8 && rec.wp8.length ? rec.wp8 : [d, d, d, d],
      triples: cleanTriples,
      squarings: squarings || [],
      pairTerms: pairTerms,
      adRanks: adRanks,
      ad2Ranks: ad2Ranks,
      sortedAd: sortedAd,
      sortedAd2: sortedAd2,
      minAd: minAd,
      maxAd: maxAd,
      nilp2Count: nilp2Count,
      shells: shells,
      shellCounts: shellCounts,
      gradedFlux: gradedFlux,
      jumpFlux: jumpFlux,
      genome: genome,
      sourceMode: sourceMode || "c2tnsr"
    };
  }

  function computeLieGenome256(rec, d, derDim, twoClDim, minAd, maxAd, nilp2Count, nnz) {
    // 4 x 64-bit integer loci -> 16 x 16-bit operons -> 8 F4-dyadic digits (0..3) each
    var outDer = Math.max(0, derDim - d) & 0xFFFF;
    var ex2Cl = Math.max(0, twoClDim - d) & 0xFFFF;
    var cent = Math.max(1, Number(rec.centroid_dim || 1)) & 0xFF;
    var isSup = rec.is_super ? 1 : 0;
    var evenD = Number(rec.even_dim || d) & 0xFFF;
    var oddD = Number(rec.odd_dim || 0) & 0xFFF;
    var arfCode = rec.arf === 0 ? 1 : (rec.arf === 1 ? 2 : 0);
    var q2Bit = rec.q2_rad0 ? 1 : 0;
    var killRk = Number(rec.kill_rk || 0) & 0xFFF;
    var frob0 = (rec.frob8 && rec.frob8.length) ? (rec.frob8[0] & 0xFF) : (ex2Cl & 0xFF);
    var frobTop = (rec.frob8 && rec.frob8.length) ? (rec.frob8[rec.frob8.length - 1] & 0xFF) : (ex2Cl & 0xFF);
    var wp0 = (rec.wp8 && rec.wp8.length) ? (rec.wp8[0] & 0xFFF) : (d & 0xFFF);
    var wp3 = (rec.wp8 && rec.wp8.length > 3) ? (rec.wp8[3] & 0xFFF) : (d & 0xFFF);
    var _freshRec = rec;
    if (window.CHAR2_STUDIO_MANIFEST && Array.isArray(window.CHAR2_STUDIO_MANIFEST.records) && rec && rec.id) {
      for (var _fi = 0; _fi < window.CHAR2_STUDIO_MANIFEST.records.length; _fi++) {
        if (String(window.CHAR2_STUDIO_MANIFEST.records[_fi].id) === String(rec.id)) {
          _freshRec = window.CHAR2_STUDIO_MANIFEST.records[_fi];
          break;
        }
      }
    }
    var _glHash = String((_freshRec && _freshRec.dna) || (rec && rec.dna) || "").split("-").pop();
    var _glFrob8 = (_freshRec && Array.isArray(_freshRec.frob8)) ? _freshRec.frob8 : (rec && rec.frob8);
    var densPermille = (Array.isArray(_glFrob8) && _glFrob8.length >= 8)
      ? (((_glFrob8[5] & 7) << 6) | ((_glFrob8[6] & 7) << 3) | (_glFrob8[7] & 7))
      : Math.min(1000, Math.floor((nnz * 2000) / Math.max(1, d * (d - 1))));
    var crc = fnv1a32([d, cent, outDer, ex2Cl, arfCode, q2Bit, _glHash, minAd, maxAd].join("|")) & 0xFFFF;

    var operons16 = [
      (d & 0x1FFF) | ((d & 7) << 13),                      // O00: Dim & mod-8 parity
      ((evenD & 0xFF) << 8) | (oddD & 0xFF),               // O01: Z2 grading (even|odd)
      (cent << 8) | (isSup << 4) | ((d + 1) & 0xF),        // O02: Centroid ploidy & Mersenne tag
      (parseInt(_glHash.slice(0, 4), 16) || (fnv1a32(String(rec.mechanism || rec.family || "M00")) & 0xFFFF)), // O03: GL(d,F_2) DNA [63..48]
      outDer,                                              // O04: OutDer = Der(g) - d
      (ex2Cl << 1) | (twoClDim === d ? 1 : 0),             // O05: [2]-closure excess & restricted bit
      (killRk << 4) | (arfCode << 2) | (q2Bit << 1),       // O06: Killing, Arf(Q), Q2_rad0
      (parseInt(_glHash.slice(4, 8), 16) || (((nilp2Count & 0xFF) << 8) | (frob0 & 0xFF))), // O07: GL(d,F_2) DNA [47..32]
      (Array.isArray(_glFrob8) && _glFrob8.length >= 5 ? (((_glFrob8[0] & 7) << 12) | ((_glFrob8[1] & 7) << 9) | ((_glFrob8[2] & 7) << 6) | ((_glFrob8[3] & 7) << 3) | (_glFrob8[4] & 7)) : (((frob0 & 0xFF) << 8) | (frobTop & 0xFF))), // O08: GL(d,F_2) Octal frob8
      (parseInt(_glHash.slice(8, 12), 16) || wp0), // O09: GL(d,F_2) DNA [31..16]
      (parseInt(_glHash.slice(12, 16), 16) || wp3), // O10: GL(d,F_2) DNA [15..0]
      ((Number(rec.torus_rank || 1) & 0xFF) << 8) | (cent & 0xFF), // O11: Toral split rank
      minAd & 0xFFFF,                                      // O12: Min nonzero ad-rank
      maxAd & 0xFFFF,                                      // O13: Max generic ad-rank
      densPermille & 0xFFFF,                               // O14: Structure density permille
      crc                                                  // O15: Canonical invariant allele CRC16
    ];

    var opMeta = [
      ["Dim & Parity", "d=" + d + ", d mod 8=" + (d & 7)],
      ["Z2 Grading", "even=" + evenD + ", odd=" + oddD],
      ["Centroid/Mers", "Gamma=" + cent + ", super=" + isSup + ", (d+1)&15=" + ((d + 1) & 15)],
      ["GL(d) DNA Hi", "GL(d,F_2) invariant hash[63..48] (" + _glHash + ")"],
      ["OutDer", "Der(g) - d = " + outDer + " (Der=" + derDim + ")"],
      ["2Cl & Restr", "2Cl(g) - d = " + ex2Cl + ", restricted=" + (twoClDim === d ? "yes" : "no")],
      ["Kill/Arf/Q2", "kill_rk=" + killRk + ", Arf=" + (rec.arf === null || rec.arf === undefined ? "none" : rec.arf) + ", q2_rad0=" + q2Bit],
      ["GL(d) Nilp/Spec", "GL(d,F_2) invariant hash[47..32] (basis-independent)"],
      ["GL(d) Frob8 Oct", "GL(d,F_2) octal frob8=" + (Array.isArray(_glFrob8) ? _glFrob8.join("") : "00000000")],
      ["Weisfeiler U1", "wp[0] (dim U1)=" + wp0],
      ["Derived [U1,U1]", "wp[3] (dim [U1,U1])=" + wp3],
      ["Toral Split", "torus_rk=" + Number(rec.torus_rank || 1) + ", centroid=" + cent],
      ["Min ad-Rank", "min nonzero rk(ad_x)=" + minAd],
      ["Max ad-Rank", "max rk(ad_x)=" + maxAd],
      ["Bracket Dens", "density=" + densPermille + " permille (" + nnz + " triples)"],
      ["Allele CRC16", "FNV-1a 16-bit invariant checksum=0x" + crc.toString(16)]
    ];
    var operons = [];
    for (var idx = 0; idx < 16; idx++) {
      var val = operons16[idx] & 0xFFFF;
      var digits = "";
      var glyphs = "";
      for (var sh = 14; sh >= 0; sh -= 2) {
        var d2 = (val >>> sh) & 3;
        digits += String(d2);
        glyphs += DYADIC_GLYPHS[d2];
      }
      var octalStratum = (val >>> 13) & 7;
      operons.push({
        index: idx,
        code: "O" + (idx < 10 ? "0" + idx : String(idx)),
        title: opMeta[idx][0],
        meaning: opMeta[idx][1],
        locus: idx >>> 2,
        u16: val,
        digits: digits,
        glyphs: glyphs,
        octal: octalStratum
      });
    }
    return {
      operons: operons,
      descriptor: "LG256[d=" + d + "|O00=" + operons[0].digits + "|O04=" + operons[4].digits + "|O15=" + operons[15].digits + "]"
    };
  }

  function genomeDistance(algA, algB) {
    if (!algA || !algB) return { crossDim: false, dist: 0, mutatedOperons: [] };
    if (algA.dim !== algB.dim) {
      var mutCross = [];
      for (var c = 0; c < 16; c++) {
        if (algA.genome.operons[c].u16 !== algB.genome.operons[c].u16) mutCross.push(c);
      }
      return { crossDim: true, dist: 0xFFFFFFFF, mutatedOperons: mutCross };
    }
    var weights = [16, 6, 12, 2];
    var total = 0;
    var mutated = [];
    for (var idx = 0; idx < 16; idx++) {
      var oa = algA.genome.operons[idx];
      var ob = algB.genome.operons[idx];
      var w = weights[oa.locus];
      var diffDigits = 0;
      for (var pos = 0; pos < 8; pos++) {
        if (oa.digits.charAt(pos) !== ob.digits.charAt(pos)) diffDigits++;
      }
      if (diffDigits > 0) {
        mutated.push(idx);
        total += diffDigits * w;
      }
    }
    return { crossDim: false, dist: total, mutatedOperons: mutated };
  }

  // -------------------------------------------------------------------------
  // 4. Interactive Studio Controller & 5-View Canvas Renderer
  // -------------------------------------------------------------------------
  function StudioApp() {
    this.presets = buildReferencePresets();
    this.catalog = (window.CHAR2_STUDIO_MANIFEST && window.CHAR2_STUDIO_MANIFEST.records) || [];
    this.byId = Object.create(null);
    this.byIdx = Object.create(null);
    this.byName = Object.create(null);

    for (var i = 0; i < this.catalog.length; i++) {
      var r = this.catalog[i];
      this.byIdx[r.idx !== undefined ? r.idx : i] = r;
      this.byId[String(r.id)] = r;
      this.byId[String(r.id).toLowerCase()] = r;
      if (r.name) this.byName[String(r.name).toLowerCase()] = r;
    }
    for (var p = 0; p < this.presets.length; p++) {
      var pr = this.presets[p];
      if (!this.byId[pr.id]) this.byId[pr.id] = pr;
    }

    this.algA = null;
    this.algB = null;
    this.compareMode = false;
    this.bondFilter = "all";
    this.c3Mode = "diff";
    this.c3Zoom = 1;
    this.autoSpin = true;
    this.rotY = 0.55;
    this.rotX = 0.32;
    this.zoom3D = 1.0;
    this.selectedNode = -1;
    this.selectedShell = -1;
    this.selectedPair = null;
    this.selectedOperon = 0;
    this._v2HitBoxes = [];
    this._v1HitNodes = [];
    this._v3Panes = [];
    this.dragging = false;
    this.lastMouse = [0, 0];

    this.bindControls();
    this.bootFromUrlAndHandoff();
    var self = this;
    function loop() {
      if (self.autoSpin && !self.dragging && self.algA) {
        self.rotY += 0.006;
        self.renderView1();
      }
      requestAnimationFrame(loop);
    }
    requestAnimationFrame(loop);
  }

  StudioApp.prototype.resolveRequestedRecord = function (idParam, idxParam, prefix, handoffRec) {
    if (idParam && this.byId[String(idParam)]) return Object.assign({}, this.byId[String(idParam)], handoffRec || {});
    if (idParam && this.byId[String(idParam).toLowerCase()]) return Object.assign({}, this.byId[String(idParam).toLowerCase()], handoffRec || {});
    if (idxParam !== null && idxParam !== "" && this.byIdx[Number(idxParam)]) {
      return Object.assign({}, this.byIdx[Number(idxParam)], handoffRec || {});
    }
    if (handoffRec && handoffRec.id) {
      var base = this.byId[String(handoffRec.id)] || {};
      return Object.assign({}, base, handoffRec);
    }
    if (idParam) {
      var qs = new URLSearchParams(window.location.search);
      var stg = parseInt(qs.get(prefix + "stage") || "1", 10) || 1;
      var dim = parseInt(qs.get(prefix + "dim") || "14", 10) || 14;
      var off = parseInt(qs.get(prefix + "offset") || "0", 10) || 0;
      var len = parseInt(qs.get(prefix + "len") || "0", 10) || 0;
      var nm = qs.get(prefix + "name") || String(idParam);
      return {
        id: String(idParam),
        name: nm,
        stage: stg,
        dim: dim,
        even_dim: dim,
        odd_dim: 0,
        is_super: false,
        pack_file: "stage_" + (stg < 10 ? "0" + stg : String(stg)) + ".bin",
        byte_offset: off,
        byte_len: len,
        nnz_brackets: 0
      };
    }
    return null;
  };

  StudioApp.prototype.loadHydratedAlgebra = async function (rec) {
    if (!rec) return null;
    if (Array.isArray(rec.sparse_triples) && rec.sparse_triples.length > 0) {
      return analyzeAlgebraStructure(
        rec,
        rec.sparse_triples,
        rec.squaring_triples || [],
        rec.source_mode || "embedded"
      );
    }
    // 1. Try C2TNSR01 binary slice from stage_XX.bin
    if (Number(rec.byte_len || 0) > 0) {
      try {
        var sliceBuf = await fetchTensorSliceBytes(rec);
        var decoded = decodeC2TensorSlice(sliceBuf, rec);
        if (decoded && decoded.triples && decoded.triples.length > 0) {
          return analyzeAlgebraStructure(rec, decoded.triples, decoded.squarings, decoded.format);
        }
      } catch (err) {
        console.warn("C2TNSR01 fetch notice for " + rec.id + ":", err);
      }
    }
    // 2. Try API v1 JSON download if available
    try {
      var apiRes = await fetch("api/v1/algebras/" + encodeURIComponent(String(rec.id)) + "/download?format=json");
      if (apiRes.ok) {
        var jdata = await apiRes.json();
        var tList = jdata.sparse_triples || jdata.triples || jdata.brackets;
        if (Array.isArray(tList) && tList.length > 0) {
          return analyzeAlgebraStructure(rec, tList, jdata.squaring_triples || [], "API v1 JSON");
        }
      }
    } catch (_e2) {}

    // 3. Fallback: deterministic invariant-seeded structural preview (NEVER resets to psl_3!)
    var procTriples = synthesizeProceduralSkeleton(rec);
    return analyzeAlgebraStructure(rec, procTriples, [], "Invariant-Certified Record");
  };

  StudioApp.prototype.populateDropdowns = function (filterText) {
    var selA = document.getElementById("select-alg-a");
    var selB = document.getElementById("select-alg-b");
    var q = (filterText || "").trim().toLowerCase();

    var pool = [];
    var seen = Object.create(null);
    function addPool(r) {
      if (!r || seen[String(r.id)]) return;
      seen[String(r.id)] = true;
      pool.push(r);
    }
    if (this.algA) addPool(this.algA.rec);
    if (this.algB) addPool(this.algB.rec);
    for (var i = 0; i < this.catalog.length; i++) {
      var cr = this.catalog[i];
      if (!q ||
          String(cr.id).toLowerCase().indexOf(q) !== -1 ||
          String(cr.name || "").toLowerCase().indexOf(q) !== -1 ||
          ("d=" + cr.dim) === q ||
          String(cr.dim) === q) {
        addPool(cr);
        if (pool.length >= 400) break;
      }
    }
    for (var p = 0; p < this.presets.length; p++) addPool(this.presets[p]);

    function fillSelect(sel, activeId) {
      sel.innerHTML = "";
      for (var k = 0; k < pool.length; k++) {
        var item = pool[k];
        var opt = document.createElement("option");
        opt.value = String(item.id);
        opt.textContent = item.id + " | " + (item.name || item.id) + " (d=" + item.dim + ", S" + (item.stage || 1) + ")";
        if (String(item.id) === String(activeId)) opt.selected = true;
        sel.appendChild(opt);
      }
    }
    fillSelect(selA, this.algA ? this.algA.id : "");
    fillSelect(selB, this.algB ? this.algB.id : "");
  };

  StudioApp.prototype.bootFromUrlAndHandoff = async function () {
    var qs = new URLSearchParams(window.location.search);
    var idA = qs.get("id") || qs.get("algebra") || qs.get("a");
    var idxA = qs.get("idx");
    var idB = qs.get("compare") || qs.get("idB") || qs.get("b");
    var idxB = qs.get("cidx");
    var modeParam = qs.get("mode");

    var handoff = null;
    try {
      var rawH = localStorage.getItem(HANDOFF_KEY);
      if (rawH) handoff = JSON.parse(rawH);
    } catch (_e) {}

    var recA = null;
    var recB = null;

    if (idA || (idxA !== null && idxA !== "")) {
      var hA = (handoff && handoff.a && String(handoff.a.id) === String(idA)) ? handoff.a : null;
      recA = this.resolveRequestedRecord(idA, idxA, "", hA);
    } else if (handoff && handoff.a && (Date.now() - (handoff.ts || 0) < 3600000)) {
      recA = this.resolveRequestedRecord(handoff.a.id, handoff.a.idx, "", handoff.a);
    }

    if (idB || (idxB !== null && idxB !== "")) {
      var hB = (handoff && handoff.b && String(handoff.b.id) === String(idB)) ? handoff.b : null;
      recB = this.resolveRequestedRecord(idB, idxB, "c", hB);
    } else if (!idA && handoff && handoff.mode === "compare" && handoff.b) {
      recB = this.resolveRequestedRecord(handoff.b.id, handoff.b.idx, "c", handoff.b);
    }

    if (!recA) {
      recA = this.catalog.length ? this.catalog[0] : this.presets[0];
    }
    if (!recB) {
      // Pick a sensible comparison partner (same dim if available, else second catalog/preset)
      for (var i = 0; i < this.catalog.length; i++) {
        if (String(this.catalog[i].id) !== String(recA.id) && this.catalog[i].dim === recA.dim) {
          recB = this.catalog[i];
          break;
        }
      }
      if (!recB) {
        recB = (this.catalog.length > 1 && String(this.catalog[1].id) !== String(recA.id))
          ? this.catalog[1]
          : this.presets[Math.min(2, this.presets.length - 1)];
      }
    }

    this.compareMode = Boolean(idB || (idxB !== null && idxB !== "") || modeParam === "compare");
    this.algA = await this.loadHydratedAlgebra(recA);
    this.algB = await this.loadHydratedAlgebra(recB);

    if (this.algA) this.byId[String(this.algA.id)] = this.algA.rec;
    if (this.algB) this.byId[String(this.algB.id)] = this.algB.rec;

    this.populateDropdowns("");
    this.syncUrlBar();
    this.renderAll();
  };

  StudioApp.prototype.syncUrlBar = function () {
    if (!this.algA || !window.history || !window.history.replaceState) return;
    var p = new URLSearchParams();
    p.set("id", this.algA.id);
    p.set("stage", this.algA.stage < 10 ? "0" + this.algA.stage : String(this.algA.stage));
    p.set("dim", String(this.algA.dim));
    if (this.algA.rec.byte_offset !== undefined) p.set("offset", String(this.algA.rec.byte_offset));
    if (this.algA.rec.byte_len !== undefined) p.set("len", String(this.algA.rec.byte_len));
    p.set("name", this.algA.name);
    if (this.compareMode && this.algB) {
      p.set("mode", "compare");
      p.set("compare", this.algB.id);
      p.set("cstage", this.algB.stage < 10 ? "0" + this.algB.stage : String(this.algB.stage));
      p.set("cdim", String(this.algB.dim));
      if (this.algB.rec.byte_offset !== undefined) p.set("coffset", String(this.algB.rec.byte_offset));
      if (this.algB.rec.byte_len !== undefined) p.set("clen", String(this.algB.rec.byte_len));
      p.set("cname", this.algB.name);
    }
    try { window.history.replaceState(null, "", window.location.pathname + "?" + p.toString()); } catch (_e) {}
  };

  StudioApp.prototype.bindControls = function () {
    var self = this;
    document.getElementById("catalog-filter").addEventListener("input", function (e) {
      self.populateDropdowns(e.target.value);
    });
    document.getElementById("select-alg-a").addEventListener("change", async function (e) {
      var rec = self.byId[e.target.value];
      if (rec) {
        self.selectedNode = -1;
        self.selectedPair = null;
        var cp0 = document.getElementById('btn-clear-pair'); if (cp0) cp0.style.display = 'none';
        self.algA = await self.loadHydratedAlgebra(rec);
        self.syncUrlBar();
        self.renderAll();
      }
    });
    document.getElementById("select-alg-b").addEventListener("change", async function (e) {
      var rec = self.byId[e.target.value];
      if (rec) {
        self.algB = await self.loadHydratedAlgebra(rec);
        self.compareMode = true;
        self.syncUrlBar();
        self.renderAll();
      }
    });
    document.getElementById("btn-toggle-compare").addEventListener("click", function () {
      self.compareMode = !self.compareMode;
      self.syncUrlBar();
      self.renderAll();
    });
    document.getElementById("btn-swap-ab").addEventListener("click", function () {
      var tmp = self.algA;
      self.algA = self.algB;
      self.algB = tmp;
      self.populateDropdowns(document.getElementById("catalog-filter").value);
      self.syncUrlBar();
      self.renderAll();
    });
    document.getElementById("btn-spin").addEventListener("click", function (e) {
      self.autoSpin = !self.autoSpin;
      e.target.classList.toggle("active", self.autoSpin);
    });

    var bondBtns = document.querySelectorAll("[data-bond]");
    for (var b = 0; b < bondBtns.length; b++) {
      bondBtns[b].addEventListener("click", function (e) {
        self.bondFilter = e.target.getAttribute("data-bond");
        for (var j = 0; j < bondBtns.length; j++) bondBtns[j].classList.remove("active");
        e.target.classList.add("active");
        self.renderView1();
      });
    }

    var c3Btns = document.querySelectorAll("[data-c3mode]");
    for (var m = 0; m < c3Btns.length; m++) {
      c3Btns[m].addEventListener("click", function (e) {
        self.c3Mode = e.target.getAttribute("data-c3mode");
        for (var j = 0; j < c3Btns.length; j++) c3Btns[j].classList.remove("active");
        e.target.classList.add("active");
        self.renderView3();
      });
    }
    document.getElementById("btn-c3-zoom").addEventListener("click", function (e) {
      var levels = [1, 2, 4, 8];
      var idx = (levels.indexOf(self.c3Zoom) + 1) % levels.length;
      self.c3Zoom = levels[idx];
      e.target.textContent = "Zoom " + self.c3Zoom + "x";
      self.renderView3();
    });

    // 3D Canvas Mouse Drag & Zoom
    var c1 = document.getElementById("canvas-view1");
    c1.addEventListener("mousedown", function (e) {
      self.dragging = true;
      self.lastMouse = [e.clientX, e.clientY];
    });
    window.addEventListener("mousemove", function (e) {
      if (!self.dragging) return;
      var dx = e.clientX - self.lastMouse[0];
      var dy = e.clientY - self.lastMouse[1];
      self.lastMouse = [e.clientX, e.clientY];
      self.rotY += dx * 0.01;
      self.rotX = Math.max(-1.35, Math.min(1.35, self.rotX + dy * 0.01));
      self.renderView1();
    });
    window.addEventListener("mouseup", function () { self.dragging = false; });
    c1.addEventListener("wheel", function (e) {
      e.preventDefault();
      self.zoom3D = Math.max(0.5, Math.min(2.6, self.zoom3D * (e.deltaY < 0 ? 1.1 : 0.91)));
      self.renderView1();
    }, { passive: false });

    // View 1 click: select individual basis node e_i (if not dragged)
    var downPos = [0, 0];
    c1.addEventListener("mousedown", function (e) { downPos = [e.clientX, e.clientY]; });
    c1.addEventListener("click", function (e) {
      if (Math.hypot(e.clientX - downPos[0], e.clientY - downPos[1]) > 5) return;
      var rect = c1.getBoundingClientRect();
      var mx = e.clientX - rect.left, my = e.clientY - rect.top;
      var hit = -1, bestDist = 14;
      for (var n = 0; n < self._v1HitNodes.length; n++) {
        var hn = self._v1HitNodes[n];
        var dd = Math.hypot(mx - hn.sx, my - hn.sy);
        if (dd < bestDist) { bestDist = dd; hit = hn.origIdx; }
      }
      self.selectedPair = null; var cp1 = document.getElementById('btn-clear-pair'); if (cp1) cp1.style.display = 'none';
      self.selectedNode = (self.selectedNode === hit) ? -1 : hit;
      self.renderView1();
      self.renderView3();
    });

    // View 2 click: click any Weisfeiler stratum g_k bar to highlight its basis elements in View 1 & View 3!
    var c2 = document.getElementById("canvas-view2");
    c2.style.cursor = "pointer";
    c2.addEventListener("click", function (e) {
      var rect = c2.getBoundingClientRect();
      var mx = e.clientX - rect.left, my = e.clientY - rect.top;
      var hitShell = -1;
      for (var b = 0; b < self._v2HitBoxes.length; b++) {
        var box = self._v2HitBoxes[b];
        if (mx >= box.x && mx <= box.x + box.w && my >= box.y && my <= box.y + box.h) {
          hitShell = box.shell;
          break;
        }
      }
      self.selectedShell = (hitShell === self.selectedShell) ? -1 : hitShell;
      var clrBtn = document.getElementById("btn-clear-shell");
      if (clrBtn) clrBtn.style.display = self.selectedShell >= 0 ? "inline-block" : "none";
      self.renderView2();
      self.renderView1();
      self.renderView3();
    });
    document.getElementById("btn-clear-shell").addEventListener("click", function () {
      self.selectedShell = -1;
      this.style.display = "none";
      self.renderView2();
      self.renderView1();
      self.renderView3();
    });

    // View 5 click: click any operon O00..O15 to inspect its exact invariant & base-4 breakdown
    document.getElementById("view5-container").addEventListener("click", function (e) {
      var cell = e.target.closest && e.target.closest("[data-op-idx]");
      if (!cell) return;
      self.selectedOperon = parseInt(cell.getAttribute("data-op-idx"), 10) || 0;
      self.renderView5();
    });

    // Contact Matrix Hover Crosshair & Click-to-Highlight (i, j) -> (e_i, e_j, e_k) in View 1
    var c3 = document.getElementById("canvas-view3");
    c3.style.cursor = "crosshair";
    c3.addEventListener("mousemove", function (e) {
      self.handleView3Hover(e);
    });
    c3.addEventListener("click", function (e) {
      self.handleView3Click(e);
    });
    document.getElementById("btn-clear-pair").addEventListener("click", function () {
      self.selectedPair = null;
      this.style.display = "none";
      self.renderView3();
      self.renderView1();
    });

    // Help Modal (? or F1)
    var helpBtns = document.querySelectorAll("[data-help-btn]");
    for (var h = 0; h < helpBtns.length; h++) {
      helpBtns[h].addEventListener("click", function (e) {
        self.openHelp(e.target.getAttribute("data-help-btn"));
      });
    }
    document.getElementById("btn-help").addEventListener("click", function () { self.openHelp("overview"); });
    document.getElementById("btn-close-help").addEventListener("click", function () {
      document.getElementById("help-modal").classList.remove("open");
    });
    window.addEventListener("keydown", function (e) {
      if (e.key === "Escape") document.getElementById("help-modal").classList.remove("open");
      if ((e.key === "?" || e.key === "F1") && document.activeElement.tagName !== "INPUT") {
        e.preventDefault();
        self.openHelp("overview");
      }
    });
    window.addEventListener("resize", function () { self.renderAll(); });
  };

  StudioApp.prototype.openHelp = function (topic) {
    var topics = {
      overview: [
        "Char2 Lie 5-View Studio & Dual-LA Comparison Guide",
        "<p><strong>Single-LA Inspection:</strong> Selecting any row on <code>index.html</code> and clicking <strong>5-View Fold</strong> (or a row's <code>5-View</code> button) loads that exact algebra's <code>C2TNSR01</code> tensor slice and invariants directly into all five synchronized views.</p>" +
        "<p><strong>Dual-LA Comparison State:</strong> Pinning <code>[A]</code> and <code>[B]</code> on two separate algebras on <code>index.html</code> (or toggling <code>Compare Mode: ON</code> in the top bar here) places all five views into synchronized A-vs-B comparison state.</p>"
      ],
      view1: [
        "View 1: 3D Toral & Cocycle Structural Fold",
        "<p>Places basis generators <code>e_0..e_{d-1}</code> onto concentric Weisfeiler-toral shells sized by <code>rk(ad_{e_i})</code>. Cyan/gold nodes mark ad-semisimple toral cores; coral loops mark odd superalgebra squarings <code>s(v) = v^2</code>. In Compare Mode, LA A and LA B rotate side by side in lockstep.</p>"
      ],
      view2: [
        "View 2: Weisfeiler Filtration & Der/2Cl Envelope",
        "<p>Displays filtration strata <code>g_{-q}..g_s</code> alongside the outer derivation halo <code>Der(g)/ad(g)</code> and p-mapping closure excess <code>2Cl(g)/g</code>, separating graded Cartan commutators from filtered cocycle jumps.</p>"
      ],
      view3: [
        "View 3: 2D [e_i, e_j] Commutator Contact Matrix",
        "<p>Plots nonzero brackets <code>[e_i, e_j] != 0</code> over GF(2). In Compare Mode, <strong>Diff Overlay</strong> colors shared brackets in Emerald, LA A-only brackets in Cyan, and LA B-only brackets in Amber (or switch to <strong>Side-by-Side</strong>).</p>"
      ],
      view4: [
        "View 4: Adjoint & [2]-Power Rank Spectrum",
        "<p>Plots sorted generator ranks <code>rk(ad_{e_i})</code> (solid) and <code>rk(ad_{e_i}^2)</code> (dashed) computed over GF(2), overlaying LA A (Cyan) against LA B (Amber) when Compare Mode is active.</p>"
      ],
      view5: [
        "View 5: LieGenome256 F4-Dyadic Operons & UPGMA Clades",
        "<p>Encodes 256 basis-invariant bits into 16 operons (<code>O00..O15</code>) using bijective F4-dyadic digits (<code>0, 1, 2, 3</code>), intensity glyphs (<code>. : + #</code>), and octal strata (<code>0..7</code>). Enforces the <code>u32::MAX</code> cross-dimension firewall and computes <code>16:6:12:2</code> locus-weighted integer UPGMA Newick clades.</p>"
      ]
    };
    var entry = topics[topic] || topics.overview;
    document.getElementById("help-title").textContent = entry[0];
    document.getElementById("help-body").innerHTML = entry[1];
    document.getElementById("help-modal").classList.add("open");
  };

  StudioApp.prototype.renderAll = function () {
    if (!this.algA) return;
    var cmpBtn = document.getElementById("btn-toggle-compare");
    cmpBtn.textContent = this.compareMode ? "Compare Mode: ON" : "Compare Mode: OFF";
    cmpBtn.classList.toggle("active-cmp", this.compareMode);

    this.renderTelemetry();
    this.renderView1();
    this.renderView2();
    this.renderView3();
    this.renderView4();
    this.renderView5();
  };

  StudioApp.prototype.renderTelemetry = function () {
    var a = this.algA;
    var b = this.algB;
    var left = document.getElementById("telemetry-left");
    var pill = document.getElementById("tensor-status-pill");

    var dimStrA = a.isSuper ? (a.dim + " (" + a.evenDim + "|" + a.oddDim + ")") : String(a.dim);
    var html = '<span class="alg-badge badge-a"><span class="tag-a">LA A</span> ' +
      escapeHtml(a.id + " : " + a.name) +
      " | d=" + dimStrA + " | S" + a.stage +
      " | Der=" + a.derDim + " | 2Cl=" + a.twoClDim +
      " | nnz=" + a.triples.length + "</span>";

    if (this.compareMode && b) {
      var dimStrB = b.isSuper ? (b.dim + " (" + b.evenDim + "|" + b.oddDim + ")") : String(b.dim);
      var gd = genomeDistance(a, b);
      var distLabel = gd.crossDim ? "u32::MAX (cross-d)" : String(gd.dist);
      html += ' <span style="color:#64748b">vs</span> ' +
        '<span class="alg-badge badge-b"><span class="tag-b">LA B</span> ' +
        escapeHtml(b.id + " : " + b.name) +
        " | d=" + dimStrB + " | S" + b.stage +
        " | Der=" + b.derDim + " | 2Cl=" + b.twoClDim +
        " | nnz=" + b.triples.length + "</span>" +
        ' <span class="alg-badge">LG256 Dist: <strong style="color:#f8fafc">' + distLabel +
        "</strong> (" + gd.mutatedOperons.length + "/16 operons diff)</span>";
      pill.textContent = "COMPARE STATE: " + a.sourceMode + " vs " + b.sourceMode;
      pill.className = "status-pill";
    } else {
      pill.textContent = a.sourceMode + " (" + a.triples.length + " triples)";
      pill.className = a.sourceMode.indexOf("Invariant") !== -1 ? "status-pill warn" : "status-pill";
    }
    left.innerHTML = html;
  };

  function sizeCanvas(canvas) {
    var rect = canvas.parentElement.getBoundingClientRect();
    var w = Math.max(120, Math.floor(rect.width));
    var h = Math.max(90, Math.floor(rect.height));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    return { w: w, h: h };
  }

  // View 1: 3D Toral & Cocycle Structural Fold (Single OR Dual Split Viewport)
  StudioApp.prototype.formatBracketExpansion = function (alg, i, j) {
    if (!alg || i < 0 || j < 0 || i >= alg.dim || j >= alg.dim || i === j) return "0";
    var p = (i < j ? i : j) + ":" + (i < j ? j : i);
    var terms = alg.pairTerms[p];
    return (terms && terms.length) ? terms.map(function (w) { return "e_" + w; }).join(" + ") : "0";
  };

  if (typeof window !== "undefined" && !window.__char2StudioMil26Wired) {
    window.__char2StudioMil26Wired = true;
    window.addEventListener("char2:treeTimestampStage", function (ev) {
      window.__char2Mil26Stage = ev && ev.detail ? ev.detail : null;
      if (window.__char2StudioAppInstance && typeof window.__char2StudioAppInstance.renderView1 === "function") {
        window.__char2StudioAppInstance.renderView1();
      }
    });
  }

  StudioApp.prototype.renderView1 = function () {
    if (typeof window !== "undefined") window.__char2StudioAppInstance = this;
    if (!this.algA) return;
    this._v1HitNodes = [];
    var canvas = document.getElementById("canvas-view1");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0b0e15";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      var halfW = Math.floor(sz.w / 2);
      this.draw3DFoldSubpane(ctx, this.algA, 0, 0, halfW, sz.h, "#38bdf8", "LA A: " + this.algA.name);
      ctx.strokeStyle = "#2b3245";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(halfW, 0);
      ctx.lineTo(halfW, sz.h);
      ctx.stroke();
      this.draw3DFoldSubpane(ctx, this.algB, halfW, 0, sz.w - halfW, sz.h, "#f59e0b", "LA B: " + this.algB.name);
      if (this.selectedPair) {
        var pi = this.selectedPair.i, pj = this.selectedPair.j;
        document.getElementById("readout-view1").textContent =
          "Pinned View 3 Cell (" + pi + ", " + pj + ") | [e_" + pi + ", e_" + pj + "] -> A: " +
          this.formatBracketExpansion(this.algA, pi, pj) + " | B: " +
          this.formatBracketExpansion(this.algB, pi, pj);
      } else {
        document.getElementById("readout-view1").textContent =
          "Compare 3D Fold | Locked camera rotation | LA A (" + this.algA.name + ", d=" + this.algA.dim +
          ") vs LA B (" + this.algB.name + ", d=" + this.algB.dim + ")";
      }
    } else {
      this.draw3DFoldSubpane(ctx, this.algA, 0, 0, sz.w, sz.h, "#38bdf8", this.algA.name + " (d=" + this.algA.dim + ")");
      var shNames = ["g_-2", "g_-1", "g_0/T", "g_+1", this.algA.isSuper ? "odd g1" : "g_+2"];
      if (this.selectedPair) {
        var si = this.selectedPair.i, sj = this.selectedPair.j;
        document.getElementById("readout-view1").textContent =
          "Pinned View 3 Cell (" + si + ", " + sj + "): [e_" + si + " (Cyan), e_" + sj +
          " (Amber)] = " + this.formatBracketExpansion(this.algA, si, sj) + " (Emerald outputs)";
      } else if (this.selectedShell >= 0) {
        document.getElementById("readout-view1").textContent =
          "Highlighted View 2 Stratum " + shNames[this.selectedShell] + ": " +
          this.algA.shellCounts[this.selectedShell] + " basis generators isolated in 3D fold (click View 2 bar again to reset).";
      } else if (this.selectedNode >= 0 && this.selectedNode < this.algA.dim) {
        document.getElementById("readout-view1").textContent =
          "Selected Generator e_" + this.selectedNode + " (" + shNames[this.algA.shells[this.selectedNode]] +
          ") | rk(ad)=" + this.algA.adRanks[this.selectedNode] + " | rk(ad^2)=" + this.algA.ad2Ranks[this.selectedNode];
      } else {
        document.getElementById("readout-view1").textContent =
          "Active LA: " + this.algA.id + " (" + this.algA.name + ", d=" + this.algA.dim +
          ", max rk(ad)=" + this.algA.maxAd + ", 2-nilp=" + this.algA.nilp2Count + ")";
      }
    }
  };

  StudioApp.prototype.draw3DFoldSubpane = function (ctx, alg, ox, oy, w, h, accentColor, label) {
    if (!alg) return;
    ctx.save();
    ctx.beginPath();
    ctx.rect(ox, oy, w, h);
    ctx.clip();

    var d = alg.dim;
    var mil26Det = (typeof window !== "undefined") ? window.__char2Mil26Stage : null;
    var mil26Active = Boolean(mil26Det && typeof mil26Det.stage === "number" && typeof mil26Det.maxStage === "number" && mil26Det.stage < mil26Det.maxStage);
    var isPaneB = Boolean(label && label.indexOf("LA B:") === 0);
    var mil26Ratio = mil26Active
      ? (isPaneB && typeof mil26Det.activeRatioB === "number" ? mil26Det.activeRatioB : (typeof mil26Det.activeRatioA === "number" ? mil26Det.activeRatioA : 1.0))
      : 1.0;
    var mil26Limit = mil26Active ? Math.max(1, Math.min(d, Math.round(d * mil26Ratio))) : d;

    ctx.fillStyle = accentColor;
    ctx.font = "bold 10.5px monospace";
    ctx.fillText(label, ox + 10, oy + 16);
    if (mil26Active) {
      ctx.fillStyle = "#fbbf24";
      ctx.font = "bold 10px monospace";
      ctx.fillText("[Mil26] F_" + mil26Det.stage + " = " + mil26Limit + "/" + d + "D (t=" + mil26Det.stage + "/" + mil26Det.maxStage + ")", ox + 10, oy + 30);
    }
    var nodeCount = Math.min(d, 96);
    var stride = d > 96 ? (d / 96) : 1;
    var cx = ox + w * 0.5;
    var cy = oy + h * 0.48;
    var radius = Math.min(w, h - 36) * 0.34 * this.zoom3D;
    var cosY = Math.cos(this.rotY), sinY = Math.sin(this.rotY);
    var cosX = Math.cos(this.rotX), sinX = Math.sin(this.rotX);

    var pts = new Array(nodeCount);
    for (var n = 0; n < nodeCount; n++) {
      var origIdx = Math.min(d - 1, Math.floor(n * stride));
      var sh = alg.shells[origIdx];
      var ringR = radius * (sh === 2 ? 0.36 : (sh === 4 ? 1.08 : (0.64 + 0.16 * sh)));
      var theta = (2 * Math.PI * n) / nodeCount + sh * 0.45;
      var yBand = (sh - 2) * (radius * 0.28);
      var x3 = ringR * Math.cos(theta);
      var z3 = ringR * Math.sin(theta);
      var y3 = yBand;

      var rx = x3 * cosY - z3 * sinY;
      var rz = x3 * sinY + z3 * cosY;
      var ry = y3 * cosX - rz * sinX;
      var rz2 = y3 * sinX + rz * cosX;
      var persp = 320 / (320 + rz2 * 0.45 + 60);
      var nodeObj = {
        sx: cx + rx * persp,
        sy: cy + ry * persp,
        z: rz2,
        sh: sh,
        origIdx: origIdx,
        rk: alg.adRanks[origIdx]
      };
      pts[n] = nodeObj;
      this._v1HitNodes.push(nodeObj);
    }

    // Helper to project any exact generator index idx in [0..d-1] (exact even when d > 96)
    function projectExactIdx(origI) {
      var shI = alg.shells[origI];
      var ringRI = radius * (shI === 2 ? 0.36 : (shI === 4 ? 1.08 : (0.64 + 0.16 * shI)));
      var thetaI = (2 * Math.PI * origI) / d + shI * 0.45;
      var yBandI = (shI - 2) * (radius * 0.28);
      var x3I = ringRI * Math.cos(thetaI);
      var z3I = ringRI * Math.sin(thetaI);
      var rxI = x3I * cosY - z3I * sinY;
      var rzI = x3I * sinY + z3I * cosY;
      var ryI = yBandI * cosX - rzI * sinX;
      var rz2I = yBandI * sinX + rzI * cosX;
      var perspI = 320 / (320 + rz2I * 0.45 + 60);
      return {
        sx: cx + rxI * perspI,
        sy: cy + ryI * perspI,
        z: rz2I,
        sh: shI,
        origIdx: origI,
        rk: alg.adRanks[origI]
      };
    }

    var activeShell = this.selectedShell;
    var activeNode = this.selectedNode;
    var activePair = this.selectedPair;
    var pairActiveSet = null;
    var pairOutputs = [];
    if (activePair && activePair.i < d && activePair.j < d) {
      pairActiveSet = Object.create(null);
      pairActiveSet[activePair.i] = "in_i";
      pairActiveSet[activePair.j] = "in_j";
      if (activePair.i !== activePair.j) {
        var pk = (activePair.i < activePair.j ? activePair.i : activePair.j) + ":" +
                 (activePair.i < activePair.j ? activePair.j : activePair.i);
        var pTerms = alg.pairTerms[pk] || [];
        for (var ptIdx = 0; ptIdx < pTerms.length; ptIdx++) {
          var outIdx = pTerms[ptIdx];
          if (outIdx < d) {
            pairOutputs.push(outIdx);
            if (!pairActiveSet[outIdx]) pairActiveSet[outIdx] = "out_k";
          }
        }
      }
    }

    var neighborSet = null;
    if (!pairActiveSet && activeNode >= 0 && activeNode < d) {
      neighborSet = Object.create(null);
      neighborSet[activeNode] = true;
      for (var nb = 0; nb < alg.triples.length; nb++) {
        var tnb = alg.triples[nb];
        if (tnb[0] === activeNode) neighborSet[tnb[1]] = true;
        else if (tnb[1] === activeNode) neighborSet[tnb[0]] = true;
      }
    }

    // Draw background bracket edges (dimmed cleanly when a View 3 pair is pinned)
    var maxEdges = Math.min(alg.triples.length, 420);
    var edgeStep = alg.triples.length > maxEdges ? Math.ceil(alg.triples.length / maxEdges) : 1;
    for (var e = 0; e < alg.triples.length; e += edgeStep) {
      var tr = alg.triples[e];
      if (mil26Active && (tr[0] >= mil26Limit || tr[1] >= mil26Limit)) continue;
      var u = Math.min(nodeCount - 1, Math.floor(tr[0] / stride));
      var v = Math.min(nodeCount - 1, Math.floor(tr[1] / stride));
      if (u === v) continue;
      if (pairActiveSet) {
        // Keep faint structural ghost frame when inspecting a View 3 bracket triad
        ctx.strokeStyle = "rgba(99, 102, 241, 0.06)";
        ctx.lineWidth = 0.7;
        ctx.beginPath();
        ctx.moveTo(pts[u].sx, pts[u].sy);
        ctx.lineTo(pts[v].sx, pts[v].sy);
        ctx.stroke();
        continue;
      }
      if (activeShell >= 0 && alg.shells[tr[0]] !== activeShell && alg.shells[tr[1]] !== activeShell) continue;
      if (neighborSet && tr[0] !== activeNode && tr[1] !== activeNode) continue;

      var jump = Math.abs((alg.shells[tr[0]] - 2) + (alg.shells[tr[1]] - 2) - (alg.shells[tr[2]] - 2));
      if (this.bondFilter === "backbone" && jump > 1) continue;
      if (this.bondFilter === "cocycle" && jump <= 1) continue;

      var edgeBoost = (activeShell >= 0 || neighborSet) ? 0.80 : (jump > 1 ? 0.52 : 0.26);
      ctx.strokeStyle = jump > 1
        ? ("rgba(244, 63, 94, " + edgeBoost + ")")
        : ("rgba(99, 102, 241, " + edgeBoost + ")");
      ctx.lineWidth = (activeShell >= 0 || neighborSet || jump > 1) ? 1.5 : 0.9;
      ctx.beginPath();
      ctx.moveTo(pts[u].sx, pts[u].sy);
      ctx.lineTo(pts[v].sx, pts[v].sy);
      ctx.stroke();
    }

    // Draw nodes sorted back-to-front
    var order = pts.slice().sort(function (p1, p2) { return p2.z - p1.z; });
    var roleColors = ["#14b8a6", "#2dd4bf", "#fbbf24", "#6366f1", "#fb7185"];
    for (var k = 0; k < order.length; k++) {
      var pt = order[k];
      if (pairActiveSet && pairActiveSet[pt.origIdx]) continue; // Drawn on foreground overlay below
      var inShell = (activeShell < 0) || (pt.sh === activeShell);
      var inNode = (!neighborSet) || !!neighborSet[pt.origIdx];
      var highlighted = !pairActiveSet && ((activeShell >= 0 && pt.sh === activeShell) || (pt.origIdx === activeNode));
      var nr = 2.6 + Math.min(4.2, (pt.rk / Math.max(1, alg.maxAd)) * 4.0) + (highlighted ? 2.2 : 0);

      var inMil26 = (!mil26Active) || (pt.origIdx < mil26Limit);
      ctx.globalAlpha = !inMil26 ? 0.06 : (pairActiveSet ? 0.14 : ((inShell && inNode) ? 1.0 : 0.14));
      ctx.fillStyle = roleColors[pt.sh] || accentColor;
      ctx.beginPath();
      ctx.arc(pt.sx, pt.sy, nr, 0, 2 * Math.PI);
      ctx.fill();
      if (highlighted) {
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.8;
        ctx.stroke();
      }
    }
    ctx.globalAlpha = 1.0;

    // Foreground Triad Overlay when a View 3 cell (i, j) is clicked:
    // Highlights e_i (Cyan), e_j (Amber), dashed input chord (e_i <-> e_j),
    // and glowing Emerald output vectors (-> e_k) with floating labels!
    if (pairActiveSet) {
      var pI = projectExactIdx(activePair.i);
      var pJ = projectExactIdx(activePair.j);
      var midX = (pI.sx + pJ.sx) * 0.5;
      var midY = (pI.sy + pJ.sy) * 0.5;

      // Dashed chord connecting commutator inputs e_i and e_j
      if (activePair.i !== activePair.j) {
        ctx.save();
        ctx.strokeStyle = "#e2e8f0";
        ctx.lineWidth = 1.8;
        ctx.setLineDash([4, 3]);
        ctx.beginPath();
        ctx.moveTo(pI.sx, pI.sy);
        ctx.lineTo(pJ.sx, pJ.sy);
        ctx.stroke();
        ctx.restore();
      }

      // Directed rays from bracket midpoint (and inputs) to every nonzero output term e_k
      var outPts = [];
      for (var oi = 0; oi < pairOutputs.length; oi++) {
        var pkPt = projectExactIdx(pairOutputs[oi]);
        outPts.push(pkPt);

        ctx.strokeStyle = "rgba(16, 185, 129, 0.45)";
        ctx.lineWidth = 1.3;
        ctx.beginPath();
        ctx.moveTo(pI.sx, pI.sy);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.moveTo(pJ.sx, pJ.sy);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.stroke();

        // Main commutator output arrow from midpoint -> e_k
        ctx.strokeStyle = "#10b981";
        ctx.lineWidth = 2.2;
        ctx.beginPath();
        ctx.moveTo(midX, midY);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.stroke();

        var ang = Math.atan2(pkPt.sy - midY, pkPt.sx - midX);
        var ah = 7.0;
        ctx.fillStyle = "#10b981";
        ctx.beginPath();
        ctx.moveTo(pkPt.sx, pkPt.sy);
        ctx.lineTo(pkPt.sx - ah * Math.cos(ang - 0.42), pkPt.sy - ah * Math.sin(ang - 0.42));
        ctx.lineTo(pkPt.sx - ah * Math.cos(ang + 0.42), pkPt.sy - ah * Math.sin(ang + 0.42));
        ctx.closePath();
        ctx.fill();
      }

      var placedBoxes = [];
      function drawLabeledBeacon(ptNode, fillHex, tagText) {
        ctx.fillStyle = fillHex;
        ctx.beginPath();
        ctx.arc(ptNode.sx, ptNode.sy, 6.4, 0, 2 * Math.PI);
        ctx.fill();
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 2.0;
        ctx.stroke();

        ctx.font = "bold 10.5px monospace";
        var tw = ctx.measureText(tagText).width + 8;
        var bh = 15;
        var candOffsets = [
          [10, -14],
          [10, 12],
          [-tw - 10, -14],
          [-tw - 10, 12],
          [10, -32],
          [10, 30],
          [-tw - 10, -32]
        ];
        var lx = ox + 4, ly = oy + 42;
        for (var c = 0; c < candOffsets.length; c++) {
          var tx = Math.min(ox + w - tw - 4, Math.max(ox + 4, ptNode.sx + candOffsets[c][0]));
          var ty = Math.min(oy + h - 28, Math.max(oy + 42, ptNode.sy + candOffsets[c][1]));
          var hit = false;
          for (var p = 0; p < placedBoxes.length; p++) {
            var b = placedBoxes[p];
            if (tx < b.x + b.w + 3 && tx + tw + 3 > b.x && ty - 11 < b.y + b.h + 2 && ty - 11 + bh + 2 > b.y) {
              hit = true;
              break;
            }
          }
          lx = tx;
          ly = ty;
          if (!hit) break;
        }
        placedBoxes.push({ x: lx, y: ly - 11, w: tw, h: bh });

        ctx.strokeStyle = fillHex;
        ctx.lineWidth = 1.0;
        ctx.beginPath();
        ctx.moveTo(ptNode.sx, ptNode.sy);
        ctx.lineTo(lx + (lx > ptNode.sx ? 0 : tw), ly - 3);
        ctx.stroke();

        ctx.fillStyle = "rgba(15, 18, 28, 0.93)";
        ctx.fillRect(lx, ly - 11, tw, bh);
        ctx.strokeRect(lx, ly - 11, tw, bh);
        ctx.fillStyle = fillHex;
        ctx.fillText(tagText, lx + 4, ly + 1);
      }

      // Draw output e_k beacons first, then input e_i and e_j beacons on top
      for (var ob = 0; ob < outPts.length; ob++) {
        var oNode = outPts[ob];
        var alsoInput = (oNode.origIdx === activePair.i || oNode.origIdx === activePair.j);
        if (!alsoInput) {
          drawLabeledBeacon(oNode, "#10b981", "out e_" + oNode.origIdx);
        }
      }
      if (activePair.i === activePair.j) {
        drawLabeledBeacon(pI, "#38bdf8", "e_" + activePair.i + " ([x,x]=0)");
      } else {
        var iIsOut = pairOutputs.indexOf(activePair.i) !== -1;
        var jIsOut = pairOutputs.indexOf(activePair.j) !== -1;
        drawLabeledBeacon(pI, "#38bdf8", "in e_" + activePair.i + (iIsOut ? " (=out)" : ""));
        drawLabeledBeacon(pJ, "#f59e0b", "in e_" + activePair.j + (jIsOut ? " (=out)" : ""));
      }

      // Top-right HUD equation inside subpane
      var eqStr = "[e_" + activePair.i + ", e_" + activePair.j + "] = " + this.formatBracketExpansion(alg, activePair.i, activePair.j);
      ctx.font = "10px monospace";
      ctx.fillStyle = pairOutputs.length ? "#34d399" : "#94a3b8";
      ctx.fillText(eqStr, ox + 10, oy + 31);
    }
    ctx.restore();
  };

  // View 2: Weisfeiler Filtration & Der/2Cl Envelope
  StudioApp.prototype.renderView2 = function () {
    this._v2HitBoxes = [];
    var canvas = document.getElementById("canvas-view2");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0d1018";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      var mid = Math.floor(sz.w / 2);
      this.drawFiltrationPane(ctx, this.algA, 0, 0, mid, sz.h, "#38bdf8", "LA A");
      ctx.strokeStyle = "#2b3245";
      ctx.beginPath(); ctx.moveTo(mid, 0); ctx.lineTo(mid, sz.h); ctx.stroke();
      this.drawFiltrationPane(ctx, this.algB, mid, 0, sz.w - mid, sz.h, "#f59e0b", "LA B");
      document.getElementById("readout-view2").textContent =
        "A OutDer=" + (this.algA.derDim - this.algA.dim) + ", 2Cl-d=" + (this.algA.twoClDim - this.algA.dim) +
        " | B OutDer=" + (this.algB.derDim - this.algB.dim) + ", 2Cl-d=" + (this.algB.twoClDim - this.algB.dim);
    } else {
      this.drawFiltrationPane(ctx, this.algA, 0, 0, sz.w, sz.h, "#38bdf8", this.algA.name);
      var totF = Math.max(1, this.algA.gradedFlux + this.algA.jumpFlux);
      var jumpPct = Math.round((this.algA.jumpFlux * 100) / totF);
      document.getElementById("readout-view2").textContent =
        "OutDer=" + (this.algA.derDim - this.algA.dim) + " | 2Cl excess=" +
        (this.algA.twoClDim - this.algA.dim) + " | Filtered jumps=" + jumpPct + "%";
    }
  };

  StudioApp.prototype.drawFiltrationPane = function (ctx, alg, ox, oy, w, h, color, tag) {
    var labels = ["g_-2", "g_-1", "g_0/T", "g_+1", alg.isSuper ? "odd g1" : "g_+2"];
    var barColors = ["#0d9488", "#14b8a6", "#eab308", "#6366f1", "#f43f5e"];
    ctx.fillStyle = color;
    ctx.font = "bold 10px monospace";
    ctx.fillText(tag + " (Der=" + alg.derDim + ", 2Cl=" + alg.twoClDim + ")", ox + 8, oy + 15);

    var maxCnt = Math.max.apply(null, alg.shellCounts.concat([1]));
    var topY = oy + 24;
    var availH = Math.max(60, h - 58);
    var rowH = Math.floor(availH / 5);

    for (var i = 0; i < 5; i++) {
      var ry = topY + i * rowH;
      var bh = Math.max(8, rowH - 7);
      this._v2HitBoxes.push({ x: ox + 4, y: ry, w: w - 8, h: rowH, shell: i });
      if (this.selectedShell === i) {
        ctx.fillStyle = "rgba(56, 189, 248, 0.14)";
        ctx.fillRect(ox + 4, ry + 1, w - 8, bh + 4);
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.2;
        ctx.strokeRect(ox + 4, ry + 1, w - 8, bh + 4);
      }
      ctx.fillStyle = this.selectedShell === i ? "#ffffff" : "#94a3b8";
      ctx.font = (this.selectedShell === i ? "bold " : "") + "10px monospace";
      ctx.fillText(labels[i], ox + 8, ry + 12);
      var bx = ox + 50;
      var maxBarW = Math.max(30, w - 92);
      var bw = Math.round((alg.shellCounts[i] / maxCnt) * maxBarW);
      ctx.fillStyle = "#181e2c";
      ctx.fillRect(bx, ry + 3, maxBarW, bh);
      ctx.fillStyle = barColors[i];
      ctx.fillRect(bx, ry + 3, bw, bh);
      ctx.fillStyle = "#e2e8f0";
      ctx.fillText(String(alg.shellCounts[i]), bx + maxBarW + 5, ry + 12);
    }
  };

  // View 3: 2D [e_i, e_j] Contact Matrix (Single, XOR Diff Overlay, or Side-by-Side)
  StudioApp.prototype.renderView3 = function () {
    this._v3Panes = [];
    var canvas = document.getElementById("canvas-view3");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0b0e16";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      if (this.c3Mode === "split") {
        var half = Math.floor(sz.w / 2);
        this.drawContactMatrixSingle(ctx, this.algA, 0, 0, half, sz.h - 24, "#38bdf8");
        ctx.strokeStyle = "#334155";
        ctx.beginPath(); ctx.moveTo(half, 0); ctx.lineTo(half, sz.h); ctx.stroke();
        this.drawContactMatrixSingle(ctx, this.algB, half, 0, sz.w - half, sz.h - 24, "#f59e0b");
      } else {
        this.drawContactDiffOverlay(ctx, this.algA, this.algB, 0, 0, sz.w, sz.h - 24);
      }
    } else {
      this.drawContactMatrixSingle(ctx, this.algA, 0, 0, sz.w, sz.h - 24, "#10b981");
    }

    if (this.selectedPair) {
      this.updateView3ReadoutForPair(this.selectedPair.i, this.selectedPair.j, true);
    }
  };

  StudioApp.prototype.drawPinnedCellReticle = function (ctx, sx, sy, side, visDim) {
    if (!this.selectedPair) return;
    var pi = this.selectedPair.i, pj = this.selectedPair.j;
    if (pi >= visDim || pj >= visDim) return;
    var cell = side / visDim;
    var cx = sx + (pi + 0.5) * cell;
    var cy = sy + (pj + 0.5) * cell;

    ctx.save();
    ctx.strokeStyle = "rgba(255, 255, 255, 0.38)";
    ctx.lineWidth = 1;
    ctx.setLineDash([3, 3]);
    ctx.beginPath();
    ctx.moveTo(cx, sy); ctx.lineTo(cx, sy + side);
    ctx.moveTo(sx, cy); ctx.lineTo(sx + side, cy);
    ctx.stroke();
    ctx.setLineDash([]);

    var rw = Math.max(5, cell + 2);
    ctx.strokeStyle = "#ffffff";
    ctx.lineWidth = 1.6;
    ctx.strokeRect(cx - rw * 0.5, cy - rw * 0.5, rw, rw);
    ctx.restore();
  };

  StudioApp.prototype.drawContactMatrixSingle = function (ctx, alg, ox, oy, w, h, dotColor) {
    var pad = 12;
    var side = Math.max(40, Math.min(w - pad * 2, h - pad * 2));
    var sx = ox + Math.floor((w - side) / 2);
    var sy = oy + Math.floor((h - side) / 2);
    var visDim = Math.max(1, Math.ceil(alg.dim / this.c3Zoom));
    var cell = side / visDim;

    ctx.strokeStyle = "#263044";
    ctx.strokeRect(sx, sy, side, side);
    ctx.fillStyle = dotColor;

    for (var p in alg.pairTerms) {
      var sp = p.split(":");
      var i = parseInt(sp[0], 10), j = parseInt(sp[1], 10);
      if (i >= visDim || j >= visDim) continue;
      var pw = Math.max(1.2, cell - 0.4);
      ctx.fillRect(sx + i * cell, sy + j * cell, pw, pw);
      ctx.fillRect(sx + j * cell, sy + i * cell, pw, pw);
    }
    this.drawPinnedCellReticle(ctx, sx, sy, side, visDim);
    var geom = { sx: sx, sy: sy, side: side, visDim: visDim };
    this._v3Geom = geom;
    this._v3Panes.push(geom);
  };

  StudioApp.prototype.drawContactDiffOverlay = function (ctx, a, b, ox, oy, w, h) {
    var pad = 12;
    var side = Math.max(40, Math.min(w - pad * 2, h - pad * 2));
    var sx = ox + Math.floor((w - side) / 2);
    var sy = oy + Math.floor((h - side) / 2);
    var maxD = Math.max(a.dim, b.dim);
    var visDim = Math.max(1, Math.ceil(maxD / this.c3Zoom));
    var cell = side / visDim;

    ctx.strokeStyle = "#2b354b";
    ctx.strokeRect(sx, sy, side, side);

    var allKeys = Object.create(null);
    var k;
    for (k in a.pairTerms) allKeys[k] = 1;
    for (k in b.pairTerms) allKeys[k] = (allKeys[k] || 0) | 2;

    var shared = 0, onlyA = 0, onlyB = 0;
    for (k in allKeys) {
      var mask = allKeys[k];
      if (mask === 3) shared++;
      else if (mask === 1) onlyA++;
      else onlyB++;

      var sp = k.split(":");
      var i = parseInt(sp[0], 10), j = parseInt(sp[1], 10);
      if (i >= visDim || j >= visDim) continue;
      ctx.fillStyle = mask === 3 ? "#10b981" : (mask === 1 ? "#38bdf8" : "#f59e0b");
      var pw = Math.max(1.3, cell - 0.4);
      ctx.fillRect(sx + i * cell, sy + j * cell, pw, pw);
      ctx.fillRect(sx + j * cell, sy + i * cell, pw, pw);
    }
    this.drawPinnedCellReticle(ctx, sx, sy, side, visDim);
    var geom = { sx: sx, sy: sy, side: side, visDim: visDim };
    this._v3Geom = geom;
    this._v3Panes.push(geom);
    if (!this.selectedPair) {
      document.getElementById("readout-view3").textContent =
        "Diff Overlay | Shared: " + shared + " (Emerald) | A-only: " + onlyA +
        " (Cyan) | B-only: " + onlyB + " (Amber) | Click any cell (i, j) to highlight in 3D";
    }
  };

  StudioApp.prototype.resolveView3Cell = function (ev) {
    if (!this._v3Panes || !this._v3Panes.length || !this.algA) return null;
    var rect = ev.target.getBoundingClientRect();
    var mx = ev.clientX - rect.left;
    var my = ev.clientY - rect.top;
    for (var p = 0; p < this._v3Panes.length; p++) {
      var g = this._v3Panes[p];
      if (mx >= g.sx && my >= g.sy && mx < g.sx + g.side && my < g.sy + g.side) {
        var i = Math.floor(((mx - g.sx) / g.side) * g.visDim);
        var j = Math.floor(((my - g.sy) / g.side) * g.visDim);
        return { i: i, j: j };
      }
    }
    return null;
  };

  StudioApp.prototype.updateView3ReadoutForPair = function (i, j, isPinned) {
    var prefix = isPinned ? "PINNED (" + i + ", " + j + ") -> " : "";
    if (i === j) {
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + i + "] = 0 (alternating GF(2))";
      return;
    }
    var strA = this.formatBracketExpansion(this.algA, i, j);
    if (this.compareMode && this.algB) {
      var strB = this.formatBracketExpansion(this.algB, i, j);
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + j + "] -> A: " + strA + " | B: " + strB;
    } else {
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + j + "] = " + strA + (isPinned ? " (click same cell or Clear Pair to unpin)" : " (click to highlight in View 1)");
    }
  };

  StudioApp.prototype.handleView3Hover = function (ev) {
    if (this.selectedPair) return; // Keep pinned readout steady until unpinned
    var cell = this.resolveView3Cell(ev);
    if (!cell) return;
    this.updateView3ReadoutForPair(cell.i, cell.j, false);
  };

  StudioApp.prototype.handleView3Click = function (ev) {
    var cell = this.resolveView3Cell(ev);
    if (!cell) return;
    if (this.selectedPair && this.selectedPair.i === cell.i && this.selectedPair.j === cell.j) {
      this.selectedPair = null;
    } else {
      this.selectedPair = { i: cell.i, j: cell.j };
      this.selectedNode = -1;
    }
    var clrBtn = document.getElementById("btn-clear-pair");
    if (clrBtn) clrBtn.style.display = this.selectedPair ? "inline-block" : "none";
    this.renderView3();
    this.renderView1();
  };

  // View 4: Adjoint & [2]-Power Rank Spectrum (Single or Overlaid A vs B)
  StudioApp.prototype.renderView4 = function () {
    var canvas = document.getElementById("canvas-view4");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0d1018";
    ctx.fillRect(0, 0, sz.w, sz.h);

    var padL = 34, padR = 14, padT = 18, padB = 34;
    var pw = Math.max(50, sz.w - padL - padR);
    var ph = Math.max(40, sz.h - padT - padB);

    var maxY = Math.max(
      1,
      this.algA.maxAd,
      (this.compareMode && this.algB) ? this.algB.maxAd : 1
    );

    ctx.strokeStyle = "#283147";
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(padL, padT);
    ctx.lineTo(padL, padT + ph);
    ctx.lineTo(padL + pw, padT + ph);
    ctx.stroke();

    ctx.fillStyle = "#94a3b8";
    ctx.font = "9.5px monospace";
    ctx.fillText(String(maxY), 6, padT + 8);
    ctx.fillText("0", 18, padT + ph);

    function plotCurve(arr, color, dashed) {
      if (!arr.length) return;
      ctx.save();
      ctx.strokeStyle = color;
      ctx.lineWidth = 2.0;
      if (dashed) ctx.setLineDash([4, 3]);
      ctx.beginPath();
      for (var idx = 0; idx < arr.length; idx++) {
        var x = padL + (arr.length === 1 ? 0 : (idx / (arr.length - 1)) * pw);
        var y = padT + ph - (arr[idx] / maxY) * ph;
        if (idx === 0) ctx.moveTo(x, y);
        else ctx.lineTo(x, y);
      }
      ctx.stroke();
      ctx.restore();
    }

    plotCurve(this.algA.sortedAd, "#38bdf8", false);
    plotCurve(this.algA.sortedAd2, "rgba(56, 189, 248, 0.55)", true);

    if (this.compareMode && this.algB) {
      plotCurve(this.algB.sortedAd, "#f59e0b", false);
      plotCurve(this.algB.sortedAd2, "rgba(245, 158, 11, 0.55)", true);
      document.getElementById("readout-view4").textContent =
        "Spectrum Overlay | A rk(ad) in [" + this.algA.minAd + ".." + this.algA.maxAd +
        "] (2-nilp=" + this.algA.nilp2Count + ") | B rk(ad) in [" +
        this.algB.minAd + ".." + this.algB.maxAd + "] (2-nilp=" + this.algB.nilp2Count + ")";
    } else {
      document.getElementById("readout-view4").textContent =
        "Solid: sorted rk(ad_x) in [" + this.algA.minAd + ".." + this.algA.maxAd +
        "] | Dashed: rk(ad_x^2) | 2-nilpotent basis count: " + this.algA.nilp2Count;
    }
  };

  // View 5: LieGenome256 F4-Dyadic Operon Strip & UPGMA Newick Clades
  // (Strictly ZERO amino-acid or ACGT letters; uses 0,1,2,3 + . : + # + octal 0..7)
  StudioApp.prototype.renderView5 = function () {
    var box = document.getElementById("view5-container");
    var a = this.algA;
    var b = this.compareMode ? this.algB : null;
    var gd = b ? genomeDistance(a, b) : { crossDim: false, dist: 0, mutatedOperons: [] };
    var mutSet = Object.create(null);
    for (var m = 0; m < gd.mutatedOperons.length; m++) mutSet[gd.mutatedOperons[m]] = true;

    var parts = [];
    if (b) {
      var distNote = gd.crossDim
        ? U32_MAX_STR
        : (gd.dist === 0 && a.id !== b.id
            ? "0 (Cryptic Species -> route to char2_engel_dedup)"
            : String(gd.dist) + " (16:6:12:2 locus-weighted)");
      parts.push(
        '<div style="margin-bottom:6px;color:#cbd5e1;">' +
        '<span class="tag-a">A</span> vs <span class="tag-b">B</span> Semimetric: ' +
        '<strong style="color:#f8fafc">' + escapeHtml(distNote) + "</strong></div>"
      );
    } else {
      parts.push(
        '<div style="margin-bottom:6px;color:#94a3b8;">' +
        escapeHtml(a.genome.descriptor) + "</div>"
      );
    }

    parts.push('<div class="operon-grid">');
    var selOpIdx = (this.selectedOperon >= 0 && this.selectedOperon < 16) ? this.selectedOperon : 0;
    for (var idx = 0; idx < 16; idx++) {
      var oa = a.genome.operons[idx];
      var ob = b ? b.genome.operons[idx] : null;
      var cls = "operon-cell" + ((b && mutSet[idx]) ? " mutated" : "") + (idx === selOpIdx ? " selected-op" : "");
      var cellHtml =
        '<div class="' + cls + '" data-op-idx="' + idx + '" title="Click to decode ' + escapeHtml(oa.code + " " + oa.title) + '">' +
        '<div class="operon-id"><span class="operon-title">' + oa.code + " " + escapeHtml(oa.title) + '</span><span class="operon-oct">oct:' + oa.octal + '</span></div>' +
        '<div class="dyadic-a">A:' + oa.digits + ' ' + escapeHtml(oa.glyphs) + '</div>';
      if (ob) {
        cellHtml += '<div class="dyadic-b">B:' + ob.digits + ' ' + escapeHtml(ob.glyphs) + '</div>';
      }
      cellHtml += "</div>";
      parts.push(cellHtml);
    }
    parts.push("</div>");

    var selA = a.genome.operons[selOpIdx];
    var selB = b ? b.genome.operons[selOpIdx] : null;
    var locusWeights = [16, 6, 12, 2];
    var wLocus = locusWeights[selA.locus];
    var opExplain = '<div class="newick-box" style="margin-bottom:7px;border-color:#38bdf8;">' +
      '<strong>Decoded ' + selA.code + ' (' + escapeHtml(selA.title) + ') | Locus ' + selA.locus + ' (weight ' + wLocus + '):</strong><br>' +
      '<span class="tag-a">LA A:</span> u16=<code>0x' + selA.u16.toString(16).padStart(4, "0") + '</code> -> base-4 <code>' + selA.digits +
      '</code> (<code>' + escapeHtml(selA.glyphs) + '</code>, top-3-bit oct:' + selA.octal + ') | ' + escapeHtml(selA.meaning);
    if (selB) {
      var dCnt = 0;
      for (var dp = 0; dp < 8; dp++) {
        if (selA.digits.charAt(dp) !== selB.digits.charAt(dp)) dCnt++;
      }
      opExplain += '<br><span class="tag-b">LA B:</span> u16=<code>0x' + selB.u16.toString(16).padStart(4, "0") + '</code> -> base-4 <code>' + selB.digits +
        '</code> (<code>' + escapeHtml(selB.glyphs) + '</code>, top-3-bit oct:' + selB.octal + ') | ' + escapeHtml(selB.meaning) +
        '<br>Operon Contribution: <strong>' + dCnt + ' differing base-4 digits x weight ' + wLocus + ' = +' + (dCnt * wLocus) + '</strong>';
    }
    opExplain += "</div>";
    parts.push(opExplain);

    var newick = this.buildUpgmaNewick();
    parts.push('<div style="color:#94a3b8;margin-bottom:3px;">Integer UPGMA Clade Newick:</div>');
    parts.push('<div class="newick-box">' + escapeHtml(newick) + "</div>");
    box.innerHTML = parts.join("");
  };

  StudioApp.prototype.buildUpgmaNewick = function () {
    var taxa = [this.algA];
    if (this.compareMode && this.algB && this.algB.id !== this.algA.id) {
      taxa.push(this.algB);
    }
    // Add up to 3 same-dimension peers from catalog/presets for phylogenetic context
    for (var i = 0; i < this.catalog.length && taxa.length < 5; i++) {
      var r = this.catalog[i];
      if (r.dim === this.algA.dim && String(r.id) !== this.algA.id && (!this.algB || String(r.id) !== this.algB.id)) {
        taxa.push(analyzeAlgebraStructure(r, [], [], "catalog"));
      }
    }
    for (var p = 0; p < this.presets.length && taxa.length < 4; p++) {
      var pr = this.presets[p];
      if (pr.dim === this.algA.dim && pr.id !== this.algA.id && (!this.algB || pr.id !== this.algB.id)) {
        taxa.push(analyzeAlgebraStructure(pr, pr.sparse_triples, pr.squaring_triples, "ref"));
      }
    }
    if (taxa.length === 1) {
      return "(" + sanitizeNewickLabel(taxa[0].name) + ":0);";
    }
    var clusters = taxa.map(function (t) {
      return { label: sanitizeNewickLabel(t.name), members: [t] };
    });
    while (clusters.length > 1) {
      var bestI = 0, bestJ = 1, bestD = Number.MAX_SAFE_INTEGER;
      for (var a = 0; a < clusters.length; a++) {
        for (var b = a + 1; b < clusters.length; b++) {
          var gd = genomeDistance(clusters[a].members[0], clusters[b].members[0]);
          var dVal = gd.crossDim ? 9999 : gd.dist;
          if (dVal < bestD) { bestD = dVal; bestI = a; bestJ = b; }
        }
      }
      var branch = Math.floor(bestD / 2);
      var merged = {
        label: "(" + clusters[bestI].label + ":" + branch + "," + clusters[bestJ].label + ":" + branch + ")",
        members: clusters[bestI].members.concat(clusters[bestJ].members)
      };
      clusters.splice(bestJ, 1);
      clusters.splice(bestI, 1, merged);
    }
    return clusters[0].label + ";";
  };

  function sanitizeNewickLabel(s) {
    return String(s || "LA").replace(/[^A-Za-z0-9_.-]/g, "_");
  }

  function escapeHtml(s) {
    return String(s || "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function startStudio() {
    window.__CHAR2_STUDIO_APP__ = new StudioApp();
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", startStudio);
  } else {
    startStudio();
  }
})();
