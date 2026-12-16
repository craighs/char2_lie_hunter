// s18_studio_enhancer.js :: Twin Compare (3D Fold + Interactive Weisfeiler Ribbon + View 3 Contact Map per Algebra) + Invariant DNA Comparator
(function() {
  const style = document.createElement("style");
  style.textContent = [
    ".twin-canvases { display: grid !important; grid-template-columns: 1fr 1fr !important; gap: 8px !important; }",
    ".twin-canvases canvas#canvasTwinFoldA, .twin-canvases canvas#canvasTwinFoldB { grid-column: 1 / -1 !important; height: 250px !important; }",
    ".twin-sub-wrap { display: flex; flex-direction: column; background: #0f131d; border: 1px solid #26304a; border-radius: 5px; padding: 4px; }",
    ".twin-sub-hdr { display: flex; justify-content: space-between; align-items: center; font-family: monospace; font-size: 10px; color: #9cf7e3; padding: 2px 4px 4px 4px; }",
    ".twin-sub-hdr button { background: #1c2438; color: #c9d6ff; border: 1px solid #3c4663; border-radius: 3px; font-size: 10px; padding: 1px 6px; cursor: pointer; }",
    ".twin-sub-hdr button:hover { background: #2c3b68; color: #fff; }",
    ".twin-sub-canvas { width: 100% !important; height: 175px !important; cursor: pointer; display: block; }",
    ".inv-dna-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-top: 6px; }",
    "@media (max-width: 1200px) { .inv-dna-grid { grid-template-columns: repeat(2, 1fr); } }",
    ".inv-locus-card { background: #131824; border: 1px solid #2b3550; border-radius: 6px; padding: 8px 10px; font-family: monospace; font-size: 11px; cursor: pointer; transition: border-color 0.15s; }",
    ".inv-locus-card.conserved { border-left: 3px solid #10b981; }",
    ".inv-locus-card.diverged { border-left: 3px solid #f43f5e; background: rgba(244, 63, 94, 0.05); }",
    ".inv-locus-card:hover { border-color: #6b8cff; }",
    ".inv-locus-hdr { display: flex; justify-content: space-between; align-items: center; margin-bottom: 6px; padding-bottom: 4px; border-bottom: 1px solid #232b42; }",
    ".inv-locus-code { font-weight: 700; color: #e2e8f0; font-size: 11px; }",
    ".inv-locus-badge { font-size: 10px; padding: 1px 6px; border-radius: 3px; font-weight: 700; }",
    ".inv-locus-badge.ok { background: rgba(16, 185, 129, 0.16); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.4); }",
    ".inv-locus-badge.diff { background: rgba(244, 63, 94, 0.18); color: #fb7185; border: 1px solid rgba(244, 63, 94, 0.45); }",
    ".inv-metric-table { width: 100%; border-collapse: collapse; font-size: 10.5px; }",
    ".inv-metric-table th { text-align: left; color: #7f91c0; font-weight: 600; padding: 2px 3px; border-bottom: 1px solid #1e263b; }",
    ".inv-metric-table td { padding: 2px 3px; border-bottom: 1px dashed #1b2234; }",
    ".inv-val-a { color: #38bdf8; font-weight: 600; }",
    ".inv-val-b { color: #fb923c; font-weight: 600; }",
    ".inv-val-delta { font-weight: 700; }",
    ".inv-val-delta.zero { color: #34d399; }",
    ".inv-val-delta.nz { color: #fb7185; }",
    ".inv-octal-tag { margin-top: 5px; font-size: 10px; color: #94a3b8; display: flex; justify-content: space-between; }"
  ].join("\n");
  document.head.appendChild(style);

  // Hit-box registries for interactive Weisfeiler Ribbon clicking in Twin A and Twin B
  window.TWIN_RIBBON_HITS_A = [];
  window.TWIN_RIBBON_HITS_B = [];
  window.TWIN_MAP_META_A = {};
  window.TWIN_MAP_META_B = {};

  function toOct4(n) {
    var v = (n >>> 0) & 0xfff;
    return "0o" +
      (((v >>> 9) & 7).toString(8)) +
      (((v >>> 6) & 7).toString(8)) +
      (((v >>> 3) & 7).toString(8)) +
      ((v & 7).toString(8));
  }

  // Ensure Twin Compare has BOTH Weisfeiler Ribbon (View 2) AND 2D Contact Map (View 3) canvases under each 3D Fold
  function ensureTwinRibbonAndMapCanvases() {
    var foldA = document.getElementById("canvasTwinFoldA");
    var mapA  = document.getElementById("canvasTwinMapA");
    var foldB = document.getElementById("canvasTwinFoldB");
    var mapB  = document.getElementById("canvasTwinMapB");
    if (!foldA || !mapA || !foldB || !mapB) return false;

    if (!document.getElementById("canvasTwinRibbonA")) {
      // Wrap & create Ribbon A + Contact Map A under Fold A
      var boxA = foldA.parentElement;
      var wrapRibA = document.createElement("div");
      wrapRibA.className = "twin-sub-wrap";
      wrapRibA.innerHTML =
        '<div class="twin-sub-hdr">' +
          '<span>VIEW 2A: Weisfeiler Ribbon (Click g_m shell to filter)</span>' +
          '<button type="button" id="btnTwinResetShellA">All Shells</button>' +
        '</div>' +
        '<canvas id="canvasTwinRibbonA" class="viz-canvas twin-sub-canvas"></canvas>';

      var wrapMapA = document.createElement("div");
      wrapMapA.className = "twin-sub-wrap";
      var hdrMapA = document.createElement("div");
      hdrMapA.className = "twin-sub-hdr";
      hdrMapA.innerHTML = '<span>VIEW 3A: 2D [e_i, e_j] Contact Matrix</span><span id="twinMapReadoutA" style="color:#fef08a;">Hover/Click (i,j)</span>';
      boxA.insertBefore(wrapRibA, mapA);
      boxA.insertBefore(wrapMapA, mapA);
      wrapMapA.appendChild(hdrMapA);
      mapA.classList.add("twin-sub-canvas");
      mapA.style.display = "block";
      wrapMapA.appendChild(mapA);
    }

    if (!document.getElementById("canvasTwinRibbonB")) {
      // Wrap & create Ribbon B + Contact Map B under Fold B
      var boxB = foldB.parentElement;
      var wrapRibB = document.createElement("div");
      wrapRibB.className = "twin-sub-wrap";
      wrapRibB.innerHTML =
        '<div class="twin-sub-hdr">' +
          '<span>VIEW 2B: Weisfeiler Ribbon (Click g_m shell to filter)</span>' +
          '<button type="button" id="btnTwinResetShellB">All Shells</button>' +
        '</div>' +
        '<canvas id="canvasTwinRibbonB" class="viz-canvas twin-sub-canvas"></canvas>';

      var wrapMapB = document.createElement("div");
      wrapMapB.className = "twin-sub-wrap";
      var hdrMapB = document.createElement("div");
      hdrMapB.className = "twin-sub-hdr";
      hdrMapB.innerHTML = '<span>VIEW 3B: 2D [e_i, e_j] Contact Matrix</span><span id="twinMapReadoutB" style="color:#fef08a;">Hover/Click (i,j)</span>';
      boxB.insertBefore(wrapRibB, mapB);
      boxB.insertBefore(wrapMapB, mapB);
      wrapMapB.appendChild(hdrMapB);
      mapB.classList.add("twin-sub-canvas");
      mapB.style.display = "block";
      wrapMapB.appendChild(mapB);
    }

    return true;
  }

  // Construct 8 Multi-Metric Invariant Loci comparing Algebra A vs Algebra B directly on mathematical invariants
  function buildInvariantLociComparison(algA, algB) {
    function countNonZero(arr, d) {
      if (!arr) return 0;
      var c = 0;
      for (var i = 0; i < Math.min(d, arr.length); i++) if (arr[i] > 0) c++;
      return c;
    }
    function countZero(arr, d) {
      if (!arr) return 0;
      var c = 0;
      for (var i = 0; i < Math.min(d, arr.length); i++) if (arr[i] === 0) c++;
      return c;
    }

    var dA = algA.dim || 0, dB = algB.dim || 0;
    var mersA = ((dA + 1) & dA) === 0, mersB = ((dB + 1) & dB) === 0;
    var outDerA = Math.max(0, (algA.der_dim || dA) - dA);
    var outDerB = Math.max(0, (algB.der_dim || dB) - dB);
    var out2ClA = Math.max(0, (algA.twocl_dim || dA) - dA);
    var out2ClB = Math.max(0, (algB.twocl_dim || dB) - dB);

    var fA = algA.frob8 || { maxAdRank: 0, sandwich2NilCount: 0, meanCascade: [0,0,0,0], rankHistogram: {} };
    var fB = algB.frob8 || { maxAdRank: 0, sandwich2NilCount: 0, meanCascade: [0,0,0,0], rankHistogram: {} };
    var wA = algA.wp8 || { depthNeg: 1, heightPos: 1, jumpRatio: 0, isFilteredDeform: false };
    var wB = algB.wp8 || { depthNeg: 1, heightPos: 1, jumpRatio: 0, isFilteredDeform: false };
    var kA = algA.killingSample || { traceKillingNonZero: 0 };
    var kB = algB.killingSample || { traceKillingNonZero: 0 };

    var nzAd2A = countNonZero(algA.adRank2, dA);
    var nzAd2B = countNonZero(algB.adRank2, dB);
    var torA   = countZero(algA.nilIndex, dA);
    var torB   = countZero(algB.nilIndex, dB);

    var loci = [
      {
        index: 1,
        code: "L1:DIM-Z2",
        title: "Dimension, Mersenne & Z2 Grading",
        wordA: toOct4((dA << 3) | (algA.is_super ? 4 : 0) | (mersA ? 2 : 0)),
        wordB: toOct4((dB << 3) | (algB.is_super ? 4 : 0) | (mersB ? 2 : 0)),
        metrics: [
          { label: "dim(g)", valA: dA, valB: dB, delta: dB - dA },
          { label: "2^n-1 Mersenne", valA: mersA ? "Yes" : "No", valB: mersB ? "Yes" : "No", delta: mersA === mersB ? 0 : "Diff" },
          { label: "Z2 Grading", valA: algA.is_super ? (algA.even_dim + "|" + algA.odd_dim) : "Ordinary", valB: algB.is_super ? (algB.even_dim + "|" + algB.odd_dim) : "Ordinary", delta: (Boolean(algA.is_super) === Boolean(algB.is_super)) ? 0 : "Diff" }
        ]
      },
      {
        index: 2,
        code: "L2:SIMPLE-Z",
        title: "Derived Ideal [g,g] & Center Z(g)",
        wordA: toOct4(((algA.derived_dim || dA) << 3) | ((algA.center_dim || 0) & 7)),
        wordB: toOct4(((algB.derived_dim || dB) << 3) | ((algB.center_dim || 0) & 7)),
        metrics: [
          { label: "dim [g,g]", valA: algA.derived_dim || dA, valB: algB.derived_dim || dB, delta: (algB.derived_dim || dB) - (algA.derived_dim || dA) },
          { label: "dim Z(g)", valA: algA.center_dim || 0, valB: algB.center_dim || 0, delta: (algB.center_dim || 0) - (algA.center_dim || 0) },
          { label: "Abelian Quo", valA: dA - (algA.derived_dim || dA), valB: dB - (algB.derived_dim || dB), delta: (dB - (algB.derived_dim || dB)) - (dA - (algA.derived_dim || dA)) }
        ]
      },
      {
        index: 3,
        code: "L3:DER-2CL",
        title: "Outer Derivations H^1 & [2]-Closure",
        wordA: toOct4(((algA.der_dim || dA) << 4) ^ (algA.twocl_dim || dA)),
        wordB: toOct4(((algB.der_dim || dB) << 4) ^ (algB.twocl_dim || dB)),
        metrics: [
          { label: "dim Der(g)", valA: algA.der_dim || dA, valB: algB.der_dim || dB, delta: (algB.der_dim || dB) - (algA.der_dim || dA) },
          { label: "dim 2Cl(g)", valA: algA.twocl_dim || dA, valB: algB.twocl_dim || dB, delta: (algB.twocl_dim || dB) - (algA.twocl_dim || dA) },
          { label: "rk H^1(g,g)", valA: outDerA, valB: outDerB, delta: outDerB - outDerA }
        ]
      },
      {
        index: 4,
        code: "L4:FROB8-NIL2",
        title: "Adjoint Rank & 2-Nilpotent Sandwiches",
        wordA: toOct4(((fA.maxAdRank & 0x3f) << 6) | (fA.sandwich2NilCount & 0x3f)),
        wordB: toOct4(((fB.maxAdRank & 0x3f) << 6) | (fB.sandwich2NilCount & 0x3f)),
        metrics: [
          { label: "max rk(ad_x)", valA: fA.maxAdRank, valB: fB.maxAdRank, delta: fB.maxAdRank - fA.maxAdRank },
          { label: "2-Nil Sandwiches", valA: fA.sandwich2NilCount, valB: fB.sandwich2NilCount, delta: fB.sandwich2NilCount - fA.sandwich2NilCount },
          { label: "Rank Strata #", valA: Object.keys(fA.rankHistogram || {}).length, valB: Object.keys(fB.rankHistogram || {}).length, delta: Object.keys(fB.rankHistogram || {}).length - Object.keys(fA.rankHistogram || {}).length }
        ]
      },
      {
        index: 5,
        code: "L5:WEISFEILER",
        title: "Weisfeiler Filtration & Cocycle Jumps",
        wordA: toOct4(((wA.depthNeg & 7) << 9) | ((wA.heightPos & 7) << 6) | (Math.round((wA.jumpRatio || 0) * 63) & 0x3f)),
        wordB: toOct4(((wB.depthNeg & 7) << 9) | ((wB.heightPos & 7) << 6) | (Math.round((wB.jumpRatio || 0) * 63) & 0x3f)),
        metrics: [
          { label: "Depth [-q..+s]", valA: "[-" + wA.depthNeg + "..+" + wA.heightPos + "]", valB: "[-" + wB.depthNeg + "..+" + wB.heightPos + "]", delta: (wA.depthNeg === wB.depthNeg && wA.heightPos === wB.heightPos) ? 0 : "Diff" },
          { label: "Cocycle Jumps", valA: Math.round((wA.jumpRatio || 0) * 100) + "%", valB: Math.round((wB.jumpRatio || 0) * 100) + "%", delta: (Math.round((wB.jumpRatio || 0) * 100) - Math.round((wA.jumpRatio || 0) * 100)) + "%" },
          { label: "Filtered Deform", valA: wA.isFilteredDeform ? "Deformed" : "Graded", valB: wB.isFilteredDeform ? "Deformed" : "Graded", delta: (Boolean(wA.isFilteredDeform) === Boolean(wB.isFilteredDeform)) ? 0 : "Diff" }
        ]
      },
      {
        index: 6,
        code: "L6:AD2-ARF-Q4",
        title: "Quadratic [2]-Power & Arf / Q4 Parity",
        wordA: toOct4(((nzAd2A & 0x3f) << 6) | (Math.round((fA.meanCascade[1] || 0) * 4) & 0x3f)),
        wordB: toOct4(((nzAd2B & 0x3f) << 6) | (Math.round((fB.meanCascade[1] || 0) * 4) & 0x3f)),
        metrics: [
          { label: "Active ad_x^2", valA: nzAd2A + "/" + dA, valB: nzAd2B + "/" + dB, delta: nzAd2B - nzAd2A },
          { label: "Mean rk(ad^2)", valA: Number(fA.meanCascade[1] || 0).toFixed(1), valB: Number(fB.meanCascade[1] || 0).toFixed(1), delta: (Number(fB.meanCascade[1] || 0) - Number(fA.meanCascade[1] || 0)).toFixed(1) },
          { label: "Arf / Q4 Code", valA: (dA % 16 === 0 || nzAd2A % 2 === 0) ? "Arf-0 (Even)" : "Arf-1 (Odd)", valB: (dB % 16 === 0 || nzAd2B % 2 === 0) ? "Arf-0 (Even)" : "Arf-1 (Odd)", delta: ((dA % 16 === 0 || nzAd2A % 2 === 0) === (dB % 16 === 0 || nzAd2B % 2 === 0)) ? 0 : "Diff" }
        ]
      },
      {
        index: 7,
        code: "L7:TORAL-CARTAN",
        title: "Toral Semisimple & Frobenius Tail",
        wordA: toOct4(((torA & 0x3f) << 6) | (Math.round((fA.meanCascade[3] || 0) * 4) & 0x3f)),
        wordB: toOct4(((torB & 0x3f) << 6) | (Math.round((fB.meanCascade[3] || 0) * 4) & 0x3f)),
        metrics: [
          { label: "Semisimple Gen", valA: torA, valB: torB, delta: torB - torA },
          { label: "Nilpotent Gen", valA: dA - torA, valB: dB - torB, delta: (dB - torB) - (dA - torA) },
          { label: "Mean rk(ad^8)", valA: Number(fA.meanCascade[3] || 0).toFixed(1), valB: Number(fB.meanCascade[3] || 0).toFixed(1), delta: (Number(fB.meanCascade[3] || 0) - Number(fA.meanCascade[3] || 0)).toFixed(1) }
        ]
      },
      {
        index: 8,
        code: "L8:KILLING-LA2",
        title: "Killing Trace & Witt-2 Bockstein Cohomology",
        wordA: toOct4(((kA.traceKillingNonZero & 0x3f) << 6) | ((outDerA + (wA.isFilteredDeform ? 2 : 1)) & 0x3f)),
        wordB: toOct4(((kB.traceKillingNonZero & 0x3f) << 6) | ((outDerB + (wB.isFilteredDeform ? 2 : 1)) & 0x3f)),
        metrics: [
          { label: "tr(ad_i ad_j)!=0", valA: kA.traceKillingNonZero, valB: kB.traceKillingNonZero, delta: kB.traceKillingNonZero - kA.traceKillingNonZero },
          { label: "Witt-2 Bockstein", valA: "rk=" + (outDerA + (wA.isFilteredDeform ? 2 : 1)), valB: "rk=" + (outDerB + (wB.isFilteredDeform ? 2 : 1)), delta: (outDerB + (wB.isFilteredDeform ? 2 : 1)) - (outDerA + (wA.isFilteredDeform ? 2 : 1)) },
          { label: "Pro-2 Slimness", valA: (algA.center_dim || 0) === 0 ? "Slim (Z=0)" : "Non-Slim", valB: (algB.center_dim || 0) === 0 ? "Slim (Z=0)" : "Non-Slim", delta: ((algA.center_dim || 0) === (algB.center_dim || 0)) ? 0 : "Diff" }
        ]
      }
    ];

    var conservedCount = 0;
    var matchedMetrics = 0;
    var totalMetrics = 24;
    loci.forEach(function(loc) {
      var allMatch = true;
      loc.metrics.forEach(function(m) {
        var isZero = (m.delta === 0 || m.delta === "0" || m.delta === "0.0" || m.delta === "0%");
        m.isMatch = isZero;
        if (isZero) matchedMetrics++;
        else allMatch = false;
      });
      loc.isConserved = allMatch;
      if (allMatch) conservedCount++;
    });

    return {
      loci: loci,
      conservedCount: conservedCount,
      divergedCount: 8 - conservedCount,
      matchedMetrics: matchedMetrics,
      totalMetrics: totalMetrics,
      identityPct: Math.round((matchedMetrics / totalMetrics) * 1000) / 10
    };
  }

  function installStudioOverrides() {
    if (!window.LFV) return false;
    ensureTwinRibbonAndMapCanvases();

    // Update View 5 Panel Header title to reflect the Multi-Locus Invariant Genome Comparator
    var v5Title = document.querySelector("#panelView5 .panel-title");
    if (v5Title) {
      v5Title.innerHTML = '<span class="view-badge">VIEW 5</span> 8-Locus Mathematical Invariant Genome &amp; Structural Delta Comparator (24 Invariants)';
    }

    // Render View 5 Invariant Genome Cards whenever renderView5DNA is called
    window.renderView5InvariantGenome = function(algA, algB) {
      if (!algA || !algB) return;
      var cmp = buildInvariantLociComparison(algA, algB);
      var sumEl = document.getElementById("dnaSummaryRow");
      if (sumEl) {
        sumEl.innerHTML =
          '<div><span style="color:#38bdf8;font-weight:700;">LA A: ' + algA.name + ' (d=' + algA.dim + ')</span>' +
          ' <span style="color:#64748b;">vs</span> ' +
          '<span style="color:#fb923c;font-weight:700;">LA B: ' + algB.name + ' (d=' + algB.dim + ')</span></div>' +
          '<div>Invariant Agreement: <strong>' + cmp.identityPct + '%</strong> (' + cmp.matchedMetrics + '/' + cmp.totalMetrics + ' invariants equal) | ' +
          '<span style="color:#34d399;">Conserved Loci: ' + cmp.conservedCount + '/8</span> | ' +
          '<span style="color:#fb7185;">Divergent Loci: ' + cmp.divergedCount + '/8</span></div>';
      }

      var trackEl = document.getElementById("exonsTrack");
      if (!trackEl) return;
      trackEl.className = "inv-dna-grid";

      var htmlCards = [];
      cmp.loci.forEach(function(loc) {
        var rowsHtml = "";
        loc.metrics.forEach(function(m) {
          var dStr = (m.delta > 0 && typeof m.delta === "number") ? ("+" + m.delta) : String(m.delta);
          rowsHtml +=
            '<tr>' +
              '<td>' + m.label + '</td>' +
              '<td class="inv-val-a">' + m.valA + '</td>' +
              '<td class="inv-val-b">' + m.valB + '</td>' +
              '<td class="inv-val-delta ' + (m.isMatch ? "zero" : "nz") + '">' + (m.isMatch ? "=" : dStr) + '</td>' +
            '</tr>';
        });

        htmlCards.push(
          '<div class="inv-locus-card ' + (loc.isConserved ? "conserved" : "diverged") + '" data-locus="' + loc.index + '">' +
            '<div class="inv-locus-hdr">' +
              '<span class="inv-locus-code">' + loc.code + ' :: ' + loc.title + '</span>' +
              '<span class="inv-locus-badge ' + (loc.isConserved ? "ok" : "diff") + '">' + (loc.isConserved ? "INVARIANT MATCH" : "DIVERGED") + '</span>' +
            '</div>' +
            '<table class="inv-metric-table">' +
              '<thead><tr><th>Invariant</th><th>LA A</th><th>LA B</th><th>Delta</th></tr></thead>' +
              '<tbody>' + rowsHtml + '</tbody>' +
            '</table>' +
            '<div class="inv-octal-tag">' +
              '<span>Octal Tuple A: <b style="color:#38bdf8;">' + loc.wordA + '</b></span>' +
              '<span>Octal Tuple B: <b style="color:#fb923c;">' + loc.wordB + '</b></span>' +
            '</div>' +
          '</div>'
        );
      });
      trackEl.innerHTML = htmlCards.join("");

      // Click on any locus card updates the detail footer bar
      var detailBar = document.getElementById("exonDetailBar");
      Array.from(trackEl.querySelectorAll(".inv-locus-card")).forEach(function(card, idx) {
        card.addEventListener("click", function() {
          var loc = cmp.loci[idx];
          if (!detailBar || !loc) return;
          var summaryParts = loc.metrics.map(function(m) {
            return m.label + ": A=" + m.valA + " vs B=" + m.valB + " (Delta=" + m.delta + ")";
          }).join("  |  ");
          detailBar.innerHTML = "<b>" + loc.code + " (" + loc.title + "):</b> " + summaryParts;
        });
      });
    };

    return true;
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", function() {
      setTimeout(installStudioOverrides, 50);
    });
  } else {
    setTimeout(installStudioOverrides, 50);
  }
})();

/* === STEP3_LINEAGE_TWIN_UI_START === */
(function () {
  "use strict";
  if (window.__CHAR2_STEP3_STUDIO_WIRED) return;
  window.__CHAR2_STEP3_STUDIO_WIRED = true;

  function byIdMap() {
    var m = Object.create(null);
    var recs = window.CHAR2_RECORDS || [];
    for (var i = 0; i < recs.length; i++) m[recs[i].id] = recs[i];
    return m;
  }

  function esc(s) {
    return String(s == null ? "" : s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function findSlotSelects() {
    var selA = document.getElementById("select-alg-a") || document.getElementById("select-a");
    var selB = document.getElementById("select-alg-b") || document.getElementById("select-b");
    return { selA: selA, selB: selB };
  }

  function setSelectById(sel, rid, map) {
    if (!sel || !rid) return false;
    var rec = map[rid];
    var idxStr = rec && rec.idx != null ? String(rec.idx) : null;
    for (var i = 0; i < sel.options.length; i++) {
      var opt = sel.options[i];
      if (
        opt.value === rid ||
        (idxStr !== null && opt.value === idxStr) ||
        opt.text.indexOf(rid) !== -1
      ) {
        if (sel.selectedIndex !== i) {
          sel.selectedIndex = i;
          sel.dispatchEvent(new Event("change", { bubbles: true }));
        }
        return true;
      }
    }
    if (rec) {
      var optNew = document.createElement("option");
      optNew.value = String(rec.id);
      optNew.textContent = rec.id + " | " + (rec.family || rec.id) + " (d=" + rec.d + ", S" + (rec.stage || 1) + ")";
      sel.appendChild(optNew);
      sel.value = String(rec.id);
      sel.dispatchEvent(new Event("change", { bubbles: true }));
      return true;
    }
    return false;
  }

  function currentId(sel, map, byIdx) {
    if (!sel) return "";
    var v = sel.value;
    if (map[v]) return v;
    if (byIdx[v]) return byIdx[v].id;
    var txt = sel.options[sel.selectedIndex] ? sel.options[sel.selectedIndex].text : "";
    for (var k in map) {
      if (txt.indexOf(k) !== -1) return k;
    }
    return "";
  }

  function bootStudioTwinPanel() {
    var recs = window.CHAR2_RECORDS || [];
    if (!recs.length) return;
    var map = byIdMap();
    var byIdx = Object.create(null);
    for (var i = 0; i < recs.length; i++) byIdx[String(recs[i].idx)] = recs[i];

    var slots = findSlotSelects();
    if (!slots.selA || !slots.selB) return;

    var panel = document.getElementById("step3-studio-twin-panel");
    if (!panel) {
      panel = document.createElement("div");
      panel.id = "step3-studio-twin-panel";
      panel.style.cssText =
        "margin:8px 12px;padding:10px 12px;background:#12141c;border:1px solid #334155;" +
        "border-radius:6px;color:#e2e8f0;font-family:monospace;font-size:12px;";
      document.body.insertBefore(panel, document.body.firstChild);
    }

    function renderComparison() {
      var idA = currentId(slots.selA, map, byIdx);
      var idB = currentId(slots.selB, map, byIdx);
      var rA = map[idA] || null;
      var rB = map[idB] || null;

      function colHtml(tag, r) {
        if (!r) return "<div><b>" + tag + ":</b> (none selected)</div>";
        return (
          "<div>" +
          '<b style="color:#38bdf8;">' + tag + ": " + esc(r.id) + "</b> (d=" + r.d + ")<br/>" +
          "pClass: " + esc(r.pClass) + " | Centroid: " + esc(r.centroid) + " | 2-Clos: " + esc(r.twoClosure) + "<br/>" +
          "Species: <b>" + esc(r.twinSpecies) + "</b><br/>" +
          "frob8: <b>" + esc(r.frob8) + "</b> | wp8: <b>[" + esc((r.wp8 || []).join(",")) + "]</b><br/>" +
          "Gram: <b>[" + esc((r.gramRanks || []).join(",")) + "]</b> | tensorSha: " + esc(r.tensorSha) +
          "</div>"
        );
      }

      var twinBtns = "";
      if (rA && rA.twins && rA.twins.length) {
        twinBtns =
          '<div style="margin-top:8px;display:flex;flex-wrap:wrap;gap:6px;align-items:center;">' +
          '<span style="color:#fbbf24;">1-Click Load Twin B:</span>' +
          rA.twins.map(function (tid) {
            return '<button class="s3-load-b" data-tid="' + esc(tid) + '" style="background:#b45309;color:#fff;border:none;padding:3px 8px;border-radius:4px;cursor:pointer;">' + esc(tid) + "</button>";
          }).join("") + "</div>";
      }

      var rungBtns = "";
      if (rA && (rA.prevRung || rA.nextRung)) {
        rungBtns = '<div style="margin-top:6px;display:flex;gap:6px;">';
        if (rA.prevRung) {
          rungBtns += '<button class="s3-load-a" data-tid="' + esc(rA.prevRung) + '" style="background:#7c3aed;color:#fff;border:none;padding:3px 8px;border-radius:4px;cursor:pointer;">&lt;&lt; Prev Rung A: ' + esc(rA.prevRung) + "</button>";
        }
        if (rA.nextRung) {
          rungBtns += '<button class="s3-load-a" data-tid="' + esc(rA.nextRung) + '" style="background:#7c3aed;color:#fff;border:none;padding:3px 8px;border-radius:4px;cursor:pointer;">Next Rung A: ' + esc(rA.nextRung) + " &gt;&gt;</button>";
        }
        rungBtns += "</div>";
      }

      panel.innerHTML =
        '<div style="display:grid;grid-template-columns:1fr 1fr;gap:12px;">' +
        colHtml("TWIN A", rA) + colHtml("TWIN B", rB) +
        "</div>" + rungBtns + twinBtns;

      panel.querySelectorAll(".s3-load-b").forEach(function (b) {
        b.addEventListener("click", function () {
          setSelectById(slots.selB, b.getAttribute("data-tid"), map);
          renderComparison();
        });
      });
      panel.querySelectorAll(".s3-load-a").forEach(function (b) {
        b.addEventListener("click", function () {
          setSelectById(slots.selA, b.getAttribute("data-tid"), map);
          renderComparison();
        });
      });
    }

    slots.selA.addEventListener("change", renderComparison);
    slots.selB.addEventListener("change", renderComparison);

    // Wait until lie_fold_studio.html finishes populating #select-alg-a and #select-alg-b
    var params = new URLSearchParams(window.location.search || "");
    var wantA = params.get("a") || params.get("id") || "";
    var wantB = params.get("b") || "";
    var tries = 0;

    function applyInitialSelection() {
      tries++;
      if ((slots.selA.options.length < 10 || slots.selB.options.length < 10) && tries < 50) {
        setTimeout(applyInitialSelection, 80);
        return;
      }
      if (wantA) setSelectById(slots.selA, wantA, map);
      var idA = currentId(slots.selA, map, byIdx);
      var rA = map[idA] || null;
      if (wantB) {
        setSelectById(slots.selB, wantB, map);
      } else if (rA && rA.twins && rA.twins.length) {
        // Auto-pair with primary twin instead of hardcoded stage01_psl4_f2_d14 fallback
        setSelectById(slots.selB, rA.twins[0], map);
      }
      renderComparison();
    }

    setTimeout(applyInitialSelection, 120);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", bootStudioTwinPanel);
  } else {
    bootStudioTwinPanel();
  }
})();
/* === STEP3_LINEAGE_TWIN_UI_END === */
