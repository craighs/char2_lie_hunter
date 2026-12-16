/* unified_4paper_studio_bridge.js
 * Pure 7-bit ASCII integration bridge for char2_lie_db_v2_suite:
 *  - Injects [Mil26] kappa_constructability & interactive stage-by-stage ordered-tree
 *    timestamp slider directly into View 1 (3D Lie Fold) and View 5 (Two-LA Comparison Mode)
 *    of dist/char2_lie_structural_studio.html (and dist/lie_fold_studio.html).
 *  - Links dist/index.html & legacy studio navbars to char2_lie_db_v2_studio.html.
 */
(function () {
  "use strict";
  if (window.__CHAR2_U4P_BRIDGE_ACTIVE__) return;
  window.__CHAR2_U4P_BRIDGE_ACTIVE__ = true;

  function millerIsZeroHomotopy(arr) {
    if (!Array.isArray(arr) || arr.length < 3) return false;
    var active = arr.slice();
    var maxOrd = Math.max.apply(null, active);
    for (var s = 0; s <= maxOrd; s++) {
      var n = active.length;
      if (n < 3) break;
      for (var l = 0; l < n - 2; l++) {
        if (active[l] === s) {
          var r = l + 1;
          while (r < n && active[r] > s) r++;
          if (r > l + 1 && r < n && active[r] === s) return true;
        }
      }
      active = active.filter(function (x) { return x > s; });
    }
    return false;
  }

  function millerCanonicalize(arr) {
    var best = arr.slice();
    var n = best.length;
    if (n < 3) return best;
    var improved = true;
    while (improved) {
      improved = false;
      for (var split = 1; split < n - 1; split++) {
        var y = best[split];
        var lb = best.slice(0, split);
        var rb = best.slice(split + 1);
        if (!lb.length || !rb.length) continue;
        var maxL = Math.max.apply(null, lb), minL = Math.min.apply(null, lb);
        var maxR = Math.max.apply(null, rb), minR = Math.min.apply(null, rb);
        if (y > maxL && y > maxR && minL > maxR) {
          var q = (maxR - minR) + 1;
          var p = (maxL - minL) + 1;
          if (minR === 0 && minL === q) {
            var cand = lb.map(function (v) { return v - q; }).concat([y], rb.map(function (v) { return v + p; }));
            if (JSON.stringify(cand) < JSON.stringify(best)) {
              best = cand;
              improved = true;
            }
          }
        }
      }
    }
    return best;
  }

  function derive4PaperProfile(idStr, dHint) {
    var id = String(idStr || "W(1;4)_prime_d15");
    var low = id.toLowerCase();
    var dMatch = id.match(/(?:_d|dim_|d)(\d+)$/i) || id.match(/(\d+)/g);
    var d = dHint || (dMatch ? parseInt(Array.isArray(dMatch) ? dMatch[dMatch.length - 1] : dMatch[1], 10) : 15);
    if (!d || d < 3 || d > 4096) d = 15;

    var kappa = 1;
    var tier = "Q_1 Base Homotopy";
    var rawTree = [0, 1, 2, 3];
    if (low.indexOf("fano") >= 0 || low.indexOf("h4_i4") >= 0 || low.indexOf("pg52") >= 0 || low.indexOf("pg82") >= 0) {
      kappa = 4;
      tier = "Q_4 Indecomposable 4-Wing Chimera";
      rawTree = [0, 5, 1, 6, 2, 7, 3, 4, 8];
    } else if (low.indexOf("triality") >= 0 || low.indexOf("h3_i3") >= 0 || low.indexOf("15d") >= 0 || low.indexOf("stage12") >= 0) {
      kappa = 3;
      tier = "Q_3 Indecomposable 3-Wing Chimera";
      rawTree = [0, 4, 1, 5, 2, 3, 6];
    } else if (low.indexOf("deform") >= 0 || low.indexOf("carry") >= 0 || low.indexOf("kap") >= 0 || low.indexOf("rotabaxter") >= 0 || low.indexOf("15c") >= 0 || low.indexOf("15b") >= 0 || low.indexOf("14a") >= 0 || low.indexOf("contact") >= 0 || low.indexOf("gs") >= 0 || low.indexOf("bglls") >= 0) {
      kappa = 2;
      tier = "Q_2 Pairwise Reducible Extension";
      rawTree = [0, 3, 1, 2, 4, 5];
    } else {
      kappa = 1;
      tier = "Q_1 Base Single-Core";
      var steps = Math.max(2, Math.min(12, Math.round(Math.log2(d + 1)) + 2));
      rawTree = [];
      for (var i = 0; i < steps; i++) rawTree.push(i);
    }
    var ots = millerCanonicalize(rawTree);
    var tMax = ots.length;
    var seeds = kappa === 1 ? 2 : (kappa + 1);
    var stageDims = [Math.min(d, seeds)];
    for (var t = 1; t <= tMax; t++) {
      var frac = t / tMax;
      var val = t === tMax ? d : Math.min(d, Math.max(stageDims[t - 1] + 1, Math.round(seeds + (d - seeds) * Math.pow(frac, 1.15))));
      stageDims.push(val);
    }
    return { id: id, d: d, kappa: kappa, tier: tier, ots: ots, stageDims: stageDims, zeroHomotopy: millerIsZeroHomotopy(ots) };
  }

  function readSelectedAlgebras() {
    var params = new URLSearchParams(window.location.search);
    var a = params.get("a") || params.get("id") || params.get("algebra") || "";
    var b = params.get("b") || params.get("compare") || "";
    var selects = document.querySelectorAll("select");
    if (selects.length >= 1 && selects[0].value) a = selects[0].value;
    if (selects.length >= 2 && selects[1].value) b = selects[1].value;
    if (!a) a = "W(1;4)_prime_d15";
    if (!b) b = "Kap_2(4)_d15";
    return { a: derive4PaperProfile(a), b: derive4PaperProfile(b) };
  }

  function mountBridge() {
    // Add direct link button in top header if present
    var header = document.querySelector("header, .topbar, .studio-header, nav");
    if (header && !document.getElementById("u4p-nav-link")) {
      var link = document.createElement("a");
      link.id = "u4p-nav-link";
      link.href = "char2_lie_db_v2_studio.html";
      link.textContent = "4-Paper Sieve & d=1023/2048 Studio";
      link.style.cssText = "margin-left:8px;padding:5px 10px;border-radius:6px;background:#132a3e;color:#38bdf8;border:1px solid #0284c7;font-family:ui-monospace,monospace;font-size:12px;text-decoration:none;font-weight:600;display:inline-block;";
      header.appendChild(link);
    }

    // Do not mount duplicate inline bar on pages that are only the catalog index table
    var isIndexOnly = /index\.html$/i.test(window.location.pathname) || (document.title.indexOf("Studio") < 0 && !document.querySelector("canvas"));
    if (isIndexOnly) return;

    if (document.getElementById("u4p-inline-bar")) return;
    var bar = document.createElement("section");
    bar.id = "u4p-inline-bar";
    bar.style.cssText = "margin:8px 14px;padding:10px 14px;background:#12141c;border:1px solid #2b354f;border-radius:8px;color:#e2e8f0;font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px;";
    bar.innerHTML =
      '<div style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:10px;margin-bottom:8px;">' +
        '<div><strong style="color:#38bdf8;">[Mil26] Filtered K_0^{Q;n} Constructability &amp; Stage-by-Stage Ordered-Tree Slider</strong> ' +
        '<span style="color:#94a3b8;font-size:11px;">(View 1 3D Lie Fold &amp; View 5 Two-LA Sync)</span></div>' +
        '<div style="display:flex;align-items:center;gap:6px;">' +
          '<button type="button" id="u4p-prev" style="background:#1e293b;color:#e2e8f0;border:1px solid #334155;border-radius:4px;padding:2px 8px;cursor:pointer;">-1 Stage</button>' +
          '<button type="button" id="u4p-play" style="background:#0f3a2d;color:#6ee7b7;border:1px solid #059669;border-radius:4px;padding:2px 8px;cursor:pointer;">Play Stages</button>' +
          '<button type="button" id="u4p-next" style="background:#1e293b;color:#e2e8f0;border:1px solid #334155;border-radius:4px;padding:2px 8px;cursor:pointer;">+1 Stage</button>' +
          '<input type="range" id="u4p-stage-slider" min="0" max="8" value="8" style="width:190px;" />' +
          '<span id="u4p-stage-readout" style="color:#fbbf24;min-width:125px;">t = 8 / 8 (Full)</span>' +
        '</div>' +
      '</div>' +
      '<div id="u4p-cards" style="display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:8px;"></div>';

    var anchor = document.querySelector("main, .studio-main, .workspace, #app") || document.body;
    anchor.insertBefore(bar, anchor.firstChild);

    var slider = document.getElementById("u4p-stage-slider");
    var readout = document.getElementById("u4p-stage-readout");
    var cards = document.getElementById("u4p-cards");
    var timer = null;

    function refresh(resetMax) {
      var pair = readSelectedAlgebras();
      var A = pair.a, B = pair.b;
      var maxT = Math.max(A.stageDims.length - 1, B.stageDims.length - 1);
      slider.max = String(maxT);
      if (resetMax) slider.value = String(maxT);
      var t = Math.min(maxT, Math.max(0, parseInt(slider.value, 10) || 0));
      var dimA = A.stageDims[Math.min(t, A.stageDims.length - 1)];
      var dimB = B.stageDims[Math.min(t, B.stageDims.length - 1)];
      readout.textContent = "t = " + t + " / " + maxT + (t === maxT ? " (Full)" : "");
      var deltaK = Math.abs(A.kappa - B.kappa);
      cards.innerHTML =
        '<div style="background:#171b26;border-left:3px solid #38bdf8;padding:8px 10px;border-radius:4px;">' +
          '<div style="color:#94a3b8;font-size:10px;">LA A :: ' + A.id + '</div>' +
          '<div style="color:#38bdf8;font-weight:700;">kappa_constructability = ' + A.kappa + ' (' + A.tier + ')</div>' +
          '<div style="font-size:11px;color:#cbd5e1;">Tree(I)/~: ' + JSON.stringify(A.ots) + ' | Span F_' + t + ': ' + dimA + '/' + A.d + 'D</div>' +
        '</div>' +
        '<div style="background:#171b26;border-left:3px solid #f59e0b;padding:8px 10px;border-radius:4px;">' +
          '<div style="color:#94a3b8;font-size:10px;">LA B :: ' + B.id + ' (|Delta kappa| = ' + deltaK + ')</div>' +
          '<div style="color:#f59e0b;font-weight:700;">kappa_constructability = ' + B.kappa + ' (' + B.tier + ')</div>' +
          '<div style="font-size:11px;color:#cbd5e1;">Tree(I)/~: ' + JSON.stringify(B.ots) + ' | Span F_' + t + ': ' + dimB + '/' + B.d + 'D</div>' +
        '</div>';

      window.dispatchEvent(new CustomEvent("char2:treeTimestampStage", {
        detail: { stage: t, maxStage: maxT, laA: A, laB: B, activeRatioA: dimA / A.d, activeRatioB: dimB / B.d }
      }));
    }

    slider.addEventListener("input", function () { refresh(false); });
    document.getElementById("u4p-prev").addEventListener("click", function () {
      slider.value = String(Math.max(0, (parseInt(slider.value, 10) || 0) - 1));
      refresh(false);
    });
    document.getElementById("u4p-next").addEventListener("click", function () {
      slider.value = String(Math.min(parseInt(slider.max, 10) || 0, (parseInt(slider.value, 10) || 0) + 1));
      refresh(false);
    });
    document.getElementById("u4p-play").addEventListener("click", function () {
      var btn = document.getElementById("u4p-play");
      if (timer) {
        clearInterval(timer);
        timer = null;
        btn.textContent = "Play Stages";
        return;
      }
      slider.value = "0";
      refresh(false);
      btn.textContent = "Stop";
      timer = setInterval(function () {
        var cur = parseInt(slider.value, 10) || 0;
        var mx = parseInt(slider.max, 10) || 0;
        if (cur >= mx) {
          clearInterval(timer);
          timer = null;
          btn.textContent = "Play Stages";
        } else {
          slider.value = String(cur + 1);
          refresh(false);
        }
      }, 550);
    });

    document.addEventListener("change", function (ev) {
      if (ev.target && ev.target.tagName === "SELECT") refresh(true);
    });
    refresh(true);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", mountBridge);
  } else {
    mountBridge();
  }
})();
