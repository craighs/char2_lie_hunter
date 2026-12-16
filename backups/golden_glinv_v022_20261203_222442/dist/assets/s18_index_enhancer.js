// s18_index_enhancer.js :: Flexible Dimension Filter (d=, d>, d>=, d<, d<=, d!=, range) & Exact Single-Row [A]/[B] Compare
(function() {
  const style = document.createElement("style");
  style.textContent = [
    ".flex-dim-wrap { display: inline-flex; align-items: center; gap: 4px; margin-left: 4px; }",
    ".flex-dim-op, .flex-dim-val { background: #141824; color: #dce4ff; border: 1px solid #3c4663; border-radius: 4px; padding: 4px 6px; font-family: monospace; font-size: 12px; }",
    ".flex-dim-val { width: 92px; }",
    "tr.s18-exact-sel-a { outline: 2px solid #4de2c2 !important; background: rgba(77, 226, 194, 0.14) !important; }",
    "tr.s18-exact-sel-b { outline: 2px solid #ffb84d !important; background: rgba(255, 184, 77, 0.14) !important; }"
  ].join("\n");
  document.head.appendChild(style);

  function initIndexEnhancer() {
    const catalog = window.CATALOG_DATA || window.CATALOG || window.records || window.ALGEBRAS || [];
    if (Array.isArray(catalog)) {
      catalog.forEach((r, idx) => {
        if (!r) return;
        r._row_idx = idx;
        const baseId = String(r.id || r.canonical_id || ("S" + (r.stage || 0)));
        const slug = String(r.name || r.family || "").replace(/[^A-Za-z0-9_]/g, "_").slice(0, 24);
        if (/^S\d+[A-Z]?$/.test(baseId)) {
          r.subfamily_code = baseId;
          r.id = baseId + "_" + String(idx).padStart(4, "0") + "_" + slug;
        }
        r._uid = idx + "::" + r.id;
      });
    }

    const selects = Array.from(document.querySelectorAll("select"));
    const dimSelect = selects.find(s =>
      (s.id && s.id.toLowerCase().includes("dim")) ||
      Array.from(s.options || []).some(o => o.textContent && o.textContent.includes("All Dimensions"))
    );

    if (dimSelect && !document.getElementById("s18-dim-op")) {
      const wrap = document.createElement("span");
      wrap.className = "flex-dim-wrap";
      wrap.innerHTML =
        '<select id="s18-dim-op" class="flex-dim-op" title="Dimension relational operator">' +
          '<option value="dropdown">Preset d</option>' +
          '<option value="eq">d =</option>' +
          '<option value="gt">d &gt;</option>' +
          '<option value="ge">d &gt;=</option>' +
          '<option value="lt">d &lt;</option>' +
          '<option value="le">d &lt;=</option>' +
          '<option value="ne">d !=</option>' +
          '<option value="range">d in [a..b]</option>' +
        '</select>' +
        '<input id="s18-dim-input" class="flex-dim-val" type="text" placeholder="e.g. 15 or 8..64" title="Enter dimension d or range min..max" />';
      dimSelect.parentNode.insertBefore(wrap, dimSelect.nextSibling);

      const opEl = document.getElementById("s18-dim-op");
      const inEl = document.getElementById("s18-dim-input");

      function testDimPredicate(dVal) {
        const op = opEl.value;
        const raw = (inEl.value || "").trim();
        if (op === "dropdown" || raw === "") return true;
        if (op === "range" || raw.includes("..") || raw.includes("-")) {
          const parts = raw.split(/\.\.|-/).map(s => parseInt(s.trim(), 10));
          const lo = isNaN(parts[0]) ? -Infinity : parts[0];
          const hi = isNaN(parts[1]) ? Infinity : parts[1];
          return dVal >= lo && dVal <= hi;
        }
        const target = parseInt(raw, 10);
        if (isNaN(target)) return true;
        if (op === "eq") return dVal === target;
        if (op === "gt") return dVal > target;
        if (op === "ge") return dVal >= target;
        if (op === "lt") return dVal < target;
        if (op === "le") return dVal <= target;
        if (op === "ne") return dVal !== target;
        return true;
      }

      function applyDOMRowDimFilter() {
        const op = opEl.value;
        const raw = (inEl.value || "").trim();
        if (op !== "dropdown" && raw !== "" && dimSelect.selectedIndex > 0) {
          dimSelect.selectedIndex = 0;
          dimSelect.dispatchEvent(new Event("change"));
        }
        const tbody = document.querySelector("table tbody");
        if (!tbody) return;
        let visibleCount = 0;
        Array.from(tbody.querySelectorAll("tr")).forEach(tr => {
          const cells = tr.querySelectorAll("td");
          if (cells.length < 3) return;
          const dVal = parseInt((tr.getAttribute("data-dim") || cells[2].textContent || "").replace(/[^0-9]/g, ""), 10);
          if (isNaN(dVal)) return;
          const pass = testDimPredicate(dVal);
          tr.style.display = pass ? "" : "none";
          if (pass) visibleCount++;
        });
        const filtEl = document.getElementById("stat-filtered");
        if (filtEl && op !== "dropdown" && raw !== "") {
          filtEl.textContent = visibleCount.toLocaleString();
        }
      }

      inEl.addEventListener("input", () => {
        if (opEl.value === "dropdown" && inEl.value.trim() !== "") {
          opEl.value = (inEl.value.includes("..") || inEl.value.includes("-")) ? "range" : "gt";
        }
        applyDOMRowDimFilter();
      });
      opEl.addEventListener("change", applyDOMRowDimFilter);
      dimSelect.addEventListener("change", () => {
        if (dimSelect.selectedIndex > 0) {
          opEl.value = "dropdown";
          inEl.value = "";
        }
        setTimeout(applyDOMRowDimFilter, 30);
      });

      const tbody = document.querySelector("table tbody");
      if (tbody && window.MutationObserver) {
        let busy = false;
        const obs = new MutationObserver(() => {
          if (busy) return;
          busy = true;
          applyDOMRowDimFilter();
          enforceExactCompareRowHighlights();
          busy = false;
        });
        obs.observe(tbody, { childList: true });
      }
    }

    window.S18_EXACT_ROW_A = null;
    window.S18_EXACT_ROW_B = null;

    function getRowSignature(tr) {
      if (!tr) return "";
      const link = tr.querySelector('a[href*="lie_fold_studio"]');
      if (link) return link.getAttribute("href");
      return Array.from(tr.querySelectorAll("td")).slice(0, 5).map(c => c.textContent.trim()).join("||");
    }

    function enforceExactCompareRowHighlights() {
      const tbody = document.querySelector("table tbody");
      if (!tbody) return;
      Array.from(tbody.querySelectorAll("tr")).forEach(tr => {
        const sig = getRowSignature(tr);
        const isA = Boolean(window.S18_EXACT_ROW_A && sig === window.S18_EXACT_ROW_A);
        const isB = Boolean(window.S18_EXACT_ROW_B && sig === window.S18_EXACT_ROW_B);
        tr.classList.toggle("s18-exact-sel-a", isA);
        tr.classList.toggle("s18-exact-sel-b", isB);
        Array.from(tr.querySelectorAll("button, a")).forEach(btn => {
          const txt = (btn.textContent || "").trim();
          if (txt === "A" || txt === "[A]" || txt === "LA A") {
            btn.classList.toggle("active", isA);
            btn.classList.toggle("selected", isA);
            btn.style.background = isA ? "#4de2c2" : "";
            btn.style.color = isA ? "#0d111a" : "";
          }
          if (txt === "B" || txt === "[B]" || txt === "LA B") {
            btn.classList.toggle("active", isB);
            btn.classList.toggle("selected", isB);
            btn.style.background = isB ? "#ffb84d" : "";
            btn.style.color = isB ? "#0d111a" : "";
          }
        });
      });
    }

    document.addEventListener("click", (ev) => {
      const btn = ev.target.closest("button, a");
      if (!btn) return;
      const tr = btn.closest("tr");
      if (!tr) return;
      const txt = (btn.textContent || "").trim();
      if (txt === "A" || txt === "[A]" || txt === "LA A") {
        window.S18_EXACT_ROW_A = getRowSignature(tr);
        setTimeout(enforceExactCompareRowHighlights, 10);
      } else if (txt === "B" || txt === "[B]" || txt === "LA B") {
        window.S18_EXACT_ROW_B = getRowSignature(tr);
        setTimeout(enforceExactCompareRowHighlights, 10);
      }
    }, true);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", () => setTimeout(initIndexEnhancer, 40));
  } else {
    setTimeout(initIndexEnhancer, 40);
  }
})();

/* === STEP3_LINEAGE_TWIN_UI_START === */
(function () {
  "use strict";
  if (window.__CHAR2_STEP3_INDEX_WIRED) return;
  window.__CHAR2_STEP3_INDEX_WIRED = true;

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

  function injectIndexLineageUI() {
    var recs = window.CHAR2_RECORDS || [];
    if (!recs.length) return;
    var map = byIdMap();

    // Count pClass distribution
    var pCounts = Object.create(null);
    var tCounts = Object.create(null);
    for (var i = 0; i < recs.length; i++) {
      var pc = recs[i].pClass || "UNKNOWN";
      var ts = recs[i].twinSpecies || "UNKNOWN";
      pCounts[pc] = (pCounts[pc] || 0) + 1;
      tCounts[ts] = (tCounts[ts] || 0) + 1;
    }

    var host = document.getElementById("step3-lineage-bar");
    if (!host) {
      host = document.createElement("div");
      host.id = "step3-lineage-bar";
      host.style.cssText =
        "margin:10px 0;padding:10px 12px;background:#12141c;border:1px solid #2c354d;" +
        "border-radius:6px;color:#e2e8f0;font-family:monospace;font-size:12px;";
      var anchor =
        document.querySelector("table") ||
        document.querySelector("#catalog-controls") ||
        document.body.firstElementChild;
      if (anchor && anchor.parentNode) {
        anchor.parentNode.insertBefore(host, anchor);
      } else {
        document.body.appendChild(host);
      }
    }

    var pOpts = ['<option value="">All Primitivity Classes (2535)</option>'];
    Object.keys(pCounts).sort().forEach(function (k) {
      pOpts.push('<option value="' + esc(k) + '">' + esc(k) + " (" + pCounts[k] + ")</option>");
    });

    var tOpts = ['<option value="">All Twin Species (2535)</option>'];
    Object.keys(tCounts).sort().forEach(function (k) {
      tOpts.push('<option value="' + esc(k) + '">' + esc(k) + " (" + tCounts[k] + ")</option>");
    });

    host.innerHTML =
      '<div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center;">' +
      '<strong style="color:#7dd3fc;">PERIODIC TABLE &amp; LINEAGE:</strong>' +
      '<select id="s3-pclass-filter" style="background:#1e2433;color:#f8fafc;border:1px solid #475569;padding:4px 6px;border-radius:4px;">' +
      pOpts.join("") + "</select>" +
      '<select id="s3-twin-filter" style="background:#1e2433;color:#f8fafc;border:1px solid #475569;padding:4px 6px;border-radius:4px;">' +
      tOpts.join("") + "</select>" +
      '<label style="display:inline-flex;align-items:center;gap:4px;cursor:pointer;color:#a7f3d0;">' +
      '<input id="s3-canon-only" type="checkbox" /> Canonical Only (1711)</label>' +
      '<input id="s3-id-jump" type="text" placeholder="Jump to ID / Root Seed..." ' +
      'style="background:#1e2433;color:#f8fafc;border:1px solid #475569;padding:4px 8px;border-radius:4px;min-width:220px;" />' +
      '<button id="s3-jump-btn" style="background:#0284c7;color:#fff;border:none;padding:4px 10px;border-radius:4px;cursor:pointer;">Inspect</button>' +
      '<span id="s3-filter-count" style="color:#94a3b8;margin-left:auto;"></span>' +
      "</div>" +
      '<div id="s3-genealogy-card" style="margin-top:8px;padding-top:8px;border-top:1px solid #263047;display:none;"></div>';

    function applyRowFilters() {
      var pf = document.getElementById("s3-pclass-filter").value;
      var tf = document.getElementById("s3-twin-filter").value;
      var canonOnly = document.getElementById("s3-canon-only").checked;
      var rows = document.querySelectorAll("tbody tr");
      var shown = 0;
      for (var r = 0; r < rows.length; r++) {
        var tr = rows[r];
        var rid = tr.getAttribute("data-id") || (tr.cells[1] ? tr.cells[1].textContent.trim() : "");
        var rec = map[rid];
        if (!rec) continue;
        var okP = !pf || rec.pClass === pf;
        var okT = !tf || rec.twinSpecies === tf;
        var okC = !canonOnly || rec.canonicalStatus === "CANONICAL_REP" || rec.canonicalStatus === "SURROGATE_COLLISION_DISTINCT";
        if (okP && okT && okC) {
          tr.style.removeProperty("display");
          shown++;
        } else {
          tr.style.display = "none";
        }
      }
      var cEl = document.getElementById("s3-filter-count");
      if (cEl) cEl.textContent = "Visible rows: " + shown;
    }

    function renderGenealogy(rid) {
      var rec = map[rid];
      var card = document.getElementById("s3-genealogy-card");
      if (!rec || !card) return;
      card.style.display = "block";

      var pills = [];
      pills.push('<span style="background:#1e293b;padding:2px 6px;border-radius:4px;">ID: <b>' + esc(rec.id) + "</b> (d=" + rec.d + ")</span>");
      pills.push('<span style="background:#1e293b;padding:2px 6px;border-radius:4px;">pClass: <b>' + esc(rec.pClass) + "</b></span>");
      if (rec.canonicalStatus) {
        pills.push('<span style="background:#14532d;color:#dcfce7;padding:2px 6px;border-radius:4px;">Status: <b>' + esc(rec.canonicalStatus) + "</b></span>");
      }
      if (rec.canonicalId && rec.canonicalId !== rec.id) {
        pills.push('<button class="s3-pill" data-jump="' + esc(rec.canonicalId) + '" style="background:#0369a1;color:#fff;border:none;padding:2px 7px;border-radius:4px;cursor:pointer;">Canonical Rep: ' + esc(rec.canonicalId) + "</button>");
      }
      pills.push('<span style="background:#1e293b;padding:2px 6px;border-radius:4px;">Centroid: <b>' + esc(rec.centroid) + "</b> | 2-Closure: <b>" + esc(rec.twoClosure) + "</b></span>");
      if (rec.rootSeed) {
        pills.push('<button class="s3-pill" data-jump="' + esc(rec.rootSeed) + '" style="background:#0f766e;color:#fff;border:none;padding:2px 7px;border-radius:4px;cursor:pointer;">Root: ' + esc(rec.rootSeed) + "</button>");
      }
      if (rec.parent) {
        pills.push('<button class="s3-pill" data-jump="' + esc(rec.parent) + '" style="background:#1d4ed8;color:#fff;border:none;padding:2px 7px;border-radius:4px;cursor:pointer;">Parent: ' + esc(rec.parent) + "</button>");
      }
      if (rec.prevRung) {
        pills.push('<button class="s3-pill" data-jump="' + esc(rec.prevRung) + '" style="background:#7c3aed;color:#fff;border:none;padding:2px 7px;border-radius:4px;cursor:pointer;">&lt;&lt; Prev Rung: ' + esc(rec.prevRung) + "</button>");
      }
      if (rec.nextRung) {
        pills.push('<button class="s3-pill" data-jump="' + esc(rec.nextRung) + '" style="background:#7c3aed;color:#fff;border:none;padding:2px 7px;border-radius:4px;cursor:pointer;">Next Rung: ' + esc(rec.nextRung) + " &gt;&gt;</button>");
      }

      var twinHtml = "";
      if (rec.twins && rec.twins.length) {
        var btns = rec.twins.map(function (tid) {
          var href = "lie_fold_studio.html?id=" + encodeURIComponent(rec.id) + "&a=" + encodeURIComponent(rec.id) + "&b=" + encodeURIComponent(tid);
          return '<a href="' + href + '" style="background:#b45309;color:#fff;text-decoration:none;padding:2px 7px;border-radius:4px;">Compare B: ' + esc(tid) + "</a>";
        });
        twinHtml =
          '<div style="margin-top:6px;display:flex;flex-wrap:wrap;gap:6px;align-items:center;">' +
          '<span style="color:#fbbf24;">Twin Species: ' + esc(rec.twinSpecies) + "</span>" +
          btns.join("") + "</div>";
      }

      card.innerHTML =
        '<div style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;">' + pills.join("") + "</div>" +
        '<div style="margin-top:5px;color:#cbd5e1;">Octal frob8: <b>' + esc(rec.frob8) +
        "</b> | WP8: <b>[" + esc((rec.wp8 || []).join(",")) +
        "]</b> | Gram: <b>[" + esc((rec.gramRanks || []).join(",")) +
        "]</b> | engelHash: <b>" + esc(rec.engelHash) + "</b></div>" +
        twinHtml;

      card.querySelectorAll(".s3-pill").forEach(function (btn) {
        btn.addEventListener("click", function () {
          renderGenealogy(btn.getAttribute("data-jump"));
        });
      });
    }

    document.getElementById("s3-pclass-filter").addEventListener("change", applyRowFilters);
    document.getElementById("s3-twin-filter").addEventListener("change", applyRowFilters);
    document.getElementById("s3-canon-only").addEventListener("change", applyRowFilters);
    document.getElementById("s3-jump-btn").addEventListener("click", function () {
      var q = document.getElementById("s3-id-jump").value.trim();
      if (q && map[q]) renderGenealogy(q);
    });

    document.addEventListener("click", function (ev) {
      var tr = ev.target && ev.target.closest ? ev.target.closest("tbody tr") : null;
      if (!tr) return;
      var rid = tr.getAttribute("data-id") || (tr.cells[1] ? tr.cells[1].textContent.trim() : "");
      if (rid && map[rid]) renderGenealogy(rid);
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", injectIndexLineageUI);
  } else {
    injectIndexLineageUI();
  }
})();
/* === STEP3_LINEAGE_TWIN_UI_END === */
