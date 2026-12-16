/* ============================================================================
 * char2_index_studio_linker.js (Pure 7-Bit ASCII, Zero External Dependencies)
 * Connects dist/index.html to the 5-View Studio for BOTH Single-LA inspection
 * and Dual-LA Side-by-Side Comparison Mode.
 * ============================================================================ */
(function () {
  "use strict";
  if (window.__CHAR2_INDEX_STUDIO_LINKER_INSTALLED__) return;
  window.__CHAR2_INDEX_STUDIO_LINKER_INSTALLED__ = true;

  var HANDOFF_KEY = "char2_studio_handoff_v2";
  var STUDIO_TARGET = "char2_lie_fold_studio.html";

  var manifest = (window.CHAR2_STUDIO_MANIFEST && window.CHAR2_STUDIO_MANIFEST.records) || [];
  var byId = Object.create(null);
  var byName = Object.create(null);
  var byIdx = Object.create(null);

  function indexRecord(r, i) {
    if (!r) return;
    var idx = typeof r.idx === "number" ? r.idx : i;
    byIdx[idx] = r;
    if (r.id !== undefined && r.id !== null) {
      byId[String(r.id)] = r;
      byId[String(r.id).toLowerCase()] = r;
    }
    if (r.name) {
      byName[String(r.name)] = r;
      byName[String(r.name).toLowerCase()] = r;
    }
  }
  for (var m = 0; m < manifest.length; m++) {
    indexRecord(manifest[m], m);
  }

  var state = {
    selectedSingle: null,
    slotA: null,
    slotB: null,
    mutating: false
  };

  function detectStudioTarget() {
    var links = document.querySelectorAll("a[href]");
    for (var i = 0; i < links.length; i++) {
      var h = links[i].getAttribute("href") || "";
      if (h.indexOf("char2_lie_fold_studio.html") !== -1) return "char2_lie_fold_studio.html";
      if (h.indexOf("lie_fold_studio.html") !== -1) return "lie_fold_studio.html";
      if (h.indexOf("char2_lie_structural_studio.html") !== -1) return "char2_lie_structural_studio.html";
    }
    return STUDIO_TARGET;
  }

  function injectStyles() {
    if (document.getElementById("c2-studio-linker-css")) return;
    var st = document.createElement("style");
    st.id = "c2-studio-linker-css";
    st.textContent = [
      "body.c2-has-dock { padding-bottom: 82px !important; }",
      "tr.c2-row-active { outline: 1.5px solid #38bdf8 !important; background-color: rgba(56, 189, 248, 0.10) !important; }",
      "tr.c2-row-slot-a { box-shadow: inset 4px 0 0 #38bdf8 !important; }",
      "tr.c2-row-slot-b { box-shadow: inset 4px 0 0 #f59e0b !important; }",
      "tr.c2-row-slot-a.c2-row-slot-b { box-shadow: inset 4px 0 0 #10b981 !important; }",
      ".c2-cmp-th { text-align: right; padding: 6px 10px; font-family: monospace; font-size: 11px; color: #94a3b8; white-space: nowrap; }",
      ".c2-cmp-td { text-align: right; white-space: nowrap; padding: 4px 8px; vertical-align: middle; }",
      ".c2-pill-btn { display: inline-flex; align-items: center; justify-content: center; margin-left: 4px; padding: 2px 7px; border-radius: 4px; border: 1px solid #334155; background: #161b28; color: #cbd5e1; font-family: monospace; font-size: 11px; font-weight: 600; cursor: pointer; line-height: 1.3; transition: all 0.12s ease; }",
      ".c2-pill-btn:hover { border-color: #64748b; color: #ffffff; background: #1e293b; }",
      ".c2-pill-btn.c2-active-a { background: #0284c7; border-color: #38bdf8; color: #ffffff; }",
      ".c2-pill-btn.c2-active-b { background: #b45309; border-color: #f59e0b; color: #ffffff; }",
      ".c2-pill-open { background: #312e81; border-color: #6366f1; color: #e0e7ff; }",
      ".c2-pill-open:hover { background: #4338ca; border-color: #818cf8; color: #ffffff; }",
      "#c2-compare-dock { position: fixed; left: 16px; right: 16px; bottom: 14px; z-index: 9999; display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; padding: 10px 16px; border-radius: 10px; background: rgba(18, 20, 28, 0.97); border: 1px solid #334155; box-shadow: 0 12px 32px rgba(0, 0, 0, 0.65); color: #e2e8f0; font-family: system-ui, -apple-system, sans-serif; font-size: 13px; }",
      "#c2-compare-dock.c2-dock-empty { display: none; }",
      ".c2-dock-slots { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; }",
      ".c2-slot-chip { display: inline-flex; align-items: center; gap: 8px; padding: 5px 10px; border-radius: 6px; background: #181d2a; border: 1px solid #334155; font-family: monospace; font-size: 12px; }",
      ".c2-slot-chip.slot-a { border-color: #38bdf8; }",
      ".c2-slot-chip.slot-b { border-color: #f59e0b; }",
      ".c2-slot-tag { font-weight: 700; padding: 1px 5px; border-radius: 3px; font-size: 11px; }",
      ".c2-slot-tag.tag-a { background: rgba(56, 189, 248, 0.2); color: #38bdf8; }",
      ".c2-slot-tag.tag-b { background: rgba(245, 158, 11, 0.2); color: #fbbf24; }",
      ".c2-slot-clear { background: transparent; border: none; color: #94a3b8; cursor: pointer; font-family: monospace; font-size: 12px; padding: 0 3px; }",
      ".c2-slot-clear:hover { color: #f87171; }",
      ".c2-dock-actions { display: flex; align-items: center; gap: 8px; }",
      ".c2-dock-btn { padding: 6px 12px; border-radius: 6px; border: 1px solid #475569; background: #1e293b; color: #e2e8f0; font-size: 12px; font-weight: 600; cursor: pointer; }",
      ".c2-dock-btn:hover { background: #334155; }",
      ".c2-dock-btn-primary { background: #4f46e5; border-color: #818cf8; color: #ffffff; }",
      ".c2-dock-btn-primary:hover { background: #4338ca; }",
      ".c2-dock-btn-compare { background: #0d9488; border-color: #2dd4bf; color: #ffffff; }",
      ".c2-dock-btn-compare:hover { background: #0f766e; }",
      ".c2-dock-btn-compare:disabled { opacity: 0.45; cursor: not-allowed; }"
    ].join("\n");
    document.head.appendChild(st);
  }

  function parseHeaderMap(table) {
    var map = { id: 0, name: 1, dim: 2, stage: 3 };
    if (!table) return map;
    var ths = table.querySelectorAll("thead th");
    for (var i = 0; i < ths.length; i++) {
      if (ths[i].classList.contains("c2-cmp-th")) continue;
      var txt = (ths[i].textContent || "").trim().toLowerCase();
      if (txt === "id" || txt === "#" || txt.indexOf("algebra id") !== -1 || txt.indexOf("accession") !== -1) { map.id = i; map.name = i; }
      else if (txt.indexOf("name") !== -1 || txt.indexOf("algebra") !== -1 || txt.indexOf("class") !== -1) map.name = i;
      else if (txt === "d" || txt === "dim" || txt.indexOf("dimension") !== -1) map.dim = i;
      else if (txt.indexOf("stage") !== -1) map.stage = i;
      else if (txt.indexOf("der") !== -1 && map.der === undefined) map.der = i;
      else if ((txt.indexOf("2cl") !== -1 || txt.indexOf("closure") !== -1) && map.twocl === undefined) map.twocl = i;
      else if (txt.indexOf("family") !== -1 || txt.indexOf("mech") !== -1) map.family = i;
    }
    if (map.id === map.stage && map.name !== map.stage) map.id = map.name;
    return map;
  }

  function resolveRecordFromTr(tr) {
    if (!tr) return null;
    if (tr.__c2Record) return tr.__c2Record;

    var ds = tr.dataset || {};
    var candIds = [ds.id, ds.recordId, ds.algebraId, ds.key];
    var innerLink = tr.querySelector("a[href*='id='], button[data-id]");
    if (innerLink) {
      if (innerLink.dataset && innerLink.dataset.id) candIds.push(innerLink.dataset.id);
      var href = innerLink.getAttribute("href") || "";
      var mId = href.match(/[?&]id=([^&#]+)/);
      if (mId) candIds.push(decodeURIComponent(mId[1]));
    }
    for (var c = 0; c < candIds.length; c++) {
      var cid = candIds[c];
      if (cid !== undefined && cid !== null && cid !== "") {
        if (byId[String(cid)]) {
          tr.__c2Record = byId[String(cid)];
          return tr.__c2Record;
        }
        if (byId[String(cid).toLowerCase()]) {
          tr.__c2Record = byId[String(cid).toLowerCase()];
          return tr.__c2Record;
        }
      }
    }
    if (ds.idx !== undefined && byIdx[Number(ds.idx)]) {
      tr.__c2Record = byIdx[Number(ds.idx)];
      return tr.__c2Record;
    }

    var cells = tr.querySelectorAll("td");
    if (!cells.length) return null;
    var hmap = parseHeaderMap(tr.closest("table"));
    var cId = cells[hmap.id] ? cells[hmap.id].textContent.trim() : "";
    var cName = cells[hmap.name] ? cells[hmap.name].textContent.trim() : "";
    if (cId && byId[cId]) {
      tr.__c2Record = byId[cId];
      return tr.__c2Record;
    }
    if (cName && byId[cName]) {
      tr.__c2Record = byId[cName];
      return tr.__c2Record;
    }
    if (cName && byId[cName.toLowerCase()]) {
      tr.__c2Record = byId[cName.toLowerCase()];
      return tr.__c2Record;
    }
    if (cName && byName[cName]) {
      tr.__c2Record = byName[cName];
      return tr.__c2Record;
    }
    if (cName && byName[cName.toLowerCase()]) {
      tr.__c2Record = byName[cName.toLowerCase()];
      return tr.__c2Record;
    }

    // Fallback: synthesize record metadata directly from visible table cells
    var cDimText = cells[hmap.dim] ? cells[hmap.dim].textContent.trim() : "";
    var mDim = cDimText.match(/(\d+)/);
    var dimVal = mDim ? parseInt(mDim[1], 10) : 0;
    if (!dimVal && !cId && !cName) return null;

    var cStageText = cells[hmap.stage] ? cells[hmap.stage].textContent.trim() : "1";
    var mStage = cStageText.match(/(\d+)/);
    var stgVal = mStage ? parseInt(mStage[1], 10) : 1;

    var synth = {
      idx: tr.sectionRowIndex >= 0 ? tr.sectionRowIndex : 0,
      id: ((cId && !/^S\d+/i.test(cId)) ? cId : (cName || cId || ("ROW_" + (tr.sectionRowIndex + 1)))),
      name: cName || cId || ("Algebra_" + (tr.sectionRowIndex + 1)),
      stage: stgVal,
      dim: dimVal || 14,
      even_dim: dimVal || 14,
      odd_dim: 0,
      is_super: false,
      family: hmap.family !== undefined && cells[hmap.family] ? cells[hmap.family].textContent.trim() : "",
      mechanism: "",
      der_dim: hmap.der !== undefined && cells[hmap.der] ? parseInt(cells[hmap.der].textContent, 10) || null : null,
      two_closure_dim: hmap.twocl !== undefined && cells[hmap.twocl] ? parseInt(cells[hmap.twocl].textContent, 10) || null : null,
      pack_file: "stage_" + (stgVal < 10 ? "0" + stgVal : String(stgVal)) + ".bin",
      byte_offset: 0,
      byte_len: 0,
      nnz_brackets: 0
    };
    tr.__c2Record = synth;
    return synth;
  }

  function saveHandoff(recA, recB, mode) {
    try {
      var payload = {
        ts: Date.now(),
        mode: mode || (recB ? "compare" : "single"),
        a: recA || null,
        b: recB || null
      };
      localStorage.setItem(HANDOFF_KEY, JSON.stringify(payload));
    } catch (_e) {}
  }

  function buildStudioUrl(basePage, recA, recB) {
    var target = basePage || detectStudioTarget();
    target = target.split("?")[0].split("#")[0];
    if (!recA) return target;
    var p = new URLSearchParams();
    p.set("id", String(recA.id));
    if (recA.idx !== undefined) p.set("idx", String(recA.idx));
    if (recA.stage !== undefined) p.set("stage", recA.stage < 10 ? "0" + recA.stage : String(recA.stage));
    if (recA.dim) p.set("dim", String(recA.dim));
    if (recA.byte_offset !== undefined) p.set("offset", String(recA.byte_offset));
    if (recA.byte_len !== undefined) p.set("len", String(recA.byte_len));
    if (recA.name) p.set("name", String(recA.name));

    if (recB) {
      p.set("mode", "compare");
      p.set("compare", String(recB.id));
      if (recB.idx !== undefined) p.set("cidx", String(recB.idx));
      if (recB.stage !== undefined) p.set("cstage", recB.stage < 10 ? "0" + recB.stage : String(recB.stage));
      if (recB.dim) p.set("cdim", String(recB.dim));
      if (recB.byte_offset !== undefined) p.set("coffset", String(recB.byte_offset));
      if (recB.byte_len !== undefined) p.set("clen", String(recB.byte_len));
      if (recB.name) p.set("cname", String(recB.name));
    }
    return target + "?" + p.toString();
  }

  function launchStudio(recA, recB, openNewTab, customTarget) {
    if (!recA) return;
    saveHandoff(recA, recB || null, recB ? "compare" : "single");
    var url = buildStudioUrl(customTarget, recA, recB || null);
    if (openNewTab) {
      window.open(url, "_blank");
    } else {
      window.location.href = url;
    }
  }

  function sameRec(x, y) {
    return !!(x && y && String(x.id) === String(y.id));
  }

  function syncGlobalStudioButtons() {
    var activeA = (state.slotA && state.slotB) ? state.slotA : (state.selectedSingle || state.slotA || state.slotB);
    var activeB = (state.slotA && state.slotB) ? state.slotB : null;
    var els = document.querySelectorAll("a, button");
    for (var i = 0; i < els.length; i++) {
      var el = els[i];
      if (el.closest("tbody") || el.closest("#c2-compare-dock")) continue;
      var href = el.getAttribute("href") || "";
      var txt = (el.textContent || "").trim().toLowerCase();
      var isStudioBtn = (
        href.indexOf("fold_studio") !== -1 ||
        href.indexOf("structural_studio") !== -1 ||
        (txt.indexOf("5-view") !== -1) ||
        (txt.indexOf("fold studio") !== -1) ||
        (txt.indexOf("structural studio") !== -1)
      );
      if (!isStudioBtn) continue;
      if (activeA && el.tagName === "A") {
        var base = href ? href.split("?")[0] : detectStudioTarget();
        el.setAttribute("href", buildStudioUrl(base, activeA, activeB));
      }
      if (activeA && activeB) {
        el.setAttribute("title", "Compare A (" + activeA.name + ") vs B (" + activeB.name + ") in 5-View Studio");
      } else if (activeA) {
        el.setAttribute("title", "Open " + activeA.name + " (d=" + activeA.dim + ") in 5-View Studio");
      }
    }
  }

  function updateRowHighlights() {
    var prevMut = state.mutating;
    state.mutating = true;
    try {
    var rows = document.querySelectorAll("tbody tr");
    for (var i = 0; i < rows.length; i++) {
      var tr = rows[i];
      var rec = resolveRecordFromTr(tr);
      if (!rec) continue;
      tr.classList.toggle("c2-row-active", sameRec(rec, state.selectedSingle));
      tr.classList.toggle("c2-row-slot-a", sameRec(rec, state.slotA));
      tr.classList.toggle("c2-row-slot-b", sameRec(rec, state.slotB));
      var btnA = tr.querySelector(".c2-btn-a");
      var btnB = tr.querySelector(".c2-btn-b");
      if (btnA) btnA.classList.toggle("c2-active-a", sameRec(rec, state.slotA));
      if (btnB) btnB.classList.toggle("c2-active-b", sameRec(rec, state.slotB));
    }
    renderDock();
    syncGlobalStudioButtons();
    } finally {
      state.mutating = prevMut;
    }
  }

  function ensureDock() {
    var dock = document.getElementById("c2-compare-dock");
    if (dock) return dock;
    dock = document.createElement("div");
    dock.id = "c2-compare-dock";
    dock.className = "c2-dock-empty";
    document.body.appendChild(dock);
    return dock;
  }

  function renderDock() {
    var dock = ensureDock();
    var a = state.slotA;
    var b = state.slotB;
    if (!a && !b) {
      dock.className = "c2-dock-empty";
      dock.innerHTML = "";
      document.body.classList.remove("c2-has-dock");
      return;
    }
    dock.className = "";
    document.body.classList.add("c2-has-dock");
    var html = ['<div class="c2-dock-slots">'];
    if (a) {
      html.push(
        '<span class="c2-slot-chip slot-a">' +
          '<span class="c2-slot-tag tag-a">LA A</span>' +
          '<span>' + escapeHtml(a.name) + ' (d=' + a.dim + ', S' + a.stage + ')</span>' +
          '<button type="button" class="c2-slot-clear" data-act="clear-a" title="Clear Slot A">x</button>' +
        '</span>'
      );
    } else {
      html.push(
        '<span class="c2-slot-chip">' +
          '<span class="c2-slot-tag tag-a">LA A</span>' +
          '<span style="color:#94a3b8">Click [A] on any row</span>' +
        '</span>'
      );
    }
    if (b) {
      html.push(
        '<span class="c2-slot-chip slot-b">' +
          '<span class="c2-slot-tag tag-b">LA B</span>' +
          '<span>' + escapeHtml(b.name) + ' (d=' + b.dim + ', S' + b.stage + ')</span>' +
          '<button type="button" class="c2-slot-clear" data-act="clear-b" title="Clear Slot B">x</button>' +
        '</span>'
      );
    } else {
      html.push(
        '<span class="c2-slot-chip">' +
          '<span class="c2-slot-tag tag-b">LA B</span>' +
          '<span style="color:#94a3b8">Click [B] on a second row to compare</span>' +
        '</span>'
      );
    }
    html.push("</div>");

    var primarySingle = state.selectedSingle || a || b;
    html.push('<div class="c2-dock-actions">');
    if (a && b) {
      html.push('<button type="button" class="c2-dock-btn" data-act="swap">Swap A/B</button>');
    }
    if (primarySingle) {
      html.push(
        '<button type="button" class="c2-dock-btn c2-dock-btn-primary" data-act="open-single">' +
          'Open ' + escapeHtml(primarySingle.name) + ' in 5-View' +
        '</button>'
      );
    }
    html.push(
      '<button type="button" class="c2-dock-btn c2-dock-btn-compare" data-act="open-compare"' +
        ((a && b) ? "" : " disabled") + '>' +
        'Compare A vs B in 5-View Studio' +
      '</button>'
    );
    html.push('<button type="button" class="c2-dock-btn" data-act="clear-all">Clear</button>');
    html.push("</div>");
    dock.innerHTML = html.join("");
  }

  function escapeHtml(s) {
    return String(s || "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function decorateCatalogTables() {
    if (state.mutating) return;
    state.mutating = true;
    try {
      var tables = document.querySelectorAll("table");
      for (var t = 0; t < tables.length; t++) {
        var tbl = tables[t];
        var tbody = tbl.querySelector("tbody");
        if (!tbody) continue;
        var rows = tbody.querySelectorAll("tr");
        if (!rows.length) continue;

        var theadRow = tbl.querySelector("thead tr");
        if (theadRow && !theadRow.querySelector(".c2-cmp-th")) {
          var th = document.createElement("th");
          th.className = "c2-cmp-th";
          th.textContent = "Compare / 5-View";
          theadRow.appendChild(th);
        }

        for (var r = 0; r < rows.length; r++) {
          var tr = rows[r];
          if (tr.querySelector(".c2-cmp-td")) continue;
          var rec = resolveRecordFromTr(tr);
          if (!rec) continue;

          // Also rewrite any existing per-row studio anchors cleanly
          var rowLinks = tr.querySelectorAll("a[href*='studio']");
          for (var k = 0; k < rowLinks.length; k++) {
            var baseHref = (rowLinks[k].getAttribute("href") || "").split("?")[0];
            rowLinks[k].setAttribute("href", buildStudioUrl(baseHref, rec, null));
          }

          var td = document.createElement("td");
          td.className = "c2-cmp-td";
          td.innerHTML =
            '<button type="button" class="c2-pill-btn c2-btn-a" data-c2act="slot-a" title="Pin as Algebra A for Comparison">A</button>' +
            '<button type="button" class="c2-pill-btn c2-btn-b" data-c2act="slot-b" title="Pin as Algebra B for Comparison">B</button>' +
            '<button type="button" class="c2-pill-btn c2-pill-open" data-c2act="open-row" title="Open this Lie Algebra in 5-View Studio">5-View</button>';
          tr.appendChild(td);
        }
      }
      updateRowHighlights();
    } finally {
      state.mutating = false;
    }
  }

  function findFirstVisibleRecord() {
    var rows = document.querySelectorAll("tbody tr");
    for (var i = 0; i < rows.length; i++) {
      var tr = rows[i];
      if (tr.offsetParent !== null || tr.style.display !== "none") {
        var rec = resolveRecordFromTr(tr);
        if (rec) return rec;
      }
    }
    return manifest.length ? manifest[0] : null;
  }

  // Capture-phase click handler intercepts:
  //   1. [A], [B], [5-View] row pills
  //   2. Dock buttons
  //   3. Row clicks (sets selectedSingle)
  //   4. Existing "5-View Fold" / "Studio" buttons anywhere on index.html
  document.addEventListener("click", function (ev) {
    var dockBtn = ev.target.closest && ev.target.closest("#c2-compare-dock [data-act]");
    if (dockBtn) {
      ev.preventDefault();
      ev.stopPropagation();
      var act = dockBtn.getAttribute("data-act");
      if (act === "clear-a") state.slotA = null;
      else if (act === "clear-b") state.slotB = null;
      else if (act === "clear-all") {
        state.slotA = null;
        state.slotB = null;
        state.selectedSingle = null;
      } else if (act === "swap") {
        var tmp = state.slotA;
        state.slotA = state.slotB;
        state.slotB = tmp;
      } else if (act === "open-single") {
        var targetRec = state.selectedSingle || state.slotA || state.slotB;
        if (targetRec) launchStudio(targetRec, null, false);
        return;
      } else if (act === "open-compare") {
        if (state.slotA && state.slotB) launchStudio(state.slotA, state.slotB, false);
        return;
      }
      updateRowHighlights();
      return;
    }

    var pill = ev.target.closest && ev.target.closest("[data-c2act]");
    if (pill) {
      ev.preventDefault();
      ev.stopPropagation();
      var tr = pill.closest("tr");
      var rec = resolveRecordFromTr(tr);
      if (!rec) return;
      var pact = pill.getAttribute("data-c2act");
      if (pact === "slot-a") {
        state.slotA = sameRec(state.slotA, rec) ? null : rec;
        state.selectedSingle = rec;
      } else if (pact === "slot-b") {
        state.slotB = sameRec(state.slotB, rec) ? null : rec;
        state.selectedSingle = rec;
      } else if (pact === "open-row") {
        state.selectedSingle = rec;
        updateRowHighlights();
        launchStudio(rec, null, false);
        return;
      }
      updateRowHighlights();
      return;
    }

    var studioCtrl = ev.target.closest && ev.target.closest("a, button");
    if (studioCtrl && !studioCtrl.closest("#c2-compare-dock")) {
      var href = studioCtrl.getAttribute("href") || "";
      var txt = (studioCtrl.textContent || "").trim().toLowerCase();
      var isStudioNav = (
        href.indexOf("fold_studio") !== -1 ||
        href.indexOf("structural_studio") !== -1 ||
        txt.indexOf("5-view") !== -1 ||
        txt.indexOf("fold studio") !== -1 ||
        txt.indexOf("structural studio") !== -1
      );
      if (isStudioNav) {
        var rowTr = studioCtrl.closest("tbody tr");
        var baseHref = href ? href.split("?")[0] : detectStudioTarget();
        var openBlank = studioCtrl.getAttribute("target") === "_blank";
        ev.preventDefault();
        ev.stopPropagation();
        if (ev.stopImmediatePropagation) ev.stopImmediatePropagation();

        if (rowTr) {
          var rowRec = resolveRecordFromTr(rowTr);
          if (rowRec) {
            state.selectedSingle = rowRec;
            launchStudio(rowRec, null, openBlank, baseHref);
            return;
          }
        }
        if (state.slotA && state.slotB) {
          launchStudio(state.slotA, state.slotB, openBlank, baseHref);
          return;
        }
        var chosen = state.selectedSingle || state.slotA || state.slotB || findFirstVisibleRecord();
        if (chosen) {
          launchStudio(chosen, null, openBlank, baseHref);
          return;
        }
      }
    }

    var clickedTr = ev.target.closest && ev.target.closest("tbody tr");
    if (clickedTr) {
      var clickedRec = resolveRecordFromTr(clickedTr);
      if (clickedRec) {
        state.selectedSingle = clickedRec;
        if (ev.shiftKey) {
          if (!state.slotA) state.slotA = clickedRec;
          else if (!sameRec(state.slotA, clickedRec)) state.slotB = clickedRec;
        }
        updateRowHighlights();
      }
    }
  }, true);

  function boot() {
    injectStyles();
    decorateCatalogTables();
    var obsTimer = null;
    var obs = new MutationObserver(function (mutations) {
      if (state.mutating) return;
      var relevant = false;
      for (var i = 0; i < mutations.length; i++) {
        var t = mutations[i].target;
        if (t && t.closest && t.closest("#c2-compare-dock")) continue;
        relevant = true;
        break;
      }
      if (!relevant) return;
      if (obsTimer) clearTimeout(obsTimer);
      obsTimer = setTimeout(decorateCatalogTables, 60);
    });
    obs.observe(document.body, { childList: true, subtree: true });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", boot);
  } else {
    boot();
  }
})();
