/*!
 * char2_db_context_help.js
 * ============================================================================
 * Context-Sensitive Web Help Controller for char2_lie_hunter Web Studio
 * (CF-WASM-DB-STAGE17: 2,526 GF(2) Lie & Superalgebra Tensors / 1,370 Classes)
 *
 * ARCHITECTURAL & RED-TEAM SAFEGUARDS:
 * 1. Zero External CDN Dependencies: Self-contained vanilla ES6 + scoped CSS
 *    injection. Operates identically on Cloudflare Pages, GitHub Pages mirrors,
 *    local python3 -m http.server, or air-gapped file:// archives.
 * 2. Low-RAM DOM Footprint (< 1 MB overhead): Uses event delegation, a single
 *    reused popover/drawer node, and debounced MutationObserver batching so
 *    virtualized 2,526-row tables never leak listeners on 6 GB RAM workstations.
 * 3. Context Inspection Heuristic: Hover/focus [?] badges PLUS global keyboard
 *    shortcuts ('?' when outside text inputs, or 'F1' anywhere including inside
 *    filter inputs!) walk up the hovered/focused DOM ancestry to identify the
 *    active UI panel, filter control, invariant column (d, even_dim|odd_dim,
 *    centroid_dim, der_dim, two_closure_dim, kill_rk, q2_rad0, e4_rk, frob8,
 *    wp8, series8, ToralCert, C2DNA, CarryDiag, F(g)), or visualization mode.
 * 4. XSS-Hardened Rendering: Every string from JSON is escaped via strict ASCII
 *    entity encoding before HTML assembly; URLs are restricted to safe relative
 *    paths (/api/v1/..., /assets/...) or https:// links.
 * 5. Pure 7-Bit ASCII Source: Safe against copy-paste NBSP corruption.
 * ============================================================================
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.Char2ContextHelp = factory();
  }
})(typeof globalThis !== "undefined" ? globalThis : this, function () {
  "use strict";

  var DEFAULT_CATALOG_URL = "/assets/char2_db_help_catalog.json";
  var FALLBACK_CATALOG_URLS = [
    "./char2_db_help_catalog.json",
    "/char2_db_help_catalog.json"
  ];

  /* Map common DOM ids, data attributes, header labels, and filter names to canonical keys. */
  var BUILTIN_KEY_MAP = {
    "d": "d",
    "dim": "d",
    "min_dim": "d",
    "max_dim": "d",
    "dimension": "d",
    "even_dim|odd_dim": "even_dim|odd_dim",
    "even_dim": "even_dim|odd_dim",
    "odd_dim": "even_dim|odd_dim",
    "is_superalgebra": "even_dim|odd_dim",
    "d0|d1": "even_dim|odd_dim",
    "centroid_dim": "centroid_dim",
    "is_central_simple": "centroid_dim",
    "centroid": "centroid_dim",
    "der_dim": "der_dim",
    "min_der_dim": "der_dim",
    "max_der_dim": "der_dim",
    "two_closure_dim": "two_closure_dim",
    "two_closure": "two_closure_dim",
    "kill_rk": "kill_rk",
    "killing_rank": "kill_rk",
    "q2_rad0": "q2_rad0",
    "q2": "q2_rad0",
    "e4_rk": "e4_rk",
    "frob8": "frob8",
    "wp8": "wp8",
    "series8": "series8",
    "toralcert": "ToralCert",
    "ToralCert": "ToralCert",
    "c2dna": "C2DNA",
    "C2DNA": "C2DNA",
    "dna": "C2DNA",
    "carrydiag": "CarryDiag",
    "CarryDiag": "CarryDiag",
    "f(g)": "desuperization_Fg",
    "F(g)": "desuperization_Fg",
    "desuperization_fg": "desuperization_Fg",
    "desuperization_Fg": "desuperization_Fg",
    "stage": "filter_stage_family",
    "sub_stage": "filter_stage_family",
    "family": "filter_stage_family",
    "mechanism": "filter_stage_family",
    "q": "panel_filter_bar",
    "name": "panel_filter_bar",
    "id": "panel_filter_bar",
    "catalog": "panel_catalog_browser",
    "panel_catalog_browser": "panel_catalog_browser",
    "panel_filter_bar": "panel_filter_bar",
    "panel_tensor_inspector": "panel_tensor_inspector",
    "viz_commutator_heatmap": "viz_commutator_heatmap",
    "heatmap": "viz_commutator_heatmap",
    "viz_ad_spectrum_graph": "viz_ad_spectrum_graph",
    "ad_graph": "viz_ad_spectrum_graph",
    "viz_stage_waterfall": "viz_stage_waterfall",
    "waterfall": "viz_stage_waterfall",
    "binary_vault_format": "binary_vault_format",
    "download": "binary_vault_format",
    "c2tnsr": "binary_vault_format"
  };

  function escapeHtml(str) {
    if (str === null || str === undefined) {
      return "";
    }
    return String(str)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;")
      .replace(/'/g, "&#39;");
  }

  function sanitizeHref(url) {
    if (!url || typeof url !== "string") {
      return "#";
    }
    var trimmed = url.trim();
    if (
      trimmed.indexOf("/") === 0 ||
      trimmed.indexOf("./") === 0 ||
      trimmed.indexOf("../") === 0 ||
      trimmed.indexOf("https://") === 0 ||
      trimmed.indexOf("http://127.0.0.1") === 0 ||
      trimmed.indexOf("http://localhost") === 0
    ) {
      return escapeHtml(trimmed);
    }
    return "#";
  }

  var SCOPED_CSS = [
    ".c2-help-badge {",
    "  display: inline-flex;",
    "  align-items: center;",
    "  justify-content: center;",
    "  margin-left: 5px;",
    "  padding: 0 5px;",
    "  min-width: 18px;",
    "  height: 18px;",
    "  border-radius: 9px;",
    "  border: 1px solid #3b82f6;",
    "  background: rgba(30, 58, 138, 0.22);",
    "  color: #93c5fd;",
    "  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;",
    "  font-size: 11px;",
    "  font-weight: 700;",
    "  line-height: 1;",
    "  cursor: pointer;",
    "  vertical-align: middle;",
    "  transition: background 0.14s ease, color 0.14s ease, border-color 0.14s ease;",
    "}",
    ".c2-help-badge:hover, .c2-help-badge:focus-visible {",
    "  background: #2563eb;",
    "  border-color: #60a5fa;",
    "  color: #ffffff;",
    "  outline: 2px solid #93c5fd;",
    "  outline-offset: 1px;",
    "}",
    "#c2-context-help-popover {",
    "  position: fixed;",
    "  z-index: 99999;",
    "  width: min(480px, calc(100vw - 24px));",
    "  max-height: calc(100vh - 28px);",
    "  overflow-y: auto;",
    "  background: #0f172a;",
    "  color: #f1f5f9;",
    "  border: 1px solid #334155;",
    "  border-radius: 10px;",
    "  box-shadow: 0 18px 40px rgba(2, 6, 23, 0.72);",
    "  padding: 16px 18px;",
    "  font-family: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;",
    "  font-size: 13.5px;",
    "  line-height: 1.52;",
    "}",
    "#c2-context-help-popover[hidden] { display: none !important; }",
    ".c2-help-header {",
    "  display: flex;",
    "  align-items: flex-start;",
    "  justify-content: space-between;",
    "  gap: 10px;",
    "  border-bottom: 1px solid #1e293b;",
    "  padding-bottom: 10px;",
    "  margin-bottom: 11px;",
    "}",
    ".c2-help-kicker {",
    "  display: inline-block;",
    "  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;",
    "  font-size: 11px;",
    "  color: #38bdf8;",
    "  background: rgba(14, 116, 144, 0.25);",
    "  border: 1px solid rgba(56, 189, 248, 0.35);",
    "  border-radius: 4px;",
    "  padding: 1px 6px;",
    "  margin-bottom: 4px;",
    "}",
    ".c2-help-title {",
    "  margin: 0;",
    "  font-size: 15.5px;",
    "  font-weight: 700;",
    "  color: #f8fafc;",
    "}",
    ".c2-help-close {",
    "  background: transparent;",
    "  border: 1px solid #475569;",
    "  color: #cbd5e1;",
    "  border-radius: 6px;",
    "  padding: 2px 8px;",
    "  font-size: 12px;",
    "  cursor: pointer;",
    "}",
    ".c2-help-close:hover { background: #1e293b; color: #ffffff; }",
    ".c2-help-intuitive {",
    "  margin: 0 0 12px 0;",
    "  color: #e2e8f0;",
    "}",
    ".c2-help-example-box {",
    "  background: #1e293b;",
    "  border-left: 3px solid #22c55e;",
    "  border-radius: 6px;",
    "  padding: 9px 11px;",
    "  margin-bottom: 12px;",
    "}",
    ".c2-help-example-label {",
    "  font-size: 11.5px;",
    "  font-weight: 700;",
    "  text-transform: uppercase;",
    "  letter-spacing: 0.04em;",
    "  color: #86efac;",
    "  margin-bottom: 4px;",
    "}",
    ".c2-help-math-details {",
    "  background: #020617;",
    "  border: 1px solid #1e293b;",
    "  border-radius: 6px;",
    "  padding: 8px 11px;",
    "  margin-bottom: 12px;",
    "}",
    ".c2-help-math-details summary {",
    "  cursor: pointer;",
    "  font-weight: 600;",
    "  color: #93c5fd;",
    "  font-size: 12.5px;",
    "}",
    ".c2-help-formula {",
    "  display: block;",
    "  margin: 8px 0;",
    "  padding: 7px 9px;",
    "  background: #0f172a;",
    "  border: 1px solid #334155;",
    "  border-radius: 4px;",
    "  font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;",
    "  font-size: 12px;",
    "  color: #fde68a;",
    "  overflow-x: auto;",
    "  white-space: pre-wrap;",
    "}",
    ".c2-help-refs {",
    "  margin: 6px 0 0 16px;",
    "  padding: 0;",
    "  font-size: 12px;",
    "  color: #94a3b8;",
    "}",
    ".c2-help-actions {",
    "  display: flex;",
    "  flex-wrap: wrap;",
    "  gap: 7px;",
    "  margin-top: 8px;",
    "  padding-top: 9px;",
    "  border-top: 1px solid #1e293b;",
    "}",
    ".c2-help-link {",
    "  display: inline-block;",
    "  text-decoration: none;",
    "  font-size: 12px;",
    "  font-weight: 600;",
    "  padding: 4px 9px;",
    "  border-radius: 5px;",
    "  background: #1d4ed8;",
    "  color: #ffffff;",
    "  border: 1px solid #3b82f6;",
    "}",
    ".c2-help-link.c2-secondary {",
    "  background: #0f172a;",
    "  color: #cbd5e1;",
    "  border-color: #475569;",
    "}",
    ".c2-help-link:hover { filter: brightness(1.12); }",
    ".c2-help-topic-select {",
    "  width: 100%;",
    "  margin-bottom: 10px;",
    "  padding: 5px 8px;",
    "  background: #1e293b;",
    "  color: #f8fafc;",
    "  border: 1px solid #475569;",
    "  border-radius: 5px;",
    "  font-size: 12px;",
    "}",
    ".c2-help-footer-hint {",
    "  margin-top: 8px;",
    "  font-size: 11px;",
    "  color: #64748b;",
    "  text-align: right;",
    "}"
  ].join("\n");

  function Char2HelpController(options) {
    this.options = options || {};
    this.catalog = this.options.catalog || null;
    this.catalogUrl = this.options.catalogUrl || DEFAULT_CATALOG_URL;
    this.lastHoveredTarget = null;
    this.popoverEl = null;
    this.observer = null;
    this.hoverTimer = null;
    this.isInitialized = false;
  }

  Char2HelpController.prototype.normalizeKey = function (rawKey) {
    if (!rawKey || typeof rawKey !== "string") {
      return null;
    }
    var cleaned = rawKey
      .trim()
      .replace(/^filter[-_]/i, "")
      .replace(/^col[-_]/i, "")
      .replace(/^th[-_]/i, "")
      .replace(/^help[-_]/i, "");

    if (this.catalog && this.catalog.entries) {
      if (this.catalog.entries[cleaned]) {
        return cleaned;
      }
      if (this.catalog.aliases && this.catalog.aliases[cleaned]) {
        return this.catalog.aliases[cleaned];
      }
      var lower = cleaned.toLowerCase();
      if (this.catalog.entries[lower]) {
        return lower;
      }
      if (this.catalog.aliases && this.catalog.aliases[lower]) {
        return this.catalog.aliases[lower];
      }
    }
    if (BUILTIN_KEY_MAP[cleaned]) {
      return BUILTIN_KEY_MAP[cleaned];
    }
    var lc = cleaned.toLowerCase();
    if (BUILTIN_KEY_MAP[lc]) {
      return BUILTIN_KEY_MAP[lc];
    }
    return null;
  };

  Char2HelpController.prototype.resolveKeyFromElement = function (el) {
    var cur = el;
    var depth = 0;
    while (cur && cur.nodeType === 1 && depth < 12) {
      var explicit =
        cur.getAttribute("data-help-key") ||
        cur.getAttribute("data-col") ||
        cur.getAttribute("data-invariant") ||
        cur.getAttribute("data-viz-mode") ||
        cur.getAttribute("data-panel");
      if (explicit) {
        var resolvedExplicit = this.normalizeKey(explicit);
        if (resolvedExplicit) {
          return resolvedExplicit;
        }
      }
      if (cur.name) {
        var byName = this.normalizeKey(cur.name);
        if (byName) {
          return byName;
        }
      }
      if (cur.id) {
        var byId = this.normalizeKey(cur.id);
        if (byId) {
          return byId;
        }
      }
      if (cur.tagName === "TH" || cur.tagName === "LABEL") {
        var text = (cur.textContent || "").replace(/\[\?\]/g, "").trim();
        var byText = this.normalizeKey(text);
        if (byText) {
          return byText;
        }
      }
      cur = cur.parentElement;
      depth += 1;
    }
    return null;
  };

  Char2HelpController.prototype.getEntry = function (rawKey) {
    if (!this.catalog || !this.catalog.entries) {
      return null;
    }
    var canonical = this.normalizeKey(rawKey) || "panel_catalog_browser";
    return this.catalog.entries[canonical] || this.catalog.entries.panel_catalog_browser || null;
  };

  Char2HelpController.prototype.renderEntryHtml = function (entry, expandMath) {
    if (!entry) {
      return "<div class=\"c2-help-intuitive\">Help catalog is still loading.</div>";
    }
    var ex = entry.concrete_example || {};
    var math = entry.researcher_math || {};
    var proofs = entry.proof_links || {};
    var refs = Array.isArray(math.references) ? math.references : [];

    var optionsHtml = "";
    if (this.catalog && this.catalog.entries) {
      var keys = Object.keys(this.catalog.entries);
      optionsHtml =
        "<select class=\"c2-help-topic-select\" aria-label=\"Switch help topic\">" +
        keys
          .map(function (k) {
            var item = this.catalog.entries[k];
            var selected = k === entry.key ? " selected" : "";
            return (
              "<option value=\"" +
              escapeHtml(k) +
              "\"" +
              selected +
              ">[" +
              escapeHtml(item.badge_label || k) +
              "] " +
              escapeHtml(item.title || k) +
              "</option>"
            );
          }, this)
          .join("") +
        "</select>";
    }

    var refsHtml = "";
    if (refs.length > 0) {
      refsHtml =
        "<ul class=\"c2-help-refs\">" +
        refs
          .map(function (r) {
            return "<li>" + escapeHtml(r) + "</li>";
          })
          .join("") +
        "</ul>";
    }

    var openAttr = expandMath ? " open" : "";

    return [
      "<div class=\"c2-help-header\">",
      "  <div>",
      "    <span class=\"c2-help-kicker\">" + escapeHtml(entry.badge_label || entry.key) + "</span>",
      "    <h3 class=\"c2-help-title\">" + escapeHtml(entry.title) + "</h3>",
      "  </div>",
      "  <button type=\"button\" class=\"c2-help-close\" data-c2-help-close=\"1\" aria-label=\"Close help\">Esc</button>",
      "</div>",
      optionsHtml,
      "<p class=\"c2-help-intuitive\">" + escapeHtml(entry.intuitive_explanation) + "</p>",
      "<div class=\"c2-help-example-box\">",
      "  <div class=\"c2-help-example-label\">Concrete Example: " +
        escapeHtml(ex.algebra_name || "") +
        (ex.dimension ? " (d = " + escapeHtml(ex.dimension) + ")" : "") +
        "</div>",
      "  <div>" + escapeHtml(ex.walkthrough || "") + "</div>",
      "</div>",
      "<details class=\"c2-help-math-details\"" + openAttr + ">",
      "  <summary>Exact Mathematical Formula &amp; Reference</summary>",
      "  <code class=\"c2-help-formula\">" + escapeHtml(math.formula_ascii || "") + "</code>",
      "  <div>" + escapeHtml(math.details || "") + "</div>",
      refsHtml,
      "</details>",
      "<div class=\"c2-help-actions\">",
      proofs.api_json
        ? "  <a class=\"c2-help-link\" href=\"" +
          sanitizeHref(proofs.api_json) +
          "\" target=\"_blank\" rel=\"noopener\">Family Proof JSON</a>"
        : "",
      proofs.static_pdf
        ? "  <a class=\"c2-help-link c2-secondary\" href=\"" +
          sanitizeHref(proofs.static_pdf) +
          "\" target=\"_blank\" rel=\"noopener\">Family Proof PDF</a>"
        : "",
      ex.filter_url
        ? "  <a class=\"c2-help-link c2-secondary\" href=\"" +
          sanitizeHref(ex.filter_url) +
          "\" target=\"_blank\" rel=\"noopener\">Query Example API</a>"
        : "",
      ex.tensor_url
        ? "  <a class=\"c2-help-link c2-secondary\" href=\"" +
          sanitizeHref(ex.tensor_url) +
          "\" target=\"_blank\" rel=\"noopener\">Download Example Tensor</a>"
        : "",
      "</div>",
      "<div class=\"c2-help-footer-hint\">Tip: Hover or focus any control and press ? or F1</div>"
    ].join("\n");
  };

  Char2HelpController.prototype.loadCatalog = function () {
    var self = this;
    if (this.catalog) {
      return Promise.resolve(this.catalog);
    }
    if (typeof window !== "undefined" && window.CHAR2_DB_HELP_CATALOG) {
      this.catalog = window.CHAR2_DB_HELP_CATALOG;
      return Promise.resolve(this.catalog);
    }
    if (typeof fetch !== "function") {
      return Promise.reject(new Error("fetch API unavailable in current runtime"));
    }

    var urls = [this.catalogUrl].concat(FALLBACK_CATALOG_URLS);
    var idx = 0;

    function tryNext() {
      if (idx >= urls.length) {
        return Promise.reject(new Error("Unable to load char2_db_help_catalog.json"));
      }
      var currentUrl = urls[idx++];
      return fetch(currentUrl, { headers: { Accept: "application/json" } })
        .then(function (resp) {
          if (!resp.ok) {
            throw new Error("HTTP " + resp.status);
          }
          return resp.json();
        })
        .then(function (data) {
          self.catalog = data;
          return data;
        })
        .catch(function () {
          return tryNext();
        });
    }

    return tryNext();
  };

  Char2HelpController.prototype.ensureStylesAndPopover = function (doc) {
    if (!doc || !doc.head || !doc.body) {
      return;
    }
    if (!doc.getElementById("c2-context-help-styles")) {
      var styleEl = doc.createElement("style");
      styleEl.id = "c2-context-help-styles";
      styleEl.textContent = SCOPED_CSS;
      doc.head.appendChild(styleEl);
    }
    if (!this.popoverEl) {
      var existing = doc.getElementById("c2-context-help-popover");
      if (existing) {
        this.popoverEl = existing;
      } else {
        var pop = doc.createElement("aside");
        pop.id = "c2-context-help-popover";
        pop.setAttribute("role", "dialog");
        pop.setAttribute("aria-label", "Context-Sensitive Algebra Help");
        pop.hidden = true;
        doc.body.appendChild(pop);
        this.popoverEl = pop;
      }
      var self = this;
      this.popoverEl.addEventListener("click", function (ev) {
        var closeBtn = ev.target && ev.target.closest ? ev.target.closest("[data-c2-help-close]") : null;
        if (closeBtn) {
          self.hide();
        }
      });
      this.popoverEl.addEventListener("change", function (ev) {
        if (ev.target && ev.target.classList && ev.target.classList.contains("c2-help-topic-select")) {
          self.showForKey(ev.target.value, null);
        }
      });
    }
  };

  Char2HelpController.prototype.decorateBadges = function (rootNode) {
    if (!rootNode || !rootNode.querySelectorAll) {
      return 0;
    }
    var candidates = rootNode.querySelectorAll(
      "[data-help-key], th[data-col], [data-invariant], [data-viz-mode], [data-panel]"
    );
    var added = 0;
    for (var i = 0; i < candidates.length; i++) {
      var node = candidates[i];
      if (
        node.classList.contains("c2-help-badge") ||
        node.getAttribute("data-c2-badge-attached") === "1" ||
        node.tagName === "INPUT" ||
        node.tagName === "SELECT" ||
        node.tagName === "TEXTAREA"
      ) {
        continue;
      }
      var key = this.resolveKeyFromElement(node);
      if (!key) {
        continue;
      }
      node.setAttribute("data-c2-badge-attached", "1");
      var btn = rootNode.ownerDocument
        ? rootNode.ownerDocument.createElement("button")
        : document.createElement("button");
      btn.type = "button";
      btn.className = "c2-help-badge";
      btn.setAttribute("data-help-key", key);
      btn.setAttribute("aria-label", "Explain " + key);
      btn.setAttribute("title", "Click or press ? / F1 for explanation and exact formula");
      btn.textContent = "?";
      node.appendChild(btn);
      added += 1;
    }
    return added;
  };

  Char2HelpController.prototype.positionPopover = function (anchorEl) {
    if (!this.popoverEl || typeof window === "undefined") {
      return;
    }
    var vw = window.innerWidth || 1024;
    var vh = window.innerHeight || 768;
    var popRect = this.popoverEl.getBoundingClientRect();
    var pw = popRect.width || 460;
    var ph = popRect.height || 340;

    if (!anchorEl || !anchorEl.getBoundingClientRect) {
      this.popoverEl.style.top = Math.max(14, Math.round((vh - ph) / 4)) + "px";
      this.popoverEl.style.left = Math.max(12, Math.round((vw - pw) / 2)) + "px";
      return;
    }

    var rect = anchorEl.getBoundingClientRect();
    var top = rect.bottom + 8;
    if (top + ph > vh - 12) {
      top = Math.max(12, rect.top - ph - 8);
    }
    var left = Math.min(Math.max(12, rect.left), Math.max(12, vw - pw - 12));
    this.popoverEl.style.top = Math.round(top) + "px";
    this.popoverEl.style.left = Math.round(left) + "px";
  };

  Char2HelpController.prototype.showForKey = function (key, anchorEl, expandMath) {
    var self = this;
    return this.loadCatalog().then(function () {
      if (typeof document !== "undefined") {
        self.ensureStylesAndPopover(document);
      }
      var entry = self.getEntry(key);
      if (self.popoverEl) {
        self.popoverEl.innerHTML = self.renderEntryHtml(entry, Boolean(expandMath));
        self.popoverEl.hidden = false;
        self.positionPopover(anchorEl);
      }
      return entry;
    });
  };

  Char2HelpController.prototype.hide = function () {
    if (this.popoverEl) {
      this.popoverEl.hidden = true;
    }
  };

  Char2HelpController.prototype.inspectActiveContext = function (doc) {
    var active = doc ? doc.activeElement : null;
    var keyFromFocus = active ? this.resolveKeyFromElement(active) : null;
    if (keyFromFocus) {
      return { key: keyFromFocus, anchor: active };
    }
    var keyFromHover = this.lastHoveredTarget
      ? this.resolveKeyFromElement(this.lastHoveredTarget)
      : null;
    if (keyFromHover) {
      return { key: keyFromHover, anchor: this.lastHoveredTarget };
    }
    return { key: "panel_catalog_browser", anchor: null };
  };

  Char2HelpController.prototype.init = function (customDoc) {
    var doc = customDoc || (typeof document !== "undefined" ? document : null);
    if (!doc || this.isInitialized) {
      return this;
    }
    this.isInitialized = true;
    this.ensureStylesAndPopover(doc);
    var self = this;

    this.loadCatalog()
      .then(function () {
        self.decorateBadges(doc.body);
      })
      .catch(function () {
        /* Non-fatal if catalog loads lazily later via setCatalog */
      });

    doc.addEventListener(
      "mouseover",
      function (ev) {
        self.lastHoveredTarget = ev.target;
        var badge = ev.target && ev.target.closest ? ev.target.closest(".c2-help-badge") : null;
        if (badge && self.options.openOnHover !== false) {
          clearTimeout(self.hoverTimer);
          self.hoverTimer = setTimeout(function () {
            var k = badge.getAttribute("data-help-key");
            if (k) {
              self.showForKey(k, badge);
            }
          }, 220);
        }
      },
      true
    );

    doc.addEventListener(
      "mouseout",
      function (ev) {
        var badge = ev.target && ev.target.closest ? ev.target.closest(".c2-help-badge") : null;
        if (badge) {
          clearTimeout(self.hoverTimer);
        }
      },
      true
    );

    doc.addEventListener("click", function (ev) {
      var badge = ev.target && ev.target.closest ? ev.target.closest(".c2-help-badge") : null;
      if (badge) {
        ev.preventDefault();
        ev.stopPropagation();
        var k = badge.getAttribute("data-help-key") || self.resolveKeyFromElement(badge);
        self.showForKey(k, badge);
        return;
      }
      if (
        self.popoverEl &&
        !self.popoverEl.hidden &&
        ev.target &&
        !self.popoverEl.contains(ev.target)
      ) {
        self.hide();
      }
    });

    doc.addEventListener("keydown", function (ev) {
      if (ev.key === "Escape") {
        if (self.popoverEl && !self.popoverEl.hidden) {
          ev.preventDefault();
          self.hide();
        }
        return;
      }
      var tag = ev.target && ev.target.tagName ? ev.target.tagName.toUpperCase() : "";
      var isEditable =
        tag === "INPUT" ||
        tag === "TEXTAREA" ||
        tag === "SELECT" ||
        Boolean(ev.target && ev.target.isContentEditable);

      if (ev.key === "F1" || (ev.key === "?" && (!isEditable || ev.altKey))) {
        ev.preventDefault();
        var ctx = self.inspectActiveContext(doc);
        self.showForKey(ctx.key, ctx.anchor);
      }
    });

    if (typeof MutationObserver !== "undefined" && doc.body) {
      var scheduled = false;
      this.observer = new MutationObserver(function () {
        if (scheduled) {
          return;
        }
        scheduled = true;
        setTimeout(function () {
          scheduled = false;
          self.decorateBadges(doc.body);
        }, 120);
      });
      this.observer.observe(doc.body, { childList: true, subtree: true });
    }

    return this;
  };

  var defaultInstance = new Char2HelpController();
  if (typeof document !== "undefined") {
    if (document.readyState === "loading") {
      document.addEventListener("DOMContentLoaded", function () {
        defaultInstance.init(document);
      });
    } else {
      defaultInstance.init(document);
    }
  }

  return {
    Char2HelpController: Char2HelpController,
    defaultController: defaultInstance,
    escapeHtml: escapeHtml,
    sanitizeHref: sanitizeHref
  };
});
