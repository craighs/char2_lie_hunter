#!/usr/bin/env bash
# ==============================================================================
# Master Suite Installer: `char2_lie_hunter` v2 Web Studio, API, DNA & d>512
#   Covers Workstreams 1 through 8 on `/home/stevec/rust_projects/char2_lie_hunter`
#
# Usage:
#   bash install_char2_db_v2_suite.sh [REPO_DIR] [--run-rustc-checks]
#   SKIP_RUSTC=1 bash install_char2_db_v2_suite.sh /path/to/char2_lie_hunter
# ==============================================================================
set -euo pipefail

SUITE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
OVERLAY_DIR="${SUITE_DIR}/repo_overlay"

REPO_DIR="/home/stevec/rust_projects/char2_lie_hunter"
RUN_RUSTC=1
if [[ "${SKIP_RUSTC:-0}" == "1" ]]; then
    RUN_RUSTC=0
fi

for arg in "$@"; do
    case "$arg" in
        --skip-rustc) RUN_RUSTC=0 ;;
        --run-rustc-checks) RUN_RUSTC=1 ;;
        -*)
            echo "[char2_db_v2_suite] Unknown flag: $arg" >&2
            exit 1
            ;;
        *)
            REPO_DIR="$(cd "$arg" && pwd)"
            ;;
    esac
done

if [[ ! -f "${REPO_DIR}/Cargo.toml" ]]; then
    echo "[char2_db_v2_suite] ERROR: Cargo.toml not found in ${REPO_DIR}" >&2
    exit 1
fi

echo "[char2_db_v2_suite] Verifying SHA-256 integrity of all suite artifacts ..."
(cd "${SUITE_DIR}" && sha256sum -c SHA256SUMS.txt >/dev/null)
echo "[char2_db_v2_suite] SHA-256 check PASSED."

python3 - "${OVERLAY_DIR}" "${REPO_DIR}" << 'PY_INSTALL_EOF'
import hashlib
import os
import shutil
import sys

overlay_dir = sys.argv[1]
repo_dir = sys.argv[2]
cf_limit = 25 * 1024 * 1024

installed = 0
for root, _, files in os.walk(overlay_dir):
    for fname in sorted(files):
        src = os.path.join(root, fname)
        rel = os.path.relpath(src, overlay_dir)
        dst = os.path.join(repo_dir, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if os.path.isfile(dst):
            bak = dst + ".bak_ws18"
            shutil.copy2(dst, bak)
        tmp = dst + ".tmp_ws18"
        with open(src, "rb") as rf:
            data = rf.read()
        with open(tmp, "wb") as wf:
            wf.write(data)
            wf.flush()
            os.fsync(wf.fileno())
        os.replace(tmp, dst)
        if dst.endswith((".sh", ".py")):
            os.chmod(dst, 0o755)
        installed += 1

# Wire `dist/index.html` with a top Studio Nav Bar (5-View Lie Fold Graphics + Proofs PDF + `?` Invariant Help) if present
index_html_p = os.path.join(repo_dir, "dist", "index.html")
if os.path.isfile(index_html_p):
    idx_txt = open(index_html_p, "r", encoding="utf-8", errors="replace").read()
    if "char2-v2-studio-Banner" not in idx_txt and "</body>" in idx_txt:
        shutil.copy2(index_html_p, index_html_p + ".bak_ws18")
        banner_snippet = (
            '\n<!-- char2-v2-studio-Banner -->\n'
            '<div id="char2-v2-studio-bar" style="position:sticky;top:0;z-index:9999;display:flex;align-items:center;'
            'justify-content:space-between;gap:12px;padding:8px 16px;background:#0b1120;border-bottom:1px solid #1e293b;'
            'font-family:system-ui,-apple-system,sans-serif;font-size:13px;color:#e2e8f0;">'
            '<div style="display:flex;align-items:center;gap:10px;font-weight:600;">'
            '<span style="color:#38bdf8;">Char-2 Lie Studio v2</span>'
            '<span style="color:#94a3b8;font-weight:400;">2,526 Records | 1,370 Simple Classes (d &lt;= 512)</span>'
            '</div>'
            '<div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap;">'
            '<a href="./lie_fold_studio.html" style="padding:5px 11px;border-radius:6px;background:#0284c7;color:#fff;'
            'text-decoration:none;font-weight:600;">Open 5-View Lie Fold Graphics &amp; C2DNA</a>'
            '<a href="./assets/proofs/char2_lie_database_family_proofs_compendium.pdf" target="_blank" '
            'style="padding:5px 11px;border-radius:6px;background:#1e293b;border:1px solid #334155;color:#e2e8f0;'
            'text-decoration:none;">M01-M12 Proofs PDF</a>'
            '<button type="button" onclick="if(window.Char2Help){window.Char2Help.showForKey(\'c2dna\',this,false);}" '
            'style="padding:5px 11px;border-radius:6px;background:#1e293b;border:1px solid #334155;color:#fbbf24;'
            'cursor:pointer;font-weight:600;">[?] Invariant Help (? / F1)</button>'
            '</div></div>\n'
            '<script src="./assets/char2_db_context_help.js" defer></script>\n'
        )
        if "<body" in idx_txt:
            b_open = idx_txt.find("<body")
            b_gt = idx_txt.find(">", b_open)
            if b_gt != -1:
                idx_txt = idx_txt[: b_gt + 1] + banner_snippet + idx_txt[b_gt + 1 :]
        tmp_idx = index_html_p + ".tmp_ws18"
        with open(tmp_idx, "wb") as wf:
            wf.write(idx_txt.encode("utf-8"))
            wf.flush()
            os.fsync(wf.fileno())
        os.replace(tmp_idx, index_html_p)
        print("[char2_db_v2_suite] Wired 5-View Lie Fold Graphics + Invariant Help bar into dist/index.html")

# Refresh dist/SHA256SUMS.txt if dist/ exists
dist_dir = os.path.join(repo_dir, "dist")
if os.path.isdir(dist_dir):
    rows = []
    max_sz = 0
    max_rel = ""
    for root, _, files in os.walk(dist_dir):
        for fname in sorted(files):
            if fname == "SHA256SUMS.txt" or fname.endswith((".tmp_ws18", ".bak_ws18")):
                continue
            fp = os.path.join(root, fname)
            rel = os.path.relpath(fp, dist_dir)
            sz = os.path.getsize(fp)
            if sz > cf_limit:
                raise RuntimeError(f"Cloudflare Pages 25 MiB limit exceeded: dist/{rel} ({sz} B)")
            if sz > max_sz:
                max_sz = sz
                max_rel = rel
            h = hashlib.sha256()
            with open(fp, "rb") as f:
                while True:
                    blk = f.read(65536)
                    if not blk:
                        break
                    h.update(blk)
            rows.append(f"{h.hexdigest()}  {rel}")
    rows.sort(key=lambda r: r.split("  ")[1])
    sum_p = os.path.join(dist_dir, "SHA256SUMS.txt")
    tmp_p = sum_p + ".tmp_ws18"
    payload = ("\n".join(rows) + "\n").encode("ascii")
    with open(tmp_p, "wb") as wf:
        wf.write(payload)
        wf.flush()
        os.fsync(wf.fileno())
    os.replace(tmp_p, sum_p)
    mib_100 = (max_sz * 100) // (1024 * 1024)
    print(f"[char2_db_v2_suite] Installed {installed} Workstream 1-8 files into {repo_dir}")
    print(f"[char2_db_v2_suite] Updated dist/SHA256SUMS.txt ({len(rows)} files; max={max_rel} {mib_100 // 100}.{mib_100 % 100:02d} MiB <= 25.00 MiB)")
PY_INSTALL_EOF

if [[ "${RUN_RUSTC}" == "1" ]] && command -v rustc >/dev/null 2>&1; then
    echo "[char2_db_v2_suite] Compiling & running standalone Rust test suites (WS4, WS5, WS6, WS7) ..."
    TMP_BIN_DIR="$(mktemp -d)"
    trap 'rm -rf "${TMP_BIN_DIR}"' EXIT
    rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/lie_genome_256.rs" -o "${TMP_BIN_DIR}/test_genome256"
    "${TMP_BIN_DIR}/test_genome256"
    rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/lie_dna_marker.rs" -o "${TMP_BIN_DIR}/test_dna"
    "${TMP_BIN_DIR}/test_dna"
    rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/extensible_catalog_v2.rs" -o "${TMP_BIN_DIR}/test_ext_v2"
    "${TMP_BIN_DIR}/test_ext_v2"
    rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/procedural_d1024_plus_prototype.rs" -o "${TMP_BIN_DIR}/test_d1024"
    "${TMP_BIN_DIR}/test_d1024"
    rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/extended_invariants_v2.rs" -o "${TMP_BIN_DIR}/test_inv_v2"
    "${TMP_BIN_DIR}/test_inv_v2"
    rustc --edition 2021 -O "${REPO_DIR}/char2_lie_api_examples/example_rust_client.rs" -o "${TMP_BIN_DIR}/example_rust_client"
    "${TMP_BIN_DIR}/example_rust_client" --self-test
    echo "[char2_db_v2_suite] All 5 standalone Rust targets compiled & passed unit tests!"
fi

if [[ -f "${REPO_DIR}/dist/assets/catalog_index.bin" ]]; then
    echo "[char2_db_v2_suite] Building static Mode-B API manifest (/api/v1/index.json & /api/v1/proofs/*.json) ..."
    python3 "${REPO_DIR}/scripts/build_static_api_v1.py" --dist-dir "${REPO_DIR}/dist"
    python3 - "${REPO_DIR}" << 'PY_RESUM_EOF'
import hashlib, os, sys
dist_dir = os.path.join(sys.argv[1], "dist")
cf_limit = 25 * 1024 * 1024
rows = []
for root, _, files in os.walk(dist_dir):
    for fname in sorted(files):
        if fname == "SHA256SUMS.txt" or fname.endswith((".tmp_ws18", ".bak_ws18")):
            continue
        fp = os.path.join(root, fname)
        rel = os.path.relpath(fp, dist_dir)
        sz = os.path.getsize(fp)
        if sz > cf_limit:
            raise RuntimeError(f"Cloudflare Pages 25 MiB limit exceeded: dist/{rel}")
        h = hashlib.sha256(open(fp, "rb").read()).hexdigest()
        rows.append(f"{h}  {rel}")
rows.sort(key=lambda r: r.split("  ")[1])
sum_p = os.path.join(dist_dir, "SHA256SUMS.txt")
tmp_p = sum_p + ".tmp_ws18"
with open(tmp_p, "wb") as wf:
    wf.write(("\n".join(rows) + "\n").encode("ascii"))
    wf.flush()
    os.fsync(wf.fileno())
os.replace(tmp_p, sum_p)
print(f"[char2_db_v2_suite] Finalized dist/SHA256SUMS.txt ({len(rows)} files including /api/v1/*)")
PY_RESUM_EOF
fi

echo "[char2_db_v2_suite] DONE. Key entrypoints:"
echo "  - Stage 17 (1,370) + CF-DB Sync : bash stage17_v5_1370_and_cf_wasm_db_installer.sh ${REPO_DIR}"
echo "  - 5-View Lie Fold Visualizer    : open ${REPO_DIR}/dist/char2_lie_structural_studio.html"
echo "  - 22-Page Family Proofs PDF     : ${REPO_DIR}/dist/assets/proofs/char2_lie_database_family_proofs_compendium.pdf"
echo "  - Drop-In C2LIEDB2 Wiring       : python3 ${REPO_DIR}/scripts/char2_db_v2_extensible_installer_patch.py --project-root ${REPO_DIR}"
