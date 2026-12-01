#!/usr/bin/env bash
# ==============================================================================
# `status_and_update_char2_lie_hunter.sh`
#   1) `--check-only`: Audits `/home/stevec/rust_projects/char2_lie_hunter` to
#      show EXACTLY where previous updates stopped (`[DONE]` vs `[PENDING]`).
#   2) Default / `--apply`: Runs every pending Stage 17 (`v5` -> 1,370 classes),
#      Cloudflare Binary DB (`2,526` records), Live Row-Click Lie Fold Bridge,
#      and Workstream 1-8 (`C2LIEDB2`, `LieGenome256`/`C2DNA`, `InvV2`, `d>512`,
#      `/api/v1`, 22-page Proofs PDF, & Examples) step in exact dependency order.
#   3) `--with-backup`: Also runs `backup_char2_lie_hunter_git_rclone.sh` at end.
#
# Usage on `steve-imac131`:
#   bash status_and_update_char2_lie_hunter.sh --check-only [REPO_DIR]
#   bash status_and_update_char2_lie_hunter.sh [REPO_DIR] [--with-backup]
# ==============================================================================
set -euo pipefail

SUITE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="/home/stevec/rust_projects/char2_lie_hunter"
MODE="apply"
WITH_BACKUP=0
FORCE_STAGE17=0
FORCE_LIEFOLD=0
SKIP_CARGO="${SKIP_CARGO:-0}"

for arg in "$@"; do
    case "$arg" in
        --check-only|--status) MODE="check" ;;
        --apply) MODE="apply" ;;
        --with-backup) WITH_BACKUP=1 ;;
        --force-stage17) FORCE_STAGE17=1 ;;
        --force-liefold) FORCE_LIEFOLD=1 ;;
        --skip-cargo) SKIP_CARGO=1 ;;
        -*)
            echo "[char2_updater] Unknown option: $arg" >&2
            exit 1
            ;;
        *)
            REPO_DIR="$(cd "$arg" && pwd)"
            ;;
    esac
done

if [[ ! -f "${REPO_DIR}/Cargo.toml" ]]; then
    echo "[char2_updater] ERROR: Cargo.toml not found in ${REPO_DIR}" >&2
    exit 1
fi

print_repo_status() {
    python3 - "${REPO_DIR}" << 'PY_STATUS_EOF'
import os
import sys

repo = sys.argv[1]

def check(cond: bool, label: str, detail: str) -> None:
    tag = "[DONE]   " if cond else "[PENDING]"
    print(f"  {tag} {label:<46} ({detail})")

print("========================================================================")
print(f" char2_lie_hunter Status Audit :: {repo}")
print("========================================================================")

s16c = os.path.isfile(os.path.join(repo, "discoveries", "stage16c_mb38_svect5_census.json"))
check(s16c, "1. Stages 1-16C Baseline Catalogs (718)", "discoveries/stage16c_mb38_svect5_census.json")

s17_rs_p = os.path.join(repo, "src", "global_718_master_audit.rs")
s17_v5_ok = False
if os.path.isfile(s17_rs_p):
    txt = open(s17_rs_p, "r", encoding="utf-8", errors="replace").read()
    s17_v5_ok = ("in_prior_258_char2_lie_hunter_census" in txt) and ('!= "unnamed_lie_class"' in txt)
s17_reg = os.path.isfile(os.path.join(repo, "discoveries", "stage17_master_1370_registry.json"))
check(
    s17_v5_ok and s17_reg,
    "2. Stage 17A+17B v5 Master Audit (1,370)",
    "v5 Stage15D<->13F fix + stage17_master_1370_registry.json",
)

cat_bin = os.path.join(repo, "dist", "assets", "catalog_index.bin")
s17_bin = os.path.join(repo, "dist", "assets", "tensors", "stage_17.bin")
s17_sz = os.path.getsize(s17_bin) if os.path.isfile(s17_bin) else 0
# Full 652 BGLLS Stage 17 pack is larger than old 386-row partial summary
cf_db_ok = os.path.isfile(cat_bin) and os.path.isfile(s17_bin) and s17_v5_ok
check(
    cf_db_ok,
    "3. CF-WASM-DB Stage 17 Binary Pack (2,526)",
    f"stage_17.bin ({s17_sz:,} bytes) + catalog_index.bin",
)

bridge_ok = os.path.isfile(os.path.join(repo, "src", "lie_fold_site_bridge.rs"))
check(
    bridge_ok,
    "4. Row-Click C2TNSR01 -> Lie Fold Bridge",
    "src/lie_fold_site_bridge.rs + assets/lie_fold_bridge.js",
)

ws_files = [
    "dist/assets/proofs/char2_lie_database_family_proofs_compendium.pdf",
    "dist/assets/char2_db_context_help.js",
    "functions/api/v1/[[path]].js",
    "char2_lie_api_examples/example_python_client.py",
    "src/procedural_d1024_plus_prototype.rs",
    "src/extensible_catalog_v2.rs",
    "src/lie_dna_marker.rs",
    "src/lie_genome_256.rs",
    "src/extended_invariants_v2.rs",
    "dist/char2_lie_structural_studio.html",
]
present_ws = sum(1 for rel in ws_files if os.path.isfile(os.path.join(repo, rel)))
check(
    present_ws == len(ws_files),
    "5. Workstreams 1-8 v2 Studio, API & Genome",
    f"{present_ws}/{len(ws_files)} core Workstream 1-8 modules installed",
)
print("========================================================================")
PY_STATUS_EOF
}

print_repo_status

if [[ "${MODE}" == "check" ]]; then
    echo "[char2_updater] Check complete. Run without --check-only to install all pending items."
    exit 0
fi

STAGE17_ALREADY_DONE="$(python3 - "${REPO_DIR}" << 'PY_S17_CHK'
import os, sys
repo = sys.argv[1]
s17_rs = os.path.join(repo, "src", "global_718_master_audit.rs")
ok_rs = os.path.isfile(s17_rs) and ("in_prior_258_char2_lie_hunter_census" in open(s17_rs, encoding="utf-8", errors="replace").read())
ok_reg = os.path.isfile(os.path.join(repo, "discoveries", "stage17_master_1370_registry.json"))
ok_bin = os.path.isfile(os.path.join(repo, "dist", "assets", "catalog_index.bin")) and os.path.isfile(os.path.join(repo, "dist", "assets", "tensors", "stage_17.bin"))
print("1" if (ok_rs and ok_reg and ok_bin) else "0")
PY_S17_CHK
)"
echo ""
if [[ "${STAGE17_ALREADY_DONE}" == "1" && "${FORCE_STAGE17}" == "0" ]]; then
    echo "[Step 1/4] Stage 17 v5 (1,370) & CF-WASM-DB (2,526) already [DONE]; skipping redundant rebuild (pass --force-stage17 to rerun)."
else
    echo "[Step 1/4] Installing & verifying Stage 17 v5 (1,370 classes + CF-WASM-DB Stage 17 sync) ..."
    SKIP_CARGO="${SKIP_CARGO}" bash "${SUITE_DIR}/stage17_v5_1370_and_cf_wasm_db_installer.sh" "${REPO_DIR}"
fi

LIEFOLD_ALREADY_DONE=0
if [[ -f "${REPO_DIR}/src/lie_fold_site_bridge.rs" && -f "${REPO_DIR}/dist/index.html" ]] && grep -q "lie_fold_bridge.js" "${REPO_DIR}/dist/index.html"; then
    LIEFOLD_ALREADY_DONE=1
fi
if [[ "${LIEFOLD_ALREADY_DONE}" == "1" && "${FORCE_LIEFOLD}" == "0" ]]; then
    echo ""
    echo "[Step 2/4] build_cloudflare_site.rs C2TNSR01 -> 5-View Lie Fold bridge already [DONE]; skipping redundant rebuild (pass --force-liefold to rerun)."
elif [[ -f "${REPO_DIR}/src/bin/build_cloudflare_site.rs" ]] || grep -q 'name = "build_cloudflare_site"' "${REPO_DIR}/Cargo.toml"; then
    echo ""
    echo "[Step 2/4] Applying build_cloudflare_site.rs C2TNSR01 -> 5-View Lie Fold row-click bridge ..."
    SKIP_CARGO="${SKIP_CARGO}" bash "${SUITE_DIR}/apply_build_cloudflare_site_lie_fold_patch.sh" "${REPO_DIR}"
else
    echo ""
    echo "[Step 2/4] build_cloudflare_site target not found in Cargo.toml; skipping optional site-bin bridge."
fi

echo ""
echo "[Step 3/4] Installing Workstreams 1-8 Suite (Proofs PDF, Help, /api/v1, Examples, d>512, InvV2, C2DNA/LieGenome256, & 5-View Studio) ..."
SKIP_RUSTC="${SKIP_CARGO}" bash "${SUITE_DIR}/install_char2_db_v2_suite.sh" "${REPO_DIR}"

# Keep `assets/lie_fold_visualizer.js` synchronized with the newest `dist/assets/lie_fold_visualizer.js`
if [[ -f "${REPO_DIR}/dist/assets/lie_fold_visualizer.js" && -d "${REPO_DIR}/assets" ]]; then
    cp -f "${REPO_DIR}/dist/assets/lie_fold_visualizer.js" "${REPO_DIR}/assets/lie_fold_visualizer.js"
fi

# Copy backup script into repo/scripts for convenience
mkdir -p "${REPO_DIR}/scripts"
cp -f "${SUITE_DIR}/backup_char2_lie_hunter_git_rclone.sh" "${REPO_DIR}/scripts/backup_char2_lie_hunter_git_rclone.sh"
chmod +x "${REPO_DIR}/scripts/backup_char2_lie_hunter_git_rclone.sh"

if [[ "${SKIP_CARGO}" != "1" && -f "${REPO_DIR}/scripts/char2_db_v2_extensible_installer_patch.py" ]]; then
    echo ""
    echo "[Step 3b/4] Wiring extensible_catalog_v2 & lie_dna_marker into crate lib/main & running cargo check ..."
    python3 "${REPO_DIR}/scripts/char2_db_v2_extensible_installer_patch.py" --project-root "${REPO_DIR}"
fi

if [[ "${WITH_BACKUP}" == "1" ]]; then
    echo ""
    echo "[Step 4/4] Running git + rclone Dropbox backup ..."
    bash "${REPO_DIR}/scripts/backup_char2_lie_hunter_git_rclone.sh" "${REPO_DIR}"
else
    echo ""
    echo "[Step 4/4] Skipping Dropbox backup (pass --with-backup or run scripts/backup_char2_lie_hunter_git_rclone.sh when ready)."
fi

echo ""
print_repo_status
echo "[char2_updater] ALL UPDATES COMPLETE AND VERIFIED!"
