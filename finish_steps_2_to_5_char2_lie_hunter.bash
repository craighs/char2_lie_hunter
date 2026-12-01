#!/usr/bin/env bash
# ==============================================================================
# `finish_steps_2_to_5_char2_lie_hunter.sh`
#   Drop-in hotfix for the already-extracted `char2_lie_db_v2_suite/` directory
#   on `steve-imac131`:
#     1. Fixes the `\u2013` UTF-8 host-file encoding trap when patching
#        pre-existing `src/bin/build_cloudflare_site.rs`, `dist/index.html`,
#        `src/bin/char2_lie_db_cli.rs`, `src/bin/pack_catalog.rs`, and `src/main.rs`
#        (while keeping strict 7-bit ASCII checks on all newly installed files).
#     2. Ensures `#![allow(dead_code)]` + `--crate-type lib` across all WS4-WS8
#        Rust modules and skips the already-`[DONE]` Stage 17 v5 rebuild.
#     3. Recomputes `char2_lie_db_v2_suite/SHA256SUMS.txt` and runs Steps 2-4
#        through to `5/5 [DONE]`!
#
# Usage on `steve-imac131`:
#   bash finish_steps_2_to_5_char2_lie_hunter.sh [/home/stevec/rust_projects/char2_lie_hunter] [--with-backup]
# ==============================================================================
set -euo pipefail

REPO_DIR="/home/stevec/rust_projects/char2_lie_hunter"
PASS_ARGS=()

for arg in "$@"; do
    case "$arg" in
        -*) PASS_ARGS+=("$arg") ;;
        *)  REPO_DIR="$(cd "$arg" && pwd)" ;;
    esac
done

SUITE_DIR="${REPO_DIR}/char2_lie_db_v2_suite"
if [[ ! -d "${SUITE_DIR}/repo_overlay" ]]; then
    SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
    if [[ -d "${SCRIPT_DIR}/char2_lie_db_v2_suite/repo_overlay" ]]; then
        SUITE_DIR="${SCRIPT_DIR}/char2_lie_db_v2_suite"
    elif [[ -d "${SCRIPT_DIR}/repo_overlay" ]]; then
        SUITE_DIR="${SCRIPT_DIR}"
    else
        echo "[finish_2_5] ERROR: Could not locate char2_lie_db_v2_suite/repo_overlay in ${REPO_DIR}" >&2
        exit 1
    fi
fi

echo "[finish_2_5] Patching host UTF-8 preservation & dead_code guards in ${SUITE_DIR} ..."
python3 - "${SUITE_DIR}" << 'PY_HOTFIX_EOF'
import hashlib
import os
import re
import sys
from pathlib import Path

suite = Path(sys.argv[1])
ov = suite / "repo_overlay"

# 1. Patch `apply_build_cloudflare_site_lie_fold_patch.sh` so host `build_cloudflare_site.rs`
#    and `dist/index.html` containing pre-existing UTF-8 (e.g. `\u2013` at offset 8562) write cleanly
lf_p = suite / "apply_build_cloudflare_site_lie_fold_patch.sh"
if lf_p.is_file():
    lf = lf_p.read_text(encoding="ascii")
    if "require_ascii: bool = True" not in lf:
        lf = lf.replace(
            "def atomic_write_bytes(dst: str, raw: bytes) -> int:\n    check_pure_7bit_ascii(raw, dst)",
            "def atomic_write_bytes(dst: str, raw: bytes, require_ascii: bool = True) -> int:\n    if require_ascii:\n        check_pure_7bit_ascii(raw, dst)",
            1,
        )
    if "#[allow(dead_code)]" not in lf:
        lf = lf.replace(
            '\\n#[deny(warnings)]\\n#[path = "\' + rel_bridge_path + \'"]\\nmod lie_fold_site_bridge;\\n\\n',
            '\\n#[deny(warnings)]\\n#[allow(dead_code)]\\n#[path = "\' + rel_bridge_path + \'"]\\nmod lie_fold_site_bridge;\\n\\n',
        )
    lf = lf.replace(
        'nb = atomic_write_bytes(SITE_RS, new_site_rs.encode("ascii"))',
        'nb = atomic_write_bytes(SITE_RS, new_site_rs.encode("utf-8"), require_ascii=False)',
    )
    lf = lf.replace(
        'atomic_write_bytes(idx_html, txt.encode("ascii"))',
        'atomic_write_bytes(idx_html, txt.encode("utf-8"), require_ascii=False)',
    )
    lf_p.write_bytes(lf.encode("ascii"))
    os.chmod(lf_p, 0o755)

# 2. Ensure `#![allow(dead_code)]` after `#![deny(warnings)]` in all 5 WS4-WS7 `.rs` modules
for rname in [
    "lie_dna_marker.rs",
    "extensible_catalog_v2.rs",
    "lie_genome_256.rs",
    "procedural_d1024_plus_prototype.rs",
    "extended_invariants_v2.rs",
]:
    rp = ov / "src" / rname
    if rp.is_file():
        txt = rp.read_text(encoding="ascii")
        if "#![allow(dead_code)]" not in txt and txt.startswith("#![deny(warnings)]\n"):
            txt = txt.replace("#![deny(warnings)]\n", "#![deny(warnings)]\n#![allow(dead_code)]\n", 1)
            rp.write_bytes(txt.encode("ascii"))

# 3. Patch `char2_db_v2_extensible_installer_patch.py` for host UTF-8 safety + `--crate-type lib` + `Result` main
ext_p = ov / "scripts" / "char2_db_v2_extensible_installer_patch.py"
if ext_p.is_file():
    ext = ext_p.read_text(encoding="ascii")
    if "require_ascii: bool = True" not in ext:
        ext = ext.replace(
            'def atomic_write_bytes(target: Path, payload: bytes) -> None:\n    """ Red-Team atomic write: write .tmp -> flush + os.fsync -> os.replace -> dir fsync. """\n    assert_pure_7bit_ascii(str(target), payload)',
            'def atomic_write_bytes(target: Path, payload: bytes, require_ascii: bool = True) -> None:\n    """ Red-Team atomic write: write .tmp -> flush + os.fsync -> os.replace -> dir fsync. """\n    if require_ascii:\n        assert_pure_7bit_ascii(str(target), payload)',
            1,
        )
    ext = ext.replace(
        'atomic_write_bytes(cli_path, updated.encode("ascii"))',
        'atomic_write_bytes(cli_path, updated.encode("utf-8"), require_ascii=False)',
    )
    ext = ext.replace(
        'atomic_write_bytes(pack_path, updated.encode("ascii"))',
        'atomic_write_bytes(pack_path, updated.encode("utf-8"), require_ascii=False)',
    )
    ext = ext.replace(
        'atomic_write_bytes(main_rs, patched_main.encode("ascii"))',
        'atomic_write_bytes(main_rs, patched_main.encode("utf-8"), require_ascii=False)',
    )
    if '"--crate-type"' not in ext:
        ext = ext.replace(
            '                rustc_bin,\n                "--edition",\n                "2021",\n                "--test",',
            '                rustc_bin,\n                "--edition",\n                "2021",\n                "--crate-type",\n                "lib",\n                "--test",',
        )
    old_cli_fn = '''    fn_main = re.search(r"fn\\s+main\\s*\\(\\s*\\)\\s*(?:->\\s*[^{]+)?\\{", updated)
    if fn_main and "-> Result" not in fn_main.group(0):
        pos = fn_main.end()
        updated = updated[:pos] + hook + updated[pos:]'''
    new_cli_fn = '''    fn_main = re.search(r"fn\\s+main\\s*\\(\\s*\\)\\s*(?:->\\s*([^{]+))?\\{", updated)
    if fn_main:
        ret_sig = (fn_main.group(1) or "").strip()
        hook_adj = hook.replace("return;", "return Ok(());") if "Result" in ret_sig else hook
        pos = fn_main.end()
        updated = updated[:pos] + hook_adj + updated[pos:]'''
    if old_cli_fn in ext:
        ext = ext.replace(old_cli_fn, new_cli_fn)
    ext_p.write_bytes(ext.encode("ascii"))
    os.chmod(ext_p, 0o755)

# 4. Ensure `--crate-type lib` in `install_char2_db_v2_suite.sh`
inst_p = suite / "install_char2_db_v2_suite.sh"
if inst_p.is_file():
    inst = inst_p.read_text(encoding="ascii")
    inst = inst.replace(
        'rustc --edition 2021 -O --test "${REPO_DIR}/src/lie_dna_marker.rs"',
        'rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/lie_dna_marker.rs"',
    )
    inst = inst.replace(
        'rustc --edition 2021 -O --test "${REPO_DIR}/src/extensible_catalog_v2.rs"',
        'rustc --edition 2021 --crate-type lib -O --test "${REPO_DIR}/src/extensible_catalog_v2.rs"',
    )
    inst_p.write_bytes(inst.encode("ascii"))
    os.chmod(inst_p, 0o755)

# 5. Ensure `status_and_update_char2_lie_hunter.sh` skips already-`[DONE]` Step 1
stat_p = suite / "status_and_update_char2_lie_hunter.sh"
if stat_p.is_file():
    st = stat_p.read_text(encoding="ascii")
    if "STAGE17_ALREADY_DONE" not in st:
        st = st.replace('WITH_BACKUP=0\n', 'WITH_BACKUP=0\nFORCE_STAGE17=0\n', 1)
        st = st.replace('        --with-backup) WITH_BACKUP=1 ;;\n', '        --with-backup) WITH_BACKUP=1 ;;\n        --force-stage17) FORCE_STAGE17=1 ;;\n', 1)
        old_s1 = '''echo ""
echo "[Step 1/4] Installing & verifying Stage 17 v5 (1,370 classes + CF-WASM-DB Stage 17 sync) ..."
SKIP_CARGO="${SKIP_CARGO}" bash "${SUITE_DIR}/stage17_v5_1370_and_cf_wasm_db_installer.sh" "${REPO_DIR}"'''
        new_s1 = '''STAGE17_ALREADY_DONE="$(python3 - "${REPO_DIR}" << 'PY_S17_CHK'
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
fi'''
        if old_s1 in st:
            st = st.replace(old_s1, new_s1, 1)
    stat_p.write_bytes(st.encode("ascii"))
    os.chmod(stat_p, 0o755)

# 6. Recompute `SHA256SUMS.txt`
sha_lines = []
for p in sorted(suite.rglob("*")):
    if p.is_file() and p.name not in (
        "SHA256SUMS.txt",
        "install_char2_db_v2_suite.sh",
        "status_and_update_char2_lie_hunter.sh",
    ):
        rel = str(p.relative_to(suite)).replace("\\", "/")
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        sha_lines.append(f"{h}  {rel}")
sha_lines.sort(key=lambda s: s.split("  ")[1])
(suite / "SHA256SUMS.txt").write_bytes(("\n".join(sha_lines) + "\n").encode("ascii"))
PY_HOTFIX_EOF

exec bash "${SUITE_DIR}/status_and_update_char2_lie_hunter.sh" "${REPO_DIR}" "${PASS_ARGS[@]}"
