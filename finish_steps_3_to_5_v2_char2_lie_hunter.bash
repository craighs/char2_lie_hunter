#!/usr/bin/env bash
# ==============================================================================
# `finish_steps_3_to_5_v2_char2_lie_hunter.sh`
#   In-place hotfix & completion runner for `/home/stevec/rust_projects/char2_lie_hunter`
#   (no re-unzip required):
#     1. Fixes `error[E0503]` closure mutable-borrow conflict on `rank` in
#        `src/lie_genome_256.rs` (`compute_2envelope_dim_small`), plus latent
#        `#![deny(warnings)]` `non_snake_case` identifiers (`col_bits_init`,
#        `is_multiple_of_pow2_of`), compound `Vec` XOR hygiene, and the sole
#        remaining mutable closure in `src/extended_invariants_v2.rs`.
#     2. Preserves all UTF-8 host safety, `#![allow(dead_code)]`, `--crate-type lib`,
#        and `Result` `main` guards across `char2_db_v2_extensible_installer_patch.py`.
#     3. Skips already-`[DONE]` Step 1/4 (Stage 17 v5) AND Step 2/4 (`build_cloudflare_site`
#        Lie Fold bridge, unless `--force-liefold` is passed) and runs Step 3/4 +
#        Step 3b/4 (`rustc --test` on all 6 standalone targets + `/api/v1` static
#        manifest + `cargo check --release --tests`) straight through to completion!
#
# Usage on `steve-imac131`:
#   bash finish_steps_3_to_5_char2_lie_hunter.sh [/home/stevec/rust_projects/char2_lie_hunter] [--with-backup]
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
        echo "[finish_3_5] ERROR: Could not locate char2_lie_db_v2_suite/repo_overlay in ${REPO_DIR}" >&2
        exit 1
    fi
fi

echo "[finish_3_5_v2] Patching SplitMix64 bit-0 QMC fix, E0503/lint guards & fast-forward in ${SUITE_DIR} ..."
python3 - "${SUITE_DIR}" "${REPO_DIR}" << 'PY_FIX35_EOF'
import hashlib
import os
import re
import sys
from pathlib import Path

suite = Path(sys.argv[1])
repo = Path(sys.argv[2])
ov = suite / "repo_overlay"


def fix_lie_genome_text(txt: str) -> str:
    old_block_re = re.compile(
        r"    let mut insert_op = \|op_rows: &\[u64\]\| \{\n"
        r"        let mut rvec: Vec<u64> = vec!\[0u64; nwords\];\n"
        r"        for \(a, &col_bits_[Ii]nit\) in op_rows\.iter\(\)\.enumerate\(\)\.take\(d\) \{\n"
        r"            let mut colmask = col_bits_[Ii]nit;\n"
        r"            while colmask != 0 \{\n"
        r"                let b = colmask\.trailing_zeros\(\) as usize;\n"
        r"                if b < d \{\n"
        r"                    let v = a \* d \+ b;\n"
        r"                    rvec\[v >> 6\] \^= 1u64 << \(v & 63\);\n"
        r"                \}\n"
        r"                colmask &= colmask - 1;\n"
        r"            \}\n"
        r"        \}\n"
        r"        for c in 0\.\.ncols \{\n"
        r"            if \(\(rvec\[c >> 6\] >> \(c & 63\)\) & 1\) != 0 \{\n"
        r"                if !pivots\[c\]\.is_empty\(\) \{\n"
        r"                    let sw = c >> 6;\n"
        r"                    for w in sw\.\.nwords \{\n"
        r"                        rvec\[w\] \^= pivots\[c\]\[w\];\n"
        r"                    \}\n"
        r"                \} else \{\n"
        r"                    pivots\[c\] = rvec;\n"
        r"                    rank \+= 1;\n"
        r"                    break;\n"
        r"                \}\n"
        r"            \}\n"
        r"        \}\n"
        r"    \};\n\n"
        r"    let mut base_ops: Vec<Vec<u64>> = Vec::with_capacity\(d\);\n"
        r"    for i in 0\.\.d \{\n"
        r"        let mut op: Vec<u64> = vec!\[0u64; d\];\n"
        r"        for j in 0\.\.d \{\n"
        r"            op\[j\] = mat\.bracket_slice\(i, j\)\[0\];\n"
        r"        \}\n"
        r"        insert_op\(&op\);\n"
        r"        base_ops\.push\(op\);\n"
        r"    \}\n"
        r"    let inn_dim = rank;\n"
        r"    let mut after_sq1 = rank;\n"
        r"    for pass in 1\.\.=4usize \{\n"
        r"        let prev = rank;\n"
        r"        for op0 in &base_ops \{\n"
        r"            let mut cur = op0\.clone\(\);\n"
        r"            for _ in 0\.\.pass \{\n"
        r"                cur = gf2_matmul_square\(&cur, &cur, d, 1\);\n"
        r"            \}\n"
        r"            insert_op\(&cur\);\n"
        r"        \}\n"
        r"        if pass == 1 \{\n"
        r"            after_sq1 = rank;\n"
        r"        \}\n"
        r"        if rank == prev \{\n"
        r"            break;\n"
        r"        \}\n"
        r"    \}"
    )

    new_block = """    fn insert_op_row(
        op_rows: &[u64],
        d: usize,
        ncols: usize,
        nwords: usize,
        pivots: &mut [Vec<u64>],
        rank: &mut usize,
    ) {
        let mut rvec: Vec<u64> = vec![0u64; nwords];
        for (a, &col_bits_init) in op_rows.iter().enumerate().take(d) {
            let mut colmask = col_bits_init;
            while colmask != 0 {
                let b = colmask.trailing_zeros() as usize;
                if b < d {
                    let v = a * d + b;
                    rvec[v >> 6] ^= 1u64 << (v & 63);
                }
                colmask &= colmask - 1;
            }
        }
        for c in 0..ncols {
            if ((rvec[c >> 6] >> (c & 63)) & 1) != 0 {
                if !pivots[c].is_empty() {
                    let sw = c >> 6;
                    for w in sw..nwords {
                        rvec[w] ^= pivots[c][w];
                    }
                } else {
                    pivots[c] = rvec;
                    *rank += 1;
                    break;
                }
            }
        }
    }

    let mut base_ops: Vec<Vec<u64>> = Vec::with_capacity(d);
    for i in 0..d {
        let mut op: Vec<u64> = vec![0u64; d];
        for j in 0..d {
            op[j] = mat.bracket_slice(i, j)[0];
        }
        insert_op_row(&op, d, ncols, nwords, &mut pivots, &mut rank);
        base_ops.push(op);
    }
    let inn_dim = rank;
    let mut after_sq1 = rank;
    for pass in 1..=4usize {
        let prev = rank;
        for op0 in &base_ops {
            let mut cur = op0.clone();
            for _ in 0..pass {
                cur = gf2_matmul_square(&cur, &cur, d, 1);
            }
            insert_op_row(&cur, d, ncols, nwords, &mut pivots, &mut rank);
        }
        if pass == 1 {
            after_sq1 = rank;
        }
        if rank == prev {
            break;
        }
    }"""

    if "fn insert_op_row(" not in txt:
        txt, cnt = old_block_re.subn(new_block, txt, count=1)
        if cnt != 1:
            raise RuntimeError(f"Expected 1 match of insert_op in lie_genome_256.rs, got {cnt}")
    txt = txt.replace("is_Multiple_of_pow2_of", "is_multiple_of_pow2_of")
    old_qmc = """                // Bijective xorshift64* + Fermat-APN x^3 mixing step modulo 2^d
                loop {
                    qmc_state ^= qmc_state >> 12;
                    qmc_state ^= qmc_state << 25;
                    qmc_state ^= qmc_state >> 27;
                    let z = qmc_state.wrapping_mul(0x2545_F491_4F6C_DD1D);
                    // Fermat-Gold cubic non-linear fold z ^ (z * z | 1)
                    let apn_fold = (z ^ z.wrapping_mul(z | 1)) & mask_d;
                    if apn_fold != 0 {
                        break apn_fold;
                    }
                }"""
    new_qmc = """                // Full-period SplitMix64 bijection modulo 2^d (preserves bit 0 & GL(d, F_2) uniformity!)
                loop {
                    qmc_state = qmc_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    let mut z = qmc_state;
                    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                    let x_cand = (z ^ (z >> 31)) & mask_d;
                    if x_cand != 0 {
                        break x_cand;
                    }
                }"""
    if old_qmc in txt:
        txt = txt.replace(old_qmc, new_qmc, 1)
    txt = txt.replace("            pinv[a] ^= pinv[b];", "            let pinv_b = pinv[b];\n            pinv[a] ^= pinv_b;")
    if "#![allow(dead_code)]" not in txt and txt.startswith("#![deny(warnings)]\n"):
        txt = txt.replace("#![deny(warnings)]\n", "#![deny(warnings)]\n#![allow(dead_code)]\n", 1)
    return txt


def fix_extended_inv_text(txt: str) -> str:
    old_cl = """    let mut inspect_vec = |x: &DynBitVec| {
        if x.is_zero() {
            return;
        }
        let cols = alg.ad_matrix_cols(x);
        let rk = rank_of_cols(&cols, d) as u16;
        ranks.push(rk);

        let mut cur = cols;
        for _ in 0..log2_ceil {
            cur = mul_op_cols(&cur, &cur, d);
        }
        if cur.iter().all(|c| c.is_zero()) {
            nil_count += 1;
        }
    };"""
    new_fn = """    fn inspect_engel_vec(
        alg: &Char2Structure,
        d: usize,
        log2_ceil: usize,
        x: &DynBitVec,
        ranks: &mut Vec<u16>,
        nil_count: &mut u64,
    ) {
        if x.is_zero() {
            return;
        }
        let cols = alg.ad_matrix_cols(x);
        let rk = rank_of_cols(&cols, d) as u16;
        ranks.push(rk);

        let mut cur = cols;
        for _ in 0..log2_ceil {
            cur = mul_op_cols(&cur, &cur, d);
        }
        if cur.iter().all(|c| c.is_zero()) {
            *nil_count += 1;
        }
    }"""
    if old_cl in txt:
        txt = txt.replace(old_cl, new_fn, 1)
        txt = txt.replace("inspect_vec(&x);", "inspect_engel_vec(alg, d, log2_ceil, &x, &mut ranks, &mut nil_count);")
        txt = txt.replace(
            "inspect_vec(&DynBitVec::basis(d, i));",
            "inspect_engel_vec(alg, d, log2_ceil, &DynBitVec::basis(d, i), &mut ranks, &mut nil_count);",
        )
    if "#![allow(dead_code)]" not in txt and txt.startswith("#![deny(warnings)]\n"):
        txt = txt.replace("#![deny(warnings)]\n", "#![deny(warnings)]\n#![allow(dead_code)]\n", 1)
    return txt


for lg_cand in [ov / "src" / "lie_genome_256.rs", repo / "src" / "lie_genome_256.rs"]:
    if lg_cand.is_file():
        lg_cand.write_bytes(fix_lie_genome_text(lg_cand.read_text(encoding="ascii")).encode("ascii"))

for ei_cand in [ov / "src" / "extended_invariants_v2.rs", repo / "src" / "extended_invariants_v2.rs"]:
    if ei_cand.is_file():
        ei_cand.write_bytes(fix_extended_inv_text(ei_cand.read_text(encoding="ascii")).encode("ascii"))

for p1024_cand in [ov / "src" / "procedural_d1024_plus_prototype.rs", repo / "src" / "procedural_d1024_plus_prototype.rs"]:
    if p1024_cand.is_file():
        t = p1024_cand.read_text(encoding="ascii")
        t = t.replace(
            "        for i in 0..(n - step) {\n            vec_n[i + step] ^= vec_n[i] & m[i];\n        }\n        for i in (step..n).rev() {\n            vec_n[i - step] ^= vec_n[i] & m[i];\n        }",
            "        for i in 0..(n - step) {\n            let v_i = vec_n[i];\n            vec_n[i + step] ^= v_i & m[i];\n        }\n        for i in (step..n).rev() {\n            let v_i = vec_n[i];\n            vec_n[i - step] ^= v_i & m[i];\n        }",
        )
        p1024_cand.write_bytes(t.encode("ascii"))

for bs_cand in [ov / "scripts" / "build_static_api_v1.py", repo / "scripts" / "build_static_api_v1.py"]:
    if bs_cand.is_file():
        t = bs_cand.read_text(encoding="ascii")
        t = t.replace(
            "    records_out = []\n    max_pack_bytes = 0\n    stage_cache = {}",
            "    records_out = []\n    if is_string_pool_layout:\n        max_pack_bytes = 0\n    stage_cache = {}",
        )
        bs_cand.write_bytes(t.encode("ascii"))

for rname in [
    "lie_dna_marker.rs",
    "extensible_catalog_v2.rs",
    "procedural_d1024_plus_prototype.rs",
]:
    rp = ov / "src" / rname
    if rp.is_file():
        txt = rp.read_text(encoding="ascii")
        if "#![allow(dead_code)]" not in txt and txt.startswith("#![deny(warnings)]\n"):
            txt = txt.replace("#![deny(warnings)]\n", "#![deny(warnings)]\n#![allow(dead_code)]\n", 1)
            rp.write_bytes(txt.encode("ascii"))

# Host UTF-8 + `--crate-type lib` + `Result` main guards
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

# Fast-forward BOTH already-`[DONE]` Step 1/4 AND Step 2/4 in `status_and_update_char2_lie_hunter.sh`
stat_p = suite / "status_and_update_char2_lie_hunter.sh"
if stat_p.is_file():
    st = stat_p.read_text(encoding="ascii")
    if "FORCE_STAGE17=" not in st:
        st = st.replace("WITH_BACKUP=0\n", "WITH_BACKUP=0\nFORCE_STAGE17=0\n", 1)
        st = st.replace("        --with-backup) WITH_BACKUP=1 ;;\n", "        --with-backup) WITH_BACKUP=1 ;;\n        --force-stage17) FORCE_STAGE17=1 ;;\n", 1)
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
        st = st.replace(old_s1, new_s1, 1)

    if "FORCE_LIEFOLD=" not in st:
        st = st.replace("FORCE_STAGE17=0\n", "FORCE_STAGE17=0\nFORCE_LIEFOLD=0\n", 1)
        st = st.replace("        --force-stage17) FORCE_STAGE17=1 ;;\n", "        --force-stage17) FORCE_STAGE17=1 ;;\n        --force-liefold) FORCE_LIEFOLD=1 ;;\n", 1)
        old_s2 = '''if [[ -f "${REPO_DIR}/src/bin/build_cloudflare_site.rs" ]] || grep -q 'name = "build_cloudflare_site"' "${REPO_DIR}/Cargo.toml"; then
    echo ""
    echo "[Step 2/4] Applying build_cloudflare_site.rs C2TNSR01 -> 5-View Lie Fold row-click bridge ..."
    SKIP_CARGO="${SKIP_CARGO}" bash "${SUITE_DIR}/apply_build_cloudflare_site_lie_fold_patch.sh" "${REPO_DIR}"'''
        new_s2 = '''LIEFOLD_ALREADY_DONE=0
if [[ -f "${REPO_DIR}/src/lie_fold_site_bridge.rs" && -f "${REPO_DIR}/dist/index.html" ]] && grep -q "lie_fold_bridge.js" "${REPO_DIR}/dist/index.html"; then
    LIEFOLD_ALREADY_DONE=1
fi
if [[ "${LIEFOLD_ALREADY_DONE}" == "1" && "${FORCE_LIEFOLD}" == "0" ]]; then
    echo ""
    echo "[Step 2/4] build_cloudflare_site.rs C2TNSR01 -> 5-View Lie Fold bridge already [DONE]; skipping redundant rebuild (pass --force-liefold to rerun)."
elif [[ -f "${REPO_DIR}/src/bin/build_cloudflare_site.rs" ]] || grep -q 'name = "build_cloudflare_site"' "${REPO_DIR}/Cargo.toml"; then
    echo ""
    echo "[Step 2/4] Applying build_cloudflare_site.rs C2TNSR01 -> 5-View Lie Fold row-click bridge ..."
    SKIP_CARGO="${SKIP_CARGO}" bash "${SUITE_DIR}/apply_build_cloudflare_site_lie_fold_patch.sh" "${REPO_DIR}"'''
        st = st.replace(old_s2, new_s2, 1)

    stat_p.write_bytes(st.encode("ascii"))
    os.chmod(stat_p, 0o755)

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
PY_FIX35_EOF

exec bash "${SUITE_DIR}/status_and_update_char2_lie_hunter.sh" "${REPO_DIR}" "${PASS_ARGS[@]}"
