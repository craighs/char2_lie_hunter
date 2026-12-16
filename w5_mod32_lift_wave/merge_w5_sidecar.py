#!/usr/bin/env python3
"""
Red-Team / Truthmode W_5(F_2) = Z/32Z Sidecar Validator & Left-Join Preprocessor
================================================================================
Mirrors w2_lift_wave/merge_w2_sidecar.py, w3_mod8_lift_wave/merge_w3_sidecar.py,
and w4_mod16_lift_wave/merge_w4_sidecar.py 1-to-1 for the W_5 = Z/32Z lift sweep
and exact characteristic-0 Z-Jacobi upgrade (results_06_w5_lift_sweep.json).

Operational & Mathematical Safeguards:
  - Strictly READ-ONLY against canonical_catalog/canonical_master_catalog.json
    and w4_mod16_lift_wave/w4_lift_sidecar_clean.json.
  - Validates 1-to-1 ID match against canonical_master_catalog.json (21/21) and
    exact set equality with the 21 w4_lift == true survivors in w4_mod16_lift_wave,
    including bit-for-bit w4_witness_sha256 and tangent rank continuity.
  - Enforces mathematical consistency gates across w5Regime, w5Lift, w5H3Rank,
    mod-32 Rust+Python dual witness verification, W_5 tangent stabilization,
    Hensel W_20 refinement, exact char-0 Z-Jacobi witnesses (gcd=1, full Killing
    rank d/d, semisimple over Q), and odd-unit s=3 denominator clearing.
  - Emits strict 7-bit ASCII JSON, TSV, Croissant 1.0 JSON-LD, and SHA256SUMS.txt
    via atomic .tmp + flush + fsync + os.replace + dir fsync.
"""

import hashlib
import json
import os
import re
from pathlib import Path

REPO_DIR = Path("/home/stevec/rust_projects/char2_lie_hunter")
WAVE_DIR = REPO_DIR / "w5_mod32_lift_wave"
CATALOG_PATH = REPO_DIR / "canonical_catalog" / "canonical_master_catalog.json"
W4_SIDECAR_PATH = REPO_DIR / "w4_mod16_lift_wave" / "w4_lift_sidecar_clean.json"
SWEEP_PATH = WAVE_DIR / "results_06_w5_lift_sweep.json"
OUT_SIDECAR_JSON = WAVE_DIR / "w5_lift_sidecar_clean.json"
OUT_SIDECAR_TSV = WAVE_DIR / "w5_lift_sidecar_clean.tsv"
OUT_REJECTS = WAVE_DIR / "w5_lift_sidecar_rejects.jsonl"
OUT_CROISSANT = WAVE_DIR / "w5_lift_croissant.json"
OUT_SHA256 = WAVE_DIR / "SHA256SUMS.txt"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
JS_MAX_SAFE_INT = (1 << 53) - 1

VALID_W5_REGIMES = {
    "CHEVALLEY_W5_LIFTABLE",
    "CHEVALLEY_W5_OBSTRUCTED",
    "NON_RESTRICTED_W5_LIFTABLE",
    "NON_RESTRICTED_W5_OBSTRUCTED",
}

VALID_BRANCH_BEHAVIORS = {
    "ALL_BRANCHES_LIFT",
    "ALL_BRANCHES_OBSTRUCTED",
    "BRANCH_DEPENDENT_LIFTS",
}

VALID_EXACT_Z_MECHANISMS = {
    "DIRECT_CENTERED_MOD16_AND_MOD32",
    "ODD_UNIT_SCALE_3_Z1_3_DENOM_CLEAR",
}

VALID_EXACT_CHAR0_STATUS = {
    "EXACT_Z_DIRECT_MOD16_AND_MOD32",
    "EXACT_Z_UPGRADED_VIA_ODD_UNIT_SCALE_3",
}


def peak_rss_mib() -> float:
    with open("/proc/self/status", "r", encoding="ascii") as f:
        for line in f:
            if line.startswith("VmHWM:"):
                return int(line.split()[1]) / 1024.0
    return 0.0


def write_atomic_ascii(path: Path, text: str):
    data = text.encode("ascii")
    tmp = path.with_suffix(path.suffix + f".tmp.{os.getpid()}")
    with open(tmp, "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    dfd = os.open(str(path.parent.resolve()), os.O_RDONLY)
    try:
        os.fsync(dfd)
    finally:
        os.close(dfd)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_catalog_ids(path: Path):
    if not path.exists():
        return set()
    data = json.load(open(path, "r", encoding="utf-8"))
    ids = set()
    for row in data.get("records", []):
        rid = row.get("id")
        if isinstance(rid, str) and rid.strip():
            ids.add(rid.strip())
    return ids


def load_w4_survivors(path: Path):
    if not path.exists():
        return {}
    data = json.load(open(path, "r", encoding="utf-8"))
    return {
        rid: rec
        for rid, rec in data.get("by_id", {}).items()
        if rec.get("w4_lift") is True
    }


def is_nonneg_int(val):
    return not isinstance(val, bool) and isinstance(val, int) and 0 <= val <= JS_MAX_SAFE_INT


def validate_w5_row(row, w4_survivors):
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    rid = row.get("id")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id"
    rid = rid.strip()

    dim = row.get("d")
    if not is_nonneg_int(dim) or dim <= 0:
        return None, f"Invalid dimension d: {dim!r}"

    regime = row.get("w5Regime")
    if regime not in VALID_W5_REGIMES:
        return None, f"Invalid w5Regime: {regime!r}"

    lift = row.get("w5Lift")
    if not isinstance(lift, bool):
        return None, f"w5Lift must be bool, got {lift!r}"

    h3_rank = row.get("w5H3Rank")
    if not is_nonneg_int(h3_rank):
        return None, f"Invalid w5H3Rank: {h3_rank!r}"

    behavior = row.get("w5BranchBehavior")
    if behavior not in VALID_BRANCH_BEHAVIORS:
        return None, f"Invalid w5BranchBehavior: {behavior!r}"

    lift_branches = row.get("w5LiftableBranchCount")
    obs_branches = row.get("w5ObstructedBranchCount")
    tested_branches = row.get("w5BranchCount")
    if (
        not is_nonneg_int(lift_branches)
        or not is_nonneg_int(obs_branches)
        or not is_nonneg_int(tested_branches)
        or tested_branches <= 0
    ):
        return None, (
            f"Invalid mod32 branch counts: lift={lift_branches!r}, "
            f"obs={obs_branches!r}, total={tested_branches!r}"
        )
    if lift_branches + obs_branches != tested_branches:
        return None, (
            f"Branch count sum mismatch on {rid}: "
            f"{lift_branches} + {obs_branches} != {tested_branches}"
        )

    wit_rust = row.get("w5WitnessVerifiedMod32")
    wit_py = row.get("w5WitnessPythonCrossVerified")
    wit_sha = row.get("w5WitnessSha256")
    if not isinstance(wit_rust, bool) or not isinstance(wit_py, bool):
        return None, "Mod-32 witness verification flags must be bool"
    if (
        row.get("w5AffineCrosscheckPassed") is not True
        or row.get("binaryVsJsonVerified") is not True
        or row.get("w4WitnessReverified") is not True
    ):
        return None, f"Failed affine, binary-vs-JSON, or W_4 witness re-verification on {rid}"

    tan_rank = row.get("w5TangentImageDim")
    tan_ker = row.get("w5TangentKernelDim")
    tan_match_w4 = row.get("w5TangentMatchesW4")
    if not is_nonneg_int(tan_rank) or not is_nonneg_int(tan_ker) or not isinstance(tan_match_w4, bool):
        return None, f"Invalid W_5 tangent fields on {rid}"

    hensel_max_m = row.get("henselRefinedMaxM")
    hensel_all_ok = row.get("henselAllLevelsVerified")
    hensel_z13_ok = row.get("henselZ13RationalReconVerified")
    if not is_nonneg_int(hensel_max_m) or hensel_max_m < 5:
        return None, f"Invalid henselRefinedMaxM: {hensel_max_m!r}"
    if hensel_all_ok is not True or hensel_z13_ok is not True:
        return None, f"Hensel verification failed on {rid}"

    exact_z_rust = row.get("exactChar0ZJacobi")
    exact_z_py = row.get("exactChar0ZPythonCrossVerified")
    exact_z_scale = row.get("exactZScaleFactor")
    exact_z_mech = row.get("exactZUpgradeMechanism")
    exact_c0_status = row.get("exactChar0Status")
    exact_z_max_abs = row.get("exactZMaxAbs")
    exact_z_gcd = row.get("exactZGcd")
    exact_z_nnz = row.get("exactZNnz")
    exact_z_sha = row.get("exactZWitnessSha256")
    exact_z_match_h = row.get("exactZMatchesHenselMod2p19")
    exact_z_kill_rk = row.get("exactZKillingRankMod1000003")
    exact_z_ss_q = row.get("exactZSemisimpleOverQ")

    for name, flag in [
        ("exactChar0ZJacobi", exact_z_rust),
        ("exactChar0ZPythonCrossVerified", exact_z_py),
        ("exactZMatchesHenselMod2p19", exact_z_match_h),
        ("exactZSemisimpleOverQ", exact_z_ss_q),
    ]:
        if not isinstance(flag, bool):
            return None, f"{name} must be bool on {rid}, got {flag!r}"

    if not is_nonneg_int(exact_z_scale) or exact_z_scale not in (1, 3):
        return None, f"Unexpected exactZScaleFactor on {rid}: {exact_z_scale!r}"
    if exact_z_mech not in VALID_EXACT_Z_MECHANISMS:
        return None, f"Invalid exactZUpgradeMechanism on {rid}: {exact_z_mech!r}"
    if exact_c0_status not in VALID_EXACT_CHAR0_STATUS:
        return None, f"Invalid exactChar0Status on {rid}: {exact_c0_status!r}"
    if (
        not is_nonneg_int(exact_z_max_abs)
        or exact_z_max_abs <= 0
        or not is_nonneg_int(exact_z_gcd)
        or not is_nonneg_int(exact_z_nnz)
        or not is_nonneg_int(exact_z_kill_rk)
    ):
        return None, f"Invalid exact Z integer invariants on {rid}"

    witness_ok = wit_rust and wit_py
    exact_z_ok = exact_z_rust and exact_z_py

    # Mathematical consistency gates
    if regime.endswith("_OBSTRUCTED"):
        if (
            lift is not False
            or h3_rank == 0
            or lift_branches != 0
            or witness_ok is not False
            or wit_sha is not None
        ):
            return None, f"Contradiction on obstructed regime {regime} ({rid})"
    else:
        if (
            lift is not True
            or h3_rank != 0
            or lift_branches <= 0
            or witness_ok is not True
            or not isinstance(wit_sha, str)
            or not HEX64_RE.match(wit_sha)
            or tan_match_w4 is not True
        ):
            return None, f"Contradiction on liftable regime {regime} ({rid})"
        if (
            exact_z_ok is not True
            or exact_z_gcd != 1
            or exact_z_match_h is not True
            or exact_z_kill_rk != dim
            or exact_z_ss_q is not True
            or not isinstance(exact_z_sha, str)
            or not HEX64_RE.match(exact_z_sha)
        ):
            return None, f"Exact char-0 Z-Jacobi verification contradiction on {rid}"
        if exact_z_mech == "DIRECT_CENTERED_MOD16_AND_MOD32":
            if (
                exact_z_scale != 1
                or exact_c0_status != "EXACT_Z_DIRECT_MOD16_AND_MOD32"
                or row.get("exactChar0AtMod16") is not True
                or row.get("exactChar0AtMod32") is not True
            ):
                return None, f"Direct Z mechanism contradiction on {rid}"
        else:
            if (
                exact_z_scale != 3
                or exact_c0_status != "EXACT_Z_UPGRADED_VIA_ODD_UNIT_SCALE_3"
                or hensel_max_m != 20
                or exact_z_max_abs >= 16
            ):
                return None, f"Odd-unit scale-3 mechanism contradiction on {rid}"

    # Continuity cross-check against W_4 sidecar
    if rid in w4_survivors:
        w4_rec = w4_survivors[rid]
        if row.get("w4WitnessSha256") != w4_rec.get("w4_witness_sha256"):
            return None, f"w4WitnessSha256 mismatch vs W_4 sidecar on {rid}"
        if tan_rank != w4_rec.get("w4_tangent_rank") or tan_ker != w4_rec.get("w4_tangent_kernel_dim"):
            return None, f"Tangent dims mismatch vs W_4 sidecar on {rid}"

    clean = {
        "id": rid,
        "d": dim,
        "w2_regime": row.get("w2Regime"),
        "w3_regime": row.get("w3Regime"),
        "w4_regime": row.get("w4Regime"),
        "w4_char0_readiness": row.get("w4Char0Readiness"),
        "nonrestr_mechanism": row.get("nonrestrMechanism"),
        "w5_lift": lift,
        "w5_h3_rank": h3_rank,
        "w5_regime": regime,
        "w5_branch_behavior": behavior,
        "w5_liftable_branches": lift_branches,
        "w5_tested_branches": tested_branches,
        "w5_witness_verified_mod32": witness_ok,
        "w5_witness_sha256": wit_sha,
        "w5_tangent_rank": tan_rank,
        "w5_tangent_kernel_dim": tan_ker,
        "w5_tangent_matches_w4": tan_match_w4,
        "hensel_max_m": hensel_max_m,
        "exact_char0_z_jacobi": exact_z_ok,
        "exact_z_scale_factor": exact_z_scale,
        "exact_z_upgrade_mechanism": exact_z_mech,
        "exact_char0_status": exact_c0_status,
        "exact_z_max_abs": exact_z_max_abs,
        "exact_z_gcd": exact_z_gcd,
        "exact_z_nnz": exact_z_nnz,
        "exact_z_killing_rank": exact_z_kill_rk,
        "exact_z_semisimple_q": exact_z_ss_q,
        "exact_z_witness_sha256": exact_z_sha,
    }
    return clean, None


def build_croissant(sidecar_summary):
    files_meta = []
    for fname, desc, enc_fmt in [
        (
            "results_06_w5_lift_sweep.json",
            "Full W_5(F_2) = Z/32Z mod-32 skew-symmetric Jacobi lift sweep, W_20 Hensel refinement, and exact char-0 Z-Jacobi upgrade across all 21 W_4 survivors",
            "application/json",
        ),
        (
            "w5_lift_sidecar_clean.json",
            "Validated 1-to-1 W_5 liftability and exact characteristic-0 Z-Jacobi JSON sidecar keyed by canonical record ID",
            "application/json",
        ),
        (
            "w5_lift_sidecar_clean.tsv",
            "Pure-ASCII 20-column TSV sidecar left-joined by build_cloudflare_site.rs",
            "text/tab-separated-values",
        ),
        (
            "w5_summary.md",
            "Technical summary of Part A (W_5 mod-32 lift sweep) and Part B (21/21 exact char-0 Z-Jacobi witnesses via direct centered & odd-unit s=3 Z[1/3] upgrade)",
            "text/markdown",
        ),
    ]:
        p = WAVE_DIR / fname
        files_meta.append({
            "@type": "cr:FileObject",
            "@id": fname,
            "name": fname,
            "description": desc,
            "contentUrl": f"https://char2-lie-db.pages.dev/w5_mod32_lift_wave/{fname}",
            "encodingFormat": enc_fmt,
            "sha256": sha256_file(p),
            "contentSize": str(p.stat().st_size),
        })

    return {
        "@context": {
            "@language": "en",
            "@vocab": "https://schema.org/",
            "citeAs": "cr:citeAs",
            "conformsTo": "dct:conformsTo",
            "cr": "http://mlcommons.org/croissant/",
            "dct": "http://purl.org/dc/terms/",
            "sc": "https://schema.org/",
        },
        "@type": "sc:Dataset",
        "conformsTo": "http://mlcommons.org/croissant/1.0",
        "name": "W_5(F_2) = Z/32Z Mod-32 Skew-Symmetric Jacobi Lift Sweep & Exact Char-0 Z-Jacobi Dataset",
        "alternateName": "char2_lie_hunter_w5_mod32_lift_wave_v1",
        "description": (
            "Exact fourth-order Witt-5 (W_5(F_2) = Z/32Z) skew-symmetric Jacobi liftability sweep, "
            "Hensel refinement through W_20 = Z/2^20 Z, and exact characteristic-0 Z-Jacobi upgrade "
            "across all 21 W_4(F_2) survivors (6 CHEVALLEY_W5_LIFTABLE + 15 NON_RESTRICTED_W5_LIFTABLE, "
            "0 obstructed; 21/21 explicit mod-32 witnesses dual-verified in Rust and Python; 21/21 "
            "primitive gcd=1 exact char-0 Z-Jacobi witnesses without denominators: 15 direct centered "
            "mod-16/mod-32 witnesses with s=1 plus 6 Z[1/3] Hensel-verified survivors upgraded via "
            "odd-unit basis rescaling e_i'=3*e_i with max|C|<=12; 21/21 semisimple over Q with full "
            "Killing form rank d/d)."
        ),
        "version": "1.0.0",
        "dateCreated": "2026-12-16",
        "datePublished": "2026-12-16",
        "inLanguage": "en",
        "isAccessibleForFree": True,
        "url": "https://char2-lie-db.pages.dev/w5_mod32_lift_wave/w5_lift_croissant.json",
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "creator": {
            "@type": "sc:Person",
            "name": "Steven Lane Craighead",
            "url": "https://char2-lie-db.pages.dev",
        },
        "distribution": files_meta,
        "variableMeasured": [
            "w5_lift",
            "w5_h3_rank",
            "w5_regime",
            "w5_branch_behavior",
            "w5_liftable_branches",
            "w5_tested_branches",
            "w5_witness_verified_mod32",
            "w5_witness_sha256",
            "w5_tangent_rank",
            "w5_tangent_kernel_dim",
            "w5_tangent_matches_w4",
            "hensel_max_m",
            "exact_char0_z_jacobi",
            "exact_z_scale_factor",
            "exact_z_upgrade_mechanism",
            "exact_z_max_abs",
            "exact_z_killing_rank",
            "exact_z_semisimple_q",
            "exact_z_witness_sha256",
        ],
        "summary": sidecar_summary,
    }


def main():
    sweep = json.load(open(SWEEP_PATH, "r", encoding="utf-8"))
    catalog_ids = load_catalog_ids(CATALOG_PATH)
    w4_survivors = load_w4_survivors(W4_SIDECAR_PATH)

    clean_map = {}
    rejects = []
    regime_counts = {}
    mech_counts = {}
    matched = 0
    unmatched = 0

    for idx, row in enumerate(sweep.get("records", [])):
        clean, err = validate_w5_row(row, w4_survivors)
        if err is not None:
            rejects.append({"index": idx, "reason": err, "raw": row})
            continue
        rid = clean["id"]
        if rid in clean_map:
            rejects.append({"index": idx, "reason": f"Duplicate id: {rid}", "raw": row})
            continue
        clean_map[rid] = clean
        reg = clean["w5_regime"]
        regime_counts[reg] = regime_counts.get(reg, 0) + 1
        mech = clean["exact_z_upgrade_mechanism"]
        mech_counts[mech] = mech_counts.get(mech, 0) + 1
        if catalog_ids:
            if rid in catalog_ids:
                matched += 1
            else:
                unmatched += 1

    assert len(rejects) == 0, f"Unexpected W_5 sidecar rejects: {rejects}"
    assert len(clean_map) == 21, f"Expected 21 W_5 sidecar rows, got {len(clean_map)}"
    assert matched == 21 and unmatched == 0, (
        f"Expected 21/21 canonical ID matches, got matched={matched}, unmatched={unmatched}"
    )
    if w4_survivors:
        assert set(clean_map.keys()) == set(w4_survivors.keys()), (
            "W_5 sidecar ID set does not exactly match the 21 W_4 survivors"
        )

    exact_z_total = sum(1 for r in clean_map.values() if r["exact_char0_z_jacobi"])
    semisimple_total = sum(1 for r in clean_map.values() if r["exact_z_semisimple_q"])
    hensel_w20_total = sum(1 for r in clean_map.values() if r["hensel_max_m"] == 20)

    summary = {
        "total_valid": len(clean_map),
        "total_rejected": len(rejects),
        "matched_canonical_ids": matched,
        "unmatched_ids": unmatched,
        "w5_regime_counts": dict(sorted(regime_counts.items())),
        "exact_z_upgrade_mechanism_counts": dict(sorted(mech_counts.items())),
        "exact_char0_z_jacobi_count": exact_z_total,
        "exact_z_semisimple_q_count": semisimple_total,
        "hensel_w20_refined_count": hensel_w20_total,
    }

    sidecar_payload = {
        "schema_version": "w5_lift_sidecar_v1",
        "source_files": [SWEEP_PATH.name],
        **summary,
        "by_id": dict(sorted(clean_map.items())),
    }
    write_atomic_ascii(
        OUT_SIDECAR_JSON,
        json.dumps(sidecar_payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )
    write_atomic_ascii(OUT_REJECTS, "")

    header = "\t".join([
        "id",
        "w5_lift",
        "w5_h3_rank",
        "w5_regime",
        "w5_branch_behavior",
        "w5_liftable_branches",
        "w5_tested_branches",
        "w5_witness_verified_mod32",
        "w5_witness_sha256",
        "w5_tangent_rank",
        "w5_tangent_kernel_dim",
        "w5_tangent_matches_w4",
        "hensel_max_m",
        "exact_char0_z_jacobi",
        "exact_z_scale_factor",
        "exact_z_upgrade_mechanism",
        "exact_z_max_abs",
        "exact_z_killing_rank",
        "exact_z_semisimple_q",
        "exact_z_witness_sha256",
    ])
    tsv_lines = [header]

    def fmt_opt(val):
        if val is None:
            return "null"
        if isinstance(val, bool):
            return "true" if val else "false"
        return str(val).replace("\t", " ").replace("\n", " ")

    for rid, rec in sorted(clean_map.items()):
        tsv_lines.append("\t".join([
            fmt_opt(rid),
            fmt_opt(rec["w5_lift"]),
            fmt_opt(rec["w5_h3_rank"]),
            fmt_opt(rec["w5_regime"]),
            fmt_opt(rec["w5_branch_behavior"]),
            fmt_opt(rec["w5_liftable_branches"]),
            fmt_opt(rec["w5_tested_branches"]),
            fmt_opt(rec["w5_witness_verified_mod32"]),
            fmt_opt(rec["w5_witness_sha256"]),
            fmt_opt(rec["w5_tangent_rank"]),
            fmt_opt(rec["w5_tangent_kernel_dim"]),
            fmt_opt(rec["w5_tangent_matches_w4"]),
            fmt_opt(rec["hensel_max_m"]),
            fmt_opt(rec["exact_char0_z_jacobi"]),
            fmt_opt(rec["exact_z_scale_factor"]),
            fmt_opt(rec["exact_z_upgrade_mechanism"]),
            fmt_opt(rec["exact_z_max_abs"]),
            fmt_opt(rec["exact_z_killing_rank"]),
            fmt_opt(rec["exact_z_semisimple_q"]),
            fmt_opt(rec["exact_z_witness_sha256"]),
        ]))
    write_atomic_ascii(OUT_SIDECAR_TSV, "\n".join(tsv_lines) + "\n")

    croissant = build_croissant(summary)
    write_atomic_ascii(
        OUT_CROISSANT,
        json.dumps(croissant, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )

    sha_targets = [
        "results_06_w5_lift_sweep.json",
        "w5_summary.md",
        "w5_lift_sidecar_clean.json",
        "w5_lift_sidecar_clean.tsv",
        "w5_lift_sidecar_rejects.jsonl",
        "w5_lift_croissant.json",
        "merge_w5_sidecar.py",
    ]
    sha_lines = [f"{sha256_file(WAVE_DIR / name)}  {name}" for name in sha_targets]
    write_atomic_ascii(OUT_SHA256, "\n".join(sha_lines) + "\n")

    rss = peak_rss_mib()
    assert rss < 256.0, f"Peak RSS exceeded 256 MiB: {rss:.2f}"
    print("W_5 sidecar validated & generated:")
    print(f"  Valid records      : {len(clean_map)} / 21 (matched canonical IDs: {matched})")
    print(f"  Quarantined rejects: {len(rejects)}")
    print(f"  Regime counts      : {json.dumps(regime_counts, sort_keys=True)}")
    print(f"  Exact Z mechanisms : {json.dumps(mech_counts, sort_keys=True)}")
    print(f"  Exact char-0 Z     : {exact_z_total} / 21 (semisimple over Q: {semisimple_total} / 21)")
    print(f"  Hensel W_20 refined: {hensel_w20_total} / 21")
    print(f"  Peak RSS (VmHWM)   : {rss:.2f} MiB (< 256.00 MiB)")


if __name__ == "__main__":
    main()
