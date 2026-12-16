#!/usr/bin/env python3
"""
Red-Team / Truthmode W_4(F_2) = Z/16Z Sidecar Validator & Left-Join Preprocessor
================================================================================
Mirrors w2_lift_wave/merge_w2_sidecar.py and w3_mod8_lift_wave/merge_w3_sidecar.py
1-to-1 for the W_4 = Z/16Z lift sweep & W_5/W_6 char-0 stabilization diagnostic
(results_05_w4_lift_sweep.json).

Operational & Mathematical Safeguards:
  - Strictly READ-ONLY against canonical_catalog/canonical_master_catalog.json
    and w3_mod8_lift_wave/w3_lift_sidecar_clean.json.
  - Validates 1-to-1 ID match against canonical_master_catalog.json (23/23) and
    exact set equality with the 23 w3_lift == true survivors in w3_mod8_lift_wave.
  - Enforces mathematical consistency gates across w4Regime, w4Lift, w4H3Rank,
    mod-16 Rust+Python dual witness verification, W_5/W_6 tangent stabilization,
    exactChar0AtMod16, and char0Readiness.
  - Emits strict 7-bit ASCII JSON, TSV, Croissant 1.0 JSON-LD, and SHA256SUMS.txt
    via atomic .tmp + flush + fsync + os.replace + dir fsync.
"""

import hashlib
import json
import os
import re
from pathlib import Path

REPO_DIR = Path("/home/stevec/rust_projects/char2_lie_hunter")
WAVE_DIR = REPO_DIR / "w4_mod16_lift_wave"
CATALOG_PATH = REPO_DIR / "canonical_catalog" / "canonical_master_catalog.json"
W3_SIDECAR_PATH = REPO_DIR / "w3_mod8_lift_wave" / "w3_lift_sidecar_clean.json"
SWEEP_PATH = WAVE_DIR / "results_05_w4_lift_sweep.json"
OUT_SIDECAR_JSON = WAVE_DIR / "w4_lift_sidecar_clean.json"
OUT_SIDECAR_TSV = WAVE_DIR / "w4_lift_sidecar_clean.tsv"
OUT_REJECTS = WAVE_DIR / "w4_lift_sidecar_rejects.jsonl"
OUT_CROISSANT = WAVE_DIR / "w4_lift_croissant.json"
OUT_SHA256 = WAVE_DIR / "SHA256SUMS.txt"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
JS_MAX_SAFE_INT = (1 << 53) - 1

VALID_W4_REGIMES = {
    "CHEVALLEY_W4_LIFTABLE",
    "CHEVALLEY_W4_OBSTRUCTED",
    "NON_RESTRICTED_W4_LIFTABLE",
    "NON_RESTRICTED_W4_OBSTRUCTED",
}

VALID_BRANCH_BEHAVIORS = {
    "ALL_BRANCHES_LIFT",
    "ALL_BRANCHES_OBSTRUCTED",
    "BRANCH_DEPENDENT_LIFTS",
}

VALID_CHAR0_READINESS = {
    "RIGID_UNOBSTRUCTED_HENSEL_READY",
    "SMOOTH_UNOBSTRUCTED_HENSEL_READY",
    "CONSTRAINED_SLICE_STABILIZED_ARTIN_READY",
    "OBSTRUCTED_AT_W4",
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


def load_w3_survivor_ids(path: Path):
    if not path.exists():
        return set()
    data = json.load(open(path, "r", encoding="utf-8"))
    return {
        rid
        for rid, rec in data.get("by_id", {}).items()
        if rec.get("w3_lift") is True
    }


def is_nonneg_int(val):
    return not isinstance(val, bool) and isinstance(val, int) and 0 <= val <= JS_MAX_SAFE_INT


def validate_w4_row(row):
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    rid = row.get("id")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id"
    rid = rid.strip()

    regime = row.get("w4Regime")
    if regime not in VALID_W4_REGIMES:
        return None, f"Invalid w4Regime: {regime!r}"

    lift = row.get("w4Lift")
    if not isinstance(lift, bool):
        return None, f"w4Lift must be bool, got {lift!r}"

    h3_rank = row.get("w4H3Rank")
    if not is_nonneg_int(h3_rank):
        return None, f"Invalid w4H3Rank: {h3_rank!r}"

    behavior = row.get("w4BranchBehavior")
    if behavior not in VALID_BRANCH_BEHAVIORS:
        return None, f"Invalid w4BranchBehavior: {behavior!r}"

    mod4_lift = row.get("w4Mod4BranchesLiftable")
    mod4_tested = row.get("w4Mod4BranchesTested")
    lift_branches = row.get("w4LiftableBranchCount")
    tested_branches = row.get("w4BranchCount")
    if not is_nonneg_int(mod4_lift) or not is_nonneg_int(mod4_tested) or mod4_tested <= 0:
        return None, f"Invalid mod4 branch counts: {mod4_lift!r}/{mod4_tested!r}"
    if mod4_lift > mod4_tested:
        return None, f"mod4_lift > mod4_tested: {mod4_lift}/{mod4_tested}"
    if not is_nonneg_int(lift_branches) or not is_nonneg_int(tested_branches) or tested_branches <= 0:
        return None, f"Invalid mod16 branch counts: {lift_branches!r}/{tested_branches!r}"
    if lift_branches > tested_branches:
        return None, f"lift_branches > tested_branches: {lift_branches}/{tested_branches}"

    wit_rust = row.get("w4WitnessVerifiedMod16")
    wit_py = row.get("w4WitnessPythonCrossVerified")
    wit_sha = row.get("w4WitnessSha256")
    if not isinstance(wit_rust, bool) or not isinstance(wit_py, bool):
        return None, "Witness verification flags must be bool"
    if row.get("w4AffineCrosscheckPassed") is not True or row.get("binaryVsJsonVerified") is not True:
        return None, f"Failed affine or binary-vs-JSON crosscheck on {rid}"

    tan_rank = row.get("w4TangentImageDim")
    tan_ker = row.get("w4TangentKernelDim")
    if not is_nonneg_int(tan_rank) or not is_nonneg_int(tan_ker):
        return None, f"Invalid tangent dims: rank={tan_rank!r}, ker={tan_ker!r}"

    w5_lift = row.get("w5Lift")
    w6_lift = row.get("w6Lift")
    w5_stab = row.get("w5TangentStabilizedVsW4")
    w6_stab = row.get("w6TangentStabilizedVsW4")
    exact_c0 = row.get("exactChar0AtMod16")
    for name, flag in [
        ("w5Lift", w5_lift),
        ("w6Lift", w6_lift),
        ("w5TangentStabilizedVsW4", w5_stab),
        ("w6TangentStabilizedVsW4", w6_stab),
        ("exactChar0AtMod16", exact_c0),
    ]:
        if not isinstance(flag, bool):
            return None, f"{name} must be bool, got {flag!r}"

    readiness = row.get("char0Readiness")
    if readiness not in VALID_CHAR0_READINESS:
        return None, f"Invalid char0Readiness: {readiness!r}"

    witness_ok = wit_rust and wit_py
    w5_w6_stab = w5_lift and w6_lift and w5_stab and w6_stab

    # Mathematical consistency gates
    if regime.endswith("_OBSTRUCTED"):
        if (
            lift is not False
            or h3_rank == 0
            or mod4_lift != 0
            or lift_branches != 0
            or witness_ok is not False
            or wit_sha is not None
            or w5_lift is not False
            or w6_lift is not False
            or w5_w6_stab is not False
            or exact_c0 is not False
            or readiness != "OBSTRUCTED_AT_W4"
        ):
            return None, f"Contradiction on obstructed regime {regime} ({rid})"
    else:
        if (
            lift is not True
            or h3_rank != 0
            or mod4_lift <= 0
            or lift_branches <= 0
            or witness_ok is not True
            or not isinstance(wit_sha, str)
            or not HEX64_RE.match(wit_sha)
            or readiness == "OBSTRUCTED_AT_W4"
        ):
            return None, f"Contradiction on liftable regime {regime} ({rid})"
        if w5_w6_stab:
            if row.get("w5TangentImageDim") != tan_rank or row.get("w6TangentImageDim") != tan_rank:
                return None, f"Tangent rank mismatch across W_4/W_5/W_6 on {rid}"

    clean = {
        "id": rid,
        "d": int(row["d"]),
        "w2_regime": row.get("w2Regime"),
        "w3_regime": row.get("w3Regime"),
        "nonrestr_mechanism": row.get("nonrestrMechanism"),
        "w4_lift": lift,
        "w4_h3_rank": h3_rank,
        "w4_regime": regime,
        "w4_branch_behavior": behavior,
        "w4_mod4_liftable": mod4_lift,
        "w4_mod4_tested": mod4_tested,
        "w4_liftable_branches": lift_branches,
        "w4_tested_branches": tested_branches,
        "w4_enumeration_mode": row.get("w4EnumerationMode"),
        "w4_witness_verified_mod16": witness_ok,
        "w4_witness_sha256": wit_sha,
        "w4_tangent_rank": tan_rank,
        "w4_tangent_kernel_dim": tan_ker,
        "w5_lift": w5_lift,
        "w6_lift": w6_lift,
        "w5_w6_stabilized": w5_w6_stab,
        "exact_char0_mod16": exact_c0,
        "exact_char0_mod32": bool(row.get("exactChar0AtMod32")),
        "exact_char0_mod64": bool(row.get("exactChar0AtMod64")),
        "char0_readiness": readiness,
    }
    return clean, None


def build_croissant(sidecar_summary):
    files_meta = []
    for fname, desc, enc_fmt in [
        (
            "results_05_w4_lift_sweep.json",
            "Full W_4(F_2) = Z/16Z mod-16 skew-symmetric Jacobi lift sweep and W_5/W_6 tangent stabilization diagnostic across all 23 W_3 survivors",
            "application/json",
        ),
        (
            "w4_lift_sidecar_clean.json",
            "Validated 1-to-1 W_4 liftability, W_5/W_6 stabilization, and char-0 readiness JSON sidecar keyed by canonical record ID",
            "application/json",
        ),
        (
            "w4_lift_sidecar_clean.tsv",
            "Pure-ASCII 16-column TSV sidecar left-joined by build_cloudflare_site.rs",
            "text/tab-separated-values",
        ),
        (
            "w4_summary.md",
            "Technical summary of Part A (W_4 mod-16 lift sweep) and Part B (W_4 -> W_5 -> W_6 stabilization and char-0 readiness)",
            "text/markdown",
        ),
    ]:
        p = WAVE_DIR / fname
        files_meta.append({
            "@type": "cr:FileObject",
            "@id": fname,
            "name": fname,
            "description": desc,
            "contentUrl": f"https://char2-lie-db.pages.dev/w4_mod16_lift_wave/{fname}",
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
        "name": "W_4(F_2) = Z/16Z Mod-16 Skew-Symmetric Jacobi Lift Sweep & Char-0 Stabilization Dataset",
        "alternateName": "char2_lie_hunter_w4_mod16_lift_wave_v1",
        "description": (
            "Exact third-order Witt-4 (W_4(F_2) = Z/16Z) skew-symmetric Jacobi liftability sweep and "
            "W_4 -> W_5 (Z/32Z) -> W_6 (Z/64Z) tangent stabilization / characteristic-0 readiness "
            "diagnostic across all 23 W_3(F_2) survivors (6 CHEVALLEY_W4_LIFTABLE, 2 CHEVALLEY_W4_OBSTRUCTED "
            "[psl_8_GF2_d62, psu_8_GF2_d62, 0/1 exhaustive at v_2(8)=3], 15 NON_RESTRICTED_W4_LIFTABLE "
            "with 21/21 explicit mod-16 witnesses dual-verified in Rust and Python; 21/21 clear W_5 and W_6 "
            "with canonical tangent stabilization T^(6) == T^(5) == T^(4); 15/21 centered mod-16 witnesses "
            "already satisfy exact characteristic-0 Z-Jacobi)."
        ),
        "version": "1.0.0",
        "dateCreated": "2026-12-16",
        "datePublished": "2026-12-16",
        "inLanguage": "en",
        "isAccessibleForFree": True,
        "url": "https://char2-lie-db.pages.dev/w4_mod16_lift_wave/w4_lift_croissant.json",
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "creator": {
            "@type": "sc:Person",
            "name": "Steven Lane Craighead",
            "url": "https://char2-lie-db.pages.dev",
        },
        "distribution": files_meta,
        "variableMeasured": [
            "w4_lift",
            "w4_h3_rank",
            "w4_regime",
            "w4_branch_behavior",
            "w4_mod4_liftable",
            "w4_mod4_tested",
            "w4_liftable_branches",
            "w4_tested_branches",
            "w4_witness_verified_mod16",
            "w4_witness_sha256",
            "w4_tangent_rank",
            "w4_tangent_kernel_dim",
            "w5_w6_stabilized",
            "exact_char0_mod16",
            "char0_readiness",
        ],
        "summary": sidecar_summary,
    }


def main():
    sweep = json.load(open(SWEEP_PATH, "r", encoding="utf-8"))
    catalog_ids = load_catalog_ids(CATALOG_PATH)
    w3_survivor_ids = load_w3_survivor_ids(W3_SIDECAR_PATH)

    clean_map = {}
    rejects = []
    regime_counts = {}
    readiness_counts = {}
    matched = 0
    unmatched = 0

    for idx, row in enumerate(sweep.get("records", [])):
        clean, err = validate_w4_row(row)
        if err is not None:
            rejects.append({"index": idx, "reason": err, "raw": row})
            continue
        rid = clean["id"]
        if rid in clean_map:
            rejects.append({"index": idx, "reason": f"Duplicate id: {rid}", "raw": row})
            continue
        clean_map[rid] = clean
        reg = clean["w4_regime"]
        regime_counts[reg] = regime_counts.get(reg, 0) + 1
        rdy = clean["char0_readiness"]
        readiness_counts[rdy] = readiness_counts.get(rdy, 0) + 1
        if catalog_ids:
            if rid in catalog_ids:
                matched += 1
            else:
                unmatched += 1

    assert len(rejects) == 0, f"Unexpected W_4 sidecar rejects: {rejects}"
    assert len(clean_map) == 23, f"Expected 23 W_4 sidecar rows, got {len(clean_map)}"
    assert matched == 23 and unmatched == 0, (
        f"Expected 23/23 canonical ID matches, got matched={matched}, unmatched={unmatched}"
    )
    if w3_survivor_ids:
        assert set(clean_map.keys()) == w3_survivor_ids, (
            "W_4 sidecar ID set does not exactly match the 23 W_3 survivors"
        )

    w5_w6_stabilized_count = sum(1 for r in clean_map.values() if r["w5_w6_stabilized"])
    exact_char0_mod16_count = sum(1 for r in clean_map.values() if r["exact_char0_mod16"])

    summary = {
        "total_valid": len(clean_map),
        "total_rejected": len(rejects),
        "matched_canonical_ids": matched,
        "unmatched_ids": unmatched,
        "w4_regime_counts": dict(sorted(regime_counts.items())),
        "char0_readiness_counts": dict(sorted(readiness_counts.items())),
        "w5_w6_stabilized_count": w5_w6_stabilized_count,
        "exact_char0_mod16_count": exact_char0_mod16_count,
    }

    sidecar_payload = {
        "schema_version": "w4_lift_sidecar_v1",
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
        "w4_lift",
        "w4_h3_rank",
        "w4_regime",
        "w4_branch_behavior",
        "w4_mod4_liftable",
        "w4_mod4_tested",
        "w4_liftable_branches",
        "w4_tested_branches",
        "w4_witness_verified_mod16",
        "w4_witness_sha256",
        "w4_tangent_rank",
        "w4_tangent_kernel_dim",
        "w5_w6_stabilized",
        "exact_char0_mod16",
        "char0_readiness",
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
            fmt_opt(rec["w4_lift"]),
            fmt_opt(rec["w4_h3_rank"]),
            fmt_opt(rec["w4_regime"]),
            fmt_opt(rec["w4_branch_behavior"]),
            fmt_opt(rec["w4_mod4_liftable"]),
            fmt_opt(rec["w4_mod4_tested"]),
            fmt_opt(rec["w4_liftable_branches"]),
            fmt_opt(rec["w4_tested_branches"]),
            fmt_opt(rec["w4_witness_verified_mod16"]),
            fmt_opt(rec["w4_witness_sha256"]),
            fmt_opt(rec["w4_tangent_rank"]),
            fmt_opt(rec["w4_tangent_kernel_dim"]),
            fmt_opt(rec["w5_w6_stabilized"]),
            fmt_opt(rec["exact_char0_mod16"]),
            fmt_opt(rec["char0_readiness"]),
        ]))
    write_atomic_ascii(OUT_SIDECAR_TSV, "\n".join(tsv_lines) + "\n")

    croissant = build_croissant(summary)
    write_atomic_ascii(
        OUT_CROISSANT,
        json.dumps(croissant, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )

    sha_targets = [
        "results_05_w4_lift_sweep.json",
        "w4_summary.md",
        "w4_lift_sidecar_clean.json",
        "w4_lift_sidecar_clean.tsv",
        "w4_lift_sidecar_rejects.jsonl",
        "w4_lift_croissant.json",
        "merge_w4_sidecar.py",
    ]
    sha_lines = [f"{sha256_file(WAVE_DIR / name)}  {name}" for name in sha_targets]
    write_atomic_ascii(OUT_SHA256, "\n".join(sha_lines) + "\n")

    rss = peak_rss_mib()
    assert rss < 256.0, f"Peak RSS exceeded 256 MiB: {rss:.2f}"
    print("W_4 sidecar validated & generated:")
    print(f"  Valid records      : {len(clean_map)} / 23 (matched canonical IDs: {matched})")
    print(f"  Quarantined rejects: {len(rejects)}")
    print(f"  Regime counts      : {json.dumps(regime_counts, sort_keys=True)}")
    print(f"  Readiness counts   : {json.dumps(readiness_counts, sort_keys=True)}")
    print(f"  W_5/W_6 stabilized : {w5_w6_stabilized_count} / 21 liftable")
    print(f"  Exact char-0 mod16 : {exact_char0_mod16_count} / 21 liftable")
    print(f"  Peak RSS (VmHWM)   : {rss:.2f} MiB (< 256.00 MiB)")


if __name__ == "__main__":
    main()
