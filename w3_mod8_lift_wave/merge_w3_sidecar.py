#!/usr/bin/env python3
"""
Red-Team / Truthmode W_3(F_2) = Z/8Z Sidecar Validator & Left-Join Preprocessor
===============================================================================
Mirrors w2_lift_wave/merge_w2_sidecar.py 1-to-1 for the W_3 = Z/8Z lift sweep
(results_04_w3_lift_sweep.json) and the 15-algebra non-restricted mod-4
diagnostic (nonrestr_mod4_diagnostic.json).

Operational & Mathematical Safeguards:
  - Strictly READ-ONLY against canonical_catalog/canonical_master_catalog.json.
  - Validates 1-to-1 ID match against canonical_master_catalog.json (24/24).
  - Enforces mathematical consistency gates between w3Regime, w3Lift, w3H3Rank,
    w3WitnessVerifiedMod8, and nonrestr_mod4_diagnostic.json (15/15).
  - Emits strict 7-bit ASCII JSON, TSV, Croissant 1.0 JSON-LD, and SHA256SUMS.txt
    via atomic .tmp + flush + fsync + os.replace.
"""

import hashlib
import json
import os
import sys
from pathlib import Path

REPO_DIR = Path("/home/stevec/rust_projects/char2_lie_hunter")
WAVE_DIR = REPO_DIR / "w3_mod8_lift_wave"
CATALOG_PATH = REPO_DIR / "canonical_catalog" / "canonical_master_catalog.json"
SWEEP_PATH = WAVE_DIR / "results_04_w3_lift_sweep.json"
DIAG_PATH = WAVE_DIR / "nonrestr_mod4_diagnostic.json"
OUT_SIDECAR_JSON = WAVE_DIR / "w3_lift_sidecar_clean.json"
OUT_SIDECAR_TSV = WAVE_DIR / "w3_lift_sidecar_clean.tsv"
OUT_REJECTS = WAVE_DIR / "w3_lift_sidecar_rejects.jsonl"
OUT_CROISSANT = WAVE_DIR / "w3_lift_croissant.json"
OUT_SHA256 = WAVE_DIR / "SHA256SUMS.txt"

VALID_W3_REGIMES = {
    "CHEVALLEY_W3_LIFTABLE",
    "CHEVALLEY_W3_OBSTRUCTED",
    "NON_RESTRICTED_W3_LIFTABLE",
    "NON_RESTRICTED_W3_OBSTRUCTED",
}

VALID_BRANCH_BEHAVIORS = {
    "ALL_BRANCHES_LIFT",
    "ALL_BRANCHES_OBSTRUCTED",
    "BRANCH_DEPENDENT_LIFTS",
}

VALID_MECHANISMS = {
    "ORTHOGONAL_FORM_INTEGRAL_LATTICE",
    "ALTERNATING_FORM_OCTONION_DERIVATION_LATTICE",
}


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


def validate_w3_row(row, diag_by_id):
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    rid = row.get("id")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id"
    rid = rid.strip()

    regime = row.get("w3Regime")
    if regime not in VALID_W3_REGIMES:
        return None, f"Invalid w3Regime: {regime!r}"

    lift = row.get("w3Lift")
    if not isinstance(lift, bool):
        return None, f"w3Lift must be bool, got {lift!r}"

    h3_rank = row.get("w3H3Rank")
    if isinstance(h3_rank, bool) or not isinstance(h3_rank, int) or h3_rank < 0:
        return None, f"Invalid w3H3Rank: {h3_rank!r}"

    behavior = row.get("w3BranchBehavior")
    if behavior not in VALID_BRANCH_BEHAVIORS:
        return None, f"Invalid w3BranchBehavior: {behavior!r}"

    lift_branches = row.get("w3LiftableBranchCount")
    tested_branches = row.get("w3BranchCount")
    if isinstance(lift_branches, bool) or not isinstance(lift_branches, int) or lift_branches < 0:
        return None, f"Invalid w3LiftableBranchCount: {lift_branches!r}"
    if isinstance(tested_branches, bool) or not isinstance(tested_branches, int) or tested_branches <= 0:
        return None, f"Invalid w3BranchCount: {tested_branches!r}"

    witness_ok = row.get("w3WitnessVerifiedMod8")
    if not isinstance(witness_ok, bool):
        return None, f"w3WitnessVerifiedMod8 must be bool, got {witness_ok!r}"

    # Mathematical consistency gates
    if regime.endswith("_OBSTRUCTED"):
        if lift is not False or h3_rank == 0 or lift_branches != 0 or witness_ok is not False:
            return None, f"Contradiction on obstructed regime {regime}"
    else:
        if lift is not True or h3_rank != 0 or lift_branches <= 0 or witness_ok is not True:
            return None, f"Contradiction on liftable regime {regime}"

    # Optional 1-to-1 join with nonrestr_mod4_diagnostic.json (mandatory for NON_RESTRICTED_W3_*)
    diag = diag_by_id.get(rid)
    failure_dim = None
    mechanism = None
    form_type = None
    survival_status = None
    if regime.startswith("NON_RESTRICTED_"):
        if diag is None:
            return None, f"Missing nonrestr_mod4_diagnostic entry for {rid}"
        rf = diag.get("restrictedness_failure", {})
        bf = diag.get("bilinear_form_analysis", {})
        fc = diag.get("lift_forcing_classification", {})
        wo = diag.get("w3_mod8_outcome", {})
        failure_dim = rf.get("exact_failure_dim")
        if isinstance(failure_dim, bool) or not isinstance(failure_dim, int) or failure_dim <= 0:
            return None, f"Invalid nonrestr exact_failure_dim on {rid}: {failure_dim!r}"
        mechanism = fc.get("mechanism")
        if mechanism not in VALID_MECHANISMS:
            return None, f"Invalid nonrestr mechanism on {rid}: {mechanism!r}"
        form_type = bf.get("form_type")
        if not isinstance(form_type, str) or not form_type:
            return None, f"Invalid nonrestr form_type on {rid}"
        survival_status = wo.get("w3_survival_status")
        if wo.get("survives_mod_8") != lift or wo.get("w3Regime") != regime:
            return None, f"Diagnostic/sweep mismatch on {rid}"

    clean = {
        "id": rid,
        "d": int(row["d"]),
        "w2_regime": row.get("w2Regime"),
        "w3_lift": lift,
        "w3_h3_rank": h3_rank,
        "w3_regime": regime,
        "w3_branch_behavior": behavior,
        "w3_liftable_branches": lift_branches,
        "w3_tested_branches": tested_branches,
        "w3_total_h2_branches": str(row.get("w3TotalH2Branches", tested_branches)),
        "w3_enumeration_mode": row.get("w3EnumerationMode"),
        "w3_witness_verified_mod8": witness_ok,
        "nonrestr_failure_dim": failure_dim,
        "nonrestr_mechanism": mechanism,
        "nonrestr_form_type": form_type,
        "nonrestr_survival_status": survival_status,
    }
    return clean, None


def build_croissant(sidecar_summary):
    files_meta = []
    for fname, desc, enc_fmt in [
        ("results_04_w3_lift_sweep.json", "Full W_3(F_2) = Z/8Z mod-8 skew-symmetric Jacobi lift sweep across all 24 W_2 survivors", "application/json"),
        ("nonrestr_mod4_diagnostic.json", "Exact restrictedness-failure, bilinear-form, and lift-forcing diagnostic across all 15 non-restricted W_2/W_3 survivors", "application/json"),
        ("w3_lift_sidecar_clean.json", "Validated 1-to-1 merged W_3 liftability and non-restricted diagnostic JSON sidecar keyed by canonical record ID", "application/json"),
        ("w3_lift_sidecar_clean.tsv", "Pure-ASCII 11-column TSV sidecar left-joined by build_cloudflare_site.rs", "text/tab-separated-values"),
        ("w3_summary.md", "Technical summary of Part A (W_3 mod-8 lift sweep) and Part B (15 non-restricted diagnostic)", "text/markdown"),
    ]:
        p = WAVE_DIR / fname
        files_meta.append({
            "@type": "cr:FileObject",
            "@id": fname,
            "name": fname,
            "description": desc,
            "contentUrl": f"https://char2-lie-db.pages.dev/w3_mod8_lift_wave/{fname}",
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
        "name": "W_3(F_2) = Z/8Z Mod-8 Skew-Symmetric Jacobi Lift Sweep & Non-Restricted Diagnostic Dataset",
        "alternateName": "char2_lie_hunter_w3_mod8_lift_wave_v1",
        "description": (
            "Exact second-order Witt-3 (W_3(F_2) = Z/8Z) skew-symmetric Jacobi liftability sweep and "
            "quadratic Bockstein-Nijenhuis-Richardson obstruction analysis across all 24 W_2(F_2) survivors "
            "(8 CHEVALLEY_W3_LIFTABLE, 1 CHEVALLEY_W3_OBSTRUCTED [Chev_D5_prime_d44, 0/1024 exhaustive], "
            "15 NON_RESTRICTED_W3_LIFTABLE with 23/23 explicit mod-8 witnesses verified), paired 1-to-1 with "
            "exact restrictedness-failure and invariant bilinear-form diagnostics (11 orthogonal non-alternating "
            "integral lattices + 4 alternating octonion-derivation lattices; 0 genuine Cartan/divided-power)."
        ),
        "version": "1.0.0",
        "dateCreated": "2026-12-15",
        "datePublished": "2026-12-16",
        "inLanguage": "en",
        "isAccessibleForFree": True,
        "url": "https://char2-lie-db.pages.dev/w3_mod8_lift_wave/w3_lift_croissant.json",
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "creator": {
            "@type": "sc:Person",
            "name": "Steven Lane Craighead",
            "url": "https://char2-lie-db.pages.dev",
        },
        "distribution": files_meta,
        "variableMeasured": [
            "w3_lift",
            "w3_h3_rank",
            "w3_regime",
            "w3_branch_behavior",
            "w3_liftable_branches",
            "w3_tested_branches",
            "w3_witness_verified_mod8",
            "nonrestr_failure_dim",
            "nonrestr_mechanism",
            "nonrestr_form_type",
        ],
        "summary": sidecar_summary,
    }


def main():
    sweep = json.load(open(SWEEP_PATH, "r", encoding="utf-8"))
    diag = json.load(open(DIAG_PATH, "r", encoding="utf-8"))
    diag_by_id = {r["id"]: r for r in diag.get("records", [])}
    catalog_ids = load_catalog_ids(CATALOG_PATH)

    clean_map = {}
    rejects = []
    regime_counts = {}
    mechanism_counts = {}
    matched = 0
    unmatched = 0

    for idx, row in enumerate(sweep.get("records", [])):
        clean, err = validate_w3_row(row, diag_by_id)
        if err is not None:
            rejects.append({"index": idx, "reason": err, "raw": row})
            continue
        rid = clean["id"]
        if rid in clean_map:
            rejects.append({"index": idx, "reason": f"Duplicate id: {rid}", "raw": row})
            continue
        clean_map[rid] = clean
        reg = clean["w3_regime"]
        regime_counts[reg] = regime_counts.get(reg, 0) + 1
        mech = clean["nonrestr_mechanism"]
        if mech:
            mechanism_counts[mech] = mechanism_counts.get(mech, 0) + 1
        if catalog_ids:
            if rid in catalog_ids:
                matched += 1
            else:
                unmatched += 1

    assert len(rejects) == 0, f"Unexpected W_3 sidecar rejects: {rejects}"
    assert len(clean_map) == 24, f"Expected 24 W_3 sidecar rows, got {len(clean_map)}"
    assert matched == 24 and unmatched == 0, f"Expected 24/24 canonical ID matches, got matched={matched}, unmatched={unmatched}"

    summary = {
        "total_valid": len(clean_map),
        "total_rejected": len(rejects),
        "matched_canonical_ids": matched,
        "unmatched_ids": unmatched,
        "w3_regime_counts": dict(sorted(regime_counts.items())),
        "nonrestr_mechanism_counts": dict(sorted(mechanism_counts.items())),
    }

    sidecar_payload = {
        "schema_version": "w3_lift_sidecar_v1",
        "source_files": [SWEEP_PATH.name, DIAG_PATH.name],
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
        "w3_lift",
        "w3_h3_rank",
        "w3_regime",
        "w3_branch_behavior",
        "w3_liftable_branches",
        "w3_tested_branches",
        "w3_witness_verified_mod8",
        "nonrestr_failure_dim",
        "nonrestr_mechanism",
        "nonrestr_form_type",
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
            fmt_opt(rec["w3_lift"]),
            fmt_opt(rec["w3_h3_rank"]),
            fmt_opt(rec["w3_regime"]),
            fmt_opt(rec["w3_branch_behavior"]),
            fmt_opt(rec["w3_liftable_branches"]),
            fmt_opt(rec["w3_tested_branches"]),
            fmt_opt(rec["w3_witness_verified_mod8"]),
            fmt_opt(rec["nonrestr_failure_dim"]),
            fmt_opt(rec["nonrestr_mechanism"]),
            fmt_opt(rec["nonrestr_form_type"]),
        ]))
    write_atomic_ascii(OUT_SIDECAR_TSV, "\n".join(tsv_lines) + "\n")

    croissant = build_croissant(summary)
    write_atomic_ascii(
        OUT_CROISSANT,
        json.dumps(croissant, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )

    sha_targets = [
        "results_04_w3_lift_sweep.json",
        "nonrestr_mod4_diagnostic.json",
        "w3_summary.md",
        "w3_lift_sidecar_clean.json",
        "w3_lift_sidecar_clean.tsv",
        "w3_lift_sidecar_rejects.jsonl",
        "w3_lift_croissant.json",
        "merge_w3_sidecar.py",
    ]
    sha_lines = [f"{sha256_file(WAVE_DIR / name)}  {name}" for name in sha_targets]
    write_atomic_ascii(OUT_SHA256, "\n".join(sha_lines) + "\n")

    print("W_3 sidecar validated & generated:")
    print(f"  Valid records      : {len(clean_map)} / 24 (matched canonical IDs: {matched})")
    print(f"  Quarantined rejects: {len(rejects)}")
    print(f"  Regime counts      : {json.dumps(regime_counts, sort_keys=True)}")
    print(f"  Mechanism counts   : {json.dumps(mechanism_counts, sort_keys=True)}")


if __name__ == "__main__":
    main()
