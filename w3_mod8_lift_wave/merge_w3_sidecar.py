#!/usr/bin/env python3
"""
Red-Team / Truthmode W_3(F_2) = Z/8Z Sidecar Validator & Left-Join Preprocessor
===============================================================================
Mirrors w2_lift_wave/merge_w2_sidecar.py 1-to-1 for the W_3 = Z/8Z lift sweep
(results_04_w3_lift_sweep.json), the 64 <= d <= 126 extension wave
(results_d64_126_w3_lift_sweep.json), and the 15-algebra non-restricted mod-4
diagnostic (nonrestr_mod4_diagnostic.json).

Operational & Mathematical Safeguards:
  - Strictly READ-ONLY against canonical_catalog/canonical_master_catalog.json
    and results_04_w3_lift_sweep.json.
  - Validates 1-to-1 ID match against canonical_master_catalog.json (25/25).
  - Hard non-overwrite assertion: 100% of existing d <= 63 rows (24/24) are
    preserved verbatim; extension rows MUST satisfy 64 <= d <= 126 and may
    never overwrite or drop any existing row.
  - Enforces mathematical consistency gates between w3Regime, w3Lift, w3H3Rank,
    w3WitnessVerifiedMod8, and nonrestr_mod4_diagnostic.json (15/15).
  - Emits strict 7-bit ASCII JSON, TSV, Croissant 1.0 JSON-LD, and SHA256SUMS.txt
    via atomic .tmp + flush + fsync + os.replace + dir fsync.
  - Reports Peak RSS (VmHWM) and enforces < 256 MiB guardrail.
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
EXT_D64_126_PATH = WAVE_DIR / "results_d64_126_w3_lift_sweep.json"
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


def peak_rss_mib() -> float:
    try:
        with open("/proc/self/status", "r", encoding="ascii") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) / 1024.0
    except OSError:
        pass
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
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    ids = set()
    for row in list(data.get("records", [])) + list(data.get("procedural_and_metadata_records", [])):
        if isinstance(row, dict):
            rid = row.get("id")
            if isinstance(rid, str) and rid.strip():
                ids.add(rid.strip())
    return ids


def validate_w3_row(row, diag_by_id, require_d64_126: bool = False):
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    rid = row.get("id")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id"
    rid = rid.strip()

    dim = row.get("d")
    if isinstance(dim, bool) or not isinstance(dim, int) or dim <= 0:
        return None, f"Invalid dimension d: {dim!r}"
    if require_d64_126 and not (64 <= dim <= 126):
        return None, f"Extension row dimension out of 64..126 bounds: {dim!r}"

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
    if lift_branches > tested_branches:
        return None, f"w3LiftableBranchCount ({lift_branches}) > w3BranchCount ({tested_branches})"

    witness_ok = row.get("w3WitnessVerifiedMod8")
    if not isinstance(witness_ok, bool):
        return None, f"w3WitnessVerifiedMod8 must be bool, got {witness_ok!r}"

    # Mathematical consistency gates
    if regime.endswith("_OBSTRUCTED"):
        if lift is not False or h3_rank == 0 or lift_branches != 0 or witness_ok is not False:
            return None, f"Contradiction on obstructed regime {regime}"
        if behavior != "ALL_BRANCHES_OBSTRUCTED":
            return None, f"Obstructed regime requires ALL_BRANCHES_OBSTRUCTED, got {behavior!r}"
        if require_d64_126 and row.get("w3ObstructionPythonDualVerified") is not True:
            return None, f"Extension obstructed row {rid} missing w3ObstructionPythonDualVerified=True"
    else:
        if lift is not True or h3_rank != 0 or lift_branches <= 0 or witness_ok is not True:
            return None, f"Contradiction on liftable regime {regime}"
        if require_d64_126 and row.get("w3WitnessPythonCrossVerified") is not True:
            return None, f"Extension liftable row {rid} missing w3WitnessPythonCrossVerified=True"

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
        "d": dim,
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
    file_specs = [
        ("results_04_w3_lift_sweep.json", "Full W_3(F_2) = Z/8Z mod-8 skew-symmetric Jacobi lift sweep across all 24 d <= 63 W_2 survivors", "application/json"),
        ("results_d64_126_w3_lift_sweep.json", "Extension W_3(F_2) = Z/8Z mod-8 lift sweep across 64 <= d <= 126 W_2 survivors (DESUP_NEW_ORD_d90_NEW_CSUP-058: CHEVALLEY_W3_OBSTRUCTED, 0/16384 branches)", "application/json"),
        ("w3_d64_126_witnesses_mod8.json", "Explicit mod-8 witness archive for 64 <= d <= 126 W_3 survivors (0 survivors; tower terminates at W_3)", "application/json"),
        ("w3_d64_126_summary.md", "Technical summary of the 64 <= d <= 126 W_3(F_2) = Z/8Z lift sweep and dual-verified obstruction proof", "text/markdown"),
        ("nonrestr_mod4_diagnostic.json", "Exact restrictedness-failure, bilinear-form, and lift-forcing diagnostic across all 15 non-restricted W_2/W_3 survivors", "application/json"),
        ("w3_lift_sidecar_clean.json", "Validated 1-to-1 merged W_3 liftability and non-restricted diagnostic JSON sidecar keyed by canonical record ID (25 rows across 3 <= d <= 126)", "application/json"),
        ("w3_lift_sidecar_clean.tsv", "Pure-ASCII 11-column TSV sidecar left-joined by build_cloudflare_site.rs (25 rows across 3 <= d <= 126)", "text/tab-separated-values"),
        ("w3_summary.md", "Technical summary of Part A (W_3 mod-8 lift sweep, d <= 63) and Part B (15 non-restricted diagnostic)", "text/markdown"),
    ]
    for fname, desc, enc_fmt in file_specs:
        p = WAVE_DIR / fname
        if not p.exists():
            continue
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
        "alternateName": "char2_lie_hunter_w3_mod8_lift_wave_v1_1",
        "description": (
            "Exact second-order Witt-3 (W_3(F_2) = Z/8Z) skew-symmetric Jacobi liftability sweep and "
            "quadratic Bockstein-Nijenhuis-Richardson obstruction analysis across all 25 W_2(F_2) survivors "
            "for 3 <= d <= 126 (8 CHEVALLEY_W3_LIFTABLE, 2 CHEVALLEY_W3_OBSTRUCTED "
            "[Chev_D5_prime_d44 (0/1024 exhaustive) and DESUP_NEW_ORD_d90_NEW_CSUP-058 (0/16384 exhaustive)], "
            "15 NON_RESTRICTED_W3_LIFTABLE with 23/23 explicit mod-8 witnesses verified), paired 1-to-1 with "
            "exact restrictedness-failure and invariant bilinear-form diagnostics (11 orthogonal non-alternating "
            "integral lattices + 4 alternating octonion-derivation lattices; 0 genuine Cartan/divided-power)."
        ),
        "version": "1.1.0",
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
    with open(SWEEP_PATH, "r", encoding="utf-8") as f:
        sweep = json.load(f)
    with open(DIAG_PATH, "r", encoding="utf-8") as f:
        diag = json.load(f)
    diag_by_id = {r["id"]: r for r in diag.get("records", [])}
    catalog_ids = load_catalog_ids(CATALOG_PATH)

    clean_map = {}
    d_le_63_snapshot = {}
    rejects = []
    regime_counts = {}
    mechanism_counts = {}
    matched = 0
    unmatched = 0

    # 1. Load and validate base wave (d <= 63)
    for idx, row in enumerate(sweep.get("records", [])):
        clean, err = validate_w3_row(row, diag_by_id, require_d64_126=False)
        if err is not None:
            rejects.append({"source": SWEEP_PATH.name, "index": idx, "reason": err, "raw": row})
            continue
        rid = clean["id"]
        if rid in clean_map:
            rejects.append({"source": SWEEP_PATH.name, "index": idx, "reason": f"Duplicate id: {rid}", "raw": row})
            continue
        clean_map[rid] = clean
        if clean["d"] <= 63:
            d_le_63_snapshot[rid] = dict(clean)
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

    base_total = len(clean_map)
    ext_sources = []
    d64_126_appended = 0

    # 2. Non-destructive append/merge of 64 <= d <= 126 wave
    if EXT_D64_126_PATH.exists():
        with open(EXT_D64_126_PATH, "r", encoding="utf-8") as f:
            ext_sweep = json.load(f)
        ext_sources.append(EXT_D64_126_PATH.name)
        ext_seen = set()

        for idx, row in enumerate(ext_sweep.get("records", [])):
            clean, err = validate_w3_row(row, diag_by_id, require_d64_126=True)
            if err is not None:
                rejects.append({"source": EXT_D64_126_PATH.name, "index": idx, "reason": err, "raw": row})
                continue
            rid = clean["id"]
            if rid in ext_seen:
                rejects.append({
                    "source": EXT_D64_126_PATH.name,
                    "index": idx,
                    "reason": f"Duplicate id inside d64_126 extension: {rid}",
                    "raw": row,
                })
                continue
            ext_seen.add(rid)

            if rid in clean_map:
                rejects.append({
                    "source": EXT_D64_126_PATH.name,
                    "index": idx,
                    "reason": f"Blocked overwrite of existing W_3 row: {rid}",
                    "raw": row,
                })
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
            d64_126_appended += 1

    # 3. Hard invariant verification: 100% of existing d <= 63 rows preserved verbatim
    for rid, orig_rec in d_le_63_snapshot.items():
        if rid not in clean_map:
            raise AssertionError(f"FATAL: Existing d <= 63 row dropped during merge: {rid}")
        if clean_map[rid] != orig_rec:
            raise AssertionError(f"FATAL: Existing d <= 63 row modified during merge: {rid}")

    expected_total = base_total + d64_126_appended
    assert len(rejects) == 0, f"Unexpected W_3 sidecar rejects: {rejects}"
    assert len(d_le_63_snapshot) == 24, f"Expected 24 preserved d <= 63 rows, got {len(d_le_63_snapshot)}"
    assert d64_126_appended == 1, f"Expected 1 appended 64 <= d <= 126 row, got {d64_126_appended}"
    assert len(clean_map) == expected_total == 25, f"Expected 25 W_3 sidecar rows, got {len(clean_map)}"
    assert matched == 25 and unmatched == 0, f"Expected 25/25 canonical ID matches, got matched={matched}, unmatched={unmatched}"

    summary = {
        "base_total_valid": base_total,
        "preserved_d_le_63_rows": len(d_le_63_snapshot),
        "d64_126_appended": d64_126_appended,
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
        "extension_source_files": ext_sources,
        **summary,
        "by_id": dict(sorted(clean_map.items())),
    }
    write_atomic_ascii(
        OUT_SIDECAR_JSON,
        json.dumps(sidecar_payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )
    reject_lines = [json.dumps(r, sort_keys=True, ensure_ascii=True) for r in rejects]
    write_atomic_ascii(OUT_REJECTS, ("\n".join(reject_lines) + "\n") if reject_lines else "")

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
        "results_d64_126_w3_lift_sweep.json",
        "w3_d64_126_witnesses_mod8.json",
        "w3_d64_126_summary.md",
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

    rss_mib = peak_rss_mib()
    if rss_mib >= 256.0:
        raise AssertionError(f"Peak RSS guardrail exceeded: {rss_mib:.2f} MiB >= 256.00 MiB")

    print("W_3 sidecar validated & generated:")
    print(f"  Preserved d <= 63  : {len(d_le_63_snapshot)} / 24 (100% verbatim)")
    print(f"  d64_126 appended   : {d64_126_appended}")
    print(f"  Valid records      : {len(clean_map)} / 25 (matched canonical IDs: {matched})")
    print(f"  Quarantined rejects: {len(rejects)}")
    print(f"  Regime counts      : {json.dumps(regime_counts, sort_keys=True)}")
    print(f"  Mechanism counts   : {json.dumps(mechanism_counts, sort_keys=True)}")
    print(f"  Peak RSS (VmHWM)   : {rss_mib:.2f} MiB (< 256.00 MiB)")


if __name__ == "__main__":
    main()
