#!/usr/bin/env python3
"""
Red-Team / Truthmode Sidecar Validator and Left-Join Preprocessor
=================================================================

WHY THIS EXISTS (DEVIL'S ADVOCATE):
Naive catalog joins fail in four predictable ways on multi-wave pipelines:
  1. Schema drift: an agy run emits a dict keyed by ID instead of a list of
     records (or vice versa), causing a silent 0-row join in Rust.
  2. Mathematical contradiction: a buggy solver logs w2_jacobi_liftable=True
     alongside lift_regime="OBSTRUCTED_W2_JACOBI" or a negative Bockstein rank.
     If left-joined unverified, corrupted invariants propagate to Cloudflare.
  3. Non-ASCII byte injection: stray UTF-8 dashes or math symbols break strict
     7-bit ASCII dist/ assets (prior 0xE2 regression in lie_fold_studio.html).
  4. Crash-on-bad-row: a single malformed entry aborts the entire merge instead
     of quarantining the bad row and reporting exact counts.

MATHEMATICAL INVARIANT CHECKS:
For each F_2 Lie algebra record L tested for a flat skew-symmetric lift to
W_2(F_2) = Z/4Z (linear system A*x = b over F_2):
  - If lift_regime == "OBSTRUCTED_W2_JACOBI", then w2_jacobi_liftable MUST be
    False (non-trivial Bockstein obstruction class in H^3(L, L)).
  - If lift_regime in {"CHEVALLEY_LIFTABLE", "NON_RESTRICTED_LIFTABLE"}, then
    w2_jacobi_liftable MUST be True.
  - If h3_bockstein_rank is not None, it must be a non-negative integer.
  - Skipped/timed-out regimes ("SKIPPED_NO_TENSOR", "SKIPPED_DIM_CAP",
    "TIMEOUT_EXCEEDED") must not falsely claim w2_jacobi_liftable is True.

OPERATIONAL SAFEGUARDS:
  - Read-only against canonical_master_catalog.json (never mutated).
  - Atomic writes with flush() + os.fsync() + os.replace().
  - Quarantines every rejected record into w2_lift_sidecar_rejects.jsonl.
"""

import json
import os
import sys

REPO_DIR = os.path.expanduser("~/rust_projects/char2_lie_hunter")
WAVE_DIR = os.path.join(REPO_DIR, "w2_lift_wave")
CATALOG_PATH = os.path.join(REPO_DIR, "canonical_catalog", "canonical_master_catalog.json")
SWEEP_PATH = os.path.join(WAVE_DIR, "results_03_lift_sweep.json")
CHECKPOINT_PATH = os.path.join(WAVE_DIR, "results_03_checkpoint.jsonl")
OUT_SIDECAR = os.path.join(WAVE_DIR, "w2_lift_sidecar_clean.json")
OUT_TSV = os.path.join(WAVE_DIR, "w2_lift_sidecar_clean.tsv")
OUT_REJECTS = os.path.join(WAVE_DIR, "w2_lift_sidecar_rejects.jsonl")

VALID_REGIMES = {
    "CHEVALLEY_LIFTABLE",
    "OBSTRUCTED_W2_JACOBI",
    "NON_RESTRICTED_LIFTABLE",
    "CORRUPTED_JACOBI",
    "SKIPPED_NO_TENSOR",
    "SKIPPED_DIM_CAP",
    "TIMEOUT_EXCEEDED",
}


def write_atomic_ascii(path, text):
    """Write strict 7-bit ASCII atomically with os.fsync()."""
    encoded = text.encode("ascii")
    tmp_path = path + ".tmp"
    with open(tmp_path, "wb") as f:
        f.write(encoded)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_path, path)


def load_catalog_ids(path):
    """Extract known record IDs from canonical_master_catalog.json without modifying it."""
    if not os.path.exists(path):
        return set()
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    ids = set()
    if isinstance(data, list):
        rows = data
    else:
        rows = list(data.get("records", [])) + list(data.get("procedural_and_metadata_records", []))
    if isinstance(rows, dict):
        return set(rows.keys())
    for row in rows:
        if isinstance(row, dict):
            rid = row.get("id") or row.get("record_id") or row.get("name")
            if isinstance(rid, str) and rid.strip():
                ids.add(rid.strip())
    return ids


def load_raw_sweep():
    """Load results_03_lift_sweep.json, falling back to checkpoint JSONL if needed."""
    if os.path.exists(SWEEP_PATH):
        with open(SWEEP_PATH, "r", encoding="utf-8") as f:
            payload = json.load(f)
        if isinstance(payload, list):
            return payload, SWEEP_PATH
        if isinstance(payload, dict):
            if "records" in payload and isinstance(payload["records"], list):
                return payload["records"], SWEEP_PATH
            if "results" in payload and isinstance(payload["results"], list):
                return payload["results"], SWEEP_PATH
            # Map keyed by record_id -> normalize into list
            normalized = []
            for k, v in payload.items():
                if isinstance(v, dict):
                    item = dict(v)
                    item.setdefault("id", k)
                    normalized.append(item)
            return normalized, SWEEP_PATH
        raise ValueError("Unsupported top-level JSON type in results_03_lift_sweep.json")

    if os.path.exists(CHECKPOINT_PATH):
        rows = []
        with open(CHECKPOINT_PATH, "r", encoding="utf-8") as f:
            for line_no, raw in enumerate(f, start=1):
                raw = raw.strip()
                if not raw:
                    continue
                try:
                    rows.append(json.loads(raw))
                except json.JSONDecodeError as exc:
                    rows.append({"_corrupt_line": line_no, "_error": str(exc)})
        return rows, CHECKPOINT_PATH

    raise FileNotFoundError(
        "Neither results_03_lift_sweep.json nor results_03_checkpoint.jsonl exists yet."
    )


def validate_row(row):
    """Validate schema and mathematical consistency. Returns (clean_dict, error_reason)."""
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    if "_corrupt_line" in row:
        return None, "Corrupt JSONL line %s: %s" % (row["_corrupt_line"], row.get("_error"))

    rid = row.get("id") or row.get("record_id") or row.get("name")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id/record_id"
    rid = rid.strip()

    regime = row.get("lift_regime")
    if regime not in VALID_REGIMES:
        return None, "Invalid lift_regime: %r" % (regime,)

    liftable = row.get("w2_jacobi_liftable")
    if liftable is not None and not isinstance(liftable, bool):
        return None, "w2_jacobi_liftable must be bool or null"

    rank = row.get("h3_bockstein_rank")
    if rank is not None and (isinstance(rank, bool) or not isinstance(rank, int) or rank < 0):
        return None, "h3_bockstein_rank must be non-negative int or null"

    restricted = row.get("is_restricted_p2")
    if restricted is not None and not isinstance(restricted, bool):
        return None, "is_restricted_p2 must be bool or null"

    # Mathematical invariant consistency gates
    if regime == "OBSTRUCTED_W2_JACOBI" and liftable is not False:
        return None, "Contradiction: OBSTRUCTED_W2_JACOBI requires w2_jacobi_liftable=False"
    if regime in ("CHEVALLEY_LIFTABLE", "NON_RESTRICTED_LIFTABLE") and liftable is not True:
        return None, "Contradiction: %s requires w2_jacobi_liftable=True" % (regime,)
    if regime in ("SKIPPED_NO_TENSOR", "SKIPPED_DIM_CAP", "TIMEOUT_EXCEEDED") and liftable is True:
        return None, "Contradiction: %s cannot have w2_jacobi_liftable=True" % (regime,)

    clean = {
        "id": rid,
        "w2_jacobi_liftable": liftable,
        "h3_bockstein_rank": rank,
        "is_restricted_p2": restricted,
        "lift_regime": regime,
    }
    if isinstance(row.get("elapsed_ms"), int) and not isinstance(row.get("elapsed_ms"), bool):
        clean["elapsed_ms"] = row["elapsed_ms"]

    return clean, None


def main():
    try:
        raw_rows, src_path = load_raw_sweep()
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        sys.exit(1)

    catalog_ids = load_catalog_ids(CATALOG_PATH)
    clean_map = {}
    rejects = []
    regime_counts = {}
    matched_catalog = 0
    unmatched_catalog = 0

    for idx, row in enumerate(raw_rows):
        try:
            clean, err = validate_row(row)
        except Exception as exc:
            clean, err = None, "Unhandled validation error: %s" % exc

        if err is not None:
            rejects.append({"index": idx, "reason": err, "raw": row})
            continue

        rid = clean["id"]
        if rid in clean_map:
            rejects.append({"index": idx, "reason": "Duplicate record id: %s" % rid, "raw": row})
            continue

        clean_map[rid] = clean
        reg = clean["lift_regime"]
        regime_counts[reg] = regime_counts.get(reg, 0) + 1
        if catalog_ids:
            if rid in catalog_ids:
                matched_catalog += 1
            else:
                unmatched_catalog += 1

    sidecar_payload = {
        "schema_version": "w2_lift_sidecar_v1",
        "source_file": os.path.basename(src_path),
        "total_valid": len(clean_map),
        "total_rejected": len(rejects),
        "matched_canonical_ids": matched_catalog,
        "unmatched_ids": unmatched_catalog,
        "regime_counts": dict(sorted(regime_counts.items())),
        "by_id": dict(sorted(clean_map.items())),
    }

    write_atomic_ascii(
        OUT_SIDECAR,
        json.dumps(sidecar_payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
    )

    reject_lines = [
        json.dumps(r, sort_keys=True, ensure_ascii=True) for r in rejects
    ]
    write_atomic_ascii(
        OUT_REJECTS,
        ("\n".join(reject_lines) + "\n") if reject_lines else "",
    )

    print("Source:", src_path)
    print("Valid sidecar records:", len(clean_map))
    print("Quarantined rejects:", len(rejects))
    if catalog_ids:
        print("Matched canonical_master_catalog IDs:", matched_catalog, "Unmatched:", unmatched_catalog)
    print("Regime breakdown:", json.dumps(regime_counts, sort_keys=True))
    tsv_lines = ["id\tw2_jacobi_liftable\th3_bockstein_rank\tis_restricted_p2\tlift_regime"]
    for rid, rec in sorted(clean_map.items()):
        def fmt_opt(val):
            if val is None:
                return "null"
            if isinstance(val, bool):
                return "true" if val else "false"
            return str(val)
        tsv_lines.append("\t".join([
            rid.replace("\t", " ").replace("\n", " "),
            fmt_opt(rec["w2_jacobi_liftable"]),
            fmt_opt(rec["h3_bockstein_rank"]),
            fmt_opt(rec["is_restricted_p2"]),
            rec["lift_regime"],
        ]))
    write_atomic_ascii(OUT_TSV, "\n".join(tsv_lines) + "\n")
    print("Wrote:", OUT_SIDECAR)
    print("Wrote:", OUT_TSV)
    print("Reject log:", OUT_REJECTS)


if __name__ == "__main__":
    main()
