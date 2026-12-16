#!/usr/bin/env python3
"""
Red-Team / Truthmode Sidecar Validator and Left-Join Preprocessor
=================================================================

WHY THIS EXISTS (DEVIL'S ADVOCATE):
Naive catalog joins fail in five predictable ways on multi-wave pipelines:
  1. Schema drift: an agy run emits a dict keyed by ID instead of a list of
     records (or vice versa), causing a silent 0-row join in Rust.
  2. Mathematical contradiction: a buggy solver logs w2_jacobi_liftable=True
     alongside lift_regime="OBSTRUCTED_W2_JACOBI" or a negative Bockstein rank.
     If left-joined unverified, corrupted invariants propagate to Cloudflare.
  3. Non-ASCII byte injection: stray UTF-8 dashes or math symbols break strict
     7-bit ASCII dist/ assets (prior 0xE2 regression in lie_fold_studio.html).
  4. Crash-on-bad-row: a single malformed entry aborts the entire merge instead
     of quarantining the bad row and reporting exact counts.
  5. Cross-wave overwrite regression: merging a higher-dimension wave
     (64 <= d <= 126) accidentally overwrites or drops existing d <= 63 rows.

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
  - Extension wave rows (results_d64_126_w2_lift_sweep.json) MUST satisfy
    64 <= d <= 126, MUST NOT overwrite or drop any existing d <= 63 row or any
    previously evaluated row, and may only append new 64 <= d <= 126 IDs or
    upgrade existing 64 <= d <= 126 SKIPPED_DIM_CAP placeholders.

OPERATIONAL SAFEGUARDS:
  - Read-only against canonical_master_catalog.json (never mutated).
  - Atomic writes with flush() + os.fsync() + os.replace() + dir fsync.
  - Quarantines every rejected record into w2_lift_sidecar_rejects.jsonl.
  - Reports Peak RSS (VmHWM) and enforces < 256 MiB guardrail.
"""

import json
import os
import re
import sys

REPO_DIR = os.path.expanduser("~/rust_projects/char2_lie_hunter")
WAVE_DIR = os.path.join(REPO_DIR, "w2_lift_wave")
CATALOG_PATH = os.path.join(REPO_DIR, "canonical_catalog", "canonical_master_catalog.json")
SWEEP_PATH = os.path.join(WAVE_DIR, "results_03_lift_sweep.json")
EXT_D64_126_PATH = os.path.join(WAVE_DIR, "results_d64_126_w2_lift_sweep.json")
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

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def peak_rss_mib():
    """Read Linux process VmHWM (Peak RSS) in MiB."""
    try:
        with open("/proc/self/status", "r", encoding="ascii") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1]) / 1024.0
    except OSError:
        pass
    return 0.0


def fsync_dir(dir_path):
    """Fsync parent directory after atomic os.replace()."""
    fd = os.open(dir_path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_atomic_ascii(path, text):
    """Write strict 7-bit ASCII atomically with flush + os.fsync() + dir fsync."""
    encoded = text.encode("ascii")
    tmp_path = path + ".tmp"
    with open(tmp_path, "wb") as f:
        f.write(encoded)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_path, path)
    fsync_dir(os.path.dirname(os.path.abspath(path)))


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


def load_json_records(path):
    """Normalize a sweep JSON payload into a list of raw records."""
    with open(path, "r", encoding="utf-8") as f:
        payload = json.load(f)
    if isinstance(payload, list):
        return payload
    if isinstance(payload, dict):
        if "records" in payload and isinstance(payload["records"], list):
            return payload["records"]
        if "results" in payload and isinstance(payload["results"], list):
            return payload["results"]
        normalized = []
        for k, v in payload.items():
            if isinstance(v, dict):
                item = dict(v)
                item.setdefault("id", k)
                normalized.append(item)
        return normalized
    raise ValueError("Unsupported top-level JSON type in %s" % path)


def load_raw_sweep():
    """Load results_03_lift_sweep.json, falling back to checkpoint JSONL if needed."""
    if os.path.exists(SWEEP_PATH):
        return load_json_records(SWEEP_PATH), SWEEP_PATH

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


def validate_row(row, require_d64_126=False):
    """Validate schema and mathematical consistency. Returns (clean_dict, error_reason)."""
    if not isinstance(row, dict):
        return None, "Row is not a JSON object"
    if "_corrupt_line" in row:
        return None, "Corrupt JSONL line %s: %s" % (row["_corrupt_line"], row.get("_error"))

    rid = row.get("id") or row.get("record_id") or row.get("name")
    if not isinstance(rid, str) or not rid.strip():
        return None, "Missing string id/record_id"
    rid = rid.strip()

    regime = row.get("lift_regime") if "lift_regime" in row else row.get("w2Regime")
    if regime not in VALID_REGIMES:
        return None, "Invalid lift_regime: %r" % (regime,)

    liftable = row.get("w2_jacobi_liftable") if "w2_jacobi_liftable" in row else row.get("w2Lift")
    if liftable is not None and not isinstance(liftable, bool):
        return None, "w2_jacobi_liftable must be bool or null"

    rank = row.get("h3_bockstein_rank") if "h3_bockstein_rank" in row else row.get("w2H3Rank")
    if rank is not None and (isinstance(rank, bool) or not isinstance(rank, int) or rank < 0):
        return None, "h3_bockstein_rank must be non-negative int or null"

    restricted = (
        row.get("is_restricted_p2") if "is_restricted_p2" in row else row.get("isRestrictedP2")
    )
    if restricted is not None and not isinstance(restricted, bool):
        return None, "is_restricted_p2 must be bool or null"

    # Cross-check camelCase vs snake_case mirrors if both are present
    if "w2Lift" in row and "w2_jacobi_liftable" in row and row["w2Lift"] != row["w2_jacobi_liftable"]:
        return None, "Mismatch between w2Lift and w2_jacobi_liftable"
    if "w2H3Rank" in row and "h3_bockstein_rank" in row and row["w2H3Rank"] != row["h3_bockstein_rank"]:
        return None, "Mismatch between w2H3Rank and h3_bockstein_rank"
    if "w2Regime" in row and "lift_regime" in row and row["w2Regime"] != row["lift_regime"]:
        return None, "Mismatch between w2Regime and lift_regime"
    if "isRestrictedP2" in row and "is_restricted_p2" in row and row["isRestrictedP2"] != row["is_restricted_p2"]:
        return None, "Mismatch between isRestrictedP2 and is_restricted_p2"

    # Mathematical invariant consistency gates
    if regime == "OBSTRUCTED_W2_JACOBI" and liftable is not False:
        return None, "Contradiction: OBSTRUCTED_W2_JACOBI requires w2_jacobi_liftable=False"
    if regime in ("CHEVALLEY_LIFTABLE", "NON_RESTRICTED_LIFTABLE") and liftable is not True:
        return None, "Contradiction: %s requires w2_jacobi_liftable=True" % (regime,)
    if regime == "CHEVALLEY_LIFTABLE" and restricted is not True:
        return None, "Contradiction: CHEVALLEY_LIFTABLE requires is_restricted_p2=True"
    if regime == "NON_RESTRICTED_LIFTABLE" and restricted is not False:
        return None, "Contradiction: NON_RESTRICTED_LIFTABLE requires is_restricted_p2=False"
    if regime in ("SKIPPED_NO_TENSOR", "SKIPPED_DIM_CAP", "TIMEOUT_EXCEEDED") and liftable is True:
        return None, "Contradiction: %s cannot have w2_jacobi_liftable=True" % (regime,)

    if require_d64_126:
        dim = row.get("d")
        if isinstance(dim, bool) or not isinstance(dim, int) or not (64 <= dim <= 126):
            return None, "Extension row dimension out of 64..126 bounds: %r" % (dim,)
        if liftable is True:
            sha = row.get("w2WitnessSha256")
            if not isinstance(sha, str) or not HEX64_RE.match(sha):
                return None, "Liftable d64_126 row missing valid 64-hex w2WitnessSha256"
            if row.get("w2WitnessVerifiedRust") is not True:
                return None, "Liftable d64_126 row missing w2WitnessVerifiedRust=True"
            if row.get("w2WitnessPythonCrossVerified") is not True:
                return None, "Liftable d64_126 row missing w2WitnessPythonCrossVerified=True"
            branches = row.get("w2BranchCount")
            if isinstance(branches, bool) or not isinstance(branches, int) or branches <= 0:
                return None, "Liftable d64_126 row requires positive integer w2BranchCount"

    clean = {
        "id": rid,
        "w2_jacobi_liftable": liftable,
        "h3_bockstein_rank": rank,
        "is_restricted_p2": restricted,
        "lift_regime": regime,
    }
    elapsed = row.get("elapsed_ms") if "elapsed_ms" in row else row.get("runtime_ms")
    if isinstance(elapsed, int) and not isinstance(elapsed, bool):
        clean["elapsed_ms"] = elapsed
    if require_d64_126:
        if isinstance(row.get("w2BranchCount"), int) and not isinstance(row.get("w2BranchCount"), bool):
            clean["w2_branch_count"] = row["w2BranchCount"]
        if isinstance(row.get("w2WitnessSha256"), str):
            clean["w2_witness_sha256"] = row["w2WitnessSha256"]

    return clean, None


def main():
    try:
        raw_rows, src_path = load_raw_sweep()
    except Exception as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        sys.exit(1)

    catalog_ids = load_catalog_ids(CATALOG_PATH)
    clean_map = {}
    base_dims = {}
    d_le_63_snapshot = {}
    rejects = []
    regime_counts = {}
    matched_catalog = 0
    unmatched_catalog = 0

    # 1. Load and validate base wave (results_03_lift_sweep.json)
    for idx, row in enumerate(raw_rows):
        try:
            clean, err = validate_row(row, require_d64_126=False)
        except Exception as exc:
            clean, err = None, "Unhandled validation error: %s" % exc

        if err is not None:
            rejects.append({"source": os.path.basename(src_path), "index": idx, "reason": err, "raw": row})
            continue

        rid = clean["id"]
        if rid in clean_map:
            rejects.append({
                "source": os.path.basename(src_path),
                "index": idx,
                "reason": "Duplicate record id: %s" % rid,
                "raw": row,
            })
            continue

        clean_map[rid] = clean
        dim = row.get("d") if isinstance(row, dict) else None
        if isinstance(dim, int) and not isinstance(dim, bool):
            base_dims[rid] = dim
            if dim <= 63:
                d_le_63_snapshot[rid] = dict(clean)

        reg = clean["lift_regime"]
        regime_counts[reg] = regime_counts.get(reg, 0) + 1
        if catalog_ids:
            if rid in catalog_ids:
                matched_catalog += 1
            else:
                unmatched_catalog += 1

    base_total = len(clean_map)
    ext_sources = []
    d64_126_appended = 0
    d64_126_upgraded = 0

    # 2. Append/merge 64 <= d <= 126 wave without overwriting or dropping any d <= 63 row
    if os.path.exists(EXT_D64_126_PATH):
        ext_rows = load_json_records(EXT_D64_126_PATH)
        ext_sources.append(os.path.basename(EXT_D64_126_PATH))
        ext_seen = set()

        for idx, row in enumerate(ext_rows):
            try:
                clean, err = validate_row(row, require_d64_126=True)
            except Exception as exc:
                clean, err = None, "Unhandled d64_126 validation error: %s" % exc

            if err is not None:
                rejects.append({
                    "source": os.path.basename(EXT_D64_126_PATH),
                    "index": idx,
                    "reason": err,
                    "raw": row,
                })
                continue

            rid = clean["id"]
            if rid in ext_seen:
                rejects.append({
                    "source": os.path.basename(EXT_D64_126_PATH),
                    "index": idx,
                    "reason": "Duplicate record id inside d64_126 extension: %s" % rid,
                    "raw": row,
                })
                continue
            ext_seen.add(rid)

            if rid in clean_map:
                # Hard protection: NEVER overwrite d <= 63 or any previously evaluated row
                prev_dim = base_dims.get(rid)
                prev_reg = clean_map[rid]["lift_regime"]
                if rid in d_le_63_snapshot or (prev_dim is not None and prev_dim <= 63):
                    rejects.append({
                        "source": os.path.basename(EXT_D64_126_PATH),
                        "index": idx,
                        "reason": "Blocked overwrite of existing d <= 63 row: %s" % rid,
                        "raw": row,
                    })
                    continue
                if prev_reg != "SKIPPED_DIM_CAP":
                    rejects.append({
                        "source": os.path.basename(EXT_D64_126_PATH),
                        "index": idx,
                        "reason": "Blocked overwrite of existing non-SKIPPED_DIM_CAP row (%s): %s" % (prev_reg, rid),
                        "raw": row,
                    })
                    continue

                # Upgrade existing 64 <= d <= 126 SKIPPED_DIM_CAP placeholder
                regime_counts[prev_reg] -= 1
                if regime_counts[prev_reg] == 0:
                    del regime_counts[prev_reg]
                clean_map[rid] = clean
                new_reg = clean["lift_regime"]
                regime_counts[new_reg] = regime_counts.get(new_reg, 0) + 1
                d64_126_upgraded += 1
            else:
                # Append brand-new 64 <= d <= 126 record
                clean_map[rid] = clean
                new_reg = clean["lift_regime"]
                regime_counts[new_reg] = regime_counts.get(new_reg, 0) + 1
                d64_126_appended += 1
                if catalog_ids:
                    if rid in catalog_ids:
                        matched_catalog += 1
                    else:
                        unmatched_catalog += 1

    # 3. Hard invariant verification: 100% of existing d <= 63 rows preserved verbatim
    for rid, orig_rec in d_le_63_snapshot.items():
        if rid not in clean_map:
            raise AssertionError("FATAL: Existing d <= 63 row dropped during merge: %s" % rid)
        if clean_map[rid] != orig_rec:
            raise AssertionError("FATAL: Existing d <= 63 row modified during merge: %s" % rid)
    if len(clean_map) != base_total + d64_126_appended:
        raise AssertionError("FATAL: Unexpected total row count after merge")

    sidecar_payload = {
        "schema_version": "w2_lift_sidecar_v1",
        "source_file": os.path.basename(src_path),
        "extension_source_files": ext_sources,
        "base_total_valid": base_total,
        "preserved_d_le_63_rows": len(d_le_63_snapshot),
        "d64_126_appended": d64_126_appended,
        "d64_126_upgraded_from_dim_cap": d64_126_upgraded,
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

    rss_mib = peak_rss_mib()
    if rss_mib >= 256.0:
        raise AssertionError("Peak RSS guardrail exceeded: %.2f MiB >= 256.00 MiB" % rss_mib)

    print("Base source:", src_path)
    print("Extension sources:", ext_sources)
    print("Preserved d <= 63 rows (100% verbatim):", len(d_le_63_snapshot))
    print("d64_126 appended:", d64_126_appended, "upgraded from SKIPPED_DIM_CAP:", d64_126_upgraded)
    print("Valid sidecar records:", len(clean_map))
    print("Quarantined rejects:", len(rejects))
    if catalog_ids:
        print("Matched canonical_master_catalog IDs:", matched_catalog, "Unmatched:", unmatched_catalog)
    print("Regime breakdown:", json.dumps(regime_counts, sort_keys=True))
    print("Peak RSS (VmHWM): %.2f MiB (< 256.00 MiB)" % rss_mib)
    print("Wrote:", OUT_SIDECAR)
    print("Wrote:", OUT_TSV)
    print("Reject log:", OUT_REJECTS)


if __name__ == "__main__":
    main()
