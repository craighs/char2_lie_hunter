#!/usr/bin/env python3
"""
Subtask 03: SparseTriplesU16 Mod-4 Skew-Symmetric Jacobi Liftability Sweep Driver
=================================================================================

Orchestrates compilation and execution of the pure-Rust sparse F_2 elimination
binary `src/bin/w2_lift_sweep.rs` under 2012 iMac / Manjaro hardware guardrails:
  - CARGO_BUILD_JOBS=2
  - RAYON_NUM_THREADS=2
  - MAX_DIM=63 (configurable via --max-dim)
  - PER_ALGEBRA_TIMEOUT_SEC=30 (configurable via --timeout-sec)
  - Incremental checkpointing to w2_lift_wave/results_03_checkpoint.jsonl
    with fsync every 25 records and automatic resume.

Also includes a pure-Python 7-byte header decoder (`decode_packed_ordinary_triples`)
matching `src/catalog_schema.rs` / `src/bin/pack_catalog.rs` for independent
verification.
"""

import argparse
import os
import struct
import subprocess
import sys

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUST_SRC = os.path.join(REPO_DIR, "src", "bin", "w2_lift_sweep.rs")
RUST_BIN = os.path.join(REPO_DIR, "target", "release", "w2_lift_sweep")


def decode_packed_ordinary_triples(encoding, payload):
    """
    Decode a packed binary tensor payload respecting the 7-byte header:
      bytes 0..2 : dimension (u16 LE)
      byte  2    : is_superalgebra (u8, 0 = ordinary, 1 = super)
      bytes 3..7 : count / num_pairs (u32 LE)
    Returns (dimension, triples) or None if missing/empty/truncated/super.
    """
    if encoding == 0 or not payload or len(payload) < 7:
        return None
    dim, is_super, count = struct.unpack_from("<HBI", payload, 0)
    if dim == 0 or is_super != 0:
        return None
    if encoding == 1:
        # DenseBitPackedU32: C(d, 2) little-endian u32 bitmasks
        expected_pairs = dim * (dim - 1) // 2
        if count != expected_pairs or len(payload) < 7 + 4 * count:
            return None
        triples = []
        idx = 0
        for a in range(dim):
            for b in range(a + 1, dim):
                (mask,) = struct.unpack_from("<I", payload, 7 + 4 * idx)
                idx += 1
                while mask:
                    lsb = mask & -mask
                    k = lsb.bit_length() - 1
                    triples.append((a, b, k))
                    mask ^= lsb
        return (dim, triples) if triples else None
    if encoding == 2:
        # SparseTriplesU16: count triples of (i: u16, j: u16, k: u16) LE
        if count == 0 or len(payload) < 7 + 6 * count:
            return None
        triples = []
        for t in range(count):
            i, j, k = struct.unpack_from("<HHH", payload, 7 + 6 * t)
            triples.append((i, j, k))
        return (dim, triples)
    return None


def ensure_rust_binary(rebuild=False):
    needs_build = rebuild or (not os.path.exists(RUST_BIN))
    if not needs_build and os.path.exists(RUST_SRC):
        if os.path.getmtime(RUST_SRC) > os.path.getmtime(RUST_BIN):
            needs_build = True
    if needs_build:
        env = os.environ.copy()
        env["CARGO_BUILD_JOBS"] = "2"
        env["RAYON_NUM_THREADS"] = "2"
        cmd = ["cargo", "build", "--release", "--bin", "w2_lift_sweep"]
        print("[BUILD] Running:", " ".join(cmd), "(CARGO_BUILD_JOBS=2)")
        subprocess.run(cmd, cwd=REPO_DIR, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(
        description="Run the W_2(F_2) mod-4 skew-symmetric Jacobi liftability sweep."
    )
    parser.add_argument("--max-dim", type=int, default=63)
    parser.add_argument("--timeout-sec", type=int, default=30)
    parser.add_argument(
        "--checkpoint",
        default=os.path.join("w2_lift_wave", "results_03_checkpoint.jsonl"),
    )
    parser.add_argument(
        "--out-json",
        default=os.path.join("w2_lift_wave", "results_03_lift_sweep.json"),
    )
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--no-resume", action="store_true")
    parser.add_argument("--rebuild", action="store_true")
    args = parser.parse_args()

    # Quick Python 7-byte header codec self-check
    sample = struct.pack("<HBIHHH", 3, 0, 1, 1, 2, 0)
    assert decode_packed_ordinary_triples(2, sample) == (3, [(1, 2, 0)])
    assert decode_packed_ordinary_triples(2, sample[:5]) is None
    assert decode_packed_ordinary_triples(2, b"") is None

    ensure_rust_binary(rebuild=args.rebuild)

    env = os.environ.copy()
    env["CARGO_BUILD_JOBS"] = "2"
    env["RAYON_NUM_THREADS"] = "2"

    cmd = [
        RUST_BIN,
        "--max-dim",
        str(args.max_dim),
        "--timeout-sec",
        str(args.timeout_sec),
        "--checkpoint",
        args.checkpoint,
        "--out-json",
        args.out_json,
    ]
    if args.self_test:
        cmd.append("--self-test")
    if args.no_resume:
        cmd.append("--no-resume")

    rc = subprocess.run(cmd, cwd=REPO_DIR, env=env).returncode
    sys.exit(rc)


if __name__ == "__main__":
    main()
