#!/usr/bin/env bash
set -euo pipefail
SNAP_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TARGET_ROOT="${1:-/home/stevec/rust_projects/char2_lie_hunter}"
echo "[RESTORE] Verifying golden_glinv_v024_20261205_011117.tar.gz against SHA256SUMS.txt..."
(cd "$SNAP_DIR" && grep "  golden_glinv_v024_20261205_011117.tar.gz$" SHA256SUMS.txt | sha256sum -c -)
echo "[RESTORE] Extracting golden_glinv_v024_20261205_011117.tar.gz into $TARGET_ROOT..."
mkdir -p "$TARGET_ROOT"
tar -xzf "$SNAP_DIR/golden_glinv_v024_20261205_011117.tar.gz" -C "$TARGET_ROOT"
sync
echo "[PASS] Restored golden_glinv_v024_20261205_011117 cleanly to $TARGET_ROOT"
