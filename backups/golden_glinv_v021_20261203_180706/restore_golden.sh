#!/usr/bin/env bash
SNAP_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TARGET_DIR="/home/stevec/rust_projects/char2_lie_hunter"
echo "[RESTORE] Verifying SHA256SUMS.txt in ${SNAP_DIR}..."
(cd "${SNAP_DIR}" && sha256sum -c SHA256SUMS.txt)
cp -a "${SNAP_DIR}/dist/." "${TARGET_DIR}/dist/"
cp -a "${SNAP_DIR}/discoveries/." "${TARGET_DIR}/discoveries/"
echo "[RESTORE OK] Restored golden v0.2.1 state to ${TARGET_DIR}"
