#!/usr/bin/env bash
SNAP_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WS="/home/stevec/rust_projects/char2_lie_hunter"
echo "[RESTORE] Verifying SHA256SUMS.txt in ${SNAP_DIR}..."
(cd "${SNAP_DIR}" && sha256sum -c SHA256SUMS.txt --quiet) || { echo "[FATAL] Checksum mismatch!"; exit 1; }
cp -a "${SNAP_DIR}/dist/." "${WS}/dist/"
cp -a "${SNAP_DIR}/discoveries/." "${WS}/discoveries/"
echo "[RESTORE COMPLETE] Restored ${SNAP_DIR} to ${WS}."
