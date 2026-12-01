#!/usr/bin/env bash
# ==============================================================================
# example_curl_queries.sh
# ==============================================================================
# Ready-to-Run curl Cookbook for char2_lie_hunter / CF-WASM-DB-STAGE17
# Covers BOTH Mode A (Cloudflare Pages Edge REST API) and Mode B (100% Static
# HTTP Range Byte-Slicing against /assets/tensors/stage_XX.bin).
#
# Usage:
#   BASE_URL="https://char2-lie-db.pages.dev" bash example_curl_queries.sh
#   BASE_URL="http://127.0.0.1:8788" bash example_curl_queries.sh
# ==============================================================================

set -euo pipefail

BASE_URL="${BASE_URL:-http://127.0.0.1:8788}"
WORK_TMP="${TMPDIR:-/tmp}/char2_curl_demo_$$"
mkdir -p "${WORK_TMP}"
trap 'rm -rf "${WORK_TMP}"' EXIT

echo "=== [1] Mode A: Filter central-simple algebras (d <= 32, q2_rad0 == true) ==="
curl -fsSL "${BASE_URL}/api/v1/algebras?max_dim=32&is_central_simple=true&q2_rad0=true&sort=dim" \
  -o "${WORK_TMP}/filtered_q2.json"
head -n 20 "${WORK_TMP}/filtered_q2.json"

echo ""
echo "=== [2] Mode A: Filter by Lie DNA prefix (14-dim ordinary central-simple) ==="
curl -fsSL "${BASE_URL}/api/v1/algebras?dna=C2DNA:D014-S00-C01&max_der_dim=20" \
  -o "${WORK_TMP}/dna_gs2.json"
cat "${WORK_TMP}/dna_gs2.json"

echo ""
echo "=== [3] Mode A: Stream Shen's gs(2) (d=14) in SageMath, GAP, Magma & Rust ==="
for FMT in json sage gap magma rust c2tnsr; do
  OUT_FILE="${WORK_TMP}/gs2_d14.${FMT}"
  curl -fsSL "${BASE_URL}/api/v1/algebras/stage17b_shen_gs2_d14/download?format=${FMT}" \
    -o "${OUT_FILE}"
  BYTES=$(wc -c < "${OUT_FILE}" | tr -d ' ')
  echo "  -> Downloaded format=${FMT} (${BYTES} bytes)"
done

echo ""
echo "=== [4] Mode A: Download Family Mathematical Proof JSON (shen_gs) ==="
curl -fsSL "${BASE_URL}/api/v1/proofs/shen_gs" -o "${WORK_TMP}/proof_shen_gs.json"
cat "${WORK_TMP}/proof_shen_gs.json"

echo ""
echo "=== [5] Mode B (100% Static / Offline CDN Fallback via HTTP Range Header) ==="
curl -fsSL "${BASE_URL}/api/v1/index.json" -o "${WORK_TMP}/index.json"

read -r VAULT_PATH BYTE_OFFSET BYTE_LEN EXPECTED_SHA256 < <(
  python3 - "${WORK_TMP}/index.json" << 'PYEOF'
import json, sys
manifest = json.load(open(sys.argv[1], "r", encoding="ascii"))
rec = next(r for r in manifest["records"] if r["id"] == "stage17b_shen_gs2_d14")
print(rec["vault_path"], rec["byte_offset"], rec["byte_len"], rec["slice_sha256"])
PYEOF
)

END_BYTE=$(( BYTE_OFFSET + BYTE_LEN - 1 ))
echo "  -> Requesting Range: bytes=${BYTE_OFFSET}-${END_BYTE} from ${VAULT_PATH}"
curl -fsSL -H "Range: bytes=${BYTE_OFFSET}-${END_BYTE}" \
  "${BASE_URL}${VAULT_PATH}" -o "${WORK_TMP}/gs2_range.slice"

ACTUAL_SHA256=$(sha256sum "${WORK_TMP}/gs2_range.slice" | awk '{print $1}')
echo "  -> Expected SHA-256: ${EXPECTED_SHA256}"
echo "  -> Actual   SHA-256: ${ACTUAL_SHA256}"
if [[ "${ACTUAL_SHA256}" != "${EXPECTED_SHA256}" ]]; then
  echo "[ERROR] SHA-256 mismatch on Range slice!" >&2
  exit 1
fi
echo "[OK] All Mode A + Mode B curl queries and SHA-256 checks succeeded with 0 errors!"
