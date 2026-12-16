#!/usr/bin/env bash
set -uo pipefail

unset GEMINI_API_KEY

WAVE_DIR="tasks/citf_d4096_wave"
TS="$(date -u +%Y%m%dT%H%M%SZ)"
LOG_DIR="${WAVE_DIR}/logs_${TS}"
CKPT="${WAVE_DIR}/wave_checkpoint.log"
QUAR="${WAVE_DIR}/wave_quarantine.log"
BRIEF="${WAVE_DIR}/TASK_D4096.md"
AGY_BIN="$(command -v agy || echo /home/stevec/.local/bin/agy)"

mkdir -p "$LOG_DIR"
touch "$CKPT" "$QUAR"

echo "=================================================================="
echo " CITF m=12 (d=4095) ANTIGRAVITY RUNNER (${TS})"
echo " Logs       : ${LOG_DIR}"
echo " Checkpoint : ${CKPT}"
echo " Quarantine : ${QUAR}"
echo "=================================================================="

if grep -qxF "TASK_D4096" "$CKPT"; then
    echo "[$(date -u +%H:%M:%S)] [RESUME-SKIP] TASK_D4096 already checkpointed."
    exit 0
fi

if ! command -v "$AGY_BIN" >/dev/null 2>&1; then
    echo "[FATAL] agy binary not found at: $AGY_BIN" | tee -a "$QUAR"
    exit 127
fi

LOG_FILE="${LOG_DIR}/TASK_D4096.log"
echo "[$(date -u +%H:%M:%S)] [START] TASK_D4096 -> ${LOG_FILE}"

prompt_text="$(cat "$BRIEF")"
"$AGY_BIN" --dangerously-skip-permissions -p "$prompt_text" >"$LOG_FILE" 2>&1
rc=$?

if [ "$rc" -eq 0 ]; then
    echo "TASK_D4096" >> "$CKPT"
    sync "$CKPT" 2>/dev/null || true
    echo "[$(date -u +%H:%M:%S)] [PASS]  TASK_D4096 (exit=0, checkpoint fsynced)"
else
    echo "[$(date -u +%H:%M:%S)] [FAIL]  TASK_D4096 (exit=${rc}) -> ${LOG_FILE}" | tee -a "$QUAR"
    exit "$rc"
fi
