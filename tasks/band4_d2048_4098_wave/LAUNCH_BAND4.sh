#!/usr/bin/env bash
set -uo pipefail

unset GEMINI_API_KEY

WAVE_DIR="tasks/band4_d2048_4098_wave"
TS="$(date -u +%Y%m%dT%H%M%SZ)"
LOG_DIR="${WAVE_DIR}/logs_${TS}"
CKPT="${WAVE_DIR}/wave_checkpoint.log"
QUAR="${WAVE_DIR}/wave_quarantine.log"
AGY_BIN="$(command -v agy || echo /home/stevec/.local/bin/agy)"

mkdir -p "$LOG_DIR"
touch "$CKPT" "$QUAR"

echo "=================================================================="
echo " BAND 4 (2047 < d <= 4098) Bv4160 ANTIGRAVITY WAVE (${TS})"
echo " Logs       : ${LOG_DIR}"
echo " Checkpoint : ${CKPT}"
echo " Quarantine : ${QUAR}"
echo "=================================================================="

if ! command -v "$AGY_BIN" >/dev/null 2>&1; then
    echo "[FATAL] agy binary not found at: $AGY_BIN" | tee -a "$QUAR"
    exit 127
fi

run_task() {
    local name="$1"
    local brief="$2"
    local log_file="${LOG_DIR}/${name}.log"

    if grep -qxF "$name" "$CKPT"; then
        echo "[$(date -u +%H:%M:%S)] [RESUME-SKIP] ${name} already checkpointed."
        return 0
    fi

    echo "[$(date -u +%H:%M:%S)] [START] ${name} -> ${log_file}"
    local prompt_text
    prompt_text="$(cat "$brief")"
    "$AGY_BIN" --dangerously-skip-permissions -p "$prompt_text" >"$log_file" 2>&1
    local rc=$?

    if [ "$rc" -eq 0 ]; then
        echo "$name" >> "$CKPT"
        sync "$CKPT" 2>/dev/null || true
        echo "[$(date -u +%H:%M:%S)] [PASS]  ${name} (exit=0, checkpoint fsynced)"
        return 0
    else
        echo "[$(date -u +%H:%M:%S)] [FAIL]  ${name} (exit=${rc}) -> ${log_file}" | tee -a "$QUAR"
        return "$rc"
    fi
}

run_task "TASK_1_ENUM" "${WAVE_DIR}/TASK_1_ENUM.md" || exit 1
run_task "TASK_2_CERT" "${WAVE_DIR}/TASK_2_CERT.md" || exit 1

echo "=================================================================="
echo " [BAND 4 WAVE COMPLETE] $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo " Manifest : discoveries/band4_d2048_to_4098_manifest.json"
echo " Certs    : discoveries/band4_d2048_to_4098_certified_strata.json"
echo "=================================================================="
