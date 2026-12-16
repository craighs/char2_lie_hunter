#!/usr/bin/env bash
set -euo pipefail

WAVE_DIR="$HOME/rust_projects/char2_lie_hunter/w2_lift_wave"
LOG_FILE="$WAVE_DIR/w2_lift_wave.log"
LOCK_FILE="$WAVE_DIR/w2_lift_wave.pid"
REMOTE_DEST="dropbox:char2_lie_hunter_backups/w2_lift_wave"
export CARGO_BUILD_JOBS=2
export RAYON_NUM_THREADS=2

cd "$HOME/rust_projects/char2_lie_hunter"

if ! command -v agy >/dev/null 2>&1; then
    echo "[$(date -Is)] ERROR: agy not found in PATH." | tee -a "$LOG_FILE"
    exit 1
fi

if [ -f "$LOCK_FILE" ]; then
    OLD_PID="$(cat "$LOCK_FILE" 2>/dev/null || true)"
    if [ -n "$OLD_PID" ] && kill -0 "$OLD_PID" 2>/dev/null; then
        echo "[$(date -Is)] w2_lift_wave already running (PID $OLD_PID). Exiting." | tee -a "$LOG_FILE"
        exit 0
    fi
fi

echo $$ > "$LOCK_FILE"
trap 'rm -f "$LOCK_FILE"' EXIT

echo "[$(date -Is)] Queued w2_lift_wave (PID $$). Waiting for active agy and sieve tasks to finish..." | tee -a "$LOG_FILE"

while pgrep -f "agy .*--print" >/dev/null 2>&1    || pgrep -x "cargo" >/dev/null 2>&1    || pgrep -x "rustc" >/dev/null 2>&1    || pgrep -f "run_citf_atg_wave.sh" >/dev/null 2>&1    || pgrep -f "run_super_wave.sh" >/dev/null 2>&1    || pgrep -f "subtask_02" >/dev/null 2>&1    || pgrep -f "char2_superalgebra" >/dev/null 2>&1    || pgrep -f "sieve_wave" >/dev/null 2>&1; do
    echo "[$(date -Is)] Other agy/wave/sieve tasks still running. Sleeping 60s..." >> "$LOG_FILE"
    sleep 60
done

echo "[$(date -Is)] All prior tasks finished. Starting w2_lift_wave." | tee -a "$LOG_FILE"

run_subtask() {
    local limit="$1"
    local task="$2"
    local attempt=1
    local max_attempts=3
    local rc=0

    while [ "$attempt" -le "$max_attempts" ]; do
        echo "[$(date -Is)] Running $task (timeout $limit, attempt $attempt/$max_attempts) ..." | tee -a "$LOG_FILE"
        set +e
        timeout --signal=TERM --kill-after=30s "$limit" \
            agy --dangerously-skip-permissions --mode auto --print="$(cat "$task")" >> "$LOG_FILE" 2>&1
        rc=$?
        set -e
        if [ "$rc" -eq 0 ]; then
            echo "[$(date -Is)] Completed $task" | tee -a "$LOG_FILE"
            return 0
        fi
        if [ "$rc" -eq 3 ] && [ "$attempt" -lt "$max_attempts" ]; then
            echo "[$(date -Is)] Retryable agy API/network error (Exit:3) on $task. Backing off 60s..." | tee -a "$LOG_FILE"
            sleep 60
            attempt=$((attempt + 1))
            continue
        fi
        echo "[$(date -Is)] ERROR: $task failed with exit code $rc." | tee -a "$LOG_FILE"
        return "$rc"
    done
}

run_subtask "45m" "$WAVE_DIR/subtask_01_mod4_jacobi_math.md"
run_subtask "45m" "$WAVE_DIR/subtask_02_family_classification.md"
run_subtask "60m" "$WAVE_DIR/subtask_03_sparse_triples_sweep.md"
run_subtask "45m" "$WAVE_DIR/subtask_04_sao_croissant_packaging.md"

echo "[$(date -Is)] Verifying SHA256SUMS.txt ..." | tee -a "$LOG_FILE"
if [ ! -f "$WAVE_DIR/SHA256SUMS.txt" ]; then
    echo "[$(date -Is)] ERROR: $WAVE_DIR/SHA256SUMS.txt missing. Aborting Dropbox backup." | tee -a "$LOG_FILE"
    exit 1
fi

(
    cd "$WAVE_DIR"
    sha256sum -c SHA256SUMS.txt
) >> "$LOG_FILE" 2>&1
echo "[$(date -Is)] SHA256SUMS.txt verified." | tee -a "$LOG_FILE"

if ! command -v rclone >/dev/null 2>&1; then
    echo "[$(date -Is)] ERROR: rclone not found in PATH. Skipping Dropbox backup." | tee -a "$LOG_FILE"
    exit 1
fi

echo "[$(date -Is)] Backing up $WAVE_DIR to $REMOTE_DEST ..." | tee -a "$LOG_FILE"
rclone copy "$WAVE_DIR" "$REMOTE_DEST"     --exclude "*.pid"     --exclude "*.tmp"     --transfers 2     --checkers 2     --stats-one-line     --log-level INFO >> "$LOG_FILE" 2>&1

echo "[$(date -Is)] Verifying remote SHA256SUMS.txt on $REMOTE_DEST ..." | tee -a "$LOG_FILE"
rclone ls "$REMOTE_DEST/SHA256SUMS.txt" >> "$LOG_FILE" 2>&1

echo "[$(date -Is)] w2_lift_wave complete and backed up to $REMOTE_DEST." | tee -a "$LOG_FILE"
