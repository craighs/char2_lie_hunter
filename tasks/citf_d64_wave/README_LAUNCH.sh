#!/usr/bin/env bash
unset GEMINI_API_KEY
# ==============================================================================
# OVERNIGHT SUB-AGENT WAVE LAUNCHER (RED-TEAM / CHECKPOINT-RESUMABLE)
# Usage:
#   nohup ./tasks/citf_d64_wave/README_LAUNCH.sh > tasks/citf_d64_wave/master_nohup.log 2>&1 &
#
# Optional custom sub-agent CLI override:
#   AGENT_CMD="claude -p --dangerously-skip-permissions" nohup ./tasks/citf_d64_wave/README_LAUNCH.sh > tasks/citf_d64_wave/master_nohup.log 2>&1 &
# ==============================================================================
set -uo pipefail

cd /home/stevec/rust_projects/char2_lie_hunter || exit 1

WAVE_DIR="tasks/citf_d64_wave"
CKPT_FILE="$WAVE_DIR/wave_checkpoint.log"
QUAR_FILE="$WAVE_DIR/wave_quarantine.log"
RUN_STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
LOG_DIR="$WAVE_DIR/logs_$RUN_STAMP"
mkdir -p "$LOG_DIR"
touch "$CKPT_FILE" "$QUAR_FILE"

# Auto-detect installed CLI sub-agent runner if AGENT_CMD is not explicitly exported
run_subagent() {
    local task_id="$1"
    local prompt_file="$2"
    local log_file="$LOG_DIR/${task_id}.log"

    if grep -qxF "$task_id" "$CKPT_FILE"; then
        echo "[$(date -u +%H:%M:%S)] [RESUME-SKIP] $task_id already recorded in $CKPT_FILE"
        return 0
    fi

    echo "[$(date -u +%H:%M:%S)] [START] $task_id -> $log_file"
    local prompt_text
    prompt_text="$(cat "$prompt_file")"
    local rc=1

    if [ -n "${AGENT_CMD:-}" ]; then
        # Custom user-specified command (receives prompt string as final arg)
        eval "$AGENT_CMD \"\$prompt_text\"" >"$log_file" 2>&1
        rc=$?
    elif command -v /home/stevec/.local/bin/agy >/dev/null 2>&1; then
        /home/stevec/.local/bin/agy --dangerously-skip-permissions -p "$prompt_text" >"$log_file" 2>&1
        rc=$?
    elif command -v claude >/dev/null 2>&1; then
        claude -p --dangerously-skip-permissions "$prompt_text" >"$log_file" 2>&1
        rc=$?
    elif command -v codex >/dev/null 2>&1; then
        codex exec --full-auto "$prompt_text" >"$log_file" 2>&1
        rc=$?
    elif command -v gemini >/dev/null 2>&1; then
        gemini -y -p "$prompt_text" >"$log_file" 2>&1
        rc=$?
    else
        echo "[FATAL] No CLI sub-agent binary found in PATH (checked: agy, claude, codex, gemini) and AGENT_CMD is unset." | tee -a "$log_file"
        return 127
    fi

    sync
    if [ "$rc" -eq 0 ]; then
        echo "$task_id" >> "$CKPT_FILE"
        sync
        echo "[$(date -u +%H:%M:%S)] [PASS]  $task_id (exit=0, checkpoint fsynced)"
        return 0
    else
        echo "$(date -u +%Y-%m-%dT%H:%M:%SZ) | $task_id | exit=$rc | log=$log_file" >> "$QUAR_FILE"
        sync
        echo "[$(date -u +%H:%M:%S)] [QUARANTINE] $task_id failed with exit=$rc (logged to $QUAR_FILE)"
        return "$rc"
    fi
}

echo "=================================================================="
echo " CITF d >= 64 SUB-AGENT WAVE ORCHESTRATOR ($RUN_STAMP)"
echo " Logs       : $LOG_DIR"
echo " Checkpoint : $CKPT_FILE"
echo " Quarantine : $QUAR_FILE"
echo "=================================================================="

# ------------------------------------------------------------------------------
# WAVE 1: Parallel execution across strictly disjoint file locks (A, B, C)
# ------------------------------------------------------------------------------
echo "[$(date -u +%H:%M:%S)] === LAUNCHING WAVE 1 (PARALLEL: TASK_A, TASK_B, TASK_C) ==="
run_subagent "TASK_A" "$WAVE_DIR/TASK_A.md"  &
PID_A=$!
run_subagent "TASK_B" "$WAVE_DIR/TASK_B.md"  &
PID_B=$!
run_subagent "TASK_C" "$WAVE_DIR/TASK_C.md"  &
PID_C=$!

RC_A=0; wait "$PID_A" || RC_A=$?
RC_B=0; wait "$PID_B" || RC_B=$?
RC_C=0; wait "$PID_C" || RC_C=$?

if [ "$RC_A" -ne 0 ] || [ "$RC_B" -ne 0 ] || [ "$RC_C" -ne 0 ]; then
    echo "[$(date -u +%H:%M:%S)] [HALT-BEFORE-WAVE-2] Wave 1 reported non-zero exit (A=$RC_A, B=$RC_B, C=$RC_C)."
    echo "Inspect $QUAR_FILE and $LOG_DIR; re-run this script anytime to auto-resume unfinished tasks."
    exit 1
fi

# ------------------------------------------------------------------------------
# WAVE 2: Sequential transactional integration into Cargo crate & packer (TASK_D)
# ------------------------------------------------------------------------------
echo "[$(date -u +%H:%M:%S)] === LAUNCHING WAVE 2 (SEQUENTIAL: TASK_D) ==="
if ! run_subagent "TASK_D" "$WAVE_DIR/TASK_D.md"; then
    echo "[$(date -u +%H:%M:%S)] [HALT-BEFORE-WAVE-3] TASK_D quarantined. Check $LOG_DIR/TASK_D.log."
    exit 1
fi

# ------------------------------------------------------------------------------
# WAVE 3: Final LaTeX monograph section & Red-Team Execution State Summary (TASK_E)
# ------------------------------------------------------------------------------
echo "[$(date -u +%H:%M:%S)] === LAUNCHING WAVE 3 (FINAL: TASK_E) ==="
if ! run_subagent "TASK_E" "$WAVE_DIR/TASK_E.md"; then
    echo "[$(date -u +%H:%M:%S)] [QUARANTINE] TASK_E failed. Check $LOG_DIR/TASK_E.log."
    exit 1
fi

echo "=================================================================="
echo " [ALL WAVES COMPLETE] $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo " Summary: EXECUTION_STATE_SUMMARY_STAGE19_D64.md"
echo " LaTeX  : ~/math_monographs/char2_operator_hierarchies/stage19_citf_mersenne_tower.tex"
echo "=================================================================="
