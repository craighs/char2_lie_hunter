#!/usr/bin/env bash
# ==============================================================================
# Red-Team Hardened Git + rclone Dropbox Backup for `char2_lie_hunter`
#
# Target Repository (auto-detected or passed as $1):
#   /home/stevec/rust_projects/char2_lie_hunter
#
# Dropbox Destinations (matching `dropbox:Backups/RustProjects/` & `dropbox:Rust_Projects/`):
#   1. Timestamped Vault Snapshot:
#      dropbox:Backups/RustProjects/char2_lie_hunter_<YYYYMMDD_HHMMSS>/
#        - char2_lie_hunter_<TS>_src.tar.gz       (all source, scripts, TeX/PDF, discoveries/)
#        - char2_lie_hunter_<TS>.git.bundle       (complete verified Git history & tags)
#        - BACKUP_MANIFEST_SHA256.json            (SHA-256, byte counts, HEAD commit, file count)
#   2. Live Project Mirror (non-destructive `rclone copy --checksum`, excluding `target/`):
#      dropbox:Rust_Projects/char2_lie_hunter/
#      dropbox:Rust_Projects/char2_lie_hunter_source_latest.tar.gz
#      dropbox:Rust_Projects/char2_lie_hunter_latest.git.bundle
#
# Usage:
#   bash backup_char2_lie_hunter_git_rclone.sh [REPO_DIR] [TAG_LABEL]
#   DRY_RUN_RCLONE=1 bash backup_char2_lie_hunter_git_rclone.sh   # local git+bundle+tar test only
# ==============================================================================
set -euo pipefail

tr -d '\302\240' << 'BACKUP_PY_EOF' | python3 - "${1:-}" "${2:-}"
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

# ------------------------------------------------------------------------------
# 1. Resolve Repository Path, Tag Label & rclone Remote
# ------------------------------------------------------------------------------
arg_repo = sys.argv[1].strip() if len(sys.argv) > 1 else ""
arg_label = sys.argv[2].strip() if len(sys.argv) > 2 else ""

if arg_repo:
    REPO_DIR = os.path.abspath(arg_repo)
elif "CHAR2_REPO_DIR" in os.environ:
    REPO_DIR = os.path.abspath(os.environ["CHAR2_REPO_DIR"])
elif os.path.isfile("Cargo.toml") and os.path.isdir("src"):
    REPO_DIR = os.path.abspath(".")
else:
    REPO_DIR = "/home/stevec/rust_projects/char2_lie_hunter"

if not os.path.isfile(os.path.join(REPO_DIR, "Cargo.toml")):
    sys.stderr.write(
        f"[Backup ERROR] Could not find Cargo.toml in {REPO_DIR}.\n"
        "Pass the path explicitly: bash backup_char2_lie_hunter_git_rclone.sh /path/to/char2_lie_hunter\n"
    )
    sys.exit(1)

TS = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
SNAP_LABEL = arg_label if arg_label else "stage16c_718_verified"
DRY_RUN_RCLONE = os.environ.get("DRY_RUN_RCLONE", "0") == "1"


def run_cmd(cmd, cwd=REPO_DIR, capture=False, check=True):
    if capture:
        res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True, check=check)
        return res.stdout.strip()
    subprocess.run(cmd, cwd=cwd, check=check)
    return ""


def atomic_write_bytes(path, data):
    parent = os.path.dirname(path)
    os.makedirs(parent, exist_ok=True)
    tmp = path + f".tmp_{os.getpid()}"
    with open(tmp, "wb") as fh:
        fh.write(data)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, path)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def detect_dropbox_remote():
    env_rem = os.environ.get("RCLONE_REMOTE", "").strip()
    if env_rem:
        return env_rem if env_rem.endswith(":") else env_rem + ":"
    if DRY_RUN_RCLONE:
        return "dropbox:"
    if shutil.which("rclone") is None:
        sys.stderr.write("[Backup ERROR] `rclone` binary not found in PATH.\n")
        sys.exit(1)
    remotes_raw = run_cmd(["rclone", "listremotes"], capture=True)
    remotes = [r.strip() for r in remotes_raw.splitlines() if r.strip()]
    for pref in ("dropbox:", "Dropbox:", "dbx:"):
        if pref in remotes:
            return pref
    for r in remotes:
        if "drop" in r.lower():
            return r
    sys.stderr.write(
        f"[Backup ERROR] No Dropbox remote found in `rclone listremotes` (found: {remotes}).\n"
        "Set RCLONE_REMOTE=<remote_name>: and re-run.\n"
    )
    sys.exit(1)


REMOTE = detect_dropbox_remote()
print("========================================================================")
print(f" char2_lie_hunter Git + rclone Dropbox Backup ({TS})")
print(f"   Repo   : {REPO_DIR}")
print(f"   Remote : {REMOTE}")
print("========================================================================")

# ------------------------------------------------------------------------------
# 2. Harden `.gitignore` (Keep `target/` & temp files out of Git and Dropbox!)
# ------------------------------------------------------------------------------
gitignore_path = os.path.join(REPO_DIR, ".gitignore")
required_ignores = [
    "/target/",
    "target/",
    "*.tmp_*",
    "*.swp",
    "/char2_lie_hunter",
    "/char2_lie_hunter_big",
    "/char2_engel_dedup",
    "/char2_engine",
]
existing_gi = ""
if os.path.isfile(gitignore_path):
    with open(gitignore_path, "r", encoding="utf-8", errors="replace") as fh:
        existing_gi = fh.read()

gi_lines = existing_gi.splitlines()
added_gi = []
for rule in required_ignores:
    if rule not in gi_lines:
        gi_lines.append(rule)
        added_gi.append(rule)

if added_gi or not os.path.isfile(gitignore_path):
    new_gi = "\n".join(gi_lines).rstrip() + "\n"
    atomic_write_bytes(gitignore_path, new_gi.encode("ascii", errors="ignore"))
    print(f"[Git] Updated .gitignore with build-artifact exclusions: {added_gi}")

# ------------------------------------------------------------------------------
# 3. Git Init / Commit / Tag / fsck / Portable `.git.bundle`
# ------------------------------------------------------------------------------
if shutil.which("git") is None:
    sys.stderr.write("[Backup ERROR] `git` binary not found in PATH.\n")
    sys.exit(1)

git_dir = os.path.join(REPO_DIR, ".git")
if not os.path.isdir(git_dir):
    print("[Git] Initializing new Git repository in", REPO_DIR)
    res_init = subprocess.run(
        ["git", "init", "-b", "main"], cwd=REPO_DIR, capture_output=True, text=True
    )
    if res_init.returncode != 0:
        run_cmd(["git", "init"])

# Ensure local git user.name and user.email exist so `git commit` never fails
u_name = subprocess.run(
    ["git", "config", "user.name"], cwd=REPO_DIR, capture_output=True, text=True
).stdout.strip()
u_mail = subprocess.run(
    ["git", "config", "user.email"], cwd=REPO_DIR, capture_output=True, text=True
).stdout.strip()
if not u_name:
    run_cmd(["git", "config", "user.name", "Steven L. Craighead"])
if not u_mail:
    run_cmd(["git", "config", "user.email", "stevec@steve-imac131.local"])

# If `target/` was accidentally tracked earlier, untrack it from the index without deleting local files
tracked_target = run_cmd(["git", "ls-files", "target"], capture=True)
if tracked_target:
    print("[Git] Removing accidentally tracked `target/` artifacts from Git index (preserving disk files)...")
    run_cmd(["git", "rm", "-r", "--cached", "--ignore-unmatch", "target"])

run_cmd(["git", "add", "-A"])
status_porcelain = run_cmd(["git", "status", "--porcelain"], capture=True)
has_head = (
    subprocess.run(
        ["git", "rev-parse", "--verify", "HEAD"],
        cwd=REPO_DIR,
        capture_output=True,
        text=True,
    ).returncode
    == 0
)

if status_porcelain or not has_head:
    commit_msg = f"chore(backup): char2_lie_hunter {SNAP_LABEL} snapshot ({TS})"
    run_cmd(["git", "commit", "-m", commit_msg])
    print(f"[Git] Committed working tree -> '{commit_msg}'")
else:
    print("[Git] Working tree already clean at HEAD.")

head_sha = run_cmd(["git", "rev-parse", "HEAD"], capture=True)
branch_name = run_cmd(["git", "rev-parse", "--abbrev-ref", "HEAD"], capture=True)
tag_name = f"backup-{SNAP_LABEL}-{TS}"
run_cmd(["git", "tag", "-a", tag_name, "-m", f"Verified backup snapshot {TS} ({SNAP_LABEL})"])
print(f"[Git] Tagged HEAD ({head_sha[:12]} on {branch_name}) as `{tag_name}`")

print("[Git] Running `git fsck --full` integrity verification...")
run_cmd(["git", "fsck", "--full"])

# ------------------------------------------------------------------------------
# 4. Stage `.git.bundle`, Source+Discoveries `.tar.gz` & `BACKUP_MANIFEST_SHA256.json`
# ------------------------------------------------------------------------------
stage_root = tempfile.mkdtemp(prefix=f"char2_lie_hunter_bak_{TS}_")
try:
    snap_subdir = os.path.join(stage_root, f"char2_lie_hunter_{TS}")
    os.makedirs(snap_subdir, exist_ok=True)

    bundle_name = f"char2_lie_hunter_{TS}.git.bundle"
    bundle_path = os.path.join(snap_subdir, bundle_name)
    run_cmd(["git", "bundle", "create", bundle_path, "--all"])
    run_cmd(["git", "bundle", "verify", bundle_path])
    with open(bundle_path, "rb") as bfh:
        os.fsync(bfh.fileno())
    bundle_sha = sha256_file(bundle_path)
    bundle_bytes = os.path.getsize(bundle_path)
    print(f"[Bundle] Verified {bundle_name} ({bundle_bytes} bytes, sha256={bundle_sha[:16]}...)")

    tar_name = f"char2_lie_hunter_{TS}_src.tar.gz"
    tar_path = os.path.join(snap_subdir, tar_name)
    SKIP_DIRS = {".git", "target", "__pycache__"}
    SKIP_BINS = {"char2_lie_hunter", "char2_lie_hunter_big", "char2_engel_dedup", "char2_engine"}
    files_archived = 0

    with tarfile.open(tar_path, "w:gz", compresslevel=6) as tf:
        for root, dirs, files in os.walk(REPO_DIR):
            dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
            rel_root = os.path.relpath(root, REPO_DIR)
            for fn in sorted(files):
                if ".tmp_" in fn or fn.endswith(".swp"):
                    continue
                if rel_root == "." and fn in SKIP_BINS:
                    continue
                full_p = os.path.join(root, fn)
                if not os.path.isfile(full_p) or os.path.islink(full_p):
                    continue
                arc_p = os.path.join(
                    "char2_lie_hunter",
                    fn if rel_root == "." else os.path.join(rel_root, fn),
                )
                tf.add(full_p, arcname=arc_p, recursive=False)
                files_archived += 1

    with open(tar_path, "rb") as tfh:
        os.fsync(tfh.fileno())
    tar_sha = sha256_file(tar_path)
    tar_bytes = os.path.getsize(tar_path)
    print(
        f"[Tarball] Built {tar_name} ({files_archived} files, {tar_bytes} bytes, sha256={tar_sha[:16]}...)"
    )

    manifest = {
        "timestamp": TS,
        "snapshot_label": SNAP_LABEL,
        "dropbox_remote": REMOTE,
        "git_branch": branch_name,
        "git_head_commit": head_sha,
        "git_tag": tag_name,
        "repositories": {
            "char2_lie_hunter": {
                "tarball": tar_name,
                "files_count": files_archived,
                "size_bytes": tar_bytes,
                "size_kb": round(tar_bytes / 1024.0, 1),
                "sha256": tar_sha,
                "git_bundle": bundle_name,
                "git_bundle_bytes": bundle_bytes,
                "git_bundle_sha256": bundle_sha,
            }
        },
    }
    manifest_path = os.path.join(snap_subdir, "BACKUP_MANIFEST_SHA256.json")
    atomic_write_bytes(
        manifest_path, (json.dumps(manifest, indent=2) + "\n").encode("ascii")
    )

    # Also keep a local `_backups_local/` copy of the manifest & bundle if desired
    local_bak_dir = os.path.join(os.path.dirname(REPO_DIR), "char2_lie_hunter_backups")
    os.makedirs(local_bak_dir, exist_ok=True)
    shutil.copy2(bundle_path, os.path.join(local_bak_dir, bundle_name))
    shutil.copy2(tar_path, os.path.join(local_bak_dir, tar_name))
    shutil.copy2(manifest_path, os.path.join(local_bak_dir, f"BACKUP_MANIFEST_{TS}.json"))
    print(f"[Local Vault] Saved local snapshot copies in {local_bak_dir}")

    # --------------------------------------------------------------------------
    # 5. Upload to Dropbox via `rclone` + Post-Upload Verification
    # --------------------------------------------------------------------------
    vault_dst = f"{REMOTE}Backups/RustProjects/char2_lie_hunter_{TS}"
    live_proj_dst = f"{REMOTE}Rust_Projects/char2_lie_hunter"
    live_root_dst = f"{REMOTE}Rust_Projects"

    if DRY_RUN_RCLONE:
        print("[rclone DRY_RUN] Would upload:")
        print(f"  1) {snap_subdir} -> {vault_dst}")
        print(f"  2) {tar_name} -> {live_root_dst}/char2_lie_hunter_source_latest.tar.gz")
        print(f"  3) {bundle_name} -> {live_root_dst}/char2_lie_hunter_latest.git.bundle")
        print(f"  4) {REPO_DIR} (excluding target/ & .git/) -> {live_proj_dst}")
    else:
        print(f"[rclone 1/4] Uploading immutable snapshot vault -> {vault_dst} ...")
        run_cmd(["rclone", "copy", "--checksum", snap_subdir, vault_dst])

        print(f"[rclone 2/4] Verifying immutable snapshot vault with `rclone check` ...")
        run_cmd(["rclone", "check", snap_subdir, vault_dst])

        latest_stage = os.path.join(stage_root, "latest_Pointer")
        os.makedirs(latest_stage, exist_ok=True)
        shutil.copy2(
            tar_path,
            os.path.join(latest_stage, "char2_lie_hunter_source_latest.tar.gz"),
        )
        shutil.copy2(
            bundle_path,
            os.path.join(latest_stage, "char2_lie_hunter_latest.git.bundle"),
        )
        print(f"[rclone 3/4] Updating latest archive pointers -> {live_root_dst}/ ...")
        run_cmd(["rclone", "copy", "--checksum", latest_stage, live_root_dst])

        print(f"[rclone 4/4] Copying working source & discoveries tree -> {live_proj_dst} ...")
        run_cmd(
            [
                "rclone",
                "copy",
                "--checksum",
                "--exclude",
                "target/**",
                "--exclude",
                ".git/**",
                "--exclude",
                "*.tmp_*",
                "--exclude",
                "/char2_lie_hunter",
                "--exclude",
                "/char2_lie_hunter_big",
                "--exclude",
                "/char2_engel_dedup",
                "--exclude",
                "/char2_engine",
                REPO_DIR,
                live_proj_dst,
            ]
        )
        print("========================================================================")
        print(" BACKUP VERIFIED COMPLETE (0 ERRORS)!")
        print(f"   Git Commit : {head_sha} ({tag_name})")
        print(f"   Dropbox #1 : {vault_dst}")
        print(f"   Dropbox #2 : {live_proj_dst}")
        print(f"   Latest Tar : {live_root_dst}/char2_lie_hunter_source_latest.tar.gz")
        print(f"   Latest Git : {live_root_dst}/char2_lie_hunter_latest.git.bundle")
        print("========================================================================")
finally:
    shutil.rmtree(stage_root, ignore_errors=True)
BACKUP_PY_EOF
