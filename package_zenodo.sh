#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# Archival Packaging & Checksum Script for char2_lie_hunter (Zenodo / arXiv)
# Workspace: /home/stevec/rust_projects/char2_lie_hunter
# ==============================================================================

PROJECT_DIR="/home/stevec/rust_projects/char2_lie_hunter"
ARCHIVE_NAME="char2_lie_hunter_v1.0.0_zenodo.tar.gz"

cd "$PROJECT_DIR"

echo "[1/4] Running release test suite and filtered extension audit..."
cargo test --release
cargo run --release -- --audit-filtered

echo "[2/4] Computing deterministic SHA-256 checksums for discoveries/*.json..."
(
  cd discoveries
  sha256sum *.json SCHEMA.md > SHA256SUMS.txt
  cat SHA256SUMS.txt
)

echo "[3/4] Building clean source + data archive (excluding target/ and .git/)..."
tar --exclude='./target' \
    --exclude='./.git' \
    --exclude="./$ARCHIVE_NAME" \
    -czvf "$ARCHIVE_NAME" \
    Cargo.toml \
    Cargo.lock \
    README.md \
    CITATION.cff \
    rust-toolchain.toml \
    src/ \
    discoveries/

echo "[4/4] Verifying archive integrity and size..."
ls -lh "$ARCHIVE_NAME"
sha256sum "$ARCHIVE_NAME"
echo "Done! Upload $ARCHIVE_NAME, your compiled PDF manuscript, and discoveries/*.json to Zenodo."