#!/usr/bin/env bash
set -euo pipefail
SNAP_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO="/home/stevec/rust_projects/char2_lie_hunter"
(cd "$SNAP_DIR" && sha256sum -c SHA256SUMS.txt --quiet)
echo "[PASS] SHA256SUMS.txt verified"
rsync -a --delete "$SNAP_DIR/dist/" "$REPO/dist/"
[ -f "$SNAP_DIR/s18_index_enhancer.js" ] && cp -a "$SNAP_DIR/s18_index_enhancer.js" "$REPO/assets/"
[ -f "$SNAP_DIR/s18_studio_enhancer.js" ] && cp -a "$SNAP_DIR/s18_studio_enhancer.js" "$REPO/assets/"
[ -f "$SNAP_DIR/studio_catalog_manifest.js" ] && cp -a "$SNAP_DIR/studio_catalog_manifest.js" "$REPO/assets/"
[ -f "$SNAP_DIR/lie_structural_visualizer.js" ] && [ -d "$REPO/assets" ] && cp -a "$SNAP_DIR/lie_structural_visualizer.js" "$REPO/assets/"
[ -f "$SNAP_DIR/lineage_and_twins_overlay_2535.json" ] && cp -a "$SNAP_DIR/lineage_and_twins_overlay_2535.json" "$REPO/discoveries/"
[ -f "$SNAP_DIR/global_twin_crosscheck_2535.json" ] && cp -a "$SNAP_DIR/global_twin_crosscheck_2535.json" "$REPO/discoveries/"
[ -f "$SNAP_DIR/d15_isomorphism_certificates.json" ] && cp -a "$SNAP_DIR/d15_isomorphism_certificates.json" "$REPO/discoveries/"
[ -f "$SNAP_DIR/build_cloudflare_site.rs" ] && cp -a "$SNAP_DIR/build_cloudflare_site.rs" "$REPO/src/bin/"
echo "[+] Restored golden snapshot into $REPO"
