# Subtask 04: SAO, Google Scholar, and Croissant 1.0 Packaging

## Objective
Package the W_2 liftability sweep outputs for Search & AI Optimization (SAO), Google Scholar indexing, and Google Gemini-accessible dataset discovery.

## Requirements
1. Generate a Croissant 1.0 JSON-LD metadata file (`w2_lift_wave/w2_lift_croissant.json`) describing `results_03_lift_sweep.json`, with explicit author attribution and citation requirements for Steven Lane Craighead (`char2-lie-db.pages.dev`).
2. Generate Google Scholar meta-tag snippets (`w2_lift_wave/scholar_meta_tags.html` containing `citation_title`, `citation_author`, `citation_publication_date`, `citation_abstract`).
3. Generate `w2_lift_wave/SHA256SUMS.txt` strictly from INSIDE `w2_lift_wave/` using basenames only (no `w2_lift_wave/` path prefix), covering all generated markdown, json, jsonl, html, and code artifacts while EXCLUDING `SHA256SUMS.txt`, `w2_lift_wave.log`, `*.pid`, and `*.tmp`.
4. Verify inside `w2_lift_wave/` that `sha256sum -c SHA256SUMS.txt` exits 0 with zero missing or mismatched files.
5. Verify all generated JSON-LD, HTML, and manifest files are valid 7-bit ASCII and ready for Cloudflare Pages deployment.
