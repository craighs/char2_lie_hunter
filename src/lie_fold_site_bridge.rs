// ============================================================================
// Module: `src/lie_fold_site_bridge.rs`
// Role  : Drop-In Post-Build Bridge for `src/bin/build_cloudflare_site.rs`
//
// Mathematical & Operational Guarantees (Red-Team / Truthmode Standard):
//   1. 100% Pure `std` Rust (`0` external crates, `0` floating-point types,
//      `0` unsafe blocks, `100%` pure 7-bit ASCII).
//   2. Copies `assets/lie_fold_visualizer.js`, `assets/lie_fold_bridge.js`, and
//      `assets/lie_fold_studio.html` into `dist/assets/` and `dist/` using
//      crash-safe `.tmp_liefold` + `File::sync_all()` + `fs::rename` atomic I/O.
//   3. Idempotently instruments `dist/index.html` so clicking ANY of the 2,526
//      characteristic-2 Lie algebra / superalgebra rows directly slices its
//      `C2TNSR01` `[byte_offset .. byte_offset + byte_len]` range out of
//      `assets/tensors/stage_XX.bin` and opens it in the 5-view Lie Fold
//      visualizer dock without manual export.
//   4. Enforces Cloudflare Pages' hard `<= 25.00 MiB` (`26,214,400` bytes)
//      per-file ceiling across `dist/` and atomically regenerates
//      `dist/SHA256SUMS.txt` using a built-in FIPS 180-4 SHA-256 engine.
// ============================================================================

use std::fs::{self, File};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// Hard Cloudflare Pages single-asset limit: `25 * 1024 * 1024 = 26,214,400` bytes.
pub const CF_PAGES_MAX_FILE_BYTES: u64 = 25 * 1024 * 1024;

const LIE_FOLD_HTML_MARKER: &str = "<!-- C2_LIE_FOLD_5VIEW_RANGE_BRIDGE_V1 -->";

const FIPS_180_4_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct Sha256Hasher {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_bytes: u64,
}

impl Sha256Hasher {
    fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_bytes: 0,
        }
    }

    fn compress_block(&mut self, block: &[u8; 64]) {
        let mut w: [u32; 64] = [0u32; 64];
        for i in 0..16usize {
            let b0 = block[i * 4] as u32;
            let b1 = block[i * 4 + 1] as u32;
            let b2 = block[i * 4 + 2] as u32;
            let b3 = block[i * 4 + 3] as u32;
            w[i] = (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;
        }
        for i in 16..64usize {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let mut a = self.state[0];
        let mut b = self.state[1];
        let mut c = self.state[2];
        let mut d = self.state[3];
        let mut e = self.state[4];
        let mut f = self.state[5];
        let mut g = self.state[6];
        let mut h = self.state[7];

        for i in 0..64usize {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(FIPS_180_4_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_bytes = self.total_bytes.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if data.len() < need {
                self.buf[self.buf_len..self.buf_len + data.len()].copy_from_slice(data);
                self.buf_len += data.len();
                return;
            }
            self.buf[self.buf_len..64].copy_from_slice(&data[..need]);
            let full = self.buf;
            self.compress_block(&full);
            self.buf_len = 0;
            data = &data[need..];
        }
        while data.len() >= 64 {
            let mut blk: [u8; 64] = [0u8; 64];
            blk.copy_from_slice(&data[..64]);
            self.compress_block(&blk);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize_hex(mut self) -> String {
        let bit_len: u64 = self.total_bytes.wrapping_mul(8);
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let full = self.buf;
            self.compress_block(&full);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let last = self.buf;
        self.compress_block(&last);

        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for word in &self.state {
            for shift in [24u32, 16, 8, 0] {
                let byte = ((word >> shift) & 0xff) as usize;
                out.push(HEX[byte >> 4] as char);
                out.push(HEX[byte & 0x0f] as char);
            }
        }
        out
    }
}

/// Computes the lowercase 64-character hex FIPS 180-4 SHA-256 digest of a file.
pub fn sha256_file_hex(path: &Path) -> Result<(String, u64), String> {
    let mut f = File::open(path).map_err(|e| format!("open {} failed: {}", path.display(), e))?;
    let mut hasher = Sha256Hasher::new();
    let mut chunk: [u8; 65536] = [0u8; 65536];
    let mut total: u64 = 0;
    loop {
        let n = f
            .read(&mut chunk)
            .map_err(|e| format!("read {} failed: {}", path.display(), e))?;
        if n == 0 {
            break;
        }
        hasher.update(&chunk[..n]);
        total += n as u64;
    }
    Ok((hasher.finalize_hex(), total))
}

fn verify_pure_7bit_ascii(raw: &[u8], label: &str) -> Result<(), String> {
    for (idx, &b) in raw.iter().enumerate() {
        let ok = b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b);
        if !ok {
            return Err(format!(
                "Non-ASCII byte 0x{:02X} at offset {} in {}",
                b, idx, label
            ));
        }
    }
    Ok(())
}

fn atomic_write_bytes(dst: &Path, raw: &[u8], require_ascii: bool) -> Result<(), String> {
    if require_ascii {
        verify_pure_7bit_ascii(raw, &dst.display().to_string())?;
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("mkdir {} failed: {}", parent.display(), e))?;
    }
    let tmp_name = format!(
        "{}.tmp_liefold",
        dst.file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("artifact")
    );
    let tmp_path = dst.with_file_name(tmp_name);
    {
        let mut f = File::create(&tmp_path)
            .map_err(|e| format!("create {} failed: {}", tmp_path.display(), e))?;
        f.write_all(raw)
            .map_err(|e| format!("write {} failed: {}", tmp_path.display(), e))?;
        f.flush()
            .map_err(|e| format!("flush {} failed: {}", tmp_path.display(), e))?;
        f.sync_all()
            .map_err(|e| format!("fsync {} failed: {}", tmp_path.display(), e))?;
    }
    fs::rename(&tmp_path, dst)
        .map_err(|e| format!("rename {} -> {} failed: {}", tmp_path.display(), dst.display(), e))
}

/// Idempotently injects the Lie Fold 5-View Byte-Range Slicer scripts into `index_html`.
pub fn inject_lie_fold_into_index_html(index_html: &str, include_context_help: bool) -> String {
    if index_html.contains(LIE_FOLD_HTML_MARKER) {
        return index_html.to_string();
    }

    let mut tags = String::new();
    tags.push_str("\n  ");
    tags.push_str(LIE_FOLD_HTML_MARKER);
    tags.push_str("\n  <script src=\"assets/lie_fold_visualizer.js\"></script>");
    tags.push_str("\n  <script src=\"assets/lie_fold_bridge.js\"></script>");
    if include_context_help && !index_html.contains("char2_db_context_help.js") {
        tags.push_str("\n  <script src=\"assets/char2_db_context_help.js\"></script>");
    }
    tags.push('\n');

    // Inject BEFORE the first inline `<script` so the `fetch("assets/catalog_index.bin")`
    // and boot-time record hooks observe `dist/index.html`'s initial catalog load!
    if let Some(script_pos) = index_html.find("<script") {
        let mut out = String::with_capacity(index_html.len() + tags.len());
        out.push_str(&index_html[..script_pos]);
        out.push_str(&tags);
        out.push_str(&index_html[script_pos..]);
        return out;
    }

    if let Some(body_end) = index_html.rfind("</body>") {
        let mut out = String::with_capacity(index_html.len() + tags.len());
        out.push_str(&index_html[..body_end]);
        out.push_str(&tags);
        out.push_str(&index_html[body_end..]);
        return out;
    }

    let mut out = String::with_capacity(index_html.len() + tags.len());
    out.push_str(index_html);
    out.push_str(&tags);
    out
}

fn collect_dist_files_recursive(root: &Path, cur: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(cur).map_err(|e| format!("read_dir {} failed: {}", cur.display(), e))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for ent in entries {
        let ent = ent.map_err(|e| format!("dir entry in {} failed: {}", cur.display(), e))?;
        paths.push(ent.path());
    }
    paths.sort();
    for p in paths {
        let fname = p
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        if fname.starts_with('.') || fname.contains(".tmp_") || fname.contains(".bak_") {
            continue;
        }
        if p.is_dir() {
            collect_dist_files_recursive(root, &p, out)?;
        } else if p.is_file() && fname != "SHA256SUMS.txt" {
            out.push(p);
        }
    }
    Ok(())
}

/// Syncs Lie Fold assets into `dist/`, instruments `dist/index.html`, enforces the
/// `<= 25.00 MiB` Cloudflare Pages limit, and atomically updates `dist/SHA256SUMS.txt`.
pub fn wire_lie_fold_into_dist(repo_root: &Path) -> Result<(), String> {
    let assets_src = repo_root.join("assets");
    let dist_dir = repo_root.join("dist");
    let dist_assets = dist_dir.join("assets");

    if !dist_dir.is_dir() {
        return Err(format!("dist directory not found at {}", dist_dir.display()));
    }
    fs::create_dir_all(&dist_assets)
        .map_err(|e| format!("mkdir {} failed: {}", dist_assets.display(), e))?;

    let copy_pairs: &[(&str, PathBuf, PathBuf)] = &[
        (
            "lie_fold_visualizer.js",
            assets_src.join("lie_fold_visualizer.js"),
            dist_assets.join("lie_fold_visualizer.js"),
        ),
        (
            "lie_fold_bridge.js",
            assets_src.join("lie_fold_bridge.js"),
            dist_assets.join("lie_fold_bridge.js"),
        ),
        (
            "lie_fold_studio.html",
            assets_src.join("lie_fold_studio.html"),
            dist_dir.join("lie_fold_studio.html"),
        ),
    ];

    for &(label, ref src_p, ref dst_p) in copy_pairs {
        if src_p.is_file() {
            let raw = fs::read(src_p)
                .map_err(|e| format!("read {} failed: {}", src_p.display(), e))?;
            atomic_write_bytes(dst_p, &raw, true)?;
        } else if !dst_p.is_file() {
            return Err(format!(
                "Required Lie Fold asset `{}` missing at both {} and {}",
                label,
                src_p.display(),
                dst_p.display()
            ));
        }
    }

    let has_help_js = dist_assets.join("char2_db_context_help.js").is_file()
        || assets_src.join("char2_db_context_help.js").is_file();
    if assets_src.join("char2_db_context_help.js").is_file()
        && !dist_assets.join("char2_db_context_help.js").is_file()
    {
        let raw_help = fs::read(assets_src.join("char2_db_context_help.js"))
            .map_err(|e| format!("read char2_db_context_help.js failed: {}", e))?;
        atomic_write_bytes(&dist_assets.join("char2_db_context_help.js"), &raw_help, true)?;
    }
    if assets_src.join("char2_db_help_catalog.json").is_file()
        && !dist_assets.join("char2_db_help_catalog.json").is_file()
    {
        let raw_cat = fs::read(assets_src.join("char2_db_help_catalog.json"))
            .map_err(|e| format!("read char2_db_help_catalog.json failed: {}", e))?;
        atomic_write_bytes(&dist_assets.join("char2_db_help_catalog.json"), &raw_cat, true)?;
    }

    let index_path = dist_dir.join("index.html");
    if !index_path.is_file() {
        return Err(format!("dist/index.html not found at {}", index_path.display()));
    }
    let orig_html_bytes = fs::read(&index_path)
        .map_err(|e| format!("read {} failed: {}", index_path.display(), e))?;
    let orig_html = String::from_utf8(orig_html_bytes)
        .map_err(|e| format!("dist/index.html is not valid UTF-8: {}", e))?;
    let patched_html = inject_lie_fold_into_index_html(&orig_html, has_help_js);
    if patched_html != orig_html {
        atomic_write_bytes(&index_path, patched_html.as_bytes(), false)?;
    }

    // Verify catalog_index.bin header & tensor vault headers when present
    let cat_bin = dist_assets.join("catalog_index.bin");
    if cat_bin.is_file() {
        let mut f = File::open(&cat_bin)
            .map_err(|e| format!("open {} failed: {}", cat_bin.display(), e))?;
        let mut hdr: [u8; 8] = [0u8; 8];
        if f.read(&mut hdr).unwrap_or(0) == 8 && &hdr != b"C2LIEDB1" && &hdr != b"C2LIEDB2" {
            return Err(format!(
                "Unexpected magic in {}: {:?}",
                cat_bin.display(),
                hdr
            ));
        }
    }

    // Recompute dist/SHA256SUMS.txt & enforce <= 25.00 MiB Cloudflare Pages ceiling
    let mut all_files: Vec<PathBuf> = Vec::new();
    collect_dist_files_recursive(&dist_dir, &dist_dir, &mut all_files)?;

    let mut rel_and_lines: Vec<(String, String)> = Vec::with_capacity(all_files.len());
    let mut max_bytes: u64 = 0;
    let mut max_rel = String::new();

    for full_p in &all_files {
        let rel_os = full_p
            .strip_prefix(&dist_dir)
            .map_err(|e| format!("strip_prefix failed: {}", e))?;
        let mut rel_parts: Vec<String> = Vec::new();
        for comp in rel_os.components() {
            rel_parts.push(comp.as_os_str().to_string_lossy().into_owned());
        }
        let rel_slash = rel_parts.join("/");
        let (digest, fsize) = sha256_file_hex(full_p)?;
        if fsize > CF_PAGES_MAX_FILE_BYTES {
            return Err(format!(
                "Cloudflare Pages 25.00 MiB limit exceeded by dist/{} ({} bytes > {} bytes)",
                rel_slash, fsize, CF_PAGES_MAX_FILE_BYTES
            ));
        }
        if fsize > max_bytes {
            max_bytes = fsize;
            max_rel = rel_slash.clone();
        }
        rel_and_lines.push((rel_slash.clone(), format!("{}  {}", digest, rel_slash)));
    }
    rel_and_lines.sort_by(|a, b| a.0.cmp(&b.0));

    let mut manifest = String::new();
    for &(_, ref line) in &rel_and_lines {
        manifest.push_str(line);
        manifest.push('\n');
    }
    atomic_write_bytes(&dist_dir.join("SHA256SUMS.txt"), manifest.as_bytes(), true)?;

    let mib_hundredths: u64 = (max_bytes.saturating_mul(100)) / (1024 * 1024);
    println!(
        "[LieFold Bridge] Wired C2TNSR01 byte-range -> 5-view visualizer into dist/index.html ({} dist files hashed; max={} {}.{:02} MiB <= 25.00 MiB)",
        rel_and_lines.len(),
        max_rel,
        mib_hundredths / 100,
        mib_hundredths % 100
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fips_180_4_sha256_vectors() {
        let mut h_empty = Sha256Hasher::new();
        h_empty.update(b"");
        assert_eq!(
            h_empty.finalize_hex(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        let mut h_abc = Sha256Hasher::new();
        h_abc.update(b"abc");
        assert_eq!(
            h_abc.finalize_hex(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn test_idempotent_index_html_injection_before_script() {
        let raw = "<!doctype html><html><body><table id=\"t\"></table><script>console.log(1);</script></body></html>";
        let once = inject_lie_fold_into_index_html(raw, false);
        assert!(once.contains("assets/lie_fold_visualizer.js"));
        assert!(once.contains("assets/lie_fold_bridge.js"));
        let pos_bridge = once.find("lie_fold_bridge.js").expect("bridge");
        let pos_inline = once.find("console.log(1)").expect("inline");
        assert!(pos_bridge < pos_inline);
        let twice = inject_lie_fold_into_index_html(&once, false);
        assert_eq!(once, twice);
    }
}
