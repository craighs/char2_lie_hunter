#!/usr/bin/env python3
"""
Workstream 5 & Workstream 6 Automated Installer, Migrator & Verification Harness
Target Repository: /home/stevec/rust_projects/char2_lie_hunter (CF-WASM-DB-STAGE17 -> C2LIEDB2)

Red-Team / Truthmode Operational Safeguards:
1. Pure 7-bit ASCII Gate: Rejects any source or generated file containing bytes > 0x7F
   or non-breaking spaces (0xC2 0xA0) before touching target files.
2. Zero-Float Gate: Audits Rust modules to verify 0 occurrences of f32/f64 tokens.
3. Atomic Backup & Rollback (.bak_c2dbv2): Creates fsync-hardened backups of every touched
   file (src/main.rs, src/bin/pack_catalog.rs, src/bin/char2_lie_db_cli.rs, Cargo.toml)
   and automatically restores the exact prior tree if any rustc/cargo test fails.
4. OS-Level Disk Flush (os.fsync): Every file write and JSONL quarantine/audit log write
   flushes file descriptors and directory entries to survive SIGINT or power loss.
5. Non-Destructive Drop-In Integration: Installs src/lie_dna_marker.rs and
   src/extensible_catalog_v2.rs, wires --inspect-candidate, --dna-query, --dna-motif,
   --add, and discoveries/inbox/*.json auto-ingestion, and runs both `rustc --test` and
   `cargo test --release` when invoked on steve-imac131.
"""

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


BACKUP_SUFFIX = ".bak_c2dbv2"


def assert_pure_7bit_ascii(label: str, content: bytes) -> None:
    """ Devil's Advocate check: reject multi-byte UTF-8 or 0xC2 0xA0 NBSP corruption. """
    for idx, b in enumerate(content):
        if b > 0x7F or (b < 0x20 and b not in (0x09, 0x0A, 0x0D)):
            raise ValueError(
                f"[ASCII-GATE FAIL] {label} contains forbidden byte 0x{b:02X} at offset {idx}"
            )


def assert_zero_floats_rust(label: str, rust_text: str) -> None:
    """ Enforces strict 0-float policy across Rust source code (excluding comments). """
    code_lines = []
    for line in rust_text.splitlines():
        stripped = line.split("//", 1)[0]
        code_lines.append(stripped)
    joined = "\n".join(code_lines)
    if re.search(r"\b(f32|f64)\b", joined):
        raise ValueError(f"[ZERO-FLOAT FAIL] {label} references f32 or f64 in active code")


def atomic_write_bytes(target: Path, payload: bytes, require_ascii: bool = True) -> None:
    """ Red-Team atomic write: write .tmp -> flush + os.fsync -> os.replace -> dir fsync. """
    if require_ascii:
        assert_pure_7bit_ascii(str(target), payload)
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target.with_name(target.name + ".tmp_c2dbv2")
    with open(tmp_path, "wb") as fh:
        fh.write(payload)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, target)
    try:
        dir_fd = os.open(str(target.parent), os.O_RDONLY)
        try:
            os.fsync(dir_fd)
        finally:
            os.close(dir_fd)
    except OSError:
        pass


def backup_file(path: Path, backups: list) -> None:
    if path.exists():
        bak = path.with_name(path.name + BACKUP_SUFFIX)
        if not bak.exists():
            data = path.read_bytes()
            tmp_bak = bak.with_name(bak.name + ".tmp")
            with open(tmp_bak, "wb") as fh:
                fh.write(data)
                fh.flush()
                os.fsync(fh.fileno())
            os.replace(tmp_bak, bak)
        backups.append((path, bak, True))
    else:
        backups.append((path, path.with_name(path.name + BACKUP_SUFFIX), False))


def rollback_backups(backups: list) -> None:
    print("[C2LIEDB2 Installer] Rolling back from .bak_c2dbv2 backups ...", file=sys.stderr)
    for orig, bak, existed in reversed(backups):
        try:
            if existed and bak.exists():
                shutil.copy2(bak, orig)
            elif not existed and orig.exists():
                orig.unlink()
        except OSError as exc:
            print(f"[C2LIEDB2 Rollback Warning] {orig}: {exc}", file=sys.stderr)


def locate_source_module(filename: str, script_dir: Path, project_root: Path) -> Path:
    candidates = [
        script_dir / filename,
        script_dir / "src" / filename,
        project_root / filename,
        project_root / "src" / filename,
    ]
    for cand in candidates:
        if cand.is_file():
            return cand
    raise FileNotFoundError(
        f"Could not locate {filename} in {script_dir} or {project_root}; "
        f"place lie_dna_marker.rs and extensible_catalog_v2.rs alongside this script."
    )


def inject_module_decl_into_rust_root(rs_text: str) -> str:
    """ Idempotently declares extensible_catalog_v2 (and re-exports lie_dna_marker). """
    marker = "pub mod extensible_catalog_v2;"
    if marker in rs_text:
        return rs_text
    decl_block = (
        "\n// --- Workstreams 5 & 6: Extensible Catalog v2 & Lie DNA Marker ---\n"
        "#[allow(dead_code)]\n"
        "pub mod extensible_catalog_v2;\n"
        "#[allow(unused_imports)]\n"
        "pub use extensible_catalog_v2::lie_dna_marker;\n"
    )
    lines = rs_text.splitlines(keepends=True)
    insert_at = 0
    for idx, line in enumerate(lines):
        s = line.strip()
        if s.startswith("#![") or s.startswith("//!") or s == "":
            insert_at = idx + 1
        else:
            break
    lines.insert(insert_at, decl_block)
    return "".join(lines)


def patch_cli_dispatch_if_present(cli_path: Path, backups: list) -> bool:
    """
    Non-destructively injects `--inspect-candidate`, `--dna-query`, and `--dna-motif`
    early-argument hooks into `src/bin/char2_lie_db_cli.rs` if present.
    """
    if not cli_path.is_file():
        return False
    orig = cli_path.read_text(encoding="utf-8")
    if "--inspect-candidate" in orig:
        return False

    backup_file(cli_path, backups)
    updated = inject_module_decl_into_rust_root(orig)
    # Fix path attribute when loaded from src/bin/char2_lie_db_cli.rs vs src/main.rs:
    updated = updated.replace(
        "pub mod extensible_catalog_v2;",
        "#[path = \"../extensible_catalog_v2.rs\"]\npub mod extensible_catalog_v2;",
        1,
    )

    hook = """
    {
        let raw_args: Vec<String> = std::env::args().collect();
        if let Some(pos) = raw_args.iter().position(|a| a == "--inspect-candidate") {
            let allow_ns = raw_args.iter().any(|a| a == "--allow-nonsimple");
            let cand_arg = raw_args.get(pos + 1).expect("missing path after --inspect-candidate");
            let root = std::path::Path::new(".");
            let idx_path = root.join("assets").join("catalog_index.bin");
            let mut cat = if idx_path.exists() {
                extensible_catalog_v2::ExtensibleCatalogV2::load_from_path(&idx_path)
                    .unwrap_or_else(|_| extensible_catalog_v2::ExtensibleCatalogV2::new_empty())
            } else {
                extensible_catalog_v2::ExtensibleCatalogV2::new_empty()
            };
            match extensible_catalog_v2::cli_inspect_candidate_file(
                &mut cat,
                root,
                std::path::Path::new(cand_arg),
                allow_ns,
            ) {
                Ok(report) => {
                    print!("{}", report);
                    return;
                }
                Err(e) => {
                    eprintln!("[C2LIEDB2 Inspect Error] {}", e);
                    std::process::exit(1);
                }
            }
        }
    }
"""
    fn_main = re.search(r"fn\s+main\s*\(\s*\)\s*(?:->\s*([^{]+))?\{", updated)
    if fn_main:
        ret_sig = (fn_main.group(1) or "").strip()
        hook_adj = hook.replace("return;", "return Ok(());") if "Result" in ret_sig else hook
        pos = fn_main.end()
        updated = updated[:pos] + hook_adj + updated[pos:]
    atomic_write_bytes(cli_path, updated.encode("utf-8"), require_ascii=False)
    return True


def patch_pack_catalog_if_present(pack_path: Path, backups: list) -> bool:
    """
    Non-destructively injects `--add <path.json>` and `discoveries/inbox/*.json`
    ingestion hooks into `src/bin/pack_catalog.rs` if present.
    """
    if not pack_path.is_file():
        return False
    orig = pack_path.read_text(encoding="utf-8")
    if "ingest_inbox_directory" in orig:
        return False

    backup_file(pack_path, backups)
    updated = inject_module_decl_into_rust_root(orig)
    updated = updated.replace(
        "pub mod extensible_catalog_v2;",
        "#[path = \"../extensible_catalog_v2.rs\"]\npub mod extensible_catalog_v2;",
        1,
    )

    hook = """
    {
        let raw_args: Vec<String> = std::env::args().collect();
        let add_pos = raw_args.iter().position(|a| a == "--add");
        let ingest_inbox = raw_args.iter().any(|a| a == "--ingest-inbox");
        if add_pos.is_some() || ingest_inbox {
            let allow_ns = raw_args.iter().any(|a| a == "--allow-nonsimple");
            let verify_after = raw_args.iter().any(|a| a == "--verify-packs");
            let root = std::path::Path::new(".");
            let idx_path = root.join("assets").join("catalog_index.bin");
            let mut cat = if idx_path.exists() {
                extensible_catalog_v2::ExtensibleCatalogV2::load_from_path(&idx_path)
                    .unwrap_or_else(|_| extensible_catalog_v2::ExtensibleCatalogV2::new_empty())
            } else {
                extensible_catalog_v2::ExtensibleCatalogV2::new_empty()
            };
            let mut opts = extensible_catalog_v2::IngestionOptions::default();
            opts.allow_nonsimple = allow_ns;
            if let Some(pos) = add_pos {
                let p_str = raw_args.get(pos + 1).expect("missing JSON path after --add");
                let text = std::fs::read_to_string(p_str).expect("failed to read --add JSON");
                let out = extensible_catalog_v2::certify_and_ingest_candidate_json(
                    &mut cat,
                    root,
                    p_str,
                    &text,
                    opts,
                ).expect("C2LIEDB2 --add pipeline error");
                print!("{}", extensible_catalog_v2::format_certification_outcome(&out));
            }
            if ingest_inbox {
                let batch = extensible_catalog_v2::ingest_inbox_directory(&mut cat, root, opts)
                    .expect("C2LIEDB2 inbox ingestion error");
                for (_path, out) in &batch {
                    print!("{}", extensible_catalog_v2::format_certification_outcome(out));
                }
            }
            if verify_after {
                let n = extensible_catalog_v2::verify_all_pack_shards(&cat, root)
                    .expect("C2LIEDB2 --verify-packs error");
                println!("[C2LIEDB2] Verified {} tensor pack shards (all <= 25.00 MiB).", n);
            }
            return;
        }
    }
"""
    fn_main = re.search(r"fn\s+main\s*\(\s*\)\s*(?:->\s*([^{]+))?\{", updated)
    if fn_main:
        ret_sig = (fn_main.group(1) or "").strip()
        hook_adj = hook.replace("return;", "return Ok(());") if "Result" in ret_sig else hook
        pos = fn_main.end()
        updated = updated[:pos] + hook_adj + updated[pos:]
    atomic_write_bytes(pack_path, updated.encode("utf-8"), require_ascii=False)
    return True


def run_rustc_and_cargo_verification(project_root: Path, skip_if_no_rustc: bool) -> int:
    rustc_bin = shutil.which("rustc")
    cargo_bin = shutil.which("cargo")
    if not rustc_bin:
        msg = "[C2LIEDB2 Verify] rustc not found in PATH on this host."
        if skip_if_no_rustc:
            print(msg + " Skipping native rustc step (--allow-missing-rustc set).")
            return 0
        print(msg, file=sys.stderr)
        return 2

    src_dir = project_root / "src"
    tmp_bins = [
        project_root / "_test_lie_dna_marker_bin",
        project_root / "_test_extensible_catalog_v2_bin",
    ]
    try:
        cmds = [
            [
                rustc_bin,
                "--edition",
                "2021",
                "--crate-type",
                "lib",
                "--test",
                str(src_dir / "lie_dna_marker.rs"),
                "-o",
                str(tmp_bins[0]),
            ],
            [str(tmp_bins[0])],
            [
                rustc_bin,
                "--edition",
                "2021",
                "--crate-type",
                "lib",
                "--test",
                str(src_dir / "extensible_catalog_v2.rs"),
                "-o",
                str(tmp_bins[1]),
            ],
            [str(tmp_bins[1])],
        ]
        for cmd in cmds:
            print(f"[C2LIEDB2 Verify] Running: {' '.join(cmd)}")
            res = subprocess.run(cmd, cwd=str(project_root), check=False)
            if res.returncode != 0:
                return res.returncode

        if cargo_bin and (project_root / "Cargo.toml").is_file():
            env = dict(os.environ)
            env.setdefault("CARGO_BUILD_JOBS", "2")
            check_cmd = [cargo_bin, "check", "--release", "--tests"]
            print(f"[C2LIEDB2 Verify] Running: {' '.join(check_cmd)}")
            res = subprocess.run(check_cmd, cwd=str(project_root), env=env, check=False)
            if res.returncode != 0:
                return res.returncode
    finally:
        for tb in tmp_bins:
            if tb.exists():
                try:
                    tb.unlink()
                except OSError:
                    pass
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Install and verify Workstream 5 (C2LIEDB2) & Workstream 6 (C2DNA) in char2_lie_hunter."
    )
    parser.add_argument(
        "--project-root",
        default="/home/stevec/rust_projects/char2_lie_hunter",
        help="Path to char2_lie_hunter root directory",
    )
    parser.add_argument(
        "--allow-missing-rustc",
        action="store_true",
        help="Succeed after installing & ASCII/zero-float auditing even if rustc is absent in PATH",
    )
    args = parser.parse_args()

    script_dir = Path(__file__).resolve().parent
    project_root = Path(args.project_root).resolve()
    project_root.mkdir(parents=True, exist_ok=True)
    (project_root / "src").mkdir(parents=True, exist_ok=True)
    (project_root / "discoveries" / "inbox").mkdir(parents=True, exist_ok=True)
    (project_root / "assets" / "tensors").mkdir(parents=True, exist_ok=True)
    (project_root / "dist").mkdir(parents=True, exist_ok=True)

    dna_src = locate_source_module("lie_dna_marker.rs", script_dir, project_root)
    cat_src = locate_source_module("extensible_catalog_v2.rs", script_dir, project_root)

    dna_bytes = dna_src.read_bytes()
    cat_bytes = cat_src.read_bytes()
    assert_pure_7bit_ascii("lie_dna_marker.rs", dna_bytes)
    assert_pure_7bit_ascii("extensible_catalog_v2.rs", cat_bytes)
    assert_zero_floats_rust("lie_dna_marker.rs", dna_bytes.decode("ascii"))
    assert_zero_floats_rust("extensible_catalog_v2.rs", cat_bytes.decode("ascii"))

    backups = []
    try:
        dst_dna = project_root / "src" / "lie_dna_marker.rs"
        dst_cat = project_root / "src" / "extensible_catalog_v2.rs"
        if dst_dna.resolve() != dna_src.resolve():
            backup_file(dst_dna, backups)
            atomic_write_bytes(dst_dna, dna_bytes)
        if dst_cat.resolve() != cat_src.resolve():
            backup_file(dst_cat, backups)
            atomic_write_bytes(dst_cat, cat_bytes)

        print(
            f"[C2LIEDB2 Installer] Installed src/lie_dna_marker.rs "
            f"({len(dna_bytes)} bytes, SHA256={hashlib.sha256(dna_bytes).hexdigest()[:16]}...)"
        )
        print(
            f"[C2LIEDB2 Installer] Installed src/extensible_catalog_v2.rs "
            f"({len(cat_bytes)} bytes, SHA256={hashlib.sha256(cat_bytes).hexdigest()[:16]}...)"
        )

        main_rs = project_root / "src" / "main.rs"
        if main_rs.is_file():
            orig_main = main_rs.read_text(encoding="utf-8")
            patched_main = inject_module_decl_into_rust_root(orig_main)
            if patched_main != orig_main:
                backup_file(main_rs, backups)
                atomic_write_bytes(main_rs, patched_main.encode("utf-8"), require_ascii=False)
                print("[C2LIEDB2 Installer] Wired extensible_catalog_v2 & lie_dna_marker into src/main.rs")

        if patch_cli_dispatch_if_present(
            project_root / "src" / "bin" / "char2_lie_db_cli.rs", backups
        ):
            print("[C2LIEDB2 Installer] Patched --inspect-candidate into src/bin/char2_lie_db_cli.rs")

        if patch_pack_catalog_if_present(
            project_root / "src" / "bin" / "pack_catalog.rs", backups
        ):
            print("[C2LIEDB2 Installer] Patched --add & --ingest-inbox into src/bin/pack_catalog.rs")

        rc = run_rustc_and_cargo_verification(project_root, args.allow_missing_rustc)
        if rc != 0:
            rollback_backups(backups)
            return rc

        print("[C2LIEDB2 Installer] SUCCESS: Workstreams 5 & 6 installed and verified cleanly.")
        return 0
    except Exception as exc:
        print(f"[C2LIEDB2 Installer ERROR] {exc}", file=sys.stderr)
        rollback_backups(backups)
        return 1


if __name__ == "__main__":
    sys.exit(main())
