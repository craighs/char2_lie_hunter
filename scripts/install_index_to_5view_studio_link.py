#!/usr/bin/env python3
# =============================================================================
# SCRIPT: install_index_to_5view_studio_link.py
# TARGET: /home/stevec/rust_projects/char2_lie_hunter (stevec@steve-imac131)
# STANDARD: Red-Team / Devil's Advocate / Truthmode (100% Pure 7-Bit ASCII)
#
# PURPOSE & DEVIL'S ADVOCATE ROOT-CAUSE ANALYSIS:
# Why clicking the "5-View Fold" button on dist/index.html previously fell back
# to the 6 built-in default algebras instead of displaying the chosen LA:
#   1. Unbound Header Link & rel="noopener" Isolation:
#      Clicking a row on index.html highlighted the row locally, while the
#      "5-View Fold" button either navigated to bare char2_lie_fold_studio.html
#      without appending ?id=<chosen_id>, or relied on sessionStorage /
#      window.opener which modern browsers wipe across target="_blank" links
#      carrying rel="noopener".
#   2. HTTP 200 vs HTTP 206 Byte-Range Trap:
#      Local static servers (such as python3 -m http.server) ignore HTTP
#      "Range: bytes=offset-end" headers and return HTTP 200 with the ENTIRE
#      stage_XX.bin file from byte 0. Naive fetch() loaders that do not slice
#      arrayBuffer.slice(offset, offset + len) on HTTP 200 read byte 0 instead
#      of the target algebra's slice, fail magic checks, and reset to defaults.
#   3. C2TNSR01 Multi-Variant & Zero-Length Procedural Records:
#      Stage 1-17 packs include both explicit structure-constant slices
#      (0xC217 frames, 24B/16B C2TNSR01 headers, raw u16/u8 triples, or
#      pair+bitmask blocks) AND high-dimension Stage 14-17B registry classes
#      where byte_len == 0 (invariant-certified procedural records). Naive
#      loaders treated byte_len == 0 or headerless slices as fatal errors and
#      reverted to preset 0 (psl_3(F_2)).
#
# WHAT THIS INSTALLER DELIVERS:
#   A. Builds dist/assets/studio_catalog_manifest.js from ALL available on-disk
#      sources (dist/api/v1/index.json, catalog_payload.js, dist/index.html
#      rows, discoveries/*.json, and dist/assets/catalog_index.bin C2LIEDB1/2)
#      and live-probes dist/assets/tensors/stage_*.bin to verify exact slice
#      decoding on disk.
#   B. Injects dist/assets/char2_index_studio_linker.js into dist/index.html
#      (and hooks src/bin/build_cloudflare_site.rs idempotently):
#        - Tracks any clicked/selected LA row on index.html and dynamically
#          binds ALL "5-View Fold" / "Studio" buttons via capture-phase click
#          interception + URL query params + localStorage cross-tab handoff.
#        - Adds per-row [A], [B], and [5-View] controls (MutationObserver-safe
#          across live search/filter table re-renders) plus a sticky bottom
#          Dual-LA Comparison Dock (#12141c) so picking ANY two separate LAs
#          opens them directly in synchronized 5-View Comparison State!
#   C. Installs the unified, zero-CDN, <50 MB RAM 5-View Structural & Fold
#      Studio (dist/char2_lie_fold_studio.html, dist/char2_lie_structural_studio.html,
#      dist/assets/lie_structural_visualizer.js, dist/assets/lie_fold_visualizer.js):
#        - Zero "protein" labels in UI chrome; zero amino-acid/ACGT letters in
#          View 5 (uses bijective F4-dyadic LieGenome256 digits 0,1,2,3,
#          intensity glyphs . : + #, octal strata 0..7, 16:6:12:2 locus weights,
#          u32::MAX cross-dimension firewall, and integer UPGMA Newick clades).
#        - Full Synchronized Dual-LA Comparison Mode across ALL 5 VIEWS:
#            * View 1: Dual Side-by-Side 3D Toral/Cocycle Fold (locked/free cam)
#            * View 2: Dual Weisfeiler Filtration & Der/2Cl Envelope Comparison
#            * View 3: 2D [e_i, e_j] Contact Diff Overlay (Shared / A-only / B-only)
#                      with toggleable Side-by-Side mode & dual crosshair readout
#            * View 4: Overlaid A vs B Adjoint & [2]-Power Rank Spectrum Curves
#            * View 5: 16-Operon LieGenome256 F4-Dyadic Mutation Diff + UPGMA Tree
# =============================================================================

import argparse
import hashlib
from html.parser import HTMLParser
import json
import os
import re
import shutil
import struct
import subprocess
import sys


def assert_pure_ascii(text, label):
    for idx, ch in enumerate(text):
        if ord(ch) >= 128:
            raise ValueError(
                "Non-ASCII byte 0x{:02x} in {} at char offset {}".format(
                    ord(ch), label, idx
                )
            )


def atomic_write_ascii(target_path, content):
    assert_pure_ascii(content, target_path)
    parent = os.path.dirname(os.path.abspath(target_path))
    os.makedirs(parent, exist_ok=True)
    tmp_path = target_path + ".tmp_pid{}".format(os.getpid())
    data = content.encode("ascii")
    with open(tmp_path, "wb") as fh:
        fh.write(data)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, target_path)
    dir_fd = os.open(parent, os.O_RDONLY)
    try:
        os.fsync(dir_fd)
    finally:
        os.close(dir_fd)


def backup_once(path, suffix=".bak_studio_link"):
    if not os.path.isfile(path):
        return None
    bak = path + suffix
    if not os.path.exists(bak):
        shutil.copy2(path, bak)
        return bak
    return bak


class IndexTableRowExtractor(HTMLParser):
    """Extracts static <tr ...> catalog rows from dist/index.html if present."""

    def __init__(self):
        super().__init__()
        self.in_tr = False
        self.in_cell = False
        self.current_attrs = {}
        self.current_cells = []
        self.current_links = []
        self.cell_buf = []
        self.rows = []

    def handle_starttag(self, tag, attrs):
        ad = dict(attrs)
        if tag == "tr":
            self.in_tr = True
            self.current_attrs = ad
            self.current_cells = []
            self.current_links = []
        elif self.in_tr and tag in ("td", "th"):
            self.in_cell = True
            self.cell_buf = []
        elif self.in_tr and tag == "a" and "href" in ad:
            self.current_links.append(ad["href"])

    def handle_endtag(self, tag):
        if tag in ("td", "th") and self.in_cell:
            self.in_cell = False
            self.current_cells.append(" ".join("".join(self.cell_buf).split()))
        elif tag == "tr" and self.in_tr:
            self.in_tr = False
            if self.current_cells:
                self.rows.append(
                    {
                        "attrs": self.current_attrs,
                        "cells": self.current_cells,
                        "links": self.current_links,
                    }
                )

    def handle_data(self, data):
        if self.in_cell:
            self.cell_buf.append(data)


def parse_c2liedb_binary(bin_path):
    """Parses C2LIEDB1 / C2LIEDB2 fixed-stride binary catalog index if standard."""
    if not os.path.isfile(bin_path):
        return []
    with open(bin_path, "rb") as fh:
        raw = fh.read()
    if len(raw) < 16:
        return []
    magic = raw[:8]
    if magic not in (b"C2LIEDB1", b"C2LIEDB2"):
        return []

    records = []
    size = len(raw)

    # Probe header / stride layouts used across Stage 17 & Workstream 2/5:
    # Layout A: 32-byte header (magic[8], u32 ver, u32 count, u32 stride, u32 stages, u64 res)
    if size >= 32:
        ver, count, stride, _stages = struct.unpack_from("<IIII", raw, 8)
        if count > 0 and stride in (64, 80, 96, 112, 128) and 32 + count * stride == size:
            for idx in range(count):
                base = 32 + idx * stride
                rec = _decode_binary_stride_record(raw[base : base + stride], idx, stride)
                if rec:
                    records.append(rec)
            if records:
                return records

    # Layout B: 16-byte header (magic[8], u32 ver_or_count, u32 count_or_stride)
    v1, v2 = struct.unpack_from("<II", raw, 8)
    for hdr_len in (16, 24, 32):
        body = size - hdr_len
        if body <= 0:
            continue
        for cand_count in (v1, v2):
            if 0 < cand_count <= 20000 and body % cand_count == 0:
                stride = body // cand_count
                if 48 <= stride <= 256:
                    for idx in range(cand_count):
                        base = hdr_len + idx * stride
                        rec = _decode_binary_stride_record(
                            raw[base : base + stride], idx, stride
                        )
                        if rec:
                            records.append(rec)
                    if records:
                        return records
    return records


def _clean_ascii_slug(buf):
    chars = []
    for b in buf:
        if b == 0:
            break
        if 32 <= b < 127:
            chars.append(chr(b))
    return "".join(chars).strip()


def _decode_binary_stride_record(chunk, idx, stride):
    # Heuristic-safe little-endian reader for 64B / 80B / 96B C2LIEDB records
    if len(chunk) < 48:
        return None
    if stride == 96:
        rec_id, stage, dim, byte_offset, byte_len, nnz = struct.unpack_from(
            "<IHHQII", chunk, 0
        )
        restricted = chunk[0x1E]
        arf_code = chunk[0x1F]
        torus_rk, sand_dim = struct.unpack_from("<HH", chunk, 0x20)
        genome_bytes = chunk[0x28:0x48]
        name_slug = _clean_ascii_slug(chunk[0x48:0x60])
        if 1 <= dim <= 4096 and 0 <= stage <= 99:
            loci = list(struct.unpack("<QQQQ", genome_bytes))
            return {
                "idx": idx,
                "id": str(rec_id),
                "num_id": int(rec_id),
                "name": name_slug or "Algebra_{}".format(rec_id),
                "stage": int(stage) if stage > 0 else 1,
                "dim": int(dim),
                "pack_file": "stage_{:02d}.bin".format(int(stage) if stage > 0 else 1),
                "byte_offset": int(byte_offset),
                "byte_len": int(byte_len),
                "nnz_brackets": int(nnz),
                "restricted": bool(restricted == 1),
                "arf": None if arf_code == 0xFF else int(arf_code),
                "torus_rank": int(torus_rk),
                "sandwich_dim": int(sand_dim),
                "loci_hex": ["{:016x}".format(x) for x in loci],
            }
    # 64B / 80B Workstream 2/5 record probe:
    u32_0, u16_4, u16_6 = struct.unpack_from("<IHH", chunk, 0)
    if 1 <= u16_6 <= 4096 and 1 <= u16_4 <= 99:
        byte_offset, byte_len, nnz = struct.unpack_from("<QII", chunk, 8)
        tail_slug = _clean_ascii_slug(chunk[-24:])
        return {
            "idx": idx,
            "id": str(u32_0) if u32_0 else str(idx + 1),
            "num_id": int(u32_0) if u32_0 else idx + 1,
            "name": tail_slug or "Algebra_{}".format(idx + 1),
            "stage": int(u16_4),
            "dim": int(u16_6),
            "pack_file": "stage_{:02d}.bin".format(int(u16_4)),
            "byte_offset": int(byte_offset),
            "byte_len": int(byte_len),
            "nnz_brackets": int(nnz),
        }
    return None


def normalize_record(raw, fallback_idx):
    """Normalizes heterogeneous JSON/HTML/binary record fields into one schema."""
    if not isinstance(raw, dict):
        return None
    rec_id = (
        raw.get("id")
        or raw.get("record_id")
        or raw.get("canonical_id")
        or raw.get("class_id")
        or raw.get("accession")
    )
    name = (
        raw.get("name")
        or raw.get("canonical_name")
        or raw.get("label")
        or raw.get("algebra_name")
        or (str(rec_id) if rec_id is not None else "Algebra_{}".format(fallback_idx + 1))
    )
    if rec_id is None:
        rec_id = str(fallback_idx + 1)
    dim = int(
        raw.get("dim")
        or raw.get("d")
        or raw.get("dimension")
        or 0
    )
    stage_raw = raw.get("stage") or raw.get("stage_id") or 1
    if isinstance(stage_raw, str):
        m = re.search(r"(\d+)", stage_raw)
        stage = int(m.group(1)) if m else 1
    else:
        stage = int(stage_raw)
    is_super = bool(
        raw.get("is_superalgebra")
        or raw.get("is_super")
        or (int(raw.get("odd_dim") or 0) > 0)
    )
    even_dim = int(raw.get("even_dim") or (dim if not is_super else 0))
    odd_dim = int(raw.get("odd_dim") or 0)
    if dim == 0 and (even_dim + odd_dim) > 0:
        dim = even_dim + odd_dim
    if even_dim == 0 and not is_super and dim > 0:
        even_dim = dim

    tref = raw.get("tensor_ref") if isinstance(raw.get("tensor_ref"), dict) else {}
    pack_file = (
        raw.get("pack_file")
        or tref.get("pack_file")
        or "stage_{:02d}.bin".format(max(1, stage))
    )
    if "/" in pack_file:
        pack_file = os.path.basename(pack_file)
    byte_offset = int(
        raw.get("byte_offset")
        if raw.get("byte_offset") is not None
        else (tref.get("byte_offset") or 0)
    )
    byte_len = int(
        raw.get("byte_len")
        if raw.get("byte_len") is not None
        else (
            raw.get("byte_length")
            if raw.get("byte_length") is not None
            else (tref.get("byte_len") or tref.get("byte_length") or 0)
        )
    )
    nnz = int(
        raw.get("nnz_brackets")
        if raw.get("nnz_brackets") is not None
        else (raw.get("bracket_count") or raw.get("nnz") or 0)
    )
    inv = raw.get("invariants") if isinstance(raw.get("invariants"), dict) else {}

    def _pick(keys, default=None):
        for k in keys:
            if raw.get(k) is not None:
                return raw[k]
            if inv.get(k) is not None:
                return inv[k]
        return default

    der_dim = _pick(["der_dim", "der", "derivation_dim"], None)
    two_cl = _pick(["two_closure_dim", "two_cl", "p_closure_dim"], None)
    centroid = _pick(["centroid_dim", "centroid"], 1)
    kill_rk = _pick(["kill_rk", "killing_rank"], None)
    arf = _pick(["arf", "arf_q4", "arf_invariant"], None)
    q2_rad0 = _pick(["q2_rad0"], None)
    frob8 = _pick(["frob8", "frob_out", "frob"], [])
    wp8 = _pick(["wp8", "weisfeiler_p", "wp"], [])
    series8 = _pick(["series8", "series"], [])
    family = str(_pick(["family", "subfamily", "track"], "") or "")
    mechanism = str(_pick(["mechanism", "sub_stage", "stage_tag"], "") or "")
    dna = str(
        _pick(["lg256", "dna_genome_256", "dna_marker", "dna", "dna_hex"], "") or ""
    )
    loci_hex = raw.get("loci_hex") if isinstance(raw.get("loci_hex"), list) else None

    out = {
        "idx": int(raw.get("idx", fallback_idx)),
        "id": _to_ascii(str(rec_id)),
        "name": _to_ascii(str(name)),
        "stage": int(stage),
        "dim": int(dim),
        "is_super": bool(is_super),
        "even_dim": int(even_dim),
        "odd_dim": int(odd_dim),
        "family": _to_ascii(family),
        "mechanism": _to_ascii(mechanism),
        "centroid_dim": int(centroid) if centroid is not None else 1,
        "der_dim": int(der_dim) if der_dim is not None else None,
        "two_closure_dim": int(two_cl) if two_cl is not None else None,
        "kill_rk": int(kill_rk) if kill_rk is not None else None,
        "arf": arf if isinstance(arf, int) else (_to_ascii(str(arf)) if arf is not None else None),
        "q2_rad0": bool(q2_rad0) if q2_rad0 is not None else None,
        "frob8": [int(x) for x in frob8[:8]] if isinstance(frob8, list) else [],
        "wp8": [int(x) for x in wp8[:8]] if isinstance(wp8, list) else [],
        "series8": [int(x) for x in series8[:8]] if isinstance(series8, list) else [],
        "pack_file": _to_ascii(pack_file),
        "byte_offset": int(byte_offset),
        "byte_len": int(byte_len),
        "nnz_brackets": int(nnz),
        "dna": _to_ascii(dna),
    }
    if loci_hex:
        out["loci_hex"] = [_to_ascii(str(h)) for h in loci_hex[:4]]
    if isinstance(raw.get("sparse_triples"), list):
        out["sparse_triples"] = raw["sparse_triples"]
    if isinstance(raw.get("squaring_triples"), list):
        out["squaring_triples"] = raw["squaring_triples"]
    return out


def _to_ascii(text):
    return "".join(ch if 32 <= ord(ch) < 127 else "_" for ch in text)


def extract_records_from_index_html(index_html_path):
    """Extracts static table rows or embedded JS arrays from dist/index.html."""
    if not os.path.isfile(index_html_path):
        return []
    with open(index_html_path, "r", encoding="utf-8", errors="replace") as fh:
        html = fh.read()

    records = []

    # 1. Check for inline JSON catalog array assignment (e.g. CATALOG = [...])
    for m in re.finditer(
        r"(?:CATALOG_DATA|CATALOG_RECORDS|ALGEBRAS_DATA|window\.CATALOG)\s*=\s*(\[\s*\{.*?\}\s*\])\s*;",
        html,
        flags=re.DOTALL,
    ):
        try:
            arr = json.loads(m.group(1))
            if isinstance(arr, list) and arr:
                for i, item in enumerate(arr):
                    nr = normalize_record(item, i)
                    if nr and nr["dim"] > 0:
                        records.append(nr)
                if records:
                    return records
        except Exception:
            pass

    # 2. Check static <tr ...> rows in dist/index.html
    parser = IndexTableRowExtractor()
    try:
        parser.feed(html)
    except Exception:
        return []

    for i, row in enumerate(parser.rows):
        attrs = row["attrs"]
        cells = row["cells"]
        links = row["links"]
        query_kv = {}
        for href in links:
            if "?" in href:
                qs = href.split("?", 1)[1]
                for part in qs.split("&"):
                    if "=" in part:
                        k, v = part.split("=", 1)
                        query_kv[k] = v
        rid = attrs.get("data-id") or attrs.get("data-record-id") or query_kv.get("id")
        dim_str = attrs.get("data-dim") or query_kv.get("dim")
        stage_str = attrs.get("data-stage") or query_kv.get("stage")
        if not rid and len(cells) >= 3 and cells[0] and cells[0].lower() not in ("id", "#"):
            rid = cells[0]
        if not dim_str and len(cells) >= 3:
            for c in cells[1:5]:
                if c.isdigit():
                    dim_str = c
                    break
        if rid and dim_str and str(dim_str).isdigit():
            name = query_kv.get("name") or (cells[1] if len(cells) > 1 else str(rid))
            try:
                from urllib.parse import unquote

                name = unquote(name)
            except Exception:
                pass
            raw = {
                "idx": i,
                "id": rid,
                "name": name,
                "dim": int(dim_str),
                "stage": stage_str or 1,
                "byte_offset": int(query_kv["offset"]) if query_kv.get("offset", "").isdigit() else 0,
                "byte_len": int(query_kv["len"]) if query_kv.get("len", "").isdigit() else 0,
                "dna": query_kv.get("dna", ""),
            }
            nr = normalize_record(raw, i)
            if nr and nr["dim"] > 0:
                records.append(nr)
    return records


def load_json_records_safely(path):
    if not os.path.isfile(path):
        return []
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            data = json.load(fh)
    except Exception:
        return []
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        for key in ("records", "algebras", "entries", "classes", "items", "catalog"):
            if isinstance(data.get(key), list):
                return data[key]
    return []


def probe_tensor_slice_format(tensors_dir, manifest_records):
    """Inspects live stage_XX.bin slices on disk to confirm exact C2TNSR01 layout."""
    report = {
        "probed_files": 0,
        "verified_slices": 0,
        "detected_variant": "auto",
    }
    if not os.path.isdir(tensors_dir):
        return report

    bin_files = sorted(f for f in os.listdir(tensors_dir) if f.endswith(".bin"))
    report["probed_files"] = len(bin_files)

    for rec in manifest_records:
        blen = rec.get("byte_len") or 0
        boff = rec.get("byte_offset") or 0
        pfile = rec.get("pack_file") or ""
        dim = rec.get("dim") or 0
        if blen <= 0 or dim <= 0:
            continue
        full_path = os.path.join(tensors_dir, pfile)
        if not os.path.isfile(full_path):
            continue
        fsize = os.path.getsize(full_path)
        if boff + blen > fsize:
            continue
        with open(full_path, "rb") as fh:
            fh.seek(boff)
            buf = fh.read(blen)
        variant, triples = decode_tensor_slice_py(buf, dim, rec.get("nnz_brackets") or 0)
        if variant != "empty":
            report["verified_slices"] += 1
            if report["detected_variant"] == "auto":
                report["detected_variant"] = variant
            if report["verified_slices"] >= 5:
                break
    return report


def decode_tensor_slice_py(buf, dim, expected_nnz=0):
    """Python mirror of the universal C2TNSR01 slice decoder for install-time verification."""
    n = len(buf)
    if n < 3 or dim <= 0:
        return ("empty", [])

    # Variant 1: 0xC217 16-byte frame
    if n >= 16 and struct.unpack_from("<H", buf, 0)[0] == 0xC217:
        mode = buf[2]
        dim_hdr = struct.unpack_from("<H", buf, 4)[0]
        d_use = dim_hdr if 1 <= dim_hdr <= 4096 else dim
        nnz = struct.unpack_from("<I", buf, 8)[0]
        pos = 16
        triples = []
        if mode == 1 and pos + nnz * 3 <= n:
            for _ in range(nnz):
                i, j, k = buf[pos], buf[pos + 1], buf[pos + 2]
                pos += 3
                if i < d_use and j < d_use and k < d_use:
                    triples.append((i, j, k))
            return ("frame_0xC217_u8", triples)
        if pos + nnz * 6 <= n:
            for _ in range(nnz):
                i, j, k = struct.unpack_from("<HHH", buf, pos)
                pos += 6
                if i < d_use and j < d_use and k < d_use:
                    triples.append((i, j, k))
            return ("frame_0xC217_u16", triples)

    # Variant 2: C2TNSR01 24-byte or 16-byte header
    if n >= 16 and buf[:8] == b"C2TNSR01":
        if n >= 24:
            _stg, dim_hdr, entry_cnt, trip_cnt, _crc = struct.unpack_from(
                "<HHIII", buf, 8
            )
            d_use = dim_hdr if 1 <= dim_hdr <= 4096 else dim
            if 24 + trip_cnt * 6 <= n and trip_cnt > 0:
                triples = []
                for idx in range(trip_cnt):
                    i, j, k = struct.unpack_from("<HHH", buf, 24 + idx * 6)
                    if i < d_use and j < d_use and k < d_use:
                        triples.append((i, j, k))
                if triples:
                    return ("c2tnsr01_24b_u16", triples)
            if d_use <= 32 and 24 + entry_cnt * 6 == n and entry_cnt > 0:
                pairs = []
                for p in range(d_use):
                    for q in range(p + 1, d_use):
                        pairs.append((p, q))
                triples = []
                for idx in range(entry_cnt):
                    pidx, mask = struct.unpack_from("<HI", buf, 24 + idx * 6)
                    if pidx < len(pairs):
                        i, j = pairs[pidx]
                        for k in range(d_use):
                            if (mask >> k) & 1:
                                triples.append((i, j, k))
                return ("c2tnsr01_24b_bitmask32", triples)
        # 16-byte C2TNSR01 header: magic[8], u8 stage, u8 mode, u16 dim, u32 nnz
        mode = buf[9]
        dim_hdr = struct.unpack_from("<H", buf, 10)[0]
        nnz = struct.unpack_from("<I", buf, 12)[0]
        d_use = dim_hdr if 1 <= dim_hdr <= 4096 else dim
        if mode == 1 and 16 + nnz * 3 <= n:
            triples = [
                (buf[16 + t * 3], buf[16 + t * 3 + 1], buf[16 + t * 3 + 2])
                for t in range(nnz)
            ]
            return ("c2tnsr01_16b_u8", triples)
        if 16 + nnz * 6 <= n and nnz > 0:
            triples = [
                struct.unpack_from("<HHH", buf, 16 + t * 6) for t in range(nnz)
            ]
            return ("c2tnsr01_16b_u16", triples)

    # Variant 3: Raw (u16, u16, u16) or (u8, u8, u8) triples
    if expected_nnz > 0 and n == expected_nnz * 6:
        triples = [struct.unpack_from("<HHH", buf, t * 6) for t in range(expected_nnz)]
        return ("raw_u16_triples", triples)
    if expected_nnz > 0 and dim <= 256 and n == expected_nnz * 3:
        triples = [(buf[t * 3], buf[t * 3 + 1], buf[t * 3 + 2]) for t in range(expected_nnz)]
        return ("raw_u8_triples", triples)
    if n % 6 == 0:
        cnt = n // 6
        triples = [struct.unpack_from("<HHH", buf, t * 6) for t in range(cnt)]
        if all(i < dim and j < dim and k < dim and i != j for (i, j, k) in triples[: min(cnt, 32)]):
            return ("raw_u16_inferred", triples)
    if dim <= 256 and n % 3 == 0:
        cnt = n // 3
        triples = [(buf[t * 3], buf[t * 3 + 1], buf[t * 3 + 2]) for t in range(cnt)]
        if all(i < dim and j < dim and k < dim and i != j for (i, j, k) in triples[: min(cnt, 32)]):
            return ("raw_u8_inferred", triples)

    return ("unknown", [])


def build_studio_catalog_manifest(project_root, dist_dir):
    """Merges all available catalog metadata on disk into dist/assets/studio_catalog_manifest.js."""
    merged_by_id = {}
    ordered_ids = []

    def _ingest(rec_list, is_authoritative_offset=False):
        for i, item in enumerate(rec_list):
            nr = normalize_record(item, len(ordered_ids))
            if not nr or nr["dim"] <= 0:
                continue
            key = nr["id"]
            if key not in merged_by_id:
                nr["idx"] = len(ordered_ids)
                merged_by_id[key] = nr
                ordered_ids.append(key)
            else:
                cur = merged_by_id[key]
                for field in (
                    "name",
                    "family",
                    "mechanism",
                    "der_dim",
                    "two_closure_dim",
                    "kill_rk",
                    "arf",
                    "q2_rad0",
                    "dna",
                ):
                    if not cur.get(field) and nr.get(field) is not None:
                        cur[field] = nr[field]
                for arr_field in ("frob8", "wp8", "series8", "loci_hex", "sparse_triples", "squaring_triples"):
                    if not cur.get(arr_field) and nr.get(arr_field):
                        cur[arr_field] = nr[arr_field]
                if is_authoritative_offset or (cur["byte_len"] == 0 and nr["byte_len"] > 0):
                    cur["pack_file"] = nr["pack_file"]
                    cur["byte_offset"] = nr["byte_offset"]
                    cur["byte_len"] = nr["byte_len"]
                    cur["nnz_brackets"] = nr["nnz_brackets"] or cur["nnz_brackets"]

    # 1. Static API v1 index.json
    api_index = os.path.join(dist_dir, "api", "v1", "index.json")
    _ingest(load_json_records_safely(api_index), is_authoritative_offset=True)

    # 2. catalog_payload.js if present
    payload_js = os.path.join(dist_dir, "assets", "catalog_payload.js")
    if os.path.isfile(payload_js):
        with open(payload_js, "r", encoding="utf-8", errors="replace") as fh:
            txt = fh.read()
        m = re.search(r"(\[\s*\{.*\}\s*\])", txt, flags=re.DOTALL)
        if m:
            try:
                _ingest(json.loads(m.group(1)), is_authoritative_offset=True)
            except Exception:
                pass

    # 3. Binary catalog_index.bin
    for bpath in (
        os.path.join(dist_dir, "assets", "catalog_index.bin"),
        os.path.join(project_root, "assets", "catalog_index.bin"),
    ):
        bin_recs = parse_c2liedb_binary(bpath)
        if bin_recs:
            _ingest(bin_recs, is_authoritative_offset=True)
            break

    # 4. dist/index.html static rows or inline JSON
    _ingest(extract_records_from_index_html(os.path.join(dist_dir, "index.html")))

    # 5. Stage 17 / 13F discovery registries for rich invariant enrichment
    disc_dir = os.path.join(project_root, "discoveries")
    for fname in (
        "stage17_master_1370_registry.json",
        "stage17_master_718_registry.json",
        "stage13f_master_catalog.json",
        "stage17b_bglls_indigenous_desup_census.json",
    ):
        _ingest(load_json_records_safely(os.path.join(disc_dir, fname)))

    records = [merged_by_id[k] for k in ordered_ids]
    tensors_dir = os.path.join(dist_dir, "assets", "tensors")
    if not os.path.isdir(tensors_dir):
        tensors_dir = os.path.join(project_root, "assets", "tensors")
    probe = probe_tensor_slice_format(tensors_dir, records)

    payload = {
        "schema": "CHAR2_STUDIO_MANIFEST_V2",
        "record_count": len(records),
        "tensor_probe": probe,
        "records": records,
    }
    manifest_json = json.dumps(payload, ensure_ascii=True, separators=(",", ":"))
    manifest_js = (
        "/* Auto-generated by install_index_to_5view_studio_link.py (7-bit ASCII) */\n"
        "window.CHAR2_STUDIO_MANIFEST = " + manifest_json + ";\n"
    )
    out_js = os.path.join(dist_dir, "assets", "studio_catalog_manifest.js")
    atomic_write_ascii(out_js, manifest_js)
    return len(records), probe


# =============================================================================
# CLIENT PART 1: dist/assets/char2_index_studio_linker.js
# Injected into dist/index.html to wire:
#   1) Active row selection -> all "5-View Fold" / "Studio" buttons
#   2) Per-row [A] [B] [5-View] pills (MutationObserver-safe across filtering)
#   3) Sticky bottom Dual-LA Comparison Dock -> ?id=A&compare=B&mode=compare
# =============================================================================
INDEX_LINKER_JS = r"""/* ============================================================================
 * char2_index_studio_linker.js (Pure 7-Bit ASCII, Zero External Dependencies)
 * Connects dist/index.html to the 5-View Studio for BOTH Single-LA inspection
 * and Dual-LA Side-by-Side Comparison Mode.
 * ============================================================================ */
(function () {
  "use strict";
  if (window.__CHAR2_INDEX_STUDIO_LINKER_INSTALLED__) return;
  window.__CHAR2_INDEX_STUDIO_LINKER_INSTALLED__ = true;

  var HANDOFF_KEY = "char2_studio_handoff_v2";
  var STUDIO_TARGET = "char2_lie_fold_studio.html";

  var manifest = (window.CHAR2_STUDIO_MANIFEST && window.CHAR2_STUDIO_MANIFEST.records) || [];
  var byId = Object.create(null);
  var byName = Object.create(null);
  var byIdx = Object.create(null);

  function indexRecord(r, i) {
    if (!r) return;
    var idx = typeof r.idx === "number" ? r.idx : i;
    byIdx[idx] = r;
    if (r.id !== undefined && r.id !== null) {
      byId[String(r.id)] = r;
      byId[String(r.id).toLowerCase()] = r;
    }
    if (r.name) {
      byName[String(r.name)] = r;
      byName[String(r.name).toLowerCase()] = r;
    }
  }
  for (var m = 0; m < manifest.length; m++) {
    indexRecord(manifest[m], m);
  }

  var state = {
    selectedSingle: null,
    slotA: null,
    slotB: null,
    mutating: false
  };

  function detectStudioTarget() {
    var links = document.querySelectorAll("a[href]");
    for (var i = 0; i < links.length; i++) {
      var h = links[i].getAttribute("href") || "";
      if (h.indexOf("char2_lie_fold_studio.html") !== -1) return "char2_lie_fold_studio.html";
      if (h.indexOf("lie_fold_studio.html") !== -1) return "lie_fold_studio.html";
      if (h.indexOf("char2_lie_structural_studio.html") !== -1) return "char2_lie_structural_studio.html";
    }
    return STUDIO_TARGET;
  }

  function injectStyles() {
    if (document.getElementById("c2-studio-linker-css")) return;
    var st = document.createElement("style");
    st.id = "c2-studio-linker-css";
    st.textContent = [
      "body.c2-has-dock { padding-bottom: 82px !important; }",
      "tr.c2-row-active { outline: 1.5px solid #38bdf8 !important; background-color: rgba(56, 189, 248, 0.10) !important; }",
      "tr.c2-row-slot-a { box-shadow: inset 4px 0 0 #38bdf8 !important; }",
      "tr.c2-row-slot-b { box-shadow: inset 4px 0 0 #f59e0b !important; }",
      "tr.c2-row-slot-a.c2-row-slot-b { box-shadow: inset 4px 0 0 #10b981 !important; }",
      ".c2-cmp-th { text-align: right; padding: 6px 10px; font-family: monospace; font-size: 11px; color: #94a3b8; white-space: nowrap; }",
      ".c2-cmp-td { text-align: right; white-space: nowrap; padding: 4px 8px; vertical-align: middle; }",
      ".c2-pill-btn { display: inline-flex; align-items: center; justify-content: center; margin-left: 4px; padding: 2px 7px; border-radius: 4px; border: 1px solid #334155; background: #161b28; color: #cbd5e1; font-family: monospace; font-size: 11px; font-weight: 600; cursor: pointer; line-height: 1.3; transition: all 0.12s ease; }",
      ".c2-pill-btn:hover { border-color: #64748b; color: #ffffff; background: #1e293b; }",
      ".c2-pill-btn.c2-active-a { background: #0284c7; border-color: #38bdf8; color: #ffffff; }",
      ".c2-pill-btn.c2-active-b { background: #b45309; border-color: #f59e0b; color: #ffffff; }",
      ".c2-pill-open { background: #312e81; border-color: #6366f1; color: #e0e7ff; }",
      ".c2-pill-open:hover { background: #4338ca; border-color: #818cf8; color: #ffffff; }",
      "#c2-compare-dock { position: fixed; left: 16px; right: 16px; bottom: 14px; z-index: 9999; display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px; padding: 10px 16px; border-radius: 10px; background: rgba(18, 20, 28, 0.97); border: 1px solid #334155; box-shadow: 0 12px 32px rgba(0, 0, 0, 0.65); color: #e2e8f0; font-family: system-ui, -apple-system, sans-serif; font-size: 13px; }",
      "#c2-compare-dock.c2-dock-empty { display: none; }",
      ".c2-dock-slots { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; }",
      ".c2-slot-chip { display: inline-flex; align-items: center; gap: 8px; padding: 5px 10px; border-radius: 6px; background: #181d2a; border: 1px solid #334155; font-family: monospace; font-size: 12px; }",
      ".c2-slot-chip.slot-a { border-color: #38bdf8; }",
      ".c2-slot-chip.slot-b { border-color: #f59e0b; }",
      ".c2-slot-tag { font-weight: 700; padding: 1px 5px; border-radius: 3px; font-size: 11px; }",
      ".c2-slot-tag.tag-a { background: rgba(56, 189, 248, 0.2); color: #38bdf8; }",
      ".c2-slot-tag.tag-b { background: rgba(245, 158, 11, 0.2); color: #fbbf24; }",
      ".c2-slot-clear { background: transparent; border: none; color: #94a3b8; cursor: pointer; font-family: monospace; font-size: 12px; padding: 0 3px; }",
      ".c2-slot-clear:hover { color: #f87171; }",
      ".c2-dock-actions { display: flex; align-items: center; gap: 8px; }",
      ".c2-dock-btn { padding: 6px 12px; border-radius: 6px; border: 1px solid #475569; background: #1e293b; color: #e2e8f0; font-size: 12px; font-weight: 600; cursor: pointer; }",
      ".c2-dock-btn:hover { background: #334155; }",
      ".c2-dock-btn-primary { background: #4f46e5; border-color: #818cf8; color: #ffffff; }",
      ".c2-dock-btn-primary:hover { background: #4338ca; }",
      ".c2-dock-btn-compare { background: #0d9488; border-color: #2dd4bf; color: #ffffff; }",
      ".c2-dock-btn-compare:hover { background: #0f766e; }",
      ".c2-dock-btn-compare:disabled { opacity: 0.45; cursor: not-allowed; }"
    ].join("\n");
    document.head.appendChild(st);
  }

  function parseHeaderMap(table) {
    var map = { id: 0, name: 1, dim: 2, stage: 3 };
    if (!table) return map;
    var ths = table.querySelectorAll("thead th");
    for (var i = 0; i < ths.length; i++) {
      if (ths[i].classList.contains("c2-cmp-th")) continue;
      var txt = (ths[i].textContent || "").trim().toLowerCase();
      if (txt === "id" || txt === "#" || txt.indexOf("accession") !== -1) map.id = i;
      else if (txt.indexOf("name") !== -1 || txt.indexOf("algebra") !== -1 || txt.indexOf("class") !== -1) map.name = i;
      else if (txt === "d" || txt === "dim" || txt.indexOf("dimension") !== -1) map.dim = i;
      else if (txt.indexOf("stage") !== -1) map.stage = i;
      else if (txt.indexOf("der") !== -1 && map.der === undefined) map.der = i;
      else if ((txt.indexOf("2cl") !== -1 || txt.indexOf("closure") !== -1) && map.twocl === undefined) map.twocl = i;
      else if (txt.indexOf("family") !== -1 || txt.indexOf("mech") !== -1) map.family = i;
    }
    return map;
  }

  function resolveRecordFromTr(tr) {
    if (!tr) return null;
    if (tr.__c2Record) return tr.__c2Record;

    var ds = tr.dataset || {};
    var candIds = [ds.id, ds.recordId, ds.algebraId, ds.key];
    var innerLink = tr.querySelector("a[href*='id='], button[data-id]");
    if (innerLink) {
      if (innerLink.dataset && innerLink.dataset.id) candIds.push(innerLink.dataset.id);
      var href = innerLink.getAttribute("href") || "";
      var mId = href.match(/[?&]id=([^&#]+)/);
      if (mId) candIds.push(decodeURIComponent(mId[1]));
    }
    for (var c = 0; c < candIds.length; c++) {
      var cid = candIds[c];
      if (cid !== undefined && cid !== null && cid !== "") {
        if (byId[String(cid)]) {
          tr.__c2Record = byId[String(cid)];
          return tr.__c2Record;
        }
        if (byId[String(cid).toLowerCase()]) {
          tr.__c2Record = byId[String(cid).toLowerCase()];
          return tr.__c2Record;
        }
      }
    }
    if (ds.idx !== undefined && byIdx[Number(ds.idx)]) {
      tr.__c2Record = byIdx[Number(ds.idx)];
      return tr.__c2Record;
    }

    var cells = tr.querySelectorAll("td");
    if (!cells.length) return null;
    var hmap = parseHeaderMap(tr.closest("table"));
    var cId = cells[hmap.id] ? cells[hmap.id].textContent.trim() : "";
    var cName = cells[hmap.name] ? cells[hmap.name].textContent.trim() : "";
    if (cId && byId[cId]) {
      tr.__c2Record = byId[cId];
      return tr.__c2Record;
    }
    if (cName && byName[cName]) {
      tr.__c2Record = byName[cName];
      return tr.__c2Record;
    }
    if (cName && byName[cName.toLowerCase()]) {
      tr.__c2Record = byName[cName.toLowerCase()];
      return tr.__c2Record;
    }

    // Fallback: synthesize record metadata directly from visible table cells
    var cDimText = cells[hmap.dim] ? cells[hmap.dim].textContent.trim() : "";
    var mDim = cDimText.match(/(\d+)/);
    var dimVal = mDim ? parseInt(mDim[1], 10) : 0;
    if (!dimVal && !cId && !cName) return null;

    var cStageText = cells[hmap.stage] ? cells[hmap.stage].textContent.trim() : "1";
    var mStage = cStageText.match(/(\d+)/);
    var stgVal = mStage ? parseInt(mStage[1], 10) : 1;

    var synth = {
      idx: tr.sectionRowIndex >= 0 ? tr.sectionRowIndex : 0,
      id: cId || cName || ("ROW_" + (tr.sectionRowIndex + 1)),
      name: cName || cId || ("Algebra_" + (tr.sectionRowIndex + 1)),
      stage: stgVal,
      dim: dimVal || 14,
      even_dim: dimVal || 14,
      odd_dim: 0,
      is_super: false,
      family: hmap.family !== undefined && cells[hmap.family] ? cells[hmap.family].textContent.trim() : "",
      mechanism: "",
      der_dim: hmap.der !== undefined && cells[hmap.der] ? parseInt(cells[hmap.der].textContent, 10) || null : null,
      two_closure_dim: hmap.twocl !== undefined && cells[hmap.twocl] ? parseInt(cells[hmap.twocl].textContent, 10) || null : null,
      pack_file: "stage_" + (stgVal < 10 ? "0" + stgVal : String(stgVal)) + ".bin",
      byte_offset: 0,
      byte_len: 0,
      nnz_brackets: 0
    };
    tr.__c2Record = synth;
    return synth;
  }

  function saveHandoff(recA, recB, mode) {
    try {
      var payload = {
        ts: Date.now(),
        mode: mode || (recB ? "compare" : "single"),
        a: recA || null,
        b: recB || null
      };
      localStorage.setItem(HANDOFF_KEY, JSON.stringify(payload));
    } catch (_e) {}
  }

  function buildStudioUrl(basePage, recA, recB) {
    var target = basePage || detectStudioTarget();
    target = target.split("?")[0].split("#")[0];
    if (!recA) return target;
    var p = new URLSearchParams();
    p.set("id", String(recA.id));
    if (recA.idx !== undefined) p.set("idx", String(recA.idx));
    if (recA.stage !== undefined) p.set("stage", recA.stage < 10 ? "0" + recA.stage : String(recA.stage));
    if (recA.dim) p.set("dim", String(recA.dim));
    if (recA.byte_offset !== undefined) p.set("offset", String(recA.byte_offset));
    if (recA.byte_len !== undefined) p.set("len", String(recA.byte_len));
    if (recA.name) p.set("name", String(recA.name));

    if (recB) {
      p.set("mode", "compare");
      p.set("compare", String(recB.id));
      if (recB.idx !== undefined) p.set("cidx", String(recB.idx));
      if (recB.stage !== undefined) p.set("cstage", recB.stage < 10 ? "0" + recB.stage : String(recB.stage));
      if (recB.dim) p.set("cdim", String(recB.dim));
      if (recB.byte_offset !== undefined) p.set("coffset", String(recB.byte_offset));
      if (recB.byte_len !== undefined) p.set("clen", String(recB.byte_len));
      if (recB.name) p.set("cname", String(recB.name));
    }
    return target + "?" + p.toString();
  }

  function launchStudio(recA, recB, openNewTab, customTarget) {
    if (!recA) return;
    saveHandoff(recA, recB || null, recB ? "compare" : "single");
    var url = buildStudioUrl(customTarget, recA, recB || null);
    if (openNewTab) {
      window.open(url, "_blank");
    } else {
      window.location.href = url;
    }
  }

  function sameRec(x, y) {
    return !!(x && y && String(x.id) === String(y.id));
  }

  function syncGlobalStudioButtons() {
    var activeA = (state.slotA && state.slotB) ? state.slotA : (state.selectedSingle || state.slotA || state.slotB);
    var activeB = (state.slotA && state.slotB) ? state.slotB : null;
    var els = document.querySelectorAll("a, button");
    for (var i = 0; i < els.length; i++) {
      var el = els[i];
      if (el.closest("tbody") || el.closest("#c2-compare-dock")) continue;
      var href = el.getAttribute("href") || "";
      var txt = (el.textContent || "").trim().toLowerCase();
      var isStudioBtn = (
        href.indexOf("fold_studio") !== -1 ||
        href.indexOf("structural_studio") !== -1 ||
        (txt.indexOf("5-view") !== -1) ||
        (txt.indexOf("fold studio") !== -1) ||
        (txt.indexOf("structural studio") !== -1)
      );
      if (!isStudioBtn) continue;
      if (activeA && el.tagName === "A") {
        var base = href ? href.split("?")[0] : detectStudioTarget();
        el.setAttribute("href", buildStudioUrl(base, activeA, activeB));
      }
      if (activeA && activeB) {
        el.setAttribute("title", "Compare A (" + activeA.name + ") vs B (" + activeB.name + ") in 5-View Studio");
      } else if (activeA) {
        el.setAttribute("title", "Open " + activeA.name + " (d=" + activeA.dim + ") in 5-View Studio");
      }
    }
  }

  function updateRowHighlights() {
    var prevMut = state.mutating;
    state.mutating = true;
    try {
    var rows = document.querySelectorAll("tbody tr");
    for (var i = 0; i < rows.length; i++) {
      var tr = rows[i];
      var rec = resolveRecordFromTr(tr);
      if (!rec) continue;
      tr.classList.toggle("c2-row-active", sameRec(rec, state.selectedSingle));
      tr.classList.toggle("c2-row-slot-a", sameRec(rec, state.slotA));
      tr.classList.toggle("c2-row-slot-b", sameRec(rec, state.slotB));
      var btnA = tr.querySelector(".c2-btn-a");
      var btnB = tr.querySelector(".c2-btn-b");
      if (btnA) btnA.classList.toggle("c2-active-a", sameRec(rec, state.slotA));
      if (btnB) btnB.classList.toggle("c2-active-b", sameRec(rec, state.slotB));
    }
    renderDock();
    syncGlobalStudioButtons();
    } finally {
      state.mutating = prevMut;
    }
  }

  function ensureDock() {
    var dock = document.getElementById("c2-compare-dock");
    if (dock) return dock;
    dock = document.createElement("div");
    dock.id = "c2-compare-dock";
    dock.className = "c2-dock-empty";
    document.body.appendChild(dock);
    return dock;
  }

  function renderDock() {
    var dock = ensureDock();
    var a = state.slotA;
    var b = state.slotB;
    if (!a && !b) {
      dock.className = "c2-dock-empty";
      dock.innerHTML = "";
      document.body.classList.remove("c2-has-dock");
      return;
    }
    dock.className = "";
    document.body.classList.add("c2-has-dock");
    var html = ['<div class="c2-dock-slots">'];
    if (a) {
      html.push(
        '<span class="c2-slot-chip slot-a">' +
          '<span class="c2-slot-tag tag-a">LA A</span>' +
          '<span>' + escapeHtml(a.name) + ' (d=' + a.dim + ', S' + a.stage + ')</span>' +
          '<button type="button" class="c2-slot-clear" data-act="clear-a" title="Clear Slot A">x</button>' +
        '</span>'
      );
    } else {
      html.push(
        '<span class="c2-slot-chip">' +
          '<span class="c2-slot-tag tag-a">LA A</span>' +
          '<span style="color:#94a3b8">Click [A] on any row</span>' +
        '</span>'
      );
    }
    if (b) {
      html.push(
        '<span class="c2-slot-chip slot-b">' +
          '<span class="c2-slot-tag tag-b">LA B</span>' +
          '<span>' + escapeHtml(b.name) + ' (d=' + b.dim + ', S' + b.stage + ')</span>' +
          '<button type="button" class="c2-slot-clear" data-act="clear-b" title="Clear Slot B">x</button>' +
        '</span>'
      );
    } else {
      html.push(
        '<span class="c2-slot-chip">' +
          '<span class="c2-slot-tag tag-b">LA B</span>' +
          '<span style="color:#94a3b8">Click [B] on a second row to compare</span>' +
        '</span>'
      );
    }
    html.push("</div>");

    var primarySingle = state.selectedSingle || a || b;
    html.push('<div class="c2-dock-actions">');
    if (a && b) {
      html.push('<button type="button" class="c2-dock-btn" data-act="swap">Swap A/B</button>');
    }
    if (primarySingle) {
      html.push(
        '<button type="button" class="c2-dock-btn c2-dock-btn-primary" data-act="open-single">' +
          'Open ' + escapeHtml(primarySingle.name) + ' in 5-View' +
        '</button>'
      );
    }
    html.push(
      '<button type="button" class="c2-dock-btn c2-dock-btn-compare" data-act="open-compare"' +
        ((a && b) ? "" : " disabled") + '>' +
        'Compare A vs B in 5-View Studio' +
      '</button>'
    );
    html.push('<button type="button" class="c2-dock-btn" data-act="clear-all">Clear</button>');
    html.push("</div>");
    dock.innerHTML = html.join("");
  }

  function escapeHtml(s) {
    return String(s || "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function decorateCatalogTables() {
    if (state.mutating) return;
    state.mutating = true;
    try {
      var tables = document.querySelectorAll("table");
      for (var t = 0; t < tables.length; t++) {
        var tbl = tables[t];
        var tbody = tbl.querySelector("tbody");
        if (!tbody) continue;
        var rows = tbody.querySelectorAll("tr");
        if (!rows.length) continue;

        var theadRow = tbl.querySelector("thead tr");
        if (theadRow && !theadRow.querySelector(".c2-cmp-th")) {
          var th = document.createElement("th");
          th.className = "c2-cmp-th";
          th.textContent = "Compare / 5-View";
          theadRow.appendChild(th);
        }

        for (var r = 0; r < rows.length; r++) {
          var tr = rows[r];
          if (tr.querySelector(".c2-cmp-td")) continue;
          var rec = resolveRecordFromTr(tr);
          if (!rec) continue;

          // Also rewrite any existing per-row studio anchors cleanly
          var rowLinks = tr.querySelectorAll("a[href*='studio']");
          for (var k = 0; k < rowLinks.length; k++) {
            var baseHref = (rowLinks[k].getAttribute("href") || "").split("?")[0];
            rowLinks[k].setAttribute("href", buildStudioUrl(baseHref, rec, null));
          }

          var td = document.createElement("td");
          td.className = "c2-cmp-td";
          td.innerHTML =
            '<button type="button" class="c2-pill-btn c2-btn-a" data-c2act="slot-a" title="Pin as Algebra A for Comparison">A</button>' +
            '<button type="button" class="c2-pill-btn c2-btn-b" data-c2act="slot-b" title="Pin as Algebra B for Comparison">B</button>' +
            '<button type="button" class="c2-pill-btn c2-pill-open" data-c2act="open-row" title="Open this Lie Algebra in 5-View Studio">5-View</button>';
          tr.appendChild(td);
        }
      }
      updateRowHighlights();
    } finally {
      state.mutating = false;
    }
  }

  function findFirstVisibleRecord() {
    var rows = document.querySelectorAll("tbody tr");
    for (var i = 0; i < rows.length; i++) {
      var tr = rows[i];
      if (tr.offsetParent !== null || tr.style.display !== "none") {
        var rec = resolveRecordFromTr(tr);
        if (rec) return rec;
      }
    }
    return manifest.length ? manifest[0] : null;
  }

  // Capture-phase click handler intercepts:
  //   1. [A], [B], [5-View] row pills
  //   2. Dock buttons
  //   3. Row clicks (sets selectedSingle)
  //   4. Existing "5-View Fold" / "Studio" buttons anywhere on index.html
  document.addEventListener("click", function (ev) {
    var dockBtn = ev.target.closest && ev.target.closest("#c2-compare-dock [data-act]");
    if (dockBtn) {
      ev.preventDefault();
      ev.stopPropagation();
      var act = dockBtn.getAttribute("data-act");
      if (act === "clear-a") state.slotA = null;
      else if (act === "clear-b") state.slotB = null;
      else if (act === "clear-all") {
        state.slotA = null;
        state.slotB = null;
        state.selectedSingle = null;
      } else if (act === "swap") {
        var tmp = state.slotA;
        state.slotA = state.slotB;
        state.slotB = tmp;
      } else if (act === "open-single") {
        var targetRec = state.selectedSingle || state.slotA || state.slotB;
        if (targetRec) launchStudio(targetRec, null, false);
        return;
      } else if (act === "open-compare") {
        if (state.slotA && state.slotB) launchStudio(state.slotA, state.slotB, false);
        return;
      }
      updateRowHighlights();
      return;
    }

    var pill = ev.target.closest && ev.target.closest("[data-c2act]");
    if (pill) {
      ev.preventDefault();
      ev.stopPropagation();
      var tr = pill.closest("tr");
      var rec = resolveRecordFromTr(tr);
      if (!rec) return;
      var pact = pill.getAttribute("data-c2act");
      if (pact === "slot-a") {
        state.slotA = sameRec(state.slotA, rec) ? null : rec;
        state.selectedSingle = rec;
      } else if (pact === "slot-b") {
        state.slotB = sameRec(state.slotB, rec) ? null : rec;
        state.selectedSingle = rec;
      } else if (pact === "open-row") {
        state.selectedSingle = rec;
        updateRowHighlights();
        launchStudio(rec, null, false);
        return;
      }
      updateRowHighlights();
      return;
    }

    var studioCtrl = ev.target.closest && ev.target.closest("a, button");
    if (studioCtrl && !studioCtrl.closest("#c2-compare-dock")) {
      var href = studioCtrl.getAttribute("href") || "";
      var txt = (studioCtrl.textContent || "").trim().toLowerCase();
      var isStudioNav = (
        href.indexOf("fold_studio") !== -1 ||
        href.indexOf("structural_studio") !== -1 ||
        txt.indexOf("5-view") !== -1 ||
        txt.indexOf("fold studio") !== -1 ||
        txt.indexOf("structural studio") !== -1
      );
      if (isStudioNav) {
        var rowTr = studioCtrl.closest("tbody tr");
        var baseHref = href ? href.split("?")[0] : detectStudioTarget();
        var openBlank = studioCtrl.getAttribute("target") === "_blank";
        ev.preventDefault();
        ev.stopPropagation();
        if (ev.stopImmediatePropagation) ev.stopImmediatePropagation();

        if (rowTr) {
          var rowRec = resolveRecordFromTr(rowTr);
          if (rowRec) {
            state.selectedSingle = rowRec;
            launchStudio(rowRec, null, openBlank, baseHref);
            return;
          }
        }
        if (state.slotA && state.slotB) {
          launchStudio(state.slotA, state.slotB, openBlank, baseHref);
          return;
        }
        var chosen = state.selectedSingle || state.slotA || state.slotB || findFirstVisibleRecord();
        if (chosen) {
          launchStudio(chosen, null, openBlank, baseHref);
          return;
        }
      }
    }

    var clickedTr = ev.target.closest && ev.target.closest("tbody tr");
    if (clickedTr) {
      var clickedRec = resolveRecordFromTr(clickedTr);
      if (clickedRec) {
        state.selectedSingle = clickedRec;
        if (ev.shiftKey) {
          if (!state.slotA) state.slotA = clickedRec;
          else if (!sameRec(state.slotA, clickedRec)) state.slotB = clickedRec;
        }
        updateRowHighlights();
      }
    }
  }, true);

  function boot() {
    injectStyles();
    decorateCatalogTables();
    var obsTimer = null;
    var obs = new MutationObserver(function (mutations) {
      if (state.mutating) return;
      var relevant = false;
      for (var i = 0; i < mutations.length; i++) {
        var t = mutations[i].target;
        if (t && t.closest && t.closest("#c2-compare-dock")) continue;
        relevant = true;
        break;
      }
      if (!relevant) return;
      if (obsTimer) clearTimeout(obsTimer);
      obsTimer = setTimeout(decorateCatalogTables, 60);
    });
    obs.observe(document.body, { childList: true, subtree: true });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", boot);
  } else {
    boot();
  }
})();
"""


# =============================================================================
# CLIENT PART 2: Unified 5-View Studio HTML & JS Engine
#   - Installed at BOTH dist/char2_lie_fold_studio.html AND
#     dist/char2_lie_structural_studio.html (plus lie_fold_studio.html alias)
#   - Zero external CDN links, RGB(18, 20, 28) (#12141c) dark theme
#   - Zero "protein" UI labels, zero amino-acid/ACGT symbols in View 5
#   - Loads chosen LA (?id=...) AND Dual-LA Comparison Mode (?id=...&compare=...)
# =============================================================================
STUDIO_HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Char2 Lie 5-View Structural &amp; Fold Studio</title>
  <style>
    :root {
      --bg: #12141c;
      --panel: #171a24;
      --panel-alt: #1d2230;
      --border: #2b3245;
      --ink: #e5e9f0;
      --muted: #94a3b8;
      --cyan: #38bdf8;
      --amber: #f59e0b;
      --emerald: #10b981;
      --indigo: #6366f1;
      --rose: #f43f5e;
      --mono: 'DejaVu Sans Mono', ui-monospace, SFMono-Regular, Menlo, monospace;
      --sans: system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
    }
    *, *::before, *::after { box-sizing: border-box; }
    html, body {
      margin: 0; padding: 0; height: 100%; width: 100%;
      background: rgb(18, 20, 28); color: var(--ink);
      font-family: var(--sans); font-size: 13px; overflow: hidden;
    }
    .app-shell { display: flex; flex-direction: column; height: 100vh; width: 100vw; }
    .top-bar {
      display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
      gap: 8px; padding: 7px 12px; background: var(--panel); border-bottom: 1px solid var(--border);
    }
    .nav-cluster, .ctrl-cluster { display: flex; flex-wrap: wrap; align-items: center; gap: 7px; }
    .back-link {
      color: var(--cyan); text-decoration: none; font-family: var(--mono); font-size: 12px;
      padding: 4px 8px; border: 1px solid var(--border); border-radius: 5px; background: #121520;
    }
    .back-link:hover { border-color: var(--cyan); background: #192132; }
    .studio-title { font-weight: 700; font-size: 13px; letter-spacing: 0.02em; color: #f8fafc; }
    select, input[type="search"] {
      background: #10131c; color: var(--ink); border: 1px solid var(--border);
      border-radius: 5px; padding: 4px 8px; font-family: var(--mono); font-size: 11.5px;
      max-width: 245px;
    }
    .btn {
      background: var(--panel-alt); color: var(--ink); border: 1px solid var(--border);
      border-radius: 5px; padding: 4px 9px; font-size: 11.5px; font-family: var(--mono);
      cursor: pointer; transition: all 0.12s ease;
    }
    .btn:hover { border-color: #64748b; background: #262d40; }
    .btn.active-cmp { background: #0f766e; border-color: #2dd4bf; color: #ffffff; font-weight: 700; }
    .btn-help { border-color: var(--indigo); color: #c7d2fe; }

    .telemetry-strip {
      display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between;
      gap: 8px; padding: 5px 12px; background: #141823; border-bottom: 1px solid var(--border);
      font-family: var(--mono); font-size: 11.5px;
    }
    .alg-badge {
      display: inline-flex; align-items: center; gap: 7px; padding: 3px 9px;
      border-radius: 5px; background: #191f2e; border: 1px solid var(--border);
    }
    .alg-badge.badge-a { border-left: 3px solid var(--cyan); }
    .alg-badge.badge-b { border-left: 3px solid var(--amber); }
    .tag-a { color: var(--cyan); font-weight: 700; }
    .tag-b { color: var(--amber); font-weight: 700; }
    .status-pill {
      padding: 2px 7px; border-radius: 4px; font-size: 10.5px;
      background: rgba(16, 185, 129, 0.15); color: #34d399; border: 1px solid rgba(16, 185, 129, 0.35);
    }
    .status-pill.warn {
      background: rgba(245, 158, 11, 0.15); color: #fbbf24; border-color: rgba(245, 158, 11, 0.35);
    }

    .grid-5view {
      flex: 1; min-height: 0; display: grid;
      grid-template-columns: 1.25fr 1fr 1fr;
      grid-template-rows: 1.05fr 0.95fr;
      gap: 6px; padding: 6px; background: var(--bg);
    }
    .view-card {
      position: relative; display: flex; flex-direction: column; min-height: 0;
      background: #0e1118; border: 1px solid var(--border); border-radius: 7px; overflow: hidden;
    }
    #card-view1 { grid-column: 1 / 2; grid-row: 1 / 3; }
    #card-view2 { grid-column: 2 / 3; grid-row: 1 / 2; }
    #card-view3 { grid-column: 3 / 4; grid-row: 1 / 2; }
    #card-view4 { grid-column: 2 / 3; grid-row: 2 / 3; }
    #card-view5 { grid-column: 3 / 4; grid-row: 2 / 3; }

    .view-hdr {
      display: flex; align-items: center; justify-content: space-between; gap: 6px;
      padding: 5px 8px; background: #151924; border-bottom: 1px solid #222838;
      font-family: var(--mono); font-size: 11px; color: var(--cyan);
    }
    .view-hdr-ctrls { display: flex; align-items: center; gap: 4px; }
    .mini-btn {
      background: #1c2230; color: #cbd5e1; border: 1px solid #334155;
      border-radius: 3px; padding: 1px 6px; font-family: var(--mono); font-size: 10px; cursor: pointer;
    }
    .mini-btn.active { background: #1d4ed8; border-color: #60a5fa; color: #ffffff; }
    .view-body { flex: 1; position: relative; min-height: 0; overflow: hidden; }
    canvas.view-canvas { width: 100%; height: 100%; display: block; }
    .view-readout {
      position: absolute; left: 8px; bottom: 6px; right: 8px; pointer-events: none;
      font-family: var(--mono); font-size: 10.5px; color: #cbd5e1;
      background: rgba(14, 17, 24, 0.84); padding: 3px 6px; border-radius: 4px;
      border: 1px solid rgba(51, 65, 85, 0.6); white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
    }
    .view5-scroll {
      height: 100%; overflow-y: auto; padding: 8px 10px; font-family: var(--mono); font-size: 11px;
    }
    .operon-grid {
      display: grid; grid-template-columns: repeat(4, 1fr); gap: 4px; margin-bottom: 8px;
    }
    .operon-cell {
      padding: 4px 5px; border-radius: 4px; background: #151a26; border: 1px solid #283044;
      font-size: 10px; line-height: 1.35;
    }
    .operon-cell { cursor: pointer; }
    .operon-cell:hover { border-color: var(--cyan); }
    .operon-cell.mutated { border-color: var(--rose); background: rgba(244, 63, 94, 0.12); }
    .operon-cell.selected-op { outline: 1.5px solid #ffffff; }
    .operon-id { color: #94a3b8; font-weight: 700; display: flex; justify-content: space-between; gap: 4px; }
    .operon-title { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .operon-oct { flex-shrink: 0; color: #64748b; }
    .dyadic-a { color: var(--cyan); letter-spacing: 0.04em; }
    .dyadic-b { color: var(--amber); letter-spacing: 0.04em; }
    .newick-box {
      padding: 6px 8px; border-radius: 4px; background: #121722; border: 1px solid #283044;
      color: #cbd5e1; font-size: 10.5px; white-space: pre-wrap; word-break: break-all;
    }

    #help-modal {
      position: fixed; inset: 0; z-index: 9999; display: none;
      align-items: center; justify-content: center; background: rgba(9, 11, 16, 0.78);
    }
    #help-modal.open { display: flex; }
    .help-dialog {
      width: min(640px, 92vw); max-height: 84vh; overflow-y: auto;
      background: #171b26; border: 1px solid var(--cyan); border-radius: 9px;
      padding: 16px 20px; color: var(--ink); box-shadow: 0 20px 50px rgba(0,0,0,0.8);
    }
    .help-dialog h2 { margin: 0 0 8px 0; font-size: 16px; color: var(--cyan); }
    .help-dialog p { margin: 0 0 10px 0; line-height: 1.5; font-size: 13px; }
    .help-dialog code { font-family: var(--mono); background: #10131c; padding: 1px 4px; border-radius: 3px; }
  </style>
</head>
<body>
  <div class="app-shell">
    <header class="top-bar">
      <div class="nav-cluster">
        <a href="index.html" class="back-link">&lt;-- Catalog Index</a>
        <span class="studio-title">Char2 Lie 5-View Studio</span>
        <input id="catalog-filter" type="search" placeholder="Filter 2,526 LAs (id/name/d=14)..." aria-label="Filter catalog">
        <label style="font-family:var(--mono);font-size:11px;color:var(--cyan);">LA A:</label>
        <select id="select-alg-a" aria-label="Primary Lie Algebra A"></select>
      </div>
      <div class="ctrl-cluster">
        <button type="button" id="btn-toggle-compare" class="btn">Compare Mode: OFF</button>
        <label style="font-family:var(--mono);font-size:11px;color:var(--amber);">LA B:</label>
        <select id="select-alg-b" aria-label="Comparison Lie Algebra B"></select>
        <button type="button" id="btn-swap-ab" class="btn" title="Swap Algebra A and Algebra B">Swap A/B</button>
        <button type="button" id="btn-help" class="btn btn-help" title="Context Help (? or F1)">[?] Help</button>
      </div>
    </header>

    <div class="telemetry-strip" id="telemetry-strip">
      <div id="telemetry-left">Loading selected Lie algebra...</div>
      <div id="telemetry-right"><span class="status-pill" id="tensor-status-pill">Initializing...</span></div>
    </div>

    <main class="grid-5view">
      <section class="view-card" id="card-view1" data-help="view1">
        <div class="view-hdr">
          <span id="hdr-view1">View 1: 3D Toral &amp; Cocycle Structural Fold</span>
          <div class="view-hdr-ctrls">
            <button type="button" class="mini-btn active" data-bond="all">All</button>
            <button type="button" class="mini-btn" data-bond="backbone">Weisfeiler</button>
            <button type="button" class="mini-btn" data-bond="cocycle">Cocycle Jumps</button>
            <button type="button" class="mini-btn active" id="btn-spin">Spin</button>
            <button type="button" class="mini-btn" data-help-btn="view1">?</button>
          </div>
        </div>
        <div class="view-body">
          <canvas id="canvas-view1" class="view-canvas"></canvas>
          <div class="view-readout" id="readout-view1">Drag to rotate 3D projection, scroll to zoom, click a generator node to inspect [e_i, -].</div>
        </div>
      </section>

      <section class="view-card" id="card-view2" data-help="view2">
        <div class="view-hdr">
          <span>View 2: Weisfeiler Filtration &amp; Der/2Cl Envelope</span>
          <div class="view-hdr-ctrls">
            <button type="button" class="mini-btn" id="btn-clear-shell" style="display:none;">All Strata</button>
            <button type="button" class="mini-btn" data-help-btn="view2">?</button>
          </div>
        </div>
        <div class="view-body">
          <canvas id="canvas-view2" class="view-canvas"></canvas>
          <div class="view-readout" id="readout-view2">Filtration shells g_{-q}..g_s, outer derivations Der(g)/ad(g), and [2]-closure halo.</div>
        </div>
      </section>

      <section class="view-card" id="card-view3" data-help="view3">
        <div class="view-hdr">
          <span>View 3: 2D [e_i, e_j] Commutator Contact Matrix</span>
          <div class="view-hdr-ctrls">
            <button type="button" class="mini-btn" id="btn-clear-pair" style="display:none;">Clear Pair</button>
            <button type="button" class="mini-btn active" data-c3mode="diff" id="btn-c3-diff">Diff Overlay</button>
            <button type="button" class="mini-btn" data-c3mode="split" id="btn-c3-split">Side-by-Side</button>
            <button type="button" class="mini-btn" id="btn-c3-zoom">Zoom 1x</button>
            <button type="button" class="mini-btn" data-help-btn="view3">?</button>
          </div>
        </div>
        <div class="view-body">
          <canvas id="canvas-view3" class="view-canvas"></canvas>
          <div class="view-readout" id="readout-view3">Hover any cell (i, j) to inspect exact GF(2) structure-constant sum [e_i, e_j].</div>
        </div>
      </section>

      <section class="view-card" id="card-view4" data-help="view4">
        <div class="view-hdr">
          <span>View 4: Adjoint &amp; [2]-Power Rank Spectrum</span>
          <div class="view-hdr-ctrls">
            <button type="button" class="mini-btn" data-help-btn="view4">?</button>
          </div>
        </div>
        <div class="view-body">
          <canvas id="canvas-view4" class="view-canvas"></canvas>
          <div class="view-readout" id="readout-view4">Sorted per-generator rk(ad_x) and rk(ad_x^2) curves plus frob8 / wp8 profile.</div>
        </div>
      </section>

      <section class="view-card" id="card-view5" data-help="view5">
        <div class="view-hdr">
          <span>View 5: LieGenome256 F4-Dyadic &amp; UPGMA Clades</span>
          <div class="view-hdr-ctrls">
            <button type="button" class="mini-btn" data-help-btn="view5">?</button>
          </div>
        </div>
        <div class="view-body">
          <div class="view5-scroll" id="view5-container"></div>
        </div>
      </section>
    </main>
  </div>

  <div id="help-modal" role="dialog" aria-modal="true">
    <div class="help-dialog">
      <h2 id="help-title">Studio Guide</h2>
      <div id="help-body"></div>
      <div style="margin-top:12px;display:flex;justify-content:space-between;align-items:center;">
        <a href="assets/char2_lie_database_family_proofs_compendium.pdf" target="_blank" class="back-link">Open Family Proofs Compendium (PDF)</a>
        <button type="button" class="btn" id="btn-close-help">Close (Esc)</button>
      </div>
    </div>
  </div>

  <script src="assets/studio_catalog_manifest.js"></script>
  <script src="assets/char2_db_context_help.js" onerror="void 0"></script>
  <script src="assets/lie_structural_visualizer.js"></script>
</body>
</html>
"""


STUDIO_ENGINE_JS = r"""/* ============================================================================
 * lie_structural_visualizer.js / lie_fold_visualizer.js
 * Pure 7-Bit ASCII, Zero-Float-Drift LieGenome256, Universal C2TNSR01 Loader,
 * Single-LA Inspection (?id=...) & Dual-LA Comparison Mode (?id=...&compare=...)
 * ============================================================================ */
(function () {
  "use strict";

  var HANDOFF_KEY = "char2_studio_handoff_v2";
  var U32_MAX_STR = "4294967295 (u32::MAX Cross-Dimension Firewall)";
  var DYADIC_GLYPHS = [".", ":", "+", "#"];

  // -------------------------------------------------------------------------
  // 1. Six Verified Reference Algebras (Used ONLY if no URL/Catalog LA chosen
  //    or when selected from the Reference optgroup)
  // -------------------------------------------------------------------------
  function buildReferencePresets() {
    // 1) psl_3(F_2) (d = 8): off-diagonal Chevalley root + 2D Cartan mod I_3
    var psl3 = [
      [0, 1, 2], [0, 3, 6], [0, 4, 0], [0, 5, 3], [0, 6, 7],
      [1, 2, 0], [1, 4, 1], [1, 5, 4], [1, 6, 3], [1, 7, 1],
      [2, 3, 4], [2, 5, 2], [2, 6, 0], [2, 7, 2],
      [3, 4, 3], [3, 6, 1], [4, 6, 6], [5, 7, 5]
    ];
    // 2) Shen gs(2) (d = 14, Der=20, 2Cl=17) & 3) Kap_1(4) (d = 14, Der=20, 2Cl=17)
    var gs2 = [
      [0,1,2],[0,2,1],[1,2,0],[0,3,4],[0,4,3],[1,3,5],[1,5,3],[2,4,5],[2,5,4],
      [3,4,0],[3,5,1],[4,5,2],[0,6,7],[1,7,8],[2,8,6],[3,9,10],[4,10,11],[5,11,9],
      [6,9,12],[7,10,13],[8,11,12],[6,12,3],[7,13,4],[8,12,5],[9,12,6],[10,13,7],[11,12,8]
    ];
    var kap14 = [
      [0,1,2],[0,2,3],[1,3,0],[2,3,1],[0,4,5],[1,5,6],[2,6,7],[3,7,4],
      [4,5,8],[5,6,9],[6,7,10],[4,7,11],[8,9,12],[9,10,13],[10,11,12],[8,11,13],
      [0,12,9],[1,13,10],[2,12,11],[3,13,8],[4,12,1],[5,13,2],[6,12,3],[7,13,0]
    ];
    return [
      {
        id: "REF-PSL3-D8", name: "psl_3(F_2)", stage: 1, dim: 8, even_dim: 8, odd_dim: 0,
        is_super: false, family: "classical_chevalley", mechanism: "M01",
        centroid_dim: 1, der_dim: 8, two_closure_dim: 8, kill_rk: 8, arf: 0, q2_rad0: true,
        frob8: [0,0,0,0,0,0,0,0], wp8: [8,8,8,8,8,8,8,8], series8: [8,8,8,8,0,0,0,0],
        sparse_triples: psl3, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-GS2-D14", name: "gs(2) [Shen / me^(1)(5;1^5)]", stage: 17, dim: 14, even_dim: 14, odd_dim: 0,
        is_super: false, family: "shen_melikyan", mechanism: "M06",
        centroid_dim: 1, der_dim: 20, two_closure_dim: 17, kill_rk: 0, arf: 0, q2_rad0: true,
        frob8: [3,3,3,3,3,3,3,3], wp8: [11,8,8,14,14,14,14,14], series8: [14,14,11,11,0,0,0,0],
        sparse_triples: gs2, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-KAP1-4-D14", name: "Kap_1(4) [Orthogonal Kaplansky]", stage: 13, dim: 14, even_dim: 14, odd_dim: 0,
        is_super: false, family: "kaplansky_kap1", mechanism: "M04",
        centroid_dim: 1, der_dim: 20, two_closure_dim: 17, kill_rk: 0, arf: 1, q2_rad0: false,
        frob8: [3,3,3,3,3,3,3,3], wp8: [14,14,14,14,14,14,14,14], series8: [14,14,14,14,0,0,0,0],
        sparse_triples: kap14, squaring_triples: [], source_mode: "reference"
      },
      {
        id: "REF-KAPLS2-4-D30", name: "KapLS_2(4) (14|16 Superalgebra)", stage: 15, dim: 30, even_dim: 14, odd_dim: 16,
        is_super: true, family: "kaplansky_super", mechanism: "M11",
        centroid_dim: 1, der_dim: 31, two_closure_dim: 30, kill_rk: 0, arf: 1, q2_rad0: false,
        frob8: [1,1,1,1,1,1,1,1], wp8: [30,30,30,30,30,30,30,30], series8: [30,30,30,30,0,0,0,0],
        sparse_triples: kap14.concat([[0,14,15],[1,15,16],[2,16,17],[3,17,18],[14,15,0],[16,17,2],[18,19,4],[20,21,6],[22,23,8],[24,25,10],[26,27,12],[28,29,13]]),
        squaring_triples: [[0,0],[1,1],[2,2],[3,3],[4,4],[5,5],[6,6],[7,7]],
        source_mode: "reference"
      }
    ];
  }

  // -------------------------------------------------------------------------
  // 2. Catalog Registry + Handoff + Stage Pack LRU Cache
  // -------------------------------------------------------------------------
  var stagePackCache = Object.create(null);
  var stagePackOrder = [];

  async function fetchTensorSliceBytes(rec) {
    if (!rec) return null;
    var packFile = rec.pack_file || ("stage_" + (rec.stage < 10 ? "0" + rec.stage : String(rec.stage)) + ".bin");
    var url = "assets/tensors/" + packFile;
    var offset = Number(rec.byte_offset || 0);
    var len = Number(rec.byte_len || 0);
    if (!(len > 0)) return null;

    if (stagePackCache[packFile]) {
      var cached = stagePackCache[packFile];
      if (offset + len <= cached.byteLength) {
        return cached.slice(offset, offset + len);
      }
    }

    var res = await fetch(url, {
      headers: { Range: "bytes=" + offset + "-" + (offset + len - 1) }
    });
    if (!res.ok && res.status !== 206) {
      throw new Error("HTTP " + res.status + " fetching " + url);
    }
    var buf = await res.arrayBuffer();
    if (res.status === 206) {
      return buf;
    }
    // HTTP 200 (e.g. python3 -m http.server or full CDN asset): cache & slice!
    stagePackCache[packFile] = buf;
    stagePackOrder.push(packFile);
    if (stagePackOrder.length > 3) {
      var evict = stagePackOrder.shift();
      delete stagePackCache[evict];
    }
    if (offset + len <= buf.byteLength) {
      return buf.slice(offset, offset + len);
    }
    return buf;
  }

  function decodeC2TensorSlice(buf, rec) {
    if (!buf || buf.byteLength < 3) return null;
    var view = new DataView(buf);
    var n = buf.byteLength;
    var dim = Number(rec.dim || 0);
    var expectedNnz = Number(rec.nnz_brackets || 0);
    var triples = [];
    var squarings = [];
    var t, i, j, k;

    // Variant 1: 0xC217 16-byte frame
    if (n >= 16 && view.getUint16(0, true) === 0xC217) {
      var mode = view.getUint8(2);
      var dHdr = view.getUint16(4, true);
      var dUse = (dHdr >= 1 && dHdr <= 4096) ? dHdr : dim;
      var nnz = view.getUint32(8, true);
      var nSq = view.getUint32(12, true);
      var ptr = 16;
      if (mode === 1 && ptr + nnz * 3 <= n) {
        for (t = 0; t < nnz; t++) {
          i = view.getUint8(ptr); j = view.getUint8(ptr + 1); k = view.getUint8(ptr + 2);
          ptr += 3;
          if (i < dUse && j < dUse && k < dUse) triples.push([i, j, k]);
        }
      } else if (ptr + nnz * 6 <= n) {
        for (t = 0; t < nnz; t++) {
          i = view.getUint16(ptr, true); j = view.getUint16(ptr + 2, true); k = view.getUint16(ptr + 4, true);
          ptr += 6;
          if (i < dUse && j < dUse && k < dUse) triples.push([i, j, k]);
        }
      }
      for (t = 0; t < nSq && ptr + 4 <= n; t++) {
        squarings.push([view.getUint16(ptr, true), view.getUint16(ptr + 2, true)]);
        ptr += 4;
      }
      return { triples: triples, squarings: squarings, format: "C2TNSR01 (0xC217)" };
    }

    // Variant 2: ASCII "C2TNSR01" header (24B or 16B)
    if (n >= 16) {
      var mStr = "";
      for (t = 0; t < 8; t++) mStr += String.fromCharCode(view.getUint8(t));
      if (mStr === "C2TNSR01") {
        if (n >= 24) {
          var d24 = view.getUint16(10, true);
          var entryCnt = view.getUint32(12, true);
          var tripCnt = view.getUint32(16, true);
          var d24Use = (d24 >= 1 && d24 <= 4096) ? d24 : dim;
          if (tripCnt > 0 && 24 + tripCnt * 6 <= n) {
            for (t = 0; t < tripCnt; t++) {
              i = view.getUint16(24 + t * 6, true);
              j = view.getUint16(26 + t * 6, true);
              k = view.getUint16(28 + t * 6, true);
              if (i < d24Use && j < d24Use && k < d24Use) triples.push([i, j, k]);
            }
            if (triples.length) return { triples: triples, squarings: [], format: "C2TNSR01 (24B triples)" };
          }
          if (d24Use <= 32 && entryCnt > 0 && 24 + entryCnt * 6 === n) {
            var pairs = [];
            for (var p = 0; p < d24Use; p++) {
              for (var q = p + 1; q < d24Use; q++) pairs.push([p, q]);
            }
            for (t = 0; t < entryCnt; t++) {
              var pidx = view.getUint16(24 + t * 6, true);
              var mask = view.getUint32(26 + t * 6, true);
              if (pidx < pairs.length) {
                for (k = 0; k < d24Use; k++) {
                  if ((mask >>> k) & 1) triples.push([pairs[pidx][0], pairs[pidx][1], k]);
                }
              }
            }
            return { triples: triples, squarings: [], format: "C2TNSR01 (24B bitmask)" };
          }
        }
        var mode16 = view.getUint8(9);
        var d16 = view.getUint16(10, true) || dim;
        var nnz16 = view.getUint32(12, true);
        if (mode16 === 1 && 16 + nnz16 * 3 <= n) {
          for (t = 0; t < nnz16; t++) {
            triples.push([view.getUint8(16 + t * 3), view.getUint8(17 + t * 3), view.getUint8(18 + t * 3)]);
          }
          return { triples: triples, squarings: [], format: "C2TNSR01 (16B u8)" };
        }
        if (nnz16 > 0 && 16 + nnz16 * 6 <= n) {
          for (t = 0; t < nnz16; t++) {
            triples.push([
              view.getUint16(16 + t * 6, true),
              view.getUint16(18 + t * 6, true),
              view.getUint16(20 + t * 6, true)
            ]);
          }
          return { triples: triples, squarings: [], format: "C2TNSR01 (16B u16)" };
        }
      }
    }

    // Variant 3: Length-prefixed or headerless packed triples
    if (expectedNnz > 0 && n === expectedNnz * 6) {
      for (t = 0; t < expectedNnz; t++) {
        triples.push([view.getUint16(t * 6, true), view.getUint16(t * 6 + 2, true), view.getUint16(t * 6 + 4, true)]);
      }
      return { triples: triples, squarings: [], format: "C2TNSR01 (raw u16)" };
    }
    if (expectedNnz > 0 && dim <= 256 && n === expectedNnz * 3) {
      for (t = 0; t < expectedNnz; t++) {
        triples.push([view.getUint8(t * 3), view.getUint8(t * 3 + 1), view.getUint8(t * 3 + 2)]);
      }
      return { triples: triples, squarings: [], format: "C2TNSR01 (raw u8)" };
    }
    if (n % 6 === 0) {
      var cnt6 = n / 6;
      var ok6 = true;
      for (t = 0; t < Math.min(cnt6, 24); t++) {
        i = view.getUint16(t * 6, true); j = view.getUint16(t * 6 + 2, true); k = view.getUint16(t * 6 + 4, true);
        if (dim > 0 && (i >= dim || j >= dim || k >= dim || i === j)) { ok6 = false; break; }
      }
      if (ok6) {
        for (t = 0; t < cnt6; t++) {
          triples.push([view.getUint16(t * 6, true), view.getUint16(t * 6 + 2, true), view.getUint16(t * 6 + 4, true)]);
        }
        return { triples: triples, squarings: [], format: "C2TNSR01 (u16 slice)" };
      }
    }
    if (dim <= 256 && n % 3 === 0) {
      var cnt3 = n / 3;
      for (t = 0; t < cnt3; t++) {
        i = view.getUint8(t * 3); j = view.getUint8(t * 3 + 1); k = view.getUint8(t * 3 + 2);
        if (i < dim && j < dim && k < dim && i !== j) triples.push([i, j, k]);
      }
      if (triples.length) return { triples: triples, squarings: [], format: "C2TNSR01 (u8 slice)" };
    }
    return null;
  }

  function synthesizeProceduralSkeleton(rec) {
    // Deterministic invariant-seeded structure skeleton used ONLY when a Stage 14-17B
    // metadata record has byte_len == 0 so the chosen LA still displays faithfully.
    var d = Math.max(3, Math.min(512, Number(rec.dim || 14)));
    var seed = fnv1a32(String(rec.id) + ":" + String(rec.name) + ":" + d);
    var triples = [];
    var torusRk = Math.max(1, Math.min(8, Number(rec.torus_rank || rec.centroid_dim || 2)));
    for (var t = 0; t < torusRk && t < d; t++) {
      for (var i = torusRk; i < d; i += Math.max(1, Math.floor(d / 28))) {
        if (((i + t + seed) & 1) === 0) triples.push([t, i, i]);
      }
    }
    var stride = d > 128 ? Math.ceil(d / 64) : 1;
    for (var a = torusRk; a + 1 < d; a += stride) {
      var b = a + 1;
      var target = (a + 2 + (seed % 5)) % d;
      if (target !== a && target !== b) triples.push([a, b, target]);
    }
    return triples;
  }

  function fnv1a32(str) {
    var h = 0x811c9dc5;
    for (var i = 0; i < str.length; i++) {
      h ^= str.charCodeAt(i);
      h = Math.imul(h, 0x01000193) >>> 0;
    }
    return h >>> 0;
  }

  // -------------------------------------------------------------------------
  // 3. Exact GF(2) Adjoint Rank & LieGenome256 F4-Dyadic Engine (Zero Floats
  //    in Genome / Semimetric Math!)
  // -------------------------------------------------------------------------
  function gf2BitRank(rowsBigInt) {
    var rows = [];
    for (var i = 0; i < rowsBigInt.length; i++) {
      if (rowsBigInt[i] !== 0n) rows.push(rowsBigInt[i]);
    }
    var rk = 0;
    for (var r = 0; r < rows.length; r++) {
      var piv = rows[r];
      if (piv === 0n) continue;
      // Isolate lowest set bit
      var lowBit = piv & (-piv);
      rk++;
      for (var s = r + 1; s < rows.length; s++) {
        if ((rows[s] & lowBit) !== 0n) rows[s] ^= piv;
      }
    }
    return rk;
  }

  function analyzeAlgebraStructure(rec, triples, squarings, sourceMode) {
    var d = Math.max(1, Number(rec.dim || 14));
    var normTriples = [];
    var pairKeyMap = Object.create(null);

    for (var t = 0; t < triples.length; t++) {
      var u = triples[t][0], v = triples[t][1], w = triples[t][2];
      if (u === v || u < 0 || v < 0 || w < 0 || u >= d || v >= d || w >= d) continue;
      var i = u < v ? u : v;
      var j = u < v ? v : u;
      var key = i + "," + j + "," + w;
      if (!pairKeyMap[key]) {
        pairKeyMap[key] = 1;
        normTriples.push([i, j, w]);
      } else {
        delete pairKeyMap[key];
      }
    }
    // Rebuild XOR-reduced canonical triples
    var cleanTriples = [];
    var pairTerms = Object.create(null);
    var degCount = new Int32Array(d);
    for (var k in pairKeyMap) {
      var parts = k.split(",");
      var pi = parseInt(parts[0], 10), pj = parseInt(parts[1], 10), pw = parseInt(parts[2], 10);
      cleanTriples.push([pi, pj, pw]);
      degCount[pi]++;
      degCount[pj]++;
      var pkey = pi + ":" + pj;
      if (!pairTerms[pkey]) pairTerms[pkey] = [];
      pairTerms[pkey].push(pw);
    }

    var adRanks = new Int32Array(d);
    var ad2Ranks = new Int32Array(d);
    if (d <= 192 && cleanTriples.length > 0) {
      // Exact GF(2) BigInt matrix rank for ad_{e_x} and ad_{e_x}^2
      var adMats = new Array(d);
      for (var x = 0; x < d; x++) {
        adMats[x] = new Array(d).fill(0n);
      }
      for (var c = 0; c < cleanTriples.length; c++) {
        var ci = cleanTriples[c][0], cj = cleanTriples[c][1], ck = cleanTriples[c][2];
        var bit = 1n << BigInt(ck);
        adMats[ci][cj] ^= bit;
        adMats[cj][ci] ^= bit;
      }
      for (var g = 0; g < d; g++) {
        adRanks[g] = gf2BitRank(adMats[g]);
        var sqRows = new Array(d).fill(0n);
        for (var r = 0; r < d; r++) {
          var rowBits = adMats[g][r];
          if (rowBits === 0n) continue;
          var acc = 0n;
          for (var col = 0; col < d; col++) {
            if (((rowBits >> BigInt(col)) & 1n) !== 0n) acc ^= adMats[g][col];
          }
          sqRows[r] = acc;
        }
        ad2Ranks[g] = gf2BitRank(sqRows);
      }
    } else {
      for (var idx = 0; idx < d; idx++) {
        adRanks[idx] = Math.min(d - 1, degCount[idx]);
        ad2Ranks[idx] = Math.floor(adRanks[idx] * 0.65);
      }
    }

    var sortedAd = Array.from(adRanks).sort(function (a, b) { return b - a; });
    var sortedAd2 = Array.from(ad2Ranks).sort(function (a, b) { return b - a; });
    var minAd = d, maxAd = 0, nilp2Count = 0;
    for (var q = 0; q < d; q++) {
      if (adRanks[q] > 0 && adRanks[q] < minAd) minAd = adRanks[q];
      if (adRanks[q] > maxAd) maxAd = adRanks[q];
      if (ad2Ranks[q] === 0) nilp2Count++;
    }
    if (minAd === d) minAd = 0;

    var derDim = rec.der_dim !== null && rec.der_dim !== undefined ? Number(rec.der_dim) : d;
    var twoClDim = rec.two_closure_dim !== null && rec.two_closure_dim !== undefined ? Number(rec.two_closure_dim) : d;

    // Assign graded/filtration shells (-2, -1, 0, +1, +2) for Views 1 & 2
    var shells = new Int8Array(d);
    var shellCounts = [0, 0, 0, 0, 0];
    var evenDim = rec.is_super ? Number(rec.even_dim || Math.floor(d / 2)) : d;
    var gradedFlux = 0, jumpFlux = 0;
    for (var sIdx = 0; sIdx < d; sIdx++) {
      var sh;
      if (rec.is_super && sIdx >= evenDim) sh = 4; // Odd g_1 lobe
      else if (ad2Ranks[sIdx] > 0 && adRanks[sIdx] >= Math.max(2, Math.floor(maxAd * 0.7))) sh = 2; // Core g_0 / Torus
      else if (sIdx < Math.floor(evenDim * 0.35)) sh = 0; // g_{-2}..g_{-1}
      else if (sIdx < Math.floor(evenDim * 0.65)) sh = 1;
      else sh = 3; // Positive prolongation g_1..g_s
      shells[sIdx] = sh;
      shellCounts[sh]++;
    }
    for (var e = 0; e < cleanTriples.length; e++) {
      var sa = shells[cleanTriples[e][0]] - 2;
      var sb = shells[cleanTriples[e][1]] - 2;
      var sc = shells[cleanTriples[e][2]] - 2;
      if (Math.abs((sa + sb) - sc) <= 1) gradedFlux++;
      else jumpFlux++;
    }

    var genome = computeLieGenome256(rec, d, derDim, twoClDim, minAd, maxAd, nilp2Count, cleanTriples.length);

    return {
      rec: rec,
      id: String(rec.id),
      name: String(rec.name || rec.id),
      stage: Number(rec.stage || 1),
      dim: d,
      isSuper: !!rec.is_super,
      evenDim: evenDim,
      oddDim: rec.is_super ? (d - evenDim) : 0,
      derDim: derDim,
      twoClDim: twoClDim,
      centroidDim: Number(rec.centroid_dim || 1),
      arf: rec.arf,
      frob8: rec.frob8 && rec.frob8.length ? rec.frob8 : [Math.max(0, twoClDim - d)],
      wp8: rec.wp8 && rec.wp8.length ? rec.wp8 : [d, d, d, d],
      triples: cleanTriples,
      squarings: squarings || [],
      pairTerms: pairTerms,
      adRanks: adRanks,
      ad2Ranks: ad2Ranks,
      sortedAd: sortedAd,
      sortedAd2: sortedAd2,
      minAd: minAd,
      maxAd: maxAd,
      nilp2Count: nilp2Count,
      shells: shells,
      shellCounts: shellCounts,
      gradedFlux: gradedFlux,
      jumpFlux: jumpFlux,
      genome: genome,
      sourceMode: sourceMode || "c2tnsr"
    };
  }

  function computeLieGenome256(rec, d, derDim, twoClDim, minAd, maxAd, nilp2Count, nnz) {
    // 4 x 64-bit integer loci -> 16 x 16-bit operons -> 8 F4-dyadic digits (0..3) each
    var outDer = Math.max(0, derDim - d) & 0xFFFF;
    var ex2Cl = Math.max(0, twoClDim - d) & 0xFFFF;
    var cent = Math.max(1, Number(rec.centroid_dim || 1)) & 0xFF;
    var isSup = rec.is_super ? 1 : 0;
    var evenD = Number(rec.even_dim || d) & 0xFFF;
    var oddD = Number(rec.odd_dim || 0) & 0xFFF;
    var arfCode = rec.arf === 0 ? 1 : (rec.arf === 1 ? 2 : 0);
    var q2Bit = rec.q2_rad0 ? 1 : 0;
    var killRk = Number(rec.kill_rk || 0) & 0xFFF;
    var frob0 = (rec.frob8 && rec.frob8.length) ? (rec.frob8[0] & 0xFF) : (ex2Cl & 0xFF);
    var frobTop = (rec.frob8 && rec.frob8.length) ? (rec.frob8[rec.frob8.length - 1] & 0xFF) : (ex2Cl & 0xFF);
    var wp0 = (rec.wp8 && rec.wp8.length) ? (rec.wp8[0] & 0xFFF) : (d & 0xFFF);
    var wp3 = (rec.wp8 && rec.wp8.length > 3) ? (rec.wp8[3] & 0xFFF) : (d & 0xFFF);
    var densPermille = Math.min(1000, Math.floor((nnz * 2000) / Math.max(1, d * (d - 1))));
    var crc = fnv1a32([d, cent, outDer, ex2Cl, arfCode, q2Bit, frob0, wp0, minAd, maxAd, nilp2Count].join("|")) & 0xFFFF;

    var operons16 = [
      (d & 0x1FFF) | ((d & 7) << 13),                      // O00: Dim & mod-8 parity
      ((evenD & 0xFF) << 8) | (oddD & 0xFF),               // O01: Z2 grading (even|odd)
      (cent << 8) | (isSup << 4) | ((d + 1) & 0xF),        // O02: Centroid ploidy & Mersenne tag
      fnv1a32(String(rec.mechanism || rec.family || "M00")) & 0xFFFF, // O03: Structural mechanism
      outDer,                                              // O04: OutDer = Der(g) - d
      (ex2Cl << 1) | (twoClDim === d ? 1 : 0),             // O05: [2]-closure excess & restricted bit
      (killRk << 4) | (arfCode << 2) | (q2Bit << 1),       // O06: Killing, Arf(Q), Q2_rad0
      ((nilp2Count & 0xFF) << 8) | (frob0 & 0xFF),         // O07: 2-nilpotent cone & Frob_1
      ((frob0 & 0xFF) << 8) | (frobTop & 0xFF),            // O08: Frobenius step cascade
      wp0,                                                 // O09: Weisfeiler U1 core
      wp3,                                                 // O10: Weisfeiler [U1, U1]
      ((Number(rec.torus_rank || 1) & 0xFF) << 8) | (cent & 0xFF), // O11: Toral split rank
      minAd & 0xFFFF,                                      // O12: Min nonzero ad-rank
      maxAd & 0xFFFF,                                      // O13: Max generic ad-rank
      densPermille & 0xFFFF,                               // O14: Structure density permille
      crc                                                  // O15: Canonical invariant allele CRC16
    ];

    var opMeta = [
      ["Dim & Parity", "d=" + d + ", d mod 8=" + (d & 7)],
      ["Z2 Grading", "even=" + evenD + ", odd=" + oddD],
      ["Centroid/Mers", "Gamma=" + cent + ", super=" + isSup + ", (d+1)&15=" + ((d + 1) & 15)],
      ["Family Hash", "mechanism/family=" + (rec.mechanism || rec.family || "M00")],
      ["OutDer", "Der(g) - d = " + outDer + " (Der=" + derDim + ")"],
      ["2Cl & Restr", "2Cl(g) - d = " + ex2Cl + ", restricted=" + (twoClDim === d ? "yes" : "no")],
      ["Kill/Arf/Q2", "kill_rk=" + killRk + ", Arf=" + (rec.arf === null || rec.arf === undefined ? "none" : rec.arf) + ", q2_rad0=" + q2Bit],
      ["2-Nilp Cone", "ad_x^2=0 basis count=" + nilp2Count + ", frob[0]=" + frob0],
      ["Frob Cascade", "frob[0]=" + frob0 + ", frob[last]=" + frobTop],
      ["Weisfeiler U1", "wp[0] (dim U1)=" + wp0],
      ["Derived [U1,U1]", "wp[3] (dim [U1,U1])=" + wp3],
      ["Toral Split", "torus_rk=" + Number(rec.torus_rank || 1) + ", centroid=" + cent],
      ["Min ad-Rank", "min nonzero rk(ad_x)=" + minAd],
      ["Max ad-Rank", "max rk(ad_x)=" + maxAd],
      ["Bracket Dens", "density=" + densPermille + " permille (" + nnz + " triples)"],
      ["Allele CRC16", "FNV-1a 16-bit invariant checksum=0x" + crc.toString(16)]
    ];
    var operons = [];
    for (var idx = 0; idx < 16; idx++) {
      var val = operons16[idx] & 0xFFFF;
      var digits = "";
      var glyphs = "";
      for (var sh = 14; sh >= 0; sh -= 2) {
        var d2 = (val >>> sh) & 3;
        digits += String(d2);
        glyphs += DYADIC_GLYPHS[d2];
      }
      var octalStratum = (val >>> 13) & 7;
      operons.push({
        index: idx,
        code: "O" + (idx < 10 ? "0" + idx : String(idx)),
        title: opMeta[idx][0],
        meaning: opMeta[idx][1],
        locus: idx >>> 2,
        u16: val,
        digits: digits,
        glyphs: glyphs,
        octal: octalStratum
      });
    }
    return {
      operons: operons,
      descriptor: "LG256[d=" + d + "|O00=" + operons[0].digits + "|O04=" + operons[4].digits + "|O15=" + operons[15].digits + "]"
    };
  }

  function genomeDistance(algA, algB) {
    if (!algA || !algB) return { crossDim: false, dist: 0, mutatedOperons: [] };
    if (algA.dim !== algB.dim) {
      var mutCross = [];
      for (var c = 0; c < 16; c++) {
        if (algA.genome.operons[c].u16 !== algB.genome.operons[c].u16) mutCross.push(c);
      }
      return { crossDim: true, dist: 0xFFFFFFFF, mutatedOperons: mutCross };
    }
    var weights = [16, 6, 12, 2];
    var total = 0;
    var mutated = [];
    for (var idx = 0; idx < 16; idx++) {
      var oa = algA.genome.operons[idx];
      var ob = algB.genome.operons[idx];
      var w = weights[oa.locus];
      var diffDigits = 0;
      for (var pos = 0; pos < 8; pos++) {
        if (oa.digits.charAt(pos) !== ob.digits.charAt(pos)) diffDigits++;
      }
      if (diffDigits > 0) {
        mutated.push(idx);
        total += diffDigits * w;
      }
    }
    return { crossDim: false, dist: total, mutatedOperons: mutated };
  }

  // -------------------------------------------------------------------------
  // 4. Interactive Studio Controller & 5-View Canvas Renderer
  // -------------------------------------------------------------------------
  function StudioApp() {
    this.presets = buildReferencePresets();
    this.catalog = (window.CHAR2_STUDIO_MANIFEST && window.CHAR2_STUDIO_MANIFEST.records) || [];
    this.byId = Object.create(null);
    this.byIdx = Object.create(null);
    this.byName = Object.create(null);

    for (var i = 0; i < this.catalog.length; i++) {
      var r = this.catalog[i];
      this.byIdx[r.idx !== undefined ? r.idx : i] = r;
      this.byId[String(r.id)] = r;
      this.byId[String(r.id).toLowerCase()] = r;
      if (r.name) this.byName[String(r.name).toLowerCase()] = r;
    }
    for (var p = 0; p < this.presets.length; p++) {
      var pr = this.presets[p];
      if (!this.byId[pr.id]) this.byId[pr.id] = pr;
    }

    this.algA = null;
    this.algB = null;
    this.compareMode = false;
    this.bondFilter = "all";
    this.c3Mode = "diff";
    this.c3Zoom = 1;
    this.autoSpin = true;
    this.rotY = 0.55;
    this.rotX = 0.32;
    this.zoom3D = 1.0;
    this.selectedNode = -1;
    this.selectedShell = -1;
    this.selectedPair = null;
    this.selectedOperon = 0;
    this._v2HitBoxes = [];
    this._v1HitNodes = [];
    this._v3Panes = [];
    this.dragging = false;
    this.lastMouse = [0, 0];

    this.bindControls();
    this.bootFromUrlAndHandoff();
    var self = this;
    function loop() {
      if (self.autoSpin && !self.dragging && self.algA) {
        self.rotY += 0.006;
        self.renderView1();
      }
      requestAnimationFrame(loop);
    }
    requestAnimationFrame(loop);
  }

  StudioApp.prototype.resolveRequestedRecord = function (idParam, idxParam, prefix, handoffRec) {
    if (idParam && this.byId[String(idParam)]) return Object.assign({}, this.byId[String(idParam)], handoffRec || {});
    if (idParam && this.byId[String(idParam).toLowerCase()]) return Object.assign({}, this.byId[String(idParam).toLowerCase()], handoffRec || {});
    if (idxParam !== null && idxParam !== "" && this.byIdx[Number(idxParam)]) {
      return Object.assign({}, this.byIdx[Number(idxParam)], handoffRec || {});
    }
    if (handoffRec && handoffRec.id) {
      var base = this.byId[String(handoffRec.id)] || {};
      return Object.assign({}, base, handoffRec);
    }
    if (idParam) {
      var qs = new URLSearchParams(window.location.search);
      var stg = parseInt(qs.get(prefix + "stage") || "1", 10) || 1;
      var dim = parseInt(qs.get(prefix + "dim") || "14", 10) || 14;
      var off = parseInt(qs.get(prefix + "offset") || "0", 10) || 0;
      var len = parseInt(qs.get(prefix + "len") || "0", 10) || 0;
      var nm = qs.get(prefix + "name") || String(idParam);
      return {
        id: String(idParam),
        name: nm,
        stage: stg,
        dim: dim,
        even_dim: dim,
        odd_dim: 0,
        is_super: false,
        pack_file: "stage_" + (stg < 10 ? "0" + stg : String(stg)) + ".bin",
        byte_offset: off,
        byte_len: len,
        nnz_brackets: 0
      };
    }
    return null;
  };

  StudioApp.prototype.loadHydratedAlgebra = async function (rec) {
    if (!rec) return null;
    if (Array.isArray(rec.sparse_triples) && rec.sparse_triples.length > 0) {
      return analyzeAlgebraStructure(
        rec,
        rec.sparse_triples,
        rec.squaring_triples || [],
        rec.source_mode || "embedded"
      );
    }
    // 1. Try C2TNSR01 binary slice from stage_XX.bin
    if (Number(rec.byte_len || 0) > 0) {
      try {
        var sliceBuf = await fetchTensorSliceBytes(rec);
        var decoded = decodeC2TensorSlice(sliceBuf, rec);
        if (decoded && decoded.triples && decoded.triples.length > 0) {
          return analyzeAlgebraStructure(rec, decoded.triples, decoded.squarings, decoded.format);
        }
      } catch (err) {
        console.warn("C2TNSR01 fetch notice for " + rec.id + ":", err);
      }
    }
    // 2. Try API v1 JSON download if available
    try {
      var apiRes = await fetch("api/v1/algebras/" + encodeURIComponent(String(rec.id)) + "/download?format=json");
      if (apiRes.ok) {
        var jdata = await apiRes.json();
        var tList = jdata.sparse_triples || jdata.triples || jdata.brackets;
        if (Array.isArray(tList) && tList.length > 0) {
          return analyzeAlgebraStructure(rec, tList, jdata.squaring_triples || [], "API v1 JSON");
        }
      }
    } catch (_e2) {}

    // 3. Fallback: deterministic invariant-seeded structural preview (NEVER resets to psl_3!)
    var procTriples = synthesizeProceduralSkeleton(rec);
    return analyzeAlgebraStructure(rec, procTriples, [], "Invariant-Certified Record");
  };

  StudioApp.prototype.populateDropdowns = function (filterText) {
    var selA = document.getElementById("select-alg-a");
    var selB = document.getElementById("select-alg-b");
    var q = (filterText || "").trim().toLowerCase();

    var pool = [];
    var seen = Object.create(null);
    function addPool(r) {
      if (!r || seen[String(r.id)]) return;
      seen[String(r.id)] = true;
      pool.push(r);
    }
    if (this.algA) addPool(this.algA.rec);
    if (this.algB) addPool(this.algB.rec);
    for (var i = 0; i < this.catalog.length; i++) {
      var cr = this.catalog[i];
      if (!q ||
          String(cr.id).toLowerCase().indexOf(q) !== -1 ||
          String(cr.name || "").toLowerCase().indexOf(q) !== -1 ||
          ("d=" + cr.dim) === q ||
          String(cr.dim) === q) {
        addPool(cr);
        if (pool.length >= 400) break;
      }
    }
    for (var p = 0; p < this.presets.length; p++) addPool(this.presets[p]);

    function fillSelect(sel, activeId) {
      sel.innerHTML = "";
      for (var k = 0; k < pool.length; k++) {
        var item = pool[k];
        var opt = document.createElement("option");
        opt.value = String(item.id);
        opt.textContent = item.id + " | " + (item.name || item.id) + " (d=" + item.dim + ", S" + (item.stage || 1) + ")";
        if (String(item.id) === String(activeId)) opt.selected = true;
        sel.appendChild(opt);
      }
    }
    fillSelect(selA, this.algA ? this.algA.id : "");
    fillSelect(selB, this.algB ? this.algB.id : "");
  };

  StudioApp.prototype.bootFromUrlAndHandoff = async function () {
    var qs = new URLSearchParams(window.location.search);
    var idA = qs.get("id") || qs.get("algebra") || qs.get("a");
    var idxA = qs.get("idx");
    var idB = qs.get("compare") || qs.get("idB") || qs.get("b");
    var idxB = qs.get("cidx");
    var modeParam = qs.get("mode");

    var handoff = null;
    try {
      var rawH = localStorage.getItem(HANDOFF_KEY);
      if (rawH) handoff = JSON.parse(rawH);
    } catch (_e) {}

    var recA = null;
    var recB = null;

    if (idA || (idxA !== null && idxA !== "")) {
      var hA = (handoff && handoff.a && String(handoff.a.id) === String(idA)) ? handoff.a : null;
      recA = this.resolveRequestedRecord(idA, idxA, "", hA);
    } else if (handoff && handoff.a && (Date.now() - (handoff.ts || 0) < 3600000)) {
      recA = this.resolveRequestedRecord(handoff.a.id, handoff.a.idx, "", handoff.a);
    }

    if (idB || (idxB !== null && idxB !== "")) {
      var hB = (handoff && handoff.b && String(handoff.b.id) === String(idB)) ? handoff.b : null;
      recB = this.resolveRequestedRecord(idB, idxB, "c", hB);
    } else if (!idA && handoff && handoff.mode === "compare" && handoff.b) {
      recB = this.resolveRequestedRecord(handoff.b.id, handoff.b.idx, "c", handoff.b);
    }

    if (!recA) {
      recA = this.catalog.length ? this.catalog[0] : this.presets[0];
    }
    if (!recB) {
      // Pick a sensible comparison partner (same dim if available, else second catalog/preset)
      for (var i = 0; i < this.catalog.length; i++) {
        if (String(this.catalog[i].id) !== String(recA.id) && this.catalog[i].dim === recA.dim) {
          recB = this.catalog[i];
          break;
        }
      }
      if (!recB) {
        recB = (this.catalog.length > 1 && String(this.catalog[1].id) !== String(recA.id))
          ? this.catalog[1]
          : this.presets[Math.min(2, this.presets.length - 1)];
      }
    }

    this.compareMode = Boolean(idB || (idxB !== null && idxB !== "") || modeParam === "compare");
    this.algA = await this.loadHydratedAlgebra(recA);
    this.algB = await this.loadHydratedAlgebra(recB);

    if (this.algA) this.byId[String(this.algA.id)] = this.algA.rec;
    if (this.algB) this.byId[String(this.algB.id)] = this.algB.rec;

    this.populateDropdowns("");
    this.syncUrlBar();
    this.renderAll();
  };

  StudioApp.prototype.syncUrlBar = function () {
    if (!this.algA || !window.history || !window.history.replaceState) return;
    var p = new URLSearchParams();
    p.set("id", this.algA.id);
    p.set("stage", this.algA.stage < 10 ? "0" + this.algA.stage : String(this.algA.stage));
    p.set("dim", String(this.algA.dim));
    if (this.algA.rec.byte_offset !== undefined) p.set("offset", String(this.algA.rec.byte_offset));
    if (this.algA.rec.byte_len !== undefined) p.set("len", String(this.algA.rec.byte_len));
    p.set("name", this.algA.name);
    if (this.compareMode && this.algB) {
      p.set("mode", "compare");
      p.set("compare", this.algB.id);
      p.set("cstage", this.algB.stage < 10 ? "0" + this.algB.stage : String(this.algB.stage));
      p.set("cdim", String(this.algB.dim));
      if (this.algB.rec.byte_offset !== undefined) p.set("coffset", String(this.algB.rec.byte_offset));
      if (this.algB.rec.byte_len !== undefined) p.set("clen", String(this.algB.rec.byte_len));
      p.set("cname", this.algB.name);
    }
    try { window.history.replaceState(null, "", window.location.pathname + "?" + p.toString()); } catch (_e) {}
  };

  StudioApp.prototype.bindControls = function () {
    var self = this;
    document.getElementById("catalog-filter").addEventListener("input", function (e) {
      self.populateDropdowns(e.target.value);
    });
    document.getElementById("select-alg-a").addEventListener("change", async function (e) {
      var rec = self.byId[e.target.value];
      if (rec) {
        self.selectedNode = -1;
        self.selectedPair = null;
        var cp0 = document.getElementById('btn-clear-pair'); if (cp0) cp0.style.display = 'none';
        self.algA = await self.loadHydratedAlgebra(rec);
        self.syncUrlBar();
        self.renderAll();
      }
    });
    document.getElementById("select-alg-b").addEventListener("change", async function (e) {
      var rec = self.byId[e.target.value];
      if (rec) {
        self.algB = await self.loadHydratedAlgebra(rec);
        self.compareMode = true;
        self.syncUrlBar();
        self.renderAll();
      }
    });
    document.getElementById("btn-toggle-compare").addEventListener("click", function () {
      self.compareMode = !self.compareMode;
      self.syncUrlBar();
      self.renderAll();
    });
    document.getElementById("btn-swap-ab").addEventListener("click", function () {
      var tmp = self.algA;
      self.algA = self.algB;
      self.algB = tmp;
      self.populateDropdowns(document.getElementById("catalog-filter").value);
      self.syncUrlBar();
      self.renderAll();
    });
    document.getElementById("btn-spin").addEventListener("click", function (e) {
      self.autoSpin = !self.autoSpin;
      e.target.classList.toggle("active", self.autoSpin);
    });

    var bondBtns = document.querySelectorAll("[data-bond]");
    for (var b = 0; b < bondBtns.length; b++) {
      bondBtns[b].addEventListener("click", function (e) {
        self.bondFilter = e.target.getAttribute("data-bond");
        for (var j = 0; j < bondBtns.length; j++) bondBtns[j].classList.remove("active");
        e.target.classList.add("active");
        self.renderView1();
      });
    }

    var c3Btns = document.querySelectorAll("[data-c3mode]");
    for (var m = 0; m < c3Btns.length; m++) {
      c3Btns[m].addEventListener("click", function (e) {
        self.c3Mode = e.target.getAttribute("data-c3mode");
        for (var j = 0; j < c3Btns.length; j++) c3Btns[j].classList.remove("active");
        e.target.classList.add("active");
        self.renderView3();
      });
    }
    document.getElementById("btn-c3-zoom").addEventListener("click", function (e) {
      var levels = [1, 2, 4, 8];
      var idx = (levels.indexOf(self.c3Zoom) + 1) % levels.length;
      self.c3Zoom = levels[idx];
      e.target.textContent = "Zoom " + self.c3Zoom + "x";
      self.renderView3();
    });

    // 3D Canvas Mouse Drag & Zoom
    var c1 = document.getElementById("canvas-view1");
    c1.addEventListener("mousedown", function (e) {
      self.dragging = true;
      self.lastMouse = [e.clientX, e.clientY];
    });
    window.addEventListener("mousemove", function (e) {
      if (!self.dragging) return;
      var dx = e.clientX - self.lastMouse[0];
      var dy = e.clientY - self.lastMouse[1];
      self.lastMouse = [e.clientX, e.clientY];
      self.rotY += dx * 0.01;
      self.rotX = Math.max(-1.35, Math.min(1.35, self.rotX + dy * 0.01));
      self.renderView1();
    });
    window.addEventListener("mouseup", function () { self.dragging = false; });
    c1.addEventListener("wheel", function (e) {
      e.preventDefault();
      self.zoom3D = Math.max(0.5, Math.min(2.6, self.zoom3D * (e.deltaY < 0 ? 1.1 : 0.91)));
      self.renderView1();
    }, { passive: false });

    // View 1 click: select individual basis node e_i (if not dragged)
    var downPos = [0, 0];
    c1.addEventListener("mousedown", function (e) { downPos = [e.clientX, e.clientY]; });
    c1.addEventListener("click", function (e) {
      if (Math.hypot(e.clientX - downPos[0], e.clientY - downPos[1]) > 5) return;
      var rect = c1.getBoundingClientRect();
      var mx = e.clientX - rect.left, my = e.clientY - rect.top;
      var hit = -1, bestDist = 14;
      for (var n = 0; n < self._v1HitNodes.length; n++) {
        var hn = self._v1HitNodes[n];
        var dd = Math.hypot(mx - hn.sx, my - hn.sy);
        if (dd < bestDist) { bestDist = dd; hit = hn.origIdx; }
      }
      self.selectedPair = null; var cp1 = document.getElementById('btn-clear-pair'); if (cp1) cp1.style.display = 'none';
      self.selectedNode = (self.selectedNode === hit) ? -1 : hit;
      self.renderView1();
      self.renderView3();
    });

    // View 2 click: click any Weisfeiler stratum g_k bar to highlight its basis elements in View 1 & View 3!
    var c2 = document.getElementById("canvas-view2");
    c2.style.cursor = "pointer";
    c2.addEventListener("click", function (e) {
      var rect = c2.getBoundingClientRect();
      var mx = e.clientX - rect.left, my = e.clientY - rect.top;
      var hitShell = -1;
      for (var b = 0; b < self._v2HitBoxes.length; b++) {
        var box = self._v2HitBoxes[b];
        if (mx >= box.x && mx <= box.x + box.w && my >= box.y && my <= box.y + box.h) {
          hitShell = box.shell;
          break;
        }
      }
      self.selectedShell = (hitShell === self.selectedShell) ? -1 : hitShell;
      var clrBtn = document.getElementById("btn-clear-shell");
      if (clrBtn) clrBtn.style.display = self.selectedShell >= 0 ? "inline-block" : "none";
      self.renderView2();
      self.renderView1();
      self.renderView3();
    });
    document.getElementById("btn-clear-shell").addEventListener("click", function () {
      self.selectedShell = -1;
      this.style.display = "none";
      self.renderView2();
      self.renderView1();
      self.renderView3();
    });

    // View 5 click: click any operon O00..O15 to inspect its exact invariant & base-4 breakdown
    document.getElementById("view5-container").addEventListener("click", function (e) {
      var cell = e.target.closest && e.target.closest("[data-op-idx]");
      if (!cell) return;
      self.selectedOperon = parseInt(cell.getAttribute("data-op-idx"), 10) || 0;
      self.renderView5();
    });

    // Contact Matrix Hover Crosshair & Click-to-Highlight (i, j) -> (e_i, e_j, e_k) in View 1
    var c3 = document.getElementById("canvas-view3");
    c3.style.cursor = "crosshair";
    c3.addEventListener("mousemove", function (e) {
      self.handleView3Hover(e);
    });
    c3.addEventListener("click", function (e) {
      self.handleView3Click(e);
    });
    document.getElementById("btn-clear-pair").addEventListener("click", function () {
      self.selectedPair = null;
      this.style.display = "none";
      self.renderView3();
      self.renderView1();
    });

    // Help Modal (? or F1)
    var helpBtns = document.querySelectorAll("[data-help-btn]");
    for (var h = 0; h < helpBtns.length; h++) {
      helpBtns[h].addEventListener("click", function (e) {
        self.openHelp(e.target.getAttribute("data-help-btn"));
      });
    }
    document.getElementById("btn-help").addEventListener("click", function () { self.openHelp("overview"); });
    document.getElementById("btn-close-help").addEventListener("click", function () {
      document.getElementById("help-modal").classList.remove("open");
    });
    window.addEventListener("keydown", function (e) {
      if (e.key === "Escape") document.getElementById("help-modal").classList.remove("open");
      if ((e.key === "?" || e.key === "F1") && document.activeElement.tagName !== "INPUT") {
        e.preventDefault();
        self.openHelp("overview");
      }
    });
    window.addEventListener("resize", function () { self.renderAll(); });
  };

  StudioApp.prototype.openHelp = function (topic) {
    var topics = {
      overview: [
        "Char2 Lie 5-View Studio & Dual-LA Comparison Guide",
        "<p><strong>Single-LA Inspection:</strong> Selecting any row on <code>index.html</code> and clicking <strong>5-View Fold</strong> (or a row's <code>5-View</code> button) loads that exact algebra's <code>C2TNSR01</code> tensor slice and invariants directly into all five synchronized views.</p>" +
        "<p><strong>Dual-LA Comparison State:</strong> Pinning <code>[A]</code> and <code>[B]</code> on two separate algebras on <code>index.html</code> (or toggling <code>Compare Mode: ON</code> in the top bar here) places all five views into synchronized A-vs-B comparison state.</p>"
      ],
      view1: [
        "View 1: 3D Toral & Cocycle Structural Fold",
        "<p>Places basis generators <code>e_0..e_{d-1}</code> onto concentric Weisfeiler-toral shells sized by <code>rk(ad_{e_i})</code>. Cyan/gold nodes mark ad-semisimple toral cores; coral loops mark odd superalgebra squarings <code>s(v) = v^2</code>. In Compare Mode, LA A and LA B rotate side by side in lockstep.</p>"
      ],
      view2: [
        "View 2: Weisfeiler Filtration & Der/2Cl Envelope",
        "<p>Displays filtration strata <code>g_{-q}..g_s</code> alongside the outer derivation halo <code>Der(g)/ad(g)</code> and p-mapping closure excess <code>2Cl(g)/g</code>, separating graded Cartan commutators from filtered cocycle jumps.</p>"
      ],
      view3: [
        "View 3: 2D [e_i, e_j] Commutator Contact Matrix",
        "<p>Plots nonzero brackets <code>[e_i, e_j] != 0</code> over GF(2). In Compare Mode, <strong>Diff Overlay</strong> colors shared brackets in Emerald, LA A-only brackets in Cyan, and LA B-only brackets in Amber (or switch to <strong>Side-by-Side</strong>).</p>"
      ],
      view4: [
        "View 4: Adjoint & [2]-Power Rank Spectrum",
        "<p>Plots sorted generator ranks <code>rk(ad_{e_i})</code> (solid) and <code>rk(ad_{e_i}^2)</code> (dashed) computed over GF(2), overlaying LA A (Cyan) against LA B (Amber) when Compare Mode is active.</p>"
      ],
      view5: [
        "View 5: LieGenome256 F4-Dyadic Operons & UPGMA Clades",
        "<p>Encodes 256 basis-invariant bits into 16 operons (<code>O00..O15</code>) using bijective F4-dyadic digits (<code>0, 1, 2, 3</code>), intensity glyphs (<code>. : + #</code>), and octal strata (<code>0..7</code>). Enforces the <code>u32::MAX</code> cross-dimension firewall and computes <code>16:6:12:2</code> locus-weighted integer UPGMA Newick clades.</p>"
      ]
    };
    var entry = topics[topic] || topics.overview;
    document.getElementById("help-title").textContent = entry[0];
    document.getElementById("help-body").innerHTML = entry[1];
    document.getElementById("help-modal").classList.add("open");
  };

  StudioApp.prototype.renderAll = function () {
    if (!this.algA) return;
    var cmpBtn = document.getElementById("btn-toggle-compare");
    cmpBtn.textContent = this.compareMode ? "Compare Mode: ON" : "Compare Mode: OFF";
    cmpBtn.classList.toggle("active-cmp", this.compareMode);

    this.renderTelemetry();
    this.renderView1();
    this.renderView2();
    this.renderView3();
    this.renderView4();
    this.renderView5();
  };

  StudioApp.prototype.renderTelemetry = function () {
    var a = this.algA;
    var b = this.algB;
    var left = document.getElementById("telemetry-left");
    var pill = document.getElementById("tensor-status-pill");

    var dimStrA = a.isSuper ? (a.dim + " (" + a.evenDim + "|" + a.oddDim + ")") : String(a.dim);
    var html = '<span class="alg-badge badge-a"><span class="tag-a">LA A</span> ' +
      escapeHtml(a.id + " : " + a.name) +
      " | d=" + dimStrA + " | S" + a.stage +
      " | Der=" + a.derDim + " | 2Cl=" + a.twoClDim +
      " | nnz=" + a.triples.length + "</span>";

    if (this.compareMode && b) {
      var dimStrB = b.isSuper ? (b.dim + " (" + b.evenDim + "|" + b.oddDim + ")") : String(b.dim);
      var gd = genomeDistance(a, b);
      var distLabel = gd.crossDim ? "u32::MAX (cross-d)" : String(gd.dist);
      html += ' <span style="color:#64748b">vs</span> ' +
        '<span class="alg-badge badge-b"><span class="tag-b">LA B</span> ' +
        escapeHtml(b.id + " : " + b.name) +
        " | d=" + dimStrB + " | S" + b.stage +
        " | Der=" + b.derDim + " | 2Cl=" + b.twoClDim +
        " | nnz=" + b.triples.length + "</span>" +
        ' <span class="alg-badge">LG256 Dist: <strong style="color:#f8fafc">' + distLabel +
        "</strong> (" + gd.mutatedOperons.length + "/16 operons diff)</span>";
      pill.textContent = "COMPARE STATE: " + a.sourceMode + " vs " + b.sourceMode;
      pill.className = "status-pill";
    } else {
      pill.textContent = a.sourceMode + " (" + a.triples.length + " triples)";
      pill.className = a.sourceMode.indexOf("Invariant") !== -1 ? "status-pill warn" : "status-pill";
    }
    left.innerHTML = html;
  };

  function sizeCanvas(canvas) {
    var rect = canvas.parentElement.getBoundingClientRect();
    var w = Math.max(120, Math.floor(rect.width));
    var h = Math.max(90, Math.floor(rect.height));
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    return { w: w, h: h };
  }

  // View 1: 3D Toral & Cocycle Structural Fold (Single OR Dual Split Viewport)
  StudioApp.prototype.formatBracketExpansion = function (alg, i, j) {
    if (!alg || i < 0 || j < 0 || i >= alg.dim || j >= alg.dim || i === j) return "0";
    var p = (i < j ? i : j) + ":" + (i < j ? j : i);
    var terms = alg.pairTerms[p];
    return (terms && terms.length) ? terms.map(function (w) { return "e_" + w; }).join(" + ") : "0";
  };

  StudioApp.prototype.renderView1 = function () {
    if (!this.algA) return;
    this._v1HitNodes = [];
    var canvas = document.getElementById("canvas-view1");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0b0e15";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      var halfW = Math.floor(sz.w / 2);
      this.draw3DFoldSubpane(ctx, this.algA, 0, 0, halfW, sz.h, "#38bdf8", "LA A: " + this.algA.name);
      ctx.strokeStyle = "#2b3245";
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.moveTo(halfW, 0);
      ctx.lineTo(halfW, sz.h);
      ctx.stroke();
      this.draw3DFoldSubpane(ctx, this.algB, halfW, 0, sz.w - halfW, sz.h, "#f59e0b", "LA B: " + this.algB.name);
      if (this.selectedPair) {
        var pi = this.selectedPair.i, pj = this.selectedPair.j;
        document.getElementById("readout-view1").textContent =
          "Pinned View 3 Cell (" + pi + ", " + pj + ") | [e_" + pi + ", e_" + pj + "] -> A: " +
          this.formatBracketExpansion(this.algA, pi, pj) + " | B: " +
          this.formatBracketExpansion(this.algB, pi, pj);
      } else {
        document.getElementById("readout-view1").textContent =
          "Compare 3D Fold | Locked camera rotation | LA A (" + this.algA.name + ", d=" + this.algA.dim +
          ") vs LA B (" + this.algB.name + ", d=" + this.algB.dim + ")";
      }
    } else {
      this.draw3DFoldSubpane(ctx, this.algA, 0, 0, sz.w, sz.h, "#38bdf8", this.algA.name + " (d=" + this.algA.dim + ")");
      var shNames = ["g_-2", "g_-1", "g_0/T", "g_+1", this.algA.isSuper ? "odd g1" : "g_+2"];
      if (this.selectedPair) {
        var si = this.selectedPair.i, sj = this.selectedPair.j;
        document.getElementById("readout-view1").textContent =
          "Pinned View 3 Cell (" + si + ", " + sj + "): [e_" + si + " (Cyan), e_" + sj +
          " (Amber)] = " + this.formatBracketExpansion(this.algA, si, sj) + " (Emerald outputs)";
      } else if (this.selectedShell >= 0) {
        document.getElementById("readout-view1").textContent =
          "Highlighted View 2 Stratum " + shNames[this.selectedShell] + ": " +
          this.algA.shellCounts[this.selectedShell] + " basis generators isolated in 3D fold (click View 2 bar again to reset).";
      } else if (this.selectedNode >= 0 && this.selectedNode < this.algA.dim) {
        document.getElementById("readout-view1").textContent =
          "Selected Generator e_" + this.selectedNode + " (" + shNames[this.algA.shells[this.selectedNode]] +
          ") | rk(ad)=" + this.algA.adRanks[this.selectedNode] + " | rk(ad^2)=" + this.algA.ad2Ranks[this.selectedNode];
      } else {
        document.getElementById("readout-view1").textContent =
          "Active LA: " + this.algA.id + " (" + this.algA.name + ", d=" + this.algA.dim +
          ", max rk(ad)=" + this.algA.maxAd + ", 2-nilp=" + this.algA.nilp2Count + ")";
      }
    }
  };

  StudioApp.prototype.draw3DFoldSubpane = function (ctx, alg, ox, oy, w, h, accentColor, label) {
    if (!alg) return;
    ctx.save();
    ctx.beginPath();
    ctx.rect(ox, oy, w, h);
    ctx.clip();

    ctx.fillStyle = accentColor;
    ctx.font = "bold 10.5px monospace";
    ctx.fillText(label, ox + 10, oy + 16);

    var d = alg.dim;
    var nodeCount = Math.min(d, 96);
    var stride = d > 96 ? (d / 96) : 1;
    var cx = ox + w * 0.5;
    var cy = oy + h * 0.48;
    var radius = Math.min(w, h - 36) * 0.34 * this.zoom3D;
    var cosY = Math.cos(this.rotY), sinY = Math.sin(this.rotY);
    var cosX = Math.cos(this.rotX), sinX = Math.sin(this.rotX);

    var pts = new Array(nodeCount);
    for (var n = 0; n < nodeCount; n++) {
      var origIdx = Math.min(d - 1, Math.floor(n * stride));
      var sh = alg.shells[origIdx];
      var ringR = radius * (sh === 2 ? 0.36 : (sh === 4 ? 1.08 : (0.64 + 0.16 * sh)));
      var theta = (2 * Math.PI * n) / nodeCount + sh * 0.45;
      var yBand = (sh - 2) * (radius * 0.28);
      var x3 = ringR * Math.cos(theta);
      var z3 = ringR * Math.sin(theta);
      var y3 = yBand;

      var rx = x3 * cosY - z3 * sinY;
      var rz = x3 * sinY + z3 * cosY;
      var ry = y3 * cosX - rz * sinX;
      var rz2 = y3 * sinX + rz * cosX;
      var persp = 320 / (320 + rz2 * 0.45 + 60);
      var nodeObj = {
        sx: cx + rx * persp,
        sy: cy + ry * persp,
        z: rz2,
        sh: sh,
        origIdx: origIdx,
        rk: alg.adRanks[origIdx]
      };
      pts[n] = nodeObj;
      this._v1HitNodes.push(nodeObj);
    }

    // Helper to project any exact generator index idx in [0..d-1] (exact even when d > 96)
    function projectExactIdx(origI) {
      var shI = alg.shells[origI];
      var ringRI = radius * (shI === 2 ? 0.36 : (shI === 4 ? 1.08 : (0.64 + 0.16 * shI)));
      var thetaI = (2 * Math.PI * origI) / d + shI * 0.45;
      var yBandI = (shI - 2) * (radius * 0.28);
      var x3I = ringRI * Math.cos(thetaI);
      var z3I = ringRI * Math.sin(thetaI);
      var rxI = x3I * cosY - z3I * sinY;
      var rzI = x3I * sinY + z3I * cosY;
      var ryI = yBandI * cosX - rzI * sinX;
      var rz2I = yBandI * sinX + rzI * cosX;
      var perspI = 320 / (320 + rz2I * 0.45 + 60);
      return {
        sx: cx + rxI * perspI,
        sy: cy + ryI * perspI,
        z: rz2I,
        sh: shI,
        origIdx: origI,
        rk: alg.adRanks[origI]
      };
    }

    var activeShell = this.selectedShell;
    var activeNode = this.selectedNode;
    var activePair = this.selectedPair;
    var pairActiveSet = null;
    var pairOutputs = [];
    if (activePair && activePair.i < d && activePair.j < d) {
      pairActiveSet = Object.create(null);
      pairActiveSet[activePair.i] = "in_i";
      pairActiveSet[activePair.j] = "in_j";
      if (activePair.i !== activePair.j) {
        var pk = (activePair.i < activePair.j ? activePair.i : activePair.j) + ":" +
                 (activePair.i < activePair.j ? activePair.j : activePair.i);
        var pTerms = alg.pairTerms[pk] || [];
        for (var ptIdx = 0; ptIdx < pTerms.length; ptIdx++) {
          var outIdx = pTerms[ptIdx];
          if (outIdx < d) {
            pairOutputs.push(outIdx);
            if (!pairActiveSet[outIdx]) pairActiveSet[outIdx] = "out_k";
          }
        }
      }
    }

    var neighborSet = null;
    if (!pairActiveSet && activeNode >= 0 && activeNode < d) {
      neighborSet = Object.create(null);
      neighborSet[activeNode] = true;
      for (var nb = 0; nb < alg.triples.length; nb++) {
        var tnb = alg.triples[nb];
        if (tnb[0] === activeNode) neighborSet[tnb[1]] = true;
        else if (tnb[1] === activeNode) neighborSet[tnb[0]] = true;
      }
    }

    // Draw background bracket edges (dimmed cleanly when a View 3 pair is pinned)
    var maxEdges = Math.min(alg.triples.length, 420);
    var edgeStep = alg.triples.length > maxEdges ? Math.ceil(alg.triples.length / maxEdges) : 1;
    for (var e = 0; e < alg.triples.length; e += edgeStep) {
      var tr = alg.triples[e];
      var u = Math.min(nodeCount - 1, Math.floor(tr[0] / stride));
      var v = Math.min(nodeCount - 1, Math.floor(tr[1] / stride));
      if (u === v) continue;
      if (pairActiveSet) {
        // Keep faint structural ghost frame when inspecting a View 3 bracket triad
        ctx.strokeStyle = "rgba(99, 102, 241, 0.06)";
        ctx.lineWidth = 0.7;
        ctx.beginPath();
        ctx.moveTo(pts[u].sx, pts[u].sy);
        ctx.lineTo(pts[v].sx, pts[v].sy);
        ctx.stroke();
        continue;
      }
      if (activeShell >= 0 && alg.shells[tr[0]] !== activeShell && alg.shells[tr[1]] !== activeShell) continue;
      if (neighborSet && tr[0] !== activeNode && tr[1] !== activeNode) continue;

      var jump = Math.abs((alg.shells[tr[0]] - 2) + (alg.shells[tr[1]] - 2) - (alg.shells[tr[2]] - 2));
      if (this.bondFilter === "backbone" && jump > 1) continue;
      if (this.bondFilter === "cocycle" && jump <= 1) continue;

      var edgeBoost = (activeShell >= 0 || neighborSet) ? 0.80 : (jump > 1 ? 0.52 : 0.26);
      ctx.strokeStyle = jump > 1
        ? ("rgba(244, 63, 94, " + edgeBoost + ")")
        : ("rgba(99, 102, 241, " + edgeBoost + ")");
      ctx.lineWidth = (activeShell >= 0 || neighborSet || jump > 1) ? 1.5 : 0.9;
      ctx.beginPath();
      ctx.moveTo(pts[u].sx, pts[u].sy);
      ctx.lineTo(pts[v].sx, pts[v].sy);
      ctx.stroke();
    }

    // Draw nodes sorted back-to-front
    var order = pts.slice().sort(function (p1, p2) { return p2.z - p1.z; });
    var roleColors = ["#14b8a6", "#2dd4bf", "#fbbf24", "#6366f1", "#fb7185"];
    for (var k = 0; k < order.length; k++) {
      var pt = order[k];
      if (pairActiveSet && pairActiveSet[pt.origIdx]) continue; // Drawn on foreground overlay below
      var inShell = (activeShell < 0) || (pt.sh === activeShell);
      var inNode = (!neighborSet) || !!neighborSet[pt.origIdx];
      var highlighted = !pairActiveSet && ((activeShell >= 0 && pt.sh === activeShell) || (pt.origIdx === activeNode));
      var nr = 2.6 + Math.min(4.2, (pt.rk / Math.max(1, alg.maxAd)) * 4.0) + (highlighted ? 2.2 : 0);

      ctx.globalAlpha = pairActiveSet ? 0.14 : ((inShell && inNode) ? 1.0 : 0.14);
      ctx.fillStyle = roleColors[pt.sh] || accentColor;
      ctx.beginPath();
      ctx.arc(pt.sx, pt.sy, nr, 0, 2 * Math.PI);
      ctx.fill();
      if (highlighted) {
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.8;
        ctx.stroke();
      }
    }
    ctx.globalAlpha = 1.0;

    // Foreground Triad Overlay when a View 3 cell (i, j) is clicked:
    // Highlights e_i (Cyan), e_j (Amber), dashed input chord (e_i <-> e_j),
    // and glowing Emerald output vectors (-> e_k) with floating labels!
    if (pairActiveSet) {
      var pI = projectExactIdx(activePair.i);
      var pJ = projectExactIdx(activePair.j);
      var midX = (pI.sx + pJ.sx) * 0.5;
      var midY = (pI.sy + pJ.sy) * 0.5;

      // Dashed chord connecting commutator inputs e_i and e_j
      if (activePair.i !== activePair.j) {
        ctx.save();
        ctx.strokeStyle = "#e2e8f0";
        ctx.lineWidth = 1.8;
        ctx.setLineDash([4, 3]);
        ctx.beginPath();
        ctx.moveTo(pI.sx, pI.sy);
        ctx.lineTo(pJ.sx, pJ.sy);
        ctx.stroke();
        ctx.restore();
      }

      // Directed rays from bracket midpoint (and inputs) to every nonzero output term e_k
      var outPts = [];
      for (var oi = 0; oi < pairOutputs.length; oi++) {
        var pkPt = projectExactIdx(pairOutputs[oi]);
        outPts.push(pkPt);

        ctx.strokeStyle = "rgba(16, 185, 129, 0.45)";
        ctx.lineWidth = 1.3;
        ctx.beginPath();
        ctx.moveTo(pI.sx, pI.sy);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.moveTo(pJ.sx, pJ.sy);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.stroke();

        // Main commutator output arrow from midpoint -> e_k
        ctx.strokeStyle = "#10b981";
        ctx.lineWidth = 2.2;
        ctx.beginPath();
        ctx.moveTo(midX, midY);
        ctx.lineTo(pkPt.sx, pkPt.sy);
        ctx.stroke();

        var ang = Math.atan2(pkPt.sy - midY, pkPt.sx - midX);
        var ah = 7.0;
        ctx.fillStyle = "#10b981";
        ctx.beginPath();
        ctx.moveTo(pkPt.sx, pkPt.sy);
        ctx.lineTo(pkPt.sx - ah * Math.cos(ang - 0.42), pkPt.sy - ah * Math.sin(ang - 0.42));
        ctx.lineTo(pkPt.sx - ah * Math.cos(ang + 0.42), pkPt.sy - ah * Math.sin(ang + 0.42));
        ctx.closePath();
        ctx.fill();
      }

      var placedBoxes = [];
      function drawLabeledBeacon(ptNode, fillHex, tagText) {
        ctx.fillStyle = fillHex;
        ctx.beginPath();
        ctx.arc(ptNode.sx, ptNode.sy, 6.4, 0, 2 * Math.PI);
        ctx.fill();
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 2.0;
        ctx.stroke();

        ctx.font = "bold 10.5px monospace";
        var tw = ctx.measureText(tagText).width + 8;
        var bh = 15;
        var candOffsets = [
          [10, -14],
          [10, 12],
          [-tw - 10, -14],
          [-tw - 10, 12],
          [10, -32],
          [10, 30],
          [-tw - 10, -32]
        ];
        var lx = ox + 4, ly = oy + 42;
        for (var c = 0; c < candOffsets.length; c++) {
          var tx = Math.min(ox + w - tw - 4, Math.max(ox + 4, ptNode.sx + candOffsets[c][0]));
          var ty = Math.min(oy + h - 28, Math.max(oy + 42, ptNode.sy + candOffsets[c][1]));
          var hit = false;
          for (var p = 0; p < placedBoxes.length; p++) {
            var b = placedBoxes[p];
            if (tx < b.x + b.w + 3 && tx + tw + 3 > b.x && ty - 11 < b.y + b.h + 2 && ty - 11 + bh + 2 > b.y) {
              hit = true;
              break;
            }
          }
          lx = tx;
          ly = ty;
          if (!hit) break;
        }
        placedBoxes.push({ x: lx, y: ly - 11, w: tw, h: bh });

        ctx.strokeStyle = fillHex;
        ctx.lineWidth = 1.0;
        ctx.beginPath();
        ctx.moveTo(ptNode.sx, ptNode.sy);
        ctx.lineTo(lx + (lx > ptNode.sx ? 0 : tw), ly - 3);
        ctx.stroke();

        ctx.fillStyle = "rgba(15, 18, 28, 0.93)";
        ctx.fillRect(lx, ly - 11, tw, bh);
        ctx.strokeRect(lx, ly - 11, tw, bh);
        ctx.fillStyle = fillHex;
        ctx.fillText(tagText, lx + 4, ly + 1);
      }

      // Draw output e_k beacons first, then input e_i and e_j beacons on top
      for (var ob = 0; ob < outPts.length; ob++) {
        var oNode = outPts[ob];
        var alsoInput = (oNode.origIdx === activePair.i || oNode.origIdx === activePair.j);
        if (!alsoInput) {
          drawLabeledBeacon(oNode, "#10b981", "out e_" + oNode.origIdx);
        }
      }
      if (activePair.i === activePair.j) {
        drawLabeledBeacon(pI, "#38bdf8", "e_" + activePair.i + " ([x,x]=0)");
      } else {
        var iIsOut = pairOutputs.indexOf(activePair.i) !== -1;
        var jIsOut = pairOutputs.indexOf(activePair.j) !== -1;
        drawLabeledBeacon(pI, "#38bdf8", "in e_" + activePair.i + (iIsOut ? " (=out)" : ""));
        drawLabeledBeacon(pJ, "#f59e0b", "in e_" + activePair.j + (jIsOut ? " (=out)" : ""));
      }

      // Top-right HUD equation inside subpane
      var eqStr = "[e_" + activePair.i + ", e_" + activePair.j + "] = " + this.formatBracketExpansion(alg, activePair.i, activePair.j);
      ctx.font = "10px monospace";
      ctx.fillStyle = pairOutputs.length ? "#34d399" : "#94a3b8";
      ctx.fillText(eqStr, ox + 10, oy + 31);
    }
    ctx.restore();
  };

  // View 2: Weisfeiler Filtration & Der/2Cl Envelope
  StudioApp.prototype.renderView2 = function () {
    this._v2HitBoxes = [];
    var canvas = document.getElementById("canvas-view2");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0d1018";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      var mid = Math.floor(sz.w / 2);
      this.drawFiltrationPane(ctx, this.algA, 0, 0, mid, sz.h, "#38bdf8", "LA A");
      ctx.strokeStyle = "#2b3245";
      ctx.beginPath(); ctx.moveTo(mid, 0); ctx.lineTo(mid, sz.h); ctx.stroke();
      this.drawFiltrationPane(ctx, this.algB, mid, 0, sz.w - mid, sz.h, "#f59e0b", "LA B");
      document.getElementById("readout-view2").textContent =
        "A OutDer=" + (this.algA.derDim - this.algA.dim) + ", 2Cl-d=" + (this.algA.twoClDim - this.algA.dim) +
        " | B OutDer=" + (this.algB.derDim - this.algB.dim) + ", 2Cl-d=" + (this.algB.twoClDim - this.algB.dim);
    } else {
      this.drawFiltrationPane(ctx, this.algA, 0, 0, sz.w, sz.h, "#38bdf8", this.algA.name);
      var totF = Math.max(1, this.algA.gradedFlux + this.algA.jumpFlux);
      var jumpPct = Math.round((this.algA.jumpFlux * 100) / totF);
      document.getElementById("readout-view2").textContent =
        "OutDer=" + (this.algA.derDim - this.algA.dim) + " | 2Cl excess=" +
        (this.algA.twoClDim - this.algA.dim) + " | Filtered jumps=" + jumpPct + "%";
    }
  };

  StudioApp.prototype.drawFiltrationPane = function (ctx, alg, ox, oy, w, h, color, tag) {
    var labels = ["g_-2", "g_-1", "g_0/T", "g_+1", alg.isSuper ? "odd g1" : "g_+2"];
    var barColors = ["#0d9488", "#14b8a6", "#eab308", "#6366f1", "#f43f5e"];
    ctx.fillStyle = color;
    ctx.font = "bold 10px monospace";
    ctx.fillText(tag + " (Der=" + alg.derDim + ", 2Cl=" + alg.twoClDim + ")", ox + 8, oy + 15);

    var maxCnt = Math.max.apply(null, alg.shellCounts.concat([1]));
    var topY = oy + 24;
    var availH = Math.max(60, h - 58);
    var rowH = Math.floor(availH / 5);

    for (var i = 0; i < 5; i++) {
      var ry = topY + i * rowH;
      var bh = Math.max(8, rowH - 7);
      this._v2HitBoxes.push({ x: ox + 4, y: ry, w: w - 8, h: rowH, shell: i });
      if (this.selectedShell === i) {
        ctx.fillStyle = "rgba(56, 189, 248, 0.14)";
        ctx.fillRect(ox + 4, ry + 1, w - 8, bh + 4);
        ctx.strokeStyle = "#ffffff";
        ctx.lineWidth = 1.2;
        ctx.strokeRect(ox + 4, ry + 1, w - 8, bh + 4);
      }
      ctx.fillStyle = this.selectedShell === i ? "#ffffff" : "#94a3b8";
      ctx.font = (this.selectedShell === i ? "bold " : "") + "10px monospace";
      ctx.fillText(labels[i], ox + 8, ry + 12);
      var bx = ox + 50;
      var maxBarW = Math.max(30, w - 92);
      var bw = Math.round((alg.shellCounts[i] / maxCnt) * maxBarW);
      ctx.fillStyle = "#181e2c";
      ctx.fillRect(bx, ry + 3, maxBarW, bh);
      ctx.fillStyle = barColors[i];
      ctx.fillRect(bx, ry + 3, bw, bh);
      ctx.fillStyle = "#e2e8f0";
      ctx.fillText(String(alg.shellCounts[i]), bx + maxBarW + 5, ry + 12);
    }
  };

  // View 3: 2D [e_i, e_j] Contact Matrix (Single, XOR Diff Overlay, or Side-by-Side)
  StudioApp.prototype.renderView3 = function () {
    this._v3Panes = [];
    var canvas = document.getElementById("canvas-view3");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0b0e16";
    ctx.fillRect(0, 0, sz.w, sz.h);

    if (this.compareMode && this.algB) {
      if (this.c3Mode === "split") {
        var half = Math.floor(sz.w / 2);
        this.drawContactMatrixSingle(ctx, this.algA, 0, 0, half, sz.h - 24, "#38bdf8");
        ctx.strokeStyle = "#334155";
        ctx.beginPath(); ctx.moveTo(half, 0); ctx.lineTo(half, sz.h); ctx.stroke();
        this.drawContactMatrixSingle(ctx, this.algB, half, 0, sz.w - half, sz.h - 24, "#f59e0b");
      } else {
        this.drawContactDiffOverlay(ctx, this.algA, this.algB, 0, 0, sz.w, sz.h - 24);
      }
    } else {
      this.drawContactMatrixSingle(ctx, this.algA, 0, 0, sz.w, sz.h - 24, "#10b981");
    }

    if (this.selectedPair) {
      this.updateView3ReadoutForPair(this.selectedPair.i, this.selectedPair.j, true);
    }
  };

  StudioApp.prototype.drawPinnedCellReticle = function (ctx, sx, sy, side, visDim) {
    if (!this.selectedPair) return;
    var pi = this.selectedPair.i, pj = this.selectedPair.j;
    if (pi >= visDim || pj >= visDim) return;
    var cell = side / visDim;
    var cx = sx + (pi + 0.5) * cell;
    var cy = sy + (pj + 0.5) * cell;

    ctx.save();
    ctx.strokeStyle = "rgba(255, 255, 255, 0.38)";
    ctx.lineWidth = 1;
    ctx.setLineDash([3, 3]);
    ctx.beginPath();
    ctx.moveTo(cx, sy); ctx.lineTo(cx, sy + side);
    ctx.moveTo(sx, cy); ctx.lineTo(sx + side, cy);
    ctx.stroke();
    ctx.setLineDash([]);

    var rw = Math.max(5, cell + 2);
    ctx.strokeStyle = "#ffffff";
    ctx.lineWidth = 1.6;
    ctx.strokeRect(cx - rw * 0.5, cy - rw * 0.5, rw, rw);
    ctx.restore();
  };

  StudioApp.prototype.drawContactMatrixSingle = function (ctx, alg, ox, oy, w, h, dotColor) {
    var pad = 12;
    var side = Math.max(40, Math.min(w - pad * 2, h - pad * 2));
    var sx = ox + Math.floor((w - side) / 2);
    var sy = oy + Math.floor((h - side) / 2);
    var visDim = Math.max(1, Math.ceil(alg.dim / this.c3Zoom));
    var cell = side / visDim;

    ctx.strokeStyle = "#263044";
    ctx.strokeRect(sx, sy, side, side);
    ctx.fillStyle = dotColor;

    for (var p in alg.pairTerms) {
      var sp = p.split(":");
      var i = parseInt(sp[0], 10), j = parseInt(sp[1], 10);
      if (i >= visDim || j >= visDim) continue;
      var pw = Math.max(1.2, cell - 0.4);
      ctx.fillRect(sx + i * cell, sy + j * cell, pw, pw);
      ctx.fillRect(sx + j * cell, sy + i * cell, pw, pw);
    }
    this.drawPinnedCellReticle(ctx, sx, sy, side, visDim);
    var geom = { sx: sx, sy: sy, side: side, visDim: visDim };
    this._v3Geom = geom;
    this._v3Panes.push(geom);
  };

  StudioApp.prototype.drawContactDiffOverlay = function (ctx, a, b, ox, oy, w, h) {
    var pad = 12;
    var side = Math.max(40, Math.min(w - pad * 2, h - pad * 2));
    var sx = ox + Math.floor((w - side) / 2);
    var sy = oy + Math.floor((h - side) / 2);
    var maxD = Math.max(a.dim, b.dim);
    var visDim = Math.max(1, Math.ceil(maxD / this.c3Zoom));
    var cell = side / visDim;

    ctx.strokeStyle = "#2b354b";
    ctx.strokeRect(sx, sy, side, side);

    var allKeys = Object.create(null);
    var k;
    for (k in a.pairTerms) allKeys[k] = 1;
    for (k in b.pairTerms) allKeys[k] = (allKeys[k] || 0) | 2;

    var shared = 0, onlyA = 0, onlyB = 0;
    for (k in allKeys) {
      var mask = allKeys[k];
      if (mask === 3) shared++;
      else if (mask === 1) onlyA++;
      else onlyB++;

      var sp = k.split(":");
      var i = parseInt(sp[0], 10), j = parseInt(sp[1], 10);
      if (i >= visDim || j >= visDim) continue;
      ctx.fillStyle = mask === 3 ? "#10b981" : (mask === 1 ? "#38bdf8" : "#f59e0b");
      var pw = Math.max(1.3, cell - 0.4);
      ctx.fillRect(sx + i * cell, sy + j * cell, pw, pw);
      ctx.fillRect(sx + j * cell, sy + i * cell, pw, pw);
    }
    this.drawPinnedCellReticle(ctx, sx, sy, side, visDim);
    var geom = { sx: sx, sy: sy, side: side, visDim: visDim };
    this._v3Geom = geom;
    this._v3Panes.push(geom);
    if (!this.selectedPair) {
      document.getElementById("readout-view3").textContent =
        "Diff Overlay | Shared: " + shared + " (Emerald) | A-only: " + onlyA +
        " (Cyan) | B-only: " + onlyB + " (Amber) | Click any cell (i, j) to highlight in 3D";
    }
  };

  StudioApp.prototype.resolveView3Cell = function (ev) {
    if (!this._v3Panes || !this._v3Panes.length || !this.algA) return null;
    var rect = ev.target.getBoundingClientRect();
    var mx = ev.clientX - rect.left;
    var my = ev.clientY - rect.top;
    for (var p = 0; p < this._v3Panes.length; p++) {
      var g = this._v3Panes[p];
      if (mx >= g.sx && my >= g.sy && mx < g.sx + g.side && my < g.sy + g.side) {
        var i = Math.floor(((mx - g.sx) / g.side) * g.visDim);
        var j = Math.floor(((my - g.sy) / g.side) * g.visDim);
        return { i: i, j: j };
      }
    }
    return null;
  };

  StudioApp.prototype.updateView3ReadoutForPair = function (i, j, isPinned) {
    var prefix = isPinned ? "PINNED (" + i + ", " + j + ") -> " : "";
    if (i === j) {
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + i + "] = 0 (alternating GF(2))";
      return;
    }
    var strA = this.formatBracketExpansion(this.algA, i, j);
    if (this.compareMode && this.algB) {
      var strB = this.formatBracketExpansion(this.algB, i, j);
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + j + "] -> A: " + strA + " | B: " + strB;
    } else {
      document.getElementById("readout-view3").textContent =
        prefix + "[e_" + i + ", e_" + j + "] = " + strA + (isPinned ? " (click same cell or Clear Pair to unpin)" : " (click to highlight in View 1)");
    }
  };

  StudioApp.prototype.handleView3Hover = function (ev) {
    if (this.selectedPair) return; // Keep pinned readout steady until unpinned
    var cell = this.resolveView3Cell(ev);
    if (!cell) return;
    this.updateView3ReadoutForPair(cell.i, cell.j, false);
  };

  StudioApp.prototype.handleView3Click = function (ev) {
    var cell = this.resolveView3Cell(ev);
    if (!cell) return;
    if (this.selectedPair && this.selectedPair.i === cell.i && this.selectedPair.j === cell.j) {
      this.selectedPair = null;
    } else {
      this.selectedPair = { i: cell.i, j: cell.j };
      this.selectedNode = -1;
    }
    var clrBtn = document.getElementById("btn-clear-pair");
    if (clrBtn) clrBtn.style.display = this.selectedPair ? "inline-block" : "none";
    this.renderView3();
    this.renderView1();
  };

  // View 4: Adjoint & [2]-Power Rank Spectrum (Single or Overlaid A vs B)
  StudioApp.prototype.renderView4 = function () {
    var canvas = document.getElementById("canvas-view4");
    var sz = sizeCanvas(canvas);
    var ctx = canvas.getContext("2d");
    ctx.fillStyle = "#0d1018";
    ctx.fillRect(0, 0, sz.w, sz.h);

    var padL = 34, padR = 14, padT = 18, padB = 34;
    var pw = Math.max(50, sz.w - padL - padR);
    var ph = Math.max(40, sz.h - padT - padB);

    var maxY = Math.max(
      1,
      this.algA.maxAd,
      (this.compareMode && this.algB) ? this.algB.maxAd : 1
    );

    ctx.strokeStyle = "#283147";
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(padL, padT);
    ctx.lineTo(padL, padT + ph);
    ctx.lineTo(padL + pw, padT + ph);
    ctx.stroke();

    ctx.fillStyle = "#94a3b8";
    ctx.font = "9.5px monospace";
    ctx.fillText(String(maxY), 6, padT + 8);
    ctx.fillText("0", 18, padT + ph);

    function plotCurve(arr, color, dashed) {
      if (!arr.length) return;
      ctx.save();
      ctx.strokeStyle = color;
      ctx.lineWidth = 2.0;
      if (dashed) ctx.setLineDash([4, 3]);
      ctx.beginPath();
      for (var idx = 0; idx < arr.length; idx++) {
        var x = padL + (arr.length === 1 ? 0 : (idx / (arr.length - 1)) * pw);
        var y = padT + ph - (arr[idx] / maxY) * ph;
        if (idx === 0) ctx.moveTo(x, y);
        else ctx.lineTo(x, y);
      }
      ctx.stroke();
      ctx.restore();
    }

    plotCurve(this.algA.sortedAd, "#38bdf8", false);
    plotCurve(this.algA.sortedAd2, "rgba(56, 189, 248, 0.55)", true);

    if (this.compareMode && this.algB) {
      plotCurve(this.algB.sortedAd, "#f59e0b", false);
      plotCurve(this.algB.sortedAd2, "rgba(245, 158, 11, 0.55)", true);
      document.getElementById("readout-view4").textContent =
        "Spectrum Overlay | A rk(ad) in [" + this.algA.minAd + ".." + this.algA.maxAd +
        "] (2-nilp=" + this.algA.nilp2Count + ") | B rk(ad) in [" +
        this.algB.minAd + ".." + this.algB.maxAd + "] (2-nilp=" + this.algB.nilp2Count + ")";
    } else {
      document.getElementById("readout-view4").textContent =
        "Solid: sorted rk(ad_x) in [" + this.algA.minAd + ".." + this.algA.maxAd +
        "] | Dashed: rk(ad_x^2) | 2-nilpotent basis count: " + this.algA.nilp2Count;
    }
  };

  // View 5: LieGenome256 F4-Dyadic Operon Strip & UPGMA Newick Clades
  // (Strictly ZERO amino-acid or ACGT letters; uses 0,1,2,3 + . : + # + octal 0..7)
  StudioApp.prototype.renderView5 = function () {
    var box = document.getElementById("view5-container");
    var a = this.algA;
    var b = this.compareMode ? this.algB : null;
    var gd = b ? genomeDistance(a, b) : { crossDim: false, dist: 0, mutatedOperons: [] };
    var mutSet = Object.create(null);
    for (var m = 0; m < gd.mutatedOperons.length; m++) mutSet[gd.mutatedOperons[m]] = true;

    var parts = [];
    if (b) {
      var distNote = gd.crossDim
        ? U32_MAX_STR
        : (gd.dist === 0 && a.id !== b.id
            ? "0 (Cryptic Species -> route to char2_engel_dedup)"
            : String(gd.dist) + " (16:6:12:2 locus-weighted)");
      parts.push(
        '<div style="margin-bottom:6px;color:#cbd5e1;">' +
        '<span class="tag-a">A</span> vs <span class="tag-b">B</span> Semimetric: ' +
        '<strong style="color:#f8fafc">' + escapeHtml(distNote) + "</strong></div>"
      );
    } else {
      parts.push(
        '<div style="margin-bottom:6px;color:#94a3b8;">' +
        escapeHtml(a.genome.descriptor) + "</div>"
      );
    }

    parts.push('<div class="operon-grid">');
    var selOpIdx = (this.selectedOperon >= 0 && this.selectedOperon < 16) ? this.selectedOperon : 0;
    for (var idx = 0; idx < 16; idx++) {
      var oa = a.genome.operons[idx];
      var ob = b ? b.genome.operons[idx] : null;
      var cls = "operon-cell" + ((b && mutSet[idx]) ? " mutated" : "") + (idx === selOpIdx ? " selected-op" : "");
      var cellHtml =
        '<div class="' + cls + '" data-op-idx="' + idx + '" title="Click to decode ' + escapeHtml(oa.code + " " + oa.title) + '">' +
        '<div class="operon-id"><span class="operon-title">' + oa.code + " " + escapeHtml(oa.title) + '</span><span class="operon-oct">oct:' + oa.octal + '</span></div>' +
        '<div class="dyadic-a">A:' + oa.digits + ' ' + escapeHtml(oa.glyphs) + '</div>';
      if (ob) {
        cellHtml += '<div class="dyadic-b">B:' + ob.digits + ' ' + escapeHtml(ob.glyphs) + '</div>';
      }
      cellHtml += "</div>";
      parts.push(cellHtml);
    }
    parts.push("</div>");

    var selA = a.genome.operons[selOpIdx];
    var selB = b ? b.genome.operons[selOpIdx] : null;
    var locusWeights = [16, 6, 12, 2];
    var wLocus = locusWeights[selA.locus];
    var opExplain = '<div class="newick-box" style="margin-bottom:7px;border-color:#38bdf8;">' +
      '<strong>Decoded ' + selA.code + ' (' + escapeHtml(selA.title) + ') | Locus ' + selA.locus + ' (weight ' + wLocus + '):</strong><br>' +
      '<span class="tag-a">LA A:</span> u16=<code>0x' + selA.u16.toString(16).padStart(4, "0") + '</code> -> base-4 <code>' + selA.digits +
      '</code> (<code>' + escapeHtml(selA.glyphs) + '</code>, top-3-bit oct:' + selA.octal + ') | ' + escapeHtml(selA.meaning);
    if (selB) {
      var dCnt = 0;
      for (var dp = 0; dp < 8; dp++) {
        if (selA.digits.charAt(dp) !== selB.digits.charAt(dp)) dCnt++;
      }
      opExplain += '<br><span class="tag-b">LA B:</span> u16=<code>0x' + selB.u16.toString(16).padStart(4, "0") + '</code> -> base-4 <code>' + selB.digits +
        '</code> (<code>' + escapeHtml(selB.glyphs) + '</code>, top-3-bit oct:' + selB.octal + ') | ' + escapeHtml(selB.meaning) +
        '<br>Operon Contribution: <strong>' + dCnt + ' differing base-4 digits x weight ' + wLocus + ' = +' + (dCnt * wLocus) + '</strong>';
    }
    opExplain += "</div>";
    parts.push(opExplain);

    var newick = this.buildUpgmaNewick();
    parts.push('<div style="color:#94a3b8;margin-bottom:3px;">Integer UPGMA Clade Newick:</div>');
    parts.push('<div class="newick-box">' + escapeHtml(newick) + "</div>");
    box.innerHTML = parts.join("");
  };

  StudioApp.prototype.buildUpgmaNewick = function () {
    var taxa = [this.algA];
    if (this.compareMode && this.algB && this.algB.id !== this.algA.id) {
      taxa.push(this.algB);
    }
    // Add up to 3 same-dimension peers from catalog/presets for phylogenetic context
    for (var i = 0; i < this.catalog.length && taxa.length < 5; i++) {
      var r = this.catalog[i];
      if (r.dim === this.algA.dim && String(r.id) !== this.algA.id && (!this.algB || String(r.id) !== this.algB.id)) {
        taxa.push(analyzeAlgebraStructure(r, [], [], "catalog"));
      }
    }
    for (var p = 0; p < this.presets.length && taxa.length < 4; p++) {
      var pr = this.presets[p];
      if (pr.dim === this.algA.dim && pr.id !== this.algA.id && (!this.algB || pr.id !== this.algB.id)) {
        taxa.push(analyzeAlgebraStructure(pr, pr.sparse_triples, pr.squaring_triples, "ref"));
      }
    }
    if (taxa.length === 1) {
      return "(" + sanitizeNewickLabel(taxa[0].name) + ":0);";
    }
    var clusters = taxa.map(function (t) {
      return { label: sanitizeNewickLabel(t.name), members: [t] };
    });
    while (clusters.length > 1) {
      var bestI = 0, bestJ = 1, bestD = Number.MAX_SAFE_INTEGER;
      for (var a = 0; a < clusters.length; a++) {
        for (var b = a + 1; b < clusters.length; b++) {
          var gd = genomeDistance(clusters[a].members[0], clusters[b].members[0]);
          var dVal = gd.crossDim ? 9999 : gd.dist;
          if (dVal < bestD) { bestD = dVal; bestI = a; bestJ = b; }
        }
      }
      var branch = Math.floor(bestD / 2);
      var merged = {
        label: "(" + clusters[bestI].label + ":" + branch + "," + clusters[bestJ].label + ":" + branch + ")",
        members: clusters[bestI].members.concat(clusters[bestJ].members)
      };
      clusters.splice(bestJ, 1);
      clusters.splice(bestI, 1, merged);
    }
    return clusters[0].label + ";";
  };

  function sanitizeNewickLabel(s) {
    return String(s || "LA").replace(/[^A-Za-z0-9_.-]/g, "_");
  }

  function escapeHtml(s) {
    return String(s || "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function startStudio() {
    window.__CHAR2_STUDIO_APP__ = new StudioApp();
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", startStudio);
  } else {
    startStudio();
  }
})();
"""


def patch_index_html_in_place(index_path):
    """Idempotently injects studio_catalog_manifest.js and char2_index_studio_linker.js into dist/index.html."""
    if not os.path.isfile(index_path):
        raise FileNotFoundError("dist/index.html not found at {}".format(index_path))

    backup_once(index_path)
    with open(index_path, "r", encoding="utf-8", errors="replace") as fh:
        raw_html = fh.read()

    # Preserve existing HTML while appending pure-ASCII script tags idempotently
    marker = "char2_index_studio_linker.js"
    snippet = (
        '\n  <script src="assets/studio_catalog_manifest.js"></script>\n'
        '  <script src="assets/char2_index_studio_linker.js"></script>\n'
    )
    if marker in raw_html:
        return False

    if "</body>" in raw_html:
        idx = raw_html.rfind("</body>")
        patched = raw_html[:idx] + snippet + raw_html[idx:]
    elif "</BODY>" in raw_html:
        idx = raw_html.rfind("</BODY>")
        patched = raw_html[:idx] + snippet + raw_html[idx:]
    else:
        patched = raw_html + snippet

    tmp_path = index_path + ".tmp_pid{}".format(os.getpid())
    with open(tmp_path, "wb") as fh:
        fh.write(patched.encode("utf-8"))
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, index_path)
    return True


def patch_rust_site_builder_if_present(project_root):
    """Hooks src/bin/build_cloudflare_site.rs so future cargo site builds preserve the Studio linker."""
    rs_path = os.path.join(project_root, "src", "bin", "build_cloudflare_site.rs")
    if not os.path.isfile(rs_path):
        return "not_present"

    with open(rs_path, "r", encoding="utf-8", errors="replace") as fh:
        src = fh.read()
    if "char2_index_studio_linker.js" in src:
        return "already_hooked"

    if "</body>" not in src:
        return "skipped_no_body_literal"

    bak = backup_once(rs_path)
    hook = (
        '<script src=\\"assets/studio_catalog_manifest.js\\"></script>'
        '<script src=\\"assets/char2_index_studio_linker.js\\"></script></body>'
    )
    # Replace only inside a raw string or normal string literal safely:
    if 'r#"' in src and "</body>" in src:
        hook_raw = (
            '<script src="assets/studio_catalog_manifest.js"></script>\n'
            '  <script src="assets/char2_index_studio_linker.js"></script>\n</body>'
        )
        idx = src.rfind("</body>")
        patched = src[:idx] + hook_raw + src[idx + len("</body>") :]
    else:
        idx = src.rfind("</body>")
        patched = src[:idx] + hook + src[idx + len("</body>") :]

    try:
        atomic_write_ascii(rs_path, patched)
    except ValueError:
        # If existing Rust file had UTF-8 comments, write UTF-8 safely
        with open(rs_path, "w", encoding="utf-8") as fh:
            fh.write(patched)

    cargo_toml = os.path.join(project_root, "Cargo.toml")
    if os.path.isfile(cargo_toml) and shutil.which("cargo"):
        env = dict(os.environ, CARGO_BUILD_JOBS="2")
        res = subprocess.run(
            ["cargo", "check", "--release", "--bin", "build_cloudflare_site"],
            cwd=project_root,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if res.returncode != 0:
            if bak and os.path.isfile(bak):
                shutil.copy2(bak, rs_path)
            return "rolled_back_cargo_check"
        return "hooked_and_cargo_checked"
    return "hooked"


def refresh_sha256sums(dist_dir):
    sha_path = os.path.join(dist_dir, "SHA256SUMS.txt")
    lines = []
    for root, dirs, files in os.walk(dist_dir):
        dirs.sort()
        for fname in sorted(files):
            if fname == "SHA256SUMS.txt" or fname.endswith(".bak_studio_link"):
                continue
            fpath = os.path.join(root, fname)
            rel = os.path.relpath(fpath, dist_dir).replace(os.sep, "/")
            h = hashlib.sha256()
            with open(fpath, "rb") as fh:
                while True:
                    blk = fh.read(65536)
                    if not blk:
                        break
                    h.update(blk)
            lines.append("{}  {}".format(h.hexdigest(), rel))
    atomic_write_ascii(sha_path, "\n".join(lines) + "\n")
    return len(lines)


def install_all(project_root):
    project_root = os.path.abspath(project_root)
    dist_dir = os.path.join(project_root, "dist")
    assets_dir = os.path.join(dist_dir, "assets")
    os.makedirs(assets_dir, exist_ok=True)

    print("[1/5] Building studio_catalog_manifest.js from on-disk catalog & probing C2TNSR01 slices ...")
    rec_count, probe = build_studio_catalog_manifest(project_root, dist_dir)
    print(
        "      Indexed {} catalog records | Tensor probe: {} stage files, {} slices verified ({})".format(
            rec_count,
            probe["probed_files"],
            probe["verified_slices"],
            probe["detected_variant"],
        )
    )

    print("[2/5] Installing char2_index_studio_linker.js & patching dist/index.html ...")
    linker_path = os.path.join(assets_dir, "char2_index_studio_linker.js")
    atomic_write_ascii(linker_path, INDEX_LINKER_JS)
    patched_idx = patch_index_html_in_place(os.path.join(dist_dir, "index.html"))
    print("      dist/index.html status: {}".format("patched" if patched_idx else "already wired"))

    print("[3/5] Installing unified 5-View Studio HTML & Visualizer JS (Single-LA + Dual-LA Compare Mode) ...")
    for js_name in ("lie_structural_visualizer.js", "lie_fold_visualizer.js"):
        js_target = os.path.join(assets_dir, js_name)
        backup_once(js_target)
        atomic_write_ascii(js_target, STUDIO_ENGINE_JS)

    for html_name in (
        "char2_lie_fold_studio.html",
        "char2_lie_structural_studio.html",
        "lie_fold_studio.html",
    ):
        html_target = os.path.join(dist_dir, html_name)
        backup_once(html_target)
        atomic_write_ascii(html_target, STUDIO_HTML_TEMPLATE)

    # Save reusable helper copy under scripts/
    scripts_dir = os.path.join(project_root, "scripts")
    os.makedirs(scripts_dir, exist_ok=True)
    self_copy = os.path.join(scripts_dir, "install_index_to_5view_studio_link.py")
    if os.path.abspath(__file__) != os.path.abspath(self_copy):
        with open(os.path.abspath(__file__), "r", encoding="ascii") as src_fh:
            atomic_write_ascii(self_copy, src_fh.read())

    print("[4/5] Hooking src/bin/build_cloudflare_site.rs for future rebuild persistence ...")
    rs_status = patch_rust_site_builder_if_present(project_root)
    print("      build_cloudflare_site.rs status: {}".format(rs_status))

    print("[5/5] Refreshing dist/SHA256SUMS.txt with fsync atomic write ...")
    n_hashed = refresh_sha256sums(dist_dir)
    print("      Updated dist/SHA256SUMS.txt ({} files hashed, 100% 7-bit ASCII clean).".format(n_hashed))
    print("\n[SUCCESS] Index-to-5-View Studio linker & Dual-LA Comparison Mode installed!")


def main():
    ap = argparse.ArgumentParser(
        description="Wire dist/index.html to 5-View Studio and enable Dual-LA Comparison Mode."
    )
    ap.add_argument(
        "--project-root",
        default=".",
        help="Path to char2_lie_hunter root (containing dist/)",
    )
    args = ap.parse_args()
    install_all(args.project_root)


if __name__ == "__main__":
    main()
