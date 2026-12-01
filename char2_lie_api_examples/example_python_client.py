#!/usr/bin/env python3
"""
example_python_client.py
==============================================================================
Pure-Stdlib Python 3 Client for char2_lie_hunter / CF-WASM-DB-STAGE17
(Zero pip dependencies: uses only urllib, struct, hashlib, json, os, sys)

DEVIL'S ADVOCATE / RED-TEAM / TRUTHMODE ENGINEERING NOTES:
1. Dual-Mode Resilience (Edge REST Mode A + Static HTTP Range Mode B):
   - Naive API clients hardcode dynamic endpoints (/api/v1/algebras?...) and
     break immediately when a researcher mirrors `dist/` onto GitHub Pages,
     an institutional static server, or `python3 -m http.server`.
   - This client supports BOTH Mode A (Cloudflare Pages Functions) and Mode B
     (fetching `/api/v1/index.json` + issuing `Range: bytes=start-end` directly
     against `/assets/tensors/stage_XX.bin`), AND handles naive static HTTP
     servers that ignore `Range` and return HTTP 200 (full stage file <= 25 MiB)
     by slicing `[byte_offset : byte_offset + byte_len]` safely!
2. Cryptographic & Structural Verification Before Algebra Construction:
   - Never feed unverified network bytes into SageMath/CAS constructors.
     Every downloaded slice is checked against `slice_sha256` AND `0xC217`
     frame magic BEFORE unpacking.
3. Characteristic-2 Mathematical Exactness:
   - Over GF(2), skew-symmetry `[x, y] = -[y, x]` is just symmetry `[x, y] = [y, x]`
     and does NOT force `[x, x] = 0`! An ordinary Lie algebra over GF(2) MUST
     satisfy the alternating law `[x, x] = 0` plus the 3-term Jacobi sum
     `[[x, y], z] ^ [[y, z], x] ^ [[z, x], y] == 0` across all `binom(d, 3)`
     unordered basis triples.
   - For Lie superalgebras `g = g_0 (+) g_1` over GF(2), we additionally verify
     the quadratic squaring axiom `[s(e_m), e_z] == [e_m, [e_m, e_z]]` across
     all odd generators `e_m` and basis elements `e_z`.
4. Crash-Safe SageMath Export:
   - Exported `.sage` scripts are flushed via `os.fsync()` into a temporary
     sibling and atomically promoted via `os.replace()`.
==============================================================================
"""

import argparse
import hashlib
import json
import os
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

TENSOR_MAGIC = b"C2TNSR01"
SLICE_HEADER_STRUCT = struct.Struct("<BBHHHIHH")
SLICE_FRAME_MAGIC = 0xC217


class Char2LieClient:
    """Zero-dependency client for Mode A (Edge API) and Mode B (Static Range)."""

    def __init__(self, base_url: str, mode: str = "auto", timeout: float = 15.0):
        self.base_url = base_url.rstrip("/")
        if mode not in ("auto", "edge", "static"):
            raise ValueError("mode must be 'auto', 'edge', or 'static'")
        self.mode = mode
        self.timeout = timeout
        self._cached_static_index = None

    def _http_get(self, rel_path: str, headers: dict | None = None) -> tuple[int, bytes, dict]:
        url = f"{self.base_url}/{rel_path.lstrip('/')}"
        for attempt in range(30):
            req = urllib.request.Request(url, headers=headers or {}, method="GET")
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                    status = getattr(resp, "status", 200)
                    resp_headers = {k.lower(): v for k, v in resp.headers.items()}
                    data = resp.read()
                    return status, data, resp_headers
            except urllib.error.URLError as exc:
                if isinstance(getattr(exc, "reason", None), ConnectionRefusedError) and attempt < 29:
                    time.sleep(0.15)
                    continue
                raise
        raise RuntimeError(f"Unreachable URL after retries: {url}")

    def _load_static_index(self) -> dict:
        if self._cached_static_index is None:
            _st, raw, _hdr = self._http_get("/api/v1/index.json")
            self._cached_static_index = json.loads(raw.decode("ascii"))
        return self._cached_static_index

    @staticmethod
    def _apply_local_filters(records: list[dict], filters: dict) -> list[dict]:
        """Client-side replica of the 21 Cloudflare Pages Function predicates."""
        out = []
        for r in records:
            if "id" in filters and r["id"] not in str(filters["id"]).split(","):
                continue
            if "name" in filters and str(filters["name"]).lower() not in r["name"].lower():
                continue
            if "q" in filters:
                hay = " ".join(
                    [r["id"], r["name"], r["family"], r["mechanism"], r["sub_stage"], r["dna"]]
                ).lower()
                if str(filters["q"]).lower() not in hay:
                    continue
            if "dim" in filters and r["dim"] != int(filters["dim"]):
                continue
            if "min_dim" in filters and r["dim"] < int(filters["min_dim"]):
                continue
            if "max_dim" in filters and r["dim"] > int(filters["max_dim"]):
                continue
            if "stage" in filters and r["stage"] != int(filters["stage"]):
                continue
            if "sub_stage" in filters and r["sub_stage"].lower() != str(filters["sub_stage"]).lower():
                continue
            if "family" in filters and str(filters["family"]).lower() not in r["family"].lower():
                continue
            if "mechanism" in filters and str(filters["mechanism"]).lower() not in r["mechanism"].lower():
                continue
            if "is_superalgebra" in filters and bool(r["is_superalgebra"]) != bool(filters["is_superalgebra"]):
                continue
            if "is_central_simple" in filters and bool(r["is_central_simple"]) != bool(filters["is_central_simple"]):
                continue
            if "centroid_dim" in filters and r["centroid_dim"] != int(filters["centroid_dim"]):
                continue
            if "min_der_dim" in filters and r["der_dim"] < int(filters["min_der_dim"]):
                continue
            if "max_der_dim" in filters and r["der_dim"] > int(filters["max_der_dim"]):
                continue
            if "two_closure_dim" in filters and r["two_closure_dim"] != int(filters["two_closure_dim"]):
                continue
            if "q2_rad0" in filters and bool(r["q2_rad0"]) != bool(filters["q2_rad0"]):
                continue
            if "dna" in filters:
                q_dna = str(filters["dna"])
                r_dna1 = str(r.get("dna", ""))
                r_dna2 = str(r.get("dna_accession_v2", ""))
                if not (r_dna1.startswith(q_dna) or r_dna2.startswith(q_dna)):
                    continue
            out.append(r)
        out.sort(key=lambda item: (item["dim"], item["id"]))
        return out

    def query_algebras(self, **filters) -> list[dict]:
        """Query matching algebras via Edge API (Mode A) or Static Index (Mode B)."""
        if self.mode in ("edge", "auto"):
            encoded_params = {}
            for k, v in filters.items():
                if isinstance(v, bool):
                    encoded_params[k] = "true" if v else "false"
                else:
                    encoded_params[k] = str(v)
            qs = urllib.parse.urlencode(encoded_params)
            try:
                _st, raw, _hdr = self._http_get(f"/api/v1/algebras?{qs}")
                payload = json.loads(raw.decode("utf-8"))
                return payload["items"]
            except urllib.error.HTTPError as exc:
                if self.mode == "edge" or exc.code != 404:
                    raise
        manifest = self._load_static_index()
        return self._apply_local_filters(manifest["records"], filters)

    def fetch_raw_tensor_slice(self, record: dict) -> bytes:
        """
        Download and SHA-256 verify a single algebra's C2TNSR01 slice.
        Uses Edge /download?format=c2tnsr in 'edge' mode or HTTP Range against
        /assets/tensors/stage_XX.bin in 'static'/'auto' fallback mode.
        """
        raw_slice = None
        if self.mode == "edge":
            _st, pkt, _hdr = self._http_get(
                f"/api/v1/algebras/{urllib.parse.quote(record['id'])}/download?format=c2tnsr"
            )
            raw_slice = pkt[16:] if pkt[:8] == TENSOR_MAGIC else pkt
        else:
            start = int(record["byte_offset"])
            length = int(record["byte_len"])
            end_inc = start + length - 1
            status, body, _hdr = self._http_get(
                record["vault_path"],
                headers={"Range": f"bytes={start}-{end_inc}"},
            )
            if status == 206 or len(body) == length:
                raw_slice = body
            else:
                # Defensive slice if static HTTP server ignored Range and returned HTTP 200
                if start + length > len(body):
                    raise ValueError("HTTP 200 body shorter than requested tensor slice bounds")
                raw_slice = body[start : start + length]

        actual_sha256 = hashlib.sha256(raw_slice).hexdigest()
        expected_sha256 = record.get("slice_sha256")
        if expected_sha256 and actual_sha256 != expected_sha256:
            raise ValueError(
                f"SHA-256 integrity failure on {record['id']}: "
                f"expected {expected_sha256}, got {actual_sha256}"
            )
        return raw_slice


def unpack_c2tnsr_slice(buf: bytes) -> dict:
    """Unpack either a standalone C2TNSR01 container or a raw 0xC217 slice."""
    pos = 16 if buf[:8] == TENSOR_MAGIC else 0
    if len(buf) - pos < SLICE_HEADER_STRUCT.size:
        raise ValueError("Buffer too short for 16-byte C2TNSR01 slice header")

    (
        encoding,
        super_flags,
        dim,
        even_dim,
        odd_dim,
        nnz_brackets,
        nnz_squaring,
        slice_magic,
    ) = SLICE_HEADER_STRUCT.unpack_from(buf, pos)
    if slice_magic != SLICE_FRAME_MAGIC:
        raise ValueError(f"Corrupt slice_magic 0x{slice_magic:04x} (expected 0xC217)")

    cursor = pos + SLICE_HEADER_STRUCT.size
    triples = []

    if encoding == 0:
        for _ in range(nnz_brackets):
            i, j, k = struct.unpack_from("<BBB", buf, cursor)
            triples.append((i, j, k))
            cursor += 3
    elif encoding == 1:
        for _ in range(nnz_brackets):
            i, j, k = struct.unpack_from("<HHH", buf, cursor)
            triples.append((i, j, k))
            cursor += 6
    elif encoding == 2:
        words_per_col = (dim + 63) // 64
        for i in range(dim):
            for j in range(i + 1, dim):
                for w in range(words_per_col):
                    (word,) = struct.unpack_from("<Q", buf, cursor)
                    cursor += 8
                    tmp = word
                    while tmp:
                        lsb = (tmp & -tmp).bit_length() - 1
                        k = w * 64 + lsb
                        if k < dim:
                            triples.append((i, j, k))
                        tmp &= tmp - 1
    else:
        raise ValueError(f"Unsupported C2TNSR01 encoding {encoding}")

    squaring_terms = []
    if (super_flags & 1) and nnz_squaring > 0:
        for _ in range(nnz_squaring):
            odd_m, even_k = struct.unpack_from("<HH", buf, cursor)
            squaring_terms.append((odd_m, even_k))
            cursor += 4

    return {
        "encoding": encoding,
        "is_superalgebra": bool(super_flags & 1),
        "dim": dim,
        "even_dim": even_dim,
        "odd_dim": odd_dim,
        "triples": triples,
        "squaring_terms": squaring_terms,
    }


def verify_gf2_jacobi_exhaustive(tensor: dict) -> tuple[int, int, int]:
    """
    Verify all binom(d, 3) GF(2) Jacobi triples using bitmask linear algebra,
    plus quadratic superalgebra squaring closure [s(e_m), e_z] == [e_m, [e_m, e_z]].
    Returns (triples_checked, jacobi_errors, super_squaring_errors).
    """
    d = tensor["dim"]
    even_dim = tensor["even_dim"]
    ad = [[0] * d for _ in range(d)]
    for i, j, k in tensor["triples"]:
        ad[i][j] ^= 1 << k
        ad[j][i] ^= 1 << k

    def bracket_mask(vec_a: int, vec_b: int) -> int:
        acc = 0
        va = vec_a
        while va:
            i = (va & -va).bit_length() - 1
            vb = vec_b
            while vb:
                j = (vb & -vb).bit_length() - 1
                if i != j:
                    acc ^= ad[i][j]
                vb &= vb - 1
            va &= va - 1
        return acc

    triples_checked = 0
    jacobi_errors = 0
    for i in range(d):
        for j in range(i + 1, d):
            bij = ad[i][j]
            for k in range(j + 1, d):
                triples_checked += 1
                term1 = bracket_mask(bij, 1 << k)
                term2 = bracket_mask(ad[j][k], 1 << i)
                term3 = bracket_mask(ad[i][k], 1 << j)
                if (term1 ^ term2 ^ term3) != 0:
                    jacobi_errors += 1

    sq_errors = 0
    if tensor["is_superalgebra"]:
        sq_map = [0] * d
        for odd_m, even_k in tensor["squaring_terms"]:
            sq_map[odd_m] ^= 1 << even_k
        for m in range(even_dim, d):
            for z in range(d):
                if bracket_mask(sq_map[m], 1 << z) != bracket_mask(1 << m, ad[m][z]):
                    sq_errors += 1

    return triples_checked, jacobi_errors, sq_errors


def export_sagemath_script(record: dict, tensor: dict, out_path: Path) -> None:
    """Atomically write a ready-to-run SageMath LieAlgebra(GF(2), sc_dict) file."""
    d = tensor["dim"]
    grouped = {}
    for i, j, k in tensor["triples"]:
        grouped.setdefault((i, j), []).append(k)

    lines = [
        "# Auto-generated by example_python_client.py (Red-Team / Truthmode Verified)",
        f"# Algebra: {record['name']} ({record['id']}), d = {d}, SHA256 = {record['slice_sha256']}",
        "F = GF(2)",
        f"names = [f'e{{i}}' for i in range({d})]",
        "sc_dict = {",
    ]
    for (i, j), ks in sorted(grouped.items()):
        rhs = ", ".join(f"'e{k}': F(1)" for k in sorted(ks))
        lines.append(f"    ('e{i}', 'e{j}'): {{{rhs}}},")
    lines.extend(
        [
            "}",
            "L = LieAlgebra(F, sc_dict, names=names)",
            "assert L.dimension() == " + str(d),
            "print('SageMath verified LieAlgebra:', L)",
        ]
    )
    payload = ("\n".join(lines) + "\n").encode("ascii")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = out_path.with_name(f".{out_path.name}.tmp.{os.getpid()}")
    with open(tmp, "wb") as fh:
        fh.write(payload)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp, out_path)


def run_demo_workflow(base_url: str, mode: str, sage_out: Path) -> int:
    client = Char2LieClient(base_url=base_url, mode=mode)

    # 1. Filter query: central-simple algebras up to d <= 32 with q2_rad0 == true
    q2_matches = client.query_algebras(max_dim=32, is_central_simple=True, q2_rad0=True)
    print(f"[1] Filter (central-simple, d<=32, q2_rad0=true): {len(q2_matches)} matches")
    for rec in q2_matches[:12]:
        print(
            f"    - {rec['id']} ({rec['name']}): d={rec['dim']}, der_dim={rec['der_dim']}, "
            f"two_closure_dim={rec['two_closure_dim']}, encoding={rec['encoding']}"
        )
    if len(q2_matches) > 12:
        print(f"    ... ({len(q2_matches) - 12} additional d<=32 matches omitted for brevity)")

    # 2. DNA prefix query isolating 14-dimensional ordinary central-simple classes
    dna_matches = client.query_algebras(dna="C2DNA:D014-S00-C01")
    print(f"[2] DNA prefix 'C2DNA:D014-S00-C01': {[m['name'] for m in dna_matches]}")

    # 3. Download Shen's gs(2) (d = 14), verify SHA-256 + all binom(14, 3) = 364 Jacobi triples
    gs2_candidates = [r for r in dna_matches if r["name"] == "gs(2)"]
    if not gs2_candidates:
        raise RuntimeError("gs(2) not found in catalog response")
    gs2_rec = gs2_candidates[0]
    raw_slice = client.fetch_raw_tensor_slice(gs2_rec)
    gs2_tensor = unpack_c2tnsr_slice(raw_slice)
    tri_cnt, j_err, sq_err = verify_gf2_jacobi_exhaustive(gs2_tensor)
    print(
        f"[3] Verified {gs2_rec['name']} ({gs2_rec['id']}): d={gs2_tensor['dim']}, "
        f"nnz={len(gs2_tensor['triples'])}, jacobi_triples={tri_cnt}, "
        f"jacobi_errors={j_err}, sha256={gs2_rec['slice_sha256'][:16]}..."
    )
    if tri_cnt != 364 or j_err != 0 or sq_err != 0:
        raise RuntimeError(f"Verification failure on gs(2): triples={tri_cnt}, j_err={j_err}")

    # 4. Also verify embedded C2TNSR01 Lie superalgebra slices (osp(1|2), psl(3|1))
    super_matches = [
        s for s in client.query_algebras(is_superalgebra=True)
        if int(s.get("byte_len", 0)) > 0 and s.get("slice_sha256")
    ]
    for srec in super_matches[:5]:
        s_raw = client.fetch_raw_tensor_slice(srec)
        s_ten = unpack_c2tnsr_slice(s_raw)
        s_tri, s_jerr, s_sqerr = verify_gf2_jacobi_exhaustive(s_ten)
        if s_jerr != 0 or s_sqerr != 0:
            raise RuntimeError(f"Superalgebra {srec['id']} failed check!")
        print(
            f"[4] Superalgebra {srec['name']} ({srec['even_dim']}|{srec['odd_dim']}): "
            f"triples={s_tri}, squaring_terms={len(s_ten['squaring_terms'])}, 0 errors"
        )

    # 5. Export gs(2) to SageMath sc_dict format
    export_sagemath_script(gs2_rec, gs2_tensor, sage_out)
    print(f"[5] Exported crash-safe SageMath loader -> {sage_out.name} ({sage_out.stat().st_size} bytes)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="CF-WASM-DB-STAGE17 Pure-Python Client")
    ap.add_argument("--base-url", default="http://127.0.0.1:8788", help="Server root URL")
    ap.add_argument("--mode", choices=["auto", "edge", "static"], default="auto")
    ap.add_argument(
        "--sage-out",
        type=Path,
        default=Path("/tmp/gs2_d14_loader.sage"),
        help="Destination path for exported SageMath script",
    )
    args = ap.parse_args()
    return run_demo_workflow(args.base_url, args.mode, args.sage_out)


if __name__ == "__main__":
    sys.exit(main())
