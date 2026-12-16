#!/usr/bin/env python3
"""
Char-2 Lie Hunter (v0.2.1) -- Read-Only Theorem Discovery Engine
================================================================
DEVIL'S ADVOCATE / TRUTHMODE / RED-TEAM / BLACKHAT STANDARDS:
1. Strict Read-Only Source Policy:
   - Never modifies discoveries/gl_global_canonical_orbit_ledger_2535.json,
     discoveries/gl_unique_tensor_certificates_d10_d14_d15.json,
     dist/assets/catalog_payload.js, or dist/assets/tensors/stage_01..18.bin.
   - All outputs go to a dedicated output directory via atomic temp+fsync+replace.
2. 100% 7-bit ASCII Enforcement:
   - Every emitted JSON, JSONL, and Markdown artifact is verified via
     raw.encode("ascii") prior to disk write.
3. Exact Bitpacked GF(2) Linear Algebra:
   - Floating-point SVD/rank/determinant fails silently over GF(2).
   - All ranks, nullspaces, LUP factorizations, 2-closures (g_[2]),
     derivation algebras Der(g), Killing forms, and Gray-code adjoint
     spectra are computed using exact bitpacked Python integers.
4. Self-Verifying C2TNSR01 Decoder + Schema Introspection:
   - Never trusts assumed JSON key casing or unverified binary strides.
   - Verifies slice_sha256, checks magic b"C2TNSR01", validates alternating
     [e_i, e_i] = 0 and Jacobi identity over GF(2), and quarantines any
     ambiguous layout with a 48-byte hex diagnostic instead of crashing.
5. Checkpoint/Resume & Quarantine:
   - Persists progress atomically after each d=15 orbit analysis and
     quarantines per-record/per-certificate errors to quarantine_rejects.jsonl.
"""

import argparse
import collections
import gc
import hashlib
import json
import math
import os
import re
import signal
import struct
import sys
import time
import traceback
from pathlib import Path


# ---------------------------------------------------------------------------
# RED-TEAM I/O HARDENING (100% 7-BIT ASCII + ATOMIC WRITE + DIR FSYNC)
# ---------------------------------------------------------------------------

def enforce_ascii(text: str, label: str) -> bytes:
    """Programmatically guarantee 100% 7-bit ASCII output."""
    try:
        return text.encode("ascii")
    except UnicodeEncodeError as exc:
        raise ValueError(
            f"ASCII_VIOLATION in {label} at offset {exc.start}: {exc.reason}"
        ) from exc


def fsync_dir(dir_path: Path) -> None:
    """Force OS-level directory metadata flush after atomic rename."""
    flags = os.O_RDONLY
    if hasattr(os, "O_DIRECTORY"):
        flags |= os.O_DIRECTORY
    fd = os.open(str(dir_path), flags)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def atomic_write_ascii(target: Path, text: str, label: str) -> None:
    """Atomic .tmp.<pid> + flush + fsync + os.replace + dir fsync."""
    payload = enforce_ascii(text, label)
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target.with_name(f"{target.name}.tmp.{os.getpid()}")
    with open(tmp_path, "wb") as fh:
        fh.write(payload)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, target)
    fsync_dir(target.parent)


def append_quarantine(q_path: Path, event: dict) -> None:
    """Append a single ASCII JSONL quarantine record and fsync immediately."""
    q_path.parent.mkdir(parents=True, exist_ok=True)
    line = json.dumps(event, ensure_ascii=True, sort_keys=True) + "\n"
    payload = enforce_ascii(line, "quarantine_record")
    with open(q_path, "ab") as fh:
        fh.write(payload)
        fh.flush()
        os.fsync(fh.fileno())


def load_json_strict(path: Path):
    """Read UTF-8/ASCII JSON file strictly."""
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def load_js_payload_json(path: Path):
    """
    Extract JSON payload from dist/assets/catalog_payload.js without executing JS.
    Devil's Advocate note: JS wrappers vary (window.X = {...}; vs const X = [...];).
    We locate the first '{' or '[' and use JSONDecoder.raw_decode() so trailing
    semicolons or comments never break parsing.
    """
    raw = path.read_text(encoding="utf-8")
    dec = json.JSONDecoder()
    m = re.search(r"[\{\[]", raw)
    if not m:
        raise ValueError(f"No JSON object/array start found in {path}")
    obj, _ = dec.raw_decode(raw, m.start())
    return obj


# ---------------------------------------------------------------------------
# EXACT BITPACKED GF(2) LINEAR ALGEBRA ENGINE
# ---------------------------------------------------------------------------

def gf2_rank(rows: list) -> int:
    """Exact rank over GF(2) of a list of row-bitmasks (Python ints)."""
    pivots = {}
    for row in rows:
        r = row
        while r:
            lsb = r & -r
            if lsb in pivots:
                r ^= pivots[lsb]
            else:
                pivots[lsb] = r
                break
    return len(pivots)


def gf2_mat_mul(A: list, B: list, n: int) -> list:
    """
    Exact n x n matrix product A * B over GF(2).
    Convention: A[i] is an n-bit int where bit j is entry A_{i,j}.
    Row i of A*B is XOR_{k: bit k set in A[i]} B[k].
    """
    out = [0] * n
    for i in range(n):
        row_a = A[i]
        acc = 0
        while row_a:
            lsb = row_a & -row_a
            k = lsb.bit_length() - 1
            acc ^= B[k]
            row_a ^= lsb
        out[i] = acc
    return out


def gf2_mat_transpose(A: list, n: int) -> list:
    """Exact transpose of n x n bitpacked GF(2) matrix."""
    T = [0] * n
    for i in range(n):
        row = A[i]
        bit_i = 1 << i
        while row:
            lsb = row & -row
            j = lsb.bit_length() - 1
            T[j] |= bit_i
            row ^= lsb
    return T


def gf2_mat_vec(A: list, v: int, n: int) -> int:
    """Exact column-vector product (A * v) over GF(2)."""
    res = 0
    for i in range(n):
        if (A[i] & v).bit_count() & 1:
            res |= (1 << i)
    return res


def gf2_mat_inv(A: list, n: int):
    """Exact inverse of n x n GF(2) matrix, or None if singular."""
    M = list(A)
    I = [1 << i for i in range(n)]
    for col in range(n):
        bit = 1 << col
        piv = -1
        for r in range(col, n):
            if M[r] & bit:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            I[col], I[piv] = I[piv], I[col]
        mc = M[col]
        ic = I[col]
        for r in range(n):
            if r != col and (M[r] & bit):
                M[r] ^= mc
                I[r] ^= ic
    return I


def gf2_lup_factor(A: list, n: int):
    """
    Exact Bruhat / LUP factorization P * A = L * U over GF(2).
    Returns dict with invertible, P (row permutation), L, U, verified flag,
    and Hamming weights (sparsity diagnostics for Theorem A).
    """
    P = list(range(n))
    L = [1 << i for i in range(n)]
    U = list(A)
    for col in range(n):
        bit = 1 << col
        piv = -1
        for r in range(col, n):
            if U[r] & bit:
                piv = r
                break
        if piv == -1:
            return {"invertible": False, "rank": gf2_rank(A)}
        if piv != col:
            U[col], U[piv] = U[piv], U[col]
            P[col], P[piv] = P[piv], P[col]
            low_mask = (1 << col) - 1
            lc_low = L[col] & low_mask
            lp_low = L[piv] & low_mask
            L[col] = (L[col] & ~low_mask) | lp_low
            L[piv] = (L[piv] & ~low_mask) | lc_low
        uc = U[col]
        for r in range(col + 1, n):
            if U[r] & bit:
                U[r] ^= uc
                L[r] ^= bit

    # Truthmode verification: check L * U == P * A
    LU = gf2_mat_mul(L, U, n)
    PA = [A[P[i]] for i in range(n)]
    verified = (LU == PA)

    # Permutation cycle decomposition of P
    seen = [False] * n
    cycles = []
    for i in range(n):
        if not seen[i]:
            cyc = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cyc.append(cur)
                cur = P[cur]
            cycles.append(len(cyc))
    cycles.sort(reverse=True)

    return {
        "invertible": True,
        "det_mod2": 1,
        "verified_PA_eq_LU": verified,
        "perm_cycle_lengths": cycles,
        "perm_fixed_points": sum(1 for i in range(n) if P[i] == i),
        "hamming_A": sum(r.bit_count() for r in A),
        "hamming_L_strict": sum(r.bit_count() for r in L) - n,
        "hamming_U_strict": sum(r.bit_count() for r in U) - n,
    }


def gf2_mat_order(A: list, n: int, max_order: int = 16384):
    """Compute exact order of A in GL(n, GF(2)) up to max_order."""
    ident = [1 << i for i in range(n)]
    cur = list(A)
    for k in range(1, max_order + 1):
        if cur == ident:
            return k
        cur = gf2_mat_mul(cur, A, n)
    return None


def gf2_is_permutation_matrix(A: list, n: int) -> bool:
    """Check if A is a pure basis permutation (each row & col has weight 1)."""
    col_mask = 0
    for r in A:
        if r.bit_count() != 1:
            return False
        col_mask |= r
    return col_mask == ((1 << n) - 1)


# ---------------------------------------------------------------------------
# CHAR-2 LIE ALGEBRA STRUCTURE & INVARIANTS
# ---------------------------------------------------------------------------

def bracket_to_ad_mats(bracket: list, d: int) -> list:
    """
    Convert bracket[i][j] (d-bit int = [e_i, e_j]) to ad_mats[i],
    where column j of ad_mats[i] is [e_i, e_j].
    Thus (ad_mats[i] * e_j) == bracket[i][j].
    """
    ad_mats = []
    for i in range(d):
        M = [0] * d
        for j in range(d):
            vec = bracket[i][j]
            bit_j = 1 << j
            while vec:
                lsb = vec & -vec
                k = lsb.bit_length() - 1
                M[k] |= bit_j
                vec ^= lsb
        ad_mats.append(M)
    return ad_mats


def verify_char2_lie_axioms(bracket: list, d: int, max_jacobi_checks: int = 50000) -> dict:
    """
    Truthmode verification gate:
    1. Alternativity: [e_i, e_i] == 0
    2. Symmetry (char 2 skew-symmetry): [e_i, e_j] == [e_j, e_i]
    3. Jacobi identity: [e_i, [e_j, e_k]] ^ [e_j, [e_k, e_i]] ^ [e_k, [e_i, e_j]] == 0
    """
    alt_fail = sum(1 for i in range(d) if bracket[i][i] != 0)
    sym_fail = 0
    for i in range(d):
        for j in range(i + 1, d):
            if bracket[i][j] != bracket[j][i]:
                sym_fail += 1

    def apply_bracket(idx: int, vec: int) -> int:
        acc = 0
        v = vec
        row = bracket[idx]
        while v:
            lsb = v & -v
            m = lsb.bit_length() - 1
            acc ^= row[m]
            v ^= lsb
        return acc

    jac_fail = 0
    jac_checked = 0
    total_triples = d * (d - 1) * (d - 2) // 6
    if total_triples <= max_jacobi_checks:
        for i in range(d):
            for j in range(i + 1, d):
                bij = bracket[i][j]
                for k in range(j + 1, d):
                    t1 = apply_bracket(i, bracket[j][k])
                    t2 = apply_bracket(j, bracket[k][i])
                    t3 = apply_bracket(k, bij)
                    jac_checked += 1
                    if (t1 ^ t2 ^ t3) != 0:
                        jac_fail += 1
    else:
        # Deterministic stride sampling for large d
        step = max(1, total_triples // max_jacobi_checks)
        idx_cnt = 0
        for i in range(d):
            for j in range(i + 1, d):
                bij = bracket[i][j]
                for k in range(j + 1, d):
                    if idx_cnt % step == 0:
                        t1 = apply_bracket(i, bracket[j][k])
                        t2 = apply_bracket(j, bracket[k][i])
                        t3 = apply_bracket(k, bij)
                        jac_checked += 1
                        if (t1 ^ t2 ^ t3) != 0:
                            jac_fail += 1
                    idx_cnt += 1

    return {
        "valid_lie_char2": (alt_fail == 0 and sym_fail == 0 and jac_fail == 0),
        "alt_fail": alt_fail,
        "sym_fail": sym_fail,
        "jacobi_fail": jac_fail,
        "jacobi_checked": jac_checked,
        "jacobi_exhaustive": (total_triples <= max_jacobi_checks),
    }


def compute_basic_invariants(bracket: list, ad_mats: list, d: int) -> dict:
    """Compute dim Z(g), dim [g,g], Killing form rank & diagonal trace over GF(2)."""
    # Derived subalgebra [g, g]
    derived_vecs = []
    for i in range(d):
        for j in range(i + 1, d):
            v = bracket[i][j]
            if v:
                derived_vecs.append(v)
    dim_derived = gf2_rank(derived_vecs)

    # Center Z(g): kernel of x -> ad(x), i.e., linear dependence of ad_mats[0..d-1]
    flat_ads = []
    for i in range(d):
        f = 0
        M = ad_mats[i]
        for r in range(d):
            f |= (M[r] << (r * d))
        flat_ads.append(f)
    dim_ad = gf2_rank(flat_ads)
    dim_center = d - dim_ad

    # Mod-2 Killing form K_{ij} = Tr(ad(e_i) * ad(e_j)) mod 2
    # Tr(A * B) = sum_{r, c} A_{r,c} B_{c,r} mod 2 = sum_r popcount(A[r] & B_T[r]) mod 2
    ad_T = [gf2_mat_transpose(M, d) for M in ad_mats]
    K_rows = [0] * d
    diag_nonzero = 0
    for i in range(d):
        Ai = ad_mats[i]
        row_mask = 0
        for j in range(i, d):
            BjT = ad_T[j]
            tr = 0
            for r in range(d):
                tr ^= (Ai[r] & BjT[r]).bit_count()
            if tr & 1:
                row_mask |= (1 << j)
                if i == j:
                    diag_nonzero += 1
        K_rows[i] |= row_mask
        for j in range(i + 1, d):
            if (row_mask >> j) & 1:
                K_rows[j] |= (1 << i)
    killing_rank = gf2_rank(K_rows)

    return {
        "dim": d,
        "dim_derived": dim_derived,
        "dim_center": dim_center,
        "dim_ad": dim_ad,
        "is_perfect": (dim_derived == d),
        "is_centerless": (dim_center == 0),
        "killing_rank": killing_rank,
        "killing_rad_dim": d - killing_rank,
        "killing_diag_nonzero": diag_nonzero,
        "killing_rank_is_even": (killing_rank % 2 == 0),
    }


def compute_2_closure_dim(ad_mats: list, d: int, max_dim: int = 256) -> dict:
    """
    Compute exact dimension of the minimal 2-envelope (2-closure) g_[2] in Der(g).
    In char 2, (ad x)^2 is a derivation and (A + B)^2 = A^2 + B^2 + [A, B].
    Closing span(ad(g)) under A -> A^2 and [A, B] = AB + BA yields g_[2].
    """
    def flatten(M: list) -> int:
        f = 0
        for r in range(d):
            f |= (M[r] << (r * d))
        return f

    pivots = {}
    gens = []
    queue = collections.deque()

    def try_insert(M: list) -> bool:
        f = flatten(M)
        r = f
        while r:
            lsb = r & -r
            if lsb in pivots:
                r ^= pivots[lsb]
            else:
                pivots[lsb] = r
                gens.append(M)
                queue.append(M)
                return True
        return False

    for M in ad_mats:
        try_insert(M)
    dim_ad = len(gens)

    truncated = False
    while queue:
        if len(gens) >= max_dim:
            truncated = True
            break
        A = queue.popleft()
        A2 = gf2_mat_mul(A, A, d)
        try_insert(A2)
        if len(gens) >= max_dim:
            truncated = True
            break
        # Commutators with all existing basis elements
        snap_len = len(gens)
        for idx in range(snap_len):
            B = gens[idx]
            AB = gf2_mat_mul(A, B, d)
            BA = gf2_mat_mul(B, A, d)
            comm = [AB[r] ^ BA[r] for r in range(d)]
            try_insert(comm)
            if len(gens) >= max_dim:
                truncated = True
                break

    dim_g2 = len(gens)
    return {
        "dim_g2": dim_g2,
        "delta_2_vs_d": dim_g2 - d,
        "delta_2_vs_ad": dim_g2 - dim_ad,
        "is_restricted": (dim_g2 == dim_ad) and (not truncated),
        "truncated": truncated,
    }


def compute_derivation_dim(bracket: list, d: int) -> dict:
    """
    Compute exact dim Der(g) over GF(2) via online bitpacked Gaussian elimination.
    Unknowns: D_{k, m} indexed by (k * d + m), total nvars = d^2.
    For each 0 <= i < j < d and 0 <= k < d:
      D([e_i, e_j])_k + [D(e_i), e_j]_k + [e_i, D(e_j)]_k = 0.
    """
    # Precompute C_{a, b}^k access: for fixed (k, b), mask of a with C_{a,b}^k == 1
    # Note: in char 2, C_{a,b}^k == C_{b,a}^k.
    c_mask = [[0] * d for _ in range(d)]  # c_mask[k][b] has bit a set iff C_{a,b}^k == 1
    for a in range(d):
        for b in range(d):
            v = bracket[a][b]
            bit_a = 1 << a
            while v:
                lsb = v & -v
                k = lsb.bit_length() - 1
                c_mask[k][b] |= bit_a
                v ^= lsb

    pivots = {}
    for i in range(d):
        for j in range(i + 1, d):
            bij = bracket[i][j]
            for k in range(d):
                eq = 0
                # Term 1: D([e_i, e_j])_k = sum_{m in bij} D_{k, m}
                if bij:
                    eq ^= (bij << (k * d))
                # Term 2: [D(e_i), e_j]_k = sum_m D_{m, i} C_{m, j}^k
                cm_j = c_mask[k][j]
                while cm_j:
                    lsb = cm_j & -cm_j
                    m = lsb.bit_length() - 1
                    eq ^= (1 << (m * d + i))
                    cm_j ^= lsb
                # Term 3: [e_i, D(e_j)]_k = sum_m D_{m, j} C_{i, m}^k
                cm_i = c_mask[k][i]
                while cm_i:
                    lsb = cm_i & -cm_i
                    m = lsb.bit_length() - 1
                    eq ^= (1 << (m * d + j))
                    cm_i ^= lsb

                # Online reduction
                r = eq
                while r:
                    lsb = r & -r
                    if lsb in pivots:
                        r ^= pivots[lsb]
                    else:
                        pivots[lsb] = r
                        break

    nvars = d * d
    dim_der = nvars - len(pivots)
    return {
        "dim_der": dim_der,
        "outer_der_codim_vs_d": dim_der - d,
        "der_constraints_rank": len(pivots),
    }


def analyze_full_adjoint_spectrum_d15(bracket: list, ad_mats: list, d: int) -> dict:
    """
    Exact Gray-code full-space scan of all 2^d - 1 nonzero vectors (d <= 15).
    Computes:
    - Exact histogram of (rank(ad x), (ad x)^2 == 0)
    - Exact count of 2-nilpotent elements and Kostrikin sandwiches
    - Rare strata (size <= 256, especially |S| == 79):
      dim span(S), dim [S, S], commuting graph degree histogram,
      and exhaustive Jacobi triple-span rank distribution on S.
    """
    if d > 15:
        return {"skipped": True, "reason": f"d={d} exceeds exact 2^15 Gray-code cap"}

    total_nz = (1 << d) - 1
    cur_ad = [0] * d
    prev_gray = 0

    rank_hist = collections.Counter()
    sq_zero_by_rank = collections.Counter()
    strata_vecs = collections.defaultdict(list)
    STRATUM_CAP = 260

    for step in range(1, total_nz + 1):
        gray = step ^ (step >> 1)
        flip_bit = (gray ^ prev_gray).bit_length() - 1
        prev_gray = gray

        M_flip = ad_mats[flip_bit]
        for r in range(d):
            cur_ad[r] ^= M_flip[r]

        rk = gf2_rank(cur_ad)
        rank_hist[rk] += 1

        # Check (ad x)^2 == 0 quickly (early exit on first nonzero row)
        sq_zero = True
        for r in range(d):
            row_a = cur_ad[r]
            acc = 0
            while row_a:
                lsb = row_a & -row_a
                k = lsb.bit_length() - 1
                acc ^= cur_ad[k]
                row_a ^= lsb
            if acc != 0:
                sq_zero = False
                break
        if sq_zero:
            sq_zero_by_rank[rk] += 1

        if len(strata_vecs[rk]) <= STRATUM_CAP:
            strata_vecs[rk].append(gray)

    # Helper to compute [u, v] for arbitrary vectors u, v in GF(2)^d
    def vec_bracket(u: int, v: int) -> int:
        res = 0
        uu = u
        while uu:
            lsb_u = uu & -uu
            i = lsb_u.bit_length() - 1
            row_i = bracket[i]
            vv = v
            while vv:
                lsb_v = vv & -vv
                j = lsb_v.bit_length() - 1
                res ^= row_i[j]
                vv ^= lsb_v
            uu ^= lsb_u
        return res

    # Analyze rare strata (size <= 256)
    rare_strata_report = {}
    for rk in sorted(rank_hist.keys()):
        cnt = rank_hist[rk]
        if cnt <= 256:
            S = strata_vecs[rk]
            m = len(S)
            dim_span_S = gf2_rank(S)

            # Pairwise bracket matrix on S
            B = [[0] * m for _ in range(m)]
            comm_deg = [0] * m
            ss_vecs = []
            for a in range(m):
                for b in range(a + 1, m):
                    bv = vec_bracket(S[a], S[b])
                    B[a][b] = bv
                    B[b][a] = bv
                    if bv == 0:
                        comm_deg[a] += 1
                        comm_deg[b] += 1
                    else:
                        ss_vecs.append(bv)
            dim_SS = gf2_rank(ss_vecs)

            # Kostrikin strong sandwich check on S:
            # x in S is a strong sandwich iff (ad x)^2 = 0 and
            # ad(x) ad(e_j) ad(x) = 0 for all basis e_j.
            strong_sandwiches = 0
            weak_sandwiches = 0
            for x in S:
                # build ad(x)
                adx = [0] * d
                xx = x
                while xx:
                    lsb = xx & -xx
                    bi = lsb.bit_length() - 1
                    Mi = ad_mats[bi]
                    for r in range(d):
                        adx[r] ^= Mi[r]
                    xx ^= lsb
                adx2 = gf2_mat_mul(adx, adx, d)
                if any(adx2):
                    continue
                weak_sandwiches += 1
                is_strong = True
                for j in range(d):
                    prod = gf2_mat_mul(adx, gf2_mat_mul(ad_mats[j], adx, d), d)
                    if any(prod):
                        is_strong = False
                        break
                if is_strong:
                    strong_sandwiches += 1

            # Exhaustive 3-vector Jacobi/triple-span invariant for m <= 128
            triple_hist = None
            if m <= 128:
                # Precompute ad_S[a] acting on B[b][c]:
                # Wait: [S[a], B[b][c]] via vec_bracket(S[a], B[b][c])
                # Cache vec_bracket(S[a], w) for distinct w in ss_vecs!
                unique_w = list(set(ss_vecs))
                w_to_idx = {w: idx for idx, w in enumerate(unique_w)}
                # action[a][w_idx] = [S[a], unique_w[w_idx]]
                action = [
                    [vec_bracket(S[a], w) for w in unique_w]
                    for a in range(m)
                ]
                B_idx = [
                    [w_to_idx.get(B[a][b], -1) for b in range(m)]
                    for a in range(m)
                ]
                t_counts = collections.Counter()
                for a in range(m):
                    act_a = action[a]
                    for b in range(a + 1, m):
                        act_b = action[b]
                        ab_i = B_idx[a][b]
                        for c in range(b + 1, m):
                            bc_i = B_idx[b][c]
                            ca_i = B_idx[c][a]
                            t1 = act_a[bc_i] if bc_i >= 0 else 0
                            t2 = act_b[ca_i] if ca_i >= 0 else 0
                            t3 = action[c][ab_i] if ab_i >= 0 else 0
                            # By Jacobi, t1 ^ t2 ^ t3 == 0, so span dim is 0, 1, or 2
                            if t1 == 0 and t2 == 0:
                                t_counts[0] += 1
                            elif t1 == 0 or t2 == 0 or t1 == t2:
                                t_counts[1] += 1
                            else:
                                t_counts[2] += 1
                triple_hist = {str(k): v for k, v in sorted(t_counts.items())}

            deg_hist = collections.Counter(comm_deg)
            rare_strata_report[str(rk)] = {
                "size": cnt,
                "dim_span_S": dim_span_S,
                "dim_SS": dim_SS,
                "weak_sandwiches_in_S": weak_sandwiches,
                "strong_sandwiches_in_S": strong_sandwiches,
                "comm_graph_deg_hist": {str(k): v for k, v in sorted(deg_hist.items())},
                "jacobi_triple_span_hist": triple_hist,
            }

    return {
        "skipped": False,
        "total_nonzero_vecs": total_nz,
        "rank_histogram": {str(k): v for k, v in sorted(rank_hist.items())},
        "sq_zero_by_rank": {str(k): v for k, v in sorted(sq_zero_by_rank.items())},
        "total_sq_zero": sum(sq_zero_by_rank.values()),
        "rare_strata": rare_strata_report,
    }


# ---------------------------------------------------------------------------
# SELF-VERIFYING C2TNSR01 BINARY TENSOR DECODER
# ---------------------------------------------------------------------------

def decode_c2tnsr01_slice(raw: bytes, expected_d: int) -> dict:
    """
    Attempt exact decoding of a C2TNSR01 binary slice and validate char-2 Lie axioms.
    Devil's Advocate note: Never assume a single byte packing without checking
    magic + byte length + alternating + Jacobi axioms. If none of the canonical
    C2TNSR01 packings pass the axiom gate, return a structured failure with a
    48-byte hex dump so the exact layout can be pinned without guessing.
    """
    magic = raw[:8]
    if magic != b"C2TNSR01":
        return {
            "ok": False,
            "reason": "BAD_MAGIC",
            "magic_hex": magic.hex(),
            "byte_len": len(raw),
            "head_hex": raw[:48].hex(),
        }

    # Try common header sizes (12, 16, 20, 24, 32 bytes) and canonical bitpackings:
    # (A) Continuous bitstream of upper-triangular pairs (0 <= i < j < d), d bits each
    # (B) Byte-aligned per pair: ceil(d / 8) bytes per upper-triangular pair (i < j)
    # (C) Word-aligned (uint64 / uint32 / uint16) per pair (i < j)
    # (D) Full d x d table (byte-aligned or word-aligned)
    num_pairs = expected_d * (expected_d - 1) // 2
    bytes_per_vec = (expected_d + 7) // 8
    total_bits_upper = num_pairs * expected_d
    bytes_bitstream_upper = (total_bits_upper + 7) // 8
    bytes_aligned_upper = num_pairs * bytes_per_vec

    # Candidate header lengths inferred from remaining payload size
    cand_headers = []
    for hlen in (10, 12, 14, 16, 20, 24, 28, 32):
        rem = len(raw) - hlen
        if rem <= 0:
            continue
        if rem == bytes_aligned_upper:
            cand_headers.append((hlen, "upper_byte_aligned_le"))
            cand_headers.append((hlen, "upper_byte_aligned_be"))
        if rem == bytes_bitstream_upper:
            cand_headers.append((hlen, "upper_bitstream_lsb"))
            cand_headers.append((hlen, "upper_bitstream_msb"))
        if rem == num_pairs * 2 and expected_d <= 16:
            cand_headers.append((hlen, "upper_u16_le"))
        if rem == num_pairs * 4 and expected_d <= 32:
            cand_headers.append((hlen, "upper_u32_le"))
        if rem == num_pairs * 8 and expected_d <= 64:
            cand_headers.append((hlen, "upper_u64_le"))
        if rem == expected_d * expected_d * bytes_per_vec:
            cand_headers.append((hlen, "full_byte_aligned_le"))

    # Deduplicate candidates preserving order
    seen_c = set()
    ordered_cands = []
    for c in cand_headers:
        if c not in seen_c:
            seen_c.add(c)
            ordered_cands.append(c)

    for hlen, mode in ordered_cands:
        payload = raw[hlen:]
        bracket = [[0] * expected_d for _ in range(expected_d)]
        try:
            if mode in ("upper_byte_aligned_le", "upper_byte_aligned_be"):
                order = "little" if mode.endswith("_le") else "big"
                pos = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = int.from_bytes(payload[pos:pos + bytes_per_vec], order)
                        val &= (1 << expected_d) - 1
                        bracket[i][j] = val
                        bracket[j][i] = val
                        pos += bytes_per_vec
            elif mode == "upper_u16_le":
                pos = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = struct.unpack_from("<H", payload, pos)[0] & ((1 << expected_d) - 1)
                        bracket[i][j] = val
                        bracket[j][i] = val
                        pos += 2
            elif mode == "upper_u32_le":
                pos = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = struct.unpack_from("<I", payload, pos)[0] & ((1 << expected_d) - 1)
                        bracket[i][j] = val
                        bracket[j][i] = val
                        pos += 4
            elif mode == "upper_u64_le":
                pos = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = struct.unpack_from("<Q", payload, pos)[0] & ((1 << expected_d) - 1)
                        bracket[i][j] = val
                        bracket[j][i] = val
                        pos += 8
            elif mode == "upper_bitstream_lsb":
                bit_idx = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = 0
                        for k in range(expected_d):
                            if (payload[bit_idx >> 3] >> (bit_idx & 7)) & 1:
                                val |= (1 << k)
                            bit_idx += 1
                        bracket[i][j] = val
                        bracket[j][i] = val
            elif mode == "upper_bitstream_msb":
                bit_idx = 0
                for i in range(expected_d):
                    for j in range(i + 1, expected_d):
                        val = 0
                        for k in range(expected_d):
                            if (payload[bit_idx >> 3] >> (7 - (bit_idx & 7))) & 1:
                                val |= (1 << k)
                            bit_idx += 1
                        bracket[i][j] = val
                        bracket[j][i] = val
            elif mode == "full_byte_aligned_le":
                pos = 0
                for i in range(expected_d):
                    for j in range(expected_d):
                        val = int.from_bytes(payload[pos:pos + bytes_per_vec], "little")
                        bracket[i][j] = val & ((1 << expected_d) - 1)
                        pos += bytes_per_vec

            # Must be non-trivial (or explicitly verified) and satisfy Lie axioms
            axioms = verify_char2_lie_axioms(bracket, expected_d)
            if axioms["valid_lie_char2"]:
                return {
                    "ok": True,
                    "header_len": hlen,
                    "mode": mode,
                    "bracket": bracket,
                    "axioms": axioms,
                }
        except Exception:
            continue

    return {
        "ok": False,
        "reason": "NO_CANDIDATE_PASSED_LIE_AXIOMS",
        "byte_len": len(raw),
        "expected_d": expected_d,
        "tried_candidates": ordered_cands,
        "head_hex": raw[:48].hex(),
    }


def verify_intertwiner_on_brackets(g_mat: list, b_src: list, b_dst: list, d: int) -> dict:
    """
    Test g([e_i, e_j]_src) == [g(e_i), g(e_j)]_dst under all 4 conventions:
    (g, src->dst), (g^T, src->dst), (g, dst->src), (g^T, dst->src).
    """
    def test_one(M: list, A: list, B: list) -> int:
        # Precompute M(e_i) = column i of M
        M_cols = [0] * d
        for r in range(d):
            row = M[r]
            bit_r = 1 << r
            while row:
                lsb = row & -row
                c = lsb.bit_length() - 1
                M_cols[c] |= bit_r
                row ^= lsb

        def br_B(u: int, v: int) -> int:
            acc = 0
            uu = u
            while uu:
                lu = uu & -uu
                ii = lu.bit_length() - 1
                ri = B[ii]
                vv = v
                while vv:
                    lv = vv & -vv
                    jj = lv.bit_length() - 1
                    acc ^= ri[jj]
                    vv ^= lv
                uu ^= lu
            return acc

        mismatches = 0
        for i in range(d):
            for j in range(i + 1, d):
                lhs = gf2_mat_vec(M, A[i][j], d)
                rhs = br_B(M_cols[i], M_cols[j])
                if lhs != rhs:
                    mismatches += 1
        return mismatches

    gT = gf2_mat_transpose(g_mat, d)
    results = {
        "col_src_to_dst_mismatches": test_one(g_mat, b_src, b_dst),
        "row_src_to_dst_mismatches": test_one(gT, b_src, b_dst),
        "col_dst_to_src_mismatches": test_one(g_mat, b_dst, b_src),
        "row_dst_to_src_mismatches": test_one(gT, b_dst, b_src),
    }
    results["any_exact_intertwiner"] = any(v == 0 for v in results.values())
    return results


# ---------------------------------------------------------------------------
# SCHEMA-FLEXIBLE RECORD EXTRACTION HELPERS
# ---------------------------------------------------------------------------

def first_present(rec: dict, keys: tuple, default=None):
    for k in keys:
        if k in rec and rec[k] is not None:
            return rec[k]
    return default


def extract_records_list(obj) -> list:
    """Handle top-level list or dict wrapping records under common keys."""
    if isinstance(obj, list):
        return obj
    if isinstance(obj, dict):
        for k in ("records", "algebras", "entries", "items", "orbits", "catalog", "data"):
            if k in obj and isinstance(obj[k], list):
                return obj[k]
    raise ValueError(f"Unsupported top-level JSON container type: {type(obj).__name__}")


def parse_binary_matrix(raw_mat, d: int):
    """
    Parse a GF(2) matrix stored as list-of-lists-of-ints, list-of-bitstrings,
    or list-of-int-bitmasks into list[int] of length d.
    """
    if not isinstance(raw_mat, list) or len(raw_mat) != d:
        return None
    if all(isinstance(r, int) for r in raw_mat):
        return [int(r) & ((1 << d) - 1) for r in raw_mat]
    if all(isinstance(r, list) and len(r) == d for r in raw_mat):
        out = []
        for r in raw_mat:
            mask = 0
            for c, val in enumerate(r):
                if int(val) & 1:
                    mask |= (1 << c)
            out.append(mask)
        return out
    if all(isinstance(r, str) and len(r) == d for r in raw_mat):
        out = []
        for r in raw_mat:
            mask = 0
            for c, ch in enumerate(r):
                if ch == "1":
                    mask |= (1 << c)
            out.append(mask)
        return out
    return None


def recursive_find_matrices(obj, path="root"):
    """
    Recursively discover certificate entries containing GF(2) matrices
    without hardcoding a single JSON schema.
    """
    found = []
    if isinstance(obj, dict):
        for mk in ("g", "matrix", "intertwiner", "g_matrix", "g_rows", "transform", "P", "map"):
            if mk in obj and isinstance(obj[mk], list) and len(obj[mk]) >= 3:
                found.append((path, obj, mk))
                return found
        for k, v in obj.items():
            found.extend(recursive_find_matrices(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            found.extend(recursive_find_matrices(item, f"{path}[{idx}]"))
    return found


def resolve_tensor_slice(rec: dict, workspace: Path):
    """
    Locate binary slice bytes from dist/assets/tensors/stage_XX.bin using
    flexible key lookup. Returns (bytes_obj, meta_dict) or (None, reason_dict).
    """
    stage = first_present(rec, ("tensorStage", "tensor_stage", "stage", "binStage", "stageFile", "tensorFile", "tensor_file"))
    offset = first_present(rec, ("tensorOffset", "tensor_offset", "sliceOffset", "slice_offset", "byteOffset", "offset"))
    length = first_present(rec, ("tensorBytes", "tensor_bytes", "sliceBytes", "slice_bytes", "byteLength", "length", "sizeBytes"))

    # Also check nested tensor / slice sub-dict
    sub = first_present(rec, ("tensor", "tensorSlice", "tensor_slice", "binarySlice", "slice"))
    if isinstance(sub, dict):
        if stage is None:
            stage = first_present(sub, ("file", "path", "stage", "stageFile", "binFile"))
        if offset is None:
            offset = first_present(sub, ("offset", "byteOffset", "start"))
        if length is None:
            length = first_present(sub, ("length", "bytes", "byteLength", "size"))

    if stage is None or offset is None or length is None:
        return None, {"reason": "MISSING_SLICE_POINTER", "stage": stage, "offset": offset, "length": length}

    # Resolve path
    if isinstance(stage, int):
        bin_path = workspace / "dist" / "assets" / "tensors" / f"stage_{stage:02d}.bin"
    else:
        s = str(stage)
        if s.endswith(".bin"):
            p1 = workspace / s
            p2 = workspace / "dist" / s
            p3 = workspace / "dist" / "assets" / "tensors" / Path(s).name
            bin_path = p1 if p1.exists() else (p2 if p2.exists() else p3)
        else:
            bin_path = workspace / "dist" / "assets" / "tensors" / f"{s}.bin"

    if not bin_path.exists():
        return None, {"reason": "BIN_FILE_NOT_FOUND", "path": str(bin_path)}

    off_i = int(offset)
    len_i = int(length)
    with open(bin_path, "rb") as fh:
        fh.seek(off_i)
        raw = fh.read(len_i)

    if len(raw) != len_i:
        return None, {"reason": "SHORT_READ", "expected": len_i, "got": len(raw)}

    sha = hashlib.sha256(raw).hexdigest()
    expected_sha = first_present(rec, ("slice_sha256", "sliceSha256", "tensorSha256", "tensor_sha256"))
    sha_match = (expected_sha is None) or (str(expected_sha).lower() == sha.lower())
    return raw, {
        "bin_path": str(bin_path),
        "offset": off_i,
        "length": len_i,
        "sha256": sha,
        "sha256_match": sha_match,
    }


# ---------------------------------------------------------------------------
# MAIN THEOREM-MINING PIPELINE
# ---------------------------------------------------------------------------

def main() -> int:
    parser = argparse.ArgumentParser(
        description="Read-only Theorem Discovery Engine for Char-2 Lie Hunter v0.2.1"
    )
    parser.add_argument(
        "--workspace",
        default="/home/stevec/rust_projects/char2_lie_hunter",
        help="Path to char2_lie_hunter workspace",
    )
    parser.add_argument(
        "--out-dir",
        default="discoveries/theorem_miner_v021",
        help="Output directory (relative to workspace or absolute)",
    )
    parser.add_argument(
        "--resume",
        action="store_true",
        help="Resume from checkpoint_state.json in out-dir",
    )
    args = parser.parse_args()

    ws = Path(args.workspace).resolve()
    out_dir = Path(args.out_dir) if Path(args.out_dir).is_absolute() else (ws / args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    q_path = out_dir / "quarantine_rejects.jsonl"
    ckpt_path = out_dir / "checkpoint_state.json"

    # Graceful SIGINT flag so we flush checkpoint cleanly
    interrupted = {"flag": False}

    def handle_sigint(signum, frame):
        interrupted["flag"] = True

    signal.signal(signal.SIGINT, handle_sigint)

    ledger_path = ws / "discoveries" / "gl_global_canonical_orbit_ledger_2535.json"
    certs_path = ws / "discoveries" / "gl_unique_tensor_certificates_d10_d14_d15.json"
    catalog_path = ws / "dist" / "assets" / "catalog_payload.js"

    t0 = time.time()
    print(f"[INFO] Workspace: {ws}")
    print(f"[INFO] Output dir: {out_dir}")

    # Load checkpoint if resuming
    ckpt = {"completed_d15_keys": {}, "version": "v0.2.1"}
    if args.resume and ckpt_path.exists():
        ckpt = load_json_strict(ckpt_path)
        print(f"[INFO] Resumed checkpoint with {len(ckpt.get('completed_d15_keys', {}))} d=15 orbits.")

    # 1. Load & introspect sources
    ledger_raw = load_json_strict(ledger_path)
    ledger_recs = extract_records_list(ledger_raw)

    certs_raw = load_json_strict(certs_path) if certs_path.exists() else None
    catalog_raw = load_js_payload_json(catalog_path) if catalog_path.exists() else None
    catalog_recs = extract_records_list(catalog_raw) if catalog_raw is not None else []

    # Build catalog index by multiple candidate join keys
    cat_by_key = {}
    for idx, crec in enumerate(catalog_recs):
        if not isinstance(crec, dict):
            continue
        for jk in ("id", "recordId", "record_id", "name", "label", "slug", "slice_sha256", "sliceSha256"):
            val = crec.get(jk)
            if val is not None:
                cat_by_key.setdefault(f"{jk}:{val}", crec)

    def join_catalog(lrec: dict) -> dict:
        merged = dict(lrec)
        for jk in ("id", "recordId", "record_id", "name", "label", "slug", "slice_sha256", "sliceSha256"):
            val = lrec.get(jk)
            if val is not None and f"{jk}:{val}" in cat_by_key:
                crec = cat_by_key[f"{jk}:{val}"]
                for ck, cv in crec.items():
                    if ck not in merged or merged[ck] is None:
                        merged[ck] = cv
                break
        return merged

    # Filter strictly to PRIMARY_ORBIT_REP
    status_counts = collections.Counter()
    primary_orbits = []
    ledger_key_hist = collections.Counter()
    catalog_key_hist = collections.Counter()

    for crec in catalog_recs[:20]:
        if isinstance(crec, dict):
            for k in crec.keys():
                catalog_key_hist[k] += 1

    for idx, lrec in enumerate(ledger_recs):
        if not isinstance(lrec, dict):
            append_quarantine(q_path, {"stage": "ledger_load", "idx": idx, "reason": "NON_DICT"})
            continue
        if idx < 20:
            for k in lrec.keys():
                ledger_key_hist[k] += 1
        st = first_present(lrec, ("canonicalStatus", "canonical_status", "status"))
        status_counts[str(st)] += 1
        if st == "PRIMARY_ORBIT_REP":
            primary_orbits.append(join_catalog(lrec))

    print(f"[INFO] Ledger records: {len(ledger_recs)} | PRIMARY_ORBIT_REP: {len(primary_orbits)}")

    # -----------------------------------------------------------------------
    # THEOREM CANDIDATE C: GLOBAL EMPIRICAL LAWS ACROSS 1,916 CLEANED ORBITS
    # -----------------------------------------------------------------------
    dim_counts = collections.Counter()
    dim_mod2 = collections.Counter()
    dim_mod4 = collections.Counter()
    dim_mod8 = collections.Counter()
    perfect_count = 0
    centerless_count = 0
    simple_cand_count = 0
    delta2_hist = collections.Counter()
    killing_parity_violations = []
    killing_rank_hist = collections.Counter()
    engel_orbit_sizes = collections.Counter()
    octal_dna_counts = collections.Counter()
    frob_reg_collisions = collections.defaultdict(list)
    dim_to_delta2 = collections.defaultdict(collections.Counter)

    # Track d=15 twin targets for Theorem B
    d15_twin_hashes = {"2d3485e4176cb161", "edf2a59d8b71fd95"}
    d15_twins = collections.defaultdict(list)

    # Map slice_sha256 / name -> record for Theorem A tensor verification
    rec_by_name_or_sha = {}

    for rec in primary_orbits:
        try:
            d = first_present(rec, ("dim", "dimension", "d"))
            if d is None:
                append_quarantine(q_path, {"stage": "theorem_c", "reason": "MISSING_DIM", "keys": list(rec.keys())[:15]})
                continue
            d = int(d)
            dim_counts[d] += 1
            dim_mod2[d % 2] += 1
            dim_mod4[d % 4] += 1
            dim_mod8[d % 8] += 1

            eh = first_present(rec, ("engelHash", "engel_hash", "engel"))
            if eh is not None:
                engel_orbit_sizes[f"d{d}:{eh}"] += 1
                if d == 15 and str(eh) in d15_twin_hashes:
                    d15_twins[str(eh)].append(rec)

            name = str(first_present(rec, ("name", "label", "id", "recordId"), "UNNAMED"))
            sha = first_present(rec, ("slice_sha256", "sliceSha256", "tensorSha256"))
            rec_by_name_or_sha[name] = rec
            if sha:
                rec_by_name_or_sha[str(sha)] = rec

            # Structural metadata fields (flexible lookup)
            dim_z = first_present(rec, ("centerDim", "center_dim", "dimCenter", "dim_center", "zDim"))
            dim_derv = first_present(rec, ("derivedDim", "derived_dim", "dimDerived", "dim_derived", "commutatorDim"))
            dim_g2 = first_present(rec, ("twoClosureDim", "two_closure_dim", "dimG2", "dim_g2", "pEnvelopeDim", "closure2Dim"))
            delta2 = first_present(rec, ("twoClosureDefect", "two_closure_defect", "delta2", "delta_2"))
            k_rank = first_present(rec, ("killingRank", "killing_rank", "mod2KillingRank"))
            k_rad = first_present(rec, ("killingRadDim", "killing_rad_dim", "killingRadicalDim"))

            is_perf = (dim_derv is not None and int(dim_derv) == d)
            is_cless = (dim_z is not None and int(dim_z) == 0)
            if is_perf:
                perfect_count += 1
            if is_cless:
                centerless_count += 1
            if is_perf and is_cless:
                simple_cand_count += 1

            if delta2 is None and dim_g2 is not None:
                delta2 = int(dim_g2) - d
            if delta2 is not None:
                delta2_hist[int(delta2)] += 1
                dim_to_delta2[d][int(delta2)] += 1

            if k_rank is None and k_rad is not None:
                k_rank = d - int(k_rad)
            if k_rank is not None:
                kr = int(k_rank)
                killing_rank_hist[kr] += 1
                if is_perf and (kr % 2 != 0):
                    killing_parity_violations.append({"name": name, "dim": d, "killing_rank": kr})

            dna = first_present(rec, ("octalDna", "octal_dna", "dnaOctal", "dna"))
            if dna is not None:
                octal_dna_counts[str(dna)] += 1

            frob = first_present(rec, ("frobeniusSpectrum", "frobenius_spectrum", "weisfeiler17", "registers17", "frob17"))
            if frob is not None:
                frob_key = json.dumps(frob, sort_keys=True, ensure_ascii=True)
                frob_reg_collisions[f"d{d}:{frob_key}"].append(name)

        except Exception as exc:
            append_quarantine(q_path, {
                "stage": "theorem_c_loop",
                "error": str(exc),
                "trace": traceback.format_exc(limit=3),
            })

    # Top isospectral Engel families (multiple distinct GL orbits sharing (d, engelHash))
    isospectral_families = [
        {"key": k, "orbit_count": v}
        for k, v in engel_orbit_sizes.most_common(25)
        if v > 1
    ]

    # Special dimension families (2^n - 1, 2^n - 2, 2^n, primes)
    pow2_minus_1 = sum(v for d, v in dim_counts.items() if ((d + 1) & d) == 0)
    pow2_minus_2 = sum(v for d, v in dim_counts.items() if d >= 2 and ((d + 2) & (d + 1)) == 0)
    pow2_exact = sum(v for d, v in dim_counts.items() if (d & (d - 1)) == 0)

    theorem_c_report = {
        "primary_orbit_count": len(primary_orbits),
        "distinct_dimensions": len(dim_counts),
        "dim_min": min(dim_counts.keys()) if dim_counts else None,
        "dim_max": max(dim_counts.keys()) if dim_counts else None,
        "dim_mod2": dict(sorted(dim_mod2.items())),
        "dim_mod4": dict(sorted(dim_mod4.items())),
        "dim_mod8": dict(sorted(dim_mod8.items())),
        "special_dim_counts": {
            "2^n_exact": pow2_exact,
            "2^n_minus_1": pow2_minus_1,
            "2^n_minus_2": pow2_minus_2,
        },
        "top_15_dimensions": dim_counts.most_common(15),
        "perfect_count": perfect_count,
        "centerless_count": centerless_count,
        "perfect_and_centerless_count": simple_cand_count,
        "delta2_histogram": dict(sorted(delta2_hist.items())),
        "killing_rank_histogram_top20": killing_rank_hist.most_common(20),
        "perfect_killing_odd_rank_violations": killing_parity_violations,
        "isospectral_engel_families_top25": isospectral_families,
        "distinct_octal_dna": len(octal_dna_counts),
        "frob17_collision_groups": sum(1 for v in frob_reg_collisions.values() if len(v) > 1),
    }

    # -----------------------------------------------------------------------
    # THEOREM CANDIDATE A: AUDIT & FACTOR EXPLICIT GL(d, GF(2)) CERTIFICATES
    # -----------------------------------------------------------------------
    theorem_a_entries = []
    if certs_raw is not None:
        cert_items = recursive_find_matrices(certs_raw)
        print(f"[INFO] Discovered {len(cert_items)} matrix certificate entries for Theorem A.")
        for cpath, cobj, mat_key in cert_items:
            try:
                raw_mat = cobj[mat_key]
                d = len(raw_mat)
                mat = parse_binary_matrix(raw_mat, d)
                if mat is None:
                    append_quarantine(q_path, {"stage": "theorem_a", "path": cpath, "reason": "UNPARSEABLE_MATRIX"})
                    continue
                lup = gf2_lup_factor(mat, d)
                is_perm = gf2_is_permutation_matrix(mat, d)
                order_g = gf2_mat_order(mat, d, max_order=8192) if lup.get("invertible") else None

                src_name = first_present(cobj, ("source", "src", "from", "a", "alias", "left", "sourceName"))
                dst_name = first_present(cobj, ("target", "dst", "to", "b", "rep", "canonical", "right", "targetName"))

                entry = {
                    "cert_path": cpath,
                    "dim": d,
                    "src": src_name,
                    "dst": dst_name,
                    "is_pure_permutation": is_perm,
                    "order_in_GL": order_g,
                    "lup": lup,
                }
                theorem_a_entries.append(entry)
            except Exception as exc:
                append_quarantine(q_path, {
                    "stage": "theorem_a",
                    "path": cpath,
                    "error": str(exc),
                })

    # -----------------------------------------------------------------------
    # THEOREM CANDIDATE B: EXACT SEPARATION OF 19 ISOSPECTRAL TWINS AT d=15
    # -----------------------------------------------------------------------
    theorem_b_report = {}
    for ehash in sorted(d15_twin_hashes):
        recs = d15_twins.get(ehash, [])
        print(f"[INFO] Theorem B target d=15 engelHash={ehash}: {len(recs)} PRIMARY_ORBIT_REP records.")
        orbit_results = []
        for idx, rec in enumerate(recs):
            if interrupted["flag"]:
                print("[WARN] SIGINT received; saving checkpoint and exiting cleanly.")
                break
            name = str(first_present(rec, ("name", "label", "id", "recordId"), f"{ehash}_{idx}"))
            sha = str(first_present(rec, ("slice_sha256", "sliceSha256", "tensorSha256"), ""))
            ck_key = f"{ehash}:{name}:{sha}"

            if ck_key in ckpt["completed_d15_keys"]:
                orbit_results.append(ckpt["completed_d15_keys"][ck_key])
                continue

            raw_bytes, slice_meta = resolve_tensor_slice(rec, ws)
            if raw_bytes is None:
                res = {"name": name, "slice_sha256": sha, "decoded": False, "slice_meta": slice_meta}
                append_quarantine(q_path, {"stage": "theorem_b_slice", "name": name, "meta": slice_meta})
                orbit_results.append(res)
                continue

            dec = decode_c2tnsr01_slice(raw_bytes, 15)
            if not dec["ok"]:
                res = {"name": name, "slice_sha256": sha, "decoded": False, "decode_diag": dec, "slice_meta": slice_meta}
                append_quarantine(q_path, {"stage": "theorem_b_decode", "name": name, "diag": dec})
                orbit_results.append(res)
                continue

            bracket = dec["bracket"]
            ad_mats = bracket_to_ad_mats(bracket, 15)
            basic = compute_basic_invariants(bracket, ad_mats, 15)
            clos2 = compute_2_closure_dim(ad_mats, 15, max_dim=225)
            der = compute_derivation_dim(bracket, 15)
            spec = analyze_full_adjoint_spectrum_d15(bracket, ad_mats, 15)

            # Truthmode sanity assertion: dim Der(g) >= dim g_[2] >= dim ad(g)
            tower_ok = (der["dim_der"] >= clos2["dim_g2"] >= basic["dim_ad"])
            res = {
                "name": name,
                "slice_sha256": sha,
                "decoded": True,
                "decode_mode": f"hdr={dec['header_len']}:{dec['mode']}",
                "sha256_match": slice_meta["sha256_match"],
                "tower_inequality_verified": tower_ok,
                "basic": basic,
                "two_closure": clos2,
                "derivations": der,
                "adjoint_spectrum": spec,
            }
            ckpt["completed_d15_keys"][ck_key] = res
            atomic_write_ascii(
                ckpt_path,
                json.dumps(ckpt, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
                "checkpoint_state.json",
            )
            orbit_results.append(res)
            gc.collect()

        # Check how many distinct invariant fingerprints separate this Engel family
        fp_groups = collections.defaultdict(list)
        for r in orbit_results:
            if not r.get("decoded"):
                continue
            fp = json.dumps({
                "dim_g2": r["two_closure"]["dim_g2"],
                "dim_der": r["derivations"]["dim_der"],
                "killing_rank": r["basic"]["killing_rank"],
                "rank_hist": r["adjoint_spectrum"]["rank_histogram"],
                "sq_zero_by_rank": r["adjoint_spectrum"]["sq_zero_by_rank"],
                "rare_strata": r["adjoint_spectrum"]["rare_strata"],
            }, sort_keys=True, ensure_ascii=True)
            fp_groups[fp].append(r["name"])

        theorem_b_report[ehash] = {
            "orbit_count": len(recs),
            "decoded_count": sum(1 for r in orbit_results if r.get("decoded")),
            "distinct_invariant_fingerprints": len(fp_groups),
            "unresolved_collisions": [names for names in fp_groups.values() if len(names) > 1],
            "orbits": orbit_results,
        }

    # -----------------------------------------------------------------------
    # EMIT ATOMIC ASCII ARTIFACTS (JSON + CONCISE MARKDOWN SUMMARY)
    # -----------------------------------------------------------------------
    full_report = {
        "meta": {
            "version": "theorem_miner_v021",
            "elapsed_sec": round(time.time() - t0, 3),
            "status_counts": dict(status_counts),
            "ledger_sample_keys": sorted(ledger_key_hist.keys()),
            "catalog_sample_keys": sorted(catalog_key_hist.keys()),
        },
        "theorem_a_certificates": {
            "count": len(theorem_a_entries),
            "all_invertible": all(e["lup"].get("invertible") for e in theorem_a_entries),
            "all_lup_verified": all(e["lup"].get("verified_PA_eq_LU") for e in theorem_a_entries),
            "entries": theorem_a_entries,
        },
        "theorem_b_d15_twins": theorem_b_report,
        "theorem_c_global_laws": theorem_c_report,
    }

    report_json_path = out_dir / "theorem_mining_report_v021.json"
    atomic_write_ascii(
        report_json_path,
        json.dumps(full_report, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
        "theorem_mining_report_v021.json",
    )

    # Human-readable ASCII Markdown summary
    md_lines = [
        "# CHAR-2 LIE HUNTER v0.2.1 -- THEOREM MINING SUMMARY",
        "",
        f"- Elapsed: {full_report['meta']['elapsed_sec']} s",
        f"- PRIMARY_ORBIT_REP: {theorem_c_report['primary_orbit_count']} across {theorem_c_report['distinct_dimensions']} dimensions",
        f"- Dim mod 2: {theorem_c_report['dim_mod2']} | Dim mod 4: {theorem_c_report['dim_mod4']}",
        f"- Special dims: {theorem_c_report['special_dim_counts']}",
        f"- Perfect: {theorem_c_report['perfect_count']} | Centerless: {theorem_c_report['centerless_count']} | Both: {theorem_c_report['perfect_and_centerless_count']}",
        f"- Perfect + Odd Mod-2 Killing Rank Violations: {len(killing_parity_violations)} (Expected: 0 by Tr(A^2)=Tr(A) theorem)",
        f"- Theorem A Certificates Audited: {len(theorem_a_entries)} (all_invertible={full_report['theorem_a_certificates']['all_invertible']}, all_lup_verified={full_report['theorem_a_certificates']['all_lup_verified']})",
        "",
        "## Theorem B: d=15 Isospectral Engel Twins Separation",
    ]
    for ehash, data in theorem_b_report.items():
        md_lines.append(
            f"- `{ehash}`: {data['orbit_count']} orbits, {data['decoded_count']} decoded, "
            f"{data['distinct_invariant_fingerprints']} distinct invariant fingerprints, "
            f"collisions={len(data['unresolved_collisions'])}"
        )
        for orb in data["orbits"]:
            if orb.get("decoded"):
                b = orb["basic"]
                c2 = orb["two_closure"]
                dr = orb["derivations"]
                sp = orb["adjoint_spectrum"]
                md_lines.append(
                    f"  - {orb['name']}: dim_g2={c2['dim_g2']} (d2={c2['delta_2_vs_d']}), "
                    f"dim_Der={dr['dim_der']}, K_rank={b['killing_rank']}, "
                    f"sq_zero={sp['total_sq_zero']}, rare_strata={list(sp['rare_strata'].keys())}"
                )
            else:
                md_lines.append(f"  - {orb['name']}: NOT_DECODED (see quarantine_rejects.jsonl)")

    md_lines.append("")
    md_lines.append("## Theorem C: Top Isospectral Engel Families (orbit_count > 1)")
    for fam in isospectral_families[:15]:
        md_lines.append(f"- {fam['key']}: {fam['orbit_count']} orbits")

    summary_md_path = out_dir / "theorem_mining_summary_v021.md"
    atomic_write_ascii(summary_md_path, "\n".join(md_lines) + "\n", "theorem_mining_summary_v021.md")

    print(f"[DONE] Wrote {report_json_path}")
    print(f"[DONE] Wrote {summary_md_path}")
    if q_path.exists():
        q_lines = sum(1 for _ in open(q_path, "rb"))
        print(f"[WARN] Quarantine log has {q_lines} entries: {q_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
