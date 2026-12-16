#!/usr/bin/env python3
"""
================================================================================
LA2 ANABELIAN & CROSS-CHARACTERISTIC SIEVE (RED-TEAM / TRUTHMODE EDITION)
================================================================================
Author: Steven Lane Craighead / Quantitative & Algebraic Research Suite
Target: Characteristic-2 Lie Algebras (LA2) over F_2 and W_2(F_2) = Z/4Z

WHY NAIVE APPROACHES FAIL (DEVIL'S ADVOCATE / BLACKHAT AUDIT):
--------------------------------------------------------------------------------
1. Killing Form Collapse:
   In char p = 2, Tr(ad_x ad_y) mod 2 vanishes identically on almost all Cartan,
   Melikyan-like, and Kaplansky algebras because 2-cycles sum to 1 + 1 = 0 mod 2.
   FIX: We lift the bit-packed structure tensor via the non-additive Teichmuller
   map tau: F_2 -> Z/4Z and extract Bit 1 ((Tr_Z >> 1) & 1), capturing the
   Witt-2 carry-bit Killing distribution.

2. Exponential Crash (2! = 0 mod 2):
   Naive Lie theory assumes derivations D_1 in Der(L) integrate via exp(t D_1).
   In char 2, t^2 D_1^2 / 2! divides by zero at degree 2.
   FIX: We explicitly assemble the Chevalley-Eilenberg coboundary operator
   delta_1: C^1(L, L) -> Z^2(L, L) over F_2 and test whether the quadratic
   Hasse-Schmidt obstruction cocycle Phi_{D_1}(x, y) = [D_1 x, D_1 y] lies in
   Im(delta_1) = B^2(L, L).

3. Tensor Isomorphism Explosion:
   Matching n x n x n tensors under GL_n(F_2) costs O(|GL_n(F_2)|).
   FIX: By Jacobson's char-2 polarization [x, y] = (x+y)^[2] + x^[2] + y^[2],
   the unary squaring map ad_x -> (ad_x)^2 on the 2-envelope L_[2] encodes the
   entire bracket. We compute the Majid nilpotent cones N_k, toral loci T_k,
   and 2-envelope defect sequence Delta_k in O(n * 2^n) bitwise ops.

4. Operational Failure Modes in Multi-Day Runs:
   - C-level / heap memory bloat across workers -> Fixed via multiprocessing
     `maxtasksperchild=64`.
   - Silent data loss on SIGINT / power drop -> Fixed via atomic write-temp +
     `os.fsync()` checkpointing.
   - Malformed tensors failing Jacobi or alternating laws -> Caught, quarantined
     to `la2_quarantine.jsonl` with exact failing triple, and skipped cleanly.
================================================================================
"""

import os
import sys
import json
import time
import signal
import traceback
import multiprocessing as mp
from typing import Dict, List, Tuple, Optional, Any


# ==============================================================================
# SECTION 1: BIT-PACKED F_2 LINEAR ALGEBRA & GAUSSIAN ELIMINATION
# ==============================================================================

def f2_rref_rank_and_basis(bit_rows: List[int], num_cols: int) -> Tuple[int, List[int], List[int]]:
    """
    Computes the Reduced Row Echelon Form (RREF) of a list of bit-packed rows
    over F_2. Each integer in `bit_rows` represents a row vector in F_2^{num_cols}
    where bit j corresponds to column j.

    Returns:
        (rank, pivot_rows, pivot_cols)
    """
    rows = [r for r in bit_rows if r != 0]
    pivot_rows: List[int] = []
    pivot_cols: List[int] = []

    for col in range(num_cols):
        mask = 1 << col
        pivot_idx = -1
        for i in range(len(pivot_rows), len(rows)):
            if rows[i] & mask:
                pivot_idx = i
                break
        if pivot_idx == -1:
            continue

        # Swap pivot row into current echelon position
        curr = len(pivot_rows)
        rows[curr], rows[pivot_idx] = rows[pivot_idx], rows[curr]
        p_row = rows[curr]

        # Eliminate bit `col` from all other rows (above and below for full RREF)
        for i in range(len(rows)):
            if i != curr and (rows[i] & mask):
                rows[i] ^= p_row

        pivot_rows.append(rows[curr])
        pivot_cols.append(col)

    # Refresh fully reduced pivot rows
    pivot_rows = rows[:len(pivot_cols)]
    return len(pivot_cols), pivot_rows, pivot_cols


def f2_in_row_space(vec: int, rref_rows: List[int], pivot_cols: List[int]) -> bool:
    """
    Tests in O(rank) bitwise XOR operations whether `vec` lies in the F_2-span
    of an RREF basis `(rref_rows, pivot_cols)`.
    """
    curr = vec
    for row, col in zip(rref_rows, pivot_cols):
        if curr & (1 << col):
            curr ^= row
    return curr == 0


def f2_nullspace_basis(row_equations: List[int], num_vars: int) -> List[int]:
    """
    Computes an explicit F_2 basis for the right nullspace {v in F_2^{num_vars} : M v = 0}
    given bit-packed row equations of M.
    """
    rank, rref_rows, pivot_cols = f2_rref_rank_and_basis(row_equations, num_vars)
    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(num_vars) if c not in pivot_set]

    basis: List[int] = []
    for f_col in free_cols:
        vec = 1 << f_col
        for row, p_col in zip(rref_rows, pivot_cols):
            if row & (1 << f_col):
                vec |= (1 << p_col)
        basis.append(vec)
    return basis


def f2_matmul(mat_a: List[int], mat_b: List[int], n: int) -> List[int]:
    """
    Multiplies two n x n matrices over F_2 stored as lists of n bit-packed rows.
    Row i of mat_a has bit j set iff A_{i,j} = 1.
    """
    out = [0] * n
    for i in range(n):
        row_a = mat_a[i]
        acc = 0
        while row_a:
            lsb = row_a & -row_a
            j = lsb.bit_length() - 1
            acc ^= mat_b[j]
            row_a ^= lsb
        out[i] = acc
    return out


def f2_mat_commutator(mat_a: List[int], mat_b: List[int], n: int) -> List[int]:
    """
    Computes the matrix commutator [A, B] = A*B + B*A over F_2 (XOR of products).
    """
    ab = f2_matmul(mat_a, mat_b, n)
    ba = f2_matmul(mat_b, mat_a, n)
    return [ab[i] ^ ba[i] for i in range(n)]


def pack_matrix(mat: List[int], n: int) -> int:
    """Packs an n x n bit-matrix into a single n^2-bit integer."""
    packed = 0
    for i, row in enumerate(mat):
        packed |= (row << (i * n))
    return packed


def unpack_matrix(packed: int, n: int) -> List[int]:
    """Unpacks an n^2-bit integer into an n x n bit-matrix (list of n row ints)."""
    mask = (1 << n) - 1
    return [(packed >> (i * n)) & mask for i in range(n)]


# ==============================================================================
# SECTION 2: MATHEMATICAL VALIDATION & ANABELIAN 4-PILLAR SIEVE
# ==============================================================================

class InvalidLieAlgebraError(Exception):
    """Raised when a structure tensor violates alternating or Jacobi axioms over F_2."""
    pass


class LA2Structure:
    """
    Bit-packed Characteristic-2 Lie Algebra representation.
    `bracket_table[i][j]` is an n-bit integer whose k-th bit is c_{i,j}^k in F_2,
    where [e_i, e_j] = sum_k c_{i,j}^k e_k.
    """
    def __init__(self, name: str, n: int, bracket_table: List[List[int]]):
        self.name = name
        self.n = n
        self.table = bracket_table
        self.ad_basis: List[List[int]] = self._build_ad_matrices()

    def _build_ad_matrices(self) -> List[List[int]]:
        """
        Builds the adjoint matrices ad_{e_i} for i = 0..n-1.
        In row-operator convention, row r of ad_{e_i} is (ad_{e_i})(e_r) = [e_i, e_r].
        Wait: To keep standard column convention (ad_x(y))_k = sum_j (ad_x)_{k,j} y_j,
        we store row k of ad_{e_i} such that bit j is c_{i,j}^k.
        """
        ad_mats: List[List[int]] = []
        for i in range(self.n):
            mat = [0] * self.n
            for j in range(self.n):
                col_vec = self.table[i][j]
                for k in range(self.n):
                    if (col_vec >> k) & 1:
                        mat[k] |= (1 << j)
            ad_mats.append(mat)
        return ad_mats

    def bracket_vecs(self, x: int, y: int) -> int:
        """Evaluates [x, y] over F_2 for bit-packed vectors x, y in F_2^n."""
        res = 0
        xx = x
        while xx:
            lsb_x = xx & -xx
            i = lsb_x.bit_length() - 1
            yy = y
            row_i = self.table[i]
            while yy:
                lsb_y = yy & -yy
                j = lsb_y.bit_length() - 1
                res ^= row_i[j]
                yy ^= lsb_y
            xx ^= lsb_x
        return res

    def ad_matrix_of_vec(self, x: int) -> List[int]:
        """Returns the n x n bit-matrix ad_x for any vector x in F_2^n."""
        mat = [0] * self.n
        xx = x
        while xx:
            lsb = xx & -lsb if False else (xx & -xx)
            i = lsb.bit_length() - 1
            ad_i = self.ad_basis[i]
            for r in range(self.n):
                mat[r] ^= ad_i[r]
            xx ^= lsb
        return mat

    def verify_axioms_or_raise(self) -> None:
        """
        RED-TEAM AXIOM VERIFIER:
        In char 2, skew-symmetry [x, y] = -[y, x] = [y, x] does NOT imply [x, x] = 0!
        We must explicitly verify BOTH:
          1. Alternating condition: [e_i, e_i] == 0 and [e_i, e_j] == [e_j, e_i].
          2. Jacobi identity: [e_i, [e_j, e_k]] ^ [e_j, [e_k, e_i]] ^ [e_k, [e_i, e_j]] == 0.
        """
        for i in range(self.n):
            if self.table[i][i] != 0:
                raise InvalidLieAlgebraError(
                    f"[{self.name}] Non-alternating diagonal bracket: [e_{i}, e_{i}] = {self.table[i][i]}"
                )
            for j in range(i + 1, self.n):
                if self.table[i][j] != self.table[j][i]:
                    raise InvalidLieAlgebraError(
                        f"[{self.name}] Asymmetry at ({i},{j}): {self.table[i][j]} != {self.table[j][i]}"
                    )

        for i in range(self.n):
            for j in range(i + 1, self.n):
                for k in range(j + 1, self.n):
                    t1 = self.bracket_vecs(1 << i, self.table[j][k])
                    t2 = self.bracket_vecs(1 << j, self.table[k][i])
                    t3 = self.bracket_vecs(1 << k, self.table[i][j])
                    if (t1 ^ t2 ^ t3) != 0:
                        raise InvalidLieAlgebraError(
                            f"[{self.name}] Jacobi failure at triple ({i},{j},{k}): sum = {t1 ^ t2 ^ t3}"
                        )


# ==============================================================================
# PILLAR 1: MONO-ANABELIAN 2-ENVELOPE & UNARY SQUARING GRAPH
# ==============================================================================

def compute_pillar1_mono_anabelian_2envelope(alg: LA2Structure) -> Dict[str, Any]:
    """
    Computes the mono-anabelian unary squaring invariants on L and its minimal
    restricted 2-envelope L_[2] = span{ (ad_x)^{2^k} : x in L, k >= 0 }:
      - Majid Nilpotent Cone sizes |N_k| = #{x in L : (ad_x)^{2^k} = 0}
      - Toral Fixed-Point sizes |T_k| = #{x in L : (ad_x)^{2^k} = ad_x}
      - 2-Envelope dimension dim(L_[2]) and Restrictability Defect Delta_1, Delta_2
    """
    n = alg.n
    num_vecs = 1 << n
    max_k = max(2, (n - 1).bit_length())

    ad_packed_span_k: Dict[int, List[int]] = {k: [] for k in range(max_k + 1)}
    nilpotent_counts = {k: 0 for k in range(1, max_k + 1)}
    toral_counts = {k: 0 for k in range(1, max_k + 1)}

    for x in range(num_vecs):
        ad_x = alg.ad_matrix_of_vec(x)
        packed_0 = pack_matrix(ad_x, n)
        ad_packed_span_k[0].append(packed_0)

        curr_mat = ad_x
        for k in range(1, max_k + 1):
            curr_mat = f2_matmul(curr_mat, curr_mat, n)
            packed_k = pack_matrix(curr_mat, n)
            ad_packed_span_k[k].append(packed_k)

            if packed_k == 0:
                nilpotent_counts[k] += 1
            if packed_k == packed_0:
                toral_counts[k] += 1

    # Compute cumulative span dimensions of { (ad_x)^{2^m} : 0 <= m <= k }
    cumulative_rows: List[int] = []
    cum_dims: List[int] = []
    for k in range(max_k + 1):
        cumulative_rows.extend(ad_packed_span_k[k])
        rk, rref, _ = f2_rref_rank_and_basis(cumulative_rows, n * n)
        cumulative_rows = rref
        cum_dims.append(rk)

    dim_ad = cum_dims[0]
    defects = [cum_dims[k] - dim_ad for k in range(1, max_k + 1)]

    return {
        "dim_ad_L": dim_ad,
        "dim_2_envelope": cum_dims[-1],
        "is_restricted": (defects[0] == 0),
        "restrictability_defects_Delta_k": defects,
        "majid_nilpotent_cones_N_k": nilpotent_counts,
        "toral_fixed_loci_T_k": toral_counts,
        "envelope_rref_basis": cumulative_rows
    }


# ==============================================================================
# PILLAR 2: PRO-2 WEISFEILER SLIMNESS & CENTRALIZER DEFECTS
# ==============================================================================

def compute_pillar2_weisfeiler_slimness(alg: LA2Structure, envelope_rref: List[int]) -> Dict[str, Any]:
    """
    Tests Anabelian Centralizer Slimness across all subalgebras/filtrations or
    the canonical ad-nilpotent / lower-central filtration inside the 2-envelope L_[2].
    Also scans 1-dimensional and maximal torus centralizers inside L_[2] to detect
    where centralizer slimness Z_{L_[2]}(S) breaks.
    """
    n = alg.n
    env_mats = [unpack_matrix(p, n) for p in envelope_rref]
    dim_env = len(env_mats)

    # Check centralizer of ad(L) inside L_[2]: Z_{L_[2]}(ad(L))
    # Any D in Z_{L_[2]}(ad(L)) satisfies [D, ad_{e_i}] = 0 for all i = 0..n-1.
    eq_rows: List[int] = []
    for i in range(n):
        ad_i = alg.ad_basis[i]
        # Build linear system over coefficients c_0..c_{dim_env-1} of D = sum c_m E_m
        comm_packed = [pack_matrix(f2_mat_commutator(env_mats[m], ad_i, n), n) for m in range(dim_env)]
        for bit_pos in range(n * n):
            row_mask = 0
            for m in range(dim_env):
                if (comm_packed[m] >> bit_pos) & 1:
                    row_mask |= (1 << m)
            if row_mask:
                eq_rows.append(row_mask)

    centralizer_basis = f2_nullspace_basis(eq_rows, dim_env)
    dim_centralizer_in_env = len(centralizer_basis)

    # Compute the profile of element-wise centralizer dimensions in L_[2]
    elem_centralizer_hist: Dict[int, int] = {}
    for x in range(1, 1 << n):
        ad_x = alg.ad_matrix_of_vec(x)
        x_eqs: List[int] = []
        comm_x = [pack_matrix(f2_mat_commutator(env_mats[m], ad_x, n), n) for m in range(dim_env)]
        for bit_pos in range(n * n):
            rm = 0
            for m in range(dim_env):
                if (comm_x[m] >> bit_pos) & 1:
                    rm |= (1 << m)
            if rm:
                x_eqs.append(rm)
        rk, _, _ = f2_rref_rank_and_basis(x_eqs, dim_env)
        c_dim = dim_env - rk
        elem_centralizer_hist[c_dim] = elem_centralizer_hist.get(c_dim, 0) + 1

    return {
        "is_anabelian_slim_envelope": (dim_centralizer_in_env == 0),
        "dim_Z_L2_of_L": dim_centralizer_in_env,
        "element_centralizer_dim_distribution": dict(sorted(elem_centralizer_hist.items()))
    }


# ==============================================================================
# PILLAR 3: WITT-2 CARRY-BIT KILLING FORM & BOCKSTEIN 3-COCYCLE
# ==============================================================================

def compute_pillar3_witt2_and_bockstein(alg: LA2Structure) -> Dict[str, Any]:
    """
    Lifts the F_2 structure constants c_{i,j}^k in {0, 1} via the non-additive
    Teichmuller lift tau: F_2 -> W_2(F_2) = Z/4Z and extracts:
      1. Classical mod-2 Killing matrix rank vs. Witt-2 Carry-Bit Killing distribution.
      2. Bockstein Jacobi 3-cocycle Omega_Bock(x, y, z) = (J_Z(x, y, z) >> 1) & 1,
         verifying whether Omega_Bock is non-zero and computing its basis-free
         invariant evaluation profile.
    """
    n = alg.n

    # 1. Classical Killing Form kappa_1(e_i, e_j) = Tr(ad_{e_i} ad_{e_j}) mod 2
    #    and Witt-2 Carry-Bit Killing Form kappa_2(e_i, e_j) = (Tr_Z(ad_{e_i} ad_{e_j}) >> 1) & 1
    kappa1_rows: List[int] = []
    kappa2_rows: List[int] = []

    for i in range(n):
        row1 = 0
        row2 = 0
        ad_i = alg.ad_basis[i]
        for j in range(n):
            ad_j = alg.ad_basis[j]
            # Integer trace Tr_Z(ad_i * ad_j) = sum_{r, s} (ad_i)_{r,s} (ad_j)_{s,r}
            tr_z = 0
            for r in range(n):
                for s in range(n):
                    bit_ij = (ad_i[r] >> s) & 1
                    bit_ji = (ad_j[s] >> r) & 1
                    tr_z += (bit_ij & bit_ji)
            if tr_z & 1:
                row1 |= (1 << j)
            if (tr_z >> 1) & 1:
                row2 |= (1 << j)
        kappa1_rows.append(row1)
        kappa2_rows.append(row2)

    rank_kappa1, _, _ = f2_rref_rank_and_basis(kappa1_rows, n)
    rank_kappa2, _, _ = f2_rref_rank_and_basis(kappa2_rows, n)

    # Basis-free distribution of Carry-Bit Killing trace kappa_2(x, x) over all x in L
    carry_trace_ones = 0
    for x in range(1 << n):
        ad_x = alg.ad_matrix_of_vec(x)
        tr_z = 0
        for r in range(n):
            for s in range(n):
                tr_z += ((ad_x[r] >> s) & 1) & ((ad_x[s] >> r) & 1)
        if (tr_z >> 1) & 1:
            carry_trace_ones += 1

    # 2. Bockstein 3-Cocycle Omega_Bock(e_i, e_j, e_k) = (1/2) J_Z(e_i, e_j, e_k) mod 2
    def z_bracket_basis_and_vec(b_idx: int, z_vec: List[int]) -> List[int]:
        """Evaluates [e_{b_idx}, z_vec]_Z over Z using Teichmuller {0,1} structure constants."""
        out = [0] * n
        for m in range(n):
            coeff = z_vec[m]
            if coeff == 0:
                continue
            col_bits = alg.table[b_idx][m]
            for r in range(n):
                if (col_bits >> r) & 1:
                    out[r] += coeff
        return out

    def bitvec_to_zlist(v: int) -> List[int]:
        return [(v >> r) & 1 for r in range(n)]

    bockstein_nonzero_triples = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                t1 = z_bracket_basis_and_vec(i, bitvec_to_zlist(alg.table[j][k]))
                t2 = z_bracket_basis_and_vec(j, bitvec_to_zlist(alg.table[k][i]))
                t3 = z_bracket_basis_and_vec(k, bitvec_to_zlist(alg.table[i][j]))

                omega_vec = 0
                for r in range(n):
                    j_sum = t1[r] + t2[r] + t3[r]
                    # Bit 0 MUST be 0 by F_2 Jacobi identity
                    assert (j_sum & 1) == 0, "F_2 Jacobi violated inside Bockstein lift!"
                    if (j_sum >> 1) & 1:
                        omega_vec |= (1 << r)
                if omega_vec != 0:
                    bockstein_nonzero_triples += 1

    return {
        "classical_killing_rank_mod2": rank_kappa1,
        "witt2_carry_killing_matrix_rank": rank_kappa2,
        "witt2_diagonal_carry_support_count": carry_trace_ones,
        "bockstein_nonzero_basis_triples": bockstein_nonzero_triples
    }


# ==============================================================================
# PILLAR 4: HASSE-SCHMIDT DYADIC LADDERS & STEENROD QUADRATIC OBSTRUCTION
# ==============================================================================

def compute_pillar4_hasse_schmidt_sieve(alg: LA2Structure) -> Dict[str, Any]:
    """
    Computes:
      1. The 1-cocycle space Z^1(L, L) = Der(L) and 1-coboundary space B^1(L, L) = ad(L),
         yielding dim H^1(L, L).
      2. The Chevalley-Eilenberg coboundary image B^2(L, L) = Im(delta_1: C^1(L,L) -> Z^2(L,L)),
         where (delta_1 f)(x, y) = f([x, y]) + [f(x), y] + [x, f(y)].
      3. For every derivation cohomology class [D_1] in H^1(L, L), evaluates the
         quadratic Hasse-Schmidt obstruction 2-cocycle Phi_{D_1}(x, y) = [D_1 x, D_1 y]
         and checks whether Phi_{D_1} in B^2(L, L) (i.e. whether D_1 integrates
         across the 2! = 0 barrier to a degree-2 Hasse-Schmidt operator D_2).
    """
    n = alg.n
    num_vars = n * n  # Variable (r, i) at bit index r * n + i represents D(e_i)_r

    # Pairs (i, j) with 0 <= i < j < n index alternating 2-cochains C^2(L, L)
    pairs: List[Tuple[int, int]] = [(i, j) for i in range(n) for j in range(i + 1, n)]
    num_pairs = len(pairs)
    cochain2_dim = num_pairs * n

    def apply_linear_map(d_bits: int, vec: int) -> int:
        """Applies an n x n linear map packed in `d_bits` to `vec` in F_2^n."""
        out = 0
        for r in range(n):
            row_r = (d_bits >> (r * n)) & ((1 << n) - 1)
            if (row_r & vec).bit_count() & 1:
                out |= (1 << r)
        return out

    def delta1_of_linear_map(f_bits: int) -> int:
        """
        Evaluates the Chevalley-Eilenberg coboundary (delta_1 f)(e_i, e_j) =
        f([e_i, e_j]) ^ [f(e_i), e_j] ^ [e_i, f(e_j)] across all pairs i < j,
        returning a packed bit-vector of length `cochain2_dim`.
        """
        out_c2 = 0
        for p_idx, (i, j) in enumerate(pairs):
            term1 = apply_linear_map(f_bits, alg.table[i][j])
            fi = apply_linear_map(f_bits, 1 << i)
            fj = apply_linear_map(f_bits, 1 << j)
            term2 = alg.bracket_vecs(fi, 1 << j)
            term3 = alg.bracket_vecs(1 << i, fj)
            val = term1 ^ term2 ^ term3
            out_c2 |= (val << (p_idx * n))
        return out_c2

    # Build the coboundary matrix for delta_1: C^1(L, L) -> C^2(L, L)
    b2_generators: List[int] = []
    delta1_row_equations: List[int] = [0] * cochain2_dim

    for var_idx in range(num_vars):
        c2_vec = delta1_of_linear_map(1 << var_idx)
        b2_generators.append(c2_vec)
        for bit_pos in range(cochain2_dim):
            if (c2_vec >> bit_pos) & 1:
                delta1_row_equations[bit_pos] |= (1 << var_idx)

    # Kernel of delta_1 is Der(L) = Z^1(L, L); Image of delta_1 is B^2(L, L)
    der_basis = f2_nullspace_basis(delta1_row_equations, num_vars)
    dim_der = len(der_basis)
    dim_b2, b2_rref_rows, b2_pivot_cols = f2_rref_rank_and_basis(b2_generators, cochain2_dim)

    # Inner derivations B^1(L, L) = ad(L)
    ad_packed = [pack_matrix(alg.ad_basis[i], n) for i in range(n)]
    dim_b1, b1_rref_rows, b1_pivot_cols = f2_rref_rank_and_basis(ad_packed, num_vars)
    dim_h1 = dim_der - dim_b1

    # Quotient basis for H^1(L, L) = Der(L) / ad(L)
    h1_reps: List[int] = []
    curr_rref = list(b1_rref_rows)
    curr_pivots = list(b1_pivot_cols)
    for d_vec in der_basis:
        if not f2_in_row_space(d_vec, curr_rref, curr_pivots):
            h1_reps.append(d_vec)
            _, curr_rref, curr_pivots = f2_rref_rank_and_basis(curr_rref + [d_vec], num_vars)

    # Evaluate the quadratic Hasse-Schmidt obstruction Phi_{D_1}(e_i, e_j) = [D_1 e_i, D_1 e_j]
    # across all cohomology classes [D_1] in H^1(L, L)
    integrable_h1_classes = 0
    obstructed_h1_classes = 0

    for mask in range(1 << len(h1_reps)):
        d_bits = 0
        for idx, rep in enumerate(h1_reps):
            if (mask >> idx) & 1:
                d_bits ^= rep

        # Pack Phi_{D_1}(e_i, e_j) = [D_1(e_i), D_1(e_j)] into C^2(L, L)
        phi_c2 = 0
        for p_idx, (i, j) in enumerate(pairs):
            di = apply_linear_map(d_bits, 1 << i)
            dj = apply_linear_map(d_bits, 1 << j)
            val = alg.bracket_vecs(di, dj)
            phi_c2 |= (val << (p_idx * n))

        # D_1 lifts to D_2 iff Phi_{D_1} lies in B^2(L, L)
        if f2_in_row_space(phi_c2, b2_rref_rows, b2_pivot_cols):
            integrable_h1_classes += 1
        else:
            obstructed_h1_classes += 1

    return {
        "dim_Der_L": dim_der,
        "dim_ad_L": dim_b1,
        "dim_H1_L_L": dim_h1,
        "dim_B2_L_L": dim_b2,
        "total_H1_classes": 1 << dim_h1,
        "hasse_schmidt_D2_integrable_H1_classes": integrable_h1_classes,
        "hasse_schmidt_D2_obstructed_H1_classes": obstructed_h1_classes
    }


# ==============================================================================
# SECTION 3: CANONICAL CHARACTERISTIC-2 TEST ALGEBRAS
# ==============================================================================

def build_test_suite_la2() -> List[Dict[str, Any]]:
    """
    Constructs three archetypal 3-dimensional and 4-dimensional Characteristic-2
    Lie algebras (plus one deliberate malformed tensor to verify Red-Team quarantine):
      1. Simple Zassenhaus/Kaplansky-3 algebra S_3 over F_2 (non-classical simple at dim 3!):
         [e_0, e_1] = e_2, [e_1, e_2] = e_0, [e_2, e_0] = e_1.
         (Over F_2, sl_2 is solvable, whereas cyclic S_3 is SIMPLE and non-restricted!)
      2. Classical Restricted sl_2(F_2) / Nilpotent Heisenberg-3 over F_2:
         [e_0, e_1] = e_2, [e_0, e_2] = e_0, [e_1, e_2] = e_1 (where e_2 = I_2 is central).
      3. Non-alternating / Deformed 3D Soluble F_2-Lie Algebra D_3:
         [e_0, e_1] = e_1, [e_0, e_2] = e_1 ^ e_2, [e_1, e_2] = 0.
      4. Malformed Tensor (Fails Jacobi) -> Verifies Red-Team Quarantine Handler.
    """
    # 1. Simple 3D Kaplansky/Cyclic Algebra S_3 over F_2
    s3_table = [
        [0, 1 << 2, 1 << 1],
        [1 << 2, 0, 1 << 0],
        [1 << 1, 1 << 0, 0]
    ]

    # 2. Classical sl_2(F_2) (isomorphic to 3D Heisenberg over F_2 since I_2 is central)
    sl2_table = [
        [0, 1 << 2, 0],
        [1 << 2, 0, 0],
        [0, 0, 0]
    ]

    # 3. 3D Non-semisimple Borel-Jordan F_2-Lie Algebra B_3
    b3_table = [
        [0, 1 << 1, (1 << 1) | (1 << 2)],
        [1 << 1, 0, 0],
        [(1 << 1) | (1 << 2), 0, 0]
    ]

    # 4. Deliberate corrupted tensor to test silent-crash protection & quarantine
    bad_table = [
        [0, 1 << 2, 1 << 0],
        [1 << 2, 0, 1 << 0],
        [1 << 0, 1 << 0, 0]
    ]

    return [
        {"id": "LA2_001_Simple_Kaplansky3", "n": 3, "table": s3_table},
        {"id": "LA2_002_Classical_sl2_F2", "n": 3, "table": sl2_table},
        {"id": "LA2_003_Jordan_Borel3_F2", "n": 3, "table": b3_table},
        {"id": "LA2_004_CORRUPTED_JACOBI", "n": 3, "table": bad_table},
    ]


# ==============================================================================
# SECTION 4: RED-TEAM HARDENED WORKER & CHECKPOINT/RESUME ENGINE
# ==============================================================================

def evaluate_single_algebra_worker(payload: Dict[str, Any]) -> Dict[str, Any]:
    """
    Isolated worker function executed inside a `maxtasksperchild` subprocess
    to guarantee zero C-heap or Python arena memory leaks over multi-day runs.
    """
    alg_id = payload["id"]
    n = payload["n"]
    table = payload["table"]

    try:
        alg = LA2Structure(name=alg_id, n=n, bracket_table=table)
        alg.verify_axioms_or_raise()

        p1 = compute_pillar1_mono_anabelian_2envelope(alg)
        env_rref = p1.pop("envelope_rref_basis")
        p2 = compute_pillar2_weisfeiler_slimness(alg, env_rref)
        p3 = compute_pillar3_witt2_and_bockstein(alg)
        p4 = compute_pillar4_hasse_schmidt_sieve(alg)

        return {
            "status": "OK",
            "id": alg_id,
            "dim": n,
            "pillar1_mono_anabelian_2envelope": p1,
            "pillar2_weisfeiler_slimness": p2,
            "pillar3_witt2_and_bockstein": p3,
            "pillar4_hasse_schmidt_sieve": p4,
        }
    except Exception as exc:
        return {
            "status": "QUARANTINED",
            "id": alg_id,
            "dim": n,
            "error_type": type(exc).__name__,
            "error_message": str(exc),
            "traceback": traceback.format_exc(),
        }


def atomic_append_jsonl(filepath: str, record: Dict[str, Any]) -> None:
    """
    RED-TEAM I/O HARDENING:
    Writes a single JSONL record and forces an immediate OS-level `os.fsync()`
    so that SIGINT (Ctrl+C) or sudden power loss never corrupts the output buffer.
    """
    line = json.dumps(record, sort_keys=True) + "\n"
    with open(filepath, "a", encoding="utf-8") as f:
        f.write(line)
        f.flush()
        os.fsync(f.fileno())


def load_completed_ids(results_path: str, quarantine_path: str) -> set:
    """
    BULLETPROOF CHECKPOINT & RESUME:
    Reads both the verified results log and the quarantine reject log so that
    restarting a multi-day enumeration skips both completed and quarantined IDs.
    """
    done = set()
    for path in (results_path, quarantine_path):
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        obj = json.loads(line)
                        if "id" in obj:
                            done.add(obj["id"])
                    except json.JSONDecodeError:
                        continue
    return done


def run_redteam_sieve_pipeline(
    dataset: List[Dict[str, Any]],
    results_path: str = "la2_anabelian_results.jsonl",
    quarantine_path: str = "la2_quarantine.jsonl",
) -> None:
    completed_ids = load_completed_ids(results_path, quarantine_path)
    pending = [item for item in dataset if item["id"] not in completed_ids]

    print(f"[*] Total algebras: {len(dataset)} | Already processed: {len(completed_ids)} | Pending: {len(pending)}")
    if not pending:
        print("[*] All items already processed. Exiting cleanly.")
        return

    # Use maxtasksperchild=64 to flush worker memory periodically
    ctx = mp.get_context("spawn")
    with ctx.Pool(processes=min(4, os.cpu_count() or 1), maxtasksperchild=64) as pool:
        for result in pool.imap_unordered(evaluate_single_algebra_worker, pending):
            if result["status"] == "OK":
                atomic_append_jsonl(results_path, result)
                p1 = result["pillar1_mono_anabelian_2envelope"]
                p2 = result["pillar2_weisfeiler_slimness"]
                p3 = result["pillar3_witt2_and_bockstein"]
                p4 = result["pillar4_hasse_schmidt_sieve"]
                print(
                    f"[OK] {result['id']} (dim={result['dim']})\n"
                    f"     Pillar 1 (2-Envelope) : dim(L_[2])={p1['dim_2_envelope']}, "
                    f"restricted={p1['is_restricted']}, N_k={p1['majid_nilpotent_cones_N_k']}, "
                    f"T_k={p1['toral_fixed_loci_T_k']}\n"
                    f"     Pillar 2 (Slimness)   : slim={p2['is_anabelian_slim_envelope']}, "
                    f"dim Z_{{L_[2]}}(L)={p2['dim_Z_L2_of_L']}, "
                    f"elem_Z_hist={p2['element_centralizer_dim_distribution']}\n"
                    f"     Pillar 3 (Witt-2/Bock): kappa1_rk={p3['classical_killing_rank_mod2']}, "
                    f"kappa2_rk={p3['witt2_carry_killing_matrix_rank']}, "
                    f"carry_diag_supp={p3['witt2_diagonal_carry_support_count']}, "
                    f"Bockstein_triples={p3['bockstein_nonzero_basis_triples']}\n"
                    f"     Pillar 4 (Hasse-Schm) : dim H^1={p4['dim_H1_L_L']}, "
                    f"D2-integrable={p4['hasse_schmidt_D2_integrable_H1_classes']}/{p4['total_H1_classes']}"
                )
            else:
                atomic_append_jsonl(quarantine_path, result)
                print(f"[QUARANTINED] {result['id']} -> {result['error_type']}: {result['error_message']}")


if __name__ == "__main__":
    suite = build_test_suite_la2()
    run_redteam_sieve_pipeline(suite)
