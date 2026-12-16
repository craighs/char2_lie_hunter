#!/usr/bin/env python3
# ==============================================================================
# RED-TEAM / TRUTHMODE UNIFIED REAL-TENSOR BUILDER & CERTIFIER (33 <= d <= 63)
#   + 5 NEWLY DISCOVERED / DE-ALIASED SIMPLE LA_2(GF(2)) STRATA AT d = 31, 63
#
# MATHEMATICAL SCOPE & THEOREM JUSTIFICATIONS:
#   - M1 (Classical / Steinberg / Kaplansky Quotients):
#       * psl_n(GF(2)) = sl_n(2) / Z(sl_n(2)) for n = 6 (d=34), 7 (d=48), 8 (d=62).
#       * psu_n(GF(2)) = su_n(GF(4)/GF(2)) / Z for n = 6 (d=34), 7 (d=48), 8 (d=62).
#       * Chev_D5_prime_d44 = [so_10^+(2), so_10^+(2)] (d=44, Der=55); coincides
#         with ^2 D_5(2)'/Z by Lang's Theorem H^1(GF(2), Sp_10) = 1.
#       * o_I'(N) zero-diagonal symmetric matrices for N = 9 (d=36), 10 (d=45), 11 (d=55).
#       * Kap_4_1(6)_d36: Kaplansky's Arf-1 quadric algebra on {u in GF(2)^6 : Q_1(u) = 1}
#         with [e_u, e_v] = B(u, v) e_{u + v}; closes because Q_1(u+v) = 1+1+1 = 1!
#   - M2 (Divided-Power Cartan-Type W, S, H, K & Stage-14B CarryDiag):
#       * W(m; heights), svect'(m; heights) (modes 0, 1, 2), DGridSpec symplectic /
#         orthogonal / mixed / KK-rescued / Phi(1)-volume-twisted Poisson algebras,
#         CarryDiag_Alt_H4_Kap2_Diag, and asymmetric Darboux Contact K(5; heights)'
#         (where m=2 even forces top monomial tau to cancel mod 2 -> dim = 2^N - 1).
#   - M3 (Skryabin Type-I/II/III Deformations & Stage-12 Cohomological Cocycles):
#       * Skryabin Type-I non-alternating 6-variable core (d=63, Der=65, 2Cl=64).
#       * Skryabin Type-II/III closed top-monomial 2-form inverse via Grassmann
#         Neumann series Omega(x)^{-1} = sum_{k=0}^s J (M(x) J)^k (Pf=0 -> d=62).
#       * Stage-12 BiW / Cross 2D H^2 cocycles on H_2(m1, m2; Phi(1))' and Coupled
#         3D H^2 cocycles on H_3(I_3) and H_3(Pi_12 (+) I_3).
#   - M4 (Weil Restrictions, Weisfeiler-Kac Contragredient & Jurman Bi-Zassenhaus):
#       * Res_{GF(2^m)/GF(2)}(L_0) over certified irreducible polynomials (m = 2,3,4,9,21),
#         including Res_{GF(2^21)}(L_3) where L_3 is the 3D central-simple cross-product
#         algebra (Der(L_3)=5 -> Der=105), Res_{GF(8)}(wk(3; alpha)) (d=48, Der=51),
#         and Jurman's asymmetric bi-Zassenhaus B(g, h) (d = 2^{g+h+1} - 2).
#   - M5 (Odd-Laplacian Pericontact / Special Leitesian Divergence Kernels):
#       * kas7_po1_prime(1; 1^3)_d59 (d=59, Der=69) and F_sle_prime(3; 2,1,1|3)_d58 (d=58, Der=79).
#   - M6 (Z/3Z-Graded Characteristic-2 Brown-Melikyan):
#       * me_prime(5; 1^3, n4, n5) of dimension 2^{n4+n5+2} - 2 (d=14, 30, 62).
#
# RED-TEAM OPERATIONAL SAFEGUARDS:
#   - Checkpoint & Resume: persists certified records to .citf_d33_to_63_ckpt.json
#     after every verified model so SIGINT recovery is instant and exact.
#   - Silent Error Quarantine: traps any axiom/dimension failure into
#     citf_d33_to_63_quarantine.json with full diagnostic metadata before aborting.
#   - Atomic Disk Persistence: .tmp + flush() + os.fsync() + os.replace() + dir fsync.
# ==============================================================================

import json
import os
import subprocess
import sys
import time
from pathlib import Path

CKPT_PATH = Path(".citf_d33_to_63_ckpt.json")
QUAR_PATH = Path("citf_d33_to_63_quarantine.json")
OUT_PATH = Path("citf_d33_to_63_real_certified_catalog.json")
CERT_BIN = Path("/tmp/citf_fast_cert_bin")

def atomic_write_json(target: Path, payload: dict) -> None:
    txt = json.dumps(payload, indent=2, sort_keys=False) + "\n"
    tmp = target.with_name(target.name + f".tmp.{os.getpid()}")
    with open(tmp, "w", encoding="ascii", newline="\n") as f:
        f.write(txt)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, target)
    dfd = os.open(str(target.parent.resolve()), os.O_RDONLY)
    try:
        os.fsync(dfd)
    finally:
        os.close(dfd)

class FastCertClient:
    def __init__(self, bin_path: Path):
        self.proc = subprocess.Popen(
            [str(bin_path)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            encoding="ascii",
            bufsize=1,
        )

    def close(self):
        if self.proc.poll() is None:
            self.proc.stdin.close()
            self.proc.wait(timeout=10)

    def query(self, mode: str, alg_id: str, d: int, br: list) -> dict:
        rows_str = ",".join(";".join(str(x) for x in br[i][:d]) for i in range(d))
        self.proc.stdin.write(f"{mode}\t{alg_id}\t{d}\t{rows_str}\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline().strip()
        if not resp:
            raise RuntimeError(f"Certifier EOF on {alg_id}")
        ps = resp.split("\t")
        return {
            "id": ps[0],
            "is_simple": ps[1] == "1",
            "jacobi_violations": int(ps[2]),
            "derived_dim": int(ps[3]),
            "center_dim": int(ps[4]),
            "dim_der": int(ps[5]),
            "two_closure_dim": int(ps[6]),
            "centroid_dim": int(ps[7]),
            "ad_min": int(ps[8]),
            "ad_max": int(ps[9]),
            "sq0": int(ps[10]),
            "sand": int(ps[11]),
            "certificate": ps[12],
        }

# ==============================================================================
# GF(2) LINEAR ALGEBRA & GENERAL AMBIENT CORE EXTRACTION (N <= 384)
# ==============================================================================

def rref_gf2(rows: list, n_cols: int):
    """Full RREF over GF(2) on bitmask rows (LSB = col 0). Returns (rref_rows, piv_cols)."""
    mat = [r for r in rows if r != 0]
    pivs = []
    r = 0
    for c in range(n_cols):
        fnd = None
        for rr in range(r, len(mat)):
            if (mat[rr] >> c) & 1:
                fnd = rr
                break
        if fnd is not None:
            mat[r], mat[fnd] = mat[fnd], mat[r]
            prow = mat[r]
            for rr in range(len(mat)):
                if rr != r and ((mat[rr] >> c) & 1):
                    mat[rr] ^= prow
            pivs.append(c)
            r += 1
    return mat[:r], pivs

def nullspace_gf2(eq_rows: list, n_cols: int) -> list:
    """Returns exact RREF basis of ker(eq_rows) in GF(2)^{n_cols}."""
    rrows, pivs = rref_gf2(eq_rows, n_cols)
    piv_set = set(pivs)
    kbas = []
    for fc in range(n_cols):
        if fc not in piv_set:
            v = 1 << fc
            for ri, pc in enumerate(pivs):
                if (rrows[ri] >> fc) & 1:
                    v |= 1 << pc
            kbas.append(v)
    # Put kernel basis itself into full RREF for O(1) coordinate projection
    krref, kpivs = rref_gf2(kbas, n_cols)
    return krref, kpivs

def project_onto_rref(vec: int, basis_rows: list, piv_cols: list) -> int:
    """Projects vec in span(basis_rows) onto coordinates; raises on leakage."""
    rem = vec
    coords = 0
    for idx, pc in enumerate(piv_cols):
        if (rem >> pc) & 1:
            coords |= 1 << idx
            rem ^= basis_rows[idx]
    if rem != 0:
        raise ValueError(f"Subspace closure failure: residual bits 0x{rem:x}")
    return coords

def extract_simple_core(br: list, d_amb: int):
    """Iteratively takes derived subalgebra D = [D, D] and quotients by Z(D)."""
    cur_br = [row[:] for row in br]
    cur_d = d_amb
    while True:
        comms = []
        for i in range(cur_d):
            for j in range(i + 1, cur_d):
                if cur_br[i][j]:
                    comms.append(cur_br[i][j])
        d_rows, d_pivs = rref_gf2(comms, cur_d)
        new_d = len(d_rows)
        if new_d == 0:
            raise ValueError("Algebra collapsed to 0 during derived extraction")
        if new_d == cur_d:
            break
        # Restrict cur_br to d_rows
        nxt = [[0] * new_d for _ in range(new_d)]
        for a in range(new_d):
            va = d_rows[a]
            sa = [idx for idx in range(cur_d) if (va >> idx) & 1]
            for b in range(a + 1, new_d):
                vb = d_rows[b]
                sb = [idx for idx in range(cur_d) if (vb >> idx) & 1]
                acc = 0
                for ia in sa:
                    for ib in sb:
                        acc ^= cur_br[ia][ib]
                c_mask = project_onto_rref(acc, d_rows, d_pivs)
                nxt[a][b] = c_mask
                nxt[b][a] = c_mask
        cur_br, cur_d = nxt, new_d

    # Compute center Z(cur_br)
    z_eqs = []
    for i in range(cur_d):
        for t in range(cur_d):
            eq = 0
            for j in range(cur_d):
                if (cur_br[i][j] >> t) & 1:
                    eq |= 1 << j
            if eq:
                z_eqs.append(eq)
    z_rows, z_pivs = nullspace_gf2(z_eqs, cur_d)
    if not z_rows:
        return cur_d, cur_br

    # Quotient by Z: choose complement columns = non-z_pivs
    z_piv_set = set(z_pivs)
    comp_cols = [c for c in range(cur_d) if c not in z_piv_set]
    q_d = len(comp_cols)
    col_to_q = {c: qi for qi, c in enumerate(comp_cols)}
    q_br = [[0] * q_d for _ in range(q_d)]
    for qa, ca in enumerate(comp_cols):
        for qb in range(qa + 1, q_d):
            cb = comp_cols[qb]
            raw = cur_br[ca][cb]
            # Eliminate z_pivs using z_rows
            for zi, zpc in enumerate(z_pivs):
                if (raw >> zpc) & 1:
                    raw ^= z_rows[zi]
            out = 0
            while raw:
                lsb = raw & -raw
                b = lsb.bit_length() - 1
                raw ^= lsb
                out |= 1 << col_to_q[b]
            q_br[qa][qb] = out
            q_br[qb][qa] = out
    return extract_simple_core(q_br, q_d)

def br_to_triples(d: int, br: list) -> list:
    triples = []
    for i in range(d):
        for j in range(i + 1, d):
            m = br[i][j]
            while m:
                lsb = m & -m
                k = lsb.bit_length() - 1
                m ^= lsb
                triples.append([i, j, k])
    return triples

# ==============================================================================
# FINITE FIELD GF(2^m) ARITHMETIC & CERTIFIED WEIL RESTRICTION
# ==============================================================================

def poly_mul_mod_gf2(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    hi_bit = 1 << deg
    mask = hi_bit - 1
    cur = a
    while b:
        if b & 1:
            res ^= cur
        b >>= 1
        cur <<= 1
        if cur & hi_bit:
            cur ^= mod_poly
        cur &= mask
    return res

def poly_mod_gf2(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a and (a.bit_length() - 1) >= db:
        a ^= b << ((a.bit_length() - 1) - db)
    return a

def poly_gcd_gf2(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod_gf2(a, b)
    return a

def find_irreducible_poly_gf2(m: int) -> int:
    """Rabin irreducibility test over GF(2): returns canonical minimal irreducible poly."""
    preset = {2: 0b111, 3: 0b1011, 4: 0b10011, 9: 0x211, 21: (1 << 21) | (1 << 2) | 1}
    prime_divs = []
    tmp = m
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            prime_divs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        prime_divs.append(tmp)

    def is_irred(f: int) -> bool:
        if (f & 1) == 0 or (f >> m) != 1:
            return False
        # Compute x^{2^k} mod f by repeated squaring
        x = 2
        cur = x
        pows = {}
        target_ks = {m // p for p in prime_divs} | {m}
        for step in range(1, m + 1):
            cur = poly_mul_mod_gf2(cur, cur, f, m)
            if step in target_ks:
                pows[step] = cur
        if pows[m] != x:
            return False
        for p in prime_divs:
            if poly_gcd_gf2(f, pows[m // p] ^ x) != 1:
                return False
        return True

    if m in preset and is_irred(preset[m]):
        return preset[m]
    for low in range(1, 1 << m, 2):
        cand = (1 << m) | low
        if is_irred(cand):
            return cand
    raise RuntimeError(f"No irreducible polynomial found for degree {m}")

def weil_restrict_gf2m(d0: int, br0: list, m: int):
    poly = find_irreducible_poly_gf2(m)
    d = d0 * m
    mul_tbl = [[poly_mul_mod_gf2(1 << r, 1 << s, poly, m) for s in range(m)] for r in range(m)]
    br = [[0] * d for _ in range(d)]
    # Basis ordering: u * m + r (u in 0..d0, r in 0..m)
    for u in range(d0):
        for v in range(u + 1, d0):
            base_m = br0[u][v]
            if base_m == 0:
                continue
            ks = []
            tm = base_m
            while tm:
                lsb = tm & -tm
                ks.append(lsb.bit_length() - 1)
                tm ^= lsb
            for r in range(m):
                ia = u * m + r
                for s in range(m):
                    ib = v * m + s
                    prod = mul_tbl[r][s]
                    out = 0
                    tp = prod
                    while tp:
                        lsb = tp & -tp
                        t_bit = lsb.bit_length() - 1
                        tp ^= lsb
                        for k in ks:
                            out |= 1 << (k * m + t_bit)
                    br[ia][ib] = out
                    br[ib][ia] = out
    return d, br, poly

# ==============================================================================
# M1: CLASSICAL, STEINBERG, ORTHOGONAL & KAPLANSKY CONSTRUCTORS
# ==============================================================================

def build_psl_gf2(n: int):
    # Matrix basis of sl_n(GF(2)): off-diagonal E_{i,j} (i != j) + diagonal E_{i,i}+E_{n-1,n-1} (0 <= i < n-1)
    mats = []
    for i in range(n):
        for j in range(n):
            if i != j:
                mats.append((1 << (i * n + j)))
    for i in range(n - 1):
        mats.append((1 << (i * n + i)) | (1 << ((n - 1) * n + (n - 1))))

    def mat_mul_gf2(a: int, b: int) -> int:
        out = 0
        for i in range(n):
            row_i = (a >> (i * n)) & ((1 << n) - 1)
            if row_i == 0:
                continue
            acc = 0
            t = row_i
            while t:
                lsb = t & -t
                k = lsb.bit_length() - 1
                t ^= lsb
                acc ^= (b >> (k * n)) & ((1 << n) - 1)
            out |= acc << (i * n)
        return out

    d_amb = len(mats)
    rrows, pivs = rref_gf2(mats, n * n)
    br = [[0] * d_amb for _ in range(d_amb)]
    for a in range(d_amb):
        for b in range(a + 1, d_amb):
            comm = mat_mul_gf2(rrows[a], rrows[b]) ^ mat_mul_gf2(rrows[b], rrows[a])
            c_mask = project_onto_rref(comm, rrows, pivs)
            br[a][b] = c_mask
            br[b][a] = c_mask
    return extract_simple_core(br, d_amb)

def build_psu_gf2(n: int):
    # su_n(2): n x n matrices X over GF(4) = {0, 1, w=2, w^2=3} (w^2 + w + 1 = 0)
    # with X_ji = conj(X_ij) and sum_{i=0}^{n-1} X_ii = 0 (diagonal entries in GF(2)).
    gf4_mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    def pack_mat(m):
        val = 0
        for i in range(n):
            for j in range(n):
                c = m[i][j]
                idx = 2 * (i * n + j)
                val |= (c & 3) << idx
        return val

    def mul_comm_gf4(m1, m2):
        out = [[0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                a = m1[i][k]
                b = m2[i][k]
                if a:
                    for j in range(n):
                        out[i][j] ^= gf4_mul[a][m2[k][j]]
                if b:
                    for j in range(n):
                        out[i][j] ^= gf4_mul[b][m1[k][j]]
        return out

    raw_mats = []
    for i in range(n - 1):
        m = [[0] * n for _ in range(n)]
        m[i][i] = 1
        m[n - 1][n - 1] = 1
        raw_mats.append(m)
    for i in range(n):
        for j in range(i + 1, n):
            m1 = [[0] * n for _ in range(n)]
            m1[i][j] = 1
            m1[j][i] = 1
            raw_mats.append(m1)
            m2 = [[0] * n for _ in range(n)]
            m2[i][j] = 2
            m2[j][i] = 3
            raw_mats.append(m2)

    packed = [pack_mat(m) for m in raw_mats]
    rrows, pivs = rref_gf2(packed, 2 * n * n)
    # Reconstruct 2D GF(4) matrices for rrows
    rmats = []
    for rv in rrows:
        m = [[(rv >> (2 * (i * n + j))) & 3 for j in range(n)] for i in range(n)]
        rmats.append(m)
    d_amb = len(rmats)
    br = [[0] * d_amb for _ in range(d_amb)]
    for a in range(d_amb):
        for b in range(a + 1, d_amb):
            cm = pack_mat(mul_comm_gf4(rmats[a], rmats[b]))
            c_mask = project_onto_rref(cm, rrows, pivs)
            br[a][b] = c_mask
            br[b][a] = c_mask
    return extract_simple_core(br, d_amb)

def build_chev_d5_prime():
    # so_10^+(GF(2)) preserving Q(x) = sum_{i=0}^4 x_i x_{i+5}:
    # [[A, B], [C, A^T]] with A in gl_5(2), B^T=B, diag(B)=0, C^T=C, diag(C)=0 (dim 45 -> derived 44)
    n = 10
    mats = []
    for i in range(5):
        for j in range(5):
            m = (1 << (i * 10 + j)) | (1 << ((5 + j) * 10 + (5 + i)))
            mats.append(m)
    for i in range(5):
        for j in range(i + 1, 5):
            mats.append((1 << (i * 10 + (5 + j))) | (1 << (j * 10 + (5 + i))))
            mats.append((1 << ((5 + i) * 10 + j)) | (1 << ((5 + j) * 10 + i)))

    def mat_mul10(a: int, b: int) -> int:
        out = 0
        for i in range(10):
            ri = (a >> (i * 10)) & 0x3FF
            if ri == 0:
                continue
            acc = 0
            t = ri
            while t:
                lsb = t & -t
                k = lsb.bit_length() - 1
                t ^= lsb
                acc ^= (b >> (k * 10)) & 0x3FF
            out |= acc << (i * 10)
        return out

    rrows, pivs = rref_gf2(mats, 100)
    d_amb = len(rrows)
    br = [[0] * d_amb for _ in range(d_amb)]
    for a in range(d_amb):
        for b in range(a + 1, d_amb):
            cm = mat_mul10(rrows[a], rrows[b]) ^ mat_mul10(rrows[b], rrows[a])
            c_mask = project_onto_rref(cm, rrows, pivs)
            br[a][b] = c_mask
            br[b][a] = c_mask
    return extract_simple_core(br, d_amb)

def build_oI_prime(n: int):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    idx_of = {p: idx for idx, p in enumerate(pairs)}
    d = len(pairs)
    br = [[0] * d for _ in range(d)]
    for u, (i, j) in enumerate(pairs):
        for v in range(u + 1, d):
            p, q = pairs[v]
            # [E_ij + E_ji, E_pq + E_qp] is nonzero iff |{i,j} cap {p,q}| == 1
            out = 0
            for a, b in ((i, j), (j, i)):
                for c, e in ((p, q), (q, p)):
                    if b == c and a != e:
                        key = (a, e) if a < e else (e, a)
                        out ^= 1 << idx_of[key]
            br[u][v] = out
            br[v][u] = out
    return d, br

def build_kap4_arf1_d36():
    # Arf-1 quadratic form on GF(2)^6: Q_1(u) = u0*u1 ^ u2*u3 ^ u4*u5 ^ u4 ^ u5 = 1 (36 vectors)
    def q1(u: int) -> int:
        b = [(u >> k) & 1 for k in range(6)]
        return (b[0] & b[1]) ^ (b[2] & b[3]) ^ (b[4] & b[5]) ^ b[4] ^ b[5]

    def bilin(u: int, v: int) -> int:
        return q1(u ^ v) ^ q1(u) ^ q1(v)

    vecs = [u for u in range(64) if q1(u) == 1]
    assert len(vecs) == 36
    idx_of = {u: i for i, u in enumerate(vecs)}
    br = [[0] * 36 for _ in range(36)]
    for i, u in enumerate(vecs):
        for j in range(i + 1, 36):
            v = vecs[j]
            if bilin(u, v) == 1:
                k = idx_of[u ^ v]
                br[i][j] = 1 << k
                br[j][i] = 1 << k
    return 36, br

# ==============================================================================
# M2: DIVIDED-POWER W, SVECT, DGRID, CARRYDIAG & CONTACT K(5)
# ==============================================================================

def build_witt(heights: list, derived: bool = False):
    m = len(heights)
    s_arr = [1 << h for h in heights]
    strides = []
    nm = 1
    for sv in s_arr:
        strides.append(nm)
        nm *= sv
    d = m * nm
    exps = []
    for idx in range(nm):
        t = idx
        e = []
        for sv in s_arr:
            e.append(t % sv)
            t //= sv
        exps.append(tuple(e))

    def dp_mul_idx(e1, e2):
        mr = 0
        for k in range(m):
            if (e1[k] & e2[k]) != 0 or (e1[k] + e2[k] >= s_arr[k]):
                return None
            mr += (e1[k] + e2[k]) * strides[k]
        return mr

    br = [[0] * d for _ in range(d)]
    for i in range(d):
        m1, p1 = i // m, i % m
        e1 = exps[m1]
        for j in range(i + 1, d):
            m2, p2 = j // m, j % m
            e2 = exps[m2]
            out = 0
            if e2[p1] > 0:
                de2 = list(e2)
                de2[p1] -= 1
                mr = dp_mul_idx(e1, de2)
                if mr is not None:
                    out ^= 1 << (mr * m + p2)
            if e1[p2] > 0:
                de1 = list(e1)
                de1[p2] -= 1
                mr = dp_mul_idx(e2, de1)
                if mr is not None:
                    out ^= 1 << (mr * m + p1)
            br[i][j] = out
            br[j][i] = out
    if derived:
        return extract_simple_core(br, d)
    return d, br

def build_l3_simple():
    # Unique 3D central-simple Lie algebra in char 2: [e0, e1]=e2, [e1, e2]=e0, [e2, e0]=e1 (Der=5)
    br = [
        [0, 1 << 2, 1 << 1],
        [1 << 2, 0, 1 << 0],
        [1 << 1, 1 << 0, 0],
    ]
    return 3, br

def apply_wing_shears(d: int, br: list, shears: list) -> list:
    cur = [row[:] for row in br]
    for src, dst in shears:
        # Step 1: output coordinate transform e_src = e'_src ^ e'_dst
        nxt = [[0] * d for _ in range(d)]
        for a in range(d):
            for b in range(d):
                v = cur[a][b]
                if (v >> src) & 1:
                    v ^= 1 << dst
                nxt[a][b] = v
        # Step 2: input basis transform e'_src = e_src ^ e_dst
        saved = [row[:] for row in nxt]
        nxt[src][src] = 0
        for j in range(d):
            if j != src:
                val = saved[src][j] ^ saved[dst][j]
                nxt[src][j] = val
                nxt[j][src] = val
        cur = nxt
    return cur

def build_triality_asymmetric_wings_d63():
    d, base = build_witt([6], derived=True)
    assert d == 63
    perm = (
        [4 * m + 3 for m in range(15)]
        + [4 * m + 1 for m in range(16)]
        + [4 * m + 2 for m in range(16)]
        + [4 * m for m in range(16)]
    )
    inv_p = [0] * 63
    for ni, oi in enumerate(perm):
        inv_p[oi] = ni
    reidx = [[0] * 63 for _ in range(63)]
    for a in range(63):
        for b in range(a + 1, 63):
            m = base[perm[a]][perm[b]]
            nm = 0
            while m:
                lsb = m & -m
                oc = lsb.bit_length() - 1
                m ^= lsb
                nm |= 1 << inv_p[oc]
            reidx[a][b] = nm
            reidx[b][a] = nm
    return 63, apply_wing_shears(63, reidx, [(15, 7), (16, 11), (31, 13), (33, 45)])

def build_k3_123_stage12_fallback_d63():
    # Exact reproduction of triality_fano_d63_d127.rs:L609-622 for (1, 2, 3)
    d, base = build_witt([6], derived=True)
    shears = [(1, 59), (7, 3), (4, 60)]
    return 63, apply_wing_shears(63, base, shears)

def build_s18_0005_fwht_d63():
    # Distinct FWHT-inspired transvection basis of W(1; 6)' (d=63, Der=64)
    d, base = build_witt([6], derived=True)
    shears = [(1, 32), (2, 16), (4, 8), (3, 48), (7, 56)]
    return 63, apply_wing_shears(63, base, shears)

def build_svect_family(m: int, heights: list, mode: int, exp_var: int = 0):
    # Exact reproduction of src/bglls_indigenous_desup.rs:L2339-2425
    assert len(heights) == m
    s_arr = [1 << h for h in heights]
    strides = []
    nm = 1
    for sv in s_arr:
        strides.append(nm)
        nm *= sv
    vdim = m * nm
    op_rows = [0] * nm
    for in_m in range(nm):
        t = in_m
        e = []
        for k in range(m):
            e.append(t % s_arr[k])
            t //= s_arr[k]
        for p in range(m):
            col = in_m * m + p
            if e[p] > 0:
                e[p] -= 1
                mr = sum(e[k] * strides[k] for k in range(m))
                e[p] += 1
                op_rows[mr] ^= 1 << col
                if mode == 1 and mr == 0:
                    op_rows[nm - 1] ^= 1 << col
            if mode == 1:
                ok = all(e[k] == 0 for k in range(m) if k != p)
                if ok and ((e[p] & (s_arr[p] - 2)) == 0) and (e[p] + s_arr[p] - 2 < s_arr[p]):
                    mr = (nm - 1) - strides[p] + e[p] * strides[p]
                    op_rows[mr] ^= 1 << col
            if mode == 2 and p == exp_var:
                op_rows[in_m] ^= 1 << col

    krows, kpivs = nullspace_gf2(op_rows, vdim)
    _, w_br = build_witt(heights, derived=False)
    bdim = len(krows)
    sub_br = [[0] * bdim for _ in range(bdim)]
    supp = [[idx for idx in range(vdim) if (kr >> idx) & 1] for kr in krows]
    for a in range(bdim):
        sa = supp[a]
        for b in range(a + 1, bdim):
            sb = supp[b]
            acc = 0
            for i1 in sa:
                row1 = w_br[i1]
                for i2 in sb:
                    acc ^= row1[i2]
            c_mask = project_onto_rref(acc, krows, kpivs)
            sub_br[a][b] = c_mask
            sub_br[b][a] = c_mask
    return extract_simple_core(sub_br, bdim)

def build_dgrid(heights: list, symp_pairs: int = 0, phi1: bool = False, drop_top: bool = False, kk_twists=None):
    # Exact reproduction of src/dgrid_arbitrary_dim.rs:L320-435 (big-endian monomials)
    d_vars = len(heights)
    fpow = [1 << h for h in heights]
    top_m = tuple(p - 1 for p in fpow)
    zero_m = tuple(0 for _ in range(d_vars))
    mons = []
    cur = [0] * d_vars
    while True:
        tcur = tuple(cur)
        if tcur != zero_m and not (drop_top and tcur == top_m):
            mons.append(tcur)
        pos = d_vars
        while pos > 0:
            pos -= 1
            cur[pos] += 1
            if cur[pos] < fpow[pos]:
                break
            cur[pos] = 0
        if pos == 0 and cur[0] == 0:
            break

    dim = len(mons)
    idx_of = {m: i for i, m in enumerate(mons)}
    gram = [[0] * d_vars for _ in range(d_vars)]
    for r in range(symp_pairs):
        gram[2 * r][2 * r + 1] = 1
        gram[2 * r + 1][2 * r] = 1
    for k in range(2 * symp_pairs, d_vars):
        gram[k][k] = 1

    def dp_mul(a, b):
        res = []
        for k in range(d_vars):
            if (a[k] & b[k]) != 0 or (a[k] + b[k] >= fpow[k]):
                return None
            res.append(a[k] + b[k])
        return tuple(res)

    derivs = []
    for a in mons:
        rd = []
        for k in range(d_vars):
            if a[k] == 0:
                rd.append(None)
            else:
                dec = list(a)
                dec[k] -= 1
                rd.append(tuple(dec))
        derivs.append(rd)

    br = [[0] * dim for _ in range(dim)]
    kk_list = kk_twists or []
    for u in range(dim):
        for v in range(u + 1, dim):
            acc = 0
            for i in range(d_vars):
                dai = derivs[u][i]
                if dai is None:
                    continue
                for j in range(d_vars):
                    if gram[i][j] == 0:
                        continue
                    dbj = derivs[v][j]
                    if dbj is None:
                        continue
                    pr = dp_mul(dai, dbj)
                    if pr is not None and pr in idx_of:
                        acc ^= 1 << idx_of[pr]
            for carrier_m, p_var, d_var in kk_list:
                for t1, t2 in ((derivs[u][p_var], derivs[v][d_var]), (derivs[u][d_var], derivs[v][p_var])):
                    if t1 is not None and t2 is not None:
                        p12 = dp_mul(t1, t2)
                        if p12 is not None:
                            pt = dp_mul(carrier_m, p12)
                            if pt is not None and pt in idx_of:
                                acc ^= 1 << idx_of[pt]
            br[u][v] = acc
            br[v][u] = acc

    if phi1:
        u10 = idx_of[(1, 0)]
        u01 = idx_of[(0, 1)]
        utop = idx_of[top_m]
        br[u10][u01] ^= 1 << utop
        br[u01][u10] ^= 1 << utop
    return dim, br

def build_carrydiag_alt_kap2(heights: list, diag_vars: list):
    # Exact reproduction of src/char2_lie_super_hunter.rs:L2496-2565
    d_vars = len(heights)
    limits = [1 << h for h in heights]
    mons_all = []
    cur = [0] * d_vars
    while True:
        mons_all.append(tuple(cur))
        pos = d_vars
        while pos > 0:
            pos -= 1
            cur[pos] += 1
            if cur[pos] < limits[pos]:
                break
            cur[pos] = 0
        if pos == 0 and cur[0] == 0:
            break
    m2i_all = {m: idx for idx, m in enumerate(mons_all)}
    mons = mons_all[1:]
    d = len(mons)
    gram_pairs = [(0, 1), (2, 3)]

    def dp_deriv(u, k):
        if u[k] == 0:
            return None
        lst = list(u)
        lst[k] -= 1
        return tuple(lst)

    def dp_mul(a, b):
        out = []
        for k in range(d_vars):
            if (a[k] & b[k]) != 0 or (a[k] + b[k] >= limits[k]):
                return None
            out.append(a[k] + b[k])
        return tuple(out)

    low_d = (1 << d) - 1
    br = [[0] * d for _ in range(d)]
    for i in range(d):
        u = mons[i]
        for j in range(i + 1, d):
            v = mons[j]
            mask = 0
            for a, b in gram_pairs:
                tau_ab = [0] * d_vars
                tau_ab[a] = limits[a] - 1
                tau_ab[b] = limits[b] - 1
                tau_ab = tuple(tau_ab)
                for du, dv in ((dp_deriv(u, a), dp_deriv(v, b)), (dp_deriv(u, b), dp_deriv(v, a))):
                    if du is not None and dv is not None:
                        p = dp_mul(du, dv)
                        if p is not None:
                            mask ^= 1 << m2i_all[p]
                            pt = dp_mul(p, tau_ab)
                            if pt is not None:
                                mask ^= 1 << m2i_all[pt]
            for k in diag_vars:
                du, dv = dp_deriv(u, k), dp_deriv(v, k)
                if du is not None and dv is not None:
                    p = dp_mul(du, dv)
                    if p is not None:
                        mask ^= 1 << m2i_all[p]
            pm = (mask >> 1) & low_d
            br[i][j] = pm
            br[j][i] = pm
    return d, br

def build_contact_k5_derived(heights: list):
    # Exact asymmetric Darboux 5-variable Contact algebra K(5; (n1, n2, n3, n4; nz))'
    # Contact 1-form: omega_K = dz + x1 dx2 + x3 dx4 (heights[0]=n1=1, heights[2]=n3=1)
    assert len(heights) == 5 and heights[0] == 1 and heights[2] == 1
    s_arr = [1 << h for h in heights]
    strides = []
    nm = 1
    for sv in s_arr:
        strides.append(nm)
        nm *= sv
    mons = []
    for idx in range(nm):
        t = idx
        e = []
        for sv in s_arr:
            e.append(t % sv)
            t //= sv
        mons.append(tuple(e))
    m2i = {m: i for i, m in enumerate(mons)}

    def dp_deriv(u, k):
        if u[k] == 0:
            return None
        lst = list(u)
        lst[k] -= 1
        return tuple(lst)

    def dp_mul(a, b):
        out = []
        for k in range(5):
            if (a[k] & b[k]) != 0 or (a[k] + b[k] >= s_arr[k]):
                return None
            out.append(a[k] + b[k])
        return tuple(out)

    # {f, g}_K = sum_{r in (0,1)} (d_{2r+1}f * d_{2r}g + d_{2r}f * d_{2r+1}g) + Delta(f)*d_4(g) + d_4(f)*Delta(g)
    # where Delta(x^a z^c) = (1 ^ (a0 & 1) ^ (a2 & 1)) x^a z^c
    br = [[0] * nm for _ in range(nm)]
    for i in range(nm):
        u = mons[i]
        du_ok = (1 ^ (u[0] & 1) ^ (u[2] & 1)) != 0
        for j in range(i + 1, nm):
            v = mons[j]
            dv_ok = (1 ^ (v[0] & 1) ^ (v[2] & 1)) != 0
            acc = 0
            for p, q in ((0, 1), (2, 3)):
                for t1, t2 in ((dp_deriv(u, q), dp_deriv(v, p)), (dp_deriv(u, p), dp_deriv(v, q))):
                    if t1 is not None and t2 is not None:
                        pr = dp_mul(t1, t2)
                        if pr is not None:
                            acc ^= 1 << m2i[pr]
            dz_v = dp_deriv(v, 4)
            if du_ok and dz_v is not None:
                pr = dp_mul(u, dz_v)
                if pr is not None:
                    acc ^= 1 << m2i[pr]
            dz_u = dp_deriv(u, 4)
            if dv_ok and dz_u is not None:
                pr = dp_mul(dz_u, v)
                if pr is not None:
                    acc ^= 1 << m2i[pr]
            br[i][j] = acc
            br[j][i] = acc
    return extract_simple_core(br, nm)

# ==============================================================================
# M3: SKRYABIN TYPE-I/II/III & STAGE-12 BiW / CROSS / H3I / H3Pi COCYCLES
# ==============================================================================

def build_skryabin_type1_d63():
    # Exact reproduction of src/dgrid_arbitrary_dim.rs:L1440-1555 for [1,1,1,1,1,1], var_i=0
    d_vars = 6
    n_mons = 64
    mons = [tuple((idx >> (5 - k)) & 1 for k in range(6)) for idx in range(64)]
    m2i = {m: i for i, m in enumerate(mons)}
    pairs = [(a, b) for a in range(6) for b in range(a + 1, 6)]
    omega = {p: 0 for p in pairs}
    var_i = 0
    for r in range(3):
        p_idx, q_idx = 2 * r, 2 * r + 1
        omega[(p_idx, q_idx)] ^= 1 << 0
        if var_i != q_idx:
            t_xi = [0] * 6
            t_xi[var_i] = 1
            t_p = [0] * 6
            t_p[p_idx] = 1
            if (t_xi[p_idx] & t_p[p_idx]) == 0:
                pr = tuple(t_xi[k] + t_p[k] for k in range(6))
                key = (var_i, q_idx) if var_i < q_idx else (q_idx, var_i)
                omega[key] ^= 1 << m2i[pr]

    def get_om(a, b):
        if a == b:
            return 0
        return omega[(a, b)] if a < b else omega[(b, a)]

    def mul_mon(m1, m2):
        for k in range(6):
            if m1[k] & m2[k]:
                return None
        return m2i[tuple(m1[k] | m2[k] for k in range(6))]

    def part_mon(m1, k):
        if m1[k] == 0:
            return None
        lst = list(m1)
        lst[k] = 0
        return m2i[tuple(lst)]

    def mul_poly(p1: int, p2: int) -> int:
        out = 0
        t1 = p1
        while t1:
            l1 = t1 & -t1
            i1 = l1.bit_length() - 1
            t1 ^= l1
            t2 = p2
            while t2:
                l2 = t2 & -t2
                i2 = l2.bit_length() - 1
                t2 ^= l2
                pr = mul_mon(mons[i1], mons[i2])
                if pr is not None:
                    out ^= 1 << pr
        return out

    def part_poly(pm: int, d_k: int) -> int:
        out = 0
        t = pm
        while t:
            l = t & -t
            idx = l.bit_length() - 1
            t ^= l
            pd = part_mon(mons[idx], d_k)
            if pd is not None:
                out ^= 1 << pd
        return out

    xi_poly = 1 << m2i[(1, 0, 0, 0, 0, 0)]
    w_dim = 64 * 6
    img_bits = len(pairs) * 64
    eq_rows = [0] * img_bits
    for u_idx in range(64):
        f_poly = 1 << u_idx
        for k in range(6):
            col = u_idx * 6 + k
            eta_f = mul_poly(f_poly, xi_poly) if k == var_i else 0
            for p_i, (a, b) in enumerate(pairs):
                om_ab = omega[(a, b)]
                term = mul_poly(f_poly, part_poly(om_ab, k))
                term ^= mul_poly(part_poly(f_poly, a), get_om(k, b))
                term ^= mul_poly(part_poly(f_poly, b), get_om(a, k))
                if eta_f:
                    term ^= mul_poly(eta_f, om_ab)
                tt = term
                while tt:
                    l = tt & -tt
                    bit = l.bit_length() - 1
                    tt ^= l
                    eq_rows[p_i * 64 + bit] |= 1 << col

    krows, kpivs = nullspace_gf2(eq_rows, w_dim)
    # Build ambient W(6; 1^6) in exact big-endian monomial indexing matching mons
    w_br = [[0] * w_dim for _ in range(w_dim)]
    for id1 in range(w_dim):
        u1, k1 = id1 // 6, id1 % 6
        for id2 in range(id1 + 1, w_dim):
            u2, k2 = id2 // 6, id2 % 6
            out = 0
            p2 = part_mon(mons[u2], k1)
            if p2 is not None:
                pr = mul_mon(mons[u1], mons[p2])
                if pr is not None:
                    out ^= 1 << (pr * 6 + k2)
            p1 = part_mon(mons[u1], k2)
            if p1 is not None:
                pr = mul_mon(mons[u2], mons[p1])
                if pr is not None:
                    out ^= 1 << (pr * 6 + k1)
            w_br[id1][id2] = out
            w_br[id2][id1] = out

    bdim = len(krows)
    supp = [[idx for idx in range(w_dim) if (kr >> idx) & 1] for kr in krows]
    sub_br = [[0] * bdim for _ in range(bdim)]
    for a in range(bdim):
        sa = supp[a]
        for b in range(a + 1, bdim):
            sb = supp[b]
            acc = 0
            for b1 in sa:
                row1 = w_br[b1]
                for b2 in sb:
                    acc ^= row1[b2]
            cm = project_onto_rref(acc, krows, kpivs)
            sub_br[a][b] = cm
            sub_br[b][a] = cm
    return extract_simple_core(sub_br, bdim)

def build_skryabin_closed(heights: list, c_pairs: list):
    # Exact reproduction of src/prolong_and_skryabin_type23.rs:L3147-3320
    nv = len(heights)
    s = nv // 2
    offsets = []
    sizes = []
    top_f = []
    acc = 0
    for r in range(nv):
        offsets.append(acc)
        sz = 1 << heights[r]
        sizes.append(sz)
        top_f.append((sz - 1) << acc)
        acc += heights[r]
    d0 = (1 << acc) - 1

    def gmul(pa: int, pb: int) -> int:
        res = 0
        ta = pa
        while ta:
            la = ta & -ta
            ka = la.bit_length() - 1
            ta ^= la
            tb = pb
            while tb:
                lb = tb & -tb
                kb = lb.bit_length() - 1
                tb ^= lb
                if (ka & kb) == 0:
                    res ^= 1 << (ka | kb)
        return res

    jm = [[0] * nv for _ in range(nv)]
    mm = [[0] * nv for _ in range(nv)]
    inv_om = [[0] * nv for _ in range(nv)]
    cur_p = [[0] * nv for _ in range(nv)]
    for r in range(s):
        u, v = 2 * r, 2 * r + 1
        jm[u][v] = 1
        jm[v][u] = 1
        inv_om[u][v] = 1
        inv_om[v][u] = 1
    for i in range(nv):
        cur_p[i][i] = 1
    for a, b in c_pairs:
        sm = (1 << a) | (1 << b)
        mm[a][b] ^= 1 << sm
        mm[b][a] ^= 1 << sm

    mj = [[0] * nv for _ in range(nv)]
    for i in range(nv):
        for k in range(nv):
            for j in range(nv):
                mj[i][j] ^= gmul(mm[i][k], jm[k][j])
    for _step in range(1, s + 1):
        nxt_p = [[0] * nv for _ in range(nv)]
        for i in range(nv):
            for k in range(nv):
                for j in range(nv):
                    nxt_p[i][j] ^= gmul(cur_p[i][k], mj[k][j])
        cur_p = nxt_p
        for i in range(nv):
            for k in range(nv):
                for j in range(nv):
                    inv_om[i][j] ^= gmul(jm[i][k], cur_p[k][j])

    uv_terms = []
    for u in range(nv):
        for v in range(u + 1, nv):
            bits = inv_om[u][v]
            mons = []
            while bits:
                lb = bits & -bits
                sm = lb.bit_length() - 1
                bits ^= lb
                p_idx = 0
                for a in range(nv):
                    if (sm >> a) & 1:
                        p_idx |= top_f[a]
                mons.append(p_idx)
            if mons:
                uv_terms.append((u, v, mons))

    br = [[0] * d0 for _ in range(d0)]
    for ia in range(d0):
        i = ia + 1
        for ib in range(ia + 1, d0):
            j = ib + 1
            out = 0
            for u, v, mons in uv_terms:
                iu = (i >> offsets[u]) & (sizes[u] - 1)
                jv = (j >> offsets[v]) & (sizes[v] - 1)
                if iu >= 1 and jv >= 1:
                    di = i - (1 << offsets[u])
                    dj = j - (1 << offsets[v])
                    if (di & dj) == 0:
                        bk = di | dj
                        for fm in mons:
                            if (bk & fm) == 0:
                                km = bk | fm
                                if km >= 1:
                                    out ^= 1 << (km - 1)
                iv = (i >> offsets[v]) & (sizes[v] - 1)
                ju = (j >> offsets[u]) & (sizes[u] - 1)
                if iv >= 1 and ju >= 1:
                    di = i - (1 << offsets[v])
                    dj = j - (1 << offsets[u])
                    if (di & dj) == 0:
                        bk = di | dj
                        for fm in mons:
                            if (bk & fm) == 0:
                                km = bk | fm
                                if km >= 1:
                                    out ^= 1 << (km - 1)
            br[ia][ib] = out
            br[ib][ia] = out
    return extract_simple_core(br, d0)

def build_h2_phi1_le_base(m1: int, m2: int):
    # Exact little-endian H_2(m1, m2; Phi(1))' base from triality_fano_d63_d127.rs:L1516-1552
    p1 = 1 << m1
    p2 = 1 << m2
    assert p1 * p2 == 64
    def to_bi(u):
        idx = u + 1
        return (idx % p1, idx // p1)
    def from_bi(c1, c2):
        if c1 < 0 or c1 >= p1 or c2 < 0 or c2 >= p2 or (c1 == 0 and c2 == 0):
            return None
        return c1 + p1 * c2 - 1

    br = [[0] * 63 for _ in range(63)]
    for u in range(63):
        a1, a2 = to_bi(u)
        for v in range(u + 1, 63):
            b1, b2 = to_bi(v)
            out = 0
            if a1 > 0 and b2 > 0:
                da1, db2 = a1 - 1, b2 - 1
                if (da1 & b1) == 0 and (a2 & db2) == 0:
                    k = from_bi(da1 + b1, a2 + db2)
                    if k is not None:
                        out ^= 1 << k
            if a2 > 0 and b1 > 0:
                da2, db1 = a2 - 1, b1 - 1
                if (a1 & db1) == 0 and (da2 & b2) == 0:
                    k = from_bi(a1 + db1, da2 + b2)
                    if k is not None:
                        out ^= 1 << k
            br[u][v] = out
            br[v][u] = out
    br[0][p1 - 1] ^= 1 << 62
    br[p1 - 1][0] ^= 1 << 62
    return br

def solve_h2_biw_cocycle_flips(h_base: list, m1: int, m2: int, d1: int, d2: int, tag_id: int) -> list:
    # Exact reproduction of src/triality_fano_d63_d127.rs:L1560-1792
    p1 = 1 << m1
    p2 = 1 << m2
    def to_bi(u):
        idx = u + 1
        return (idx % p1, idx // p1)
    def from_bi(c1, c2):
        if c1 < 0 or c1 >= p1 or c2 < 0 or c2 >= p2 or (c1 == 0 and c2 == 0):
            return None
        return c1 + p1 * c2 - 1

    vars_list = []
    pair_to_var = [[-1] * 63 for _ in range(63)]
    for u in range(63):
        a1, a2 = to_bi(u)
        for v in range(u + 1, 63):
            b1, b2 = to_bi(v)
            k = from_bi(a1 + b1 - 1 + d1, a2 + b2 - 1 + d2)
            if k is not None:
                idx = len(vars_list)
                vars_list.append((u, v, k))
                pair_to_var[u][v] = idx
                pair_to_var[v][u] = idx
    n_vars = len(vars_list)
    assert n_vars > 0

    eq_rows = []
    for x in range(63):
        for y in range(x + 1, 63):
            for z in range(y + 1, 63):
                tmap = {}
                for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                    v_bc = pair_to_var[b][c]
                    if v_bc != -1:
                        k = vars_list[v_bc][2]
                        mask = h_base[a][k]
                        while mask:
                            lsb = mask & -mask
                            t = lsb.bit_length() - 1
                            mask ^= lsb
                            tmap[t] = tmap.get(t, 0) ^ (1 << v_bc)
                for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                    mask = h_base[a][b]
                    while mask:
                        lsb = mask & -mask
                        mid = lsb.bit_length() - 1
                        mask ^= lsb
                        if mid != c:
                            v_mc = pair_to_var[mid][c]
                            if v_mc != -1:
                                k = vars_list[v_mc][2]
                                tmap[k] = tmap.get(k, 0) ^ (1 << v_mc)
                for t in sorted(tmap):
                    if tmap[t]:
                        eq_rows.append(tmap[t])

    # Exact RREF matching L1633-1681
    erows, epivs = rref_gf2(eq_rows, n_vars)
    epiv_set = set(epivs)
    free_cols = [c for c in range(n_vars) if c not in epiv_set]
    z2_basis = []
    for fc in free_cols:
        vb = 1 << fc
        for ri, pc in enumerate(epivs):
            if (erows[ri] >> fc) & 1:
                vb |= 1 << pc
        z2_basis.append(vb)

    b2_rows = []
    for s in range(63):
        sa1, sa2 = to_bi(s)
        t = from_bi(sa1 + d1, sa2 + d2)
        if t is not None:
            cb = 0
            for v_i, (u, v, k) in enumerate(vars_list):
                coeff = 0
                if u == s and t != v:
                    coeff ^= (h_base[t][v] >> k) & 1
                if v == s and u != t:
                    coeff ^= (h_base[u][t] >> k) & 1
                if t == k:
                    coeff ^= (h_base[u][v] >> s) & 1
                if coeff:
                    cb |= 1 << v_i
            if cb:
                b2_rows.append(cb)

    span_rows, span_col_list = rref_gf2(b2_rows, n_vars)
    span_pivs = list(enumerate(span_col_list))
    h2_vecs = []
    for zb in z2_basis:
        rem = zb
        for ri, ci in span_pivs:
            if (rem >> ci) & 1:
                rem ^= span_rows[ri]
        if rem != 0:
            # Find lowest set bit column exactly as (0..n_vars).find(...) in Rust!
            new_c = (rem & -rem).bit_length() - 1
            h2_vecs.append(rem)
            new_r = len(span_rows)
            for rr in range(new_r):
                if (span_rows[rr] >> new_c) & 1:
                    span_rows[rr] ^= rem
            span_rows.append(rem)
            span_pivs.append((new_r, new_c))

    candidates = {}
    for i, v in enumerate(h2_vecs):
        candidates[i] = v
    cand_cnt = len(h2_vecs)
    for i, zb in enumerate(z2_basis):
        if zb not in h2_vecs and cand_cnt < 4:
            candidates[10 + i] = zb
            cand_cnt += 1

    cbits = candidates[tag_id]
    return [vars_list[vi] for vi in range(n_vars) if (cbits >> vi) & 1]

def build_h3_coupled_family(cert_client: FastCertClient, ledger_inv_by_id: dict):
    # Exact reproduction of src/triality_fano_d63_d127.rs:L2123-2435 for the 6 target IDs
    targets = {
        "H3I(1,1,4)_W+16_g0_Der69_2Cl69": (1, 1, 4, False, 16, 0),
        "H3I(1,2,3)_W+10_g0_Der69_2Cl69": (1, 2, 3, False, 10, 0),
        "H3I(1,2,3)_W+6_g0_Der69_2Cl69": (1, 2, 3, False, 6, 0),
        "H3Pi(1,2,3)_W+10_g0_Der69_2Cl69": (1, 2, 3, True, 10, 0),
        "H3Pi(1,3,2)_W+6_g1_Der69_2Cl69": (1, 3, 2, True, 6, 1),
        "H3Pi(1,4,1)_W+16_g0_Der69_2Cl69": (1, 4, 1, True, 16, 0),
    }
    results = {}
    configs = sorted({(v[0], v[1], v[2], v[3]) for v in targets.values()})
    for m1, m2, m3, split_pi12 in configs:
        p1, p2, p3 = 1 << m1, 1 << m2, 1 << m3
        def to_tri(u):
            idx = u + 1
            return (idx % p1, (idx // p1) % p2, idx // (p1 * p2))
        def from_tri(c1, c2, c3):
            if c1 < 0 or c1 >= p1 or c2 < 0 or c2 >= p2 or c3 < 0 or c3 >= p3:
                return None
            if c1 == 0 and c2 == 0 and c3 == 0:
                return None
            return c1 + p1 * c2 + p1 * p2 * c3 - 1

        h3_base = [[0] * 63 for _ in range(63)]
        gram_pairs = [(0, 1), (1, 0), (2, 2)] if split_pi12 else [(0, 0), (1, 1), (2, 2)]
        tris = [to_tri(u) for u in range(63)]
        for u in range(63):
            au = tris[u]
            for v in range(u + 1, 63):
                av = tris[v]
                out = 0
                for ia, ib in gram_pairs:
                    if au[ia] > 0 and av[ib] > 0:
                        du = list(au)
                        dv = list(av)
                        du[ia] -= 1
                        dv[ib] -= 1
                        if (du[0] & dv[0]) == 0 and (du[1] & dv[1]) == 0 and (du[2] & dv[2]) == 0:
                            k = from_tri(du[0] + dv[0], du[1] + dv[1], du[2] + dv[2])
                            if k is not None:
                                out ^= 1 << k
                h3_base[u][v] = out
                h3_base[v][u] = out

        base_q = cert_client.query("FAST", "h3_base", 63, h3_base)
        base_sig = (base_q["dim_der"], base_q["two_closure_dim"], base_q["ad_min"], base_q["ad_max"], base_q["sq0"], base_q["sand"])

        deg_out = []
        par_tag = []
        for a1, a2, a3 in tris:
            deg_out.append(a1 + a2 + a3 - 2)
            if not split_pi12:
                par_tag.append((a1 & 1) | ((a2 & 1) << 1) | ((a3 & 1) << 2))
            else:
                par_tag.append(((a1 + a2) & 1) | ((a3 & 1) << 1))
        min_deg, max_deg = min(deg_out), max(deg_out)
        n_par = 4 if split_pi12 else 8

        want_w = {v[4] for v in targets.values() if (v[0], v[1], v[2], v[3]) == (m1, m2, m3, split_pi12)}
        for eps in range(n_par):
            for w_deg in sorted(want_w):
                vars_list = []
                uv_vars = [[[] for _ in range(63)] for _ in range(63)]
                for u in range(63):
                    for v in range(u + 1, 63):
                        tp = par_tag[u] ^ par_tag[v] ^ eps
                        td = deg_out[u] + deg_out[v] + w_deg
                        if td < min_deg or td > max_deg:
                            continue
                        for k in range(63):
                            if deg_out[k] == td and par_tag[k] == tp:
                                vi = len(vars_list)
                                vars_list.append((u, v, k))
                                uv_vars[u][v].append((vi, k))
                                uv_vars[v][u].append((vi, k))
                n_vars = len(vars_list)
                if n_vars == 0 or n_vars > 700:
                    continue

                b2_rows = []
                for s in range(63):
                    tp = par_tag[s] ^ eps
                    td = deg_out[s] + w_deg
                    for t in range(63):
                        if deg_out[t] == td and par_tag[t] == tp:
                            cb = 0
                            for vi, (u, v, k) in enumerate(vars_list):
                                coeff = 0
                                if u == s and t != v:
                                    coeff ^= (h3_base[t][v] >> k) & 1
                                if v == s and u != t:
                                    coeff ^= (h3_base[u][t] >> k) & 1
                                if t == k:
                                    coeff ^= (h3_base[u][v] >> s) & 1
                                if coeff:
                                    cb |= 1 << vi
                            if cb:
                                b2_rows.append(cb)
                b2_rref, b2_cols = rref_gf2(b2_rows, n_vars)
                if len(b2_rref) == n_vars:
                    continue

                eq_rows = []
                for x in range(63):
                    for y in range(x + 1, 63):
                        for z in range(y + 1, 63):
                            tmap = {}
                            for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
                                for vi, k in uv_vars[b][c]:
                                    mask = h3_base[a][k]
                                    while mask:
                                        lsb = mask & -mask
                                        t = lsb.bit_length() - 1
                                        mask ^= lsb
                                        tmap[t] = tmap.get(t, 0) ^ (1 << vi)
                                m_ab = h3_base[a][b]
                                while m_ab:
                                    lsb = m_ab & -m_ab
                                    mid = lsb.bit_length() - 1
                                    m_ab ^= lsb
                                    if mid != c:
                                        for vi, k in uv_vars[mid][c]:
                                            tmap[k] = tmap.get(k, 0) ^ (1 << vi)
                            for t in sorted(tmap):
                                if tmap[t]:
                                    eq_rows.append(tmap[t])

                erows, epivs = rref_gf2(eq_rows, n_vars)
                z2_dim = n_vars - len(epivs)
                if z2_dim <= len(b2_rref):
                    continue
                epiv_set = set(epivs)
                free_cols = [c for c in range(n_vars) if c not in epiv_set]
                z2_basis = []
                for fc in free_cols:
                    vb = 1 << fc
                    for ri, pc in enumerate(epivs):
                        if (erows[ri] >> fc) & 1:
                            vb |= 1 << pc
                    z2_basis.append(vb)

                span_rows = b2_rref[:]
                span_pivs = list(enumerate(b2_cols))
                h2_vecs = []
                for zb in z2_basis:
                    rem = zb
                    for ri, ci in span_pivs:
                        if (rem >> ci) & 1:
                            rem ^= span_rows[ri]
                    if rem != 0:
                        nc = (rem & -rem).bit_length() - 1
                        h2_vecs.append(rem)
                        nr = len(span_rows)
                        for rr in range(nr):
                            if (span_rows[rr] >> nc) & 1:
                                span_rows[rr] ^= rem
                        span_rows.append(rem)
                        span_pivs.append((nr, nc))

                seen_def = {base_sig}
                prefix = "H3Pi" if split_pi12 else "H3I"
                for gi, cbits in enumerate(h2_vecs):
                    g_def = [row[:] for row in h3_base]
                    for vi in range(n_vars):
                        if (cbits >> vi) & 1:
                            u, v, k = vars_list[vi]
                            g_def[u][v] ^= 1 << k
                            g_def[v][u] ^= 1 << k
                    q = cert_client.query("FAST", f"cand_{eps}_{w_deg}_{gi}", 63, g_def)
                    if not q["is_simple"]:
                        continue
                    sig = (q["dim_der"], q["two_closure_dim"], q["ad_min"], q["ad_max"], q["sq0"], q["sand"])
                    if sig not in seen_def:
                        seen_def.add(sig)
                        nm = f"{prefix}({m1},{m2},{m3})_W+{w_deg}_g{gi}_Der{q['dim_der']}_2Cl{q['two_closure_dim']}"
                        if nm in targets:
                            # Prefer exact match against 2535 ledger inv27 if multiple eps hit
                            linv = ledger_inv_by_id.get(nm, {})
                            if nm not in results or (
                                linv.get("ad_min") == q["ad_min"] and linv.get("ad_max") == q["ad_max"]
                            ):
                                results[nm] = (63, g_def)
    missing_h3 = set(targets) - set(results)
    if missing_h3:
        raise RuntimeError(f"Missing H3I/H3Pi targets: {sorted(missing_h3)}")
    return results

# ==============================================================================
# M4: JURMAN BI-ZASSENHAUS & WEISFEILER-KAC wk(3; alpha) OVER GF(8)
# ==============================================================================

def build_jurman_b(g_param: int, h_param: int):
    # Exact reproduction of ProceduralJurmanBiZassenhaus (bizassenhaus_kap34_chevalley.rs:L167-281)
    k_val = 1 << (g_param + h_param)
    m = k_val - 1
    d = 2 * m
    eta = (1 << g_param) - 1
    max_deg = m - 2

    def binom_mod2(top: int, a: int) -> int:
        if a < 0 or top < 0 or a > top:
            return 0
        return 1 if (a & top) == a else 0

    br = [[0] * d for _ in range(d)]
    for u in range(d):
        s = u // m
        i = (u % m) - 1
        for v in range(u + 1, d):
            t = v // m
            j = (v % m) - 1
            st = s & t
            out = i + j + st * (1 - eta)
            if out < -1 or out > max_deg:
                continue
            top = out + 1
            coeff = binom_mod2(top, i + 1) ^ binom_mod2(top, j + 1)
            if coeff != 0:
                w_idx = (s ^ t) * m + (out + 1)
                br[u][v] = 1 << w_idx
                br[v][u] = 1 << w_idx
    return d, br

def build_res_gf8_wk3_alpha():
    # Exact reproduction of build_contragredient_over_f (contragredient_and_outer_descent.rs:L629-910)
    # over GF(8) = GF(2)[x]/(x^3 + x + 1) with a = 2 (alpha) and A = [[0,a,0],[a,0,1],[0,1,0]]
    poly = 0b1011
    f_mul = [[poly_mul_mod_gf2(a, b, poly, 3) for b in range(8)] for a in range(8)]
    f_inv = [0] * 8
    for a in range(1, 8):
        for b in range(1, 8):
            if f_mul[a][b] == 1:
                f_inv[a] = b

    n = 3
    a_val = 2
    a_mat = [[0, a_val, 0], [a_val, 0, 1], [0, 1, 0]]
    deg_dims = [0] * 16
    deg_wts = [[[0] * 4 for _ in range(16)] for _ in range(16)]
    wd_i = [[0] * 16 for _ in range(16)]
    wd_u = [[0] * 16 for _ in range(16)]
    d_op = {}
    ad_e = {}

    deg_dims[1] = n
    for i in range(n):
        deg_wts[1][i][i] = 1

    deg = 1
    while deg < 14:
        prev_dim = deg_dims[deg]
        if prev_dim == 0:
            break
        vec_len = n * prev_dim
        cand_phi = [[None] * prev_dim for _ in range(n)]
        piv_row = [[0] * 64 for _ in range(64)]
        piv_comb = [[0] * 16 for _ in range(64)]
        has_piv = [False] * 64
        basis_phis = [[0] * 64 for _ in range(16)]
        new_dim = 0

        for i in range(n):
            for b in range(prev_dim):
                phi = [0] * 64
                if deg == 1:
                    j = b
                    if i != j:
                        phi[i * prev_dim + j] ^= a_mat[i][j]
                        phi[j * prev_dim + i] ^= a_mat[j][i]
                else:
                    pair_ib = 0
                    for r in range(n):
                        if deg_wts[deg][b][r] & 1:
                            pair_ib ^= a_mat[i][r]
                    phi[i * prev_dim + b] ^= pair_ib
                    for k in range(n):
                        for u in range(deg_dims[deg - 1]):
                            c1 = d_op.get((deg, k, b, u), 0)
                            if c1:
                                for v in range(prev_dim):
                                    c2 = ad_e.get((deg - 1, i, u, v), 0)
                                    if c2:
                                        phi[k * prev_dim + v] ^= f_mul[c1][c2]
                cand_phi[i][b] = phi[:vec_len]
                v = phi[:vec_len]
                for col in range(vec_len):
                    if has_piv[col] and v[col] != 0:
                        fac = v[col]
                        for c in range(col, vec_len):
                            v[c] ^= f_mul[fac][piv_row[col][c]]
                pc = next((c for c in range(vec_len) if v[c] != 0), None)
                if pc is not None:
                    b_new = new_dim
                    new_dim += 1
                    basis_phis[b_new][:vec_len] = phi[:vec_len]
                    for r in range(n):
                        deg_wts[deg + 1][b_new][r] = deg_wts[deg][b][r] + (1 if r == i else 0)
                    wd_i[deg + 1][b_new] = i
                    wd_u[deg + 1][b_new] = b

                    v2 = phi[:vec_len]
                    cb = [0] * 16
                    cb[b_new] = 1
                    for col in range(vec_len):
                        if has_piv[col] and v2[col] != 0:
                            fac = v2[col]
                            for c in range(col, vec_len):
                                v2[c] ^= f_mul[fac][piv_row[col][c]]
                            for t in range(b_new + 1):
                                cb[t] ^= f_mul[fac][piv_comb[col][t]]
                    inv = f_inv[v2[pc]]
                    for c in range(vec_len):
                        piv_row[pc][c] = f_mul[v2[c]][inv]
                    for t in range(b_new + 1):
                        piv_comb[pc][t] = f_mul[cb[t]][inv]
                    has_piv[pc] = True

        if new_dim == 0:
            break
        deg_dims[deg + 1] = new_dim
        for k in range(n):
            for b in range(new_dim):
                for u in range(prev_dim):
                    d_op[(deg + 1, k, b, u)] = basis_phis[b][k * prev_dim + u]
        for i in range(n):
            for b in range(prev_dim):
                v = cand_phi[i][b][:]
                coords = [0] * 16
                for col in range(vec_len):
                    if has_piv[col] and v[col] != 0:
                        fac = v[col]
                        for c in range(col, vec_len):
                            v[c] ^= f_mul[fac][piv_row[col][c]]
                        for t in range(new_dim):
                            coords[t] ^= f_mul[fac][piv_comb[col][t]]
                for t in range(new_dim):
                    ad_e[(deg, i, b, t)] = coords[t]
        deg += 1

    max_deg = deg
    pos_off = [0] * 16
    p_deg, p_loc, p_wdi, p_wdu, p_wt = [], [], [], [], []
    for dg in range(1, max_deg + 1):
        pos_off[dg] = len(p_deg)
        for b in range(deg_dims[dg]):
            p_deg.append(dg)
            p_loc.append(b)
            p_wdi.append(0 if dg == 1 else wd_i[dg][b])
            p_wdu.append(b if dg == 1 else wd_u[dg][b])
            p_wt.append(deg_wts[dg][b][:])
    p_cnt = len(p_deg)
    tot = 2 * p_cnt + n
    br_f = [[[0] * tot for _ in range(tot)] for _ in range(tot)]

    for i in range(n):
        hi = 2 * p_cnt + i
        for p in range(p_cnt):
            c = 0
            for r in range(n):
                if p_wt[p][r] & 1:
                    c ^= a_mat[i][r]
            if c:
                br_f[hi][p][p] = c
                br_f[p][hi][p] = c
                br_f[hi][p_cnt + p][p_cnt + p] = c
                br_f[p_cnt + p][hi][p_cnt + p] = c

    for p in range(p_cnt):
        if p_deg[p] == 1:
            i = p_loc[p]
            for q in range(p_cnt):
                dq, lq = p_deg[q], p_loc[q]
                if dq < max_deg:
                    base = pos_off[dq + 1]
                    for t in range(deg_dims[dq + 1]):
                        br_f[p][q][base + t] ^= ad_e.get((dq, i, lq, t), 0)
        else:
            ei = pos_off[1] + p_wdi[p]
            u = pos_off[p_deg[p] - 1] + p_wdu[p]
            for q in range(p_cnt):
                row_out = [0] * tot
                for m_i in range(tot):
                    c1 = br_f[u][q][m_i]
                    c2 = br_f[ei][q][m_i]
                    if c1:
                        for t in range(tot):
                            row_out[t] ^= f_mul[c1][br_f[ei][m_i][t]]
                    if c2:
                        for t in range(tot):
                            row_out[t] ^= f_mul[c2][br_f[u][m_i][t]]
                br_f[p][q] = row_out

    for p in range(p_cnt):
        for q in range(p_cnt):
            for t in range(p_cnt):
                br_f[p_cnt + p][p_cnt + q][p_cnt + t] = br_f[p][q][t]

    for p in range(p_cnt):
        yp = p_cnt + p
        if p_deg[p] == 1:
            k = p_loc[p]
            for q in range(p_cnt):
                dq, lq = p_deg[q], p_loc[q]
                if dq == 1:
                    if k == lq:
                        br_f[yp][q][2 * p_cnt + k] = 1
                        br_f[q][yp][2 * p_cnt + k] = 1
                else:
                    base = pos_off[dq - 1]
                    for t in range(deg_dims[dq - 1]):
                        val = d_op.get((dq, k, lq, t), 0)
                        br_f[yp][q][base + t] ^= val
                        br_f[q][yp][base + t] ^= val
        else:
            fi = p_cnt + pos_off[1] + p_wdi[p]
            yu = p_cnt + pos_off[p_deg[p] - 1] + p_wdu[p]
            for q in range(p_cnt):
                row_out = [0] * tot
                for m_i in range(tot):
                    c1 = br_f[yu][q][m_i]
                    c2 = br_f[fi][q][m_i]
                    if c1:
                        for t in range(tot):
                            row_out[t] ^= f_mul[c1][br_f[fi][m_i][t]]
                    if c2:
                        for t in range(tot):
                            row_out[t] ^= f_mul[c2][br_f[yu][m_i][t]]
                for t in range(tot):
                    br_f[yp][q][t] = row_out[t]
                    br_f[q][yp][t] = row_out[t]

    # Weil restrict tot-dim GF(8) algebra directly to 3*tot-dim GF(2) algebra, then extract simple core (51 -> 48)!
    d_gf2 = tot * 3
    br_gf2 = [[0] * d_gf2 for _ in range(d_gf2)]
    for x in range(tot):
        for y in range(x + 1, tot):
            for rx in range(3):
                ix = x * 3 + rx
                for ry in range(3):
                    iy = y * 3 + ry
                    fac = f_mul[1 << rx][1 << ry]
                    out = 0
                    for z in range(tot):
                        cz = br_f[x][y][z]
                        if cz:
                            prod = f_mul[cz][fac]
                            for rz in range(3):
                                if (prod >> rz) & 1:
                                    out |= 1 << (z * 3 + rz)
                    br_gf2[ix][iy] = out
                    br_gf2[iy][ix] = out
    return extract_simple_core(br_gf2, d_gf2)

# ==============================================================================
# M5 & M6: PERICONTACT / ODD-LAPLACIAN & Z/3Z BROWN-MELIKYAN CONSTRUCTORS
# ==============================================================================

def build_po_or_sle_core(n: int, heights: list, a_param: int, b_param: int, tau_zero_only: bool):
    # Exact reproduction of src/bglls_indigenous_desup.rs:L1633-1795
    nv = 2 * n + 1
    assert len(heights) == nv
    s_arr = [1 << h for h in heights]
    strides = []
    n_mon = 1
    for sv in s_arr:
        strides.append(n_mon)
        n_mon *= sv

    eq_rows = []
    op_rows = [0] * n_mon
    exps = []
    eqvs = []
    for m in range(n_mon):
        t = m
        e = []
        for i in range(nv):
            e.append(t % s_arr[i])
            t //= s_arr[i]
        exps.append(e)
        eqv = 0
        for i in range(1, n + 1):
            eqv ^= e[i] & 1
        eqvs.append(eqv)
        if tau_zero_only and e[0] > 0:
            eq_rows.append(1 << m)
            continue
        if e[0] > 0 and ((b_param ^ (a_param & eqv)) & 1) != 0:
            e[0] -= 1
            mr = sum(e[i] * strides[i] for i in range(nv))
            e[0] += 1
            op_rows[mr] ^= 1 << m
        if a_param != 0:
            for k in range(1, n + 1):
                if e[k] > 0 and e[n + k] > 0:
                    e[k] -= 1
                    e[n + k] -= 1
                    mr = sum(e[i] * strides[i] for i in range(nv))
                    e[k] += 1
                    e[n + k] += 1
                    op_rows[mr] ^= 1 << m

    eq_rows.extend(r for r in op_rows if r != 0)
    krows, kpivs = nullspace_gf2(eq_rows, n_mon)
    bdim = len(krows)

    def add_prod(x1, x2) -> int:
        mr = 0
        for i in range(nv):
            if (x1[i] & x2[i]) != 0 or (x1[i] + x2[i] >= s_arr[i]):
                return 0
            mr += (x1[i] + x2[i]) * strides[i]
        return 1 << mr

    # Precompute ambient monomial brackets for fast subspace evaluation
    supp = [[idx for idx in range(n_mon) if (kr >> idx) & 1] for kr in krows]
    used_mons = sorted({idx for s_l in supp for idx in s_l})
    mon_br = {}
    for idx_a, m1 in enumerate(used_mons):
        e1 = exps[m1][:]
        eq1 = eqvs[m1]
        for m2 in used_mons[idx_a + 1:]:
            e2 = exps[m2][:]
            eq2 = eqvs[m2]
            cm = 0
            if e1[0] > 0 and (1 ^ eq2) != 0:
                e1[0] -= 1
                cm ^= add_prod(e1, e2)
                e1[0] += 1
            if e2[0] > 0 and (1 ^ eq1) != 0:
                e2[0] -= 1
                cm ^= add_prod(e1, e2)
                e2[0] += 1
            for k in range(1, n + 1):
                if e1[k] > 0 and e2[n + k] > 0:
                    e1[k] -= 1
                    e2[n + k] -= 1
                    cm ^= add_prod(e1, e2)
                    e1[k] += 1
                    e2[n + k] += 1
                if e1[n + k] > 0 and e2[k] > 0:
                    e1[n + k] -= 1
                    e2[k] -= 1
                    cm ^= add_prod(e1, e2)
                    e1[n + k] += 1
                    e2[k] += 1
            if cm:
                mon_br[(m1, m2)] = cm
                mon_br[(m2, m1)] = cm

    sub_br = [[0] * bdim for _ in range(bdim)]
    for a in range(bdim):
        sa = supp[a]
        for b in range(a + 1, bdim):
            sb = supp[b]
            acc = 0
            for m1 in sa:
                for m2 in sb:
                    if m1 != m2:
                        acc ^= mon_br.get((m1, m2), 0)
            c_mask = project_onto_rref(acc, krows, kpivs)
            sub_br[a][b] = c_mask
            sub_br[b][a] = c_mask
    return extract_simple_core(sub_br, bdim)

def build_brown_melikyan_core(n4: int, n5: int):
    # Exact reproduction of src/bglls_indigenous_desup.rs:L1530-1628
    s0 = 1 << n4
    s1 = 1 << n5
    nm = s0 * s1
    dtot = 4 * nm
    br = [[0] * dtot for _ in range(dtot)]

    def mul2(a1, b1, a2, b2):
        if (a1 & a2) != 0 or (b1 & b2) != 0 or (a1 + a2 >= s0) or (b1 + b2 >= s1):
            return None
        return (a1 + a2) + (b1 + b2) * s0

    def set_sym(i, j, mask):
        br[i][j] = mask
        br[j][i] = mask

    for m1 in range(nm):
        a1, b1 = m1 % s0, m1 // s0
        for p1 in range(2):
            i = m1 * 2 + p1
            for m2 in range(nm):
                a2, b2 = m2 % s0, m2 // s0
                for p2 in range(2):
                    j = m2 * 2 + p2
                    if j <= i:
                        continue
                    res = 0
                    if (p1 == 0 and a2 > 0) or (p1 == 1 and b2 > 0):
                        da2 = a2 - (1 if p1 == 0 else 0)
                        db2 = b2 - (1 if p1 == 1 else 0)
                        mr = mul2(a1, b1, da2, db2)
                        if mr is not None:
                            res ^= 1 << (mr * 2 + p2)
                    if (p2 == 0 and a1 > 0) or (p2 == 1 and b1 > 0):
                        da1 = a1 - (1 if p2 == 0 else 0)
                        db1 = b1 - (1 if p2 == 1 else 0)
                        mr = mul2(a2, b2, da1, db1)
                        if mr is not None:
                            res ^= 1 << (mr * 2 + p1)
                    set_sym(i, j, res)
            for m2 in range(nm):
                a2, b2 = m2 % s0, m2 // s0
                r_div = 0
                r_fn = 0
                if (p1 == 0 and a2 > 0) or (p1 == 1 and b2 > 0):
                    da2 = a2 - (1 if p1 == 0 else 0)
                    db2 = b2 - (1 if p1 == 1 else 0)
                    mr = mul2(a1, b1, da2, db2)
                    if mr is not None:
                        r_div ^= 1 << (2 * nm + mr)
                        r_fn ^= 1 << (3 * nm + mr)
                if (p1 == 0 and a1 > 0) or (p1 == 1 and b1 > 0):
                    v1 = a1 - (1 if p1 == 0 else 0)
                    w1 = b1 - (1 if p1 == 1 else 0)
                    mr = mul2(v1, w1, a2, b2)
                    if mr is not None:
                        r_div ^= 1 << (2 * nm + mr)
                set_sym(i, 2 * nm + m2, r_div)
                set_sym(i, 3 * nm + m2, r_fn)

    for m1 in range(nm):
        a1, b1 = m1 % s0, m1 // s0
        for m2 in range(nm):
            a2, b2 = m2 % s0, m2 // s0
            res = 0
            if b2 > 0:
                mr = mul2(a1, b1, a2, b2 - 1)
                if mr is not None:
                    res ^= 1 << (mr * 2)
            if a2 > 0:
                mr = mul2(a1, b1, a2 - 1, b2)
                if mr is not None:
                    res ^= 1 << (mr * 2 + 1)
            set_sym(2 * nm + m1, 3 * nm + m2, res)
        for m2 in range(m1 + 1, nm):
            a2, b2 = m2 % s0, m2 // s0
            res = 0
            if a1 > 0 and b2 > 0:
                mr = mul2(a1 - 1, b1, a2, b2 - 1)
                if mr is not None:
                    res ^= 1 << (2 * nm + mr)
            if b1 > 0 and a2 > 0:
                mr = mul2(a1, b1 - 1, a2 - 1, b2)
                if mr is not None:
                    res ^= 1 << (2 * nm + mr)
            set_sym(3 * nm + m1, 3 * nm + m2, res)

    return extract_simple_core(br, dtot)

# ==============================================================================
# MAIN BUILD, CHECKPOINT, CERTIFICATION & DISCOVERIES CROSS-CHECK
# ==============================================================================

def main():
    t0 = time.time()
    audit = json.loads(Path("citf_d33_to_63_census_audit.json").read_text(encoding="utf-8"))
    target_107 = {r["id"]: r["d"] for r in audit["records"]}
    assert len(target_107) == 107, f"Expected 107 targets, found {len(target_107)}"

    # Load 2535 ledger inv27 map for cross-validation
    ledger_inv = {}
    p_led = Path("discoveries/gl_global_canonical_orbit_ledger_2535.json")
    if p_led.exists():
        lobj = json.loads(p_led.read_text(encoding="utf-8"))
        lrecs = lobj if isinstance(lobj, list) else next((v for v in lobj.values() if isinstance(v, list)), [])
        for r in lrecs:
            if isinstance(r, dict) and r.get("id"):
                ledger_inv[r["id"]] = r.get("inv27") or r

    ckpt = {}
    if CKPT_PATH.exists():
        try:
            ckpt = json.loads(CKPT_PATH.read_text(encoding="utf-8"))
            print(f"[RESUME] Loaded {len(ckpt)} pre-certified canonical records from {CKPT_PATH}")
        except Exception:
            ckpt = {}

    cert = FastCertClient(CERT_BIN)
    quarantined = []

    # Build H2 BiW / Cross caches lazily
    h2_bases = {}
    h2_flips_cache = {}
    def get_h2_biw(m1, m2, d1, d2, tag):
        if (m1, m2) not in h2_bases:
            h2_bases[(m1, m2)] = build_h2_phi1_le_base(m1, m2)
        key = (m1, m2, d1, d2, tag)
        if key not in h2_flips_cache:
            h2_flips_cache[key] = solve_h2_biw_cocycle_flips(h2_bases[(m1, m2)], m1, m2, d1, d2, tag)
        br = [row[:] for row in h2_bases[(m1, m2)]]
        for u, v, k in h2_flips_cache[key]:
            br[u][v] ^= 1 << k
            br[v][u] ^= 1 << k
        return 63, br

    def get_h2_cross(m1, m2, d1a, d2a, ida, d1b, d2b, idb):
        if (m1, m2) not in h2_bases:
            h2_bases[(m1, m2)] = build_h2_phi1_le_base(m1, m2)
        for key in ((m1, m2, d1a, d2a, ida), (m1, m2, d1b, d2b, idb)):
            if key not in h2_flips_cache:
                h2_flips_cache[key] = solve_h2_biw_cocycle_flips(h2_bases[(m1, m2)], *key)
        br = [row[:] for row in h2_bases[(m1, m2)]]
        for u, v, k in h2_flips_cache[(m1, m2, d1a, d2a, ida)] + h2_flips_cache[(m1, m2, d1b, d2b, idb)]:
            br[u][v] ^= 1 << k
            br[v][u] ^= 1 << k
        return 63, br

    h3_coupled_cache = {}
    def get_h3_coupled(rec_id):
        if not h3_coupled_cache:
            h3_coupled_cache.update(build_h3_coupled_family(cert, ledger_inv))
        return h3_coupled_cache[rec_id]

    # Master specification list: (id, expected_d, expected_centroid, mechanism, origin, aliases, builder_thunk)
    specs = [
        # --- 5 NEWLY DISCOVERED / DE-ALIASED SIMPLE LA_2(GF(2)) STRATA (d=31, d=63) ---
        ("d31_20_CITF_Contact_K5_1pow5", 31, 1, "M2_DividedPower_Cartan_WSHK",
         "5-variable Darboux Contact K(5; (1,1,1,1; 1))' over GF(2) (restricted: Der=32, 2Cl=31)",
         ["CITF_d31_Contact_K5_1pow5"],
         lambda: build_contact_k5_derived([1, 1, 1, 1, 1])),
        ("CITF_d63_Contact_K5_1111_z2", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "5-variable Darboux Contact K(5; (1,1,1,1; 2))' over GF(2) (z-height 2: Der=65, 2Cl=64, N_L(U1)=58)",
         ["K(5;(1,1,1,1,2)_prime)_d63"],
         lambda: build_contact_k5_derived([1, 1, 1, 1, 2])),
        ("CITF_d63_Contact_K5_1211_z1", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "5-variable Darboux Contact K(5; (1,2,1,1; 1))' over GF(2) (x2-height 2: Der=65, 2Cl=64, N_L(U1)=56)",
         [],
         lambda: build_contact_k5_derived([1, 2, 1, 1, 1])),
        ("CITF_d63_Res_GF8_oI_prime_7", 63, 3, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(8)/GF(2)}(o_I'(7)) via x^3+x+1 (3 * 21 = 63, Der=81, Centroid=3)",
         [],
         lambda: weil_restrict_gf2m(*build_oI_prime(7), 3)[:2]),
        ("CITF_d63_Res_GF512_W1_prime_3", 63, 9, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(512)/GF(2)}(W(1; 3)') via x^9+x^4+1 (9 * 7 = 63, Der=90, Centroid=9)",
         [],
         lambda: weil_restrict_gf2m(*build_witt([3], derived=True), 9)[:2]),

        # --- d = 34 (3 target IDs) ---
        ("psl_6_GF2_d34", 34, 1, "M1_Quotient_Classical_Kaplansky",
         "Projective special linear quotient sl_6(GF(2)) / <I_6>",
         ["Chev_A5_prime_psl6_d34"],
         lambda: build_psl_gf2(6)),
        ("psu_6_GF2_d34", 34, 1, "M1_Quotient_Classical_Kaplansky",
         "Steinberg unitary quotient su_6(GF(4)/GF(2)) / <I_6>",
         [],
         lambda: build_psu_gf2(6)),

        # --- d = 36 (2 target IDs) ---
        ("Kap_4_1(6)_d36", 36, 1, "M1_Quotient_Classical_Kaplansky",
         "Kaplansky Kap_4 Arf-1 quadric Lie algebra on {u in GF(2)^6 : Q_1(u) = 1}",
         [],
         build_kap4_arf1_d36),
        ("o_I_prime(9)_d36", 36, 1, "M1_Quotient_Classical_Kaplansky",
         "Zero-diagonal symmetric orthogonal Lie algebra o_I'(9) over GF(2)",
         [],
         lambda: build_oI_prime(9)),

        # --- d = 42 (2 target IDs) ---
        ("BGLLS-GAL-046", 42, 3, "M6_Z3_Brown_Melikyan",
         "Res_{GF(8)/GF(2)}(me_prime(5; 1^3, 1, 1)) (3 * 14 = 42, Der=60)",
         [],
         lambda: weil_restrict_gf2m(*build_brown_melikyan_core(1, 1), 3)[:2]),
        ("Res_GF8_Jurman_B(2,1)_d42", 42, 3, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(8)/GF(2)}(Jurman B(2, 1)) (3 * 14 = 42, Der=54)",
         [],
         lambda: weil_restrict_gf2m(*build_jurman_b(2, 1), 3)[:2]),

        # --- d = 44 (1 target ID) ---
        ("Chev_D5_prime_d44", 44, 1, "M1_Quotient_Classical_Kaplansky",
         "Chevalley orthogonal derived simple core [so_10^+(GF(2)), so_10^+(GF(2))] (~= ^2 D_5(2)'/Z)",
         [],
         build_chev_d5_prime),

        # --- d = 45 (3 target IDs) ---
        ("BGLLS-BASE-095", 45, 1, "M2_DividedPower_Cartan_WSHK",
         "Special Lie algebra svect_prime(4; 1,1,1,1) (Der=50, 2Cl=45)",
         [],
         lambda: build_svect_family(4, [1, 1, 1, 1], mode=0)),
        ("BGLLS-BASE-120", 45, 1, "M2_DividedPower_Cartan_WSHK",
         "Volume-deformed special Lie algebra svect_{1+u}_prime(4; 1,1,1,1) (Der=49, 2Cl=49)",
         [],
         lambda: build_svect_family(4, [1, 1, 1, 1], mode=1)),
        ("o_I_prime(10)_d45", 45, 1, "M1_Quotient_Classical_Kaplansky",
         "Zero-diagonal symmetric orthogonal Lie algebra o_I'(10) over GF(2)",
         [],
         lambda: build_oI_prime(10)),

        # --- d = 48 (9 target IDs) ---
        ("BGLLS-BASE-075", 48, 1, "M2_DividedPower_Cartan_WSHK",
         "Jacobson-Witt Lie algebra W(3; 2, 1, 1) over GF(2)",
         [],
         lambda: build_witt([2, 1, 1], derived=False)),
        ("BGLLS-BASE-156", 48, 1, "M2_DividedPower_Cartan_WSHK",
         "Exponential-volume special Lie algebra svect_exp0(4; 1,1,1,1) over GF(2)",
         [],
         lambda: build_svect_family(4, [1, 1, 1, 1], mode=2, exp_var=0)),
        ("BGLLS-GAL-120", 48, 3, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(8)/GF(2)}(W(2; 2, 1)) (3 * 16 = 48, Der=51)",
         [],
         lambda: weil_restrict_gf2m(*build_witt([2, 1], derived=False), 3)[:2]),
        ("BGLLS-GAL-206", 48, 2, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(4)/GF(2)}(W(3; 1, 1, 1)) (2 * 24 = 48, Der=48)",
         [],
         lambda: weil_restrict_gf2m(*build_witt([1, 1, 1], derived=False), 2)[:2]),
        ("BGLLS-GAL-340", 48, 3, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(8)/GF(2)}(svect_exp0(3; 1, 1, 1)) (3 * 16 = 48, Der=51)",
         [],
         lambda: weil_restrict_gf2m(*build_svect_family(3, [1, 1, 1], mode=2, exp_var=0), 3)[:2]),
        ("psl_7_GF2_d48", 48, 1, "M1_Quotient_Classical_Kaplansky",
         "Special linear Lie algebra sl_7(GF(2)) (Tr(I_7)=1 -> Z=0, Der=48)",
         ["Chev_A6_prime_psl7_d48"],
         lambda: build_psl_gf2(7)),
        ("psu_7_GF2_d48", 48, 1, "M1_Quotient_Classical_Kaplansky",
         "Steinberg unitary Lie algebra su_7(GF(4)/GF(2)) (Tr(I_7)=1 -> Z=0, Der=48)",
         [],
         lambda: build_psu_gf2(7)),
        ("Res_GF8_wk3_alpha_d48", 48, 3, "M4_WeilRestriction_Contragredient_Jurman",
         "Weisfeiler-Kac contragredient Res_{GF(8)/GF(2)}(wk(3; alpha)) (3 * 16 = 48, Der=51)",
         [],
         build_res_gf8_wk3_alpha),

        # --- d = 55 (1 target ID) ---
        ("Kap_3(11)_oI_prime_d55", 55, 1, "M1_Quotient_Classical_Kaplansky",
         "Kaplansky Kap_3(11) = o_I'(11) zero-diagonal symmetric matrices over GF(2)",
         [],
         lambda: build_oI_prime(11)),

        # --- d = 56 (1 target ID) ---
        ("BGLLS-GAL-047", 56, 4, "M6_Z3_Brown_Melikyan",
         "Res_{GF(16)/GF(2)}(me_prime(5; 1^3, 1, 1)) (4 * 14 = 56, Der=80)",
         [],
         lambda: weil_restrict_gf2m(*build_brown_melikyan_core(1, 1), 4)[:2]),

        # --- d = 58 (1 target ID - M5) ---
        ("BGLLS-BASE-036", 58, 1, "M5_Pericontact_OddLaplacian_Divergence",
         "Desuperized special Leitesian F_sle_prime(3; 2,1,1|3) odd-Laplacian kernel (d=58, Der=79)",
         [],
         lambda: build_po_or_sle_core(3, [1, 2, 1, 1, 1, 1, 1], 1, 0, True)),

        # --- d = 59 (1 target ID - M5) ---
        ("BGLLS-BASE-011", 59, 1, "M5_Pericontact_OddLaplacian_Divergence",
         "Desuperized pericontact kas7_po1_prime(1; 1,1,1) divergence kernel (d=59, Der=69)",
         [],
         lambda: build_po_or_sle_core(3, [1, 1, 1, 1, 1, 1, 1], 1, 1, False)),

        # --- d = 60 (3 target IDs) ---
        ("BGLLS-GAL-080", 60, 2, "M6_Z3_Brown_Melikyan",
         "Res_{GF(4)/GF(2)}(me_prime(5; 1^3, 2, 1)) (2 * 30 = 60, Der=72)",
         [],
         lambda: weil_restrict_gf2m(*build_brown_melikyan_core(2, 1), 2)[:2]),
        ("BGLLS-GAL-276", 60, 2, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(4)/GF(2)}(svect_{1+u}_prime(3; 2, 1, 1)) (2 * 30 = 60, Der=74)",
         [],
         lambda: weil_restrict_gf2m(*build_svect_family(3, [2, 1, 1], mode=1), 2)[:2]),
        ("Res_GF4_Jurman_B(2,2)_d60", 60, 2, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(4)/GF(2)}(Jurman B(2, 2)) (2 * 30 = 60, Der=74)",
         [],
         lambda: weil_restrict_gf2m(*build_jurman_b(2, 2), 2)[:2]),

        # --- d = 62 (35 target IDs) ---
        ("Alt_H6_prime_d62", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "Derived 6-variable alternating Hamiltonian H''_Pi(6; 1^6) (~= H''_Pi(4|2;1^6)^u ~= K'(5|1;1^5)^u)",
         ["H''_Pi(4|2;1^6)^u", "K'(5|1;1^5)^u"],
         lambda: build_dgrid([1, 1, 1, 1, 1, 1], symp_pairs=3, drop_top=True)),
        ("BGLLS-BASE-049", 62, 1, "M6_Z3_Brown_Melikyan",
         "Z/3Z-graded Brown-Melikyan me_prime(5; 1^3, 3, 1) over GF(2) (Der=69, 2Cl=67)",
         [],
         lambda: build_brown_melikyan_core(3, 1)),
        ("BGLLS-BASE-050", 62, 1, "M6_Z3_Brown_Melikyan",
         "Z/3Z-graded Brown-Melikyan me_prime(5; 1^3, 2, 2) over GF(2) (Der=69, 2Cl=67)",
         [],
         lambda: build_brown_melikyan_core(2, 2)),
        ("BGLLS-BASE-106", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "Volume-deformed special Lie algebra svect_{1+u}_prime(3; 3, 1, 1) (Der=70, 2Cl=67)",
         [],
         lambda: build_svect_family(3, [3, 1, 1], mode=1)),
        ("psl_8_GF2_d62", 62, 1, "M1_Quotient_Classical_Kaplansky",
         "Projective special linear quotient sl_8(GF(2)) / <I_8> (Der=63)",
         ["Chev_A7_prime_psl8_d62"],
         lambda: build_psl_gf2(8)),
        ("psu_8_GF2_d62", 62, 1, "M1_Quotient_Classical_Kaplansky",
         "Steinberg unitary quotient su_8(GF(4)/GF(2)) / <I_8> (Der=63)",
         [],
         lambda: build_psu_gf2(8)),
        ("H4_Pi4_Derived(1,1;1,3)_d62", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "4-variable derived Hamiltonian H''_Pi(4; 1, 1, 1, 3) over GF(2)",
         [],
         lambda: build_dgrid([1, 1, 1, 3], symp_pairs=2, drop_top=True)),
        ("H4_Pi4_Derived(1,1;2,2)_d62", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "4-variable derived Hamiltonian H''_Pi(4; 1, 1, 2, 2) over GF(2)",
         ["Skryabin_H4_Baseline_Undeformed_H_prime(1,1,2,2)_d62"],
         lambda: build_dgrid([1, 1, 2, 2], symp_pairs=2, drop_top=True)),
        ("H4_Pi4_Derived(1,2;1,2)_d62", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "4-variable derived Hamiltonian H''_Pi(4; 1, 2, 1, 2) over GF(2)",
         [],
         lambda: build_dgrid([1, 2, 1, 2], symp_pairs=2, drop_top=True)),
        ("Jurman_B(2,3)_d62", 62, 1, "M4_WeilRestriction_Contragredient_Jurman",
         "Jurman bi-Zassenhaus simple Lie algebra B(2, 3) over GF(2) (g_can=2)",
         [],
         lambda: build_jurman_b(2, 3)),
        ("Jurman_B(3,2)_d62", 62, 1, "M4_WeilRestriction_Contragredient_Jurman",
         "Jurman bi-Zassenhaus simple Lie algebra B(3, 2) over GF(2) (g_can=3)",
         [],
         lambda: build_jurman_b(3, 2)),
        ("Kaplansky_Kap1(6)_d62", 62, 1, "M1_Quotient_Classical_Kaplansky",
         "Kaplansky Kap_1(6) non-alternating orthogonal Poisson core I_6 on O(6; 1^6) \\ {1, tau}",
         ["Kaplansky_Kap1(6)_DerivedCore_d62"],
         lambda: build_dgrid([1, 1, 1, 1, 1, 1], symp_pairs=0, drop_top=True)),
        ("Res_GF4_K_prime_5_d62", 62, 2, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(4)/GF(2)}(K(5; 1^5)') (2 * 31 = 62, Der=64)",
         [],
         lambda: weil_restrict_gf2m(*build_contact_k5_derived([1, 1, 1, 1, 1]), 2)[:2]),
        ("Res_GF4_W1_prime_5_d62", 62, 2, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(4)/GF(2)}(W(1; 5)') (2 * 31 = 62, Der=72)",
         [],
         lambda: weil_restrict_gf2m(*build_witt([5], derived=True), 2)[:2]),
        ("s15_d62_stage15d_desuperized_simple_lie_census_055", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "2-variable derived Hamiltonian H''_Pi(2; 2, 4) over GF(2) (Der=70, 2Cl=67)",
         [],
         lambda: build_dgrid([2, 4], symp_pairs=1, drop_top=True)),
        ("s15_d62_stage15d_desuperized_simple_lie_census_056", 62, 1, "M2_DividedPower_Cartan_WSHK",
         "2-variable derived Hamiltonian H''_Pi(2; 3, 3) over GF(2) (Der=70, 2Cl=67)",
         [],
         lambda: build_dgrid([3, 3], symp_pairs=1, drop_top=True)),

        # 14 distinct non-baseline Skryabin d=62 Type-II/III deformations:
        ("Skryabin_H4_TypeIII_DegCoupled_c01_c02_c13_c23(1,1,1,3)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III Pf=0 closed 2-form c={(0,1),(0,2),(1,3),(2,3)} on heights (1,1,1,3)", [],
         lambda: build_skryabin_closed([1, 1, 1, 3], [(0, 1), (0, 2), (1, 3), (2, 3)])),
        ("Skryabin_H4_TypeIII_DegCoupled_c01_c02_c13_c23(1,1,2,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III Pf=0 closed 2-form c={(0,1),(0,2),(1,3),(2,3)} on heights (1,1,2,2)", [],
         lambda: build_skryabin_closed([1, 1, 2, 2], [(0, 1), (0, 2), (1, 3), (2, 3)])),
        ("Skryabin_H4_TypeIII_NilpA2_c02(1,1,1,3)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III nilpotent c={(0,2)} on heights (1,1,1,3)", [],
         lambda: build_skryabin_closed([1, 1, 1, 3], [(0, 2)])),
        ("Skryabin_H4_TypeIII_NilpA2_c02(1,1,2,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III nilpotent c={(0,2)} on heights (1,1,2,2)", [],
         lambda: build_skryabin_closed([1, 1, 2, 2], [(0, 2)])),
        ("Skryabin_H4_TypeIII_NilpA2_c02(1,2,1,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III nilpotent c={(0,2)} on heights (1,2,1,2)", [],
         lambda: build_skryabin_closed([1, 2, 1, 2], [(0, 2)])),
        ("Skryabin_H4_TypeIII_NilpA2_c03(1,1,1,3)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-III nilpotent c={(0,3)} on heights (1,1,1,3)", [],
         lambda: build_skryabin_closed([1, 1, 1, 3], [(0, 3)])),
        ("Skryabin_H4_TypeII_PartialRk2_Pair0_c01(1,1,2,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-II partial-rank-2 c={(0,1)} on heights (1,1,2,2)", [],
         lambda: build_skryabin_closed([1, 1, 2, 2], [(0, 1)])),
        ("Skryabin_H4_TypeII_PartialRk2_Pair0_c01(1,2,1,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-II partial-rank-2 c={(0,1)} on heights (1,2,1,2)", [],
         lambda: build_skryabin_closed([1, 2, 1, 2], [(0, 1)])),
        ("Skryabin_H4_TypeII_PartialRk2_Pair1_c23(1,1,1,3)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-II partial-rank-2 c={(2,3)} on heights (1,1,1,3)", [],
         lambda: build_skryabin_closed([1, 1, 1, 3], [(2, 3)])),
        ("Skryabin_H4_TypeII_PartialRk2_Pair1_c23(1,1,2,2)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H4 Type-II partial-rank-2 c={(2,3)} on heights (1,1,2,2)", [],
         lambda: build_skryabin_closed([1, 1, 2, 2], [(2, 3)])),
        ("Skryabin_H6_TypeIII_DegFrobRk4_c02_c14_c35_c05_c23(1,1,1,1,1,1)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H6 Type-III Pf=0 rank-4 c={(0,2),(1,4),(3,5),(0,5),(2,3)} on heights 1^6", [],
         lambda: build_skryabin_closed([1, 1, 1, 1, 1, 1], [(0, 2), (1, 4), (3, 5), (0, 5), (2, 3)])),
        ("Skryabin_H6_TypeIII_NilpA2_c02(1,1,1,1,1,1)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H6 Type-III nilpotent c={(0,2)} on heights 1^6", [],
         lambda: build_skryabin_closed([1, 1, 1, 1, 1, 1], [(0, 2)])),
        ("Skryabin_H6_TypeIII_NilpA3_c04_c12(1,1,1,1,1,1)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H6 Type-III nilpotent c={(0,4),(1,2)} on heights 1^6", [],
         lambda: build_skryabin_closed([1, 1, 1, 1, 1, 1], [(0, 4), (1, 2)])),
        ("Skryabin_H6_TypeII_PartialRk4_Pairs01(1,1,1,1,1,1)_d62", 62, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin H6 Type-II partial-rank-4 c={(0,1),(2,3)} on heights 1^6", [],
         lambda: build_skryabin_closed([1, 1, 1, 1, 1, 1], [(0, 1), (2, 3)])),

        # --- d = 63 (45 target IDs) ---
        ("CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Stage-14B CarryDiag + Alt_Kap2 Poisson algebra on (1,2;1,2) with diag_vars=[0]", [],
         lambda: build_carrydiag_alt_kap2([1, 2, 1, 2], [0])),
        ("CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Stage-14B CarryDiag + Alt_Kap2 Poisson algebra on (1,1;1,3) with diag_vars=[2]", [],
         lambda: build_carrydiag_alt_kap2([1, 1, 1, 3], [2])),
        ("Fano_H4_I4(1,1,1,3)_PG22_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Pure orthogonal non-alternating Poisson algebra I_4 on O(4; 1,1,1,3) \\ {1}",
         ["Lebedev_PureOrth_I4_h[1, 1, 1, 3]"],
         lambda: build_dgrid([1, 1, 1, 3], symp_pairs=0)),
        ("H4_I4(1,1,2,2)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Pure orthogonal non-alternating Poisson algebra I_4 on O(4; 1,1,2,2) \\ {1}", [],
         lambda: build_dgrid([1, 1, 2, 2], symp_pairs=0)),
        ("H4_Pi2I2(1,1;2,2)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Mixed symplectic-orthogonal Poisson algebra Pi_2 (+) I_2 on O(4; 1,1,2,2) \\ {1}", [],
         lambda: build_dgrid([1, 1, 2, 2], symp_pairs=1)),
        ("H4_Pi2I2(1,2;1,2)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Mixed symplectic-orthogonal Poisson algebra Pi_2 (+) I_2 on O(4; 1,2,1,2) \\ {1}", [],
         lambda: build_dgrid([1, 2, 1, 2], symp_pairs=1)),
        ("K(3;(1,2,3)_prime)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Stage-12 3-flag sheared Zassenhaus Contact-filtered realization (d=63, Der=64)", [],
         build_k3_123_stage12_fallback_d63),
        ("KK_H3_Pi12I3(1,4;1)_d63", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Kaluza-Klein carrier-rescued Poisson algebra on (1,4;1) with carrier x_1^(15) x_2^(1) coupling (0,2)", [],
         lambda: build_dgrid([1, 4, 1], symp_pairs=1, kk_twists=[((0, 15, 1), 0, 2)])),
        ("Lebedev_Mixed_Pi4_I1_h[1,1,1,1,2]", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Lebedev mixed symplectic-orthogonal Poisson algebra Pi_4 (+) I_1 on O(5; 1,1,1,1,2) \\ {1}", [],
         lambda: build_dgrid([1, 1, 1, 1, 2], symp_pairs=2)),
        ("Lebedev_PureOrth_I3_h[1, 1, 4]", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Pure orthogonal non-alternating Poisson algebra I_3 on O(3; 1,1,4) \\ {1}",
         ["Simple_H3_I3(1,1,4)_Klein4_d63", "Simple_H3_I3(1,1,4)_d63"],
         lambda: build_dgrid([1, 1, 4], symp_pairs=0)),
        ("Lebedev_PureOrth_I5_h[1, 1, 1, 1, 2]", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Pure orthogonal non-alternating Poisson algebra I_5 on O(5; 1,1,1,1,2) \\ {1}", [],
         lambda: build_dgrid([1, 1, 1, 1, 2], symp_pairs=0)),
        ("S18_0005", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Stage-18 FWHT transvection basis of W(1; 6)' at d=63 (Der=64; d=896 stage_18 guarded)", [],
         build_s18_0005_fwht_d63),
        ("ScalarExt_W1_prime(2)_tensor_F2pow21_d63", 63, 21, "M4_WeilRestriction_Contragredient_Jurman",
         "Res_{GF(2^21)/GF(2)}(L_3) via x^21+x^2+1 where L_3 is 3D central-simple cross-product algebra (Der=105)", [],
         lambda: weil_restrict_gf2m(*build_l3_simple(), 21)[:2]),
        ("Simple_H2(1,5)_Phi1_d63", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin Type-II Phi(1) volume-twisted Hamiltonian H_2(1, 5; Phi(1))' over GF(2)", [],
         lambda: build_dgrid([1, 5], symp_pairs=1, phi1=True)),
        ("Simple_H2(2,4)_Phi1_d63", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin Type-II Phi(1) volume-twisted Hamiltonian H_2(2, 4; Phi(1))' over GF(2)",
         ["Skryabin_TypeII_Vol_H2_h[2, 4]"],
         lambda: build_dgrid([2, 4], symp_pairs=1, phi1=True)),
        ("Simple_H2(3,3)_Phi1_d63", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin Type-II Phi(1) volume-twisted Hamiltonian H_2(3, 3; Phi(1))' over GF(2)", [],
         lambda: build_dgrid([3, 3], symp_pairs=1, phi1=True)),
        ("Simple_H3_Pi12I3(1,2,3)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Mixed symplectic-orthogonal Poisson algebra Pi_12 (+) I_3 on O(3; 1,2,3) \\ {1}", [],
         lambda: build_dgrid([1, 2, 3], symp_pairs=1)),
        ("Simple_H3_Pi12I3(1,3,2)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Mixed symplectic-orthogonal Poisson algebra Pi_12 (+) I_3 on O(3; 1,3,2) \\ {1}", [],
         lambda: build_dgrid([1, 3, 2], symp_pairs=1)),
        ("Skryabin_H6_TypeI(1^6)_d63", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Skryabin Type-I non-exact 2-form Hamiltonian algebra H_6(1^6; omega_1)' (Der=65, 2Cl=64)", [],
         build_skryabin_type1_d63),
        ("Triality_d63_Asymmetric_Wings", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Stage-12 Asymmetric Klein-4 Triality Zappa-Szep wing-sheared W(1; 6)' (Der=64)", [],
         build_triality_asymmetric_wings_d63),
        ("W(1;6_prime)_d63", 63, 1, "M2_DividedPower_Cartan_WSHK",
         "Zassenhaus simple Lie algebra W(1; 6)' over GF(2) (Der=64, 2Cl=64)", [],
         lambda: build_witt([6], derived=True)),

        # 14 Stage-12 H2 BiW / Cross 2D H^2 cocycle deformations (d=63, Der=69):
        ("H2(2,4)_BiW(+0,+12)_r11_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (+0,+12) r11 of H_2(2,4;Phi(1))'", [],
         lambda: get_h2_biw(2, 4, 0, 12, 11)),
        ("H2(2,4)_BiW(+4,-2)_r0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (+4,-2) r0 of H_2(2,4;Phi(1))'", [],
         lambda: get_h2_biw(2, 4, 4, -2, 0)),
        ("H2(2,4)_BiW(+4,-4)_r0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (+4,-4) r0 of H_2(2,4;Phi(1))'", [],
         lambda: get_h2_biw(2, 4, 4, -4, 0)),
        ("H2(2,4)_BiW(-2,+16)_r0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (-2,+16) r0 of H_2(2,4;Phi(1))'", [],
         lambda: get_h2_biw(2, 4, -2, 16, 0)),
        ("H2(2,4)_Cross(+0,+12)x(+4,-2)_11_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (+0,+12)_11 (+) (+4,-2)_0 on H_2(2,4;Phi(1))'", [],
         lambda: get_h2_cross(2, 4, 0, 12, 11, 4, -2, 0)),
        ("H2(2,4)_Cross(+1,-1)x(+2,+0)_0_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (+1,-1)_0 (+) (+2,+0)_0 on H_2(2,4;Phi(1))'", [],
         lambda: get_h2_cross(2, 4, 1, -1, 0, 2, 0, 0)),
        ("H2(2,4)_Cross(+1,-1)x(+4,-8)_0_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (+1,-1)_0 (+) (+4,-8)_0 on H_2(2,4;Phi(1))'", [],
         lambda: get_h2_cross(2, 4, 1, -1, 0, 4, -8, 0)),
        ("H2(2,4)_Cross(-2,+16)x(-1,+1)_0_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (-2,+16)_0 (+) (-1,+1)_0 on H_2(2,4;Phi(1))'", [],
         lambda: get_h2_cross(2, 4, -2, 16, 0, -1, 1, 0)),
        ("H2(3,3)_BiW(+0,+6)_r11_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (+0,+6) r11 of H_2(3,3;Phi(1))'", [],
         lambda: get_h2_biw(3, 3, 0, 6, 11)),
        ("H2(3,3)_BiW(-1,+1)_r0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (-1,+1) r0 of H_2(3,3;Phi(1))'", [],
         lambda: get_h2_biw(3, 3, -1, 1, 0)),
        ("H2(3,3)_BiW(-4,+8)_r0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Bi-weighted H^2 cocycle deformation (-4,+8) r0 of H_2(3,3;Phi(1))'", [],
         lambda: get_h2_biw(3, 3, -4, 8, 0)),
        ("H2(3,3)_Cross(+1,-1)x(+4,+0)_0_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (+1,-1)_0 (+) (+4,+0)_0 on H_2(3,3;Phi(1))'", [],
         lambda: get_h2_cross(3, 3, 1, -1, 0, 4, 0, 0)),
        ("H2(3,3)_Cross(-4,+8)x(+0,+6)_0_11_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (-4,+8)_0 (+) (+0,+6)_11 on H_2(3,3;Phi(1))'", [],
         lambda: get_h2_cross(3, 3, -4, 8, 0, 0, 6, 11)),
        ("H2(3,3)_Cross(-4,+8)x(-2,+8)_0_0_Der69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Cross-weight H^2 cocycle (-4,+8)_0 (+) (-2,+8)_0 on H_2(3,3;Phi(1))'", [],
         lambda: get_h2_cross(3, 3, -4, 8, 0, -2, 8, 0)),

        # 6 Stage-12D-v2 Coupled 3D H^2 deformations (d=63, Der=69, 2Cl=69):
        ("H3I(1,1,4)_W+16_g0_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+16 g0 on pure orthogonal H_3(I_3; 1,1,4)", [],
         lambda: get_h3_coupled("H3I(1,1,4)_W+16_g0_Der69_2Cl69")),
        ("H3I(1,2,3)_W+10_g0_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+10 g0 on pure orthogonal H_3(I_3; 1,2,3)", [],
         lambda: get_h3_coupled("H3I(1,2,3)_W+10_g0_Der69_2Cl69")),
        ("H3I(1,2,3)_W+6_g0_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+6 g0 on pure orthogonal H_3(I_3; 1,2,3)", [],
         lambda: get_h3_coupled("H3I(1,2,3)_W+6_g0_Der69_2Cl69")),
        ("H3Pi(1,2,3)_W+10_g0_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+10 g0 on mixed H_3(Pi_12 (+) I_3; 1,2,3)", [],
         lambda: get_h3_coupled("H3Pi(1,2,3)_W+10_g0_Der69_2Cl69")),
        ("H3Pi(1,3,2)_W+6_g1_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+6 g1 on mixed H_3(Pi_12 (+) I_3; 1,3,2)", [],
         lambda: get_h3_coupled("H3Pi(1,3,2)_W+6_g1_Der69_2Cl69")),
        ("H3Pi(1,4,1)_W+16_g0_Der69_2Cl69", 63, 1, "M3_Skryabin_Cohomological_Deformation",
         "Coupled 3D H^2 cocycle W+16 g0 on mixed H_3(Pi_12 (+) I_3; 1,4,1)", [],
         lambda: get_h3_coupled("H3Pi(1,4,1)_W+16_g0_Der69_2Cl69")),
    ]

    # Pre-check 100% coverage of all 107 audit IDs
    covered = set()
    for rec_id, exp_d, _, _, _, aliases, _ in specs:
        if rec_id in target_107:
            assert target_107[rec_id] == exp_d, f"Dim mismatch on {rec_id}"
            covered.add(rec_id)
        for al in aliases:
            if al in target_107:
                assert target_107[al] == exp_d, f"Dim mismatch on alias {al}"
                covered.add(al)
    missing_107 = sorted(set(target_107) - covered)
    assert not missing_107, f"Specs missed {len(missing_107)} target IDs: {missing_107}"

    records = []
    print(f"=== CERTIFYING {len(specs)} CANONICAL TENSORS COVERING 107/107 (33<=d<=63) + 5 NEW (d=31,63) STRATA ===")
    try:
        for idx, (rec_id, exp_d, exp_cent, mech, origin, aliases, builder) in enumerate(specs, 1):
            if rec_id in ckpt and ckpt[rec_id].get("d") == exp_d and sorted(ckpt[rec_id].get("aliases", [])) == sorted(aliases):
                rec = ckpt[rec_id]
                records.append(rec)
                print(
                    f"  [{idx:03d}/{len(specs):03d}] [CKPT] {rec_id:<54} | d={rec['d']:2d} | "
                    f"Der={rec['dim_der']:3d} | 2Cl={rec['two_closure_dim']:3d} | c={rec['centroid_dim']:2d} | "
                    f"tri={rec['upper_tri']:4d} | {rec['simplicity_certificate']}"
                )
                continue

            try:
                d_built, br = builder()
                if d_built != exp_d:
                    raise ValueError(f"Built dim {d_built} != expected {exp_d}")
                q = cert.query("FULL", rec_id, d_built, br)
                if not q["is_simple"] or q["jacobi_violations"] != 0 or q["derived_dim"] != exp_d or q["center_dim"] != 0:
                    raise ValueError(f"Certification failure: {q}")
                if q["centroid_dim"] != exp_cent:
                    raise ValueError(f"Centroid dim {q['centroid_dim']} != expected {exp_cent} ({q})")
                triples = br_to_triples(d_built, br)
                rec = {
                    "id": rec_id,
                    "aliases": aliases,
                    "d": d_built,
                    "dim_der": q["dim_der"],
                    "two_closure_dim": q["two_closure_dim"],
                    "centroid_dim": q["centroid_dim"],
                    "ad_min": q["ad_min"],
                    "ad_max": q["ad_max"],
                    "sq0": q["sq0"],
                    "sand": q["sand"],
                    "citf_mechanism": mech,
                    "origin": origin,
                    "simplicity_certificate": q["certificate"],
                    "jacobi_violations": 0,
                    "derived_dim": d_built,
                    "center_dim": 0,
                    "upper_tri": len(triples),
                    "brackets": triples,
                }
                records.append(rec)
                ckpt[rec_id] = rec
                atomic_write_json(CKPT_PATH, ckpt)
                print(
                    f"  [{idx:03d}/{len(specs):03d}] [OK]   {rec_id:<54} | d={rec['d']:2d} | "
                    f"Der={rec['dim_der']:3d} | 2Cl={rec['two_closure_dim']:3d} | c={rec['centroid_dim']:2d} | "
                    f"tri={rec['upper_tri']:4d} | {rec['simplicity_certificate']}"
                )
            except Exception as exc:
                quarantined.append({"id": rec_id, "expected_d": exp_d, "error": str(exc)})
                print(f"  [{idx:03d}/{len(specs):03d}] [QUARANTINE] {rec_id}: {exc}")
    finally:
        cert.close()

    if quarantined:
        atomic_write_json(QUAR_PATH, {"quarantined": quarantined})
        raise SystemExit(f"ABORT: {len(quarantined)} models quarantined to {QUAR_PATH}")

    catalog_payload = {
        "schema": "citf_d33_to_63_real_certified_catalog_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "canonical_tensor_count": len(records),
        "covered_primary_orbit_reps_33_to_63": 107,
        "new_certified_strata_d31_d63": 5,
        "records": records,
    }
    atomic_write_json(OUT_PATH, catalog_payload)
    elapsed = time.time() - t0
    print(f"\n=== [SUCCESS] ATOMICALLY WROTE {OUT_PATH} ({OUT_PATH.stat().st_size:,} bytes) IN {elapsed:.2f}s ===")

    # Cross-check discoveries/*.json header derivation_dim vs certified dim_der
    id_to_cert = {}
    for rec in records:
        id_to_cert[rec["id"]] = (rec["d"], rec["dim_der"])
        for al in rec["aliases"]:
            id_to_cert[al] = (rec["d"], rec["dim_der"])

    mismatches = []
    for jf in sorted(Path("discoveries").rglob("*.json")):
        try:
            obj = json.loads(jf.read_text(encoding="utf-8"))
        except Exception:
            continue
        stack = [obj]
        while stack:
            cur = stack.pop()
            if isinstance(cur, dict):
                rid = cur.get("id") or cur.get("algebra_id") or cur.get("name")
                if isinstance(rid, str) and rid in id_to_cert:
                    cd, cder = id_to_cert[rid]
                    jd = cur.get("dimension") or cur.get("d") or (cur.get("inv27") or {}).get("d")
                    jder = (
                        cur.get("derivation_dim")
                        or cur.get("der_dim")
                        or cur.get("der")
                        or (cur.get("inv27") or {}).get("der_dim")
                        or 0
                    )
                    if jd == cd and isinstance(jder, int) and jder > 0 and jder != cder:
                        mismatches.append((str(jf), rid, cd, jder, cder))
                for vv in cur.values():
                    if isinstance(vv, (dict, list)):
                        stack.append(vv)
            elif isinstance(cur, list):
                for it in cur:
                    if isinstance(it, (dict, list)):
                        stack.append(it)

    print(f"\n=== DISCOVERIES HEADER der_dim CROSS-CHECK ({len(mismatches)} mismatches across discoveries/*.json) ===")
    for jf, rid, cd, jder, cder in mismatches[:25]:
        print(f"  WARN {jf} | {rid} (d={cd}): json_der={jder} vs certified_der={cder}")

    # Print pack_catalog.rs L1000-1095 for exact Step 2 patch alignment
    pc_lines = Path("src/bin/pack_catalog.rs").read_text(encoding="utf-8", errors="replace").splitlines()
    print("\n=== src/bin/pack_catalog.rs:L1000-L1095 ===")
    for lno in range(1000, min(len(pc_lines), 1095) + 1):
        print(f"  L{lno:04d}: {pc_lines[lno - 1]}")

if __name__ == "__main__":
    main()
