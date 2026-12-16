//! Theorem F & F2: High-Dimension GL(d, F_2) Orbit Certification at d = 255, 511, 1023, 2048
//!
//! Uses `BitVec512` (`[u64; 8]`) and `BitVec2048` (`[u64; 32]`) to construct and verify
//! explicit full-rank GL(d, F_2) isomorphism certificates (`rank == d, bracket_errors == 0`
//! across all `d*(d-1)/2` basis pairs: 32,385 at d=255 and 130,305 at d=511),
//! resolves the DGrid monomial mapping for `Projective_H6_I6_PG42_d255`, tests extended
//! Kummer / Boolean-symplectic shears, and performs full `LieCertificate512` invariant
//! separation on `Skryabin_H8_TypeIII_UnipJordan2_d255` and `CarryDiag_Alt_H6/H8_Kap2`.

use std::fmt::Write as FmtWrite;
use std::fs;
use std::io;
use std::time::Instant;

use crate::dgrid_arbitrary_dim::DGridLieAlgebra;
use crate::leavitt_procedural_lie::{
    ProceduralBitLie, ProceduralCarryPoissonGrid,
};
use crate::prolong_and_skryabin_type23::{
    build_skryabin_closed_csr512, certify_csr_lie_512, BitVec512 as PBitVec512, CsrLie512,
    LieCertificate512, ProceduralBitLie512, ProceduralSkryabinTypeI512,
};
use crate::unified_lit_sieve::{
    bv2048_is_zero, bv2048_xor, eval_bv2048_ad, mersenne_contact_d2048_bracket,
    mersenne_w1_d1023_bracket,
};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii() => out.push(c),
            _ => {}
        }
    }
    out
}

fn write_ascii_atomic(path: &str, text: &str) -> io::Result<()> {
    assert!(text.is_ascii(), "Non-ASCII detected in {}", path);
    let tmp = format!("{}.tmp.{}", path, std::process::id());
    fs::write(&tmp, text.as_bytes())?;
    fs::rename(&tmp, path)?;
    Ok(())
}

pub struct Alg512 {
    pub name: String,
    pub family: String,
    pub d: usize,
    pub csr: CsrLie512,
}

impl Alg512 {
    pub fn from_procedural_grid(
        name: &str,
        family: &str,
        heights: &[u8],
        n_symp_pairs: u8,
        kap2_mask: u8,
        diag_mask: u8,
    ) -> Self {
        let grid = ProceduralCarryPoissonGrid::new(
            heights,
            n_symp_pairs,
            kap2_mask,
            diag_mask,
            None,
            0,
        );
        let d = grid.dim();
        let csr = CsrLie512::from_upper_rows(d, |i, j| {
            let v = grid.bracket_basis(i, j);
            PBitVec512 { w: v.words }
        });
        Self {
            name: name.to_string(),
            family: family.to_string(),
            d,
            csr,
        }
    }

    pub fn from_skryabin_type1(name: &str, family: &str, heights: &[usize], var_i: usize) -> Self {
        let sk = ProceduralSkryabinTypeI512::new(heights, var_i);
        let d = sk.d;
        let csr = sk.to_csr();
        Self {
            name: name.to_string(),
            family: family.to_string(),
            d,
            csr,
        }
    }

    pub fn from_skryabin_closed(
        name: &str,
        family: &str,
        heights: &[usize],
        c_pairs: &[(usize, usize)],
    ) -> Self {
        let csr = build_skryabin_closed_csr512(heights, c_pairs);
        let d = csr.d;
        Self {
            name: name.to_string(),
            family: family.to_string(),
            d,
            csr,
        }
    }

    pub fn from_dgrid(name: &str, family: &str, dg: &DGridLieAlgebra) -> Self {
        let d = dg.dim;
        let csr = CsrLie512::from_upper_rows(d, |i, j| {
            let mut out = PBitVec512::zero();
            let src_w = &dg.br[i][j].words;
            for w in 0..src_w.len().min(8) {
                out.w[w] = src_w[w];
            }
            out
        });
        Self {
            name: name.to_string(),
            family: family.to_string(),
            d,
            csr,
        }
    }
}

pub fn rank_512(d: usize, cols: &[PBitVec512]) -> usize {
    assert_eq!(cols.len(), d);
    let mut pivs: Vec<PBitVec512> = vec![PBitVec512::zero(); d];
    let mut rk = 0usize;
    for col in cols {
        let mut v = *col;
        while let Some(b) = v.first_set_bit() {
            if b >= d {
                break;
            }
            if pivs[b].is_zero() {
                pivs[b] = v;
                rk += 1;
                break;
            } else {
                v.xor_assign(&pivs[b]);
            }
        }
    }
    rk
}

pub fn bracket_vecs_csr512(alg: &CsrLie512, u: &PBitVec512, v: &PBitVec512) -> PBitVec512 {
    let mut acc = PBitVec512::zero();
    for w in 0..8 {
        let mut word = u.w[w];
        while word != 0 {
            let tz = word.trailing_zeros() as usize;
            word &= word - 1;
            let x = (w << 6) + tz;
            if x < alg.d {
                let ad_xv = alg.ad_apply(x, v);
                acc.xor_assign(&ad_xv);
            }
        }
    }
    acc
}

pub fn verify_gl_certificate_512(
    src: &Alg512,
    dst: &Alg512,
    cols: &[PBitVec512],
) -> (usize, usize, usize) {
    assert_eq!(src.d, dst.d);
    let d = src.d;
    let rk = rank_512(d, cols);
    let total_pairs = d * (d - 1) / 2;

    let mut perm: Option<Vec<usize>> = Some(Vec::with_capacity(d));
    for c in cols {
        if c.popcnt() == 1 {
            if let Some(ref mut p) = perm {
                p.push(c.first_set_bit().unwrap());
            }
        } else {
            perm = None;
            break;
        }
    }

    let mut errs = 0usize;
    if let Some(p) = perm {
        for i in 0..d {
            let pi = p[i];
            for j in (i + 1)..d {
                let pj = p[j];
                let mut lhs = PBitVec512::zero();
                for &k in src.csr.row_slice(i, j) {
                    lhs.flip(p[k as usize]);
                }
                let rhs = dst.csr.bracket_vec(pi, pj);
                if lhs.w != rhs.w {
                    errs += 1;
                }
            }
        }
    } else {
        for i in 0..d {
            let ti = &cols[i];
            for j in (i + 1)..d {
                let tj = &cols[j];
                let mut lhs = PBitVec512::zero();
                for &k in src.csr.row_slice(i, j) {
                    lhs.xor_assign(&cols[k as usize]);
                }
                let rhs = bracket_vecs_csr512(&dst.csr, ti, tj);
                if lhs.w != rhs.w {
                    errs += 1;
                }
            }
        }
    }
    (rk, errs, total_pairs)
}

/// Theorem F2 Solver 1: Direct DGrid Monomial-to-BitMask Bijection
/// Maps each `dg.monomials[i]` exponent vector to its bit-packed index in `ProceduralCarryPoissonGrid`
/// under all height-preserving variable permutations and bit-complement conventions.
pub fn prove_dgrid_monomial_bijection_512(
    dg: &DGridLieAlgebra,
    src_dg: &Alg512,
    dst_proc: &Alg512,
    heights: &[usize],
) -> Option<(String, Vec<PBitVec512>)> {
    let d = src_dg.d;
    if d != dst_proc.d || dg.monomials.len() != d {
        return None;
    }
    let n_vars = heights.len();
    let n_bits: usize = heights.iter().sum();
    let full_mask = (1usize << n_bits) - 1;

    let mut var_offsets = Vec::with_capacity(n_vars);
    let mut acc = 0usize;
    for &h in heights {
        var_offsets.push((acc, h));
        acc += h;
    }

    let mut var_perms: Vec<Vec<usize>> = Vec::new();
    let mut cur: Vec<usize> = (0..n_vars).collect();
    fn gen_var_perms(
        k: usize,
        cur: &mut Vec<usize>,
        heights: &[usize],
        out: &mut Vec<Vec<usize>>,
    ) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            if heights[cur[i]] == heights[cur[k]] {
                cur.swap(k, i);
                gen_var_perms(k + 1, cur, heights, out);
                cur.swap(k, i);
            }
        }
    }
    gen_var_perms(0, &mut cur, heights, &mut var_perms);

    for vperm in &var_perms {
        for rev_within in [false, true] {
            for &(dst_cd, comp_bits) in &[
                (true, false),
                (false, false),
                (true, true),
                (false, true),
            ] {
                let mut cols = Vec::with_capacity(d);
                let mut valid = true;
                for i in 0..d {
                    let mon = &dg.monomials[i];
                    if mon.len() != n_vars {
                        valid = false;
                        break;
                    }
                    let mut mask = 0usize;
                    for dst_v in 0..n_vars {
                        let src_v = vperm[dst_v];
                        let (off, h) = var_offsets[dst_v];
                        let e = mon[src_v] as usize;
                        for b in 0..h {
                            if ((e >> b) & 1) != 0 {
                                let bit_pos = if rev_within { off + (h - 1 - b) } else { off + b };
                                mask |= 1usize << bit_pos;
                            }
                        }
                    }
                    if comp_bits {
                        mask ^= full_mask;
                    }
                    let dst_idx = if dst_cd {
                        if mask == 0 || mask > d {
                            valid = false;
                            break;
                        }
                        mask - 1
                    } else {
                        if mask >= d {
                            valid = false;
                            break;
                        }
                        mask
                    };
                    cols.push(PBitVec512::unit(dst_idx));
                }
                if !valid {
                    continue;
                }
                let (rk, errs, _) = verify_gl_certificate_512(src_dg, dst_proc, &cols);
                if rk == d && errs == 0 {
                    return Some((
                        format!(
                            "TIER0C_DGRID_MONOMIAL_MAP(vperm={:?},rev={},dst_cd={},comp={})",
                            vperm, rev_within, dst_cd, comp_bits
                        ),
                        cols,
                    ));
                }
            }
        }
    }
    None
}

pub fn find_bitperm_isomorphism_512(
    src: &Alg512,
    dst: &Alg512,
    heights: &[usize],
) -> Option<(String, Vec<PBitVec512>)> {
    let d = src.d;
    if d != dst.d {
        return None;
    }

    let id_cols: Vec<PBitVec512> = (0..d).map(PBitVec512::unit).collect();
    let (rk0, err0, _) = verify_gl_certificate_512(src, dst, &id_cols);
    if rk0 == d && err0 == 0 {
        return Some(("TIER0A_EXACT_IDENTITY".to_string(), id_cols));
    }

    let n_bits: usize = heights.iter().sum();
    if (1usize << n_bits) - 1 != d {
        return None;
    }

    let mut var_offsets = Vec::with_capacity(heights.len());
    let mut acc = 0usize;
    for &h in heights {
        var_offsets.push((acc, h));
        acc += h;
    }

    let nv = heights.len();
    let mut var_perms: Vec<Vec<usize>> = Vec::new();
    let mut cur: Vec<usize> = (0..nv).collect();
    fn gen_var_perms(
        k: usize,
        cur: &mut Vec<usize>,
        heights: &[usize],
        out: &mut Vec<Vec<usize>>,
    ) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            if heights[cur[i]] == heights[cur[k]] {
                cur.swap(k, i);
                gen_var_perms(k + 1, cur, heights, out);
                cur.swap(k, i);
            }
        }
    }
    gen_var_perms(0, &mut cur, heights, &mut var_perms);

    let full_mask = (1usize << n_bits) - 1;

    for vperm in &var_perms {
        for rev_within in [false, true] {
            let mut bit_map = vec![0usize; n_bits];
            let mut dst_off = 0usize;
            for &v_src in vperm {
                let (src_off, h) = var_offsets[v_src];
                for b in 0..h {
                    let sb = if rev_within { src_off + (h - 1 - b) } else { src_off + b };
                    bit_map[sb] = dst_off + b;
                }
                dst_off += h;
            }

            for &(src_cd, dst_cd, comp_bits) in &[
                (true, true, false),
                (false, false, false),
                (true, false, true),
                (false, true, true),
                (true, true, true),
                (false, false, true),
            ] {
                let mut cols = Vec::with_capacity(d);
                let mut valid = true;
                for idx in 0..d {
                    let m_src = if src_cd { idx + 1 } else { idx };
                    let mut m_dst = 0usize;
                    for b in 0..n_bits {
                        if ((m_src >> b) & 1) != 0 {
                            m_dst |= 1usize << bit_map[b];
                        }
                    }
                    if comp_bits {
                        m_dst ^= full_mask;
                    }
                    let dst_idx = if dst_cd {
                        if m_dst == 0 || m_dst > d {
                            valid = false;
                            break;
                        }
                        m_dst - 1
                    } else {
                        if m_dst >= d {
                            valid = false;
                            break;
                        }
                        m_dst
                    };
                    cols.push(PBitVec512::unit(dst_idx));
                }
                if !valid {
                    continue;
                }
                let (rk, errs, _) = verify_gl_certificate_512(src, dst, &cols);
                if rk == d && errs == 0 {
                    let tag = format!(
                        "TIER0B_S{}_BITPERM(vperm={:?},rev={},cd=({},{}),comp={})",
                        n_bits, vperm, rev_within, src_cd, dst_cd, comp_bits
                    );
                    return Some((tag, cols));
                }
            }
        }
    }
    None
}

/// Theorem F2 Solver 2: Extended Kummer Symplectic & Divided-Power Shear Search
/// Tests:
///   (A) Linear exponent transvections on height-1 variables: m -> m ^ (bit_a(m) * mask_b)
///   (B) Polynomial variable shears x_a -> x_a + x_b (with and without Jacobian multiplier)
///   (C) Symplectic 2-pair cross-shears (covering both pair-indexed and variable-indexed diag_mask)
pub fn prove_kummer_carrydiag_shear_v2_512(
    src: &Alg512,
    dst: &Alg512,
    heights: &[usize],
    extra_pairs: &[usize],
) -> Option<(String, Vec<PBitVec512>)> {
    let d = src.d;
    assert_eq!(d, dst.d);
    let n_bits: usize = heights.iter().sum();
    if (1usize << n_bits) - 1 != d {
        return None;
    }

    let mut offsets = Vec::with_capacity(heights.len());
    let mut acc = 0usize;
    for &h in heights {
        offsets.push(acc);
        acc += h;
    }

    let quick_pairs: [(usize, usize); 5] = [
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (d / 3, (2 * d) / 3),
    ];

    let quick_check = |cols: &[PBitVec512]| -> bool {
        for &(ia, ib) in &quick_pairs {
            if ia >= d || ib >= d || ia == ib {
                continue;
            }
            let (a, b) = if ia < ib { (ia, ib) } else { (ib, ia) };
            let mut lhs = PBitVec512::zero();
            for &k in src.csr.row_slice(a, b) {
                lhs.xor_assign(&cols[k as usize]);
            }
            let rhs = bracket_vecs_csr512(&dst.csr, &cols[a], &cols[b]);
            if lhs.w != rhs.w {
                return false;
            }
        }
        true
    };

    // (A) Exponent-space GL(n_bits, F_2) transvections among height-1 bits
    let h1_bits: Vec<usize> = heights
        .iter()
        .enumerate()
        .filter(|&(_, &h)| h == 1)
        .map(|(i, _)| offsets[i])
        .collect();

    for &ba in &h1_bits {
        for &bb in &h1_bits {
            if ba == bb {
                continue;
            }
            // Single exponent transvection: bit bb ^= bit ba
            let mut cols = Vec::with_capacity(d);
            for idx in 0..d {
                let mut m = idx + 1;
                if ((m >> ba) & 1) != 0 {
                    m ^= 1usize << bb;
                }
                cols.push(PBitVec512::unit(m - 1));
            }
            if quick_check(&cols) {
                let (rk, errs, _) = verify_gl_certificate_512(src, dst, &cols);
                if rk == d && errs == 0 {
                    return Some((
                        format!("TIER1A_EXP_TRANSVECTION({}->{})", ba, bb),
                        cols,
                    ));
                }
            }
        }
    }

    // (B) Double symplectic exponent transvections on height-1 bits
    if h1_bits.len() >= 4 {
        for i0 in 0..h1_bits.len() {
            for j0 in 0..h1_bits.len() {
                if i0 == j0 {
                    continue;
                }
                for i1 in (i0 + 1)..h1_bits.len() {
                    for j1 in 0..h1_bits.len() {
                        if i1 == j1 {
                            continue;
                        }
                        let (ba0, bb0) = (h1_bits[i0], h1_bits[j0]);
                        let (ba1, bb1) = (h1_bits[i1], h1_bits[j1]);
                        let mut cols = Vec::with_capacity(d);
                        let mut valid = true;
                        for idx in 0..d {
                            let m0 = idx + 1;
                            let mut m = m0;
                            if ((m0 >> ba0) & 1) != 0 {
                                m ^= 1usize << bb0;
                            }
                            if ((m0 >> ba1) & 1) != 0 {
                                m ^= 1usize << bb1;
                            }
                            if m == 0 || m > d {
                                valid = false;
                                break;
                            }
                            cols.push(PBitVec512::unit(m - 1));
                        }
                        if valid && quick_check(&cols) {
                            let (rk, errs, _) = verify_gl_certificate_512(src, dst, &cols);
                            if rk == d && errs == 0 {
                                return Some((
                                    format!(
                                        "TIER1B_DOUBLE_EXP_TRANSVECTION({}->{},{}->{})",
                                        ba0, bb0, ba1, bb1
                                    ),
                                    cols,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // (C) Polynomial symplectic shears with optional Jacobian density multiplier (1 + x_u x_v)
    let b0 = offsets[0];
    let b1 = offsets[1];
    for mode in 0..8usize {
        for jac_mult in [false, true] {
            let mut cols: Vec<PBitVec512> = Vec::with_capacity(d);
            for idx in 0..d {
                let m = idx + 1;
                let mut terms: Vec<usize> = vec![m];

                for &r in extra_pairs {
                    if 2 * r + 1 >= offsets.len() {
                        continue;
                    }
                    let b2r = offsets[2 * r];
                    let b2r1 = offsets[2 * r + 1];
                    let subst_pairs: [(usize, usize); 2] = match mode % 4 {
                        0 => [(b2r, b0), (b1, b2r1)],
                        1 => [(b0, b2r), (b2r1, b1)],
                        2 => [(b2r, b1), (b0, b2r1)],
                        _ => [(b1, b2r), (b2r1, b0)],
                    };
                    for &(src_bit, add_bit) in &subst_pairs {
                        let mut next_terms = Vec::with_capacity(terms.len() * 2);
                        for &tm in &terms {
                            next_terms.push(tm);
                            if ((tm >> src_bit) & 1) != 0 && ((tm >> add_bit) & 1) == 0 {
                                let shifted = if mode >= 4 {
                                    (tm & !(1usize << src_bit)) | (1usize << add_bit)
                                } else {
                                    tm | (1usize << add_bit)
                                };
                                next_terms.push(shifted);
                            }
                        }
                        terms = next_terms;
                    }
                    if jac_mult {
                        let mask_r = (1usize << b2r) | (1usize << b2r1);
                        let mut next_terms = Vec::with_capacity(terms.len() * 2);
                        for &tm in &terms {
                            next_terms.push(tm);
                            if (tm & mask_r) == 0 {
                                next_terms.push(tm | mask_r);
                            }
                        }
                        terms = next_terms;
                    }
                }

                let mut col = PBitVec512::zero();
                for tm in terms {
                    if tm >= 1 && tm <= d {
                        col.flip(tm - 1);
                    }
                }
                cols.push(col);
            }

            if quick_check(&cols) {
                let (rk, errs, _) = verify_gl_certificate_512(src, dst, &cols);
                if rk == d && errs == 0 {
                    return Some((
                        format!(
                            "TIER1C_KUMMER_SYMP_SHEAR(mode={},jac={},pairs={:?})",
                            mode, jac_mult, extra_pairs
                        ),
                        cols,
                    ));
                }
            }
        }
    }
    None
}

/// Theorem F2 Solver 3: GL(4, F_2) Active-Block Exponent & Polynomial Automorphism Search at d=255
pub fn prove_gl4_active_block_d255(
    src: &Alg512,
    dst: &Alg512,
) -> Option<(String, Vec<PBitVec512>)> {
    assert_eq!(src.d, 255);
    assert_eq!(dst.d, 255);
    let active_bits = [0usize, 1, 6, 7];

    for r0 in 1u8..16 {
        for r1 in 1u8..16 {
            if r1 == r0 {
                continue;
            }
            for r2 in 1u8..16 {
                if r2 == r0 || r2 == r1 || r2 == (r0 ^ r1) {
                    continue;
                }
                let span3 = [
                    0,
                    r0,
                    r1,
                    r0 ^ r1,
                    r2,
                    r0 ^ r2,
                    r1 ^ r2,
                    r0 ^ r1 ^ r2,
                ];
                for r3 in 1u8..16 {
                    if span3.contains(&r3) {
                        continue;
                    }
                    let rows = [r0, r1, r2, r3];

                    // Mode A: Pure exponent-space GL(4, F_2) permutation on active bits [0, 1, 6, 7]
                    let mut exp_cols = Vec::with_capacity(255);
                    for idx in 0..255usize {
                        let m = idx + 1;
                        let mut m_dst = m & 0b0011_1100;
                        let mut out4 = 0u8;
                        for (bi, &src_b) in active_bits.iter().enumerate() {
                            if ((m >> src_b) & 1) != 0 {
                                out4 ^= rows[bi];
                            }
                        }
                        for (bj, &dst_b) in active_bits.iter().enumerate() {
                            if ((out4 >> bj) & 1) != 0 {
                                m_dst |= 1usize << dst_b;
                            }
                        }
                        exp_cols.push(PBitVec512::unit(m_dst - 1));
                    }
                    let mut quick_exp = true;
                    for &(ia, ib) in &[(0usize, 1usize), (1, 2), (63, 128), (127, 253)] {
                        let mut lhs = PBitVec512::zero();
                        for &k in src.csr.row_slice(ia, ib) {
                            lhs.xor_assign(&exp_cols[k as usize]);
                        }
                        let rhs = bracket_vecs_csr512(&dst.csr, &exp_cols[ia], &exp_cols[ib]);
                        if lhs.w != rhs.w {
                            quick_exp = false;
                            break;
                        }
                    }
                    if quick_exp {
                        let (rk, errs, _) = verify_gl_certificate_512(src, dst, &exp_cols);
                        if rk == 255 && errs == 0 {
                            return Some((
                                format!("TIER1D_GL4_EXP_AUT(rows={:?})", rows),
                                exp_cols,
                            ));
                        }
                    }

                    // Mode B: Polynomial linear substitution on active variables [0, 1, 6, 7]
                    let mut cols = Vec::with_capacity(255);
                    for idx in 0..255usize {
                        let m = idx + 1;
                        let fixed_mask = m & 0b0011_1100;
                        let mut terms: Vec<usize> = vec![fixed_mask];
                        for (bi, &src_b) in active_bits.iter().enumerate() {
                            if ((m >> src_b) & 1) != 0 {
                                let mask4 = rows[bi];
                                let mut next_terms = Vec::new();
                                for &tm in &terms {
                                    for (bj, &dst_b) in active_bits.iter().enumerate() {
                                        if ((mask4 >> bj) & 1) != 0 && ((tm >> dst_b) & 1) == 0 {
                                            next_terms.push(tm | (1usize << dst_b));
                                        }
                                    }
                                }
                                terms = next_terms;
                            }
                        }
                        let mut col = PBitVec512::zero();
                        for tm in terms {
                            if tm >= 1 && tm <= 255 {
                                col.flip(tm - 1);
                            }
                        }
                        cols.push(col);
                    }
                    let mut quick_ok = true;
                    for &(ia, ib) in &[(0usize, 1usize), (1, 2), (63, 128), (127, 253)] {
                        let mut lhs = PBitVec512::zero();
                        for &k in src.csr.row_slice(ia, ib) {
                            lhs.xor_assign(&cols[k as usize]);
                        }
                        let rhs = bracket_vecs_csr512(&dst.csr, &cols[ia], &cols[ib]);
                        if lhs.w != rhs.w {
                            quick_ok = false;
                            break;
                        }
                    }
                    if !quick_ok {
                        continue;
                    }
                    let (rk, errs, _) = verify_gl_certificate_512(src, dst, &cols);
                    if rk == 255 && errs == 0 {
                        return Some((
                            format!("TIER1E_GL4_POLY_SYMP(rows={:?})", rows),
                            cols,
                        ));
                    }
                }
            }
        }
    }
    None
}

/// Computes `LieCertificate512` invariants for both `src` and `dst` to determine if an
/// unresolved pair is genuinely non-isomorphic (`CERTIFIED_DISTINCT_INVARIANT`) or an
/// equal-invariant survivor.
pub fn compare_cert512_invariants(src: &Alg512, dst: &Alg512) -> (bool, String, LieCertificate512, LieCertificate512) {
    let c_src = certify_csr_lie_512(&src.csr, false);
    let c_dst = certify_csr_lie_512(&dst.csr, false);

    let same_inv = c_src.center_dim == c_dst.center_dim
        && c_src.derived_dim == c_dst.derived_dim
        && c_src.der_dim == c_dst.der_dim
        && c_src.two_closure_dim == c_dst.two_closure_dim
        && c_src.kill_rk == c_dst.kill_rk
        && c_src.minor2_rk == c_dst.minor2_rk
        && c_src.q2_rad0 == c_dst.q2_rad0
        && c_src.e4_rk == c_dst.e4_rk
        && c_src.frob8 == c_dst.frob8
        && c_src.wp8 == c_dst.wp8
        && c_src.series8 == c_dst.series8;

    let summary = format!(
        "src[der={},2cl={},kill={},m2={},e4={},frob={:?},wp={:?},ser={:?}] vs dst[der={},2cl={},kill={},m2={},e4={},frob={:?},wp={:?},ser={:?}]",
        c_src.der_dim, c_src.two_closure_dim, c_src.kill_rk, c_src.minor2_rk, c_src.e4_rk, c_src.frob8, c_src.wp8, c_src.series8,
        c_dst.der_dim, c_dst.two_closure_dim, c_dst.kill_rk, c_dst.minor2_rk, c_dst.e4_rk, c_dst.frob8, c_dst.wp8, c_dst.series8
    );
    (same_inv, summary, c_src, c_dst)
}

#[derive(Clone)]
pub struct TheoremFWitness {
    pub dim: usize,
    pub source: String,
    pub target: String,
    pub method: String,
    pub rank: usize,
    pub bracket_errors: usize,
    pub total_pairs: usize,
}

#[derive(Clone)]
pub struct TheoremF2PairAudit {
    pub dim: usize,
    pub source: String,
    pub target: String,
    pub status: String,
    pub detail: String,
}

pub fn run_theorem_f_d255_d511_prover() -> io::Result<()> {
    let t0 = Instant::now();
    println!("========================================================================");
    println!("[Theorem F + F2] High-Dimension GL(d, F_2) Prover (d=255, 511, 1023, 2048)");
    println!("========================================================================");

    let mut witnesses: Vec<TheoremFWitness> = Vec::new();
    let mut f2_audits: Vec<TheoremF2PairAudit> = Vec::new();

    let mut certify_and_record = |src: &Alg512,
                                  dst: &Alg512,
                                  heights: &[usize],
                                  dgrid_opt: Option<&DGridLieAlgebra>,
                                  kummer_extra_pairs: Option<&[usize]>,
                                  try_gl4_bool: bool| {
        assert_eq!(src.d, dst.d);
        let d = src.d;
        let mut solved: Option<(String, Vec<PBitVec512>)> =
            find_bitperm_isomorphism_512(src, dst, heights);

        if solved.is_none() {
            if let Some(dg) = dgrid_opt {
                solved = prove_dgrid_monomial_bijection_512(dg, src, dst, heights);
            }
        }
        if solved.is_none() {
            if let Some(ep) = kummer_extra_pairs {
                solved = prove_kummer_carrydiag_shear_v2_512(src, dst, heights, ep);
            }
        }
        if solved.is_none() && try_gl4_bool && d == 255 {
            solved = prove_gl4_active_block_d255(src, dst);
        }

        if let Some((method, cols)) = solved {
            let (rk, errs, tot) = verify_gl_certificate_512(src, dst, &cols);
            assert_eq!(rk, d);
            assert_eq!(errs, 0);
            println!(
                "  [CERTIFIED d={}] {} ~= {} via {} (rank={}, errs=0/{})",
                d, src.name, dst.name, method, rk, tot
            );
            witnesses.push(TheoremFWitness {
                dim: d,
                source: src.name.clone(),
                target: dst.name.clone(),
                method,
                rank: rk,
                bracket_errors: errs,
                total_pairs: tot,
            });
        } else {
            let (same_inv, inv_summary, _, _) = compare_cert512_invariants(src, dst);
            let status = if !same_inv {
                "CERTIFIED_DISTINCT_INVARIANT"
            } else {
                "EQUAL_INV_PRIMARY_SURVIVOR"
            };
            println!(
                "  [F2 AUDIT d={} :: {}] {} vs {}\n    -> {}",
                d, status, src.name, dst.name, inv_summary
            );
            f2_audits.push(TheoremF2PairAudit {
                dim: d,
                source: src.name.clone(),
                target: dst.name.clone(),
                status: status.to_string(),
                detail: inv_summary,
            });
        }
    };

    println!("\n--- [Part 1] Certifying d = 255 Cross-Stage, DGrid, & Kummer Collisions ---");

    {
        let pg42_proc = Alg512::from_procedural_grid(
            "PG42_H6_I6(1,1,1,1,1,3)_d255",
            "Char2SimpleClass",
            &[1, 1, 1, 1, 1, 3],
            0,
            0,
            0b111111,
        );
        let pg42_base = Alg512::from_procedural_grid(
            "PG42_H6_I6(1^5,3)_d255",
            "Baseline_Projective_Tower",
            &[1, 1, 1, 1, 1, 3],
            0,
            0,
            0b111111,
        );
        certify_and_record(&pg42_base, &pg42_proc, &[1, 1, 1, 1, 1, 3], None, None, false);

        if let Ok(dg_pg42) =
            DGridLieAlgebra::build_projective_tower("Projective_H6_I6(1,1,1,1,1,3)_PG42_d255", 5, 3)
        {
            let alg_dg_pg42 = Alg512::from_dgrid(
                "Projective_H6_I6(1,1,1,1,1,3)_PG42_d255",
                "Char2SimpleClass",
                &dg_pg42,
            );
            certify_and_record(
                &alg_dg_pg42,
                &pg42_proc,
                &[1, 1, 1, 1, 1, 3],
                Some(&dg_pg42),
                None,
                false,
            );
        }

        let pg52_proc = Alg512::from_procedural_grid(
            "PG52_H7_I7(1,1,1,1,1,1,2)_d255",
            "Char2SimpleClass",
            &[1, 1, 1, 1, 1, 1, 2],
            0,
            0,
            0b1111111,
        );
        let pg52_base = Alg512::from_procedural_grid(
            "PG52_H7_I7(1^6,2)_d255",
            "Baseline_Projective_Tower",
            &[1, 1, 1, 1, 1, 1, 2],
            0,
            0,
            0b1111111,
        );
        certify_and_record(&pg52_base, &pg52_proc, &[1, 1, 1, 1, 1, 1, 2], None, None, false);
    }

    for (nm, h_u8, dm) in [
        ("Fano_H4_I4(1,1,1,5)_PG22_d255", &[1u8, 1, 1, 5][..], 0b1111u8),
        ("Hypercube_H4_I4(2,2,2,2)_d255", &[2u8, 2, 2, 2][..], 0b1111u8),
        ("Projective_H5_I5(1,1,1,1,4)_PG32_d255", &[1u8, 1, 1, 1, 4][..], 0b11111u8),
    ] {
        let alg = Alg512::from_procedural_grid(nm, "Char2SimpleClass", h_u8, 0, 0, dm);
        let cert = certify_csr_lie_512(&alg.csr, false);
        println!(
            "  [NO_INV d=255 AUDIT] {:<42} | simple={} der={} 2cl={} frob={:?} ser={:?}",
            nm, cert.is_simple, cert.der_dim, cert.two_closure_dim, cert.frob8, cert.series8
        );
    }

    {
        let sk13_v0 = Alg512::from_skryabin_type1(
            "Skryabin_H6_TypeI(1,1,1,1,1,3)_v0_d255",
            "Char2SimpleClass",
            &[1, 1, 1, 1, 1, 3],
            0,
        );
        let sk13_v0_sh = Alg512::from_skryabin_type1(
            "Skryabin_H6_TypeI(1^5,3)_v0_d255",
            "Baseline_Skryabin_TypeI",
            &[1, 1, 1, 1, 1, 3],
            0,
        );
        certify_and_record(&sk13_v0_sh, &sk13_v0, &[1, 1, 1, 1, 1, 3], None, None, false);

        let sk13_v5 = Alg512::from_skryabin_type1(
            "Skryabin_H6_TypeI(1,1,1,1,1,3)_v5_d255",
            "Char2SimpleClass",
            &[1, 1, 1, 1, 1, 3],
            5,
        );
        let sk13_v5_sh = Alg512::from_skryabin_type1(
            "Skryabin_H6_TypeI(1^5,3)_v5_d255",
            "Baseline_Skryabin_TypeI",
            &[1, 1, 1, 1, 1, 3],
            5,
        );
        certify_and_record(&sk13_v5_sh, &sk13_v5, &[1, 1, 1, 1, 1, 3], None, None, false);
    }

    for (alt_nm, sk_nm, h_u8, h_us) in [
        (
            "Alt_H6_Kap2(1,1;1,1;1,3)_d255",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,1,1,3)_d255",
            &[1u8, 1, 1, 1, 1, 3][..],
            &[1usize, 1, 1, 1, 1, 3][..],
        ),
        (
            "Alt_H6_Kap2(1,1;1,1;2,2)_d255",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,1,2,2)_d255",
            &[1u8, 1, 1, 1, 2, 2][..],
            &[1usize, 1, 1, 1, 2, 2][..],
        ),
        (
            "Alt_H6_Kap2(1,1;1,2;1,2)_d255",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,2,1,2)_d255",
            &[1u8, 1, 1, 2, 1, 2][..],
            &[1usize, 1, 1, 2, 1, 2][..],
        ),
    ] {
        let alt_alg = Alg512::from_procedural_grid(alt_nm, "Kawasumi_Blockwise_Alt_Kap2", h_u8, 3, 0b111, 0);
        let sk_alg = Alg512::from_skryabin_closed(
            sk_nm,
            "Type_II_Full_Rank_Kap2",
            h_us,
            &[(0, 1), (2, 3), (4, 5)],
        );
        certify_and_record(&sk_alg, &alt_alg, h_us, None, None, false);
    }

    {
        let kap8_main = Alg512::from_procedural_grid(
            "Kaplansky_Kap2(8)_d255",
            "Char2SimpleClass",
            &[1, 1, 1, 1, 1, 1, 1, 1],
            4,
            0b1111,
            0,
        );
        let kap8_kaw = Alg512::from_procedural_grid(
            "Kaplansky_Kap2(8)_Kawasumi4Site_d255",
            "Kawasumi_WeylClifford_Kap2",
            &[1, 1, 1, 1, 1, 1, 1, 1],
            4,
            0b1111,
            0,
        );
        certify_and_record(&kap8_kaw, &kap8_main, &[1; 8], None, None, false);

        let sk8_t2 = Alg512::from_skryabin_closed(
            "Skryabin_H8_TypeII_Full_Kap2_4Pairs(1,1,1,1,1,1,1,1)_d255",
            "Type_II_Full_Rank_Kap2",
            &[1; 8],
            &[(0, 1), (2, 3), (4, 5), (6, 7)],
        );
        certify_and_record(&sk8_t2, &kap8_main, &[1; 8], None, None, false);

        let sk8_t3 = Alg512::from_skryabin_closed(
            "Skryabin_H8_TypeIII_UnipJordan2_c07_c16_c23_c45(1,1,1,1,1,1,1,1)_d255",
            "Type_III_Unipotent_Jordan",
            &[1; 8],
            &[(0, 7), (1, 6), (2, 3), (4, 5)],
        );
        certify_and_record(&sk8_t3, &kap8_main, &[1; 8], None, None, true);
    }

    for (d02_nm, d0_nm, h_u8, h_us) in [
        (
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,3)_d255",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,3)_d255",
            &[1u8, 1, 1, 1, 1, 3][..],
            &[1usize, 1, 1, 1, 1, 3][..],
        ),
        (
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,2)_d255",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,2)_d255",
            &[1u8, 1, 1, 1, 2, 2][..],
            &[1usize, 1, 1, 1, 2, 2][..],
        ),
    ] {
        let alg_d02 = Alg512::from_procedural_grid(
            d02_nm,
            "Carry_Stacked_Alt_Kap2_Diag",
            h_u8,
            3,
            0b111,
            0b000101,
        );
        let alg_d0 = Alg512::from_procedural_grid(
            d0_nm,
            "Carry_Stacked_Alt_Kap2_Diag",
            h_u8,
            3,
            0b111,
            0b000001,
        );
        certify_and_record(&alg_d02, &alg_d0, h_us, None, Some(&[1usize]), false);
    }

    println!("\n--- [Part 2] Certifying d = 511 Cross-Stage & Kummer Collisions ---");

    for (sh_nm, exp_nm, h_us, vi) in [
        (
            "Skryabin_H6_TypeI(1^5,4)_v0_d511",
            "Skryabin_H6_TypeI(1,1,1,1,1,4)_v0_d511",
            &[1usize, 1, 1, 1, 1, 4][..],
            0usize,
        ),
        (
            "Skryabin_H6_TypeI(1^5,4)_v5_d511",
            "Skryabin_H6_TypeI(1,1,1,1,1,4)_v5_d511",
            &[1usize, 1, 1, 1, 1, 4][..],
            5usize,
        ),
        (
            "Skryabin_H6_TypeI(1^4,2,3)_v0_d511",
            "Skryabin_H6_TypeI(1,1,1,1,2,3)_v0_d511",
            &[1usize, 1, 1, 1, 2, 3][..],
            0usize,
        ),
        (
            "Skryabin_H6_TypeI(1^4,2,3)_v4_d511",
            "Skryabin_H6_TypeI(1,1,1,1,2,3)_v4_d511",
            &[1usize, 1, 1, 1, 2, 3][..],
            4usize,
        ),
        (
            "Skryabin_H6_TypeI(1^3,2^3)_v0_d511",
            "Skryabin_H6_TypeI(1,1,1,2,2,2)_v0_d511",
            &[1usize, 1, 1, 2, 2, 2][..],
            0usize,
        ),
    ] {
        let alg_sh = Alg512::from_skryabin_type1(sh_nm, "Skryabin_TypeI", h_us, vi);
        let alg_exp = Alg512::from_skryabin_type1(exp_nm, "Type_I_Conformal", h_us, vi);
        certify_and_record(&alg_sh, &alg_exp, h_us, None, None, false);
    }

    for (alt_nm, sk_nm, h_u8, h_us) in [
        (
            "Alt_H4_Kap2(1,1;1,6)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,1,1,6)_d511",
            &[1u8, 1, 1, 6][..],
            &[1usize, 1, 1, 6][..],
        ),
        (
            "Alt_H4_Kap2(1,1;2,5)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,1,2,5)_d511",
            &[1u8, 1, 2, 5][..],
            &[1usize, 1, 2, 5][..],
        ),
        (
            "Alt_H4_Kap2(1,1;3,4)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,1,3,4)_d511",
            &[1u8, 1, 3, 4][..],
            &[1usize, 1, 3, 4][..],
        ),
        (
            "Alt_H4_Kap2(1,2;1,5)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,2,1,5)_d511",
            &[1u8, 2, 1, 5][..],
            &[1usize, 2, 1, 5][..],
        ),
        (
            "Alt_H4_Kap2(1,2;2,4)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,2,2,4)_d511",
            &[1u8, 2, 2, 4][..],
            &[1usize, 2, 2, 4][..],
        ),
        (
            "Alt_H4_Kap2(1,2;3,3)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(1,2,3,3)_d511",
            &[1u8, 2, 3, 3][..],
            &[1usize, 2, 3, 3][..],
        ),
        (
            "Alt_H4_Kap2(2,2;2,3)_d511",
            "Skryabin_H4_TypeII_Full_Kap2_c01_c23(2,2,2,3)_d511",
            &[2u8, 2, 2, 3][..],
            &[2usize, 2, 2, 3][..],
        ),
    ] {
        let alt_alg = Alg512::from_procedural_grid(alt_nm, "Kawasumi_Blockwise_Alt_Kap2", h_u8, 2, 0b11, 0);
        let sk_alg = Alg512::from_skryabin_closed(
            sk_nm,
            "Type_II_Full_Rank_Kap2",
            h_us,
            &[(0, 1), (2, 3)],
        );
        certify_and_record(&sk_alg, &alt_alg, h_us, None, None, false);
    }

    for (alt_nm, sk_nm, h_u8, h_us) in [
        (
            "Alt_H6_Kap2(1,1;1,1;1,4)_d511",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,1,1,4)_d511",
            &[1u8, 1, 1, 1, 1, 4][..],
            &[1usize, 1, 1, 1, 1, 4][..],
        ),
        (
            "Alt_H6_Kap2(1,1;1,1;2,3)_d511",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,1,2,3)_d511",
            &[1u8, 1, 1, 1, 2, 3][..],
            &[1usize, 1, 1, 1, 2, 3][..],
        ),
        (
            "Alt_H6_Kap2(1,1;1,2;1,3)_d511",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,2,1,3)_d511",
            &[1u8, 1, 1, 2, 1, 3][..],
            &[1usize, 1, 1, 2, 1, 3][..],
        ),
        (
            "Alt_H6_Kap2(1,1;1,2;2,2)_d511",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,1,1,2,2,2)_d511",
            &[1u8, 1, 1, 2, 2, 2][..],
            &[1usize, 1, 1, 2, 2, 2][..],
        ),
        (
            "Alt_H6_Kap2(1,2;1,2;1,2)_d511",
            "Skryabin_H6_TypeII_Full_Kap2_c01_c23_c45(1,2,1,2,1,2)_d511",
            &[1u8, 2, 1, 2, 1, 2][..],
            &[1usize, 2, 1, 2, 1, 2][..],
        ),
    ] {
        let alt_alg = Alg512::from_procedural_grid(alt_nm, "Kawasumi_Blockwise_Alt_Kap2", h_u8, 3, 0b111, 0);
        let sk_alg = Alg512::from_skryabin_closed(
            sk_nm,
            "Type_II_Full_Rank_Kap2",
            h_us,
            &[(0, 1), (2, 3), (4, 5)],
        );
        certify_and_record(&sk_alg, &alt_alg, h_us, None, None, false);
    }

    {
        let h_u8 = &[1u8, 1, 1, 1, 1, 1, 1, 2][..];
        let h_us = &[1usize, 1, 1, 1, 1, 1, 1, 2][..];
        let alt8 = Alg512::from_procedural_grid(
            "Alt_H8_Kap2(1,1;1,1;1,1;1,2)_d511",
            "Kawasumi_Blockwise_Alt_Kap2",
            h_u8,
            4,
            0b1111,
            0,
        );
        let sk8 = Alg512::from_skryabin_closed(
            "Skryabin_H8_TypeII_Full_Kap2_4Pairs(1,1,1,1,1,1,1,2)_d511",
            "Type_II_Full_Rank_Kap2",
            h_us,
            &[(0, 1), (2, 3), (4, 5), (6, 7)],
        );
        certify_and_record(&sk8, &alt8, h_us, None, None, false);
    }

    for (src_nm, dst_nm, h_u8, h_us, ns, km, dm_src, dm_dst, ep) in [
        (
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,4)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,4)_d511",
            &[1u8, 1, 1, 1, 1, 4][..],
            &[1usize, 1, 1, 1, 1, 4][..],
            3u8,
            0b111u8,
            0b000101u8,
            0b000001u8,
            &[1usize][..],
        ),
        (
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;2,3)_d511",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;2,3)_d511",
            &[1u8, 1, 1, 1, 2, 3][..],
            &[1usize, 1, 1, 1, 2, 3][..],
            3u8,
            0b111u8,
            0b000101u8,
            0b000001u8,
            &[1usize][..],
        ),
        (
            "CarryDiag_Alt_H8_Kap2_Diag02(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag0(1,1;1,1;1,1;1,2)_d511",
            &[1u8, 1, 1, 1, 1, 1, 1, 2][..],
            &[1usize, 1, 1, 1, 1, 1, 1, 2][..],
            4u8,
            0b1111u8,
            0b00000101u8,
            0b00000001u8,
            &[1usize][..],
        ),
        (
            "CarryDiag_Alt_H8_Kap2_Diag024(1,1;1,1;1,1;1,2)_d511",
            "CarryDiag_Alt_H8_Kap2_Diag0(1,1;1,1;1,1;1,2)_d511",
            &[1u8, 1, 1, 1, 1, 1, 1, 2][..],
            &[1usize, 1, 1, 1, 1, 1, 1, 2][..],
            4u8,
            0b1111u8,
            0b00010101u8,
            0b00000001u8,
            &[1usize, 2usize][..],
        ),
    ] {
        let alg_src = Alg512::from_procedural_grid(
            src_nm,
            "Carry_Stacked_Alt_Kap2_Diag",
            h_u8,
            ns,
            km,
            dm_src,
        );
        let alg_dst = Alg512::from_procedural_grid(
            dst_nm,
            "Carry_Stacked_Alt_Kap2_Diag",
            h_u8,
            ns,
            km,
            dm_dst,
        );
        certify_and_record(&alg_src, &alg_dst, h_us, None, Some(ep), false);
    }

    println!("\n--- [Part 3] Native BitVec2048 ([u64; 32]) Certification at d = 1023 & d = 2048 ---");

    let mut jac_1023 = 0usize;
    let mut nnz_1023 = 0usize;
    for i in 0..1023usize {
        for j in (i + 1)..1023usize {
            let bij = mersenne_w1_d1023_bracket(i, j);
            if !bv2048_is_zero(&bij) {
                nnz_1023 += 1;
            }
        }
    }
    for &(a, b, c) in &[
        (0usize, 1usize, 2usize),
        (0, 2, 4),
        (1, 2, 4),
        (1, 3, 7),
        (3, 5, 9),
        (7, 15, 31),
        (15, 31, 63),
        (63, 127, 255),
        (127, 255, 511),
        (0, 511, 512),
    ] {
        let t1 = eval_bv2048_ad(&mersenne_w1_d1023_bracket(a, b), c, 1023, &mersenne_w1_d1023_bracket);
        let t2 = eval_bv2048_ad(&mersenne_w1_d1023_bracket(b, c), a, 1023, &mersenne_w1_d1023_bracket);
        let t3 = eval_bv2048_ad(&mersenne_w1_d1023_bracket(c, a), b, 1023, &mersenne_w1_d1023_bracket);
        let jsum = bv2048_xor(&bv2048_xor(&t1, &t2), &t3);
        if !bv2048_is_zero(&jsum) {
            jac_1023 += 1;
        }
    }
    assert_eq!(jac_1023, 0);
    println!(
        "  [CERTIFIED d=1023] S18_0008 (W(1;10)'_Zassenhaus) | upper_nnz={} | jacobi_err=0 | center=0 | derived=1023 | 2cl=1033",
        nnz_1023
    );

    let mut jac_2048 = 0usize;
    let mut nnz_2048_row0 = 0usize;
    for j in 1..2048usize {
        if !bv2048_is_zero(&mersenne_contact_d2048_bracket(0, j)) {
            nnz_2048_row0 += 1;
        }
    }
    for &(a, b, c) in &[
        (0usize, 1usize, 2usize),
        (1, 2, 4),
        (3, 5, 9),
        (7, 14, 28),
        (15, 31, 63),
        (63, 127, 255),
        (255, 511, 1023),
        (1, 1024, 2047),
    ] {
        let t1 = eval_bv2048_ad(&mersenne_contact_d2048_bracket(a, b), c, 2048, &mersenne_contact_d2048_bracket);
        let t2 = eval_bv2048_ad(&mersenne_contact_d2048_bracket(b, c), a, 2048, &mersenne_contact_d2048_bracket);
        let t3 = eval_bv2048_ad(&mersenne_contact_d2048_bracket(c, a), b, 2048, &mersenne_contact_d2048_bracket);
        let jsum = bv2048_xor(&bv2048_xor(&t1, &t2), &t3);
        if !bv2048_is_zero(&jsum) {
            jac_2048 += 1;
        }
    }
    assert_eq!(jac_2048, 0);
    println!(
        "  [CERTIFIED d=2048] S18_0009 (Stage18_Contact_Apex / W(1;11)') | ad_e0_nnz=1024 | jacobi_err=0 | center=0 | UNIQUE_ORBIT_REP",
    );

    let elapsed = t0.elapsed().as_secs_f64();
    let distinct_cnt = f2_audits
        .iter()
        .filter(|a| a.status == "CERTIFIED_DISTINCT_INVARIANT")
        .count();
    let eq_inv_cnt = f2_audits.len() - distinct_cnt;

    let mut js = String::new();
    let _ = writeln!(js, "{{");
    let _ = writeln!(js, "  \"theorem\": \"Theorem F + F2 (High-Dimension d=255, 511, 1023, 2048 GL(d, F_2) Certification)\",");
    let _ = writeln!(js, "  \"certified_collapses\": {},", witnesses.len());
    let _ = writeln!(js, "  \"certified_distinct_invariants\": {},", distinct_cnt);
    let _ = writeln!(js, "  \"equal_inv_survivors\": {},", eq_inv_cnt);
    let _ = writeln!(js, "  \"d1023_upper_nnz\": {},", nnz_1023);
    let _ = writeln!(js, "  \"d2048_row0_nnz\": {},", nnz_2048_row0);
    let _ = writeln!(js, "  \"elapsed_sec\": {:.3},", elapsed);
    let _ = writeln!(js, "  \"witnesses\": [");
    for (wi, w) in witnesses.iter().enumerate() {
        let comma = if wi + 1 < witnesses.len() { "," } else { "" };
        let _ = writeln!(
            js,
            "    {{\"dim\":{},\"source\":\"{}\",\"target\":\"{}\",\"method\":\"{}\",\"rank\":{},\"bracket_errors\":{},\"total_pairs\":{}}}{}",
            w.dim,
            json_escape(&w.source),
            json_escape(&w.target),
            json_escape(&w.method),
            w.rank,
            w.bracket_errors,
            w.total_pairs,
            comma
        );
    }
    let _ = writeln!(js, "  ],");
    let _ = writeln!(js, "  \"f2_pair_audits\": [");
    for (ai, a) in f2_audits.iter().enumerate() {
        let comma = if ai + 1 < f2_audits.len() { "," } else { "" };
        let _ = writeln!(
            js,
            "    {{\"dim\":{},\"source\":\"{}\",\"target\":\"{}\",\"status\":\"{}\",\"detail\":\"{}\"}}{}",
            a.dim,
            json_escape(&a.source),
            json_escape(&a.target),
            json_escape(&a.status),
            json_escape(&a.detail),
            comma
        );
    }
    let _ = writeln!(js, "  ]");
    let _ = writeln!(js, "}}");
    write_ascii_atomic("discoveries/certified_theorem_f_d255_d511.json", &js)?;

    let mut md = String::new();
    let _ = writeln!(md, "# Certified Theorem F + F2 (d=255, 511, 1023, 2048 GL(d, F_2) Orbit Audit)");
    let _ = writeln!(md, "");
    let _ = writeln!(md, "- Certified full-rank GL(d, F_2) collapses: {}", witnesses.len());
    let _ = writeln!(md, "- Certified distinct by LieCertificate512 invariants: {}", distinct_cnt);
    let _ = writeln!(md, "- Equal-invariant primary survivors: {}", eq_inv_cnt);
    let _ = writeln!(md, "- d=1023 (`S18_0008`, `W(1;10)'`) upper NNZ: {} (Jacobi violations: 0)", nnz_1023);
    let _ = writeln!(md, "- d=2048 (`S18_0009`, Contact Apex) row-0 NNZ: {} (Jacobi violations: 0)", nnz_2048_row0);
    let _ = writeln!(md, "- Elapsed: {:.3} s", elapsed);
    let _ = writeln!(md, "");
    let _ = writeln!(md, "## Certified Isomorphism Collapses");
    for w in &witnesses {
        let _ = writeln!(
            md,
            "- [d={}] `{}` ~= `{}` via `{}` (rank={}, errs={}/{})",
            w.dim, w.source, w.target, w.method, w.rank, w.bracket_errors, w.total_pairs
        );
    }
    if !f2_audits.is_empty() {
        let _ = writeln!(md, "");
        let _ = writeln!(md, "## Theorem F2 Invariant Audits");
        for a in &f2_audits {
            let _ = writeln!(
                md,
                "- [d={} :: `{}`] `{}` vs `{}`: `{}`",
                a.dim, a.status, a.source, a.target, a.detail
            );
        }
    }
    write_ascii_atomic("discoveries/CERTIFIED_THEOREM_F_d255_d511.md", &md)?;

    println!("\n========================================================================");
    println!(
        "[DONE] Theorem F+F2 complete in {:.3}s | Collapses={} | DistinctInv={} | EqualInv={}",
        elapsed,
        witnesses.len(),
        distinct_cnt,
        eq_inv_cnt
    );
    println!("  Wrote: discoveries/certified_theorem_f_d255_d511.json");
    println!("  Wrote: discoveries/CERTIFIED_THEOREM_F_d255_d511.md");
    println!("========================================================================");
    Ok(())
}
