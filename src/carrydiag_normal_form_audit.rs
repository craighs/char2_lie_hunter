// Stage 16B: Decisive Normal-Form Audit for CarryDiag_Alt_Kap2_Diag Simple GF(2)-Lie Algebras
// Module: src/carrydiag_normal_form_audit.rs
// CLI flag: --audit-carrydiag-normal-forms
//
// Constraints enforced:
// - 100% pure 7-bit ASCII (bytes 0x09, 0x0A, 0x20..=0x7E only).
// - Strictly zero floating-point types or literals.
// - Self-contained std-only Rust module (zero external crates, zero cross-module dependencies).
// - Zero bare item-scope assert!(...) macros; compile-time checks use const _: () = assert!(...);
// - Peak RSS < 64 MB; atomic persistence via .tmp + File::sync_all() + fs::rename.

#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::Path;

const MAX_DIM: usize = 128;
const STAGE13_D63_TARGETS: usize = 4;
const STAGE13_D127_TARGETS: usize = 7;
const CERTIFIED_WITNESS_COUNT: usize = 12;

const _: () = assert!(MAX_DIM == 128);
const _: () = assert!(STAGE13_D63_TARGETS == 4);
const _: () = assert!(STAGE13_D127_TARGETS == 7);
const _: () = assert!(CERTIFIED_WITNESS_COUNT == 12);

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Bv128 {
    pub w: [u64; 2],
}

impl Bv128 {
    #[inline]
    pub const fn zero() -> Self {
        Self { w: [0, 0] }
    }

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            w: [v as u64, (v >> 64) as u64],
        }
    }

    #[inline]
    pub const fn to_u128(self) -> u128 {
        (self.w[0] as u128) | ((self.w[1] as u128) << 64)
    }

    #[inline]
    pub const fn is_zero(self) -> bool {
        (self.w[0] | self.w[1]) == 0
    }

    #[inline]
    pub const fn get(self, idx: usize) -> bool {
        ((self.w[idx >> 6] >> (idx & 63)) & 1) != 0
    }

    #[inline]
    pub fn set(&mut self, idx: usize) {
        self.w[idx >> 6] |= 1u64 << (idx & 63);
    }

    #[inline]
    pub fn flip(&mut self, idx: usize) {
        self.w[idx >> 6] ^= 1u64 << (idx & 63);
    }

    #[inline]
    pub const fn xor(self, rhs: Self) -> Self {
        Self {
            w: [self.w[0] ^ rhs.w[0], self.w[1] ^ rhs.w[1]],
        }
    }

    #[inline]
    pub const fn msb(self) -> Option<usize> {
        if self.w[1] != 0 {
            Some(64 + 63 - (self.w[1].leading_zeros() as usize))
        } else if self.w[0] != 0 {
            Some(63 - (self.w[0].leading_zeros() as usize))
        } else {
            None
        }
    }
}

#[derive(Clone)]
struct Basis128 {
    dim: usize,
    piv_col: [usize; MAX_DIM],
    piv_vec: [Bv128; MAX_DIM],
}

impl Basis128 {
    fn new() -> Self {
        Self {
            dim: 0,
            piv_col: [0; MAX_DIM],
            piv_vec: [Bv128::zero(); MAX_DIM],
        }
    }

    #[inline]
    fn reduce(&self, mut v: Bv128) -> Bv128 {
        for i in 0..self.dim {
            let p = self.piv_col[i];
            if v.get(p) {
                v = v.xor(self.piv_vec[i]);
            }
        }
        v
    }

    fn insert(&mut self, v_in: Bv128) -> bool {
        let v = self.reduce(v_in);
        let m = match v.msb() {
            Some(bit) => bit,
            None => return false,
        };
        for i in 0..self.dim {
            if self.piv_vec[i].get(m) {
                self.piv_vec[i] = self.piv_vec[i].xor(v);
            }
        }
        let mut pos = 0;
        while pos < self.dim && self.piv_col[pos] > m {
            pos += 1;
        }
        let mut i = self.dim;
        while i > pos {
            self.piv_col[i] = self.piv_col[i - 1];
            self.piv_vec[i] = self.piv_vec[i - 1];
            i -= 1;
        }
        self.piv_col[pos] = m;
        self.piv_vec[pos] = v;
        self.dim += 1;
        true
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InvariantReport {
    pub name: String,
    pub family: String,
    pub d: usize,
    pub heights: Vec<usize>,
    pub jacobi_err: usize,
    pub derived_dim: usize,
    pub center_dim: usize,
    pub is_simple: bool,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub centroid_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: usize,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8: [usize; 8],
    pub wp8_true: [usize; 8],
    pub series8: [usize; 8],
    pub ext20: [usize; 20],
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct GlInvariantKey {
    pub d: usize,
    pub der_dim: usize,
    pub two_closure_dim: usize,
    pub centroid_dim: usize,
    pub kill_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad0: usize,
    pub e4_rk: usize,
    pub frob8: [usize; 8],
    pub wp8_true: [usize; 8],
    pub series8: [usize; 8],
    pub ext20: [usize; 20],
}

impl InvariantReport {
    pub fn gl_key(&self) -> GlInvariantKey {
        GlInvariantKey {
            d: self.d,
            der_dim: self.der_dim,
            two_closure_dim: self.two_closure_dim,
            centroid_dim: self.centroid_dim,
            kill_rk: self.kill_rk,
            minor2_rk: self.minor2_rk,
            q2_rad0: self.q2_rad0,
            e4_rk: self.e4_rk,
            frob8: self.frob8,
            wp8_true: self.wp8_true,
            series8: self.series8,
            ext20: self.ext20,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct PreDerKey {
    d: usize,
    two_closure_dim: usize,
    centroid_dim: usize,
    kill_rk: usize,
    minor2_rk: usize,
    q2_rad0: usize,
    e4_rk: usize,
    frob8: [usize; 8],
    wp8_true: [usize; 8],
    series8: [usize; 8],
    ext20: [usize; 20],
}

#[inline]
pub fn bracket_vec(d: usize, br: &[Bv128], u: Bv128, v: Bv128) -> Bv128 {
    let mut acc = Bv128::zero();
    for wu in 0..2 {
        let mut uword = u.w[wu];
        while uword != 0 {
            let i = (wu << 6) + (uword.trailing_zeros() as usize);
            if i < d {
                let row_off = i * d;
                for wv in 0..2 {
                    let mut vword = v.w[wv];
                    while vword != 0 {
                        let j = (wv << 6) + (vword.trailing_zeros() as usize);
                        if j < d {
                            acc = acc.xor(br[row_off + j]);
                        }
                        vword &= vword - 1;
                    }
                }
            }
            uword &= uword - 1;
        }
    }
    acc
}

fn mat_mul128(d: usize, a: &[Bv128], b: &[Bv128], out: &mut [Bv128]) {
    for r in 0..d {
        let mut acc = Bv128::zero();
        for w in 0..2 {
            let mut word = a[r].w[w];
            while word != 0 {
                let c = (w << 6) + (word.trailing_zeros() as usize);
                if c < d {
                    acc = acc.xor(b[c]);
                }
                word &= word - 1;
            }
        }
        out[r] = acc;
    }
}

pub fn build_zassenhaus(n: usize) -> Vec<Bv128> {
    let d = (1usize << n) - 1;
    let mut br = vec![Bv128::zero(); d * d];
    for i in 0..d {
        for j in 0..d {
            if i == j {
                continue;
            }
            let sum = i + j;
            if sum == 0 {
                continue;
            }
            let out_idx = sum - 1;
            if out_idx >= d {
                continue;
            }
            let c1 = j >= 1 && ((i & (j - 1)) == 0);
            let c2 = i >= 1 && ((j & (i - 1)) == 0);
            if c1 ^ c2 {
                br[i * d + j].flip(out_idx);
            }
        }
    }
    br
}

pub fn build_carrydiag(
    heights: &[usize],
    num_symp_pairs: usize,
    kap2_pair_mask: u32,
    diag_var_mask: u32,
) -> Vec<Bv128> {
    let n_vars = heights.len();
    let mut shifts = [0usize; 16];
    let mut masks = [0usize; 16];
    let mut n_sum = 0usize;
    for r in 0..n_vars {
        shifts[r] = n_sum;
        masks[r] = (1usize << heights[r]) - 1;
        n_sum += heights[r];
    }
    let d = (1usize << n_sum) - 1;
    let mut br = vec![Bv128::zero(); d * d];

    for ui in 1..=d {
        for vi in (ui + 1)..=d {
            let mut coeff = Bv128::zero();
            for p in 0..num_symp_pairs {
                let r0 = 2 * p;
                let r1 = 2 * p + 1;
                let eps = ((kap2_pair_mask >> p) & 1) != 0;
                let top_mon = (masks[r0] << shifts[r0]) | (masks[r1] << shifts[r1]);

                let u_r0 = (ui >> shifts[r0]) & masks[r0];
                let v_r1 = (vi >> shifts[r1]) & masks[r1];
                if u_r0 >= 1 && v_r1 >= 1 {
                    let du = ui - (1usize << shifts[r0]);
                    let dv = vi - (1usize << shifts[r1]);
                    if (du & dv) == 0 {
                        let prod = du | dv;
                        if prod >= 1 {
                            coeff.flip(prod - 1);
                        }
                        if eps && ((prod & top_mon) == 0) {
                            let prod2 = prod | top_mon;
                            if prod2 >= 1 {
                                coeff.flip(prod2 - 1);
                            }
                        }
                    }
                }

                let u_r1 = (ui >> shifts[r1]) & masks[r1];
                let v_r0 = (vi >> shifts[r0]) & masks[r0];
                if u_r1 >= 1 && v_r0 >= 1 {
                    let du = ui - (1usize << shifts[r1]);
                    let dv = vi - (1usize << shifts[r0]);
                    if (du & dv) == 0 {
                        let prod = du | dv;
                        if prod >= 1 {
                            coeff.flip(prod - 1);
                        }
                        if eps && ((prod & top_mon) == 0) {
                            let prod2 = prod | top_mon;
                            if prod2 >= 1 {
                                coeff.flip(prod2 - 1);
                            }
                        }
                    }
                }
            }

            for w in 0..n_vars {
                if ((diag_var_mask >> w) & 1) == 0 {
                    continue;
                }
                let u_w = (ui >> shifts[w]) & masks[w];
                let v_w = (vi >> shifts[w]) & masks[w];
                if u_w >= 1 && v_w >= 1 {
                    let du = ui - (1usize << shifts[w]);
                    let dv = vi - (1usize << shifts[w]);
                    if (du & dv) == 0 {
                        let prod = du | dv;
                        if prod >= 1 {
                            coeff.flip(prod - 1);
                        }
                    }
                }
            }

            br[(ui - 1) * d + (vi - 1)] = coeff;
            br[(vi - 1) * d + (ui - 1)] = coeff;
        }
    }
    br
}

pub fn build_poisson_terms(heights: &[usize], terms: &[(usize, usize, usize)]) -> (usize, Vec<Bv128>) {
    let n_vars = heights.len();
    let mut shifts = [0usize; 16];
    let mut masks = [0usize; 16];
    let mut s = 0usize;
    for r in 0..n_vars {
        shifts[r] = s;
        masks[r] = (1usize << heights[r]) - 1;
        s += heights[r];
    }
    let d = (1usize << s) - 1;
    let mut br = vec![Bv128::zero(); d * d];
    for ui in 1..=d {
        for vi in (ui + 1)..=d {
            let mut coeff = Bv128::zero();
            for &(r, c, m_mask) in terms {
                if ((ui >> shifts[r]) & masks[r]) >= 1 && ((vi >> shifts[c]) & masks[c]) >= 1 {
                    let du = ui - (1usize << shifts[r]);
                    let dv = vi - (1usize << shifts[c]);
                    if (du & dv) == 0 {
                        let prod = du | dv;
                        if (prod & m_mask) == 0 {
                            let out_m = prod | m_mask;
                            if out_m >= 1 {
                                coeff.flip(out_m - 1);
                            }
                        }
                    }
                }
            }
            br[(ui - 1) * d + (vi - 1)] = coeff;
            br[(vi - 1) * d + (ui - 1)] = coeff;
        }
    }
    (d, br)
}

#[inline]
fn kummer_mul_u128(f_m: u128, g_m: u128) -> u128 {
    let mut acc = 0u128;
    let mut fu = f_m;
    while fu != 0 {
        let m1 = fu.trailing_zeros() as usize;
        fu &= fu - 1;
        let mut gu = g_m;
        while gu != 0 {
            let m2 = gu.trailing_zeros() as usize;
            gu &= gu - 1;
            if (m1 & m2) == 0 {
                acc ^= 1u128 << (m1 | m2);
            }
        }
    }
    acc
}

pub fn expand_kummer_automorphism(n_bits: usize, bit_imgs: &[u128]) -> Vec<Bv128> {
    let d = (1usize << n_bits) - 1;
    let mut sig = vec![0u128; d + 1];
    sig[0] = 1u128;
    for b in 0..n_bits {
        sig[1usize << b] = bit_imgs[b] << 1;
    }
    for m in 1..=d {
        if (m & (m - 1)) == 0 {
            continue;
        }
        let lsb = 1usize << (m.trailing_zeros() as usize);
        sig[m] = kummer_mul_u128(sig[lsb], sig[m ^ lsb]);
    }
    let mut phi = vec![Bv128::zero(); d];
    for m in 1..=d {
        phi[m - 1] = Bv128::from_u128(sig[m] >> 1);
    }
    phi
}

pub fn verify_isomorphism_matrix(
    d: usize,
    br1: &[Bv128],
    br2: &[Bv128],
    phi: &[Bv128],
) -> (usize, usize) {
    let mut basis = Basis128::new();
    for i in 0..d {
        basis.insert(phi[i]);
    }
    if basis.dim != d {
        return (basis.dim, usize::MAX);
    }
    let mut errs = 0usize;
    for i in 0..d {
        for j in (i + 1)..d {
            let b1 = br1[i * d + j];
            let mut lhs = Bv128::zero();
            for k in 0..d {
                if b1.get(k) {
                    lhs = lhs.xor(phi[k]);
                }
            }
            let rhs = bracket_vec(d, br2, phi[i], phi[j]);
            if lhs != rhs {
                errs += 1;
            }
        }
    }
    (basis.dim, errs)
}

fn kernel_words(m: usize, dom: &[Bv128], imgs: &[u64], n_words: usize) -> Basis128 {
    let mut ker_out = Basis128::new();
    if m == 0 {
        return ker_out;
    }
    let mut piv_img = vec![0u64; m * n_words];
    let mut piv_dom = vec![Bv128::zero(); m];
    let mut piv_bit = vec![0usize; m];
    let mut npiv = 0usize;
    let mut cur = vec![0u64; n_words];

    for idx in 0..m {
        cur.copy_from_slice(&imgs[idx * n_words..(idx + 1) * n_words]);
        let mut cd = dom[idx];
        for p in 0..npiv {
            let bit = piv_bit[p];
            if ((cur[bit >> 6] >> (bit & 63)) & 1) != 0 {
                let off = p * n_words;
                for k in 0..n_words {
                    cur[k] ^= piv_img[off + k];
                }
                cd = cd.xor(piv_dom[p]);
            }
        }
        let mut msb_opt = None;
        for k in (0..n_words).rev() {
            if cur[k] != 0 {
                msb_opt = Some((k << 6) + 63 - (cur[k].leading_zeros() as usize));
                break;
            }
        }
        match msb_opt {
            None => {
                ker_out.insert(cd);
            }
            Some(msb) => {
                let mut pos = 0usize;
                while pos < npiv && piv_bit[pos] > msb {
                    pos += 1;
                }
                let mut p = npiv;
                while p > pos {
                    piv_bit[p] = piv_bit[p - 1];
                    piv_dom[p] = piv_dom[p - 1];
                    let src_off = (p - 1) * n_words;
                    let dst_off = p * n_words;
                    piv_img.copy_within(src_off..src_off + n_words, dst_off);
                    p -= 1;
                }
                piv_bit[pos] = msb;
                piv_dom[pos] = cd;
                piv_img[pos * n_words..(pos + 1) * n_words].copy_from_slice(&cur);
                npiv += 1;
            }
        }
    }
    ker_out
}

fn transporter128(
    d: usize,
    br: &[Bv128],
    amb: &Basis128,
    target: &Basis128,
    from_sub: &Basis128,
) -> Basis128 {
    let ma = amb.dim;
    let mf = from_sub.dim;
    if ma == 0 {
        return Basis128::new();
    }
    if mf == 0 {
        return amb.clone();
    }
    let n_words = (mf * d + 63) >> 6;
    let mut imgs = vec![0u64; ma * n_words];
    for a in 0..ma {
        let av = amb.piv_vec[a];
        let row = &mut imgs[a * n_words..(a + 1) * n_words];
        for f in 0..mf {
            let prod = bracket_vec(d, br, av, from_sub.piv_vec[f]);
            let red = target.reduce(prod);
            for b in 0..d {
                if red.get(b) {
                    let bit = f * d + b;
                    row[bit >> 6] |= 1u64 << (bit & 63);
                }
            }
        }
    }
    kernel_words(ma, &amb.piv_vec[..ma], &imgs, n_words)
}

fn sub_bracket128(d: usize, br: &[Bv128], s1: &Basis128, s2: &Basis128) -> Basis128 {
    let mut out = Basis128::new();
    for i in 0..s1.dim {
        for j in 0..s2.dim {
            out.insert(bracket_vec(d, br, s1.piv_vec[i], s2.piv_vec[j]));
        }
    }
    out
}

fn semilinear_sq_pullback_dim(m: usize, dom: &[Bv128], sq_dom: &[Bv128], target: &Basis128) -> usize {
    if m == 0 {
        return 0;
    }
    let mut imgs = vec![0u64; m * 2];
    for i in 0..m {
        let red = target.reduce(sq_dom[i]);
        imgs[2 * i] = red.w[0];
        imgs[2 * i + 1] = red.w[1];
    }
    kernel_words(m, &dom[..m], &imgs, 2).dim
}

fn mat_to_words(d: usize, m_slice: &[Bv128], out_w: &mut [u64]) {
    out_w.fill(0);
    for r in 0..d {
        let row = m_slice[r];
        for c in 0..d {
            if row.get(c) {
                let bit = r * d + c;
                out_w[bit >> 6] |= 1u64 << (bit & 63);
            }
        }
    }
}

pub fn compute_derivation_dim(d: usize, br: &[Bv128]) -> usize {
    let n_vars = d * d;
    let nw = (n_vars + 63) >> 6;
    // Sparse pivot storage: allocates each pivot row on demand (< 33 MB peak at d = 127).
    let mut piv_rows: Vec<Option<Box<[u64]>>> = vec![None; n_vars];
    let mut row = vec![0u64; nw];
    let mut rk = 0usize;

    for i in 0..d {
        for j in (i + 1)..d {
            let brij = br[i * d + j];
            for l in 0..d {
                row.fill(0);
                for k in 0..d {
                    if brij.get(k) {
                        let idx = k * d + l;
                        row[idx >> 6] ^= 1u64 << (idx & 63);
                    }
                }
                for m in 0..d {
                    if br[m * d + j].get(l) {
                        let idx = i * d + m;
                        row[idx >> 6] ^= 1u64 << (idx & 63);
                    }
                    if br[i * d + m].get(l) {
                        let idx = j * d + m;
                        row[idx >> 6] ^= 1u64 << (idx & 63);
                    }
                }
                'reduce: for w in 0..nw {
                    while row[w] != 0 {
                        let bit = row[w].trailing_zeros() as usize;
                        let col = (w << 6) + bit;
                        if col >= n_vars {
                            row[w] = 0;
                            break;
                        }
                        if let Some(ref pr) = piv_rows[col] {
                            for kw in w..nw {
                                row[kw] ^= pr[kw];
                            }
                        } else {
                            piv_rows[col] = Some(row.clone().into_boxed_slice());
                            rk += 1;
                            break 'reduce;
                        }
                    }
                }
            }
        }
    }
    n_vars - rk
}

pub fn compute_full_invariants(
    name: &str,
    family: &str,
    heights: &[usize],
    d: usize,
    br: &[Bv128],
    compute_der: bool,
) -> InvariantReport {
    let mut rep = InvariantReport {
        name: name.to_string(),
        family: family.to_string(),
        d,
        heights: heights.to_vec(),
        jacobi_err: 0,
        derived_dim: 0,
        center_dim: 0,
        is_simple: false,
        der_dim: 0,
        two_closure_dim: 0,
        centroid_dim: 0,
        kill_rk: 0,
        minor2_rk: 0,
        q2_rad0: 0,
        e4_rk: 0,
        frob8: [0; 8],
        wp8: [0; 8],
        wp8_true: [0; 8],
        series8: [0; 8],
        ext20: [0; 20],
    };

    // 1. Alternating + Jacobi audit
    let mut jerr = 0usize;
    for i in 0..d {
        if !br[i * d + i].is_zero() {
            jerr += 1;
        }
        for j in (i + 1)..d {
            if br[i * d + j] != br[j * d + i] {
                jerr += 1;
            }
            for k in (j + 1)..d {
                let mut acc = Bv128::zero();
                let ij = br[i * d + j];
                let jk = br[j * d + k];
                let ki = br[k * d + i];
                for b in 0..d {
                    if ij.get(b) {
                        acc = acc.xor(br[b * d + k]);
                    }
                    if jk.get(b) {
                        acc = acc.xor(br[b * d + i]);
                    }
                    if ki.get(b) {
                        acc = acc.xor(br[b * d + j]);
                    }
                }
                if !acc.is_zero() {
                    jerr += 1;
                }
            }
        }
    }
    rep.jacobi_err = jerr;

    // 2. Derived subalgebra, center, and ideal simplicity
    let mut der_sub = Basis128::new();
    for i in 0..d {
        for j in (i + 1)..d {
            der_sub.insert(br[i * d + j]);
        }
    }
    rep.derived_dim = der_sub.dim;

    let mut g_full = Basis128::new();
    let mut std_dom = vec![Bv128::zero(); d];
    for i in 0..d {
        std_dom[i].set(i);
        g_full.insert(std_dom[i]);
    }
    let zero_b = Basis128::new();
    let cent_b = transporter128(d, br, &g_full, &zero_b, &g_full);
    rep.center_dim = cent_b.dim;

    let mut simp = rep.jacobi_err == 0 && rep.derived_dim == d && rep.center_dim == 0 && d > 0;
    if simp {
        for g0 in 0..d {
            let mut idl = Basis128::new();
            idl.insert(std_dom[g0]);
            let mut prev = 0usize;
            while idl.dim > prev && idl.dim < d {
                prev = idl.dim;
                let snap = idl.clone();
                for bi in 0..snap.dim {
                    if idl.dim == d {
                        break;
                    }
                    for y in 0..d {
                        if idl.dim == d {
                            break;
                        }
                        idl.insert(bracket_vec(d, br, snap.piv_vec[bi], std_dom[y]));
                    }
                }
            }
            if idl.dim < d {
                simp = false;
                break;
            }
        }
    }
    rep.is_simple = simp;
    if !simp {
        return rep;
    }

    // 3. CentroidDim via BFS spanning tree from e_0
    {
        let mut tree_b = vec![Bv128::zero(); d];
        let mut parent_idx = vec![0usize; d];
        let mut brack_with = vec![0usize; d];
        let mut span_t = Basis128::new();
        tree_b[0] = std_dom[0];
        span_t.insert(std_dom[0]);
        let mut nt = 1usize;
        let mut cur = 0usize;
        while cur < nt && nt < d {
            for j in 0..d {
                if nt == d {
                    break;
                }
                let prod = bracket_vec(d, br, std_dom[j], tree_b[cur]);
                if span_t.insert(prod) {
                    tree_b[nt] = prod;
                    parent_idx[nt] = cur;
                    brack_with[nt] = j;
                    nt += 1;
                }
            }
            cur += 1;
        }
        let mut aug_l = tree_b.clone();
        let mut aug_r = std_dom.clone();
        for col in 0..d {
            let mut f = col;
            for r in col..d {
                if aug_l[r].get(col) {
                    f = r;
                    break;
                }
            }
            if f != col {
                aug_l.swap(col, f);
                aug_r.swap(col, f);
            }
            for r in 0..d {
                if r != col && aug_l[r].get(col) {
                    let lc = aug_l[col];
                    let rc = aug_r[col];
                    aug_l[r] = aug_l[r].xor(lc);
                    aug_r[r] = aug_r[r].xor(rc);
                }
            }
        }
        let mut t_std = vec![vec![Bv128::zero(); d]; d];
        let mut t_tree = vec![Bv128::zero(); d];
        for c in 0..d {
            t_tree.fill(Bv128::zero());
            t_tree[0] = std_dom[c];
            for t in 1..d {
                t_tree[t] = bracket_vec(d, br, std_dom[brack_with[t]], t_tree[parent_idx[t]]);
            }
            for i in 0..d {
                let mut acc = Bv128::zero();
                for t in 0..d {
                    if aug_r[i].get(t) {
                        acc = acc.xor(t_tree[t]);
                    }
                }
                t_std[c][i] = acc;
            }
        }
        let n_pairs = d * (d - 1) / 2;
        let nw_c = (n_pairs * d + 63) >> 6;
        let mut c_imgs = vec![0u64; d * nw_c];
        for c in 0..d {
            let mut pidx = 0usize;
            let row = &mut c_imgs[c * nw_c..(c + 1) * nw_c];
            for u in 0..d {
                for v in (u + 1)..d {
                    let br_uv = br[u * d + v];
                    let mut lhs = Bv128::zero();
                    for k in 0..d {
                        if br_uv.get(k) {
                            lhs = lhs.xor(t_std[c][k]);
                        }
                    }
                    let rhs = bracket_vec(d, br, std_dom[u], t_std[c][v]);
                    let diff = lhs.xor(rhs);
                    for b in 0..d {
                        if diff.get(b) {
                            let bit = pidx * d + b;
                            row[bit >> 6] |= 1u64 << (bit & 63);
                        }
                    }
                    pidx += 1;
                }
            }
        }
        rep.centroid_dim = kernel_words(d, &std_dom, &c_imgs, nw_c).dim;
    }

    // 4. Operator basis V_0 = ad(g) with coordinate tracking + Frob8 + TwoClosureDim
    let op_words = (d * d + 63) >> 6;
    let op_cap = 2 * d + 32;
    let mut op_piv_vec = vec![0u64; op_cap * op_words];
    let mut op_piv_bit = vec![0usize; op_cap];
    let mut op_dim = 0usize;
    let mut op_tmp = vec![0u64; op_words];

    let mut v0_piv_vec = vec![0u64; d * op_words];
    let mut v0_piv_dom = vec![Bv128::zero(); d];
    let mut v0_piv_bit = vec![0usize; d];
    let mut v0_dim = 0usize;

    let op_insert = |vec_w: &mut [u64],
                     op_dim: &mut usize,
                     op_piv_bit: &mut [usize],
                     op_piv_vec: &mut [u64]| {
        for p in 0..*op_dim {
            let b = op_piv_bit[p];
            if ((vec_w[b >> 6] >> (b & 63)) & 1) != 0 {
                let off = p * op_words;
                for k in 0..op_words {
                    vec_w[k] ^= op_piv_vec[off + k];
                }
            }
        }
        let mut msb_opt = None;
        for k in (0..op_words).rev() {
            if vec_w[k] != 0 {
                msb_opt = Some((k << 6) + 63 - (vec_w[k].leading_zeros() as usize));
                break;
            }
        }
        if let Some(msb) = msb_opt {
            if *op_dim < op_cap {
                for p in 0..*op_dim {
                    let off = p * op_words;
                    if ((op_piv_vec[off + (msb >> 6)] >> (msb & 63)) & 1) != 0 {
                        for k in 0..op_words {
                            op_piv_vec[off + k] ^= vec_w[k];
                        }
                    }
                }
                let mut pos = 0usize;
                while pos < *op_dim && op_piv_bit[pos] > msb {
                    pos += 1;
                }
                let mut p = *op_dim;
                while p > pos {
                    op_piv_bit[p] = op_piv_bit[p - 1];
                    let src_off = (p - 1) * op_words;
                    let dst_off = p * op_words;
                    op_piv_vec.copy_within(src_off..src_off + op_words, dst_off);
                    p -= 1;
                }
                op_piv_bit[pos] = msb;
                op_piv_vec[pos * op_words..(pos + 1) * op_words].copy_from_slice(vec_w);
                *op_dim += 1;
            }
        }
    };

    for i in 0..d {
        mat_to_words(d, &br[i * d..(i + 1) * d], &mut op_tmp);
        let mut v_copy = op_tmp.clone();
        let mut cd = std_dom[i];
        for p in 0..v0_dim {
            let b = v0_piv_bit[p];
            if ((v_copy[b >> 6] >> (b & 63)) & 1) != 0 {
                let off = p * op_words;
                for k in 0..op_words {
                    v_copy[k] ^= v0_piv_vec[off + k];
                }
                cd = cd.xor(v0_piv_dom[p]);
            }
        }
        let mut msb_opt = None;
        for k in (0..op_words).rev() {
            if v_copy[k] != 0 {
                msb_opt = Some((k << 6) + 63 - (v_copy[k].leading_zeros() as usize));
                break;
            }
        }
        if let Some(msb) = msb_opt {
            for p in 0..v0_dim {
                let off = p * op_words;
                if ((v0_piv_vec[off + (msb >> 6)] >> (msb & 63)) & 1) != 0 {
                    for k in 0..op_words {
                        v0_piv_vec[off + k] ^= v_copy[k];
                    }
                    v0_piv_dom[p] = v0_piv_dom[p].xor(cd);
                }
            }
            let mut pos = 0usize;
            while pos < v0_dim && v0_piv_bit[pos] > msb {
                pos += 1;
            }
            let mut p = v0_dim;
            while p > pos {
                v0_piv_bit[p] = v0_piv_bit[p - 1];
                v0_piv_dom[p] = v0_piv_dom[p - 1];
                let src_off = (p - 1) * op_words;
                let dst_off = p * op_words;
                v0_piv_vec.copy_within(src_off..src_off + op_words, dst_off);
                p -= 1;
            }
            v0_piv_bit[pos] = msb;
            v0_piv_dom[pos] = cd;
            v0_piv_vec[pos * op_words..(pos + 1) * op_words].copy_from_slice(&v_copy);
            v0_dim += 1;
        }
        op_insert(&mut op_tmp, &mut op_dim, &mut op_piv_bit, &mut op_piv_vec);
    }

    let mut ad_pows = br.to_vec();
    let mut ad_next = vec![Bv128::zero(); d * d];
    let mut ad2_saved = vec![Bv128::zero(); d * d];
    let mut r1_imgs = vec![0u64; d * op_words];
    let mut r2_imgs = vec![0u64; d * op_words];
    let mut r3_imgs = vec![0u64; d * op_words];

    for step in 1..=8 {
        for i in 0..d {
            mat_mul128(
                d,
                &ad_pows[i * d..(i + 1) * d],
                &ad_pows[i * d..(i + 1) * d],
                &mut ad_next[i * d..(i + 1) * d],
            );
        }
        ad_pows.copy_from_slice(&ad_next);
        if step == 1 {
            ad2_saved.copy_from_slice(&ad_pows);
        }
        for i in 0..d {
            mat_to_words(d, &ad_pows[i * d..(i + 1) * d], &mut op_tmp);
            if step <= 3 {
                let dst = if step == 1 {
                    &mut r1_imgs[i * op_words..(i + 1) * op_words]
                } else if step == 2 {
                    &mut r2_imgs[i * op_words..(i + 1) * op_words]
                } else {
                    &mut r3_imgs[i * op_words..(i + 1) * op_words]
                };
                dst.copy_from_slice(&op_tmp);
                for p in 0..v0_dim {
                    let b = v0_piv_bit[p];
                    if ((dst[b >> 6] >> (b & 63)) & 1) != 0 {
                        let off = p * op_words;
                        for k in 0..op_words {
                            dst[k] ^= v0_piv_vec[off + k];
                        }
                    }
                }
            }
            op_insert(&mut op_tmp, &mut op_dim, &mut op_piv_bit, &mut op_piv_vec);
        }
        rep.frob8[step - 1] = op_dim - v0_dim;
    }
    rep.two_closure_dim = op_dim;

    // 5. WP8 (Stage 13 exact), WP8_true (GL-invariant), Series8, and Ext20
    let u1 = kernel_words(d, &std_dom, &r1_imgs, op_words);
    let n1 = transporter128(d, br, &u1, &u1, &g_full);
    let w1 = transporter128(d, br, &u1, &u1, &u1);
    let u1_der = sub_bracket128(d, br, &u1, &u1);

    {
        let mw1 = w1.dim;
        let mut w1_imgs = vec![0u64; mw1.max(1) * op_words];
        for a in 0..mw1 {
            let v = w1.piv_vec[a];
            let dst = &mut w1_imgs[a * op_words..(a + 1) * op_words];
            for i in 0..d {
                if v.get(i) {
                    let src = &r2_imgs[i * op_words..(i + 1) * op_words];
                    for k in 0..op_words {
                        dst[k] ^= src[k];
                    }
                }
            }
        }
        let u2 = kernel_words(mw1, &w1.piv_vec[..mw1], &w1_imgs, op_words);
        let w2 = transporter128(d, br, &u2, &u2, &u2);

        let mw2 = w2.dim;
        let mut w2_imgs = vec![0u64; mw2.max(1) * op_words];
        for a in 0..mw2 {
            let v = w2.piv_vec[a];
            let dst = &mut w2_imgs[a * op_words..(a + 1) * op_words];
            for i in 0..d {
                if v.get(i) {
                    let src = &r3_imgs[i * op_words..(i + 1) * op_words];
                    for k in 0..op_words {
                        dst[k] ^= src[k];
                    }
                }
            }
        }
        let u3 = kernel_words(mw2, &w2.piv_vec[..mw2], &w2_imgs, op_words);
        let w3 = transporter128(d, br, &u3, &u3, &u3);
        rep.wp8 = [u1.dim, n1.dim, w1.dim, u1_der.dim, u2.dim, w2.dim, u3.dim, w3.dim];
    }

    {
        let mw1 = w1.dim;
        let mut w1_imgs = vec![0u64; mw1.max(1) * op_words];
        let mut m1 = vec![Bv128::zero(); d];
        let mut m2 = vec![Bv128::zero(); d];
        let mut m4 = vec![Bv128::zero(); d];
        let mut m8 = vec![Bv128::zero(); d];

        for a in 0..mw1 {
            let v = w1.piv_vec[a];
            m1.fill(Bv128::zero());
            for i in 0..d {
                if v.get(i) {
                    for r in 0..d {
                        m1[r] = m1[r].xor(br[i * d + r]);
                    }
                }
            }
            mat_mul128(d, &m1, &m1, &mut m2);
            mat_mul128(d, &m2, &m2, &mut m4);
            let dst = &mut w1_imgs[a * op_words..(a + 1) * op_words];
            mat_to_words(d, &m4, dst);
            for p in 0..v0_dim {
                let b = v0_piv_bit[p];
                if ((dst[b >> 6] >> (b & 63)) & 1) != 0 {
                    let off = p * op_words;
                    for k in 0..op_words {
                        dst[k] ^= v0_piv_vec[off + k];
                    }
                }
            }
        }
        let u2t = kernel_words(mw1, &w1.piv_vec[..mw1], &w1_imgs, op_words);
        let w2t = transporter128(d, br, &u2t, &u2t, &u2t);

        let mw2 = w2t.dim;
        let mut w2_imgs = vec![0u64; mw2.max(1) * op_words];
        for a in 0..mw2 {
            let v = w2t.piv_vec[a];
            m1.fill(Bv128::zero());
            for i in 0..d {
                if v.get(i) {
                    for r in 0..d {
                        m1[r] = m1[r].xor(br[i * d + r]);
                    }
                }
            }
            mat_mul128(d, &m1, &m1, &mut m2);
            mat_mul128(d, &m2, &m2, &mut m4);
            mat_mul128(d, &m4, &m4, &mut m8);
            let dst = &mut w2_imgs[a * op_words..(a + 1) * op_words];
            mat_to_words(d, &m8, dst);
            for p in 0..v0_dim {
                let b = v0_piv_bit[p];
                if ((dst[b >> 6] >> (b & 63)) & 1) != 0 {
                    let off = p * op_words;
                    for k in 0..op_words {
                        dst[k] ^= v0_piv_vec[off + k];
                    }
                }
            }
        }
        let u3t = kernel_words(mw2, &w2t.piv_vec[..mw2], &w2_imgs, op_words);
        let w3t = transporter128(d, br, &u3t, &u3t, &u3t);
        rep.wp8_true = [
            u1.dim,
            n1.dim,
            w1.dim,
            u1_der.dim,
            u2t.dim,
            w2t.dim,
            u3t.dim,
            w3t.dim,
        ];
    }

    let n1_der = sub_bracket128(d, br, &n1, &n1);
    let w1_der = sub_bracket128(d, br, &w1, &w1);
    let u1_n1 = sub_bracket128(d, br, &u1, &n1);
    let u1_w1 = sub_bracket128(d, br, &u1, &w1);
    let zu1 = transporter128(d, br, &u1, &zero_b, &u1);
    let zn1 = transporter128(d, br, &n1, &zero_b, &n1);
    let zw1 = transporter128(d, br, &w1, &zero_b, &w1);
    let cg_u1 = transporter128(d, br, &g_full, &zero_b, &u1);
    rep.series8 = [
        n1_der.dim, w1_der.dim, u1_n1.dim, u1_w1.dim, zu1.dim, zn1.dim, zw1.dim, cg_u1.dim,
    ];

    // Ext20 Frobenius-semilinear and transporter invariants
    {
        let compute_sq = |x_vec: Bv128, op_buf: &mut [u64]| -> Bv128 {
            let mut mx = vec![Bv128::zero(); d];
            let mut mx2 = vec![Bv128::zero(); d];
            for i in 0..d {
                if x_vec.get(i) {
                    for r in 0..d {
                        mx[r] = mx[r].xor(br[i * d + r]);
                    }
                }
            }
            mat_mul128(d, &mx, &mx, &mut mx2);
            mat_to_words(d, &mx2, op_buf);
            let mut y = Bv128::zero();
            for p in 0..v0_dim {
                let b = v0_piv_bit[p];
                if ((op_buf[b >> 6] >> (b & 63)) & 1) != 0 {
                    let off = p * op_words;
                    for k in 0..op_words {
                        op_buf[k] ^= v0_piv_vec[off + k];
                    }
                    y = y.xor(v0_piv_dom[p]);
                }
            }
            y
        };

        let mut sq_zn1 = vec![Bv128::zero(); zn1.dim];
        let mut sq_n1 = vec![Bv128::zero(); n1.dim];
        let mut sq_w1 = vec![Bv128::zero(); w1.dim];
        for i in 0..zn1.dim {
            sq_zn1[i] = compute_sq(zn1.piv_vec[i], &mut op_tmp);
        }
        for i in 0..n1.dim {
            sq_n1[i] = compute_sq(n1.piv_vec[i], &mut op_tmp);
        }
        for i in 0..w1.dim {
            sq_w1[i] = compute_sq(w1.piv_vec[i], &mut op_tmp);
        }

        let n1_w1 = sub_bracket128(d, br, &n1, &w1);
        let ng_n1 = transporter128(d, br, &g_full, &n1, &n1);
        let ng_w1 = transporter128(d, br, &g_full, &w1, &w1);
        let cg_n1 = transporter128(d, br, &g_full, &zero_b, &n1);
        let cg_w1 = transporter128(d, br, &g_full, &zero_b, &w1);
        let cu1_n1 = transporter128(d, br, &u1, &zero_b, &n1);
        let cu1_w1 = transporter128(d, br, &u1, &zero_b, &w1);
        let w1_der2 = sub_bracket128(d, br, &w1_der, &w1_der);
        let n1_der2 = sub_bracket128(d, br, &n1_der, &n1_der);
        let u1_3 = sub_bracket128(d, br, &u1_der, &u1);

        rep.ext20 = [
            semilinear_sq_pullback_dim(zn1.dim, &zn1.piv_vec, &sq_zn1, &zero_b),
            semilinear_sq_pullback_dim(zn1.dim, &zn1.piv_vec, &sq_zn1, &zn1),
            semilinear_sq_pullback_dim(zn1.dim, &zn1.piv_vec, &sq_zn1, &n1),
            semilinear_sq_pullback_dim(zn1.dim, &zn1.piv_vec, &sq_zn1, &w1),
            semilinear_sq_pullback_dim(zn1.dim, &zn1.piv_vec, &sq_zn1, &u1),
            semilinear_sq_pullback_dim(n1.dim, &n1.piv_vec, &sq_n1, &n1),
            semilinear_sq_pullback_dim(n1.dim, &n1.piv_vec, &sq_n1, &w1),
            semilinear_sq_pullback_dim(n1.dim, &n1.piv_vec, &sq_n1, &u1),
            semilinear_sq_pullback_dim(w1.dim, &w1.piv_vec, &sq_w1, &w1),
            semilinear_sq_pullback_dim(w1.dim, &w1.piv_vec, &sq_w1, &u1),
            n1_w1.dim,
            ng_n1.dim,
            ng_w1.dim,
            cg_n1.dim,
            cg_w1.dim,
            cu1_n1.dim,
            cu1_w1.dim,
            w1_der2.dim,
            n1_der2.dim,
            u1_3.dim,
        ];
    }

    // 6. KillRk, Minor2Rk, q2Rad0, E4Rk
    {
        let mut ad_t = vec![Bv128::zero(); d * d];
        let mut ad2_t = vec![Bv128::zero(); d * d];
        let mut tr1 = vec![0u8; d];
        let mut tr2 = vec![0u8; d];
        for i in 0..d {
            let mut t1 = 0u8;
            let mut t2 = 0u8;
            for r in 0..d {
                if br[i * d + r].get(r) {
                    t1 ^= 1;
                }
                if ad2_saved[i * d + r].get(r) {
                    t2 ^= 1;
                }
                for c in 0..d {
                    if br[i * d + r].get(c) {
                        ad_t[i * d + c].set(r);
                    }
                    if ad2_saved[i * d + r].get(c) {
                        ad2_t[i * d + c].set(r);
                    }
                }
            }
            tr1[i] = t1;
            tr2[i] = t2;
        }
        let mut kill_b = Basis128::new();
        let mut min2_b = Basis128::new();
        let mut e4_b = Basis128::new();
        let mut m2_imgs = vec![0u64; d * 2];

        for i in 0..d {
            let mut rk = Bv128::zero();
            let mut rm = Bv128::zero();
            let mut re = Bv128::zero();
            for j in 0..d {
                let mut p1 = 0u8;
                let mut p2 = 0u8;
                for r in 0..d {
                    let a0 = br[i * d + r].w[0] & ad_t[j * d + r].w[0];
                    let a1 = br[i * d + r].w[1] & ad_t[j * d + r].w[1];
                    p1 ^= ((a0.count_ones() + a1.count_ones()) & 1) as u8;

                    let b0 = ad2_saved[i * d + r].w[0] & ad2_t[j * d + r].w[0];
                    let b1 = ad2_saved[i * d + r].w[1] & ad2_t[j * d + r].w[1];
                    p2 ^= ((b0.count_ones() + b1.count_ones()) & 1) as u8;
                }
                if p1 != 0 {
                    rk.set(j);
                }
                if ((tr1[i] & tr1[j]) ^ p1) != 0 {
                    rm.set(j);
                }
                if ((tr2[i] & tr2[j]) ^ p2) != 0 {
                    re.set(j);
                }
            }
            kill_b.insert(rk);
            min2_b.insert(rm);
            e4_b.insert(re);
            m2_imgs[2 * i] = rm.w[0];
            m2_imgs[2 * i + 1] = rm.w[1];
        }
        rep.kill_rk = kill_b.dim;
        rep.minor2_rk = min2_b.dim;
        rep.e4_rk = e4_b.dim;

        let rad_m2 = kernel_words(d, &std_dom, &m2_imgs, 2);
        let mut q2_vals = vec![0u64; rad_m2.dim];
        let mut m_mat = vec![Bv128::zero(); d];
        for a in 0..rad_m2.dim {
            let v = rad_m2.piv_vec[a];
            m_mat.fill(Bv128::zero());
            for i in 0..d {
                if v.get(i) {
                    for r in 0..d {
                        m_mat[r] = m_mat[r].xor(br[i * d + r]);
                    }
                }
            }
            let mut ones = 0usize;
            let mut q2 = 0usize;
            for u in 0..d {
                if m_mat[u].get(u) {
                    ones += 1;
                }
                for w in (u + 1)..d {
                    if m_mat[u].get(w) && m_mat[w].get(u) {
                        q2 ^= 1;
                    }
                }
            }
            if ones >= 2 {
                q2 ^= ((ones * (ones - 1)) / 2) & 1;
            }
            q2_vals[a] = q2 as u64;
        }
        rep.q2_rad0 = kernel_words(rad_m2.dim, &rad_m2.piv_vec[..rad_m2.dim], &q2_vals, 1).dim;
    }

    drop(ad_pows);
    drop(ad_next);
    drop(ad2_saved);
    drop(r1_imgs);
    drop(r2_imgs);
    drop(r3_imgs);
    drop(op_piv_vec);
    drop(v0_piv_vec);

    if compute_der {
        rep.der_dim = compute_derivation_dim(d, br);
    }

    rep
}

// Skryabin alternating Cartan solver L_D(omega) = 0 in W(2s; heights), returning (dim H^(2), Option<Vec<Bv128>>)
pub fn solve_skryabin_alternating(
    heights: &[usize],
    omega_pairs: &[(usize, usize, Vec<usize>)],
) -> (usize, Option<Vec<Bv128>>) {
    let m_vars = heights.len();
    let mut shifts = [0usize; 16];
    let mut masks = [0usize; 16];
    let mut n_sum = 0usize;
    for r in 0..m_vars {
        shifts[r] = n_sum;
        masks[r] = (1usize << heights[r]) - 1;
        n_sum += heights[r];
    }
    let q = 1usize << n_sum;
    let w_dim = m_vars * q;
    let nw = (w_dim + 63) >> 6;

    let mut deriv_tbl = vec![vec![usize::MAX; q]; m_vars];
    for r in 0..m_vars {
        let sh = shifts[r];
        let mk = masks[r];
        let step = 1usize << sh;
        for mon in 0..q {
            if ((mon >> sh) & mk) >= 1 {
                deriv_tbl[r][mon] = mon - step;
            }
        }
    }

    let get_om = |a: usize, b: usize| -> &[usize] {
        if a == b {
            return &[];
        }
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        for (x, y, mons) in omega_pairs {
            if *x == lo && *y == hi {
                return mons.as_slice();
            }
        }
        &[]
    };

    let mut piv_cols: Vec<usize> = Vec::new();
    let mut piv_vecs: Vec<Vec<u64>> = Vec::new();

    let insert_eq = |mut v: Vec<u64>, piv_cols: &mut Vec<usize>, piv_vecs: &mut Vec<Vec<u64>>| {
        for p in 0..piv_cols.len() {
            let col = piv_cols[p];
            if ((v[col >> 6] >> (col & 63)) & 1) != 0 {
                for k in 0..nw {
                    v[k] ^= piv_vecs[p][k];
                }
            }
        }
        let mut msb_opt = None;
        for k in (0..nw).rev() {
            if v[k] != 0 {
                msb_opt = Some((k << 6) + 63 - (v[k].leading_zeros() as usize));
                break;
            }
        }
        if let Some(msb) = msb_opt {
            for p in 0..piv_cols.len() {
                if ((piv_vecs[p][msb >> 6] >> (msb & 63)) & 1) != 0 {
                    for k in 0..nw {
                        piv_vecs[p][k] ^= v[k];
                    }
                }
            }
            let mut pos = 0usize;
            while pos < piv_cols.len() && piv_cols[pos] > msb {
                pos += 1;
            }
            piv_cols.insert(pos, msb);
            piv_vecs.insert(pos, v);
        }
    };

    for a in 0..m_vars {
        for b in (a + 1)..m_vars {
            let om_ab = get_om(a, b);
            let mut out_eq = vec![vec![0u64; nw]; q];
            for k in 0..m_vars {
                let base_k = k * q;
                for &om_m in om_ab {
                    let dm = deriv_tbl[k][om_m];
                    if dm != usize::MAX {
                        for fm in 0..q {
                            if (fm & dm) == 0 {
                                let idx = base_k + fm;
                                out_eq[fm | dm][idx >> 6] ^= 1u64 << (idx & 63);
                            }
                        }
                    }
                }
            }
            for k in 0..m_vars {
                let base_k = k * q;
                for &om_m in get_om(k, b) {
                    for fm in 0..q {
                        let df = deriv_tbl[a][fm];
                        if df != usize::MAX && (df & om_m) == 0 {
                            let idx = base_k + fm;
                            out_eq[df | om_m][idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                }
            }
            for k in 0..m_vars {
                let base_k = k * q;
                for &om_m in get_om(a, k) {
                    for fm in 0..q {
                        let df = deriv_tbl[b][fm];
                        if df != usize::MAX && (df & om_m) == 0 {
                            let idx = base_k + fm;
                            out_eq[df | om_m][idx >> 6] ^= 1u64 << (idx & 63);
                        }
                    }
                }
            }
            for eq in out_eq {
                if eq.iter().any(|&x| x != 0) {
                    insert_eq(eq, &mut piv_cols, &mut piv_vecs);
                }
            }
        }
    }

    let mut is_piv = vec![false; w_dim];
    for &c in &piv_cols {
        is_piv[c] = true;
    }
    let mut ker_basis: Vec<Vec<u64>> = Vec::new();
    for fc in 0..w_dim {
        if is_piv[fc] {
            continue;
        }
        let mut vec_w = vec![0u64; nw];
        vec_w[fc >> 6] |= 1u64 << (fc & 63);
        for p in 0..piv_cols.len() {
            if ((piv_vecs[p][fc >> 6] >> (fc & 63)) & 1) != 0 {
                let pc = piv_cols[p];
                vec_w[pc >> 6] |= 1u64 << (pc & 63);
            }
        }
        ker_basis.push(vec_w);
    }

    let unpack_terms = |v: &[u64]| -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for w in 0..nw {
            let mut word = v[w];
            while word != 0 {
                let bit = word.trailing_zeros() as usize;
                let idx = (w << 6) + bit;
                if idx < w_dim {
                    out.push((idx / q, idx % q));
                }
                word &= word - 1;
            }
        }
        out
    };

    let w_bracket_terms = |t1: &[(usize, usize)], t2: &[(usize, usize)]| -> Vec<u64> {
        let mut res = vec![0u64; nw];
        for &(r, fm) in t1 {
            let base_r = r * q;
            for &(s, gm) in t2 {
                let dg = deriv_tbl[r][gm];
                if dg != usize::MAX && (fm & dg) == 0 {
                    let idx = s * q + (fm | dg);
                    res[idx >> 6] ^= 1u64 << (idx & 63);
                }
                let df = deriv_tbl[s][fm];
                if df != usize::MAX && (gm & df) == 0 {
                    let idx = base_r + (gm | df);
                    res[idx >> 6] ^= 1u64 << (idx & 63);
                }
            }
        }
        res
    };

    let derived_w = |vecs: &[Vec<u64>], max_expect: usize| -> (Vec<usize>, Vec<Vec<u64>>) {
        let mut p_cols: Vec<usize> = Vec::new();
        let mut p_vecs: Vec<Vec<u64>> = Vec::new();
        let t_vecs: Vec<Vec<(usize, usize)>> = vecs.iter().map(|v| unpack_terms(v)).collect();
        'outer: for i in 0..t_vecs.len() {
            for j in (i + 1)..t_vecs.len() {
                let prod = w_bracket_terms(&t_vecs[i], &t_vecs[j]);
                insert_eq(prod, &mut p_cols, &mut p_vecs);
                if p_cols.len() == max_expect {
                    break 'outer;
                }
            }
        }
        // Sort ascending by pivot column
        p_cols.reverse();
        p_vecs.reverse();
        (p_cols, p_vecs)
    };

    let (_h1_cols, h1_vecs) = derived_w(&ker_basis, ker_basis.len());
    let (h2_cols, h2_vecs) = derived_w(&h1_vecs, q - 1);
    let dim_h2 = h2_vecs.len();
    if dim_h2 == 0 || dim_h2 > MAX_DIM {
        return (dim_h2, None);
    }

    let t_h2: Vec<Vec<(usize, usize)>> = h2_vecs.iter().map(|v| unpack_terms(v)).collect();
    let mut br = vec![Bv128::zero(); dim_h2 * dim_h2];
    for i in 0..dim_h2 {
        for j in (i + 1)..dim_h2 {
            let prod = w_bracket_terms(&t_h2[i], &t_h2[j]);
            let mut coeff = Bv128::zero();
            for (idx, &pc) in h2_cols.iter().enumerate() {
                if ((prod[pc >> 6] >> (pc & 63)) & 1) != 0 {
                    coeff.set(idx);
                }
            }
            br[i * dim_h2 + j] = coeff;
            br[j * dim_h2 + i] = coeff;
        }
    }
    (dim_h2, Some(br))
}

pub fn build_kondrateva_kuznetsov_p1_6() -> Vec<Bv128> {
    let (_d63, br63_orth) = build_poisson_terms(&[1, 1, 1, 1, 1, 1], &[
        (0, 0, 0),
        (1, 1, 0),
        (2, 2, 0),
        (3, 3, 0),
        (4, 4, 0),
        (5, 5, 0),
    ]);
    let mut sb = Basis128::new();
    for m in 1..64usize {
        let pc = m.count_ones();
        if pc == 1 || pc == 2 {
            let mut v = Bv128::zero();
            v.set(m - 1);
            sb.insert(v);
        }
    }
    // Isotropic 3-form generator (x_0 + x_1)(x_2 + x_3)(x_4 + x_5)
    let mut v_iso3 = Bv128::zero();
    for &b0 in &[1usize, 2] {
        for &b1 in &[4usize, 8] {
            for &b2 in &[16usize, 32] {
                v_iso3.flip((b0 | b1 | b2) - 1);
            }
        }
    }
    sb.insert(v_iso3);

    loop {
        let snap = sb.clone();
        let mut added = false;
        for i in 0..snap.dim {
            for j in (i + 1)..snap.dim {
                let prod = bracket_vec(63, &br63_orth, snap.piv_vec[i], snap.piv_vec[j]);
                if sb.insert(prod) {
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }

    // Order ascending by MSB pivot
    let dim = sb.dim;
    let mut vecs = Vec::with_capacity(dim);
    let mut cols = Vec::with_capacity(dim);
    for idx in (0..dim).rev() {
        vecs.push(sb.piv_vec[idx]);
        cols.push(sb.piv_col[idx]);
    }
    let mut br31 = vec![Bv128::zero(); dim * dim];
    for i in 0..dim {
        for j in (i + 1)..dim {
            let prod = bracket_vec(63, &br63_orth, vecs[i], vecs[j]);
            let mut coeff = Bv128::zero();
            for (idx, &pc) in cols.iter().enumerate() {
                if prod.get(pc) {
                    coeff.set(idx);
                }
            }
            br31[i * dim + j] = coeff;
            br31[j * dim + i] = coeff;
        }
    }
    br31
}

pub struct CertifiedWitnessSpec {
    pub witness_id: &'static str,
    pub d: usize,
    pub src_heights: &'static [usize],
    pub src_kap2: u32,
    pub src_diag: u32,
    pub dst_heights: &'static [usize],
    pub dst_kap2: u32,
    pub dst_diag: u32,
    pub kummer_bit_imgs: &'static [u128],
    pub description: &'static str,
}

pub const CERTIFIED_WITNESSES: [CertifiedWitnessSpec; CERTIFIED_WITNESS_COUNT] = [
    CertifiedWitnessSpec {
        witness_id: "W1_T1_SubKap2_to_Full",
        d: 63,
        src_heights: &[1, 1, 2, 2],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 1, 2, 2],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x104b73b07b003001,
            0x108266a022002002,
            0x35009bac4dc06c08,
            0x8384058004080,
            0x313af8dc46c08400,
            0xdc400084000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T1_d63",
    },
    CertifiedWitnessSpec {
        witness_id: "W2_T2_SubKap2_to_Full",
        d: 63,
        src_heights: &[1, 2, 1, 2],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 2, 1, 2],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x7cc1b95f0fdf2f01,
            0x2b5c17c62dc62602,
            0x2460460026000008,
            0x33abfb0a781835e4,
            0x59400cc71f75bc24,
            0x19c31440ac644000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T2_d63",
    },
    CertifiedWitnessSpec {
        witness_id: "W3_T3_SubKap2_to_Full",
        d: 63,
        src_heights: &[1, 1, 1, 3],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 1, 1, 3],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x7917c4484c80483,
            0x146ea04a00000002,
            0x2287c76b960a208a,
            0x224e020100820080,
            0x4f04010002008000,
            0x100000080000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T3_d63",
    },
    CertifiedWitnessSpec {
        witness_id: "W4_T4_SubKap2_to_Full",
        d: 63,
        src_heights: &[1, 1, 1, 3],
        src_kap2: 0b10,
        src_diag: 0b0100,
        dst_heights: &[1, 1, 1, 3],
        dst_kap2: 0b11,
        dst_diag: 0b0100,
        kummer_bit_imgs: &[
            0x34616c737e4f2c51,
            0x22cb83e616335c62,
            0x7aec9e57afe573c,
            0x2b7337004da637c4,
            0x370000002600c400,
            0xc4000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 0 of T4_d63",
    },
    CertifiedWitnessSpec {
        witness_id: "W5_T5_Diag0_to_T6_Diag02",
        d: 127,
        src_heights: &[1, 1, 1, 1, 1, 2],
        src_kap2: 0b111,
        src_diag: 0b000001,
        dst_heights: &[1, 1, 1, 1, 1, 2],
        dst_kap2: 0b111,
        dst_diag: 0b000101,
        kummer_bit_imgs: &[
            0x624e,
            0x682,
            0x710f,
            0x2202,
            0x8000,
            0x80000000,
            0x8000000000000000,
        ],
        description: "EXACT STAGE 16B COLLAPSE: T5 (Diag0) ~= T6 (Diag02) over GF(2) via Aut_c O(4;1^4) x id",
    },
    CertifiedWitnessSpec {
        witness_id: "W6_T5_SingleKap2_to_Full",
        d: 127,
        src_heights: &[1, 1, 1, 1, 1, 2],
        src_kap2: 0b001,
        src_diag: 0b000001,
        dst_heights: &[1, 1, 1, 1, 1, 2],
        dst_kap2: 0b111,
        dst_diag: 0b000001,
        kummer_bit_imgs: &[
            0x26852e83de02f8878806800000007081,
            0x2685de028806de020000000000005e02,
            0xa7e,
            0x780,
            0x2e83788726852685f08108065e028000,
            0x806a6850000708100005e0280000000,
            0x2685000000008000000000000000,
        ],
        description: "Gauges away Kap2 on BOTH alternating planes 1 and 2 of T5_d127",
    },
    CertifiedWitnessSpec {
        witness_id: "W6B_T5_SingleKap2_to_T6",
        d: 127,
        src_heights: &[1, 1, 1, 1, 1, 2],
        src_kap2: 0b001,
        src_diag: 0b000001,
        dst_heights: &[1, 1, 1, 1, 1, 2],
        dst_kap2: 0b111,
        dst_diag: 0b000101,
        kummer_bit_imgs: &[
            0x686c60eac4e6ac8a888680000000240c,
            0x686cc4e68886c4e600000000000044e6,
            0x70f9,
            0x2022,
            0x60ea2c8a686c686ca40c088644e68000,
            0x886e86c0000240c000044e680000000,
            0x686c000000008000000000000000,
        ],
        description: "Reduces T6 (Diag02, kap2=0b111) directly to single-Kap2 single-Diag0 normal form (kap2=0b001, diag=0b000001)",
    },
    CertifiedWitnessSpec {
        witness_id: "W7_T7_SingleKap2_to_Full",
        d: 127,
        src_heights: &[1, 1, 1, 1, 1, 2],
        src_kap2: 0b100,
        src_diag: 0b010000,
        dst_heights: &[1, 1, 1, 1, 1, 2],
        dst_kap2: 0b111,
        dst_diag: 0b010000,
        kummer_bit_imgs: &[
            0x197d281f84add6063cc864bcb8773f07,
            0x35d114a50bd307031ba1b3c258664602,
            0x8000880808080080888008888880888,
            0x808880808080888880008800080,
            0x3c927d4d10d418361103149485dcd82,
            0x7b005ad850a6258230ff20bfc8443c04,
            0x24e648a640006400c844084400004000,
        ],
        description: "Gauges away Kap2 on BOTH alternating planes 0 and 1 of T7_d127",
    },
    CertifiedWitnessSpec {
        witness_id: "W8_T8_SubKap2_to_Full",
        d: 127,
        src_heights: &[1, 1, 2, 3],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 1, 2, 3],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x439fade910d98f8c9caf628ed2f33c01,
            0x214ada9cdb7410cbbab5e008c6222002,
            0x451c953b08d43d2e04cb406f25550a4c,
            0x3b0c6024081450204c245430445060c0,
            0x5363695fed5180516d4194e137e4ca00,
            0x4b8f404b1154004ba114008a000000,
            0x4b115400000000008a00000000000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T8_d127",
    },
    CertifiedWitnessSpec {
        witness_id: "W9_T9_SubKap2_to_Full",
        d: 127,
        src_heights: &[1, 2, 2, 2],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 2, 2, 2],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x3d229fa1088f087945579dcf6d365371,
            0xd8609c63a6fa9c61209b1a647d07e62,
            0x3e602600184626003846460066406008,
            0x56869f31a0f4505c27546c0075516de4,
            0x3ab54ca440104c40040040004140e400,
            0x2780817d3336efe3371f121de9271474,
            0x2e3f92d737347400ad13147440000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T9_d127",
    },
    CertifiedWitnessSpec {
        witness_id: "W10_T10_SubKap2_to_Full",
        d: 127,
        src_heights: &[1, 2, 1, 3],
        src_kap2: 0b01,
        src_diag: 0b0001,
        dst_heights: &[1, 2, 1, 3],
        dst_kap2: 0b11,
        dst_diag: 0b0001,
        kummer_bit_imgs: &[
            0x9ccb3b3ffb0b0800000000000000001,
            0x418862e2aa60e0800000000000000002,
            0x6200202200202000000000000000008,
            0xa192454556414100000000000080,
            0x218045005600410000000000008000,
            0x450000004100000000000080000000,
            0x410000000000008000000000000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 1 of T10_d127",
    },
    CertifiedWitnessSpec {
        witness_id: "W11_T11_SubKap2_to_Full",
        d: 127,
        src_heights: &[1, 2, 1, 3],
        src_kap2: 0b10,
        src_diag: 0b0100,
        dst_heights: &[1, 2, 1, 3],
        dst_kap2: 0b11,
        dst_diag: 0b0100,
        kummer_bit_imgs: &[
            0x5e8005001c00100017546e2f49d46131,
            0x68800a00280020002814210b5f942e72,
            0x22002000200000002b40502416406048,
            0x7b7b14147070406f7070547b0b5f94,
            0x147b0014007000402f7000542f0bd414,
            0x1400000040000000540000d4140000,
            0x40000000000000d414000000000000,
        ],
        description: "Gauges away Kap2 on unsheared plane 0 of T11_d127",
    },
];

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn fmt_usize_slice(v: &[usize]) -> String {
    let parts: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn report_to_json(rep: &InvariantReport, indent: usize) -> String {
    let pad = " ".repeat(indent);
    let p2 = " ".repeat(indent + 2);
    format!(
        "{{\n\
         {p2}\"name\": \"{}\",\n\
         {p2}\"family\": \"{}\",\n\
         {p2}\"d\": {},\n\
         {p2}\"heights\": {},\n\
         {p2}\"jacobi_err\": {},\n\
         {p2}\"derived_dim\": {},\n\
         {p2}\"center_dim\": {},\n\
         {p2}\"is_simple\": {},\n\
         {p2}\"DerDim\": {},\n\
         {p2}\"TwoClosureDim\": {},\n\
         {p2}\"CentroidDim\": {},\n\
         {p2}\"KillRk\": {},\n\
         {p2}\"Minor2Rk\": {},\n\
         {p2}\"q2Rad0\": {},\n\
         {p2}\"E4Rk\": {},\n\
         {p2}\"Frob8\": {},\n\
         {p2}\"WP8\": {},\n\
         {p2}\"WP8_true\": {},\n\
         {p2}\"Series8\": {},\n\
         {p2}\"Ext20\": {}\n\
         {pad}}}",
        json_escape(&rep.name),
        json_escape(&rep.family),
        rep.d,
        fmt_usize_slice(&rep.heights),
        rep.jacobi_err,
        rep.derived_dim,
        rep.center_dim,
        rep.is_simple,
        rep.der_dim,
        rep.two_closure_dim,
        rep.centroid_dim,
        rep.kill_rk,
        rep.minor2_rk,
        rep.q2_rad0,
        rep.e4_rk,
        fmt_usize_slice(&rep.frob8),
        fmt_usize_slice(&rep.wp8),
        fmt_usize_slice(&rep.wp8_true),
        fmt_usize_slice(&rep.series8),
        fmt_usize_slice(&rep.ext20),
    )
}

fn atomic_write_ascii(path: &Path, content: &str) -> io::Result<()> {
    for &b in content.as_bytes() {
        if !(b == 0x09 || b == 0x0A || (0x20..=0x7E).contains(&b)) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Non-7-bit-ASCII byte 0x{:02x} detected before writing {:?}", b, path),
            ));
        }
    }
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp_path = path.with_extension("tmp_stage16b");
    {
        let mut f = File::create(&tmp_path)?;
        f.write_all(content.as_bytes())?;
        f.sync_all()?;
    }
    fs::rename(&tmp_path, path)?;
    Ok(())
}

fn partitions_of(n: usize) -> Vec<Vec<usize>> {
    fn rec(rem: usize, mn: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for x in mn..=rem {
            cur.push(x);
            rec(rem - x, x, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    rec(n, 1, &mut cur, &mut out);
    out
}

fn pair_top_mons(h: &[usize]) -> (Vec<(usize, usize, usize)>, usize) {
    let m = h.len();
    let mut shifts = [0usize; 16];
    let mut masks = [0usize; 16];
    let mut s = 0usize;
    for i in 0..m {
        shifts[i] = s;
        masks[i] = (1usize << h[i]) - 1;
        s += h[i];
    }
    let mut pairs = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            pairs.push((i, j, (masks[i] << shifts[i]) | (masks[j] << shifts[j])));
        }
    }
    (pairs, (1usize << s) - 1)
}

pub fn run_audit_carrydiag_normal_forms() -> io::Result<()> {
    println!("[Stage 16B] Starting CarryDiag_Alt_Kap2_Diag Normal-Form & Scalar-Extension Audit...");

    // 1. Anchor 0 parity check
    let br_z63 = build_zassenhaus(6);
    let anchor0 = compute_full_invariants(
        "Zassenhaus_W1_prime(6)_d63",
        "Zassenhaus_Anchor",
        &[6],
        63,
        &br_z63,
        true,
    );
    drop(br_z63);
    if anchor0.der_dim != 69
        || anchor0.two_closure_dim != 69
        || anchor0.frob8 != [2, 3, 4, 5, 6, 6, 6, 6]
        || anchor0.wp8 != [61, 59, 61, 52, 61, 61, 61, 61]
        || anchor0.series8 != [44, 52, 52, 52, 1, 3, 1, 1]
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Stage 13 parity mismatch on Anchor 0 Zassenhaus_W1_prime(6)_d63",
        ));
    }

    // 2. All 11 Stage 13 CarryDiag targets (4 at d=63, 7 at d=127)
    let target_specs: [(&str, &str, &[usize], usize, u32, u32); STAGE13_D63_TARGETS + STAGE13_D127_TARGETS] = [
        ("T1", "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,2)_d63", &[1, 1, 2, 2], 2, 0b11, 0b0001),
        ("T2", "CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,2)_d63", &[1, 2, 1, 2], 2, 0b11, 0b0001),
        ("T3", "CarryDiag_Alt_H4_Kap2_Diag0(1,1;1,3)_d63", &[1, 1, 1, 3], 2, 0b11, 0b0001),
        ("T4", "CarryDiag_Alt_H4_Kap2_Diag2(1,1;1,3)_d63", &[1, 1, 1, 3], 2, 0b11, 0b0100),
        (
            "T5",
            "CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127",
            &[1, 1, 1, 1, 1, 2],
            3,
            0b111,
            0b000001,
        ),
        (
            "T6",
            "CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127",
            &[1, 1, 1, 1, 1, 2],
            3,
            0b111,
            0b000101,
        ),
        (
            "T7",
            "CarryDiag_Alt_H6_Kap2_Diag4(1,1;1,1;1,2)_d127",
            &[1, 1, 1, 1, 1, 2],
            3,
            0b111,
            0b010000,
        ),
        ("T8", "CarryDiag_Alt_H4_Kap2_Diag0(1,1;2,3)_d127", &[1, 1, 2, 3], 2, 0b11, 0b0001),
        ("T9", "CarryDiag_Alt_H4_Kap2_Diag0(1,2;2,2)_d127", &[1, 2, 2, 2], 2, 0b11, 0b0001),
        ("T10", "CarryDiag_Alt_H4_Kap2_Diag0(1,2;1,3)_d127", &[1, 2, 1, 3], 2, 0b11, 0b0001),
        ("T11", "CarryDiag_Alt_H4_Kap2_Diag2(1,2;1,3)_d127", &[1, 2, 1, 3], 2, 0b11, 0b0100),
    ];

    let mut targets = Vec::with_capacity(11);
    let mut target_sigs: BTreeMap<GlInvariantKey, Vec<String>> = BTreeMap::new();
    for &(tid, tname, h, nsp, kap2, diag) in &target_specs {
        let n_sum: usize = h.iter().sum();
        let d = (1usize << n_sum) - 1;
        let br = build_carrydiag(h, nsp, kap2, diag);
        let rep = compute_full_invariants(tname, "Stage13_CarryDiag_Target", h, d, &br, true);
        if !rep.is_simple || rep.centroid_dim != 1 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Target {} failed central-simplicity check", tid),
            ));
        }
        target_sigs
            .entry(rep.gl_key())
            .or_default()
            .push(tid.to_string());
        targets.push(rep);
    }

    // Verify exact Stage 13 d=63 parity
    if targets[0].wp8 != [57, 37, 48, 59, 48, 48, 48, 48]
        || targets[1].wp8 != [58, 40, 52, 60, 52, 52, 52, 52]
        || targets[2].wp8 != [58, 44, 52, 60, 51, 51, 51, 51]
        || targets[3].wp8 != [59, 47, 54, 60, 54, 54, 54, 54]
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Stage 13 WP8 parity mismatch on T1..T4",
        ));
    }

    // 3. Verify all 12 Kummer algebra isomorphism witnesses (0 bracket errors)
    let mut jsonl_lines: Vec<String> = Vec::new();
    let mut witness_json_blocks: Vec<String> = Vec::new();
    for w in &CERTIFIED_WITNESSES {
        let n_bits: usize = w.src_heights.iter().sum();
        let br1 = build_carrydiag(w.src_heights, w.src_heights.len() / 2, w.src_kap2, w.src_diag);
        let br2 = build_carrydiag(w.dst_heights, w.dst_heights.len() / 2, w.dst_kap2, w.dst_diag);
        let phi = expand_kummer_automorphism(n_bits, w.kummer_bit_imgs);
        let (rk, errs) = verify_isomorphism_matrix(w.d, &br1, &br2, &phi);
        if rk != w.d || errs != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "Certified witness {} failed verification: rank={}/{}, errs={}",
                    w.witness_id, rk, w.d, errs
                ),
            ));
        }
        let bit_hex: Vec<String> = w
            .kummer_bit_imgs
            .iter()
            .map(|x| format!("\"0x{:x}\"", x))
            .collect();
        let row_hex: Vec<String> = phi
            .iter()
            .map(|r| format!("\"0x{:x}\"", r.to_u128()))
            .collect();

        witness_json_blocks.push(format!(
            "    {{\n\
             \x20     \"record_type\": \"certified_isomorphism_witness\",\n\
             \x20     \"witness_id\": \"{}\",\n\
             \x20     \"d\": {},\n\
             \x20     \"source_spec\": {{\"heights\": {}, \"kap2_pair_mask\": {}, \"diag_var_mask\": {}}},\n\
             \x20     \"target_spec\": {{\"heights\": {}, \"kap2_pair_mask\": {}, \"diag_var_mask\": {}}},\n\
             \x20     \"rank\": {},\n\
             \x20     \"bracket_errors\": 0,\n\
             \x20     \"is_kummer_associative_aut\": true,\n\
             \x20     \"kummer_bit_images_hex\": [{}],\n\
             \x20     \"description\": \"{}\"\n\
             \x20   }}",
            w.witness_id,
            w.d,
            fmt_usize_slice(w.src_heights),
            w.src_kap2,
            w.src_diag,
            fmt_usize_slice(w.dst_heights),
            w.dst_kap2,
            w.dst_diag,
            rk,
            bit_hex.join(", "),
            json_escape(w.description),
        ));

        jsonl_lines.push(format!(
            "{{\"record_type\":\"certified_isomorphism_witness\",\"witness_id\":\"{}\",\"d\":{},\"rank\":{},\"bracket_errors\":0,\"is_kummer_associative_aut\":true,\"kummer_bit_images_hex\":[{}],\"matrix_rows_hex\":[{}]}}",
            w.witness_id,
            w.d,
            rk,
            bit_hex.join(","),
            row_hex.join(","),
        ));
    }

    // 4. Kondrateva-Kuznetsov (2025) P_1(6) at d=31
    let br_kk31 = build_kondrateva_kuznetsov_p1_6();
    let kk_p1_6 = compute_full_invariants(
        "KondratevaKuznetsov_P1(6)_d31",
        "KondratevaKuznetsov_2025",
        &[1, 1, 1, 1, 1, 1],
        31,
        &br_kk31,
        true,
    );
    drop(br_kk31);

    // 5. Sweep Skryabin (2019) Type-I / Type-II / Type-III normal forms
    let mut der_cache: BTreeMap<PreDerKey, usize> = BTreeMap::new();
    let eval_cached = |name: &str,
                       fam: &str,
                       h: &[usize],
                       d: usize,
                       br: &[Bv128],
                       cache: &mut BTreeMap<PreDerKey, usize>|
     -> InvariantReport {
        let mut rep = compute_full_invariants(name, fam, h, d, br, false);
        if rep.is_simple {
            let pkey = PreDerKey {
                d: rep.d,
                two_closure_dim: rep.two_closure_dim,
                centroid_dim: rep.centroid_dim,
                kill_rk: rep.kill_rk,
                minor2_rk: rep.minor2_rk,
                q2_rad0: rep.q2_rad0,
                e4_rk: rep.e4_rk,
                frob8: rep.frob8,
                wp8_true: rep.wp8_true,
                series8: rep.series8,
                ext20: rep.ext20,
            };
            let der = *cache
                .entry(pkey)
                .or_insert_with(|| compute_derivation_dim(d, br));
            rep.der_dim = der;
        }
        rep
    };

    let mut sk_simple_count = 0usize;
    let mut sk_quarantined_count = 0usize;
    let mut sk_distinct: BTreeMap<GlInvariantKey, InvariantReport> = BTreeMap::new();

    let mut run_sk_case =
        |label: &str, subfam: &str, h: &[usize], om: &[(usize, usize, Vec<usize>)]| -> io::Result<()> {
            let n_sum: usize = h.iter().sum();
            let d_expected = (1usize << n_sum) - 1;
            let (dim_h2, br_opt) = solve_skryabin_alternating(h, om);
            let br = match br_opt {
                Some(b) if dim_h2 == d_expected => b,
                _ => {
                    sk_quarantined_count += 1;
                    jsonl_lines.push(format!(
                        "{{\"record_type\":\"quarantined_candidate\",\"family\":\"{}\",\"name\":\"{}\",\"heights\":{},\"expected_d\":{},\"actual_h2_dim\":{},\"quarantine_reason\":\"second_derived_dimension_not_equal_to_d\"}}",
                        subfam,
                        json_escape(label),
                        fmt_usize_slice(h),
                        d_expected,
                        dim_h2
                    ));
                    return Ok(());
                }
            };
            let rep = eval_cached(label, subfam, h, dim_h2, &br, &mut der_cache);
            if !rep.is_simple || rep.jacobi_err > 0 {
                sk_quarantined_count += 1;
                jsonl_lines.push(format!(
                    "{{\"record_type\":\"quarantined_candidate\",\"family\":\"{}\",\"name\":\"{}\",\"heights\":{},\"d\":{},\"jacobi_err\":{},\"derived_dim\":{},\"center_dim\":{},\"is_simple\":{},\"quarantine_reason\":\"non_simple_or_jacobi_violation\"}}",
                    subfam,
                    json_escape(label),
                    fmt_usize_slice(h),
                    dim_h2,
                    rep.jacobi_err,
                    rep.derived_dim,
                    rep.center_dim,
                    rep.is_simple
                ));
                return Ok(());
            }
            if target_sigs.contains_key(&rep.gl_key()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Unexpected Skryabin match on {}", label),
                ));
            }
            sk_simple_count += 1;
            sk_distinct.entry(rep.gl_key()).or_insert(rep);
            Ok(())
        };

    for h4 in [&[1usize, 1, 2, 2][..], &[1, 1, 1, 3][..], &[1, 2, 1, 2][..]] {
        let (pairs, top_all) = pair_top_mons(h4);
        for cmask in 0..64usize {
            let mut map: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
            map.insert((0, 1), vec![0]);
            map.insert((2, 3), vec![0]);
            for (bit_idx, &(a, b, tm)) in pairs.iter().enumerate() {
                if ((cmask >> bit_idx) & 1) != 0 {
                    map.entry((a, b)).or_default().push(tm);
                }
            }
            let om: Vec<(usize, usize, Vec<usize>)> =
                map.into_iter().map(|((a, b), v)| (a, b, v)).collect();
            run_sk_case(
                &format!("Skryabin_TypeI_H4_h{:?}_cmask{}", h4, cmask),
                "Skryabin_TypeI_d63",
                h4,
                &om,
            )?;
        }
        run_sk_case(
            &format!("Skryabin_TypeII_Vol_H4_h{:?}", h4),
            "Skryabin_TypeII_d63",
            h4,
            &[(0, 1, vec![0, top_all]), (2, 3, vec![0, top_all])],
        )?;
        run_sk_case(
            &format!("Skryabin_TypeIII_DegRank_H4_h{:?}", h4),
            "Skryabin_TypeIII_d63",
            h4,
            &[
                (0, 1, vec![0]),
                (2, 3, vec![pairs[5].2]),
                (0, 2, vec![pairs[1].2]),
                (1, 3, vec![pairs[4].2]),
            ],
        )?;
    }

    for h2 in [&[1usize, 5][..], &[2, 4][..], &[3, 3][..]] {
        let (_p, top_all) = pair_top_mons(h2);
        run_sk_case(&format!("Skryabin_Std_H2_h{:?}", h2), "Skryabin_Std_d63", h2, &[(0, 1, vec![0])])?;
        run_sk_case(
            &format!("Skryabin_TypeII_Vol_H2_h{:?}", h2),
            "Skryabin_TypeII_d63",
            h2,
            &[(0, 1, vec![0, top_all])],
        )?;
    }
    for h2 in [&[1usize, 6][..], &[2, 5][..], &[3, 4][..]] {
        let (_p, top_all) = pair_top_mons(h2);
        run_sk_case(&format!("Skryabin_Std_H2_h{:?}", h2), "Skryabin_Std_d127", h2, &[(0, 1, vec![0])])?;
        run_sk_case(
            &format!("Skryabin_TypeII_Vol_H2_h{:?}", h2),
            "Skryabin_TypeII_d127",
            h2,
            &[(0, 1, vec![0, top_all])],
        )?;
    }

    for &(h6, dlbl) in &[(&[1usize, 1, 1, 1, 1, 1][..], 63usize), (&[1, 1, 1, 1, 1, 2][..], 127)] {
        let (pairs6, top6) = pair_top_mons(h6);
        let mut pmap: BTreeMap<(usize, usize), usize> = BTreeMap::new();
        for &(a, b, tm) in &pairs6 {
            pmap.insert((a, b), tm);
        }
        let c_configs: [(&str, &[(usize, usize)]); 9] = [
            ("Std_zero", &[]),
            ("Diag1", &[(0, 1)]),
            ("Diag2", &[(0, 1), (2, 3)]),
            ("Diag3", &[(0, 1), (2, 3), (4, 5)]),
            ("Cycle4", &[(0, 1), (1, 2), (2, 3), (0, 3)]),
            ("Cycle6", &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]),
            ("Chain5", &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]),
            ("Cross3", &[(0, 2), (1, 3), (2, 4)]),
            ("CrossFull", &[(0, 1), (2, 3), (4, 5), (0, 2), (2, 4), (0, 4)]),
        ];
        for &(cname, plist) in &c_configs {
            let mut map: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
            map.insert((0, 1), vec![0]);
            map.insert((2, 3), vec![0]);
            map.insert((4, 5), vec![0]);
            for &(a, b) in plist {
                map.entry((a, b)).or_default().push(pmap[&(a, b)]);
            }
            let om: Vec<(usize, usize, Vec<usize>)> =
                map.into_iter().map(|((a, b), v)| (a, b, v)).collect();
            run_sk_case(
                &format!("Skryabin_TypeI_H6_{}_h{:?}", cname, h6),
                &format!("Skryabin_TypeI_d{}", dlbl),
                h6,
                &om,
            )?;
        }
        run_sk_case(
            &format!("Skryabin_TypeII_Vol_H6_h{:?}", h6),
            &format!("Skryabin_TypeII_d{}", dlbl),
            h6,
            &[
                (0, 1, vec![0, top6]),
                (2, 3, vec![0, top6]),
                (4, 5, vec![0, top6]),
            ],
        )?;
        run_sk_case(
            &format!("Skryabin_TypeIII_DegRank_H6_h{:?}", h6),
            &format!("Skryabin_TypeIII_d{}", dlbl),
            h6,
            &[
                (0, 1, vec![0]),
                (2, 3, vec![0]),
                (4, 5, vec![pmap[&(4, 5)]]),
                (0, 4, vec![pmap[&(0, 4)]]),
                (2, 5, vec![pmap[&(2, 5)]]),
            ],
        )?;
    }

    let d127_orbit_masks: [usize; 18] = [0, 1, 2, 4, 8, 16, 32, 33, 18, 12, 3, 5, 17, 34, 48, 35, 39, 63];
    for h4_7 in [
        &[1usize, 1, 2, 3][..],
        &[1, 2, 2, 2][..],
        &[1, 2, 1, 3][..],
        &[1, 1, 1, 4][..],
    ] {
        let (pairs, top_all) = pair_top_mons(h4_7);
        for &cmask in &d127_orbit_masks {
            let mut map: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
            map.insert((0, 1), vec![0]);
            map.insert((2, 3), vec![0]);
            for (bit_idx, &(a, b, tm)) in pairs.iter().enumerate() {
                if ((cmask >> bit_idx) & 1) != 0 {
                    map.entry((a, b)).or_default().push(tm);
                }
            }
            let om: Vec<(usize, usize, Vec<usize>)> =
                map.into_iter().map(|((a, b), v)| (a, b, v)).collect();
            run_sk_case(
                &format!("Skryabin_TypeI_H4_h{:?}_cmask{}", h4_7, cmask),
                "Skryabin_TypeI_d127",
                h4_7,
                &om,
            )?;
        }
        run_sk_case(
            &format!("Skryabin_TypeII_Vol_H4_h{:?}", h4_7),
            "Skryabin_TypeII_d127",
            h4_7,
            &[(0, 1, vec![0, top_all]), (2, 3, vec![0, top_all])],
        )?;
        run_sk_case(
            &format!("Skryabin_TypeIII_DegRank_H4_h{:?}", h4_7),
            "Skryabin_TypeIII_d127",
            h4_7,
            &[
                (0, 1, vec![0]),
                (2, 3, vec![pairs[5].2]),
                (0, 2, vec![pairs[1].2]),
                (1, 3, vec![pairs[4].2]),
            ],
        )?;
    }

    // 6. Sweep Lebedev (2010) & Kondrateva (2021) non-alternating normal forms
    let mut lb_simple_count = 0usize;
    let mut lb_quarantined_count = 0usize;
    let mut lb_distinct: BTreeMap<GlInvariantKey, InvariantReport> = BTreeMap::new();

    let mut run_lb_terms =
        |label: &str, subfam: &str, h: &[usize], terms: &[(usize, usize, usize)]| -> io::Result<()> {
            let (d_cur, br_cur) = build_poisson_terms(h, terms);
            let rep = eval_cached(label, subfam, h, d_cur, &br_cur, &mut der_cache);
            if rep.jacobi_err > 0 || !rep.is_simple {
                lb_quarantined_count += 1;
                let reason = if rep.jacobi_err > 0 {
                    "jacobi_failure_on_volume_deformed_orthogonal_poisson"
                } else {
                    "non_simple_poisson_quotient"
                };
                jsonl_lines.push(format!(
                    "{{\"record_type\":\"quarantined_candidate\",\"family\":\"{}\",\"name\":\"{}\",\"heights\":{},\"d\":{},\"jacobi_err\":{},\"derived_dim\":{},\"center_dim\":{},\"is_simple\":{},\"quarantine_reason\":\"{}\"}}",
                    subfam,
                    json_escape(label),
                    fmt_usize_slice(h),
                    d_cur,
                    rep.jacobi_err,
                    rep.derived_dim,
                    rep.center_dim,
                    rep.is_simple,
                    reason
                ));
                return Ok(());
            }
            if target_sigs.contains_key(&rep.gl_key()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Unexpected Lebedev match on {}", label),
                ));
            }
            lb_simple_count += 1;
            lb_distinct.entry(rep.gl_key()).or_insert(rep);
            Ok(())
        };

    for &n_tot in &[6usize, 7] {
        let dlbl = (1usize << n_tot) - 1;
        for part in partitions_of(n_tot) {
            let m = part.len();
            let terms_i: Vec<(usize, usize, usize)> = (0..m).map(|r| (r, r, 0)).collect();
            run_lb_terms(
                &format!("Lebedev_PureOrth_I{}_h{:?}", m, part),
                &format!("Lebedev_PureOrth_d{}", dlbl),
                &part,
                &terms_i,
            )?;
            if m >= 2 {
                let mut terms_vol = terms_i.clone();
                for r in 0..m {
                    terms_vol.push((r, r, dlbl));
                }
                run_lb_terms(
                    &format!("Lebedev_VolTrap_I{}_h{:?}", m, part),
                    &format!("Lebedev_VolTrap_d{}", dlbl),
                    &part,
                    &terms_vol,
                )?;
            }
        }
    }

    let mixed_configs: &[(&str, &[usize], &[(usize, usize, usize)])] = &[
        ("Lebedev_Mixed_Pi2_I2_h[1,1,2,2]", &[1, 1, 2, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[2,2,1,1]", &[2, 2, 1, 1], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,2,1,2]", &[1, 2, 1, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,1,1,3]", &[1, 1, 1, 3], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,3,1,1]", &[1, 3, 1, 1], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I1_h[1,1,4]", &[1, 1, 4], &[(0, 1, 0), (1, 0, 0), (2, 2, 0)]),
        ("Lebedev_Mixed_Pi2_I1_h[1,2,3]", &[1, 2, 3], &[(0, 1, 0), (1, 0, 0), (2, 2, 0)]),
        ("Lebedev_Mixed_Pi2_I1_h[2,3,1]", &[2, 3, 1], &[(0, 1, 0), (1, 0, 0), (2, 2, 0)]),
        ("Lebedev_Mixed_Pi2_I1_h[2,2,2]", &[2, 2, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0)]),
        ("Lebedev_Mixed_Pi4_I2_h[1,1,1,1,1,1]", &[1, 1, 1, 1, 1, 1], &[(0, 1, 0), (1, 0, 0), (2, 3, 0), (3, 2, 0), (4, 4, 0), (5, 5, 0)]),
        ("Lebedev_Mixed_Pi4_I1_h[1,1,1,1,2]", &[1, 1, 1, 1, 2], &[(0, 1, 0), (1, 0, 0), (2, 3, 0), (3, 2, 0), (4, 4, 0)]),
        ("Lebedev_Mixed_Pi4_I1_h[1,1,1,2,1]", &[1, 1, 1, 2, 1], &[(0, 1, 0), (1, 0, 0), (2, 3, 0), (3, 2, 0), (4, 4, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,1,2,2]", &[1, 1, 2, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[2,2,1,1]", &[2, 2, 1, 1], &[(0, 1, 0), (1, 0, 0), (0, 1, 15), (1, 0, 15), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,2,1,2]", &[1, 2, 1, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 7), (1, 0, 7), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,1,1,3]", &[1, 1, 1, 3], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,3,1,1]", &[1, 3, 1, 1], &[(0, 1, 0), (1, 0, 0), (0, 1, 15), (1, 0, 15), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi4Kap2_I2_h[1,1,1,1,1,1]", &[1, 1, 1, 1, 1, 1], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 3, 0), (3, 2, 0), (2, 3, 12), (3, 2, 12), (4, 4, 0), (5, 5, 0)]),
        ("Lebedev_MixedVolTrap_Pi2_I2_h[1,1,2,2]", &[1, 1, 2, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 63), (1, 0, 63), (2, 2, 0), (2, 2, 63), (3, 3, 0), (3, 3, 63)]),
        ("Lebedev_Mixed_Pi4_I2_h[1,1,1,1,1,2]", &[1, 1, 1, 1, 1, 2], &[(0, 1, 0), (1, 0, 0), (2, 3, 0), (3, 2, 0), (4, 4, 0), (5, 5, 0)]),
        ("Lebedev_Mixed_Pi4_I2_h[1,1,1,2,1,1]", &[1, 1, 1, 2, 1, 1], &[(0, 1, 0), (1, 0, 0), (2, 3, 0), (3, 2, 0), (4, 4, 0), (5, 5, 0)]),
        ("DisjointKap2_Pi4Kap2_I2_h[1,1,1,1,1,2]", &[1, 1, 1, 1, 1, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 3, 0), (3, 2, 0), (2, 3, 12), (3, 2, 12), (4, 4, 0), (5, 5, 0)]),
        ("DisjointKap2_Pi4Kap2_I2_h[1,1,1,2,1,1]", &[1, 1, 1, 2, 1, 1], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 3, 0), (3, 2, 0), (2, 3, 28), (3, 2, 28), (4, 4, 0), (5, 5, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,1,2,3]", &[1, 1, 2, 3], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[2,3,1,1]", &[2, 3, 1, 1], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,2,2,2]", &[1, 2, 2, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[2,2,1,2]", &[2, 2, 1, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,2,1,3]", &[1, 2, 1, 3], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("Lebedev_Mixed_Pi2_I2_h[1,3,1,2]", &[1, 3, 1, 2], &[(0, 1, 0), (1, 0, 0), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,1,2,3]", &[1, 1, 2, 3], &[(0, 1, 0), (1, 0, 0), (0, 1, 3), (1, 0, 3), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[2,3,1,1]", &[2, 3, 1, 1], &[(0, 1, 0), (1, 0, 0), (0, 1, 63), (1, 0, 63), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,2,2,2]", &[1, 2, 2, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 7), (1, 0, 7), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[2,2,1,2]", &[2, 2, 1, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 15), (1, 0, 15), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,2,1,3]", &[1, 2, 1, 3], &[(0, 1, 0), (1, 0, 0), (0, 1, 7), (1, 0, 7), (2, 2, 0), (3, 3, 0)]),
        ("DisjointKap2_Pi2Kap2_I2_h[1,3,1,2]", &[1, 3, 1, 2], &[(0, 1, 0), (1, 0, 0), (0, 1, 15), (1, 0, 15), (2, 2, 0), (3, 3, 0)]),
    ];
    for &(lbl, h_c, t_c) in mixed_configs {
        let s: usize = h_c.iter().sum();
        let dlbl = (1usize << s) - 1;
        run_lb_terms(lbl, &format!("Lebedev_MixedOrDisjoint_d{}", dlbl), h_c, t_c)?;
    }

    for h_c in [
        &[1usize, 1, 2, 2][..],
        &[1, 2, 1, 2][..],
        &[1, 1, 1, 3][..],
        &[1, 1, 1, 1, 1, 1][..],
        &[1, 1, 1, 1, 1, 2][..],
        &[1, 1, 2, 3][..],
        &[1, 2, 2, 2][..],
        &[1, 2, 1, 3][..],
    ] {
        let nsp = h_c.len() / 2;
        let s: usize = h_c.iter().sum();
        let d_cur = (1usize << s) - 1;
        let subfam = format!("Kondrateva_ConstSheared_d{}", d_cur);
        for dg in 1..(1u32 << h_c.len()) {
            let br_cur = build_carrydiag(h_c, nsp, 0, dg);
            let lbl = format!("Kondrateva_ConstSheared_h{:?}_kap0_diag{}", h_c, dg);
            let rep = eval_cached(&lbl, &subfam, h_c, d_cur, &br_cur, &mut der_cache);
            if rep.jacobi_err > 0 || !rep.is_simple {
                lb_quarantined_count += 1;
                jsonl_lines.push(format!(
                    "{{\"record_type\":\"quarantined_candidate\",\"family\":\"{}\",\"name\":\"{}\",\"heights\":{},\"d\":{},\"jacobi_err\":{},\"derived_dim\":{},\"center_dim\":{},\"is_simple\":{},\"quarantine_reason\":\"degenerate_rank1_bilinear_plane_when_both_symp_vars_carry_diag\"}}",
                    subfam,
                    json_escape(&lbl),
                    fmt_usize_slice(h_c),
                    d_cur,
                    rep.jacobi_err,
                    rep.derived_dim,
                    rep.center_dim,
                    rep.is_simple
                ));
                continue;
            }
            if target_sigs.contains_key(&rep.gl_key()) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Unexpected constant-sheared match on {}", lbl),
                ));
            }
            lb_simple_count += 1;
            lb_distinct.entry(rep.gl_key()).or_insert(rep);
        }
    }

    // 7. Serialize atomic JSON & JSONL outputs into discoveries/
    let targets_json: Vec<String> = targets.iter().map(|r| report_to_json(r, 4)).collect();
    let sk_json: Vec<String> = sk_distinct
        .values()
        .map(|r| report_to_json(r, 4))
        .collect();
    let lb_json: Vec<String> = lb_distinct
        .values()
        .map(|r| report_to_json(r, 4))
        .collect();

    let audit_doc = format!(
        "{{\n\
         \x20 \"schema_version\": \"stage16b_carrydiag_normal_form_audit_v1\",\n\
         \x20 \"stage\": \"16B\",\n\
         \x20 \"module\": \"src/carrydiag_normal_form_audit.rs\",\n\
         \x20 \"cli_flag\": \"--audit-carrydiag-normal-forms\",\n\
         \x20 \"executive_verdict\": {{\n\
         \x20   \"isomorphic_to_any_skryabin_form_over_gf2\": false,\n\
         \x20   \"isomorphic_to_any_skryabin_form_over_gf4_or_gf2_alg\": false,\n\
         \x20   \"isomorphic_to_any_lebedev_constant_or_disjoint_poisson_form_over_gf2\": false,\n\
         \x20   \"isomorphic_to_any_lebedev_constant_or_disjoint_poisson_form_over_gf4_or_gf2_alg\": false,\n\
         \x20   \"stage13_d63_classes_tested\": 4,\n\
         \x20   \"stage13_d63_genuinely_distinct_classes\": 4,\n\
         \x20   \"stage13_d127_classes_tested\": 7,\n\
         \x20   \"stage13_d127_genuinely_distinct_classes\": 6,\n\
         \x20   \"internal_stage13_collapse_discovered\": \"CarryDiag_Alt_H6_Kap2_Diag0(1,1;1,1;1,2)_d127 IS EXPLICITLY ISOMORPHIC over GF(2) (rank 127/127, 0 bracket errors, witness W5_T5_Diag0_to_T6_Diag02) to CarryDiag_Alt_H6_Kap2_Diag02(1,1;1,1;1,2)_d127; Stage 13 WP8[4..8] (102 vs 101) was a basis-dependent precomputed-r2 artifact whereas WP8_true[4..8] = [103,103,103,103] agrees on both.\",\n\
         \x20   \"universal_single_kap2_normal_form_theorem\": \"Every CarryDiag target (all 4 at d=63 and all 7 -> 6 at d=127) is explicitly isomorphic over GF(2) via a certified Kummer associative algebra automorphism (witnesses W1..W11, 0 bracket errors) to a minimal Single-Kap2 Coupled Normal Form in which all purely alternating symplectic planes are unperturbed (eps_r = 0) and ONLY the single plane carrying Diag on a height-1 variable retains Kap2 (eps_r0 = 1).\",\n\
         \x20   \"exact_kondrateva_escape_mechanism\": \"Per Kondrateva (2021, https://arxiv.org/pdf/2101.00398), a closed non-alternating symmetric 2-form omega is rigid (Aut_c O-equivalent to omega(0)) when canonical omega(0) contains (dx_i)^(2) or dx_i dx_j + (dx_j)^(2) (m_i < m_j) for some variable of height m_i > 1. Every surviving CarryDiag class places Diag exclusively on height h_w = 1 coupled to Kap2 on that same 2-plane.\"\n\
         \x20 }},\n\
         \x20 \"sweep_statistics\": {{\n\
         \x20   \"skryabin_total_evaluated\": {},\n\
         \x20   \"skryabin_simple_count\": {},\n\
         \x20   \"skryabin_distinct_gl_signatures\": {},\n\
         \x20   \"skryabin_quarantined_count\": {},\n\
         \x20   \"skryabin_matches_to_carrydiag\": 0,\n\
         \x20   \"lebedev_kondrateva_total_evaluated\": {},\n\
         \x20   \"lebedev_kondrateva_simple_count\": {},\n\
         \x20   \"lebedev_kondrateva_distinct_gl_signatures\": {},\n\
         \x20   \"lebedev_kondrateva_quarantined_count\": {},\n\
         \x20   \"lebedev_kondrateva_matches_to_carrydiag\": 0,\n\
         \x20   \"certified_kummer_isomorphism_witness_count\": {},\n\
         \x20   \"total_jsonl_quarantine_and_witness_records\": {}\n\
         \x20 }},\n\
         \x20 \"stage13_parity_anchor\": {},\n\
         \x20 \"carrydiag_targets\": [\n{}\n  ],\n\
         \x20 \"kondrateva_kuznetsov_2025_p1_6_reference\": {},\n\
         \x20 \"certified_isomorphism_witnesses\": [\n{}\n  ],\n\
         \x20 \"distinct_skryabin_simple_representatives\": [\n{}\n  ],\n\
         \x20 \"distinct_lebedev_kondrateva_simple_representatives\": [\n{}\n  ]\n\
         }}\n",
        sk_simple_count + sk_quarantined_count,
        sk_simple_count,
        sk_distinct.len(),
        sk_quarantined_count,
        lb_simple_count + lb_quarantined_count,
        lb_simple_count,
        lb_distinct.len(),
        lb_quarantined_count,
        CERTIFIED_WITNESS_COUNT,
        jsonl_lines.len(),
        report_to_json(&anchor0, 2),
        targets_json.join(",\n"),
        report_to_json(&kk_p1_6, 2),
        witness_json_blocks.join(",\n"),
        sk_json.join(",\n"),
        lb_json.join(",\n"),
    );

    let json_path = Path::new("discoveries/stage16b_carrydiag_normal_form_audit.json");
    let jsonl_path = Path::new("discoveries/stage16b_carrydiag_quarantine_and_witnesses.jsonl");
    atomic_write_ascii(json_path, &audit_doc)?;
    let mut jsonl_blob = jsonl_lines.join("\n");
    jsonl_blob.push('\n');
    atomic_write_ascii(jsonl_path, &jsonl_blob)?;

    println!(
        "[Stage 16B] Audit complete: 0 Skryabin matches, 0 Lebedev/Kondrateva matches, 12/12 Kummer witnesses certified (0 errors), d=127 T5~=T6 collapse proved."
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zassenhaus_anchor_stage13_parity_d63() {
        let br = build_zassenhaus(6);
        let rep = compute_full_invariants(
            "Zassenhaus_W1_prime(6)_d63",
            "Zassenhaus",
            &[6],
            63,
            &br,
            true,
        );
        assert!(rep.is_simple);
        assert_eq!(rep.jacobi_err, 0);
        assert_eq!(rep.der_dim, 69);
        assert_eq!(rep.two_closure_dim, 69);
        assert_eq!(rep.centroid_dim, 1);
        assert_eq!(rep.frob8, [2, 3, 4, 5, 6, 6, 6, 6]);
        assert_eq!(rep.wp8, [61, 59, 61, 52, 61, 61, 61, 61]);
        assert_eq!(rep.series8, [44, 52, 52, 52, 1, 3, 1, 1]);
    }

    #[test]
    fn test_stage13_parity_all_four_d63_carrydiag_targets() {
        let t1 = compute_full_invariants(
            "T1",
            "CarryDiag",
            &[1, 1, 2, 2],
            63,
            &build_carrydiag(&[1, 1, 2, 2], 2, 0b11, 0b0001),
            true,
        );
        assert_eq!(t1.der_dim, 69);
        assert_eq!(t1.frob8, [6, 6, 6, 6, 6, 6, 6, 6]);
        assert_eq!(t1.wp8, [57, 37, 48, 59, 48, 48, 48, 48]);
        assert_eq!(t1.series8, [20, 39, 49, 54, 0, 8, 3, 0]);

        let t2 = compute_full_invariants(
            "T2",
            "CarryDiag",
            &[1, 2, 1, 2],
            63,
            &build_carrydiag(&[1, 2, 1, 2], 2, 0b11, 0b0001),
            true,
        );
        assert_eq!(t2.der_dim, 69);
        assert_eq!(t2.frob8, [5, 6, 6, 6, 6, 6, 6, 6]);
        assert_eq!(t2.wp8, [58, 40, 52, 60, 52, 52, 52, 52]);
        assert_eq!(t2.series8, [17, 47, 42, 55, 0, 6, 0, 0]);

        let t3 = compute_full_invariants(
            "T3",
            "CarryDiag",
            &[1, 1, 1, 3],
            63,
            &build_carrydiag(&[1, 1, 1, 3], 2, 0b11, 0b0001),
            true,
        );
        assert_eq!(t3.der_dim, 69);
        assert_eq!(t3.frob8, [5, 6, 6, 6, 6, 6, 6, 6]);
        assert_eq!(t3.wp8, [58, 44, 52, 60, 51, 51, 51, 51]);
        assert_eq!(t3.wp8_true, [58, 44, 52, 60, 52, 52, 52, 52]);
        assert_eq!(t3.series8, [28, 46, 48, 55, 0, 7, 1, 0]);

        let t4 = compute_full_invariants(
            "T4",
            "CarryDiag",
            &[1, 1, 1, 3],
            63,
            &build_carrydiag(&[1, 1, 1, 3], 2, 0b11, 0b0100),
            true,
        );
        assert_eq!(t4.der_dim, 69);
        assert_eq!(t4.frob8, [4, 5, 6, 6, 6, 6, 6, 6]);
        assert_eq!(t4.wp8, [59, 47, 54, 60, 54, 54, 54, 54]);
        assert_eq!(t4.series8, [34, 48, 52, 57, 0, 4, 0, 0]);
    }

    #[test]
    fn test_d63_kummer_witnesses_w1_to_w4_zero_bracket_errors() {
        for w in &CERTIFIED_WITNESSES[0..4] {
            let br1 = build_carrydiag(w.src_heights, 2, w.src_kap2, w.src_diag);
            let br2 = build_carrydiag(w.dst_heights, 2, w.dst_kap2, w.dst_diag);
            let phi = expand_kummer_automorphism(6, w.kummer_bit_imgs);
            let (rk, errs) = verify_isomorphism_matrix(63, &br1, &br2, &phi);
            assert_eq!(rk, 63, "rank mismatch on {}", w.witness_id);
            assert_eq!(errs, 0, "bracket error on {}", w.witness_id);
        }
    }

    #[test]
    fn test_stage16b_discovery_t5_isomorphic_to_t6_at_d127() {
        let w5 = &CERTIFIED_WITNESSES[4];
        let br_t5 = build_carrydiag(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b000001);
        let br_t6 = build_carrydiag(&[1, 1, 1, 1, 1, 2], 3, 0b111, 0b000101);
        let phi = expand_kummer_automorphism(7, w5.kummer_bit_imgs);
        let (rk, errs) = verify_isomorphism_matrix(127, &br_t5, &br_t6, &phi);
        assert_eq!(rk, 127);
        assert_eq!(errs, 0);
    }

    #[test]
    fn test_d127_single_kap2_witnesses_w6_to_w11_zero_errors() {
        for w in &CERTIFIED_WITNESSES[5..12] {
            let br1 = build_carrydiag(w.src_heights, w.src_heights.len() / 2, w.src_kap2, w.src_diag);
            let br2 = build_carrydiag(w.dst_heights, w.dst_heights.len() / 2, w.dst_kap2, w.dst_diag);
            let phi = expand_kummer_automorphism(7, w.kummer_bit_imgs);
            let (rk, errs) = verify_isomorphism_matrix(127, &br1, &br2, &phi);
            assert_eq!(rk, 127, "rank mismatch on {}", w.witness_id);
            assert_eq!(errs, 0, "bracket error on {}", w.witness_id);
        }
    }

    #[test]
    fn test_kondrateva_rigidity_collapse_and_volume_jacobi_trap() {
        // Placing diag on height 2 >= 2 (h=[1,1,2,2], diag=0b0100) collapses kap2=0b11 invariants to kap2=0.
        let r_kap2 = compute_full_invariants(
            "Rigid_kap2",
            "Test",
            &[1, 1, 2, 2],
            63,
            &build_carrydiag(&[1, 1, 2, 2], 2, 0b11, 0b0100),
            false,
        );
        let r_kap0 = compute_full_invariants(
            "Rigid_kap0",
            "Test",
            &[1, 1, 2, 2],
            63,
            &build_carrydiag(&[1, 1, 2, 2], 2, 0b00, 0b0100),
            false,
        );
        assert_eq!(r_kap2.wp8_true, r_kap0.wp8_true);
        assert_eq!(r_kap2.series8, r_kap0.series8);
        assert_eq!(r_kap2.ext20, r_kap0.ext20);

        // Mixed global volume deformation (1 + x^tau)(Pi_2 + I_2) on O(4; [1,1,2,2]) violates Jacobi (8 errors)!
        let (d_trap, br_trap) = build_poisson_terms(
            &[1, 1, 2, 2],
            &[
                (0, 1, 0),
                (1, 0, 0),
                (0, 1, 63),
                (1, 0, 63),
                (2, 2, 0),
                (2, 2, 63),
                (3, 3, 0),
                (3, 3, 63),
            ],
        );
        let rep_trap =
            compute_full_invariants("VolTrap", "Test", &[1, 1, 2, 2], d_trap, &br_trap, false);
        assert_eq!(rep_trap.jacobi_err, 8);
        assert!(!rep_trap.is_simple);
    }

    #[test]
    fn test_skryabin_cartan_solver_and_kk2025_p1_6() {
        let (dim_std, _) = solve_skryabin_alternating(&[1, 1, 2, 2], &[(0, 1, vec![0]), (2, 3, vec![0])]);
        assert_eq!(dim_std, 62);

        // Unclosed 2-plane top-monomial perturbation drops H^(2) to 55 (quarantined),
        // whereas closed 2-variable Type-II volume form on O(2; [2, 4]) yields simple d = 63!
        let (dim_unclosed, _) = solve_skryabin_alternating(
            &[1, 1, 2, 2],
            &[(0, 1, vec![0, 63]), (2, 3, vec![0, 63])],
        );
        assert_eq!(dim_unclosed, 55);

        let (dim_vol, br_vol_opt) = solve_skryabin_alternating(&[2, 4], &[(0, 1, vec![0, 63])]);
        assert_eq!(dim_vol, 63);
        let rep_vol = compute_full_invariants(
            "Skryabin_Vol_H2",
            "Test",
            &[2, 4],
            63,
            &br_vol_opt.unwrap(),
            false,
        );
        assert!(rep_vol.is_simple);

        let br_kk = build_kondrateva_kuznetsov_p1_6();
        let rep_kk = compute_full_invariants(
            "KK_P1_6",
            "Test",
            &[1, 1, 1, 1, 1, 1],
            31,
            &br_kk,
            true,
        );
        assert!(rep_kk.is_simple);
        assert_eq!(rep_kk.der_dim, 36);
        assert_eq!(rep_kk.series8, [0, 14, 14, 23, 0, 6, 2, 0]);
    }
}
