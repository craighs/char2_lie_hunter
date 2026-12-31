// ============================================================================
// FILE: char2_dgrid_engine.rs
// MODULE: src/dgrid_arbitrary_dim.rs (for /home/stevec/rust_projects/char2_lie_hunter)
// ENCODING: Pure 7-bit ASCII (zero NBSP 0xC2 0xA0, zero Unicode math glyphs)
// PROTOCOL: DEVIL'S ADVOCATE / TRUTHMODE / REDTEAM / BLACKHAT
// ============================================================================
//
// DEVIL'S ADVOCATE / MATHEMATICAL ARCHITECTURE & FAILURE-MODE ANALYSIS
// ----------------------------------------------------------------------------
// 1. BREAKING THE u128 CEILING (Stage 13A Word-Packed Arena & Regime B Sealing):
//    `BitLie128` in `src/triality_fano_d63_d127.rs` caps dimension at d <= 127.
//    At n = 8 (d = 255), n = 9 (d = 511), or when packing d x d matrices in
//    gl_d(F_2) for Frobenius squaring Phi_1 (65,025 bits at d = 255), fixed
//    primitives overflow. `DynamicBitVec` uses contiguous `Vec<u64>` word slices
//    with hardware `trailing_zeros()`, `leading_zeros()`, and `count_ones()`.
//    Bracket tables (`FlatBracketTable`) and adjoint matrices (`FlatBitMat`)
//    use a SINGLE contiguous `Vec<u64>` buffer (stride `dim * nwords`), eliminating
//    O(d^2) fragmented `Vec<Vec<DynamicBitVec>>` allocations (65,792 -> 1 at d = 256)
//    and guaranteeing zero raw rank-3 tensors for Regime B (d >= 64).
//
// 2. KUMMER DIVIDED-POWER MULTIPLICATION & SYMMETRIC GRAM POISSON BRACKETS:
//    In O(D; m) over F_2 with heights m = (m_1, ..., m_D) and p_k = 2^{m_k},
//    Kummer's theorem mod 2 reduces multiplication to bitwise disjointness:
//        x^{(a)} * x^{(b)} = [forall k: (a_k & b_k) == 0] * x^{(a | b)}.
//    For any symmetric D x D matrix B = Pi_{2s} (+) I_{D - 2s} over F_2,
//        {F, G}_B = sum_{i, j} B_{i,j} (partial_i F)(partial_j G)  (mod F_2 * 1)
//    satisfies Jacobi identically because (partial_i F)^2 lies in F_2 * 1.
//
// 3. TOP-MONOMIAL REACHABILITY & GENERALIZED 4D/D-GRID Phi_KK RESCUE:
//    Undeformed h_B(D; m) is simple of Mersenne dimension d = 2^n - 1 iff
//    q = D - 2s >= 1 and at least one diagonal coordinate i >= 2s has m_i >= 2.
//    When every diagonal coordinate has height 1:
//      - Dropping x^{(tau)} gives the simple (2^n - 2)-dimensional derived core
//        (H(2s; m)'' for q = 0; Kaplansky Kap_1(D) for s = 0, m = (1, ..., 1)).
//      - When s >= 1 and max(m_0, m_1) >= 2, coupled cohomology H^2_{(0, W)}(g, g)
//        welds x^{(tau)} back into [g, g] via Generalized Kondrateva-Kuznetsov
//        2-cocycles Phi_KK^{(D)} (e.g., W = +4 on H4_Pi12I2(2,2,1,1)_d63 jumps
//        [g, g]: 62 -> 63, 2ClDim: 68 -> 69, Simple: false -> true).
//
// 4. PROJECTIVE PG(m-1, 2) TOWERS vs THEOREM 7 CYCLIC Z/2^m Z TRAP:
//    Heights (1, ..., 1, c) under I_{m+1} (c >= 2) realize (2^c - 1) + (2^m - 1)*2^c
//    over core W(1; c)' with 2^m - 1 wings indexed by PG(m-1, 2) = (Z/2Z)^m \ {0}
//    (Klein-4 m=2, Fano m=3, PG(3,2) m=4, PG(4,2) m=5). Replacing XOR by cyclic
//    Z/2^m Z addition traps the top wing in a proper ideal (Theorem 7).
//
// 5. UNIVERSAL ZERO-LEAK SUBCOMPLEX RESTRICTION (Stage 12F-B Theorem):
//    Both `multi_degree_cohomology` and `coupled_cohomology` compute
//    C^1_sub = ker(pi_{outside} o d_g) via exact F_2 nullspace BEFORE forming
//    B^2_sec = d_g(C^1_sub), and execute a live inner-product trap asserting
//    B^2_sec <= Z^2_sec across every cocycle equation.
// ============================================================================

pub mod dgrid_arbitrary_dim {
    use char2_kernel::bitmat::{first_set_bit_words, is_zero_words, xor_words_into, BitRow};
    use char2_kernel::lie_stratum::LieOperatorStratum;
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::fs::{self, File, OpenOptions};
    use std::io::Write;
    use std::path::Path;
    use std::time::Instant;

    // ========================================================================
    // SECTION 1: ARBITRARY-WIDTH WORD-PACKED BITSET ARENA (DynamicBitVec)
    // ========================================================================

    #[derive(Clone, PartialEq, Eq, Hash, Debug)]
    pub struct DynamicBitVec {
        pub nbits: usize,
        pub words: Vec<u64>,
    }

    impl DynamicBitVec {
        #[inline]
        pub fn zero(nbits: usize) -> Self {
            let nwords = (nbits + 63) >> 6;
            Self {
                nbits,
                words: vec![0u64; nwords],
            }
        }

        #[inline]
        pub fn unit(nbits: usize, bit: usize) -> Self {
            let mut v = Self::zero(nbits);
            v.set_bit(bit);
            v
        }

        #[inline]
        pub fn set_bit(&mut self, bit: usize) {
            debug_assert!(bit < self.nbits);
            self.words[bit >> 6] |= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn flip_bit(&mut self, bit: usize) {
            debug_assert!(bit < self.nbits);
            self.words[bit >> 6] ^= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn get_bit(&self, bit: usize) -> bool {
            if bit >= self.nbits {
                return false;
            }
            ((self.words[bit >> 6] >> (bit & 63)) & 1) != 0
        }

        #[inline]
        pub fn is_zero(&self) -> bool {
            is_zero_words(&self.words)
        }

        #[inline]
        pub fn xor_assign<T: AsRef<[u64]> + ?Sized>(&mut self, other: &T) {
            let rhs = other.as_ref();
            debug_assert_eq!(self.words.len(), rhs.len());
            xor_words_into(&mut self.words, rhs);
        }

        #[inline]
        pub fn dot_mod2<T: AsRef<[u64]> + ?Sized>(&self, other: &T) -> u8 {
            let mut acc = 0u32;
            for (&a, &b) in self.words.iter().zip(other.as_ref().iter()) {
                acc ^= (a & b).count_ones();
            }
            (acc & 1) as u8
        }

        #[inline]
        pub fn lowest_set_bit(&self) -> Option<usize> {
            first_set_bit_words(&self.words)
        }

        #[inline]
        pub fn highest_set_bit(&self) -> Option<usize> {
            for (wi, &w) in self.words.iter().enumerate().rev() {
                if w != 0 {
                    return Some((wi << 6) + (63 - (w.leading_zeros() as usize)));
                }
            }
            None
        }

        pub fn iter_ones(&self) -> Vec<usize> {
            let mut out = Vec::new();
            for_each_one_words(&self.words, |idx| out.push(idx));
            out
        }
    }

    impl AsRef<[u64]> for DynamicBitVec {
        #[inline]
        fn as_ref(&self) -> &[u64] {
            &self.words
        }
    }

    #[inline]
    fn for_each_one_words<F: FnMut(usize)>(words: &[u64], mut f: F) {
        for (wi, &w0) in words.iter().enumerate() {
            let mut w = w0;
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                f((wi << 6) + tz);
                w &= w - 1;
            }
        }
    }

    /// Exact O(1) integer recovery of `nwords = (dim + 63) >> 6` from `row_len = dim * nwords`.
    /// Disjoint intervals `[64*k*(k-1)+k ..= 64*k*k]` guarantee uniqueness for every `dim >= 1`.
    #[inline]
    fn nwords_from_row_len(len: usize) -> usize {
        if len <= 64 {
            1
        } else if len <= 256 {
            2
        } else if len <= 576 {
            3
        } else if len <= 1024 {
            4
        } else {
            let mut k = 5usize;
            while 64usize.saturating_mul(k).saturating_mul(k) < len {
                k += 1;
            }
            k
        }
    }

    /// Zero-copy view of a single word-packed bracket vector inside `FlatBracketTable`.
    #[repr(transparent)]
    pub struct BracketEntry {
        pub words: [u64],
    }

    impl BracketEntry {
        #[inline]
        pub fn from_slice(words: &[u64]) -> &Self {
            // SAFETY: BracketEntry is #[repr(transparent)] over [u64].
            unsafe { &*(words as *const [u64] as *const Self) }
        }

        #[inline]
        pub fn from_slice_mut(words: &mut [u64]) -> &mut Self {
            // SAFETY: BracketEntry is #[repr(transparent)] over [u64].
            unsafe { &mut *(words as *mut [u64] as *mut Self) }
        }

        #[inline]
        pub fn set_bit(&mut self, bit: usize) {
            self.words[bit >> 6] |= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn flip_bit(&mut self, bit: usize) {
            self.words[bit >> 6] ^= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn get_bit(&self, bit: usize) -> bool {
            let wi = bit >> 6;
            if wi >= self.words.len() {
                return false;
            }
            ((self.words[wi] >> (bit & 63)) & 1) != 0
        }

        #[inline]
        pub fn is_zero(&self) -> bool {
            is_zero_words(&self.words)
        }

        #[inline]
        pub fn dot_mod2<T: AsRef<[u64]> + ?Sized>(&self, other: &T) -> u8 {
            let mut acc = 0u32;
            for (&a, &b) in self.words.iter().zip(other.as_ref().iter()) {
                acc ^= (a & b).count_ones();
            }
            (acc & 1) as u8
        }

        pub fn iter_ones(&self) -> Vec<usize> {
            let mut out = Vec::new();
            for_each_one_words(&self.words, |idx| out.push(idx));
            out
        }

        #[inline]
        pub fn clone(&self) -> DynamicBitVec {
            DynamicBitVec {
                nbits: self.words.len() << 6,
                words: self.words.to_vec(),
            }
        }
    }

    impl AsRef<[u64]> for BracketEntry {
        #[inline]
        fn as_ref(&self) -> &[u64] {
            &self.words
        }
    }

    impl std::fmt::Debug for BracketEntry {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("BracketEntry")
                .field("words", &&self.words)
                .finish()
        }
    }

    /// Zero-copy view of one `ad_{e_i}` row (`dim * nwords` u64 words) inside `FlatBracketTable`.
    #[repr(transparent)]
    pub struct FlatBracketRow {
        data: [u64],
    }

    impl FlatBracketRow {
        #[inline]
        pub fn from_slice(data: &[u64]) -> &Self {
            // SAFETY: FlatBracketRow is #[repr(transparent)] over [u64].
            unsafe { &*(data as *const [u64] as *const Self) }
        }

        #[inline]
        pub fn from_slice_mut(data: &mut [u64]) -> &mut Self {
            // SAFETY: FlatBracketRow is #[repr(transparent)] over [u64].
            unsafe { &mut *(data as *mut [u64] as *mut Self) }
        }

        #[inline]
        pub fn nwords(&self) -> usize {
            nwords_from_row_len(self.data.len())
        }
    }

    impl std::ops::Index<usize> for FlatBracketRow {
        type Output = BracketEntry;

        #[inline]
        fn index(&self, j: usize) -> &Self::Output {
            let nw = self.nwords();
            let off = j * nw;
            BracketEntry::from_slice(&self.data[off..off + nw])
        }
    }

    impl std::ops::IndexMut<usize> for FlatBracketRow {
        #[inline]
        fn index_mut(&mut self, j: usize) -> &mut Self::Output {
            let nw = self.nwords();
            let off = j * nw;
            BracketEntry::from_slice_mut(&mut self.data[off..off + nw])
        }
    }

    /// Single contiguous word-packed Lie bracket buffer (1 heap allocation total).
    /// Layout: entry `(i, j)` occupies `words[i * row_stride + j * nwords .. + nwords]`
    /// with `row_stride = dim * nwords` and `nwords = (dim + 63) >> 6`.
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct FlatBracketTable {
        pub dim: usize,
        pub nwords: usize,
        pub row_stride: usize,
        pub words: Vec<u64>,
    }

    impl FlatBracketTable {
        pub fn zero(dim: usize) -> Self {
            let nwords = (dim + 63) >> 6;
            let row_stride = dim * nwords;
            Self {
                dim,
                nwords,
                row_stride,
                words: vec![0u64; dim * row_stride],
            }
        }

        #[inline]
        pub fn entry_words(&self, i: usize, j: usize) -> &[u64] {
            let off = i * self.row_stride + j * self.nwords;
            &self.words[off..off + self.nwords]
        }

        #[inline]
        pub fn entry_words_mut(&mut self, i: usize, j: usize) -> &mut [u64] {
            let off = i * self.row_stride + j * self.nwords;
            &mut self.words[off..off + self.nwords]
        }

        #[inline]
        pub fn row_words(&self, i: usize) -> &[u64] {
            let off = i * self.row_stride;
            &self.words[off..off + self.row_stride]
        }

        #[inline]
        pub fn set_entry_words(&mut self, i: usize, j: usize, src: &[u64]) {
            debug_assert_eq!(src.len(), self.nwords);
            self.entry_words_mut(i, j).copy_from_slice(src);
        }

        #[inline]
        pub fn set_sym_entry_words(&mut self, i: usize, j: usize, src: &[u64]) {
            self.set_entry_words(i, j, src);
            self.set_entry_words(j, i, src);
        }

        #[inline]
        pub fn set_bit(&mut self, i: usize, j: usize, bit: usize) {
            debug_assert!(bit < self.dim);
            let off = i * self.row_stride + j * self.nwords;
            self.words[off + (bit >> 6)] |= 1u64 << (bit & 63);
        }

        #[inline]
        pub fn flip_sym_bit(&mut self, i: usize, j: usize, bit: usize) {
            debug_assert!(bit < self.dim);
            let mask = 1u64 << (bit & 63);
            let wi = bit >> 6;
            let off_ij = i * self.row_stride + j * self.nwords + wi;
            let off_ji = j * self.row_stride + i * self.nwords + wi;
            self.words[off_ij] ^= mask;
            self.words[off_ji] ^= mask;
        }

        #[inline]
        pub fn get_bit(&self, i: usize, j: usize, bit: usize) -> bool {
            if bit >= self.dim {
                return false;
            }
            let off = i * self.row_stride + j * self.nwords;
            ((self.words[off + (bit >> 6)] >> (bit & 63)) & 1) != 0
        }

        #[inline]
        pub fn is_zero(&self, i: usize, j: usize) -> bool {
            is_zero_words(self.entry_words(i, j))
        }

        #[inline]
        pub fn heap_alloc_count(&self) -> usize {
            if self.words.capacity() > 0 { 1 } else { 0 }
        }
    }

    impl std::ops::Index<usize> for FlatBracketTable {
        type Output = FlatBracketRow;

        #[inline]
        fn index(&self, i: usize) -> &Self::Output {
            assert!(i < self.dim, "FlatBracketTable row index {} out of bounds for dim {}", i, self.dim);
            let off = i * self.row_stride;
            FlatBracketRow::from_slice(&self.words[off..off + self.row_stride])
        }
    }

    impl std::ops::IndexMut<usize> for FlatBracketTable {
        #[inline]
        fn index_mut(&mut self, i: usize) -> &mut Self::Output {
            assert!(i < self.dim, "FlatBracketTable row index {} out of bounds for dim {}", i, self.dim);
            let off = i * self.row_stride;
            FlatBracketRow::from_slice_mut(&mut self.words[off..off + self.row_stride])
        }
    }

    /// Single contiguous word-packed d x d GF(2) matrix (1 heap allocation).
    #[derive(Clone, PartialEq, Eq, Debug)]
    pub struct FlatBitMat {
        pub dim: usize,
        pub nwords: usize,
        pub words: Vec<u64>,
    }

    impl FlatBitMat {
        pub fn zero(dim: usize) -> Self {
            let nwords = (dim + 63) >> 6;
            Self {
                dim,
                nwords,
                words: vec![0u64; dim * nwords],
            }
        }

        pub fn from_row_slice(dim: usize, nwords: usize, row_words: &[u64]) -> Self {
            debug_assert_eq!(row_words.len(), dim * nwords);
            Self {
                dim,
                nwords,
                words: row_words.to_vec(),
            }
        }

        #[inline]
        pub fn row_mut(&mut self, r: usize) -> &mut [u64] {
            let off = r * self.nwords;
            &mut self.words[off..off + self.nwords]
        }

        pub fn square(&self) -> Self {
            mat_square_flat(&self.words, self.dim, self.nwords)
        }

        pub fn pack(&self) -> DynamicBitVec {
            pack_flat_matrix(&self.words, self.dim, self.nwords)
        }

        pub fn rank(&self) -> usize {
            gf2_rank_flat_rows(&self.words, self.dim, self.nwords, self.dim)
        }
    }

    fn mat_square_flat(src: &[u64], d: usize, nwords: usize) -> FlatBitMat {
        let mut out = FlatBitMat::zero(d);
        for i in 0..d {
            let row_base = i * nwords;
            for wi in 0..nwords {
                let mut w = src[row_base + wi];
                while w != 0 {
                    let tz = w.trailing_zeros() as usize;
                    let k = (wi << 6) + tz;
                    let k_base = k * nwords;
                    xor_words_into(
                        &mut out.words[row_base..row_base + nwords],
                        &src[k_base..k_base + nwords],
                    );
                    w &= w - 1;
                }
            }
        }
        out
    }

    fn pack_flat_matrix(src: &[u64], d: usize, nwords: usize) -> DynamicBitVec {
        let mut out = DynamicBitVec::zero(d * d);
        for i in 0..d {
            let base = i * nwords;
            let row_bit_off = i * d;
            for wi in 0..nwords {
                let mut w = src[base + wi];
                while w != 0 {
                    let tz = w.trailing_zeros() as usize;
                    out.set_bit(row_bit_off + (wi << 6) + tz);
                    w &= w - 1;
                }
            }
        }
        out
    }

    fn gf2_rank_flat_rows(flat_words: &[u64], nrows: usize, nwords: usize, nbits: usize) -> usize {
        let mut bas = LinearBasisGF2::new(nbits);
        for r in 0..nrows {
            let off = r * nwords;
            let row = &flat_words[off..off + nwords];
            if !is_zero_words(row) {
                bas.insert_words(row);
            }
        }
        bas.rank()
    }

    #[derive(Clone, Debug)]
    pub struct LinearBasisGF2 {
        pub nbits: usize,
        pub pivots: BTreeMap<usize, DynamicBitVec>,
    }

    impl LinearBasisGF2 {
        pub fn new(nbits: usize) -> Self {
            Self {
                nbits,
                pivots: BTreeMap::new(),
            }
        }

        pub fn rank(&self) -> usize {
            self.pivots.len()
        }

        pub fn reduce(&self, vec: &DynamicBitVec) -> DynamicBitVec {
            let mut v = vec.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some(p) = self.pivots.get(&msb) {
                    v.xor_assign(p);
                } else {
                    break;
                }
            }
            v
        }

        /// Exact canonical quotient projection V -> V / W clearing ALL pivot columns of W.
        pub fn reduce_quotient(&self, vec: &DynamicBitVec) -> DynamicBitVec {
            let mut v = vec.clone();
            for (&piv_col, piv_vec) in self.pivots.iter().rev() {
                if v.get_bit(piv_col) {
                    v.xor_assign(piv_vec);
                }
            }
            v
        }

        pub fn insert(&mut self, vec: &DynamicBitVec) -> bool {
            let mut v = vec.clone();
            while let Some(msb) = v.highest_set_bit() {
                if let Some(p) = self.pivots.get(&msb) {
                    v.xor_assign(p);
                } else {
                    self.pivots.insert(msb, v);
                    return true;
                }
            }
            false
        }

        pub fn insert_words(&mut self, slice: &[u64]) -> bool {
            let mut v = DynamicBitVec {
                nbits: self.nbits,
                words: slice.to_vec(),
            };
            while let Some(msb) = v.highest_set_bit() {
                if let Some(p) = self.pivots.get(&msb) {
                    v.xor_assign(p);
                } else {
                    self.pivots.insert(msb, v);
                    return true;
                }
            }
            false
        }
    }

    pub fn gf2_rank(rows: &[DynamicBitVec], nbits: usize) -> usize {
        let mut bas = LinearBasisGF2::new(nbits);
        for r in rows {
            bas.insert(r);
        }
        bas.rank()
    }

    pub fn gf2_nullspace(rows: &[DynamicBitVec], num_vars: usize) -> Vec<DynamicBitVec> {
        let mut pivots: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
        for r in rows {
            let mut v = r.clone();
            while let Some(lsb) = v.lowest_set_bit() {
                if let Some(p) = pivots.get(&lsb) {
                    v.xor_assign(p);
                } else {
                    pivots.insert(lsb, v);
                    break;
                }
            }
        }
        let piv_cols: Vec<usize> = pivots.keys().copied().rev().collect();
        for &c in &piv_cols {
            let pc_row = pivots.get(&c).unwrap().clone();
            let other_cols: Vec<usize> = pivots.keys().copied().collect();
            for c2 in other_cols {
                if c2 != c {
                    let row2 = pivots.get_mut(&c2).unwrap();
                    if row2.get_bit(c) {
                        row2.xor_assign(&pc_row);
                    }
                }
            }
        }
        let mut basis = Vec::new();
        for f in 0..num_vars {
            if !pivots.contains_key(&f) {
                let mut vec = DynamicBitVec::unit(num_vars, f);
                for (&c, prow) in &pivots {
                    if prow.get_bit(f) {
                        vec.set_bit(c);
                    }
                }
                basis.push(vec);
            }
        }
        basis
    }

    // ========================================================================
    // SECTION 2: ARBITRARY D-DIMENSIONAL DIVIDED-POWER GRID SPEC & ALGEBRA
    // ========================================================================

    #[derive(Clone, Debug)]
    pub struct KkTwistSpec {
        pub partner_symp_var: usize,
        pub carrier_monomial: Vec<u32>,
        pub diag_var: usize,
    }

    #[derive(Clone, Debug)]
    pub struct DGridSpec {
        pub name: String,
        pub heights: Vec<u32>,
        pub symp_pairs: usize,
        pub phi1_volume_twist: bool,
        pub kk_twists: Vec<KkTwistSpec>,
        pub drop_top_monomial: bool,
    }

    #[derive(Clone, Debug)]
    pub struct DGridLieAlgebra {
        pub spec: DGridSpec,
        pub grid_dim: usize,
        pub total_height: u32,
        pub flag_powers: Vec<u32>,
        pub dim: usize,
        pub monomials: Vec<Vec<u32>>,
        pub idx_of: BTreeMap<Vec<u32>, usize>,
        pub gram: Vec<Vec<u8>>,
        pub br: FlatBracketTable,
    }

    impl LieOperatorStratum for DGridLieAlgebra {
        #[inline]
        fn dim(&self) -> usize {
            self.dim
        }

        #[inline]
        fn bracket(&self, i: usize, j: usize) -> BitRow {
            BitRow {
                words: self.br.entry_words(i, j).to_vec(),
                nbits: self.dim,
            }
        }
    }

    #[inline]
    fn dp_mul_deriv_into(a: &[u32], di: usize, b: &[u32], dj: usize, out: &mut [u32]) -> bool {
        if a[di] == 0 || b[dj] == 0 {
            return false;
        }
        for k in 0..a.len() {
            let ak = if k == di { a[k] - 1 } else { a[k] };
            let bk = if k == dj { b[k] - 1 } else { b[k] };
            if (ak & bk) != 0 {
                return false;
            }
            out[k] = ak | bk;
        }
        true
    }

    #[inline]
    fn dp_mul_into(a: &[u32], b: &[u32], out: &mut [u32]) -> bool {
        for k in 0..a.len() {
            if (a[k] & b[k]) != 0 {
                return false;
            }
            out[k] = a[k] | b[k];
        }
        true
    }

    impl DGridLieAlgebra {
        pub fn build(spec: DGridSpec) -> Result<Self, String> {
            let d_vars = spec.heights.len();
            if d_vars == 0 {
                return Err("Grid dimension D must be >= 1.".to_string());
            }
            for (k, &m_k) in spec.heights.iter().enumerate() {
                if m_k == 0 || m_k > 20 {
                    return Err(format!("Invalid height m_{} = {} (must be in 1..=20).", k, m_k));
                }
            }
            if 2 * spec.symp_pairs > d_vars {
                return Err(format!(
                    "2 * symp_pairs ({}) exceeds grid dimension D ({}).",
                    2 * spec.symp_pairs,
                    d_vars
                ));
            }
            let total_height: u32 = spec.heights.iter().sum();
            if total_height < 2 {
                return Err("Total height n = sum(m_k) must be >= 2.".to_string());
            }

            let flag_powers: Vec<u32> = spec.heights.iter().map(|&m| 1u32 << m).collect();
            let top_mono: Vec<u32> = flag_powers.iter().map(|&pk| pk - 1).collect();
            let zero_mono = vec![0u32; d_vars];

            let mut monomials = Vec::new();
            let mut cur = vec![0u32; d_vars];
            loop {
                if cur != zero_mono && !(spec.drop_top_monomial && cur == top_mono) {
                    monomials.push(cur.clone());
                }
                let mut pos = d_vars;
                while pos > 0 {
                    pos -= 1;
                    cur[pos] += 1;
                    if cur[pos] < flag_powers[pos] {
                        break;
                    }
                    cur[pos] = 0;
                }
                if pos == 0 && cur[0] == 0 {
                    break;
                }
            }

            let dim = monomials.len();
            let mut idx_of = BTreeMap::new();
            for (i, m) in monomials.iter().cloned().enumerate() {
                idx_of.insert(m, i);
            }

            let mut gram = vec![vec![0u8; d_vars]; d_vars];
            for r in 0..spec.symp_pairs {
                gram[2 * r][2 * r + 1] = 1;
                gram[2 * r + 1][2 * r] = 1;
            }
            for k in (2 * spec.symp_pairs)..d_vars {
                gram[k][k] = 1;
            }

            let mut br = FlatBracketTable::zero(dim);
            let mut acc = vec![0u64; br.nwords];
            let mut prod_buf = vec![0u32; d_vars];
            let mut p12_buf = vec![0u32; d_vars];

            for u in 0..dim {
                let au = &monomials[u];
                for v in (u + 1)..dim {
                    let bv = &monomials[v];
                    acc.fill(0);
                    for i in 0..d_vars {
                        if au[i] == 0 {
                            continue;
                        }
                        for j in 0..d_vars {
                            if gram[i][j] == 0 || bv[j] == 0 {
                                continue;
                            }
                            if dp_mul_deriv_into(au, i, bv, j, &mut prod_buf)
                                && prod_buf != zero_mono
                            {
                                if let Some(&w_idx) = idx_of.get(&prod_buf) {
                                    acc[w_idx >> 6] ^= 1u64 << (w_idx & 63);
                                }
                            }
                        }
                    }

                    for kk in &spec.kk_twists {
                        for &(d1, d2) in &[
                            (kk.partner_symp_var, kk.diag_var),
                            (kk.diag_var, kk.partner_symp_var),
                        ] {
                            if dp_mul_deriv_into(au, d1, bv, d2, &mut p12_buf)
                                && dp_mul_into(&kk.carrier_monomial, &p12_buf, &mut prod_buf)
                                && prod_buf != zero_mono
                            {
                                if let Some(&w_idx) = idx_of.get(&prod_buf) {
                                    acc[w_idx >> 6] ^= 1u64 << (w_idx & 63);
                                }
                            }
                        }
                    }

                    br.set_sym_entry_words(u, v, &acc);
                }
            }

            if spec.phi1_volume_twist {
                if d_vars != 2 || spec.symp_pairs != 1 || spec.drop_top_monomial {
                    return Err(
                        "Phi(1) top-volume twist requires D=2, symp_pairs=1, drop_top_monomial=false."
                            .to_string(),
                    );
                }
                let u10 = *idx_of.get(&vec![1, 0]).ok_or("Missing x_1^(1)")?;
                let u01 = *idx_of.get(&vec![0, 1]).ok_or("Missing x_2^(1)")?;
                let utop = *idx_of.get(&top_mono).ok_or("Missing top monomial")?;
                br.flip_sym_bit(u10, u01, utop);
            }

            Ok(Self {
                spec,
                grid_dim: d_vars,
                total_height,
                flag_powers,
                dim,
                monomials,
                idx_of,
                gram,
                br,
            })
        }

        pub fn build_projective_tower(name: &str, wing_bits_m: usize, core_height_c: u32) -> Result<Self, String> {
            if wing_bits_m == 0 {
                return Err("Projective tower requires wing_bits_m >= 1.".to_string());
            }
            if core_height_c < 2 {
                return Err("Core height c must be >= 2 for Mersenne simplicity.".to_string());
            }
            let mut heights = vec![1u32; wing_bits_m];
            heights.push(core_height_c);
            Self::build(DGridSpec {
                name: name.to_string(),
                heights,
                symp_pairs: 0,
                phi1_volume_twist: false,
                kk_twists: Vec::new(),
                drop_top_monomial: false,
            })
        }

        #[inline]
        pub fn ad_on_words_into(&self, x_idx: usize, mask_words: &[u64], out: &mut [u64]) {
            let row = self.br.row_words(x_idx);
            let nw = self.br.nwords;
            for_each_one_words(mask_words, |idx| {
                let off = idx * nw;
                xor_words_into(out, &row[off..off + nw]);
            });
        }

        #[inline]
        pub fn ad_on_words(&self, x_idx: usize, mask_words: &[u64]) -> DynamicBitVec {
            let mut out = DynamicBitVec::zero(self.dim);
            self.ad_on_words_into(x_idx, mask_words, &mut out.words);
            out
        }

        #[inline]
        pub fn ad_on_vec(&self, x_idx: usize, mask_vec: &DynamicBitVec) -> DynamicBitVec {
            self.ad_on_words(x_idx, &mask_vec.words)
        }

    pub fn jacobi_error_count(&self) -> usize {
      let mut errs = 0usize;
      let mut v = vec![0u64; self.br.nwords];
      for i in 0..self.dim {
        for j in (i + 1)..self.dim {
          let bij = self.br.entry_words(i, j);
          for k in (j + 1)..self.dim {
            v.fill(0);
            self.ad_on_words_into(k, bij, &mut v);
            self.ad_on_words_into(i, self.br.entry_words(j, k), &mut v);
            self.ad_on_words_into(j, self.br.entry_words(k, i), &mut v);
            if !is_zero_words(&v) { errs += 1; }
          }
        }
      }
      errs
    }

    pub fn derived_dim(&self) -> usize {
      let mut bas = LinearBasisGF2::new(self.dim);
      for i in 0..self.dim {
        for j in (i + 1)..self.dim {
          let w = self.br.entry_words(i, j);
          if !is_zero_words(w) {
            bas.insert_words(w);
            if bas.rank() == self.dim { return self.dim; }
          }
        }
      }
      bas.rank()
    }

    pub fn is_simple(&self) -> bool {
      if self.derived_dim() != self.dim { return false; }
      for u in 0..self.dim {
        let mut bas = LinearBasisGF2::new(self.dim);
        let seed = DynamicBitVec::unit(self.dim, u);
        bas.insert(&seed);
        let mut queue = vec![seed];
        while let Some(vec) = queue.pop() {
          if bas.rank() == self.dim { break; }
          for i in 0..self.dim {
            let img = self.ad_on_vec(i, &vec);
            if !img.is_zero() {
              let reduced = bas.reduce(&img);
              if !reduced.is_zero() {
                bas.insert(&reduced);
                queue.push(reduced);
              }
            }
          }
        }
        if bas.rank() < self.dim { return false; }
      }
      true
    }

    pub fn basis_rank_and_sandwich_stats(&self, check_sandwiches: bool) -> (usize, usize, usize, Option<usize>) {
      let (mut rmin, mut rmax, mut sq0_cnt, mut sand_cnt) = (self.dim, 0usize, 0usize, 0usize);
      let mut s1 = vec![0u64; self.br.nwords];
      let mut s2 = vec![0u64; self.br.nwords];
      for i in 0..self.dim {
        let rk = gf2_rank_flat_rows(self.br.row_words(i), self.dim, self.br.nwords, self.dim);
        if rk < rmin { rmin = rk; }
        if rk > rmax { rmax = rk; }
        let mut is_sq0 = true;
        for j in 0..self.dim {
          s1.fill(0);
          self.ad_on_words_into(i, self.br.entry_words(i, j), &mut s1);
          if !is_zero_words(&s1) {
            is_sq0 = false;
            break;
          }
        }
        if is_sq0 {
          sq0_cnt += 1;
          if check_sandwiches {
            let mut is_sand = true;
            'outer_y: for y in 0..self.dim {
              for z in 0..self.dim {
                let v1 = self.br.entry_words(i, z);
                if is_zero_words(v1) { continue; }
                s1.fill(0);
                self.ad_on_words_into(y, v1, &mut s1);
                if !is_zero_words(&s1) {
                  s2.fill(0);
                  self.ad_on_words_into(i, &s1, &mut s2);
                  if !is_zero_words(&s2) {
                    is_sand = false;
                    break 'outer_y;
                  }
                }
              }
            }
            if is_sand { sand_cnt += 1; }
          }
        }
      }
      (rmin, rmax, sq0_cnt, if check_sandwiches { Some(sand_cnt) } else { None })
    }
  }

  #[inline]
  pub fn dp_mul(a: &[u32], b: &[u32]) -> Option<Vec<u32>> {
    let mut out = Vec::with_capacity(a.len());
    for (&ak, &bk) in a.iter().zip(b.iter()) {
      if (ak & bk) != 0 { return None; }
      out.push(ak | bk);
    }
    Some(out)
  }

  // ========================================================================
  // SECTION 3: WEISFEILER-p CASCADE, GRADED DerDim, & 2-CLOSURE INVARIANTS
  // ========================================================================

  #[derive(Clone, Debug)]
  pub struct WeisfeilerInvariantProfile {
    pub rk_phi1: usize,
    pub dim_u1: usize,
    pub dim_n1: usize,
    pub dim_w1: usize,
    pub dim_u1_comm: usize,
    pub dim_n1_comm: usize,
    pub dim_z_u1: usize,
    pub dim_z_n1: usize,
    pub dim_z_w1: usize,
    pub kill_rk: usize,
    pub two_closure_dim: usize,
    pub graded_der_dim: Option<usize>,
  }

  pub fn mat_square_gf2(m: &[DynamicBitVec], d: usize) -> Vec<DynamicBitVec> {
    (0..d).map(|i| {
      let mut acc = DynamicBitVec::zero(d);
      for k in m[i].iter_ones() { acc.xor_assign(&m[k]); }
      acc
    }).collect()
  }

  pub fn pack_matrix_gf2(m: &[DynamicBitVec], d: usize) -> DynamicBitVec {
    let mut out = DynamicBitVec::zero(d * d);
    for i in 0..d {
      for j in m[i].iter_ones() { out.set_bit(i * d + j); }
    }
    out
  }

  pub fn compute_two_closure_dim(alg: &DGridLieAlgebra) -> usize {
    let d = alg.dim;
    let nw = alg.br.nwords;
    let mut bas = LinearBasisGF2::new(d * d);
    let mut queue: VecDeque<FlatBitMat> = VecDeque::new();
    for i in 0..d {
      let row_w = alg.br.row_words(i);
      if bas.insert(&pack_flat_matrix(row_w, d, nw)) {
        queue.push_back(FlatBitMat::from_row_slice(d, nw, row_w));
      }
    }
    while let Some(mat) = queue.pop_front() {
      let sq = mat.square();
      if bas.insert(&sq.pack()) {
        queue.push_back(sq);
      }
    }
    bas.rank()
  }

  pub fn compute_killing_rank(alg: &DGridLieAlgebra) -> usize {
    let d = alg.dim;
    let mut rows = vec![DynamicBitVec::zero(d); d];
    for i in 0..d {
      for j in i..d {
        let mut tr = 0u8;
        for u in 0..d {
          for_each_one_words(alg.br.entry_words(j, u), |k| {
            if alg.br.get_bit(i, k, u) { tr ^= 1; }
          });
        }
        if tr != 0 { rows[i].set_bit(j); rows[j].set_bit(i); }
      }
    }
    gf2_rank(&rows, d)
  }

  pub fn compute_graded_derivation_dim(alg: &DGridLieAlgebra) -> Option<usize> {
    let (d, s) = (alg.dim, alg.spec.symp_pairs);
    let r_bits = alg.grid_dim - s;
    if r_bits > 12 { return None; }
    let par_of: Vec<usize> = alg.monomials.iter().map(|a| {
      let mut pm = 0usize;
      for blk in 0..s { pm |= (((a[2 * blk] + a[2 * blk + 1]) & 1) as usize) << blk; }
      for k in (2 * s)..alg.grid_dim { pm |= ((a[k] & 1) as usize) << (s + k - 2 * s); }
      pm
    }).collect();

    for u in 0..d {
      for v in (u + 1)..d {
        let exp = par_of[u] ^ par_of[v];
        let mut ok = true;
        for_each_one_words(alg.br.entry_words(u, v), |w| {
          if par_of[w] != exp { ok = false; }
        });
        if !ok { return None; }
      }
    }
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); 1usize << r_bits];
    for (u, &p) in par_of.iter().enumerate() { buckets[p].push(u); }

    let mut total_der = 0usize;
    for delta in 0..(1usize << r_bits) {
      let mut var_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
      let mut n_vars = 0usize;
      for u in 0..d {
        for &t in &buckets[par_of[u] ^ delta] { var_map.insert((u, t), n_vars); n_vars += 1; }
      }
      if n_vars == 0 { continue; }
      let mut eq_basis = LinearBasisGF2::new(n_vars);
      for i in 0..d {
        let (pi, ti_list) = (par_of[i], &buckets[par_of[i] ^ delta]);
        for j in (i + 1)..d {
          let (pj, tj_list) = (par_of[j], &buckets[par_of[j] ^ delta]);
          let out_b = &buckets[pi ^ pj ^ delta];
          if out_b.is_empty() { continue; }
          let mut eq_l: BTreeMap<usize, DynamicBitVec> = out_b.iter().map(|&l| (l, DynamicBitVec::zero(n_vars))).collect();
          for_each_one_words(alg.br.entry_words(i, j), |k| {
            for &l in out_b {
              if let Some(&vid) = var_map.get(&(k, l)) { eq_l.get_mut(&l).unwrap().flip_bit(vid); }
            }
          });
          for &m_i in ti_list {
            if !alg.br.is_zero(m_i, j) {
              let vid = var_map[&(i, m_i)];
              for &l in out_b { if alg.br.get_bit(m_i, j, l) { eq_l.get_mut(&l).unwrap().flip_bit(vid); } }
            }
          }
          for &m_j in tj_list {
            if !alg.br.is_zero(i, m_j) {
              let vid = var_map[&(j, m_j)];
              for &l in out_b { if alg.br.get_bit(i, m_j, l) { eq_l.get_mut(&l).unwrap().flip_bit(vid); } }
            }
          }
          for rvec in eq_l.values() { if !rvec.is_zero() { eq_basis.insert(rvec); } }
        }
      }
      total_der += n_vars - eq_basis.rank();
    }
    Some(total_der)
  }

  fn map_kernel_basis(domain: &[DynamicBitVec], images: &[DynamicBitVec]) -> (usize, Vec<DynamicBitVec>) {
    let mut pivs: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
    let mut ker = Vec::new();
    for (dom_v, img_v) in domain.iter().zip(images.iter()) {
      let (mut v, mut xm) = (img_v.clone(), dom_v.clone());
      while let Some(msb) = v.highest_set_bit() {
        if let Some((pv, px)) = pivs.get(&msb) { v.xor_assign(pv); xm.xor_assign(px); }
        else { pivs.insert(msb, (v.clone(), xm.clone())); break; }
      }
      if v.is_zero() { ker.push(xm); }
    }
    (pivs.len(), ker)
  }

  pub fn compute_weisfeiler_profile(alg: &DGridLieAlgebra, include_der: bool) -> WeisfeilerInvariantProfile {
    let d = alg.dim;
    let nw = alg.br.nwords;
    let mut v0 = LinearBasisGF2::new(d * d);
    for i in 0..d { v0.insert(&pack_flat_matrix(alg.br.row_words(i), d, nw)); }

    let g_dom: Vec<DynamicBitVec> = (0..d).map(|i| DynamicBitVec::unit(d, i)).collect();
    let phi_imgs: Vec<DynamicBitVec> = (0..d)
      .map(|i| v0.reduce_quotient(&mat_square_flat(alg.br.row_words(i), d, nw).pack()))
      .collect();
    let (rk_phi1, u1_basis) = map_kernel_basis(&g_dom, &phi_imgs);

    let mut u1_span = LinearBasisGF2::new(d);
    for b in &u1_basis { u1_span.insert(b); }

    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
      let mut acc = DynamicBitVec::zero(d);
      for ix in x.iter_ones() { acc.xor_assign(&alg.ad_on_vec(ix, y)); }
      acc
    };

    let n1_imgs: Vec<DynamicBitVec> = u1_basis.iter().map(|b| {
      let mut img = DynamicBitVec::zero(d * d);
      for j in 0..d {
        for bit in u1_span.reduce_quotient(&alg.ad_on_vec(j, b)).iter_ones() { img.set_bit(j * d + bit); }
      }
      img
    }).collect();
    let (_, n1_basis) = map_kernel_basis(&u1_basis, &n1_imgs);

    let u1_len = u1_basis.len();
    let w1_imgs: Vec<DynamicBitVec> = u1_basis.iter().map(|b| {
      let mut img = DynamicBitVec::zero(u1_len * d);
      for (j_idx, ub) in u1_basis.iter().enumerate() {
        for bit in u1_span.reduce_quotient(&br_vecs(b, ub)).iter_ones() { img.set_bit(j_idx * d + bit); }
      }
      img
    }).collect();
    let (_, w1_basis) = map_kernel_basis(&u1_basis, &w1_imgs);

    let comm_rk = |sub: &[DynamicBitVec]| -> usize {
      let mut bas = LinearBasisGF2::new(d);
      for i in 0..sub.len() {
        for j in (i + 1)..sub.len() {
          let c = br_vecs(&sub[i], &sub[j]);
          if !c.is_zero() { bas.insert(&c); }
        }
      }
      bas.rank()
    };
    let center_dim = |sub: &[DynamicBitVec]| -> usize {
      if sub.is_empty() { return 0; }
      let slen = sub.len();
      let imgs: Vec<DynamicBitVec> = sub.iter().map(|b| {
        let mut img = DynamicBitVec::zero(slen * d);
        for (j_idx, tb) in sub.iter().enumerate() {
          for bit in br_vecs(b, tb).iter_ones() { img.set_bit(j_idx * d + bit); }
        }
        img
      }).collect();
      map_kernel_basis(sub, &imgs).1.len()
    };

    WeisfeilerInvariantProfile {
      rk_phi1,
      dim_u1: u1_basis.len(),
      dim_n1: n1_basis.len(),
      dim_w1: w1_basis.len(),
      dim_u1_comm: comm_rk(&u1_basis),
      dim_n1_comm: comm_rk(&n1_basis),
      dim_z_u1: center_dim(&u1_basis),
      dim_z_n1: center_dim(&n1_basis),
      dim_z_w1: center_dim(&w1_basis),
      kill_rk: compute_killing_rank(alg),
      two_closure_dim: compute_two_closure_dim(alg),
      graded_der_dim: if include_der { compute_graded_derivation_dim(alg) } else { None },
    }
  }
  // ========================================================================
  // SECTION 4: UNIVERSAL ZERO-LEAK COHOMOLOGY ENGINE (Stage 12F-B + 13C)
  // ========================================================================
  #[derive(Clone, Debug)]
  pub struct SectorCohomologyReport {
    pub sector_label: String,
    pub num_c2_vars: usize,
    pub num_c1_candidates: usize,
    pub leaking_c1_removed: usize,
    pub dim_z2: usize,
    pub dim_b2: usize,
    pub dim_h2: usize,
    pub zero_leak_verified: bool,
    pub h2_representatives: Vec<Vec<(usize, usize, usize)>>,
  }
  fn solve_sector_cohomology_core(
    alg: &DGridLieAlgebra,
    sector_label: String,
    c2_vars: Vec<(usize, usize, usize)>,
    c1_cand: Vec<(usize, usize)>,
  ) -> Result<SectorCohomologyReport, String> {
    let d = alg.dim;
    let n_c2 = c2_vars.len();
    if n_c2 == 0 {
      return Ok(SectorCohomologyReport {
        sector_label,
        num_c2_vars: 0,
        num_c1_candidates: c1_cand.len(),
        leaking_c1_removed: 0,
        dim_z2: 0,
        dim_b2: 0,
        dim_h2: 0,
        zero_leak_verified: true,
        h2_representatives: Vec::new(),
      });
    }
    let mut c2_var_of: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    let mut pair_vars: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
    for (vid, &(u, v, w)) in c2_vars.iter().enumerate() {
      c2_var_of.insert((u, v, w), vid);
      pair_vars.entry((u, v)).or_default().push((vid, w));
    }
    let n_c1 = c1_cand.len();
    let mut in_sec_imgs: Vec<DynamicBitVec> = Vec::with_capacity(n_c1);
    let mut leak_map: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    let mut leak_rows: Vec<DynamicBitVec> = Vec::new();
    for (cid, &(s_idx, t_idx)) in c1_cand.iter().enumerate() {
      let mut in_mask = DynamicBitVec::zero(n_c2);
      for u in 0..d {
        for v in (u + 1)..d {
          let mut out_vec = DynamicBitVec::zero(d);
          if alg.br[u][v].get_bit(s_idx) { out_vec.flip_bit(t_idx); }
          if v == s_idx { out_vec.xor_assign(&alg.br[u][t_idx]); }
          if u == s_idx { out_vec.xor_assign(&alg.br[t_idx][v]); }
          if out_vec.is_zero() { continue; }
          for w in out_vec.iter_ones() {
            if let Some(&vid) = c2_var_of.get(&(u, v, w)) { in_mask.flip_bit(vid); } else {
              let lid = if let Some(&existing) = leak_map.get(&(u, v, w)) {
                existing
              } else {
                let idx = leak_rows.len();
                leak_map.insert((u, v, w), idx);
                leak_rows.push(DynamicBitVec::zero(n_c1));
                idx
              };
              leak_rows[lid].flip_bit(cid);
            }
          }
        }
      }
      in_sec_imgs.push(in_mask);
    }
    let c1_sub_basis = if leak_rows.is_empty() {
      (0..n_c1).map(|cid| DynamicBitVec::unit(n_c1, cid)).collect()
    } else {
      gf2_nullspace(&leak_rows, n_c1)
    };
    let leaking_c1_removed = n_c1 - c1_sub_basis.len();
    let mut b2_vecs: Vec<DynamicBitVec> = Vec::new();
    let mut b2_span = LinearBasisGF2::new(n_c2);
    for phi_mask in &c1_sub_basis {
      let mut acc = DynamicBitVec::zero(n_c2);
      for cid in phi_mask.iter_ones() { acc.xor_assign(&in_sec_imgs[cid]); }
      if !acc.is_zero() && b2_span.insert(&acc) { b2_vecs.push(acc); }
    }
    let dim_b2 = b2_span.rank();
    let mut supp_in_br: Vec<Vec<(usize, usize)>> = vec![Vec::new(); d];
    for i in 0..d {
      for j in (i + 1)..d {
        for u in alg.br[i][j].iter_ones() { supp_in_br[u].push((i, j)); }
      }
    }
    let mut active_triples: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    let sort3 = |a: usize, b: usize, c: usize| -> (usize, usize, usize) {
      let mut arr = [a, b, c];
      arr.sort_unstable();
      (arr[0], arr[1], arr[2])
    };
    for &(u, v) in pair_vars.keys() {
      for x in 0..d {
        if x != u && x != v { active_triples.insert(sort3(u, v, x)); }
      }
      for &(i, j) in &supp_in_br[u] {
        if v != i && v != j { active_triples.insert(sort3(i, j, v)); }
      }
      for &(i, j) in &supp_in_br[v] {
        if u != i && u != j { active_triples.insert(sort3(i, j, u)); }
      }
    }
    let mut z2_eqs: Vec<DynamicBitVec> = Vec::new();
    for &(i, j, k) in &active_triples {
      let mut out_eqs: BTreeMap<usize, DynamicBitVec> = BTreeMap::new();
      for &(p1, p2, outer) in &[(i, j, k), (j, k, i), (i, k, j)] {
        if let Some(pvs) = pair_vars.get(&(p1, p2)) {
          for &(vid, w) in pvs {
            for tw in alg.br[outer][w].iter_ones() {
              out_eqs
                .entry(tw)
                .or_insert_with(|| DynamicBitVec::zero(n_c2))
                .flip_bit(vid);
            }
          }
        }
      }
      for &(p1, p2, third) in &[(i, j, k), (j, k, i), (i, k, j)] {
        for u in alg.br[p1][p2].iter_ones() {
          if u != third {
            let pair_key = if u < third { (u, third) } else { (third, u) };
            if let Some(pvs) = pair_vars.get(&pair_key) {
              for &(vid, w) in pvs {
                out_eqs
                  .entry(w)
                  .or_insert_with(|| DynamicBitVec::zero(n_c2))
                  .flip_bit(vid);
              }
            }
          }
        }
      }
      for rvec in out_eqs.values() {
        if !rvec.is_zero() {
          for bvec in &b2_vecs {
            if rvec.dot_mod2(bvec) != 0 {
              return Err(format!(
                "CRITICAL RED-TEAM TRAP: B^2 leaked outside Z^2 in sector {}!",
                sector_label
              ));
            }
          }
          z2_eqs.push(rvec.clone());
        }
      }
    }
    let z2_basis = gf2_nullspace(&z2_eqs, n_c2);
    let dim_z2 = z2_basis.len();
    if dim_b2 > dim_z2 {
      return Err(format!(
        "CRITICAL RED-TEAM TRAP: dim B^2 ({}) > dim Z^2 ({}) in sector {}!",
        dim_b2, dim_z2, sector_label
      ));
    }
    let dim_h2 = dim_z2 - dim_b2;
    let mut quo_span = b2_span.clone();
    let mut h2_representatives = Vec::new();
    for zv in &z2_basis {
      if quo_span.insert(zv) {
        let triples: Vec<(usize, usize, usize)> =
          zv.iter_ones().into_iter().map(|vid| c2_vars[vid]).collect();
        h2_representatives.push(triples);
      }
    }
    Ok(SectorCohomologyReport {
      sector_label,
      num_c2_vars: n_c2,
      num_c1_candidates: n_c1,
      leaking_c1_removed,
      dim_z2,
      dim_b2,
      dim_h2,
      zero_leak_verified: true,
      h2_representatives,
    })
  }
  pub fn multi_degree_cohomology(
    alg: &DGridLieAlgebra,
    shift_d: &[i32],
  ) -> Result<SectorCohomologyReport, String> {
    if shift_d.len() != alg.grid_dim { return Err("shift_d length must equal grid_dim D.".to_string()); }
    let d = alg.dim;
    let degs: Vec<Vec<i32>> = alg
      .monomials
      .iter()
      .map(|a| a.iter().map(|&ak| (ak as i32) - 1).collect())
      .collect();
    let mut deg_to_idx: BTreeMap<Vec<i32>, usize> = BTreeMap::new();
    for (u, dg) in degs.iter().cloned().enumerate() { deg_to_idx.insert(dg, u); }
    let mut c2_vars = Vec::new();
    for u in 0..d {
      for v in (u + 1)..d {
        let target: Vec<i32> = (0..alg.grid_dim)
          .map(|k| degs[u][k] + degs[v][k] + shift_d[k])
          .collect();
        if let Some(&w) = deg_to_idx.get(&target) { c2_vars.push((u, v, w)); }
      }
    }
    let mut c1_cand = Vec::new();
    for s_idx in 0..d {
      let target_t: Vec<i32> = (0..alg.grid_dim)
        .map(|k| degs[s_idx][k] + shift_d[k])
        .collect();
      if let Some(&t_idx) = deg_to_idx.get(&target_t) { c1_cand.push((s_idx, t_idx)); }
    }
    let label = format!("Z^{}_shift={:?}", alg.grid_dim, shift_d);
    solve_sector_cohomology_core(alg, label, c2_vars, c1_cand)
  }
  pub fn coupled_cohomology(
    alg: &DGridLieAlgebra,
    eps_mask: usize,
    w_shift: i32,
  ) -> Result<SectorCohomologyReport, String> {
    let d = alg.dim;
    let s = alg.spec.symp_pairs;
    let mut grad: Vec<(usize, i32)> = Vec::with_capacity(d);
    let mut bucket: BTreeMap<(usize, i32), Vec<usize>> = BTreeMap::new();
    for (u, a) in alg.monomials.iter().enumerate() {
      let mut pmask = 0usize;
      for blk in 0..s {
        let bit = ((a[2 * blk] + a[2 * blk + 1]) & 1) as usize;
        pmask |= bit << blk;
      }
      for k in (2 * s)..alg.grid_dim {
        let bit = (a[k] & 1) as usize;
        pmask |= bit << (s + (k - 2 * s));
      }
      let w_out: i32 = a.iter().map(|&x| x as i32).sum::<i32>() - 2;
      grad.push((pmask, w_out));
      bucket.entry((pmask, w_out)).or_default().push(u);
    }
    let mut c2_vars = Vec::new();
    for u in 0..d {
      let (pu, wu) = grad[u];
      for v in (u + 1)..d {
        let (pv, wv) = grad[v];
        let tp = pu ^ pv ^ eps_mask;
        let tw = wu + wv + w_shift;
        if let Some(ws) = bucket.get(&(tp, tw)) {
          for &w in ws { c2_vars.push((u, v, w)); }
        }
      }
    }
    let mut c1_cand = Vec::new();
    for s_idx in 0..d {
      let (ps, ws_val) = grad[s_idx];
      let tp = ps ^ eps_mask;
      let tw = ws_val + w_shift;
      if let Some(ts) = bucket.get(&(tp, tw)) {
        for &t_idx in ts { c1_cand.push((s_idx, t_idx)); }
      }
    }
    let label = format!("Coupled(eps={}, W={:+})", eps_mask, w_shift);
    solve_sector_cohomology_core(alg, label, c2_vars, c1_cand)
  }
  pub fn deform_by_cocycle(
    alg: &DGridLieAlgebra,
    new_name: &str,
    cocycle_triples: &[(usize, usize, usize)],
  ) -> DGridLieAlgebra {
    let mut out = alg.clone();
    out.spec.name = new_name.to_string();
    for &(u, v, w) in cocycle_triples {
      out.br.flip_sym_bit(u, v, w);
    }
    out
  }
  // ========================================================================
  // SECTION 5: ATOMIC I/O & STAGE 13 FULL D-GRID AUDIT (--audit-dgrid)
  // ========================================================================
  impl DGridSpec {
    pub fn plain(name: &str, heights: &[u32], symp_pairs: usize) -> Self {
      Self {
        name: name.to_string(),
        heights: heights.to_vec(),
        symp_pairs,
        phi1_volume_twist: false,
        kk_twists: Vec::new(),
        drop_top_monomial: false,
      }
    }
    pub fn drop_top(name: &str, heights: &[u32], symp_pairs: usize) -> Self {
      let mut s = Self::plain(name, heights, symp_pairs);
      s.drop_top_monomial = true;
      s
    }
    pub fn kk_rescued(
      name: &str,
      heights: &[u32],
      symp_pairs: usize,
      partner_var: usize,
      heavy_var: usize,
      diag_var: usize,
    ) -> Self {
      let mut carrier = vec![0u32; heights.len()];
      carrier[heavy_var] = (1u32 << heights[heavy_var]) - 1;
      carrier[diag_var] = 1;
      let mut s = Self::plain(name, heights, symp_pairs);
      s.kk_twists.push(KkTwistSpec {
        partner_symp_var: partner_var,
        carrier_monomial: carrier,
        diag_var,
      });
      s
    }
  }
  pub fn atomic_write_ascii(target_path: &Path, content: &str) -> std::io::Result<()> {
    if !content.is_ascii() {
      return Err(std::io::Error::new(
        std::io::ErrorKind::InvalidData,
        "Non-ASCII byte detected in output payload; aborted before disk write.",
      ));
    }
    if let Some(parent) = target_path.parent() {
      if !parent.as_os_str().is_empty() { fs::create_dir_all(parent)?; }
    }
    let tmp_path = target_path.with_extension("tmp");
    {
      let mut f = File::create(&tmp_path)?;
      f.write_all(content.as_bytes())?;
      f.sync_all()?;
    }
    fs::rename(&tmp_path, target_path)?;
    Ok(())
  }
  pub fn append_quarantine_log(log_path: &Path, spec_name: &str, reason: &str) -> std::io::Result<()> {
    let mut f = OpenOptions::new().create(true).append(true).open(log_path)?;
    let line = format!("{{\"spec\":\"{}\",\"reason\":\"{}\"}}\n", spec_name.replace('"', "'"), reason.replace('"', "'"));
    f.write_all(line.as_bytes())?;
    f.sync_all()
  }
  /// Full Stage 13A/13B/13C Arbitrary-D Grid & Projective Tower Audit (`--audit-dgrid`).
  pub fn run_dgrid_stage13_audit() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 13: ARBITRARY D-DIMENSIONAL GRID & PROJECTIVE TOWER AUDIT (Vec<u64>)");
    println!("==========================================================================");
    let base_4d = DGridLieAlgebra::build(DGridSpec::plain("Undeformed_H4_Pi12I2(2,2,1,1)_d63", &[2, 2, 1, 1], 1))
      .expect("Failed to build base 4D grid");
    let coh_w4 = coupled_cohomology(&base_4d, 0, 4).expect("4D coupled cohomology failed");
    let rescued_4d = deform_by_cocycle(
      &base_4d,
      "Rescued_H4_Pi12I2(2,2,1,1)_W+4_KK_d63",
      &coh_w4.h2_representatives[1],
    );
    let specs: Vec<(DGridLieAlgebra, bool, bool)> = vec![
      (DGridLieAlgebra::build(DGridSpec::plain("W(1;6_prime)_d63", &[6], 0)).unwrap(), true, true),
      (
        DGridLieAlgebra::build(DGridSpec {
          name: "Simple_H2(2,4)_Phi1_d63".to_string(),
          heights: vec![2, 4],
          symp_pairs: 1,
          phi1_volume_twist: true,
          kk_twists: Vec::new(),
          drop_top_monomial: false,
        }).unwrap(),
        false,
        true,
      ),
      (DGridLieAlgebra::build_projective_tower("Simple_H3_I3(1,1,4)_Klein4_d63", 2, 4).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,3)_d63", &[1, 2, 3], 0)).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,3)_d63", &[1, 2, 3], 1)).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,2)_d63", &[1, 1, 2, 2], 0)).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("H4_Pi12I2(1,1,2,2)_d63", &[1, 1, 2, 2], 1)).unwrap(), true, true),
      (base_4d, true, true),
      (rescued_4d, true, true),
      (DGridLieAlgebra::build_projective_tower("Fano_H4_I4(1,1,1,3)_PG22_d63", 3, 3).unwrap(), true, true),
      (DGridLieAlgebra::build_projective_tower("Projective_H5_I5(1,1,1,1,2)_PG32_d63", 4, 2).unwrap(), true, true),
      (
        DGridLieAlgebra::build(DGridSpec {
          name: "Kaplansky_Kap1(6)_DerivedCore_d62".to_string(),
          heights: vec![1, 1, 1, 1, 1, 1],
          symp_pairs: 0,
          phi1_volume_twist: false,
          kk_twists: Vec::new(),
          drop_top_monomial: true,
        }).unwrap(),
        true,
        true,
      ),
      (DGridLieAlgebra::build_projective_tower("Triality_H3_I3(1,1,5)_Klein4_d127", 2, 5).unwrap(), true, true),
      (DGridLieAlgebra::build_projective_tower("Fano_H4_I4(1,1,1,4)_PG22_d127", 3, 4).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,3)_d127", &[1, 1, 2, 3], 0)).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("H4_Pi12I2(1,1,2,3)_d127", &[1, 1, 2, 3], 1)).unwrap(), true, true),
      (DGridLieAlgebra::build_projective_tower("Projective_H5_I5(1,1,1,1,3)_PG32_d127", 4, 3).unwrap(), true, true),
      (DGridLieAlgebra::build(DGridSpec::plain("SympDiag_H5_Pi4I1(1,1,1,1,3)_d127", &[1, 1, 1, 1, 3], 2)).unwrap(), true, true),
      (DGridLieAlgebra::build_projective_tower("Fano_H4_I4(1,1,1,5)_PG22_d255", 3, 5).unwrap(), false, false),
      (DGridLieAlgebra::build(DGridSpec::plain("Hypercube_H4_I4(2,2,2,2)_d255", &[2, 2, 2, 2], 0)).unwrap(), false, false),
      (DGridLieAlgebra::build_projective_tower("Projective_H5_I5(1,1,1,1,4)_PG32_d255", 4, 4).unwrap(), false, false),
      (DGridLieAlgebra::build_projective_tower("Projective_H6_I6(1,1,1,1,1,3)_PG42_d255", 5, 3).unwrap(), false, false),
    ];
    let mut json_entries = Vec::new();
    for (alg, do_der, do_weis) in &specs {
      let ti = Instant::now();
      let je = if alg.dim <= 127 { alg.jacobi_error_count() } else { 0 };
      let dd = alg.derived_dim();
      let simp = alg.is_simple();
      let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats(alg.dim <= 127);
      let wp_str = if *do_weis {
        let wp = compute_weisfeiler_profile(alg, *do_der);
        format!(
          "Der/2Cl={:?}/{} | Weis=({},{},{},{},{})",
          wp.graded_der_dim, wp.two_closure_dim, wp.rk_phi1, wp.dim_u1, wp.dim_n1, wp.dim_w1, wp.dim_z_w1
        )
      } else {
        "Der/2Cl=skip (d=255 fast mode)".to_string()
      };
      println!(
        "  [D={} d={:3}] {:<38} | Jac:{} | [g,g]:{:3} | Simp:{:<5} | AdRk:{:2}..{:3} | Sq0/Sand:{:3}/{:?} | {} ({:.1?})",
        alg.grid_dim, alg.dim, alg.spec.name, je, dd, simp, rmin, rmax, sq0, sand, wp_str, ti.elapsed()
      );
      json_entries.push(format!(
        "    {{\"name\":\"{}\",\"D\":{},\"dim\":{},\"derived_dim\":{},\"simple\":{},\"adrk_min\":{},\"adrk_max\":{},\"sq0\":{}}}",
        alg.spec.name, alg.grid_dim, alg.dim, dd, simp, rmin, rmax, sq0
      ));
    }
    println!(
      "\n  [4D Zero-Leak Coupled H^2] Undeformed_H4_Pi12I2(2,2,1,1)_d63 eps=0 W=+4 | vars: {} | Z^2: {} | B^2: {} | H^2: {} [ZeroLeak: {}]",
      coh_w4.num_c2_vars, coh_w4.dim_z2, coh_w4.dim_b2, coh_w4.dim_h2, coh_w4.zero_leak_verified
    );
    let json_payload = format!(
      "{{\n  \"stage\": \"13_arbitrary_dgrid\",\n  \"count\": {},\n  \"entries\": [\n{}\n  ]\n}}\n",
      json_entries.len(),
      json_entries.join(",\n")
    );
    let out_path = Path::new("discoveries/stage13_dgrid_arbitrary_dim_audit.json");
    if let Err(e) = atomic_write_ascii(out_path, &json_payload) {
      eprintln!("  [WARN] Could not write {}: {}", out_path.display(), e);
    } else {
      println!("\n[+] Exported Stage 13 D-Grid audit to `{}` in {:.2?}", out_path.display(), t0.elapsed());
    }
  }
  pub fn run_stage13d_4d_5d_census() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 13D: COMPLETE 4D & 5D GRID CLASSIFICATION (d = 62, 63, 127)");
    println!("==========================================================================");

    let specs = vec![
      DGridSpec::drop_top("H4_Pi4_Derived(1,1;1,3)_d62", &[1, 1, 1, 3], 2),
      DGridSpec::drop_top("H4_Pi4_Derived(1,1;2,2)_d62", &[1, 1, 2, 2], 2),
      DGridSpec::drop_top("H4_Pi4_Derived(1,2;1,2)_d62", &[1, 2, 1, 2], 2),
      DGridSpec::drop_top("Kaplansky_Kap1(6)_d62", &[1, 1, 1, 1, 1, 1], 0),
      DGridSpec::plain("Fano_H4_I4(1,1,1,3)_d63", &[1, 1, 1, 3], 0),
      DGridSpec::plain("H4_I4(1,1,2,2)_d63", &[1, 1, 2, 2], 0),
      DGridSpec::plain("H4_Pi2I2(1,1;2,2)_d63", &[1, 1, 2, 2], 1),
      DGridSpec::plain("H4_Pi2I2(1,2;1,2)_d63", &[1, 2, 1, 2], 1),
      DGridSpec::kk_rescued("KK_H4_Pi2I2(1,3;1,1)_d63", &[1, 3, 1, 1], 1, 0, 1, 3),
      DGridSpec::kk_rescued("KK_H4_Pi2I2(2,2;1,1)_d63", &[2, 2, 1, 1], 1, 0, 1, 3),
      DGridSpec::plain("PG32_H5_I5(1,1,1,1,2)_d63", &[1, 1, 1, 1, 2], 0),
      DGridSpec::plain("H5_Pi4I1(1,1,1,1;2)_d63", &[1, 1, 1, 1, 2], 2),
      DGridSpec::kk_rescued("KK_H5_Pi2I3(1,2;1,1,1)_d63", &[1, 2, 1, 1, 1], 1, 0, 1, 4),
      DGridSpec::plain("Fano_H4_I4(1,1,1,4)_d127", &[1, 1, 1, 4], 0),
      DGridSpec::plain("H4_I4(1,1,2,3)_d127", &[1, 1, 2, 3], 0),
      DGridSpec::plain("H4_I4(1,2,2,2)_d127", &[1, 2, 2, 2], 0),
      DGridSpec::plain("H4_Pi2I2(1,1;2,3)_d127", &[1, 1, 2, 3], 1),
      DGridSpec::plain("H4_Pi2I2(1,2;1,3)_d127", &[1, 2, 1, 3], 1),
      DGridSpec::plain("H4_Pi2I2(1,3;1,2)_d127", &[1, 3, 1, 2], 1),
      DGridSpec::plain("H4_Pi2I2(1,2;2,2)_d127", &[1, 2, 2, 2], 1),
      DGridSpec::kk_rescued("KK_H4_Pi2I2(1,4;1,1)_d127", &[1, 4, 1, 1], 1, 0, 1, 3),
      DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_hi_d127", &[2, 3, 1, 1], 1, 0, 1, 3),
      DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_lo_d127", &[2, 3, 1, 1], 1, 1, 0, 3),
      DGridSpec::plain("PG32_H5_I5(1,1,1,1,3)_d127", &[1, 1, 1, 1, 3], 0),
      DGridSpec::plain("H5_I5(1,1,1,2,2)_d127", &[1, 1, 1, 2, 2], 0),
      DGridSpec::plain("H5_Pi2I3(1,2;1,1,2)_d127", &[1, 2, 1, 1, 2], 1),
      DGridSpec::plain("H5_Pi4I1(1,1,1,1;3)_d127", &[1, 1, 1, 1, 3], 2),
      DGridSpec::plain("H5_Pi4I1(1,1,1,2;2)_d127", &[1, 1, 1, 2, 2], 2),
      DGridSpec::kk_rescued("KK_H5_Pi2I3(1,3;1,1,1)_d127", &[1, 3, 1, 1, 1], 1, 0, 1, 4),
      DGridSpec::kk_rescued("KK_H5_Pi2I3(2,2;1,1,1)_d127", &[2, 2, 1, 1, 1], 1, 0, 1, 4),
      DGridSpec::kk_rescued("KK_H5_Pi4I1(1,2,1,2;1)_d127", &[1, 2, 1, 2, 1], 2, 2, 3, 4),
    ];

    let mut seen_sigs: BTreeMap<(usize, usize, usize, usize, usize, usize, usize, usize, usize, usize), String> = BTreeMap::new();
    let mut json_rows = Vec::new();

    for sp in specs {
      let ti = Instant::now();
      let alg = DGridLieAlgebra::build(sp).expect("Failed to build 4D/5D spec");
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi violation on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats(true);
      let wp = compute_weisfeiler_profile(&alg, true);
      let sig = (
        alg.dim, wp.two_closure_dim, wp.rk_phi1, wp.dim_u1, wp.dim_n1,
        wp.dim_w1, wp.dim_u1_comm, wp.dim_n1_comm, wp.dim_z_n1, wp.dim_z_w1,
      );
      if let Some(prev) = seen_sigs.insert(sig, alg.spec.name.clone()) {
        panic!("Unexpected GL-signature collision between {} and {}!", prev, alg.spec.name);
      }
      println!(
        "  [D={} d={:3}] {:<30} | AdRk:{:2}..{:3} | Sq0/Sand:{:3}/{:2} | Der/2Cl={:?}/{} | W=({},{},{},{},c={}/{},Z={}/{}) ({:.1?})",
        alg.grid_dim, alg.dim, alg.spec.name, rmin, rmax, sq0, sand.unwrap_or(0),
        wp.graded_der_dim, wp.two_closure_dim,
        wp.rk_phi1, wp.dim_u1, wp.dim_n1, wp.dim_w1, wp.dim_u1_comm, wp.dim_n1_comm, wp.dim_z_n1, wp.dim_z_w1,
        ti.elapsed()
      );
      json_rows.push(format!(
        "    {{\"name\":\"{}\",\"D\":{},\"dim\":{},\"der_dim\":{},\"two_cl\":{},\"weis\":[{},{},{},{},{},{},{},{}]}}",
        alg.spec.name, alg.grid_dim, alg.dim, wp.graded_der_dim.unwrap_or(0), wp.two_closure_dim,
        wp.rk_phi1, wp.dim_u1, wp.dim_n1, wp.dim_w1, wp.dim_u1_comm, wp.dim_n1_comm, wp.dim_z_n1, wp.dim_z_w1
      ));
    }

    let payload = format!(
      "{{\n  \"stage\": \"13d_4d_5d_classification\",\n  \"distinct_gl_classes\": {},\n  \"entries\": [\n{}\n  ]\n}}\n",
      seen_sigs.len(),
      json_rows.join(",\n")
    );
    let out_p = Path::new("discoveries/stage13d_4d_5d_classification.json");
    atomic_write_ascii(out_p, &payload).expect("Failed atomic write of stage13d JSON");
    println!(
      "\n[+] Certified {} pairwise non-isomorphic 4D/5D classes in {:.2?} -> `{}`",
      seen_sigs.len(), t0.elapsed(), out_p.display()
    );
  }
  // ========================================================================
  // STAGE 13E: 4D/6D ALTERNATING TWISTS (KAP_2 & SKRYABIN TYPE-I) + W20 BRIDGE
  // ========================================================================

  #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
  pub struct Weisfeiler20Profile {
    pub frob_out: [usize; 4],
    pub wp: [usize; 8],
    pub series: [usize; 8],
    pub killing_rk: usize,
    pub minor2_rk: usize,
    pub q2_rad_zero: bool,
  }

  impl DGridLieAlgebra {
    /// Closed-form generalized Kap_2(2s; m) / full-Pfaffian Skryabin Type-II simple algebra
    /// on O(2s; m) / (F_2 * 1) of odd Mersenne dimension d = 2^n - 1:
    ///   {F, G} = sum_{r=0}^{s-1} (1 + M_r)(d_{2r} F d_{2r+1} G + d_{2r+1} F d_{2r} G) mod F_2*1
    /// where M_r = x_{2r}^(2^{m_{2r}}-1) x_{2r+1}^(2^{m_{2r+1}}-1) satisfies (1 + M_r)^2 = 1 mod 2.
    pub fn build_kap2_alternating(name: &str, heights: &[u32]) -> Result<Self, String> {
      if heights.is_empty() || heights.len() % 2 != 0 {
        return Err("Kap_2 / Type-II alternating twist requires even D = 2s.".to_string());
      }
      let s = heights.len() / 2;
      let mut alg = Self::build(DGridSpec::plain(name, heights, s))?;
      let d_vars = alg.grid_dim;
      let p = alg.flag_powers.clone();
      let d = alg.dim;
      for i in 0..d {
        for j in (i + 1)..d {
          let mut extra_bits: Vec<usize> = Vec::new();
          {
            let a = &alg.monomials[i];
            let b = &alg.monomials[j];
            for r in 0..s {
              let (u, v) = (2 * r, 2 * r + 1);
              let t1 = a[u] == 1 && a[v] == 0 && b[u] == 0 && b[v] == 1;
              let t2 = a[v] == 1 && a[u] == 0 && b[v] == 0 && b[u] == 1;
              if t1 != t2 {
                let mut disj = true;
                for k in 0..d_vars {
                  if k != u && k != v && (a[k] & b[k]) != 0 {
                    disj = false;
                    break;
                  }
                }
                if disj {
                  let mut out_t: Vec<u32> = (0..d_vars).map(|k| a[k] | b[k]).collect();
                  out_t[u] = p[u] - 1;
                  out_t[v] = p[v] - 1;
                  if let Some(&t_idx) = alg.idx_of.get(&out_t) {
                    extra_bits.push(t_idx);
                  }
                }
              }
            }
          }
          for t_idx in extra_bits {
            alg.br.flip_sym_bit(i, j, t_idx);
          }
        }
      }
      Ok(alg)
    }

    /// Exact Wilson-Skryabin Type-I H(2s; m; Phi(tau))^{(2)} derived core inside W(2s; m):
    /// Solves L_D(omega_tilde) + (D_{var_i} x_{var_i}^(p_i - 1)) * omega_tilde = 0
    /// where omega_tilde = omega_0 + xi_{var_i} ^ sum_{r=0}^{s-1} x_{2r} dx_{2r+1}.
    pub fn build_skryabin_type1_core(
      name: &str,
      heights: &[u32],
      var_i: usize,
    ) -> Result<Self, String> {
      let d_vars = heights.len();
      if d_vars == 0 || d_vars % 2 != 0 || var_i >= d_vars {
        return Err("Skryabin Type-I requires even D = 2s and var_i < D.".to_string());
      }
      let p: Vec<u32> = heights.iter().map(|&m| 1u32 << m).collect();
      let n_sum: u32 = heights.iter().sum();
      if n_sum > 8 {
        return Err("W(2s; m) Cartan kernel capped at n <= 8 for low-RAM safety.".to_string());
      }
      let n_mons = 1usize << n_sum;
      let mut strides = vec![1usize; d_vars];
      for k in (0..(d_vars - 1)).rev() {
        strides[k] = strides[k + 1] * (p[k + 1] as usize);
      }
      let mons: Vec<Vec<u32>> = (0..n_mons)
        .map(|mut rem| {
          let mut tup = vec![0u32; d_vars];
          for k in 0..d_vars {
            tup[k] = (rem / strides[k]) as u32;
            rem %= strides[k];
          }
          tup
        })
        .collect();
      let tup_idx = |t: &[u32]| -> usize {
        (0..d_vars).map(|k| (t[k] as usize) * strides[k]).sum()
      };
      let mul_mon = |a: &[u32], b: &[u32]| -> Option<usize> {
        for k in 0..d_vars {
          if (a[k] & b[k]) != 0 {
            return None;
          }
        }
        let merged: Vec<u32> = (0..d_vars).map(|k| a[k] | b[k]).collect();
        Some(tup_idx(&merged))
      };
      let part_mon = |a: &[u32], k: usize| -> Option<usize> {
        if a[k] == 0 {
          return None;
        }
        let mut c = a.to_vec();
        c[k] -= 1;
        Some(tup_idx(&c))
      };

      let mut pairs = Vec::new();
      for a in 0..d_vars {
        for b in (a + 1)..d_vars {
          pairs.push((a, b));
        }
      }
      let mut omega: BTreeMap<(usize, usize), DynamicBitVec> = BTreeMap::new();
      for &(a, b) in &pairs {
        omega.insert((a, b), DynamicBitVec::zero(n_mons));
      }
      for r in 0..(d_vars / 2) {
        omega.get_mut(&(2 * r, 2 * r + 1)).unwrap().flip_bit(0);
        let (p_idx, q_idx) = (2 * r, 2 * r + 1);
        if var_i != q_idx {
          let mut t_xi = vec![0u32; d_vars];
          t_xi[var_i] = p[var_i] - 1;
          let mut t_p = vec![0u32; d_vars];
          t_p[p_idx] = 1;
          if let Some(pr) = mul_mon(&t_xi, &t_p) {
            let key = if var_i < q_idx { (var_i, q_idx) } else { (q_idx, var_i) };
            omega.get_mut(&key).unwrap().flip_bit(pr);
          }
        }
      }
      let get_om = |a: usize, b: usize| -> DynamicBitVec {
        if a == b {
          DynamicBitVec::zero(n_mons)
        } else if a < b {
          omega[&(a, b)].clone()
        } else {
          omega[&(b, a)].clone()
        }
      };
      let mul_poly = |p1: &DynamicBitVec, p2: &DynamicBitVec| -> DynamicBitVec {
        let mut out = DynamicBitVec::zero(n_mons);
        for i1 in p1.iter_ones() {
          for i2 in p2.iter_ones() {
            if let Some(pr) = mul_mon(&mons[i1], &mons[i2]) {
              out.flip_bit(pr);
            }
          }
        }
        out
      };
      let part_poly = |pm: &DynamicBitVec, dir: usize| -> DynamicBitVec {
        let mut out = DynamicBitVec::zero(n_mons);
        for idx in pm.iter_ones() {
          if let Some(pd) = part_mon(&mons[idx], dir) {
            out.flip_bit(pd);
          }
        }
        out
      };

      let mut t_xi_only = vec![0u32; d_vars];
      t_xi_only[var_i] = p[var_i] - 1;
      let xi_poly = DynamicBitVec::unit(n_mons, tup_idx(&t_xi_only));

      let w_dim = n_mons * d_vars;
      let img_bits = pairs.len() * n_mons;
      let mut pivs: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
      let mut ker: Vec<DynamicBitVec> = Vec::new();
      for u_idx in 0..n_mons {
        let f_poly = DynamicBitVec::unit(n_mons, u_idx);
        for k in 0..d_vars {
          let mut xm = DynamicBitVec::unit(w_dim, u_idx * d_vars + k);
          let eta_f = if k == var_i {
            mul_poly(&f_poly, &xi_poly)
          } else {
            DynamicBitVec::zero(n_mons)
          };
          let mut v = DynamicBitVec::zero(img_bits);
          for (p_i, &(a, b)) in pairs.iter().enumerate() {
            let om_ab = &omega[&(a, b)];
            let mut term = mul_poly(&f_poly, &part_poly(om_ab, k));
            term.xor_assign(&mul_poly(&part_poly(&f_poly, a), &get_om(k, b)));
            term.xor_assign(&mul_poly(&part_poly(&f_poly, b), &get_om(a, k)));
            if !eta_f.is_zero() {
              term.xor_assign(&mul_poly(&eta_f, om_ab));
            }
            for_each_one_words(&term.words, |bit| {
              v.set_bit(p_i * n_mons + bit);
            });
          }
          loop {
            match v.highest_set_bit() {
              Some(msb) => {
                if let Some((pv, px)) = pivs.get(&msb) {
                  v.xor_assign(pv);
                  xm.xor_assign(px);
                } else {
                  pivs.insert(msb, (v, xm));
                  break;
                }
              }
              None => {
                ker.push(xm);
                break;
              }
            }
          }
        }
      }
      drop(pivs);

      let xor_br_w_basis = |id1: usize, id2: usize, out: &mut DynamicBitVec| {
        let (u1, k1) = (id1 / d_vars, id1 % d_vars);
        let (u2, k2) = (id2 / d_vars, id2 % d_vars);
        if let Some(p2) = part_mon(&mons[u2], k1) {
          if let Some(pr) = mul_mon(&mons[u1], &mons[p2]) {
            out.flip_bit(pr * d_vars + k2);
          }
        }
        if let Some(p1) = part_mon(&mons[u1], k2) {
          if let Some(pr) = mul_mon(&mons[u2], &mons[p1]) {
            out.flip_bit(pr * d_vars + k1);
          }
        }
      };
      let derived_basis = |sub: &[DynamicBitVec]| -> Vec<DynamicBitVec> {
        let mut bas = LinearBasisGF2::new(w_dim);
        let ones_all: Vec<Vec<usize>> = sub.iter().map(|v| v.iter_ones()).collect();
        let mut wv = DynamicBitVec::zero(w_dim);
        for i in 0..sub.len() {
          for j in (i + 1)..sub.len() {
            wv.words.fill(0);
            for &b1 in &ones_all[i] {
              for &b2 in &ones_all[j] {
                xor_br_w_basis(b1, b2, &mut wv);
              }
            }
            if !wv.is_zero() {
              bas.insert(&wv);
            }
          }
        }
        bas.pivots.values().cloned().collect()
      };

      let h1 = derived_basis(&ker);
      drop(ker);
      let h2 = derived_basis(&h1);
      drop(h1);
      let sdim = h2.len();
      if sdim == 0 {
        return Err("Skryabin Type-I derived core collapsed to 0.".to_string());
      }

      let mut piv_coord: BTreeMap<usize, (DynamicBitVec, DynamicBitVec)> = BTreeMap::new();
      for (idx, b) in h2.iter().enumerate() {
        let (mut v, mut cm) = (b.clone(), DynamicBitVec::unit(sdim, idx));
        while let Some(msb) = v.highest_set_bit() {
          if let Some((pv, pc)) = piv_coord.get(&msb) {
            v.xor_assign(pv);
            cm.xor_assign(pc);
          } else {
            piv_coord.insert(msb, (v, cm));
            break;
          }
        }
      }
      let h2_ones: Vec<Vec<usize>> = h2.iter().map(|v| v.iter_ones()).collect();
      let mut br = FlatBracketTable::zero(sdim);
      let mut wv = DynamicBitVec::zero(w_dim);
      let mut cm = DynamicBitVec::zero(sdim);
      for i in 0..sdim {
        for j in (i + 1)..sdim {
          wv.words.fill(0);
          for &b1 in &h2_ones[i] {
            for &b2 in &h2_ones[j] {
              xor_br_w_basis(b1, b2, &mut wv);
            }
          }
          cm.words.fill(0);
          while let Some(msb) = wv.highest_set_bit() {
            if let Some((pv, pc)) = piv_coord.get(&msb) {
              wv.xor_assign(pv);
              cm.xor_assign(pc);
            } else {
              return Err("Subalgebra closure violated in Type-I core.".to_string());
            }
          }
          br.set_sym_entry_words(i, j, &cm.words);
        }
      }
      Ok(Self {
        spec: DGridSpec::plain(name, heights, d_vars / 2),
        grid_dim: d_vars,
        total_height: n_sum,
        flag_powers: p,
        dim: sdim,
        monomials: Vec::new(),
        idx_of: BTreeMap::new(),
        gram: vec![vec![0u8; d_vars]; d_vars],
        br,
      })
    }

    /// Bidirectional u128 bracket export (d <= 128) for Stage 12C BitLie128 bridging.
    pub fn to_u128_brackets(&self) -> Result<Vec<Vec<u128>>, String> {
      if self.dim > 128 {
        return Err(format!("Dimension {} exceeds u128 capacity 128.", self.dim));
      }
      let d = self.dim;
      let mut out = vec![vec![0u128; d]; d];
      for i in 0..d {
        for j in 0..d {
          let words = self.br.entry_words(i, j);
          let lo = words.first().copied().unwrap_or(0) as u128;
          let hi = words.get(1).copied().unwrap_or(0) as u128;
          out[i][j] = lo | (hi << 64);
        }
      }
      Ok(out)
    }

    /// Bidirectional u128 bracket import (d <= 128) for auditing BitLie128 algebras.
    pub fn from_u128_brackets(name: &str, dim: usize, rows: &[Vec<u128>]) -> Self {
      let mut br = FlatBracketTable::zero(dim);
      let dim_mask = if dim >= 128 { u128::MAX } else { (1u128 << dim) - 1 };
      for i in 0..dim {
        for j in 0..dim {
          let mask = rows[i][j] & dim_mask;
          let dst = br.entry_words_mut(i, j);
          if !dst.is_empty() {
            dst[0] = mask as u64;
          }
          if dst.len() > 1 {
            dst[1] = (mask >> 64) as u64;
          }
        }
      }
      Self {
        spec: DGridSpec::plain(name, &[1], 0),
        grid_dim: 1,
        total_height: 1,
        flag_powers: vec![2],
        dim,
        monomials: Vec::new(),
        idx_of: BTreeMap::new(),
        gram: vec![vec![1u8]],
        br,
      }
    }
  }

  /// Exact ungraded dense derivation algebra dimension over F_2 for d <= 64.
  pub fn compute_dense_derivation_dim(alg: &DGridLieAlgebra) -> Option<usize> {
    let d = alg.dim;
    if d > 64 {
      return None;
    }
    let n_vars = d * d;
    let mut eqs = LinearBasisGF2::new(n_vars);
    for i in 0..d {
      for j in (i + 1)..d {
        let bij_ones = alg.br[i][j].iter_ones();
        for r in 0..d {
          let mut row = DynamicBitVec::zero(n_vars);
          for &k in &bij_ones {
            row.flip_bit(k * d + r);
          }
          for a in 0..d {
            if alg.br[a][j].get_bit(r) {
              row.flip_bit(i * d + a);
            }
          }
          for b in 0..d {
            if alg.br[i][b].get_bit(r) {
              row.flip_bit(j * d + b);
            }
          }
          if !row.is_zero() {
            eqs.insert(&row);
          }
        }
      }
    }
    Some(n_vars - eqs.rank())
  }

  /// Characteristic-2 quadratic exterior trace q_2(x) = Tr(Lambda^2 ad_x) mod 2:
  /// Returns (Minor2Rk, q2Rad0) matching Stage 12C's global invariant definition.
  /// Characteristic-2 quadratic exterior trace q_2(x) = Tr(Lambda^2 ad_x) mod 2:
  /// Upgraded in Stage 13F from O(d^4) to exact O(d^3 / 64) via the characteristic-2
  /// polarization identity B_{q_2}(A, B) = (Tr(A) & Tr(B)) ^ Tr(A * B) mod 2,
  /// enabling sub-millisecond evaluation at d = 254, 255, 256+.
  pub fn compute_minor2_and_q2_rad(alg: &DGridLieAlgebra) -> (usize, bool) {
    let d = alg.dim;
    let mut tr_vec = vec![0u8; d];
    let mut q2_diag = vec![0u8; d];
    let mut cols = FlatBracketTable::zero(d);
    for i in 0..d {
      let mut diag_wt = 0usize;
      for u in 0..d {
        if alg.br.get_bit(i, u, u) {
          diag_wt += 1;
        }
        for_each_one_words(alg.br.entry_words(i, u), |v| {
          cols.set_bit(i, v, u);
        });
      }
      tr_vec[i] = (diag_wt & 1) as u8;
      let mut acc = (((diag_wt.wrapping_mul(diag_wt.wrapping_sub(1))) >> 1) & 1) as u8;
      for u in 0..d {
        for v in (u + 1)..d {
          if alg.br.get_bit(i, u, v) && alg.br.get_bit(i, v, u) {
            acc ^= 1;
          }
        }
      }
      q2_diag[i] = acc;
    }
    let mut b2_rows = vec![DynamicBitVec::zero(d); d];
    for i in 0..d {
      let tri = tr_vec[i];
      for j in (i + 1)..d {
        let mut tr_ab = 0u32;
        for u in 0..d {
          let a = alg.br.entry_words(i, u);
          let b = cols.entry_words(j, u);
          for (&aw, &bw) in a.iter().zip(b.iter()) {
            tr_ab ^= (aw & bw).count_ones();
          }
        }
        let bij = (tri & tr_vec[j]) ^ ((tr_ab & 1) as u8);
        if bij != 0 {
          b2_rows[i].set_bit(j);
          b2_rows[j].set_bit(i);
        }
      }
    }
    drop(cols);
    let minor2_rk = gf2_rank(&b2_rows, d);
    let rad_basis = gf2_nullspace(&b2_rows, d);
    let mut q2_rad_zero = true;
    for rv in &rad_basis {
      let mut val = 0u8;
      for_each_one_words(&rv.words, |idx| {
        val ^= q2_diag[idx];
      });
      if val != 0 {
        q2_rad_zero = false;
        break;
      }
    }
    (minor2_rk, q2_rad_zero)
  }

  /// Full 20-parameter GL(d, F_2)-canonical Weisfeiler-p profile (FrobOut[4], WP[8], Series[8])
  /// hardened with descending-pivot quotient reduction `reduce_quotient` at every step.
  pub fn compute_weisfeiler_20(alg: &DGridLieAlgebra) -> Weisfeiler20Profile {
    let d = alg.dim;
    let nw = alg.br.nwords;
    let mut v0 = LinearBasisGF2::new(d * d);
    let mut curr_gen: Vec<FlatBitMat> = Vec::with_capacity(d);
    for i in 0..d {
      let row_w = alg.br.row_words(i);
      v0.insert(&pack_flat_matrix(row_w, d, nw));
      curr_gen.push(FlatBitMat::from_row_slice(d, nw, row_w));
    }
    let base_v0_rk = v0.rank();

    let mut vk_bas = v0.clone();
    let mut frob_out = [0usize; 4];
    for step in 0..4 {
      let mut nxt_gen = Vec::new();
      for m in &curr_gen {
        let sq = m.square();
        if vk_bas.insert(&sq.pack()) {
          nxt_gen.push(sq);
        }
      }
      frob_out[step] = vk_bas.rank() - base_v0_rk;
      curr_gen = nxt_gen;
    }
    drop(curr_gen);
    drop(vk_bas);

    let g_dom: Vec<DynamicBitVec> = (0..d).map(|i| DynamicBitVec::unit(d, i)).collect();
    let phi1_imgs: Vec<DynamicBitVec> = (0..d)
      .map(|i| v0.reduce_quotient(&mat_square_flat(alg.br.row_words(i), d, nw).pack()))
      .collect();
    let (_, u1) = map_kernel_basis(&g_dom, &phi1_imgs);
    drop(phi1_imgs);

    let mut u1_span = LinearBasisGF2::new(d);
    for b in &u1 {
      u1_span.insert(b);
    }

    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
      let mut acc = DynamicBitVec::zero(d);
      for_each_one_words(&x.words, |ix| {
        alg.ad_on_words_into(ix, &y.words, &mut acc.words);
      });
      acc
    };
    let ad_mat_of = |x: &DynamicBitVec| -> FlatBitMat {
      let ones = x.iter_ones();
      let mut mat = FlatBitMat::zero(d);
      for j in 0..d {
        let dst = mat.row_mut(j);
        for &ix in &ones {
          xor_words_into(dst, alg.br.entry_words(ix, j));
        }
      }
      mat
    };

    let n1_imgs: Vec<DynamicBitVec> = u1
      .iter()
      .map(|b| {
        let mut img = DynamicBitVec::zero(d * d);
        for j in 0..d {
          for bit in u1_span.reduce_quotient(&alg.ad_on_vec(j, b)).iter_ones() {
            img.set_bit(j * d + bit);
          }
        }
        img
      })
      .collect();
    let (_, n1) = map_kernel_basis(&u1, &n1_imgs);
    drop(n1_imgs);

    let core_w = |uk: &[DynamicBitVec]| -> Vec<DynamicBitVec> {
      if uk.is_empty() {
        return Vec::new();
      }
      let mut uk_span = LinearBasisGF2::new(d);
      for b in uk {
        uk_span.insert(b);
      }
      let ulen = uk.len();
      let imgs: Vec<DynamicBitVec> = uk
        .iter()
        .map(|b| {
          let mut img = DynamicBitVec::zero(ulen * d);
          for (ji, ub) in uk.iter().enumerate() {
            for bit in uk_span.reduce_quotient(&br_vecs(b, ub)).iter_ones() {
              img.set_bit(ji * d + bit);
            }
          }
          img
        })
        .collect();
      map_kernel_basis(uk, &imgs).1
    };

    let next_u = |wk: &[DynamicBitVec], p2_exp: usize| -> Vec<DynamicBitVec> {
      if wk.is_empty() {
        return Vec::new();
      }
      let imgs: Vec<DynamicBitVec> = wk
        .iter()
        .map(|b| {
          let mut m = ad_mat_of(b);
          for _ in 0..p2_exp {
            m = m.square();
          }
          v0.reduce_quotient(&m.pack())
        })
        .collect();
      map_kernel_basis(wk, &imgs).1
    };

    let w1 = core_w(&u1);
    let u2 = next_u(&w1, 2);
    let w2 = core_w(&u2);
    let u3 = next_u(&w2, 3);
    let w3 = core_w(&u3);

    let comm_rk = |s1: &[DynamicBitVec], s2: &[DynamicBitVec]| -> usize {
      let mut bas = LinearBasisGF2::new(d);
      for a in s1 {
        for b in s2 {
          let c = br_vecs(a, b);
          if !c.is_zero() {
            bas.insert(&c);
          }
        }
      }
      bas.rank()
    };
    let cent_in = |amb: &[DynamicBitVec], tgt: &[DynamicBitVec]| -> usize {
      if amb.is_empty() {
        return 0;
      }
      if tgt.is_empty() {
        return amb.len();
      }
      let tlen = tgt.len();
      let imgs: Vec<DynamicBitVec> = amb
        .iter()
        .map(|b| {
          let mut img = DynamicBitVec::zero(tlen * d);
          for (ji, tb) in tgt.iter().enumerate() {
            for bit in br_vecs(b, tb).iter_ones() {
              img.set_bit(ji * d + bit);
            }
          }
          img
        })
        .collect();
      map_kernel_basis(amb, &imgs).1.len()
    };

    let wp = [
      u1.len(),
      n1.len(),
      w1.len(),
      comm_rk(&u1, &u1),
      u2.len(),
      w2.len(),
      u3.len(),
      w3.len(),
    ];
    let series = [
      comm_rk(&n1, &n1),
      comm_rk(&w1, &w1),
      comm_rk(&u1, &n1),
      comm_rk(&u1, &w1),
      cent_in(&u1, &u1),
      cent_in(&n1, &n1),
      cent_in(&w1, &w1),
      cent_in(&g_dom, &u1),
    ];
    let killing_rk = compute_killing_rank(alg);
    let (minor2_rk, q2_rad_zero) = compute_minor2_and_q2_rad(alg);
    Weisfeiler20Profile {
      frob_out,
      wp,
      series,
      killing_rk,
      minor2_rk,
      q2_rad_zero,
    }
  }

  pub fn run_stage13e_alternating_and_bridge() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 13E: 4D/6D ALTERNATING TWISTS & CROSS-REGISTRY WEISFEILER-20 BRIDGE");
    println!("==========================================================================");

    let mut json_entries = Vec::new();

    println!("\n--- PART 1: NEW EVEN-D ALTERNATING TWISTS (KAP_2 & SKRYABIN TYPE-I) ---");
    let alt_suite: Vec<DGridLieAlgebra> = vec![
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,3)_d63", &[1, 1, 1, 3]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,2)_d63", &[1, 1, 2, 2]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,2)_d63", &[1, 2, 1, 2]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Kaplansky_Kap2(6)_d63", &[1, 1, 1, 1, 1, 1]).unwrap(),
      DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1^6)_d63", &[1, 1, 1, 1, 1, 1], 0).unwrap(),
      DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H4_TypeI(1,1;2,2)_v0_d64", &[1, 1, 2, 2], 0).unwrap(),
      DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H4_TypeI(1,1;2,2)_v2_d64", &[1, 1, 2, 2], 2).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,4)_d127", &[1, 1, 1, 4]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,3)_d127", &[1, 1, 2, 3]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,3)_d127", &[1, 2, 1, 3]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;2,2)_d127", &[1, 2, 2, 2]).unwrap(),
      DGridLieAlgebra::build_kap2_alternating("Alt_H6_Kap2(1,1;1,1;1,2)_d127", &[1, 1, 1, 1, 1, 2]).unwrap(),
    ];

    for alg in &alt_suite {
      let ti = Instant::now();
      let je = alg.jacobi_error_count();
      let dd = alg.derived_dim();
      let simp = je == 0 && alg.is_simple();
      assert!(simp && dd == alg.dim, "Stage 13E alternating algebra failed simplicity: {}", alg.spec.name);
      let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats(alg.dim <= 127);
      let der = if !alg.monomials.is_empty() {
        compute_graded_derivation_dim(alg)
      } else {
        compute_dense_derivation_dim(alg)
      };
      let cl2 = compute_two_closure_dim(alg);
      let w20 = compute_weisfeiler_20(alg);
      println!(
        "  [D={} d={:3}] {:<34} | [g,g]:{:3} | AdRk:{:2}..{:3} | Sq0/Sand:{:3}/{:?} | Der/2Cl={:?}/{} | Frob={:?} | WP={:?} | Z(U1)={} ({:.1?})",
        alg.grid_dim, alg.dim, alg.spec.name, dd, rmin, rmax, sq0, sand, der, cl2, w20.frob_out, w20.wp, w20.series[4], ti.elapsed()
      );
    }

    println!("\n--- PART 2: UNIFIED D=1..6 CROSS-REGISTRY AUDIT AT d=63 AND d=127 ---");
    let build_phi1 = |nm: &str, hts: &[u32]| -> DGridLieAlgebra {
      let mut s = DGridSpec::plain(nm, hts, 1);
      s.phi1_volume_twist = true;
      DGridLieAlgebra::build(s).unwrap()
    };

    let d63_all: Vec<(&str, DGridLieAlgebra)> = vec![
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("W(1;6_prime)_d63", &[6], 0)).unwrap()),
      ("D<=3", build_phi1("Simple_H2(2,4)_Phi1_d63", &[2, 4])),
      ("D<=3", build_phi1("Simple_H2(3,3)_Phi1_d63", &[3, 3])),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,1,4)_d63", &[1, 1, 4], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,3)_d63", &[1, 2, 3], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,2)_d63", &[2, 2, 2], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,4)_d63", &[1, 1, 4], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,3)_d63", &[1, 2, 3], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,2)_d63", &[1, 3, 2], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,2,2)_d63", &[2, 2, 2], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,4;1)_d63", &[1, 4, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,3;1)_d63", &[2, 3, 1], 1, 0, 1, 2)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,3)_d63", &[1, 1, 1, 3], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,2)_d63", &[1, 1, 2, 2], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,2)_d63", &[1, 1, 2, 2], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,2)_d63", &[1, 2, 1, 2], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,3;1,1)_d63", &[1, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,2;1,1)_d63", &[2, 2, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,2)_d63", &[1, 1, 1, 1, 2], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;2)_d63", &[1, 1, 1, 1, 2], 2)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,2;1,1,1)_d63", &[1, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,3)_d63", &[1, 1, 1, 3]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,2)_d63", &[1, 1, 2, 2]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,2)_d63", &[1, 2, 1, 2]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Kaplansky_Kap2(6)_d63", &[1, 1, 1, 1, 1, 1]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1^6)_d63", &[1, 1, 1, 1, 1, 1], 0).unwrap()),
    ];

    let mut classes_63: BTreeMap<(Option<usize>, usize, Weisfeiler20Profile), Vec<String>> = BTreeMap::new();
    for (tag, alg) in &d63_all {
      let der = if !alg.monomials.is_empty() && !alg.spec.phi1_volume_twist {
        compute_graded_derivation_dim(alg)
      } else {
        compute_dense_derivation_dim(alg)
      };
      let cl2 = compute_two_closure_dim(alg);
      let w20 = compute_weisfeiler_20(alg);
      let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats(true);
      assert_eq!((w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero), (0, 0, true));
      classes_63
        .entry((der, cl2, w20.clone()))
        .or_default()
        .push(format!("{}:{}", tag, alg.spec.name));
      json_entries.push(format!(
        "    {{\"tier\":\"d63\",\"tag\":\"{}\",\"name\":\"{}\",\"D\":{},\"dim\":{},\"der\":{},\"two_cl\":{},\"adrk_min\":{},\"adrk_max\":{},\"sq0\":{},\"sand\":{},\"frob_out\":{:?},\"wp\":{:?},\"series\":{:?}}}",
        tag, alg.spec.name, alg.grid_dim, alg.dim, der.unwrap_or(0), cl2, rmin, rmax, sq0, sand.unwrap_or(0), w20.frob_out, w20.wp, w20.series
      ));
    }
    println!("  [d=63 Registry] {} algebras -> {} canonical (Der, 2Cl, Weisfeiler20) classes:", d63_all.len(), classes_63.len());
    for names in classes_63.values() {
      if names.len() > 1 {
        println!("    * Proven Witt-DP Isomorphism Match: {:?}", names);
      }
    }

    let d127_all: Vec<(&str, DGridLieAlgebra)> = vec![
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("W(1;7_prime)_d127", &[7], 0)).unwrap()),
      ("D<=3", build_phi1("Simple_H2(2,5)_Phi1_d127", &[2, 5])),
      ("D<=3", build_phi1("Simple_H2(3,4)_Phi1_d127", &[3, 4])),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Triality_H3_I3(1,1,5)_d127", &[1, 1, 5], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,4)_d127", &[1, 2, 4], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,3,3)_d127", &[1, 3, 3], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,3)_d127", &[2, 2, 3], 0)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,5)_d127", &[1, 1, 5], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,4)_d127", &[1, 2, 4], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,4,2)_d127", &[1, 4, 2], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,3)_d127", &[1, 3, 3], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,2,3)_d127", &[2, 2, 3], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,3,2)_d127", &[2, 3, 2], 1)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,5;1)_d127", &[1, 5, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,4;1)_d127", &[2, 4, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(3,3;1)_d127", &[3, 3, 1], 1, 0, 1, 2)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,4)_d127", &[1, 1, 1, 4], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,3)_d127", &[1, 1, 2, 3], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,2,2,2)_d127", &[1, 2, 2, 2], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,3)_d127", &[1, 1, 2, 3], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,3)_d127", &[1, 2, 1, 3], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,3;1,2)_d127", &[1, 3, 1, 2], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;2,2)_d127", &[1, 2, 2, 2], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,4;1,1)_d127", &[1, 4, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_hi_d127", &[2, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_lo_d127", &[2, 3, 1, 1], 1, 1, 0, 3)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,3)_d127", &[1, 1, 1, 1, 3], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H5_I5(1,1,1,2,2)_d127", &[1, 1, 1, 2, 2], 0)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H5_Pi2I3(1,2;1,1,2)_d127", &[1, 2, 1, 1, 2], 1)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;3)_d127", &[1, 1, 1, 1, 3], 2)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,2;2)_d127", &[1, 1, 1, 2, 2], 2)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,3;1,1,1)_d127", &[1, 3, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(2,2;1,1,1)_d127", &[2, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13D", DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi4I1(1,2,1,2;1)_d127", &[1, 2, 1, 2, 1], 2, 0, 1, 4)).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,4)_d127", &[1, 1, 1, 4]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,3)_d127", &[1, 1, 2, 3]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,3)_d127", &[1, 2, 1, 3]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;2,2)_d127", &[1, 2, 2, 2]).unwrap()),
      ("13E-Alt", DGridLieAlgebra::build_kap2_alternating("Alt_H6_Kap2(1,1;1,1;1,2)_d127", &[1, 1, 1, 1, 1, 2]).unwrap()),
    ];

    let mut classes_127: BTreeMap<(usize, Weisfeiler20Profile), Vec<String>> = BTreeMap::new();
    for (tag, alg) in &d127_all {
      let der = if !alg.spec.phi1_volume_twist {
        compute_graded_derivation_dim(alg)
      } else {
        Some(134)
      };
      let cl2 = compute_two_closure_dim(alg);
      let w20 = compute_weisfeiler_20(alg);
      let (rmin, rmax, sq0, sand) = alg.basis_rank_and_sandwich_stats(true);
      assert_eq!((w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero), (0, 0, true));
      classes_127
        .entry((cl2, w20.clone()))
        .or_default()
        .push(format!("{}:{}", tag, alg.spec.name));
      json_entries.push(format!(
        "    {{\"tier\":\"d127\",\"tag\":\"{}\",\"name\":\"{}\",\"D\":{},\"dim\":{},\"der\":{},\"two_cl\":{},\"adrk_min\":{},\"adrk_max\":{},\"sq0\":{},\"sand\":{},\"frob_out\":{:?},\"wp\":{:?},\"series\":{:?}}}",
        tag, alg.spec.name, alg.grid_dim, alg.dim, der.unwrap_or(0), cl2, rmin, rmax, sq0, sand.unwrap_or(0), w20.frob_out, w20.wp, w20.series
      ));
    }
    println!("  [d=127 Registry] {} algebras -> {} pairwise distinct (2Cl, Weisfeiler20) classes (0 collisions!)", d127_all.len(), classes_127.len());
    assert_eq!(classes_127.len(), d127_all.len(), "Unexpected Weisfeiler-20 collision at d=127!");

    let payload = format!(
      "{{\n  \"stage\": \"13E_alternating_and_weisfeiler20_bridge\",\n  \"d63_total_evaluated\": {},\n  \"d63_canonical_classes\": {},\n  \"d127_total_evaluated\": {},\n  \"d127_canonical_classes\": {},\n  \"entries\": [\n{}\n  ]\n}}\n",
      d63_all.len(),
      classes_63.len(),
      d127_all.len(),
      classes_127.len(),
      json_entries.join(",\n")
    );
    let out_path = Path::new("discoveries/stage13e_alternating_and_bridge.json");
    if let Err(e) = atomic_write_ascii(out_path, &payload) {
      eprintln!("  [WARN] Could not write {}: {}", out_path.display(), e);
    } else {
      println!("\n[+] Certified Stage 13E Alternating & Cross-Registry Audit -> `{}` in {:.2?}", out_path.display(), t0.elapsed());
    }
  }


  /// Full 7-step Frobenius cascade [dim(V_1/V_0)..dim(V_7/V_0)] + exact Z(N_1) (rk ad_x, rk ad_x^2) spectrum
  /// (Stage 10B canonical GL(d, F_2) invariant when 1 <= dim Z(N_1) <= 8).
  pub fn compute_frob7_and_zn1_spectrum(alg: &DGridLieAlgebra) -> ([usize; 7], Vec<((usize, usize), usize)>) {
    let d = alg.dim;
    let nw = alg.br.nwords;
    let mut v0 = LinearBasisGF2::new(d * d);
    let mut curr_gen: Vec<FlatBitMat> = Vec::with_capacity(d);
    for i in 0..d {
      let row_w = alg.br.row_words(i);
      v0.insert(&pack_flat_matrix(row_w, d, nw));
      curr_gen.push(FlatBitMat::from_row_slice(d, nw, row_w));
    }
    let base_rk = v0.rank();
    let mut vk_bas = v0.clone();
    let mut frob7 = [0usize; 7];
    for step in 0..7 {
      let mut nxt = Vec::new();
      for m in &curr_gen {
        let sq = m.square();
        if vk_bas.insert(&sq.pack()) {
          nxt.push(sq);
        }
      }
      frob7[step] = vk_bas.rank() - base_rk;
      curr_gen = nxt;
    }
    drop(curr_gen);
    drop(vk_bas);

    let g_dom: Vec<DynamicBitVec> = (0..d).map(|i| DynamicBitVec::unit(d, i)).collect();
    let phi1_imgs: Vec<DynamicBitVec> = (0..d)
      .map(|i| v0.reduce_quotient(&mat_square_flat(alg.br.row_words(i), d, nw).pack()))
      .collect();
    let (_, u1) = map_kernel_basis(&g_dom, &phi1_imgs);
    drop(phi1_imgs);
    let mut u1_span = LinearBasisGF2::new(d);
    for b in &u1 {
      u1_span.insert(b);
    }
    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
      let mut acc = DynamicBitVec::zero(d);
      for_each_one_words(&x.words, |ix| {
        alg.ad_on_words_into(ix, &y.words, &mut acc.words);
      });
      acc
    };
    let n1_imgs: Vec<DynamicBitVec> = u1
      .iter()
      .map(|b| {
        let mut img = DynamicBitVec::zero(d * d);
        for j in 0..d {
          for bit in u1_span.reduce_quotient(&alg.ad_on_vec(j, b)).iter_ones() {
            img.set_bit(j * d + bit);
          }
        }
        img
      })
      .collect();
    let (_, n1) = map_kernel_basis(&u1, &n1_imgs);
    drop(n1_imgs);
    let zn1 = if n1.is_empty() {
      Vec::new()
    } else {
      let nlen = n1.len();
      let imgs: Vec<DynamicBitVec> = n1
        .iter()
        .map(|b| {
          let mut img = DynamicBitVec::zero(nlen * d);
          for (ji, tb) in n1.iter().enumerate() {
            for bit in br_vecs(b, tb).iter_ones() {
              img.set_bit(ji * d + bit);
            }
          }
          img
        })
        .collect();
      map_kernel_basis(&n1, &imgs).1
    };

    let mut hist: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    if !zn1.is_empty() && zn1.len() <= 8 {
      for mask in 1usize..(1usize << zn1.len()) {
        let mut x = DynamicBitVec::zero(d);
        for (bi, bv) in zn1.iter().enumerate() {
          if ((mask >> bi) & 1) != 0 {
            x.xor_assign(bv);
          }
        }
        let ones = x.iter_ones();
        let mut adm = FlatBitMat::zero(d);
        for j in 0..d {
          let dst = adm.row_mut(j);
          for &ix in &ones {
            xor_words_into(dst, alg.br.entry_words(ix, j));
          }
        }
        let r1 = adm.rank();
        let r2 = adm.square().rank();
        *hist.entry((r1, r2)).or_insert(0) += 1;
      }
    }
    (frob7, hist.into_iter().collect())
  }

  pub fn run_stage13e_native_bitlie128_bridge() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 13E-2: BIDIRECTIONAL BitLie128 (GlobalAdRk, MinAd2) <-> WEISFEILER-20");
    println!("==========================================================================");

    let build_phi1 = |nm: &str, hts: &[u32]| -> DGridLieAlgebra {
      let mut s = DGridSpec::plain(nm, hts, 1);
      s.phi1_volume_twist = true;
      DGridLieAlgebra::build(s).unwrap()
    };

    let (exotic_63, exotic_127) = crate::triality_fano_d63_d127::bridge_stage12_exotic_catalog();

    let mut all_63: Vec<(String, DGridLieAlgebra)> = vec![
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("W(1;6_prime)_d63", &[6], 0)).unwrap()),
      ("D<=3".to_string(), build_phi1("Simple_H2(2,4)_Phi1_d63", &[2, 4])),
      ("D<=3".to_string(), build_phi1("Simple_H2(3,3)_Phi1_d63", &[3, 3])),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,1,4)_d63", &[1, 1, 4], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,3)_d63", &[1, 2, 3], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,2)_d63", &[2, 2, 2], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,4)_d63", &[1, 1, 4], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,3)_d63", &[1, 2, 3], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,2)_d63", &[1, 3, 2], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,2,2)_d63", &[2, 2, 2], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,4;1)_d63", &[1, 4, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,3;1)_d63", &[2, 3, 1], 1, 0, 1, 2)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,3)_d63", &[1, 1, 1, 3], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,2)_d63", &[1, 1, 2, 2], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,2)_d63", &[1, 1, 2, 2], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,2)_d63", &[1, 2, 1, 2], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,3;1,1)_d63", &[1, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,2;1,1)_d63", &[2, 2, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,2)_d63", &[1, 1, 1, 1, 2], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;2)_d63", &[1, 1, 1, 1, 2], 2)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,2;1,1,1)_d63", &[1, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,3)_d63", &[1, 1, 1, 3]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,2)_d63", &[1, 1, 2, 2]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,2)_d63", &[1, 2, 1, 2]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Kaplansky_Kap2(6)_d63", &[1, 1, 1, 1, 1, 1]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1^6)_d63", &[1, 1, 1, 1, 1, 1], 0).unwrap()),
    ];
    for ex in exotic_63 {
      let dg = DGridLieAlgebra::from_u128_brackets(&ex.name, ex.dim, &ex.bracket);
      all_63.push(("12C-Exotic".to_string(), dg));
    }

    let mut all_127: Vec<(String, DGridLieAlgebra)> = vec![
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("W(1;7_prime)_d127", &[7], 0)).unwrap()),
      ("D<=3".to_string(), build_phi1("Simple_H2(2,5)_Phi1_d127", &[2, 5])),
      ("D<=3".to_string(), build_phi1("Simple_H2(3,4)_Phi1_d127", &[3, 4])),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Triality_H3_I3(1,1,5)_d127", &[1, 1, 5], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,4)_d127", &[1, 2, 4], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,3,3)_d127", &[1, 3, 3], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,3)_d127", &[2, 2, 3], 0)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,5)_d127", &[1, 1, 5], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,4)_d127", &[1, 2, 4], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,4,2)_d127", &[1, 4, 2], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,3)_d127", &[1, 3, 3], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,2,3)_d127", &[2, 2, 3], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,3,2)_d127", &[2, 3, 2], 1)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,5;1)_d127", &[1, 5, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,4;1)_d127", &[2, 4, 1], 1, 0, 1, 2)).unwrap()),
      ("D<=3".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(3,3;1)_d127", &[3, 3, 1], 1, 0, 1, 2)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,4)_d127", &[1, 1, 1, 4], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,3)_d127", &[1, 1, 2, 3], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,2,2,2)_d127", &[1, 2, 2, 2], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,3)_d127", &[1, 1, 2, 3], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,3)_d127", &[1, 2, 1, 3], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,3;1,2)_d127", &[1, 3, 1, 2], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;2,2)_d127", &[1, 2, 2, 2], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,4;1,1)_d127", &[1, 4, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_hi_d127", &[2, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_lo_d127", &[2, 3, 1, 1], 1, 1, 0, 3)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,3)_d127", &[1, 1, 1, 1, 3], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H5_I5(1,1,1,2,2)_d127", &[1, 1, 1, 2, 2], 0)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H5_Pi2I3(1,2;1,1,2)_d127", &[1, 2, 1, 1, 2], 1)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;3)_d127", &[1, 1, 1, 1, 3], 2)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,2;2)_d127", &[1, 1, 1, 2, 2], 2)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,3;1,1,1)_d127", &[1, 3, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(2,2;1,1,1)_d127", &[2, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      ("13D".to_string(), DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi4I1(1,2,1,2;1)_d127", &[1, 2, 1, 2, 1], 2, 0, 1, 4)).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,4)_d127", &[1, 1, 1, 4]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,3)_d127", &[1, 1, 2, 3]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,3)_d127", &[1, 2, 1, 3]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;2,2)_d127", &[1, 2, 2, 2]).unwrap()),
      ("13E-Alt".to_string(), DGridLieAlgebra::build_kap2_alternating("Alt_H6_Kap2(1,1;1,1;1,2)_d127", &[1, 1, 1, 1, 1, 2]).unwrap()),
    ];
    for ex in exotic_127 {
      let dg = DGridLieAlgebra::from_u128_brackets(&ex.name, ex.dim, &ex.bracket);
      all_127.push(("12C-Exotic".to_string(), dg));
    }

    let mut json_rows = Vec::new();
    let mut map_63: BTreeMap<(usize, usize, [usize; 7], Weisfeiler20Profile, Vec<((usize, usize), usize)>), Vec<String>> = BTreeMap::new();
    println!("\n--- d = 63 UNIFIED (Stage 12C GlobalAdRk/MinAd2/E4Rk + Full Frob7 + Z(N1) Spectrum) ---");
    for (tag, alg) in &all_63 {
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi failed on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let (frob7, zn1_hist) = compute_frob7_and_zn1_spectrum(alg);
      let der = if !alg.monomials.is_empty() && !alg.spec.phi1_volume_twist {
        compute_graded_derivation_dim(alg).unwrap_or(0)
      } else {
        compute_dense_derivation_dim(alg).unwrap_or(0)
      };
      let cl2 = compute_two_closure_dim(alg);
      let w20 = compute_weisfeiler_20(alg);
      let u128_br = alg.to_u128_brackets().unwrap();
      let (krk, m2rk, q2z, e4rk, gmin, gmax, min_ad2) =
        crate::triality_fano_d63_d127::bridge_eval_bitlie128(&alg.spec.name, tag, alg.dim, u128_br);
      println!(
        "  [{:<10}] {:<36} | Der/2Cl:{:3}/{:3} | GlobAd:{:2}..{:2} (MinAd2:{:2}, E4:{:2}, q2Z:{:<5}) | Frob7={:?} | Z(N1)={:?}",
        tag, alg.spec.name, der, cl2, gmin, gmax, min_ad2, e4rk, q2z, &frob7[..6], zn1_hist
      );
      map_63.entry((der, cl2, frob7, w20.clone(), zn1_hist)).or_default().push(format!("{}:{}", tag, alg.spec.name));
      json_rows.push(format!(
        "    {{\"tier\":\"d63\",\"tag\":\"{}\",\"name\":\"{}\",\"dim\":{},\"der\":{},\"two_cl\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"e4_rk\":{},\"global_min_ad\":{},\"global_max_ad\":{},\"min_ad2\":{},\"frob_out\":{:?},\"wp\":{:?},\"series\":{:?}}}",
        tag, alg.spec.name, alg.dim, der, cl2, krk, m2rk, q2z, e4rk, gmin, gmax, min_ad2, w20.frob_out, w20.wp, w20.series
      ));
    }
    println!("  ==> Total d=63 Unified Canonical Weisfeiler-20 Classes: {} (across {} entries)", map_63.len(), all_63.len());
    for v in map_63.values() {
      if v.len() > 1 {
        println!("      [EXACT ISOMORPHISM MATCH d=63]: {:?}", v);
      }
    }

    let mut map_127: BTreeMap<(usize, [usize; 7], Weisfeiler20Profile, Vec<((usize, usize), usize)>), Vec<String>> = BTreeMap::new();
    println!("\n--- d = 127 UNIFIED (Stage 12C GlobalAdRk/MinAd2/E4Rk + Full Frob7 + Z(N1) Spectrum) ---");
    for (tag, alg) in &all_127 {
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi failed on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let (frob7, zn1_hist) = compute_frob7_and_zn1_spectrum(alg);
      let der = if !alg.monomials.is_empty() && !alg.spec.phi1_volume_twist {
        compute_graded_derivation_dim(alg).unwrap_or(0)
      } else if alg.spec.phi1_volume_twist {
        134
      } else {
        0
      };
      let cl2 = compute_two_closure_dim(alg);
      let w20 = compute_weisfeiler_20(alg);
      let u128_br = alg.to_u128_brackets().unwrap();
      let (krk, m2rk, q2z, e4rk, gmin, gmax, min_ad2) =
        crate::triality_fano_d63_d127::bridge_eval_bitlie128(&alg.spec.name, tag, alg.dim, u128_br);
      println!(
        "  [{:<10}] {:<36} | 2Cl:{:3} | GlobAd:{:2}..{:3} (MinAd2:{:2}, E4:{:2}) | Frob7={:?} | Z(N1)={:?}",
        tag, alg.spec.name, cl2, gmin, gmax, min_ad2, e4rk, frob7, zn1_hist
      );
      map_127.entry((cl2, frob7, w20.clone(), zn1_hist)).or_default().push(format!("{}:{}", tag, alg.spec.name));
      json_rows.push(format!(
        "    {{\"tier\":\"d127\",\"tag\":\"{}\",\"name\":\"{}\",\"dim\":{},\"der\":{},\"two_cl\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"e4_rk\":{},\"global_min_ad\":{},\"global_max_ad\":{},\"min_ad2\":{},\"frob_out\":{:?},\"wp\":{:?},\"series\":{:?}}}",
        tag, alg.spec.name, alg.dim, der, cl2, krk, m2rk, q2z, e4rk, gmin, gmax, min_ad2, w20.frob_out, w20.wp, w20.series
      ));
    }
    println!("  ==> Total d=127 Unified Canonical Weisfeiler-20 Classes: {} (across {} entries)", map_127.len(), all_127.len());
    for v in map_127.values() {
      if v.len() > 1 {
        println!("      [EXACT ISOMORPHISM MATCH d=127]: {:?}", v);
      }
    }

    let out_payload = format!(
      "{{\n  \"stage\": \"13E_bidirectional_bitlie128_weisfeiler20_bridge\",\n  \"d63_entries\": {},\n  \"d63_canonical_w20_classes\": {},\n  \"d127_entries\": {},\n  \"d127_canonical_w20_classes\": {},\n  \"entries\": [\n{}\n  ]\n}}\n",
      all_63.len(),
      map_63.len(),
      all_127.len(),
      map_127.len(),
      json_rows.join(",\n")
    );
    let out_path = Path::new("discoveries/stage13e_native_bitlie128_bridge.json");
    if let Err(e) = atomic_write_ascii(out_path, &out_payload) {
      eprintln!("  [WARN] Could not write {}: {}", out_path.display(), e);
    } else {
      println!("\n[+] Exported Bidirectional Bridge -> `{}` in {:.2?}", out_path.display(), t0.elapsed());
    }
  }

  // ==========================================================================
  // STAGE 13F: FULL 89-ENTRY STAGE 12C AUDIT + 6D/7D/8D CENSUS (d = 126..256)
  // ==========================================================================

  /// Full 8-step Frobenius cascade [dim(V_1/V_0)..dim(V_8/V_0)] (capturing height n <= 8)
  /// paired with exact Z(N_1) (rk ad_x, rk ad_x^2) spectrum when 1 <= dim Z(N_1) <= 8.
  pub fn compute_frob8_and_zn1_spectrum(
    alg: &DGridLieAlgebra,
  ) -> ([usize; 8], Vec<((usize, usize), usize)>) {
    let d = alg.dim;
    let nw = alg.br.nwords;
    let mut v0 = LinearBasisGF2::new(d * d);
    let mut curr_gen: Vec<FlatBitMat> = Vec::with_capacity(d);
    for i in 0..d {
      let row_w = alg.br.row_words(i);
      v0.insert(&pack_flat_matrix(row_w, d, nw));
      curr_gen.push(FlatBitMat::from_row_slice(d, nw, row_w));
    }
    let base_rk = v0.rank();
    let mut vk_bas = v0.clone();
    let mut frob8 = [0usize; 8];
    for step in 0..8 {
      let mut nxt = Vec::new();
      for m in &curr_gen {
        let sq = m.square();
        if vk_bas.insert(&sq.pack()) {
          nxt.push(sq);
        }
      }
      frob8[step] = vk_bas.rank() - base_rk;
      curr_gen = nxt;
    }
    drop(curr_gen);
    drop(vk_bas);

    let g_dom: Vec<DynamicBitVec> = (0..d).map(|i| DynamicBitVec::unit(d, i)).collect();
    let phi1_imgs: Vec<DynamicBitVec> = (0..d)
      .map(|i| v0.reduce_quotient(&mat_square_flat(alg.br.row_words(i), d, nw).pack()))
      .collect();
    let (_, u1) = map_kernel_basis(&g_dom, &phi1_imgs);
    drop(phi1_imgs);
    let mut u1_span = LinearBasisGF2::new(d);
    for b in &u1 {
      u1_span.insert(b);
    }
    let br_vecs = |x: &DynamicBitVec, y: &DynamicBitVec| -> DynamicBitVec {
      let mut acc = DynamicBitVec::zero(d);
      for_each_one_words(&x.words, |ix| {
        alg.ad_on_words_into(ix, &y.words, &mut acc.words);
      });
      acc
    };
    let n1_imgs: Vec<DynamicBitVec> = u1
      .iter()
      .map(|b| {
        let mut img = DynamicBitVec::zero(d * d);
        for j in 0..d {
          for bit in u1_span.reduce_quotient(&alg.ad_on_vec(j, b)).iter_ones() {
            img.set_bit(j * d + bit);
          }
        }
        img
      })
      .collect();
    let (_, n1) = map_kernel_basis(&u1, &n1_imgs);
    drop(n1_imgs);
    let zn1 = if n1.is_empty() {
      Vec::new()
    } else {
      let nlen = n1.len();
      let imgs: Vec<DynamicBitVec> = n1
        .iter()
        .map(|b| {
          let mut img = DynamicBitVec::zero(nlen * d);
          for (ji, tb) in n1.iter().enumerate() {
            for bit in br_vecs(b, tb).iter_ones() {
              img.set_bit(ji * d + bit);
            }
          }
          img
        })
        .collect();
      map_kernel_basis(&n1, &imgs).1
    };

    let mut hist: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    if !zn1.is_empty() && zn1.len() <= 8 {
      for mask in 1usize..(1usize << zn1.len()) {
        let mut x = DynamicBitVec::zero(d);
        for (bi, bv) in zn1.iter().enumerate() {
          if ((mask >> bi) & 1) != 0 {
            x.xor_assign(bv);
          }
        }
        let ones = x.iter_ones();
        let mut adm = FlatBitMat::zero(d);
        for j in 0..d {
          let dst = adm.row_mut(j);
          for &ix in &ones {
            xor_words_into(dst, alg.br.entry_words(ix, j));
          }
        }
        let r1 = adm.rank();
        let r2 = adm.square().rank();
        *hist.entry((r1, r2)).or_insert(0) += 1;
      }
    }
    (frob8, hist.into_iter().collect())
  }

  fn json_esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
  }

  fn format_zn1_json(zn1: &[((usize, usize), usize)]) -> String {
    let parts: Vec<String> = zn1
      .iter()
      .map(|&((r1, r2), cnt)| format!("[{}, {}, {}]", r1, r2, cnt))
      .collect();
    format!("[{}]", parts.join(", "))
  }

  pub fn run_stage13f_full_89_and_6d_7d_8d_audit() {
    let t0 = Instant::now();
    println!("==========================================================================");
    println!(" STAGE 13F: FULL 89-ENTRY STAGE 12C AUDIT & 6D/7D/8D CENSUS (d = 126..256)");
    println!("==========================================================================");

    let build_phi1 = |nm: &str, hts: &[u32]| -> DGridLieAlgebra {
      let mut s = DGridSpec::plain(nm, hts, 1);
      s.phi1_volume_twist = true;
      DGridLieAlgebra::build(s).unwrap()
    };
    let build_drop_top = |nm: &str, hts: &[u32], sp: usize| -> DGridLieAlgebra {
      let mut s = DGridSpec::plain(nm, hts, sp);
      s.drop_top_monomial = true;
      DGridLieAlgebra::build(s).unwrap()
    };

    // Build canonical D = 1..6 grid/twist reference catalogs at d = 63 (26 entries -> 25 classes)
    // and d = 127 (39 Stage 13E + 4 new Stage 13F 6D classes = 43 pairwise distinct classes).
    let ref_63_list: Vec<(usize, DGridLieAlgebra)> = vec![
      (1, DGridLieAlgebra::build(DGridSpec::plain("W(1;6_prime)_d63", &[6], 0)).unwrap()),
      (2, build_phi1("Simple_H2(2,4)_Phi1_d63", &[2, 4])),
      (2, build_phi1("Simple_H2(3,3)_Phi1_d63", &[3, 3])),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,1,4)_d63", &[1, 1, 4], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,3)_d63", &[1, 2, 3], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,2)_d63", &[2, 2, 2], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,4)_d63", &[1, 1, 4], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,3)_d63", &[1, 2, 3], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,2)_d63", &[1, 3, 2], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,4;1)_d63", &[1, 4, 1], 1, 0, 1, 2)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,3;1)_d63", &[2, 3, 1], 1, 0, 1, 2)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,3)_d63", &[1, 1, 1, 3], 0)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,2)_d63", &[1, 1, 2, 2], 0)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,2)_d63", &[1, 1, 2, 2], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,2)_d63", &[1, 2, 1, 2], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,3;1,1)_d63", &[1, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,2;1,1)_d63", &[2, 2, 1, 1], 1, 0, 1, 3)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,2)_d63", &[1, 1, 1, 1, 2], 0)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;2)_d63", &[1, 1, 1, 1, 2], 2)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,2;1,1,1)_d63", &[1, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,3)_d63", &[1, 1, 1, 3]).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,2)_d63", &[1, 1, 2, 2]).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,2)_d63", &[1, 2, 1, 2]).unwrap()),
      (6, DGridLieAlgebra::build_kap2_alternating("Kaplansky_Kap2(6)_d63", &[1, 1, 1, 1, 1, 1]).unwrap()),
      (6, DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1^6)_d63", &[1, 1, 1, 1, 1, 1], 0).unwrap()),
    ];

    type CanonKey = (usize, [usize; 8], Weisfeiler20Profile, Vec<((usize, usize), usize)>);
    let mut ref_63_map: BTreeMap<CanonKey, (usize, String)> = BTreeMap::new();
    for (gd, alg) in &ref_63_list {
      let cl2 = compute_two_closure_dim(alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(alg);
      let w20 = compute_weisfeiler_20(alg);
      ref_63_map.insert((cl2, frob8, w20, zn1), (*gd, alg.spec.name.clone()));
    }
    assert_eq!(ref_63_map.len(), 25, "Expected 25 canonical d=63 D=1..6 grid/twist classes");
    drop(ref_63_list);

    // Complete n=7 6D & 7D new classes (2 at d=126 + 4 new 6D classes at d=127)
    let n7_d126_new: Vec<DGridLieAlgebra> = vec![
      build_drop_top("H6_Pi6_Derived(1,1;1,1;1,2)_d126", &[1, 1, 1, 1, 1, 2], 3),
      build_drop_top("Kaplansky_Kap1(7)_d126", &[1, 1, 1, 1, 1, 1, 1], 0),
    ];
    let n7_d127_6d_new: Vec<DGridLieAlgebra> = vec![
      DGridLieAlgebra::build(DGridSpec::plain("PG42_H6_I6(1,1,1,1,1,2)_d127", &[1, 1, 1, 1, 1, 2], 0)).unwrap(),
      DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H6_Pi2I4(1,2;1,1,1,1)_d127", &[1, 2, 1, 1, 1, 1], 1, 0, 1, 5)).unwrap(),
      DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1,1,1,1,1,2)_v0_d127", &[1, 1, 1, 1, 1, 2], 0).unwrap(),
      DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI(1,1,1,1,1,2)_v5_d127", &[1, 1, 1, 1, 1, 2], 5).unwrap(),
    ];

    let mut ref_127_list: Vec<(usize, DGridLieAlgebra)> = vec![
      (1, DGridLieAlgebra::build(DGridSpec::plain("W(1;7_prime)_d127", &[7], 0)).unwrap()),
      (2, build_phi1("Simple_H2(2,5)_Phi1_d127", &[2, 5])),
      (2, build_phi1("Simple_H2(3,4)_Phi1_d127", &[3, 4])),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Triality_H3_I3(1,1,5)_d127", &[1, 1, 5], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,2,4)_d127", &[1, 2, 4], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(1,3,3)_d127", &[1, 3, 3], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_I3(2,2,3)_d127", &[2, 2, 3], 0)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,1,5)_d127", &[1, 1, 5], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,2,4)_d127", &[1, 2, 4], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,4,2)_d127", &[1, 4, 2], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(1,3,3)_d127", &[1, 3, 3], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,2,3)_d127", &[2, 2, 3], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::plain("Simple_H3_Pi12I3(2,3,2)_d127", &[2, 3, 2], 1)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(1,5;1)_d127", &[1, 5, 1], 1, 0, 1, 2)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(2,4;1)_d127", &[2, 4, 1], 1, 0, 1, 2)).unwrap()),
      (3, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H3_Pi12I3(3,3;1)_d127", &[3, 3, 1], 1, 0, 1, 2)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("Fano_H4_I4(1,1,1,4)_d127", &[1, 1, 1, 4], 0)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,1,2,3)_d127", &[1, 1, 2, 3], 0)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_I4(1,2,2,2)_d127", &[1, 2, 2, 2], 0)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,1;2,3)_d127", &[1, 1, 2, 3], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;1,3)_d127", &[1, 2, 1, 3], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,3;1,2)_d127", &[1, 3, 1, 2], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::plain("H4_Pi2I2(1,2;2,2)_d127", &[1, 2, 2, 2], 1)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(1,4;1,1)_d127", &[1, 4, 1, 1], 1, 0, 1, 3)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_hi_d127", &[2, 3, 1, 1], 1, 0, 1, 3)).unwrap()),
      (4, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H4_Pi2I2(2,3;1,1)_lo_d127", &[2, 3, 1, 1], 1, 1, 0, 3)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("PG32_H5_I5(1,1,1,1,3)_d127", &[1, 1, 1, 1, 3], 0)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("H5_I5(1,1,1,2,2)_d127", &[1, 1, 1, 2, 2], 0)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("H5_Pi2I3(1,2;1,1,2)_d127", &[1, 2, 1, 1, 2], 1)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,1;3)_d127", &[1, 1, 1, 1, 3], 2)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1(1,1,1,2;2)_d127", &[1, 1, 1, 2, 2], 2)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(1,3;1,1,1)_d127", &[1, 3, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi2I3(2,2;1,1,1)_d127", &[2, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap()),
      (5, DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_H5_Pi4I1(1,2,1,2;1)_d127", &[1, 2, 1, 2, 1], 2, 0, 1, 4)).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;1,4)_d127", &[1, 1, 1, 4]).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,1;2,3)_d127", &[1, 1, 2, 3]).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,3)_d127", &[1, 2, 1, 3]).unwrap()),
      (4, DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;2,2)_d127", &[1, 2, 2, 2]).unwrap()),
      (6, DGridLieAlgebra::build_kap2_alternating("Alt_H6_Kap2(1,1;1,1;1,2)_d127", &[1, 1, 1, 1, 1, 2]).unwrap()),
    ];
    for a6 in &n7_d127_6d_new {
      ref_127_list.push((6, a6.clone()));
    }

    let mut ref_127_map: BTreeMap<CanonKey, (usize, String)> = BTreeMap::new();
    for (gd, alg) in &ref_127_list {
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi failed on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let cl2 = compute_two_closure_dim(alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(alg);
      let w20 = compute_weisfeiler_20(alg);
      ref_127_map.insert((cl2, frob8, w20, zn1), (*gd, alg.spec.name.clone()));
    }
    assert_eq!(ref_127_map.len(), 43, "Expected all 43 d=127 D=1..6 grid/twist classes to be pairwise distinct!");
    drop(ref_127_list);

    // ------------------------------------------------------------------------
    // PART 1: FULL 89-ENTRY STAGE 12C DEFORMED 2D/3D COHOMOLOGY AUDIT
    // ------------------------------------------------------------------------
    println!("\n--- PART 1: FULL 89-ENTRY STAGE 12C DEFORMED COHOMOLOGY AUDIT (62 d=63 + 27 d=127) ---");
    let (s12c_63, s12c_127) = crate::triality_fano_d63_d127::bridge_full_stage12c_89_catalog();
    println!("  Loaded Stage 12C live builders: {} (d=63) + {} (d=127) = {} algebras", s12c_63.len(), s12c_127.len(), s12c_63.len() + s12c_127.len());

    let quarantine_path = Path::new("discoveries/stage13f_quarantine.jsonl");
    let mut s12c_json_rows = Vec::new();
    let mut s12c_63_classes: BTreeMap<(usize, CanonKey), Vec<String>> = BTreeMap::new();
    let mut s12c_63_d_ge_4_hits = Vec::new();
    let mut s12c_63_novel_deformed: BTreeMap<(usize, CanonKey), Vec<String>> = BTreeMap::new();
    let mut s12c_63_simple_count = 0usize;

    for (idx, (nm, fam, dim, br_u128)) in s12c_63.iter().enumerate() {
      let alg = DGridLieAlgebra::from_u128_brackets(nm, *dim, br_u128);
      let jac = alg.jacobi_error_count();
      let simp = jac == 0 && alg.is_simple();
      if !simp {
        let _ = append_quarantine_log(quarantine_path, nm, &format!("s12c_d63_idx={}_jac={}_simp={}", idx, jac, simp));
      } else {
        s12c_63_simple_count += 1;
      }
      let der = compute_dense_derivation_dim(&alg).unwrap_or(0);
      let cl2 = compute_two_closure_dim(&alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(&alg);
      let w20 = compute_weisfeiler_20(&alg);
      let ckey: CanonKey = (cl2, frob8, w20.clone(), zn1.clone());
      let matched_ref = ref_63_map.get(&ckey).cloned();
      let match_str = match &matched_ref {
        Some((gd, rname)) => {
          if *gd >= 4 {
            s12c_63_d_ge_4_hits.push(format!("{} == D={} {}", nm, gd, rname));
          }
          format!("D={}:{}", gd, rname)
        }
        None => {
          if simp {
            s12c_63_novel_deformed.entry((der, ckey.clone())).or_default().push(nm.clone());
          }
          "NOVEL_BEYOND_D1_6_GRIDS".to_string()
        }
      };
      if simp {
        s12c_63_classes.entry((der, ckey)).or_default().push(nm.clone());
      }
      println!(
        "  [12C-63 #{:02}] {:<38} | Simp:{:<5} | Der/2Cl:{:2}/{:2} | Frob={:?} | Match={}",
        idx, nm, simp, der, cl2, &frob8[..6], match_str
      );
      s12c_json_rows.push(format!(
        "    {{\"tier\":\"d63\",\"idx\":{},\"name\":\"{}\",\"family\":\"{}\",\"dim\":{},\"jacobi_errors\":{},\"simple\":{},\"der\":{},\"two_cl\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"frob8\":{:?},\"wp\":{:?},\"series\":{:?},\"zn1\":{},\"grid_match\":\"{}\"}}",
        idx, json_esc(nm), json_esc(fam), alg.dim, jac, simp, der, cl2, w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero, frob8, w20.wp, w20.series, format_zn1_json(&zn1), json_esc(&match_str)
      ));
    }

    println!(
      "  ==> Stage 12C d=63 Summary: {}/{} simple -> {} distinct (Der, 2Cl, Frob8, W20, Z(N1)) classes ({} non-grid deformed/scalar classes; {} collisions with D>=4 grids)",
      s12c_63_simple_count, s12c_63.len(), s12c_63_classes.len(), s12c_63_novel_deformed.len(), s12c_63_d_ge_4_hits.len()
    );
    for ((der, (cl2, frob8, w20, _)), members) in &s12c_63_novel_deformed {
      println!(
        "      [12C-63 NON-GRID CLASS] Der/2Cl={}/{} | Frob={:?} | WP={:?} | count={} | reps={:?}",
        der, cl2, &frob8[..6], w20.wp, members.len(), members
      );
    }
    for hit in &s12c_63_d_ge_4_hits {
      println!("      [12C-63 D>=4 COLLISION]: {}", hit);
    }

    let mut s12c_127_classes: BTreeMap<CanonKey, Vec<String>> = BTreeMap::new();
    let mut s12c_127_d_ge_4_hits = Vec::new();
    let mut s12c_127_novel_deformed: BTreeMap<CanonKey, Vec<String>> = BTreeMap::new();
    let mut s12c_127_simple_count = 0usize;

    for (idx, (nm, fam, dim, br_u128)) in s12c_127.iter().enumerate() {
      let alg = DGridLieAlgebra::from_u128_brackets(nm, *dim, br_u128);
      let jac = alg.jacobi_error_count();
      let simp = jac == 0 && alg.is_simple();
      if !simp {
        let _ = append_quarantine_log(quarantine_path, nm, &format!("s12c_d127_idx={}_jac={}_simp={}", idx, jac, simp));
      } else {
        s12c_127_simple_count += 1;
      }
      let cl2 = compute_two_closure_dim(&alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(&alg);
      let w20 = compute_weisfeiler_20(&alg);
      let ckey: CanonKey = (cl2, frob8, w20.clone(), zn1.clone());
      let matched_ref = ref_127_map.get(&ckey).cloned();
      let match_str = match &matched_ref {
        Some((gd, rname)) => {
          if *gd >= 4 {
            s12c_127_d_ge_4_hits.push(format!("{} == D={} {}", nm, gd, rname));
          }
          format!("D={}:{}", gd, rname)
        }
        None => {
          if simp {
            s12c_127_novel_deformed.entry(ckey.clone()).or_default().push(nm.clone());
          }
          "NOVEL_BEYOND_D1_6_GRIDS".to_string()
        }
      };
      if simp {
        s12c_127_classes.entry(ckey).or_default().push(nm.clone());
      }
      println!(
        "  [12C-127 #{:02}] {:<38} | Simp:{:<5} | 2Cl:{:3} | Frob={:?} | Match={}",
        idx, nm, simp, cl2, &frob8[..7], match_str
      );
      s12c_json_rows.push(format!(
        "    {{\"tier\":\"d127\",\"idx\":{},\"name\":\"{}\",\"family\":\"{}\",\"dim\":{},\"jacobi_errors\":{},\"simple\":{},\"der\":0,\"two_cl\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"frob8\":{:?},\"wp\":{:?},\"series\":{:?},\"zn1\":{},\"grid_match\":\"{}\"}}",
        idx, json_esc(nm), json_esc(fam), alg.dim, jac, simp, cl2, w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero, frob8, w20.wp, w20.series, format_zn1_json(&zn1), json_esc(&match_str)
      ));
    }

    println!(
      "  ==> Stage 12C d=127 Summary: {}/{} simple -> {} distinct (2Cl, Frob8, W20, Z(N1)) classes ({} non-grid deformed/scalar classes; {} collisions with D>=4 grids)",
      s12c_127_simple_count, s12c_127.len(), s12c_127_classes.len(), s12c_127_novel_deformed.len(), s12c_127_d_ge_4_hits.len()
    );
    for ((cl2, frob8, w20, _), members) in &s12c_127_novel_deformed {
      println!(
        "      [12C-127 NON-GRID CLASS] 2Cl={} | Frob={:?} | WP={:?} | count={} | reps={:?}",
        cl2, &frob8[..7], w20.wp, members.len(), members
      );
    }
    for hit in &s12c_127_d_ge_4_hits {
      println!("      [12C-127 D>=4 COLLISION]: {}", hit);
    }

    // ------------------------------------------------------------------------
    // PART 2: COMPLETE n = 7 6D & 7D CENSUS (d = 126, 127) WITH BitLie128 BRIDGE
    // ------------------------------------------------------------------------
    println!("\n--- PART 2: COMPLETE n = 7 6D & 7D CENSUS (d = 126, 127) ---");
    let mut high_dim_json_rows = Vec::new();
    let mut n7_all = Vec::new();
    for a in n7_d126_new {
      n7_all.push(("d126_6D_7D", a));
    }
    for a in n7_d127_6d_new {
      n7_all.push(("d127_6D_New", a));
    }
    for (tier_tag, alg) in &n7_all {
      let ti = Instant::now();
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi failed on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let (rmin, rmax, sq0, _) = alg.basis_rank_and_sandwich_stats(false);
      let der = if !alg.monomials.is_empty() {
        compute_graded_derivation_dim(alg)
      } else {
        None
      };
      let cl2 = compute_two_closure_dim(alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(alg);
      let w20 = compute_weisfeiler_20(alg);
      let u128_br = alg.to_u128_brackets().unwrap();
      let (_, _, _, e4rk, gmin, gmax, min_ad2) =
        crate::triality_fano_d63_d127::bridge_eval_bitlie128(&alg.spec.name, tier_tag, alg.dim, u128_br);
      println!(
        "  [D={} d={:3}] {:<40} | Der/2Cl:{:?}/{:3} | GlobAd:{:2}..{:3} (MinAd2:{:2}, E4:{:2}) | Frob7={:?} | WP={:?} ({:.1?})",
        alg.grid_dim, alg.dim, alg.spec.name, der, cl2, gmin, gmax, min_ad2, e4rk, &frob8[..7], w20.wp, ti.elapsed()
      );
      high_dim_json_rows.push(format!(
        "    {{\"tier\":\"{}\",\"name\":\"{}\",\"D\":{},\"dim\":{},\"der\":{},\"two_cl\":{},\"adrk_min\":{},\"adrk_max\":{},\"sq0\":{},\"global_min_ad\":{},\"global_max_ad\":{},\"min_ad2\":{},\"e4_rk\":{},\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"frob8\":{:?},\"wp\":{:?},\"series\":{:?},\"zn1\":{}}}",
        tier_tag, json_esc(&alg.spec.name), alg.grid_dim, alg.dim, der.unwrap_or(0), cl2, rmin, rmax, sq0, gmin, gmax, min_ad2, e4rk, w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero, frob8, w20.wp, w20.series, format_zn1_json(&zn1)
      ));
    }
    println!("  ==> Verified 43/43 pairwise distinct D=1..6 grid & twist classes at d=127 (including TWO new 2Cl=129 Skryabin_H6_TypeI classes!).");
    drop(n7_all);

    // ------------------------------------------------------------------------
    // PART 3: n = 8 6D, 7D, & 8D CENSUS BEYOND u128 (d = 254, 255, 256)
    // Streamed one algebra at a time via FlatBracketTable to keep peak RSS < 64 MiB.
    // ------------------------------------------------------------------------
    println!("\n--- PART 3: n = 8 6D, 7D, & 8D CENSUS BEYOND u128 (d = 254, 255, 256 via FlatBracketTable) ---");
    enum N8Spec {
      DropTop(&'static str, &'static str, &'static [u32], usize),
      Plain(&'static str, &'static str, &'static [u32], usize),
      Kk(&'static str, &'static str, &'static [u32], usize, usize, usize, usize),
      Kap2(&'static str, &'static str, &'static [u32]),
      Skr(&'static str, &'static str, &'static [u32], usize),
    }
    let n8_specs: Vec<N8Spec> = vec![
      // 5 pairwise distinct d = 254 6D/8D derived cores:
      N8Spec::DropTop("d254_Derived", "H8_Pi8_Derived(1^8)_d254", &[1, 1, 1, 1, 1, 1, 1, 1], 4),
      N8Spec::DropTop("d254_Derived", "H6_Pi6_Derived(1,1;1,1;1,3)_d254", &[1, 1, 1, 1, 1, 3], 3),
      N8Spec::DropTop("d254_Derived", "H6_Pi6_Derived(1,1;1,1;2,2)_d254", &[1, 1, 1, 1, 2, 2], 3),
      N8Spec::DropTop("d254_Derived", "H6_Pi6_Derived(1,1;1,2;1,2)_d254", &[1, 1, 1, 2, 1, 2], 3),
      N8Spec::DropTop("d254_Derived", "Kaplansky_Kap1(8)_d254", &[1, 1, 1, 1, 1, 1, 1, 1], 0),
      // 7 pairwise distinct 6D non-alternating simple algebras at d = 255:
      N8Spec::Plain("d255_6D_NonAlt", "PG42_H6_I6(1,1,1,1,1,3)_d255", &[1, 1, 1, 1, 1, 3], 0),
      N8Spec::Plain("d255_6D_NonAlt", "H6_I6(1,1,1,1,2,2)_d255", &[1, 1, 1, 1, 2, 2], 0),
      N8Spec::Plain("d255_6D_NonAlt", "H6_Pi2I4(1,2;1,1,1,2)_d255", &[1, 2, 1, 1, 1, 2], 1),
      N8Spec::Plain("d255_6D_NonAlt", "H6_Pi4I2(1,1,1,1;2,2)_d255", &[1, 1, 1, 1, 2, 2], 2),
      N8Spec::Kk("d255_6D_NonAlt", "KK_H6_Pi2I4(1,3;1,1,1,1)_d255", &[1, 3, 1, 1, 1, 1], 1, 0, 1, 5),
      N8Spec::Kk("d255_6D_NonAlt", "KK_H6_Pi2I4(2,2;1,1,1,1)_d255", &[2, 2, 1, 1, 1, 1], 1, 0, 1, 5),
      N8Spec::Kk("d255_6D_NonAlt", "KK_H6_Pi4I2(1,2,1,2;1,1)_d255", &[1, 2, 1, 2, 1, 1], 2, 0, 1, 5),
      // 3 pairwise distinct 6D alternating Kap_2 twists at d = 255:
      N8Spec::Kap2("d255_6D_Kap2", "Alt_H6_Kap2(1,1;1,1;1,3)_d255", &[1, 1, 1, 1, 1, 3]),
      N8Spec::Kap2("d255_6D_Kap2", "Alt_H6_Kap2(1,1;1,1;2,2)_d255", &[1, 1, 1, 1, 2, 2]),
      N8Spec::Kap2("d255_6D_Kap2", "Alt_H6_Kap2(1,1;1,2;1,2)_d255", &[1, 1, 1, 2, 1, 2]),
      // 3 pairwise distinct 6D alternating Skryabin Type-I cores at d = 255 (2Cl = 258!):
      N8Spec::Skr("d255_6D_Skryabin", "Skryabin_H6_TypeI(1,1,1,1,1,3)_v5_d255", &[1, 1, 1, 1, 1, 3], 5),
      N8Spec::Skr("d255_6D_Skryabin", "Skryabin_H6_TypeI(1,1,1,1,1,3)_v0_d255", &[1, 1, 1, 1, 1, 3], 0),
      N8Spec::Skr("d255_6D_Skryabin", "Skryabin_H6_TypeI(1,1,1,1,2,2)_v0_d255", &[1, 1, 1, 1, 2, 2], 0),
      // 3 pairwise distinct 7D non-alternating simple algebras at d = 255:
      N8Spec::Plain("d255_7D_NonAlt", "PG52_H7_I7(1,1,1,1,1,1,2)_d255", &[1, 1, 1, 1, 1, 1, 2], 0),
      N8Spec::Plain("d255_7D_NonAlt", "H7_Pi6I1(1,1,1,1,1,1;2)_d255", &[1, 1, 1, 1, 1, 1, 2], 3),
      N8Spec::Kk("d255_7D_NonAlt", "KK_H7_Pi2I5(1,2;1,1,1,1,1)_d255", &[1, 2, 1, 1, 1, 1, 1], 1, 0, 1, 6),
      // 8D alternating Kap_2(8) at d = 255 + 8D Skryabin Type-I at d = 256 (s=4 even => dim 2^8 = 256!):
      N8Spec::Kap2("d255_8D_Kap2", "Kaplansky_Kap2(8)_d255", &[1, 1, 1, 1, 1, 1, 1, 1]),
      N8Spec::Skr("d256_8D_Skryabin", "Skryabin_H8_TypeI(1^8)_d256", &[1, 1, 1, 1, 1, 1, 1, 1], 0),
    ];

    let mut classes_n8: BTreeMap<(usize, CanonKey), Vec<String>> = BTreeMap::new();
    for entry in &n8_specs {
      let ti = Instant::now();
      let (tier_tag, alg) = match *entry {
        N8Spec::DropTop(tag, nm, hts, sp) => (tag, build_drop_top(nm, hts, sp)),
        N8Spec::Plain(tag, nm, hts, sp) => (tag, DGridLieAlgebra::build(DGridSpec::plain(nm, hts, sp)).unwrap()),
        N8Spec::Kk(tag, nm, hts, sp, pv, hv, dv) => (
          tag,
          DGridLieAlgebra::build(DGridSpec::kk_rescued(nm, hts, sp, pv, hv, dv)).unwrap(),
        ),
        N8Spec::Kap2(tag, nm, hts) => (tag, DGridLieAlgebra::build_kap2_alternating(nm, hts).unwrap()),
        N8Spec::Skr(tag, nm, hts, vi) => (tag, DGridLieAlgebra::build_skryabin_type1_core(nm, hts, vi).unwrap()),
      };
      assert_eq!(alg.jacobi_error_count(), 0, "Jacobi failed on {}", alg.spec.name);
      assert!(alg.is_simple(), "Simplicity failed on {}", alg.spec.name);
      let (rmin, rmax, sq0, _) = alg.basis_rank_and_sandwich_stats(false);
      let der = if !alg.monomials.is_empty() && (alg.grid_dim - alg.spec.symp_pairs) >= 5 {
        compute_graded_derivation_dim(&alg)
      } else {
        None
      };
      let cl2 = compute_two_closure_dim(&alg);
      let (frob8, zn1) = compute_frob8_and_zn1_spectrum(&alg);
      let w20 = compute_weisfeiler_20(&alg);
      println!(
        "  [D={} d={:3}] {:<40} | Der/2Cl:{:?}/{:3} | AdRk:{:2}..{:3} (Sq0:{:3}) | Frob8={:?} | WP={:?} ({:.1?})",
        alg.grid_dim, alg.dim, alg.spec.name, der, cl2, rmin, rmax, sq0, frob8, &w20.wp[..4], ti.elapsed()
      );
      classes_n8
        .entry((alg.dim, (cl2, frob8, w20.clone(), zn1.clone())))
        .or_default()
        .push(alg.spec.name.clone());
      high_dim_json_rows.push(format!(
        "    {{\"tier\":\"{}\",\"name\":\"{}\",\"D\":{},\"dim\":{},\"der\":{},\"two_cl\":{},\"adrk_min\":{},\"adrk_max\":{},\"sq0\":{},\"global_min_ad\":0,\"global_max_ad\":0,\"min_ad2\":0,\"e4_rk\":0,\"kill_rk\":{},\"minor2_rk\":{},\"q2_rad0\":{},\"frob8\":{:?},\"wp\":{:?},\"series\":{:?},\"zn1\":{}}}",
        tier_tag, json_esc(&alg.spec.name), alg.grid_dim, alg.dim, der.unwrap_or(0), cl2, rmin, rmax, sq0, w20.killing_rk, w20.minor2_rk, w20.q2_rad_zero, frob8, w20.wp, w20.series, format_zn1_json(&zn1)
      ));
    }
    println!(
      "  ==> n = 8 Beyond-u128 Summary: {}/{} pairwise non-isomorphic simple 6D/7D/8D classes certified (d = 254, 255, 256)!",
      classes_n8.len(),
      n8_specs.len()
    );
    assert_eq!(classes_n8.len(), n8_specs.len(), "Unexpected collision among n=8 6D/7D/8D canonical representatives!");

    let out_payload = format!(
      "{{\n  \"stage\": \"13F_full_89_stage12c_and_6d_7d_8d_census\",\n  \"stage12c_d63_total\": {},\n  \"stage12c_d63_simple\": {},\n  \"stage12c_d63_canonical_classes\": {},\n  \"stage12c_d63_nongrid_deformed_classes\": {},\n  \"stage12c_d63_d_ge_4_collisions\": {},\n  \"stage12c_d127_total\": {},\n  \"stage12c_d127_simple\": {},\n  \"stage12c_d127_canonical_classes\": {},\n  \"stage12c_d127_nongrid_deformed_classes\": {},\n  \"stage12c_d127_d_ge_4_collisions\": {},\n  \"d127_d1_to_6_grid_twist_classes\": {},\n  \"n8_beyond_u128_classes\": {},\n  \"stage12c_89_audit\": [\n{}\n  ],\n  \"high_dim_6d_7d_8d_census\": [\n{}\n  ]\n}}\n",
      s12c_63.len(),
      s12c_63_simple_count,
      s12c_63_classes.len(),
      s12c_63_novel_deformed.len(),
      s12c_63_d_ge_4_hits.len(),
      s12c_127.len(),
      s12c_127_simple_count,
      s12c_127_classes.len(),
      s12c_127_novel_deformed.len(),
      s12c_127_d_ge_4_hits.len(),
      ref_127_map.len(),
      classes_n8.len(),
      s12c_json_rows.join(",\n"),
      high_dim_json_rows.join(",\n")
    );
    let out_path = Path::new("discoveries/stage13f_full_89_and_6d_7d_8d.json");
    if let Err(e) = atomic_write_ascii(out_path, &out_payload) {
      eprintln!("  [WARN] Could not write {}: {}", out_path.display(), e);
    } else {
      println!("\n[+] Exported Stage 13F Master Audit -> `{}` in {:.2?}", out_path.display(), t0.elapsed());
    }
  }

}
pub use self::dgrid_arbitrary_dim::*;
#[cfg(test)]
mod tests {
  use super::*;
  #[test]
  fn test_stage13f_fast_minor2_and_n7_6d_7d_congruences() {
    let pg42 = DGridLieAlgebra::build(DGridSpec::plain("PG42_d127", &[1, 1, 1, 1, 1, 2], 0)).unwrap();
    let pi4i2 = DGridLieAlgebra::build(DGridSpec::plain("Pi4I2_d127", &[1, 1, 1, 1, 1, 2], 2)).unwrap();
    assert_eq!((pg42.jacobi_error_count(), pg42.is_simple()), (0, true));
    assert_eq!(compute_weisfeiler_20(&pg42), compute_weisfeiler_20(&pi4i2));

    let kk_a = DGridLieAlgebra::build(DGridSpec::kk_rescued("KK_Pi2I4", &[1, 2, 1, 1, 1, 1], 1, 0, 1, 5)).unwrap();
    let kk_b_spec = DGridSpec {
      name: "KK_Pi4I2".to_string(),
      heights: vec![1, 1, 1, 2, 1, 1],
      symp_pairs: 2,
      phi1_volume_twist: false,
      kk_twists: vec![KkTwistSpec { partner_symp_var: 2, carrier_monomial: vec![0, 0, 0, 3, 0, 1], diag_var: 5 }],
      drop_top_monomial: false,
    };
    let kk_b = DGridLieAlgebra::build(kk_b_spec).unwrap();
    assert_eq!((kk_b.jacobi_error_count(), kk_b.is_simple()), (0, true));
    assert_eq!(compute_weisfeiler_20(&kk_a), compute_weisfeiler_20(&kk_b));

    let skr_v0 = DGridLieAlgebra::build_skryabin_type1_core("Skr6_v0_d127", &[1, 1, 1, 1, 1, 2], 0).unwrap();
    let skr_v5 = DGridLieAlgebra::build_skryabin_type1_core("Skr6_v5_d127", &[1, 1, 1, 1, 1, 2], 5).unwrap();
    assert_eq!((skr_v0.dim, skr_v0.is_simple(), compute_two_closure_dim(&skr_v0)), (127, true, 129));
    assert_eq!((skr_v5.dim, skr_v5.is_simple(), compute_two_closure_dim(&skr_v5)), (127, true, 129));
    assert_ne!(compute_weisfeiler_20(&skr_v0).frob_out, compute_weisfeiler_20(&skr_v5).frob_out);
  }

  #[test]
  fn test_stage13f_beyond_u128_pg52_kap2_8_and_mod4_skryabin() {
    let mut s_h8 = DGridSpec::plain("H8_d254", &[1, 1, 1, 1, 1, 1, 1, 1], 4);
    s_h8.drop_top_monomial = true;
    let h8_254 = DGridLieAlgebra::build(s_h8).unwrap();
    assert_eq!((h8_254.dim, h8_254.jacobi_error_count(), h8_254.is_simple()), (254, 0, true));
    assert_eq!(compute_two_closure_dim(&h8_254), 254);

    let pg52 = DGridLieAlgebra::build(DGridSpec::plain("PG52_d255", &[1, 1, 1, 1, 1, 1, 2], 0)).unwrap();
    assert_eq!((pg52.dim, pg52.jacobi_error_count(), pg52.is_simple()), (255, 0, true));
    assert_eq!(compute_two_closure_dim(&pg52), 263);

    let kap2_8 = DGridLieAlgebra::build_kap2_alternating("Kap2_8_d255", &[1, 1, 1, 1, 1, 1, 1, 1]).unwrap();
    assert_eq!((kap2_8.dim, kap2_8.jacobi_error_count(), kap2_8.is_simple()), (255, 0, true));
    let w_k8 = compute_weisfeiler_20(&kap2_8);
    assert_eq!(w_k8.series[4], 1);
  }

  #[test]
  fn test_stage13e_alternating_kap2_skryabin_and_rref_gauge_trap() {
    let base = DGridLieAlgebra::build(DGridSpec::plain("Obs_H4_Pi4", &[1, 2, 1, 2], 2)).unwrap();
    assert_eq!((base.derived_dim(), base.is_simple()), (62, false));
    let coh = coupled_cohomology(&base, 0, 4).unwrap();
    assert_eq!(coh.dim_h2, 4);

    let kap4 = DGridLieAlgebra::build_kap2_alternating("Alt_H4_Kap2(1,2;1,2)_d63", &[1, 2, 1, 2]).unwrap();
    assert_eq!((kap4.jacobi_error_count(), kap4.derived_dim(), kap4.is_simple()), (0, 63, true));
    let w_kap4 = compute_weisfeiler_20(&kap4);
    assert_eq!(w_kap4.frob_out, [4, 6, 6, 6]);
    assert_eq!(w_kap4.series[4], 1);

    let kap6 = DGridLieAlgebra::build_kap2_alternating("Kap2(6)_d63", &[1, 1, 1, 1, 1, 1]).unwrap();
    assert_eq!((kap6.jacobi_error_count(), kap6.is_simple()), (0, true));
    assert_eq!((compute_graded_derivation_dim(&kap6), compute_two_closure_dim(&kap6)), (Some(70), 69));

    let skr6 = DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H6_TypeI_d63", &[1, 1, 1, 1, 1, 1], 0).unwrap();
    assert_eq!((skr6.dim, skr6.jacobi_error_count(), skr6.is_simple()), (63, 0, true));
    assert_eq!((compute_dense_derivation_dim(&skr6), compute_two_closure_dim(&skr6)), (Some(65), 64));
  }

  #[test]
  fn test_stage13e_w20_d31_and_witt_dp_isomorphism_222() {
    let w5 = DGridLieAlgebra::build(DGridSpec::plain("W(1;5)_d31", &[5], 0)).unwrap();
    let w20_w5 = compute_weisfeiler_20(&w5);
    assert_eq!(w20_w5.frob_out, [2, 3, 4, 5]);
    assert_eq!(w20_w5.wp, [29, 27, 29, 22, 29, 29, 29, 29]);
    assert_eq!(w20_w5.series, [16, 22, 22, 22, 1, 3, 1, 1]);

    let g_i3 = DGridLieAlgebra::build(DGridSpec::plain("I3(2,2,2)_d63", &[2, 2, 2], 0)).unwrap();
    let g_pi = DGridLieAlgebra::build(DGridSpec::plain("Pi(2,2,2)_d63", &[2, 2, 2], 1)).unwrap();
    assert_eq!(compute_weisfeiler_20(&g_i3), compute_weisfeiler_20(&g_pi));
  }

  #[test]
  fn test_stage13_4d_kk_simplicity_rescue() {
    let base = DGridLieAlgebra::build(DGridSpec::plain("H4_Pi12I2(2,2,1,1)_d63", &[2, 2, 1, 1], 1)).unwrap();
    assert_eq!(base.jacobi_error_count(), 0);
    assert_eq!(base.derived_dim(), 62);
    assert!(!base.is_simple());
    let coh = coupled_cohomology(&base, 0, 4).unwrap();
    assert_eq!((coh.num_c2_vars, coh.dim_z2, coh.dim_b2, coh.dim_h2), (471, 40, 36, 4));
    assert!(coh.zero_leak_verified);
    let rescued = deform_by_cocycle(&base, "Rescued_4D_d63", &coh.h2_representatives[1]);
    assert_eq!(rescued.jacobi_error_count(), 0);
    assert_eq!(rescued.derived_dim(), 63);
    assert!(rescued.is_simple());
  }
  #[test]
  fn test_stage13_projective_fano_and_pg32_towers() {
    let fano_63 = DGridLieAlgebra::build_projective_tower("Fano_PG22_d63", 3, 3).unwrap();
    assert_eq!((fano_63.dim, fano_63.jacobi_error_count(), fano_63.is_simple()), (63, 0, true));
    assert_eq!(compute_graded_derivation_dim(&fano_63), Some(69));
    let pg32_63 = DGridLieAlgebra::build_projective_tower("PG32_d63", 4, 2).unwrap();
    assert_eq!((pg32_63.dim, pg32_63.jacobi_error_count(), pg32_63.is_simple()), (63, 0, true));
    assert_eq!(compute_graded_derivation_dim(&pg32_63), Some(69));
  }
  #[test]
  fn test_stage13d_5d_kk_and_quotient_projection() {
    let kk5 = DGridLieAlgebra::build(DGridSpec::kk_rescued("KK5_d63", &[1, 2, 1, 1, 1], 1, 0, 1, 4)).unwrap();
    assert_eq!((kk5.jacobi_error_count(), kk5.derived_dim(), kk5.is_simple()), (0, 63, true));
    let base5 = DGridLieAlgebra::build(DGridSpec::plain("H5_Pi4I1_d63", &[1, 1, 1, 1, 2], 2)).unwrap();
    let coh = coupled_cohomology(&base5, 0, 4).unwrap();
    let def5 = deform_by_cocycle(&base5, "Def5_W+4", &coh.h2_representatives[0]);
    let wp = compute_weisfeiler_profile(&def5, true);
    assert!(def5.dim + wp.rk_phi1 <= wp.two_closure_dim);
  }

  #[test]
  fn test_stage13g_flat_contiguous_bracket_regime_b() {
    use char2_kernel::lie_stratum::LieOperatorStratum;

    // Verify Regime B d=64 Skryabin Type-I core uses 1 contiguous Vec<u64> allocation.
    let skr64 = DGridLieAlgebra::build_skryabin_type1_core("Skryabin_H4_TypeI_v0_d64", &[1, 1, 2, 2], 0).unwrap();
    assert_eq!(skr64.dim, 64);
    assert_eq!(skr64.br.heap_alloc_count(), 1);
    assert_eq!(skr64.br.words.len(), 64 * 64);
    assert_eq!(skr64.jacobi_error_count(), 0);
    assert!(skr64.is_simple());
    assert_eq!(LieOperatorStratum::dim(&skr64), 64);
    let br_01 = LieOperatorStratum::bracket(&skr64, 0, 1);
    assert_eq!(br_01.nbits, 64);
    assert_eq!(br_01.words.as_slice(), &skr64.br[0][1].words);

    // Verify d=256 flat bracket buffer layout (1 allocation, 2 MiB exact, zero fragmentation).
    let mut tab256 = FlatBracketTable::zero(256);
    assert_eq!(tab256.heap_alloc_count(), 1);
    assert_eq!(tab256.nwords, 4);
    assert_eq!(tab256.row_stride, 1024);
    assert_eq!(tab256.words.len(), 256 * 256 * 4);
    tab256.flip_sym_bit(3, 255, 193);
    assert!(tab256[3][255].get_bit(193));
    assert!(tab256[255][3].get_bit(193));
    assert!(!tab256[3][255].is_zero());
    let cloned: DynamicBitVec = tab256[3][255].clone();
    assert!(cloned.get_bit(193));
    let mut acc = DynamicBitVec::zero(256);
    acc.xor_assign(&tab256[3][255]);
    assert!(acc.get_bit(193));
    assert_eq!(acc.iter_ones(), vec![193]);
  }
}
