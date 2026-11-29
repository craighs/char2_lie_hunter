/// Contiguous, heap-allocated bit-matrix over GF(2) optimized for bit widths > 512.
/// Avoids Vec<Vec<u64>> pointer indirection and eliminates allocator thrashing via buffer reuse.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DynamicBitMatrix {
    rows: usize,
    cols: usize,
    words_per_row: usize,
    data: Vec<u64>,
}

impl DynamicBitMatrix {
    #[inline]
    pub fn new(rows: usize, cols: usize) -> Self {
        let words_per_row = (cols + 63) >> 6;
        Self {
            rows,
            cols,
            words_per_row,
            data: vec![0u64; rows * words_per_row],
        }
    }

    /// Resets and resizes the matrix in-place without deallocating existing capacity.
    /// Crucial for hot loops in Engel rank signature and derivation solvers.
    #[inline]
    pub fn reset_and_resize(&mut self, rows: usize, cols: usize) {
        self.rows = rows;
        self.cols = cols;
        self.words_per_row = (cols + 63) >> 6;
        let required_words = rows * self.words_per_row;
        self.data.clear();
        self.data.resize(required_words, 0u64);
    }

    #[inline]
    pub fn rows(&self) -> usize {
        self.rows
    }

    #[inline]
    pub fn cols(&self) -> usize {
        self.cols
    }

    #[inline]
    pub fn words_per_row(&self) -> usize {
        self.words_per_row
    }

    #[inline]
    pub fn set_bit(&mut self, row: usize, col: usize, val: bool) {
        debug_assert!(row < self.rows && col < self.cols);
        let word_idx = row * self.words_per_row + (col >> 6);
        let mask = 1u64 << (col & 63);
        if val {
            self.data[word_idx] |= mask;
        } else {
            self.data[word_idx] &= !mask;
        }
    }

    #[inline]
    pub fn flip_bit(&mut self, row: usize, col: usize) {
        debug_assert!(row < self.rows && col < self.cols);
        let word_idx = row * self.words_per_row + (col >> 6);
        self.data[word_idx] ^= 1u64 << (col & 63);
    }

    #[inline]
    pub fn get_bit(&self, row: usize, col: usize) -> bool {
        debug_assert!(row < self.rows && col < self.cols);
        let word_idx = row * self.words_per_row + (col >> 6);
        (self.data[word_idx] & (1u64 << (col & 63))) != 0
    }

    #[inline]
    pub fn row_slice(&self, row: usize) -> &[u64] {
        let start = row * self.words_per_row;
        &self.data[start..start + self.words_per_row]
    }

    #[inline]
    pub fn row_slice_mut(&mut self, row: usize) -> &mut [u64] {
        let start = row * self.words_per_row;
        &mut self.data[start..start + self.words_per_row]
    }

    /// Masks off any stray bits beyond `self.cols` in the final word of each row.
    #[inline]
    pub fn sanitize_tail_bits(&mut self) {
        let rem = self.cols & 63;
        if rem == 0 || self.words_per_row == 0 {
            return;
        }
        let mask = (1u64 << rem) - 1;
        let last_word_offset = self.words_per_row - 1;
        for r in 0..self.rows {
            self.data[r * self.words_per_row + last_word_offset] &= mask;
        }
    }

    /// Appends a row from a slice of u64 words, growing the matrix dynamically.
    /// Useful for commutator closure BFS where the number of generators is not fixed up front.
    pub fn push_row_words(&mut self, row_words: &[u64]) {
        assert_eq!(row_words.len(), self.words_per_row);
        self.data.extend_from_slice(row_words);
        self.rows += 1;
    }

    /// Computes the Reduced Row Echelon Form (RREF) in-place over GF(2).
    /// Returns `(rank, pivot_columns)` where `pivot_columns` lists the column index of each pivot.
    pub fn rref_in_place(&mut self) -> (usize, Vec<usize>) {
        let mut pivot_cols = Vec::with_capacity(self.rows.min(self.cols));
        self.rref_into(&mut pivot_cols);
        let rank = pivot_cols.len();
        (rank, pivot_cols)
    }

    /// Zero-allocation RREF variant that writes pivot column indices into a caller-supplied buffer.
    pub fn rref_into(&mut self, pivot_cols: &mut Vec<usize>) -> usize {
        pivot_cols.clear();
        let wpr = self.words_per_row;
        if self.rows == 0 || self.cols == 0 || wpr == 0 {
            return 0;
        }

        let mut pivot_row = 0;

        for word_idx in 0..wpr {
            let max_bits_in_word = if word_idx + 1 == wpr && (self.cols & 63) != 0 {
                self.cols & 63
            } else {
                64
            };

            // Fast word-level check: if no remaining row has any bit set in this 64-bit word,
            // skip all 64 columns immediately.
            let mut word_or = 0u64;
            for r in pivot_row..self.rows {
                word_or |= self.data[r * wpr + word_idx];
            }
            if word_or == 0 {
                continue;
            }

            for bit_idx in 0..max_bits_in_word {
                if pivot_row >= self.rows {
                    return pivot_cols.len();
                }

                let mask = 1u64 << bit_idx;
                let col = (word_idx << 6) | bit_idx;

                // Find pivot in current column starting at `pivot_row`
                let mut found_row = None;
                for r in pivot_row..self.rows {
                    if (self.data[r * wpr + word_idx] & mask) != 0 {
                        found_row = Some(r);
                        break;
                    }
                }

                let some_r = match found_row {
                    Some(r) => r,
                    None => continue,
                };

                // Swap pivot row into place if necessary
                if some_r != pivot_row {
                    let (top, bottom) = self.data.split_at_mut(some_r * wpr);
                    let pivot_slice = &mut top[pivot_row * wpr..(pivot_row + 1) * wpr];
                    let found_slice = &mut bottom[0..wpr];
                    pivot_slice.swap_with_slice(found_slice);
                }

                // Eliminate column `col` in all other rows (0..rows, excluding pivot_row).
                // Because columns < col are already 0 in rows >= pivot_row, and we only need to XOR
                // from `word_idx..wpr` across the board! (In rows < pivot_row, words < word_idx
                // are zero in `pivot_row` anyway).
                let (above_and_pivot, below) = self.data.split_at_mut((pivot_row + 1) * wpr);
                let (above, pivot_slice_full) = above_and_pivot.split_at_mut(pivot_row * wpr);
                let pivot_tail = &pivot_slice_full[word_idx..wpr];

                // Eliminate above pivot_row (Full RREF back-substitution)
                for r in 0..pivot_row {
                    let row_words = &mut above[r * wpr..(r + 1) * wpr];
                    if (row_words[word_idx] & mask) != 0 {
                        let target_tail = &mut row_words[word_idx..wpr];
                        xor_slices(target_tail, pivot_tail);
                    }
                }

                // Eliminate below pivot_row
                let rows_below = self.rows - (pivot_row + 1);
                for r in 0..rows_below {
                    let row_words = &mut below[r * wpr..(r + 1) * wpr];
                    if (row_words[word_idx] & mask) != 0 {
                        let target_tail = &mut row_words[word_idx..wpr];
                        xor_slices(target_tail, pivot_tail);
                    }
                }

                pivot_cols.push(col);
                pivot_row += 1;
            }
        }

        pivot_cols.len()
    }

    /// Fast forward-only Gaussian elimination (Row Echelon Form) when only the rank is needed
    /// (e.g., Engel rank spectrum signatures). ~2x faster than full RREF on dense matrices.
    pub fn rank_destructive(&mut self) -> usize {
        let wpr = self.words_per_row;
        if self.rows == 0 || self.cols == 0 || wpr == 0 {
            return 0;
        }

        let mut pivot_row = 0;

        for word_idx in 0..wpr {
            let max_bits_in_word = if word_idx + 1 == wpr && (self.cols & 63) != 0 {
                self.cols & 63
            } else {
                64
            };

            let mut word_or = 0u64;
            for r in pivot_row..self.rows {
                word_or |= self.data[r * wpr + word_idx];
            }
            if word_or == 0 {
                continue;
            }

            for bit_idx in 0..max_bits_in_word {
                if pivot_row >= self.rows {
                    return pivot_row;
                }

                let mask = 1u64 << bit_idx;
                let mut found_row = None;
                for r in pivot_row..self.rows {
                    if (self.data[r * wpr + word_idx] & mask) != 0 {
                        found_row = Some(r);
                        break;
                    }
                }

                let some_r = match found_row {
                    Some(r) => r,
                    None => continue,
                };

                if some_r != pivot_row {
                    let (top, bottom) = self.data.split_at_mut(some_r * wpr);
                    let pivot_slice = &mut top[pivot_row * wpr..(pivot_row + 1) * wpr];
                    let found_slice = &mut bottom[0..wpr];
                    pivot_slice.swap_with_slice(found_slice);
                }

                let (above_and_pivot, below) = self.data.split_at_mut((pivot_row + 1) * wpr);
                let pivot_slice_full = &above_and_pivot[pivot_row * wpr..(pivot_row + 1) * wpr];
                let pivot_tail = &pivot_slice_full[word_idx..wpr];

                let rows_below = self.rows - (pivot_row + 1);
                for r in 0..rows_below {
                    let row_words = &mut below[r * wpr..(r + 1) * wpr];
                    if (row_words[word_idx] & mask) != 0 {
                        let target_tail = &mut row_words[word_idx..wpr];
                        xor_slices(target_tail, pivot_tail);
                    }
                }

                pivot_row += 1;
            }
        }

        pivot_row
    }

    /// Computes a basis for the right nullspace (kernel) of the matrix: { x in GF(2)^cols | M * x = 0 }.
    /// Crucial for computing Center Z(L), Centralizers, and Derivation algebras Der(L) at d >= 31.
    /// Returns a new DynamicBitMatrix whose rows are the basis vectors of the kernel.
    pub fn right_nullspace(&self) -> DynamicBitMatrix {
        let mut work = self.clone();
        let mut pivot_cols = Vec::with_capacity(self.rows.min(self.cols));
        let rank = work.rref_into(&mut pivot_cols);

        let nullity = self.cols - rank;
        let mut kernel = DynamicBitMatrix::new(nullity, self.cols);
        if nullity == 0 {
            return kernel;
        }

        // Map which columns are pivots
        let mut is_pivot = vec![false; self.cols];
        for &c in &pivot_cols {
            is_pivot[c] = true;
        }

        let mut free_idx = 0;
        for free_col in 0..self.cols {
            if is_pivot[free_col] {
                continue;
            }
            // Set the free variable bit to 1
            kernel.set_bit(free_idx, free_col, true);

            // Back-substitute each pivot variable that depends on `free_col`
            for (pivot_row, &pivot_col) in pivot_cols.iter().enumerate() {
                if work.get_bit(pivot_row, free_col) {
                    kernel.set_bit(free_idx, pivot_col, true);
                }
            }
            free_idx += 1;
        }

        kernel
    }
}

/// Online incremental RREF basis (Row Basis Sieve) for dynamic bit widths.
/// Ideal for commutator BFS closure `[B, B]` and subspace filtration without storing redundant rows.
#[derive(Clone, Debug)]
pub struct DynamicOnlineBasis {
    dim: usize,
    words_per_vec: usize,
    /// Pivots indexed by leading bit position `0..dim`.
    /// Each slot holds an offset into `arena` or `usize::MAX` if empty.
    pivot_slot: Vec<usize>,
    arena: Vec<u64>,
    rank: usize,
}

impl DynamicOnlineBasis {
    pub fn new(dim: usize) -> Self {
        let words_per_vec = (dim + 63) >> 6;
        Self {
            dim,
            words_per_vec,
            pivot_slot: vec![usize::MAX; dim],
            arena: Vec::with_capacity(dim * words_per_vec),
            rank: 0,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.pivot_slot.fill(usize::MAX);
        self.arena.clear();
        self.rank = 0;
    }

    #[inline]
    pub fn rank(&self) -> usize {
        self.rank
    }

    /// Sifts `candidate` (length `words_per_vec`) against the current basis in-place.
    /// If linearly independent, inserts it into the reduced basis and returns `Some(pivot_bit)`.
    /// If linearly dependent, reduces `candidate` to all zeros and returns `None`.
    pub fn sift_and_insert(&mut self, candidate: &mut [u64]) -> Option<usize> {
        debug_assert_eq!(candidate.len(), self.words_per_vec);
        let wpv = self.words_per_vec;

        for word_idx in 0..wpv {
            let mut w = candidate[word_idx];
            while w != 0 {
                let tz = w.trailing_zeros() as usize;
                let pivot_col = (word_idx << 6) | tz;
                if pivot_col >= self.dim {
                    break;
                }

                let slot = self.pivot_slot[pivot_col];
                if slot != usize::MAX {
                    let basis_tail = &self.arena[slot + word_idx..slot + wpv];
                    xor_slices(&mut candidate[word_idx..wpv], basis_tail);
                    w = candidate[word_idx];
                } else {
                    // New independent pivot found at `pivot_col`.
                    // First, reduce candidate against any later basis pivots to keep the basis in RREF.
                    for next_word in word_idx..wpv {
                        let mut nw = candidate[next_word];
                        if next_word == word_idx {
                            nw &= !(1u64 << tz);
                        }
                        while nw != 0 {
                            let ntz = nw.trailing_zeros() as usize;
                            let next_col = (next_word << 6) | ntz;
                            if next_col < self.dim {
                                let next_slot = self.pivot_slot[next_col];
                                if next_slot != usize::MAX {
                                    let b_tail = &self.arena[next_slot + next_word..next_slot + wpv];
                                    xor_slices(&mut candidate[next_word..wpv], b_tail);
                                    nw = candidate[next_word];
                                    if next_word == word_idx {
                                        nw &= !(1u64 << tz);
                                    }
                                    continue;
                                }
                            }
                            nw &= nw - 1;
                        }
                    }

                    // Second, back-reduce existing basis vectors that have bit `pivot_col` set.
                    let new_slot = self.arena.len();
                    for r in 0..self.rank {
                        let existing_slot = r * wpv;
                        if (self.arena[existing_slot + word_idx] & (1u64 << tz)) != 0 {
                            let target_tail = &mut self.arena[existing_slot + word_idx..existing_slot + wpv];
                            xor_slices(target_tail, &candidate[word_idx..wpv]);
                        }
                    }

                    self.arena.extend_from_slice(candidate);
                    self.pivot_slot[pivot_col] = new_slot;
                    self.rank += 1;
                    return Some(pivot_col);
                }
            }
        }
        None
    }
}

/// Auto-vectorizable slice XOR helper.
/// LLVM compiles this loop into 256-bit AVX2 (`vpxor`) or 128-bit NEON instructions.
#[inline(always)]
fn xor_slices(dst: &mut [u64], src: &[u64]) {
    debug_assert_eq!(dst.len(), src.len());
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d ^= s;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rref_and_nullspace_beyond_512_bits() {
        // 31^2 = 961 columns (16 u64 words per row), 64 rows
        let rows = 64;
        let cols = 961;
        let mut mat = DynamicBitMatrix::new(rows, cols);

        // Construct 40 independent rows with coupled trailing columns (> 512)
        for i in 0..40 {
            mat.set_bit(i, i * 13, true);
            mat.set_bit(i, 512 + i * 7, true);
            mat.set_bit(i, 960, (i & 1) == 0);
        }
        // Add 24 linearly dependent rows (XOR combinations of the first 40)
        for i in 40..64 {
            let r1 = i - 40;
            let r2 = (i - 25) % 40;
            for c in 0..cols {
                let v = mat.get_bit(r1, c) ^ mat.get_bit(r2, c);
                mat.set_bit(i, c, v);
            }
        }

        let mut rank_clone = mat.clone();
        assert_eq!(rank_clone.rank_destructive(), 40);

        let kernel = mat.right_nullspace();
        assert_eq!(kernel.rows(), cols - 40);
        assert_eq!(kernel.cols(), cols);

        // Verify M * k^T == 0 over GF(2) for every kernel basis vector k
        for k_row in 0..kernel.rows() {
            let k_slice = kernel.row_slice(k_row);
            for m_row in 0..mat.rows() {
                let m_slice = mat.row_slice(m_row);
                let mut dot_parity = 0u32;
                for (&mw, &kw) in m_slice.iter().zip(k_slice.iter()) {
                    dot_parity ^= (mw & kw).count_ones();
                }
                assert_eq!(dot_parity & 1, 0, "Kernel vector {} failed orthogonality at row {}", k_row, m_row);
            }
        }
    }
}
