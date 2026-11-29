    #[test]
    fn test_stage9_d31_hamiltonian_and_catalog_audit() {
        // ====================================================================
        // STAGE 9B: DIRECT CROSS-CHECK OF d=31 HAMILTONIAN PERFECT DEFORMATIONS
        //           AGAINST THE 16-CLASS W_1'(5) CATALOG IN PURE RUST
        // ====================================================================
        // MATHEMATICAL JUSTIFICATION:
        // 1. Canonical p-Mapping Homomorphism \Phi_2: L -> Der(L)/ad(L):
        //    In char 2, ad_{x+y}^2 = ad_x^2 + ad_y^2 + ad_{[x,y]}.
        //    Thus \Phi_2(x) = ad_x^2 mod ad(L) is strictly F_2-linear!
        //    Furthermore, the map \Psi_2: L -> gl_{31}(F_2)/ad(L) sending
        //    e_i -> ad(e_i)^2 has a canonical kernel K_2 = {x \in L : ad_x^2 \in ad(L)}
        //    and a canonical nilpotent kernel N_k = {x \in L : ad_x^{2^k} = 0}
        //    Wait: since [x, y] = 0 for y=x, ad_{x+y}^2 = ad_x^2 + ad_y^2 + ad_{[x,y]},
        //    so ad_x^2 = 0 is quadratic, NOT linear, UNLESS projected mod ad(L)!
        //    Projected mod ad(L), ad_x^2 \in ad(L) IS 100% F_2-LINEAR!
        // 2. Canonical Subspace Exhaustion (Zero Sampling Noise):
        //    For any d=31 algebra L, define the canonical GL_{31}-invariant
        //    nested subspaces of L:
        //      V_1 = { x \in L : ad_x^2 \in ad(L) }  (Linear subspace!)
        //      For each x \in V_1, there is a unique y = p(x) \in L (since Z(L)=0)
        //      such that ad_x^2 = ad_{p(x)}.
        //      The map p: V_1 -> L is semilinear (p(x+y) = p(x) + p(y) + [x,y]),
        //      and the fixed/nilpotent sets or the image of \Phi_2 in Out(L)
        //      have small cardinality (<= 31 cosets in Out(L))!
        //    Even simpler: in `Out(L) = Der(L) / ad(L)` (dim = 5, so 31 non-zero
        //    cosets), every coset D + ad(L) has a well-defined coset invariant:
        //      min_{x \in L} rank(D + ad_x)  or  dim(im(ad_D_on_L))!
        //    Wait: for ANY outer derivation D \in Der(L), its commutator with
        //    inner derivations is [D, ad_x] = ad_{D(x)} \in ad(L)!
        //    And if we change D by an inner derivation (D' = D + ad_y), then
        //    D'(x) = D(x) + [y, x], so D' + ad_y is in the exact same coset!
        //    Wait: for all 31 non-zero cosets \bar{D} \in Out(L) = Der(L)/ad(L),
        //    Since Out(L) is 5-dimensional (only 31 non-zero elements!), and
        //    for any D_1, D_2 \in Der(L), [D_1, D_2] \in ad(L) (because Der^(1) = ad(L)!),
        //    the commutator map:
        //       \omega: Out(L) \wedge Out(L) -> ad(L) \cong L
        //       (\bar{D}_1, \bar{D}_2) \mapsto [D_1, D_2]  mod [Out(L), ad(L)]
        //    Wait: even simpler! For each of the 2^5 - 1 = 31 non-zero cosets
        //    in Out(L), look at D^2 \in Der(L) (in char 2, the square of ANY
        //    derivation D is again a derivation D^2 \in Der(L)!).
        //    Moreover, (D + ad_x)^2 = D^2 + ad_x^2 + ad_{D(x)}.
        // ====================================================================
        use rayon::prelude::*;

        fn build_zassenhaus_w1_5_d31() -> DynamicLieAlgebra {
            let mut alg = DynamicLieAlgebra::new(31);
            let binom_mod2 = |n: usize, k: usize| -> bool { k <= n && (n & k) == k };
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    if i + j >= 1 {
                        let target = i + j - 1;
                        if target < 31 {
                            let c1 = binom_mod2(i + j - 1, j);
                            let c2 = binom_mod2(i + j - 1, i);
                            if c1 ^ c2 {
                                alg.set_structure_constant(i, j, target, true);
                            }
                        }
                    }
                }
            }
            alg
        }

        fn build_hamiltonian_h2_d31_full(m1: usize, m2: usize) -> DynamicLieAlgebra {
            let max_a = 1usize << m1;
            let max_b = 1usize << m2;
            let mut alg = DynamicLieAlgebra::new(31);
            let binom_mod2 = |n: usize, k: usize| -> bool { k <= n && (n & k) == k };

            for idx_u in 0..31usize {
                let m_u = idx_u + 1;
                let a = m_u % max_a;
                let b = m_u / max_a;
                for idx_v in (idx_u + 1)..31usize {
                    let m_v = idx_v + 1;
                    let c = m_v % max_a;
                    let d = m_v / max_a;

                    if a + c >= 1 && b + d >= 1 {
                        let na = a + c - 1;
                        let nb = b + d - 1;
                        if na < max_a && nb < max_b && (na != 0 || nb != 0) {
                            let t1 = b >= 1 && binom_mod2(na, a) && binom_mod2(nb, b - 1);
                            let t2 = a >= 1 && binom_mod2(na, a - 1) && binom_mod2(nb, b);
                            if t1 ^ t2 {
                                let target_idx = (na + nb * max_a) - 1;
                                alg.set_structure_constant(idx_u, idx_v, target_idx, true);
                            }
                        }
                    }
                }
            }
            alg
        }

        // Compute 100% basis-independent GL_31(F_2) invariants from the canonical
        // p-mapping homomorphism \Phi_{2^k}: L -> Der(L) / ad(L) (for k=1,2,3,4).
        // Because ad_{x+y}^{2^k} \equiv ad_x^{2^k} + ad_y^{2^k} (mod ad(L)),
        // the kernels K_{2^k} = { x \in L : ad_x^{2^k} \in ad(L) } are canonical
        // linear subspaces of L!
        // Furthermore, any canonical subspace K_{2^k} of dimension d_0 <= 11 has at most
        // 2047 non-zero vectors, allowing EXHAUSTIVE (zero-sampling-noise) evaluation
        // of the exact adjoint rank histogram on K_{2^k}!
        fn compute_canonical_flag_and_spectrum(
            alg: &DynamicLieAlgebra,
        ) -> (Vec<usize>, Vec<(usize, usize)>) {
            let mut adj = [[0u32; 31]; 31];
            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    let mut m = 0u32;
                    for k in 0..31usize {
                        if alg.get_structure_constant(i, j, k) {
                            m |= 1u32 << k;
                        }
                    }
                    adj[i][j] = m;
                    adj[j][i] = m;
                }
            }

            let mat_mul = |a: &[u32; 31], b: &[u32; 31]| -> [u32; 31] {
                let mut res = [0u32; 31];
                for p in 0..31usize {
                    let mut row = 0u32;
                    let mut ap = a[p];
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        row ^= b[q];
                    }
                    res[p] = row;
                }
                res
            };

            let pack_mat = |m: &[u32; 31]| -> [u64; 16] {
                let mut out = [0u64; 16];
                for p in 0..31usize {
                    let row = m[p];
                    for q in 0..31usize {
                        if (row >> q) & 1 != 0 {
                            let idx = p * 31 + q;
                            out[idx >> 6] |= 1u64 << (idx & 63);
                        }
                    }
                }
                out
            };

            // Build RREF of inner derivation space ad(L) inside gl_{31}(F_2)
            let mut ad_rref: Vec<(usize, [u64; 16])> = Vec::with_capacity(31);
            for i in 0..31usize {
                let mut v = pack_mat(&adj[i]);
                for &(piv, ref prow) in &ad_rref {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                for z in 0..16usize {
                    if v[z] != 0 {
                        let piv = (z << 6) + (v[z].trailing_zeros() as usize);
                        ad_rref.push((piv, v));
                        break;
                    }
                }
            }

            let reduce_mod_ad = |m: &[u32; 31]| -> [u64; 16] {
                let mut v = pack_mat(m);
                for &(piv, ref prow) in &ad_rref {
                    if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                        for z in 0..16usize {
                            v[z] ^= prow[z];
                        }
                    }
                }
                v
            };

            // Compute ad(e_i)^{2^k} for k = 1, 2, 3, 4 and the kernel dimensions of \Phi_{2^k}
            let mut cur_pow = adj;
            let mut ker_dims = Vec::with_capacity(4);
            let mut smallest_canon_basis: Vec<u32> = Vec::new();

            for _k in 1..=4usize {
                let mut next_pow = [[0u32; 31]; 31];
                for i in 0..31usize {
                    next_pow[i] = mat_mul(&cur_pow[i], &cur_pow[i]);
                }
                cur_pow = next_pow;

                // Find kernel of linear map F_2^31 -> gl_31/ad(L) sending e_i -> reduce_mod_ad(cur_pow[i])
                let mut img_rref: Vec<(usize, [u64; 16], u32)> = Vec::new();
                let mut ker_basis: Vec<u32> = Vec::new();
                for i in 0..31usize {
                    let mut v = reduce_mod_ad(&cur_pow[i]);
                    let mut comb = 1u32 << i;
                    for &(piv, ref prow, pcomb) in &img_rref {
                        if (v[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..16usize {
                                v[z] ^= prow[z];
                            }
                            comb ^= pcomb;
                        }
                    }
                    let mut nz = None;
                    for z in 0..16usize {
                        if v[z] != 0 {
                            nz = Some((z << 6) + (v[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(piv) = nz {
                        img_rref.push((piv, v, comb));
                    } else {
                        ker_basis.push(comb);
                    }
                }
                ker_dims.push(ker_basis.len());
                if !ker_basis.is_empty()
                    && (smallest_canon_basis.is_empty()
                        || (ker_basis.len() < smallest_canon_basis.len()))
                {
                    smallest_canon_basis = ker_basis;
                }
            }

            // Also compute the EXACT adjoint rank distribution across all 31 cosets of
            // L / K_2 (or if K_2 has codimension c <= 5, the image space in Out(L) has
            // size 2^c <= 32, so we can evaluate the exact rank of every matrix in
            // span{ ad(e_i)^2 mod ad(L) }? Wait: even better, for each of the 2^c - 1
            // non-zero elements in im(\Phi_2) \subseteq Out(L), its minimal rank mod ad(L)
            // or the rank of ad_x^{16} across L!)
            // Wait: what is the rank of the linear map x \mapsto ad_x^{16} (which is ZERO
            // on the nilpotent radical and non-zero only on semisimple/torus elements)?
            // In fact, ad_{x+y}^{16} IS 100% F_2-LINEAR on L if [L, L] has nilpotency <= 16,
            // OR we can evaluate the rank of ad_x on the canonical kernel `smallest_canon_basis`
            // when its dimension is <= 12!
            let ad_rank = |v: u32| -> usize {
                let mut basis = [0u32; 31];
                let mut r = 0usize;
                for g in 0..31usize {
                    let mut prod = 0u32;
                    let mut vv = v;
                    while vv != 0 {
                        let b = vv.trailing_zeros() as usize;
                        vv &= vv - 1;
                        prod ^= adj[g][b];
                    }
                    let mut x = prod;
                    while x != 0 {
                        let p = x.trailing_zeros() as usize;
                        if basis[p] != 0 {
                            x ^= basis[p];
                        } else {
                            basis[p] = x;
                            r += 1;
                            break;
                        }
                    }
                }
                r
            };

            let mut hist = std::collections::BTreeMap::<usize, usize>::new();
            if !smallest_canon_basis.is_empty() && smallest_canon_basis.len() <= 12 {
                let d = smallest_canon_basis.len();
                for mask in 1usize..(1usize << d) {
                    let mut v = 0u32;
                    let mut mm = mask;
                    while mm != 0 {
                        let b = mm.trailing_zeros() as usize;
                        mm &= mm - 1;
                        v ^= smallest_canon_basis[b];
                    }
                    *hist.entry(ad_rank(v)).or_insert(0) += 1;
                }
            }
            (ker_dims, hist.into_iter().collect())
        }

        println!("\n============================================================");
        println!(" STAGE 9B: CANONICAL p-MAP KERNEL FLAGS & W_1'(5) CROSS-CHECK");
        println!("============================================================");

        // 1. Inspect existing verified_h2_simple_d31.json
        if let Ok(json_str) = std::fs::read_to_string("discoveries/verified_h2_simple_d31.json") {
            for line in json_str.lines() {
                let s = line.trim();
                if s.contains("\"class_id\"")
                    || s.contains("\"name\"")
                    || s.contains("\"h2_dim\"")
                    || s.contains("\"dim_h2\"")
                    || s.contains("\"generators\"")
                    || s.contains("\"core_prof\"")
                    || s.contains("\"engel\"")
                {
                    println!("  [JSON] {}", s);
                }
            }
        }

        // 2. Audit W_1'(5) and its known representative H^2 strata
        let w1_5 = build_zassenhaus_w1_5_d31();
        let w1_5_h2 = CohomologySolverH2::solve(&w1_5);
        let (w_kdims, w_hist) = compute_canonical_flag_and_spectrum(&w1_5);
        println!(
            "  [W_1'(5) BASE] H2={} (Z2={}) | p-KernelDims={:?} | CanonSpec={:?}",
            w1_5_h2.dim_h2, w1_5_h2.dim_z2, w_kdims, w_hist
        );

        // Audit single H^2 generators of W_1'(5)
        let mut w1_5_strata = std::collections::BTreeMap::new();
        for bit in 0..w1_5_h2.dim_h2 {
            let mut def_alg = w1_5.clone();
            for (i, j, k) in
                CohomologySolverH2::format_cocycle_support(31, &w1_5_h2.h2_basis_cocycles[bit])
            {
                let cur = def_alg.get_structure_constant(i, j, k);
                def_alg.set_structure_constant(i, j, k, !cur);
            }
            if def_alg.verify_jacobi() {
                let dh2 = CohomologySolverH2::solve(&def_alg);
                let (kd, sp) = compute_canonical_flag_and_spectrum(&def_alg);
                w1_5_strata
                    .entry((dh2.dim_h2, dh2.dim_z2, kd, sp))
                    .or_insert_with(Vec::new)
                    .push(bit);
            }
        }
        for ((h2d, z2d, kd, sp), bits) in &w1_5_strata {
            println!(
                "  [W_1'(5) 1-GEN STRATUM] H2={} (Z2={}) | p-KernelDims={:?} | CanonSpec={:?} -> gens {:?}",
                h2d, z2d, kd, sp, bits
            );
        }

        // 3. Audit H(2; (1,4))_full and H(2; (2,3))_full Perfect deformations
        let seeds = [
            ("H(2; (1,4))_full", 1usize, 4usize),
            ("H(2; (2,3))_full", 2usize, 3usize),
        ];

        for &(label, m1, m2) in &seeds {
            let alg = build_hamiltonian_h2_d31_full(m1, m2);
            let h2_res = CohomologySolverH2::solve(&alg);
            let dim_h2 = h2_res.dim_h2;

            let mut candidate_masks: Vec<u128> = Vec::new();
            for i in 0..dim_h2.min(128) {
                candidate_masks.push(1u128 << i);
            }
            for i in 0..dim_h2.min(128) {
                for j in (i + 1)..dim_h2.min(128) {
                    candidate_masks.push((1u128 << i) | (1u128 << j));
                }
            }

            let results: Vec<(u128, usize, usize, Vec<usize>, Vec<(usize, usize)>)> =
                candidate_masks
                    .par_iter()
                    .filter_map(|&mask| {
                        let mut def_alg = alg.clone();
                        for bit in 0..dim_h2.min(128) {
                            if (mask >> bit) & 1 != 0 {
                                for (i, j, k) in CohomologySolverH2::format_cocycle_support(
                                    31,
                                    &h2_res.h2_basis_cocycles[bit],
                                ) {
                                    let cur = def_alg.get_structure_constant(i, j, k);
                                    def_alg.set_structure_constant(i, j, k, !cur);
                                }
                            }
                        }
                        if !def_alg.verify_jacobi() {
                            return None;
                        }
                        let mut span_basis = [0u32; 31];
                        let mut rank = 0usize;
                        for u in 0..31usize {
                            for v in (u + 1)..31usize {
                                let mut w = 0u32;
                                for k in 0..31usize {
                                    if def_alg.get_structure_constant(u, v, k) {
                                        w |= 1u32 << k;
                                    }
                                }
                                let mut x = w;
                                while x != 0 {
                                    let p = x.trailing_zeros() as usize;
                                    if span_basis[p] != 0 {
                                        x ^= span_basis[p];
                                    } else {
                                        span_basis[p] = x;
                                        rank += 1;
                                        break;
                                    }
                                }
                            }
                        }
                        if rank != 31 {
                            return None;
                        }
                        let dh2 = CohomologySolverH2::solve(&def_alg);
                        let (kd, sp) = compute_canonical_flag_and_spectrum(&def_alg);
                        Some((mask, dh2.dim_h2, dh2.dim_z2, kd, sp))
                    })
                    .collect();

            for (mask, h2d, z2d, kd, sp) in results {
                println!(
                    "  [{}] mask 0x{:X} -> H2={} (Z2={}) | p-KernelDims={:?} | CanonSpec={:?}",
                    label, mask, h2d, z2d, kd, sp
                );
            }
        }
    }
