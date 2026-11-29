    #[test]
    fn test_stage9_d31_hamiltonian_and_catalog_audit() {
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
            assert!(alg.verify_jacobi(), "W_1'(5) d=31 must satisfy Jacobi");
            alg
        }

        fn build_hamiltonian_h2_d31_full(m1: usize, m2: usize) -> DynamicLieAlgebra {
            assert_eq!(m1 + m2, 5, "Height sum m1 + m2 must equal 5 for d=31");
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
            assert!(alg.verify_jacobi(), "H(2; ({}, {}))_full d=31 must satisfy Jacobi", m1, m2);
            alg
        }

        fn min_basis_and_pair_ideal_dim_d31(alg: &DynamicLieAlgebra) -> usize {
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

            let mut seeds: Vec<u32> = Vec::with_capacity(496);
            for i in 0..31usize {
                seeds.push(1u32 << i);
                for j in (i + 1)..31usize {
                    seeds.push((1u32 << i) | (1u32 << j));
                }
            }

            let mut min_dim = 31usize;
            for seed in seeds {
                let mut basis = [0u32; 31];
                let mut rank = 0usize;
                let mut queue = [0u32; 31];
                let mut q_head = 0usize;
                let mut q_tail = 0usize;

                let mut x = seed;
                while x != 0 {
                    let p = x.trailing_zeros() as usize;
                    if basis[p] != 0 {
                        x ^= basis[p];
                    } else {
                        basis[p] = x;
                        rank += 1;
                        queue[q_tail] = seed;
                        q_tail += 1;
                        break;
                    }
                }

                while q_head < q_tail && rank < 31 {
                    let v = queue[q_head];
                    q_head += 1;
                    for g in 0..31usize {
                        let mut prod = 0u32;
                        let mut vv = v;
                        while vv != 0 {
                            let bit = vv.trailing_zeros() as usize;
                            vv &= vv - 1;
                            prod ^= adj[g][bit];
                        }
                        if prod != 0 {
                            let mut rem = prod;
                            while rem != 0 {
                                let p = rem.trailing_zeros() as usize;
                                if basis[p] != 0 {
                                    rem ^= basis[p];
                                } else {
                                    basis[p] = rem;
                                    rank += 1;
                                    queue[q_tail] = prod;
                                    q_tail += 1;
                                    break;
                                }
                            }
                        }
                    }
                }
                if rank > 0 && rank < min_dim {
                    min_dim = rank;
                }
            }
            min_dim
        }

        fn compute_exact_gl31_invariants(
            alg: &DynamicLieAlgebra,
        ) -> (usize, usize, usize, usize, usize) {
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

            let mut rref = vec![[0u64; 16]; 961];
            let mut pivot_mask = [0u64; 16];

            for i in 0..31usize {
                for j in (i + 1)..31usize {
                    let br_ij = adj[i][j];
                    for k in 0..31usize {
                        let mut row = [0u64; 16];
                        let mut mm = br_ij;
                        while mm != 0 {
                            let m = mm.trailing_zeros() as usize;
                            mm &= mm - 1;
                            let var = m * 31 + k;
                            row[var >> 6] ^= 1u64 << (var & 63);
                        }
                        for q in 0..31usize {
                            if (adj[q][j] >> k) & 1 != 0 {
                                let var = i * 31 + q;
                                row[var >> 6] ^= 1u64 << (var & 63);
                            }
                            if (adj[i][q] >> k) & 1 != 0 {
                                let var = j * 31 + q;
                                row[var >> 6] ^= 1u64 << (var & 63);
                            }
                        }

                        for w in 0..16usize {
                            while row[w] != 0 {
                                let b = row[w].trailing_zeros() as usize;
                                let col = (w << 6) + b;
                                if col >= 961 {
                                    row[w] &= !(1u64 << b);
                                    continue;
                                }
                                if (pivot_mask[w] >> b) & 1 != 0 {
                                    let prow = &rref[col];
                                    for z in w..16usize {
                                        row[z] ^= prow[z];
                                    }
                                } else {
                                    pivot_mask[w] |= 1u64 << b;
                                    rref[col] = row;
                                    for z in 0..16usize {
                                        row[z] = 0;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            for col in (0..961usize).rev() {
                let w = col >> 6;
                let b = col & 63;
                if (pivot_mask[w] >> b) & 1 != 0 {
                    let prow = rref[col];
                    for upper in 0..col {
                        let uw = upper >> 6;
                        let ub = upper & 63;
                        if (pivot_mask[uw] >> ub) & 1 != 0 && ((rref[upper][w] >> b) & 1 != 0) {
                            for z in w..16usize {
                                rref[upper][z] ^= prow[z];
                            }
                        }
                    }
                }
            }

            let mut der_basis: Vec<[u32; 31]> = Vec::new();
            for free_col in 0..961usize {
                let fw = free_col >> 6;
                let fb = free_col & 63;
                if (pivot_mask[fw] >> fb) & 1 == 0 {
                    let mut mat = [0u32; 31];
                    mat[free_col / 31] |= 1u32 << (free_col % 31);
                    for pcol in 0..free_col {
                        let pw = pcol >> 6;
                        let pb = pcol & 63;
                        if (pivot_mask[pw] >> pb) & 1 != 0 && ((rref[pcol][fw] >> fb) & 1 != 0) {
                            mat[pcol / 31] |= 1u32 << (pcol % 31);
                        }
                    }
                    der_basis.push(mat);
                }
            }

            let dim_der = der_basis.len();

            let mat_comm = |a: &[u32; 31], b: &[u32; 31]| -> [u32; 31] {
                let mut res = [0u32; 31];
                for p in 0..31usize {
                    let mut ba_p = 0u32;
                    let mut ap = a[p];
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        ba_p ^= b[q];
                    }
                    let mut ab_p = 0u32;
                    let mut bp = b[p];
                    while bp != 0 {
                        let q = bp.trailing_zeros() as usize;
                        bp &= bp - 1;
                        ab_p ^= a[q];
                    }
                    res[p] = ba_p ^ ab_p;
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

            let mut der1_rref: Vec<(usize, [u64; 16])> = Vec::new();
            let mut der1_mats: Vec<[u32; 31]> = Vec::new();
            for u in 0..dim_der {
                for v in (u + 1)..dim_der {
                    let comm = mat_comm(&der_basis[u], &der_basis[v]);
                    let mut vec = pack_mat(&comm);
                    for &(piv, ref prow) in &der1_rref {
                        if (vec[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..16usize {
                                vec[z] ^= prow[z];
                            }
                        }
                    }
                    let mut new_piv = None;
                    for z in 0..16usize {
                        if vec[z] != 0 {
                            new_piv = Some((z << 6) + (vec[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(p) = new_piv {
                        der1_rref.push((p, vec));
                        der1_mats.push(comm);
                    }
                }
            }
            let dim_der1 = der1_mats.len();

            let mut der2_rref: Vec<(usize, [u64; 16])> = Vec::new();
            for u in 0..dim_der1 {
                for v in (u + 1)..dim_der1 {
                    let comm = mat_comm(&der1_mats[u], &der1_mats[v]);
                    let mut vec = pack_mat(&comm);
                    for &(piv, ref prow) in &der2_rref {
                        if (vec[piv >> 6] >> (piv & 63)) & 1 != 0 {
                            for z in 0..16usize {
                                vec[z] ^= prow[z];
                            }
                        }
                    }
                    let mut new_piv = None;
                    for z in 0..16usize {
                        if vec[z] != 0 {
                            new_piv = Some((z << 6) + (vec[z].trailing_zeros() as usize));
                            break;
                        }
                    }
                    if let Some(p) = new_piv {
                        der2_rref.push((p, vec));
                    }
                }
            }
            let dim_der2 = der2_rref.len();

            let mut ad_sq = [[0u32; 31]; 31];
            for i in 0..31usize {
                let a = &adj[i];
                for p in 0..31usize {
                    let mut ap = a[p];
                    let mut r = 0u32;
                    while ap != 0 {
                        let q = ap.trailing_zeros() as usize;
                        ap &= ap - 1;
                        r ^= a[q];
                    }
                    ad_sq[i][p] = r;
                }
            }
            let mut gram_basis = [0u32; 31];
            let mut gram_rank = 0usize;
            let mut tr_sq_rank = 0usize;
            let mut gram1_basis = [0u32; 31];
            for i in 0..31usize {
                let mut row1 = 0u32;
                let mut row2 = 0u32;
                for j in 0..31usize {
                    let mut tr1 = 0u32;
                    let mut tr2 = 0u32;
                    for p in 0..31usize {
                        for q in 0..31usize {
                            if ((adj[i][p] >> q) & 1 != 0) && ((adj[j][q] >> p) & 1 != 0) {
                                tr1 ^= 1;
                            }
                            if ((ad_sq[i][p] >> q) & 1 != 0) && ((ad_sq[j][q] >> p) & 1 != 0) {
                                tr2 ^= 1;
                            }
                        }
                    }
                    if tr1 != 0 {
                        row1 |= 1u32 << j;
                    }
                    if tr2 != 0 {
                        row2 |= 1u32 << j;
                    }
                }
                let mut x1 = row1;
                while x1 != 0 {
                    let p = x1.trailing_zeros() as usize;
                    if gram1_basis[p] != 0 {
                        x1 ^= gram1_basis[p];
                    } else {
                        gram1_basis[p] = x1;
                        tr_sq_rank += 1;
                        break;
                    }
                }
                let mut x2 = row2;
                while x2 != 0 {
                    let p = x2.trailing_zeros() as usize;
                    if gram_basis[p] != 0 {
                        x2 ^= gram_basis[p];
                    } else {
                        gram_basis[p] = x2;
                        gram_rank += 1;
                        break;
                    }
                }
            }

            (dim_der, dim_der1, dim_der2, tr_sq_rank, gram_rank)
        }

        println!("\n============================================================");
        println!(" STAGE 9: EXACT GL_31 INVARIANTS ON W_1'(5) VS H(2;(1,4)) & H(2;(2,3))");
        println!("============================================================");

        let w1_5 = build_zassenhaus_w1_5_d31();
        let w1_5_h2 = CohomologySolverH2::solve(&w1_5);
        let w1_5_inv = compute_exact_gl31_invariants(&w1_5);
        println!(
            "  [REF] Base W_1'(5) -> H2={} (Z2={}) | Der=({}, Der1={}, Der2={}) | KillingRanks=({}, {})",
            w1_5_h2.dim_h2, w1_5_h2.dim_z2, w1_5_inv.0, w1_5_inv.1, w1_5_inv.2, w1_5_inv.3, w1_5_inv.4
        );

        let seeds = [
            ("H(2; (1,4))_full", 1usize, 4usize),
            ("H(2; (2,3))_full", 2usize, 3usize),
        ];

        let mut global_strata: std::collections::BTreeMap<
            (usize, usize, usize, usize, usize, usize, usize, usize),
            Vec<(String, u128)>,
        > = std::collections::BTreeMap::new();

        for &(label, m1, m2) in &seeds {
            let alg = build_hamiltonian_h2_d31_full(m1, m2);
            let h2_res = CohomologySolverH2::solve(&alg);
            let base_inv = compute_exact_gl31_invariants(&alg);
            println!(
                "  [SEED] {} -> H2={} (Z2={}) | Der=({}, Der1={}, Der2={}) | KillingRanks=({}, {})",
                label, h2_res.dim_h2, h2_res.dim_z2, base_inv.0, base_inv.1, base_inv.2, base_inv.3, base_inv.4
            );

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

            let perfect_hits: Vec<(u128, DynamicLieAlgebra)> = candidate_masks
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
                    if rank == 31 {
                        Some((mask, def_alg))
                    } else {
                        None
                    }
                })
                .collect();

            let audited: Vec<(
                u128,
                (usize, usize, usize, usize, usize, usize, usize, usize),
            )> = perfect_hits
                .par_iter()
                .map(|(mask, def_alg)| {
                    let min_id = min_basis_and_pair_ideal_dim_d31(def_alg);
                    let def_h2 = CohomologySolverH2::solve(def_alg);
                    let (d0, d1, d2, kr1, kr2) = compute_exact_gl31_invariants(def_alg);
                    (
                        *mask,
                        (def_h2.dim_h2, def_h2.dim_z2, min_id, d0, d1, d2, kr1, kr2),
                    )
                })
                .collect();

            for (mask, sig) in audited {
                println!(
                    "    [!] {} 0x{:X} -> H2={} (Z2={}) | MinIdeal={} | Der=({}, {}, {}) | KillingRanks=({}, {})",
                    label, mask, sig.0, sig.1, sig.2, sig.3, sig.4, sig.5, sig.6, sig.7
                );
                global_strata
                    .entry(sig)
                    .or_default()
                    .push((label.to_string(), mask));
            }
        }

        println!("  --- STAGE 9 BASIS-INDEPENDENT GL_31 STRATA SUMMARY ---");
        for (sig, hits) in &global_strata {
            println!(
                "    Stratum [H2={}, Z2={}, MinIdeal={}, Der=({}, {}, {}), Killing=({}, {})] -> {} hits (e.g. {} 0x{:X})",
                sig.0, sig.1, sig.2, sig.3, sig.4, sig.5, sig.6, sig.7, hits.len(), hits[0].0, hits[0].1
            );
        }
    }
