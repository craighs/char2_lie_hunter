pub mod probe_json_cli;
pub mod theorem_e_d127;
pub mod theorem_f_d255_d511;
pub mod future_cloudflare_db_sync;
pub mod future_adj_qrg_sieve;
pub mod future_annulment_metabelian_sieve;
pub mod future_transvection_fwht_yb_sieve;
pub mod future_8paper_suite;

pub mod lie_genome_256;


pub mod anabelian_la2_sieve;
#[allow(dead_code)]
pub mod unified_lit_sieve;
// --- Workstreams 5 & 6: Extensible Catalog v2 & Lie DNA Marker ---
#[allow(dead_code)]
pub mod extensible_catalog_v2;
#[allow(unused_imports)]
pub use extensible_catalog_v2::lie_dna_marker;
// === BEGIN STAGE 16C MODULE ===
pub mod mb38_svect5_deform;
// === END STAGE 16C MODULE ===
// === BEGIN STAGE 16AB MODULES ===
pub mod prolong_and_skryabin_type23;
pub mod carrydiag_normal_form_audit;
// === END STAGE 16AB MODULES ===
// === BEGIN STAGE 15BCD MODULES ===
pub mod contragredient_and_outer_descent;
pub mod bizassenhaus_kap34_chevalley;
pub mod desuperized_lie_census;
// === END STAGE 15BCD MODULES ===
// === BEGIN STAGE 14C & 15A MODULES ===
pub mod super_galois_centroid;
pub mod char2_super_hunter_256;
// === END STAGE 14C & 15A MODULES ===
// === BEGIN STAGE 14A MODULE ===
pub mod procedural_d511_invariants;
// === END STAGE 14A MODULE ===
// === BEGIN STAGE 13 KAWASUMI & GALOIS MODULES ===
pub mod cochain_graded_h2;
pub mod gauge_orbit_dedup;
pub mod leavitt_procedural_lie;
pub mod carry_cocycle_stacking;
pub mod char2_lie_super_hunter;
pub mod galois_scalar_centroid;
// === END STAGE 13 KAWASUMI & GALOIS MODULES ===
pub mod dgrid_arbitrary_dim;
pub mod hasse_rational_sieve;
pub mod triality_fano_d63_d127;
pub mod char2_sieve_driver;
// File: src/main.rs

pub mod bit_matrix_dyn;
pub mod char2_engel_dedup;
pub mod cohomology_h2;
pub mod deform_driver;
pub mod deform_scale_d31;
pub mod filtered_ext_d31;
pub mod lie_invariants_dyn;
pub mod z2_graded_d31;
pub mod global_718_master_audit;
pub mod bglls_indigenous_desup;

use filtered_ext_d31::run_filtered_extension_audit;

fn main() {
    if std::env::args().any(|a| a == "--probe-json") {
        if let Err(err) = probe_json_cli::run_probe_json_stdin() {
            eprintln!("[PROBE-JSON-ERROR] {}", err);
            std::process::exit(1);
        }
        return;
    }

    // BEGIN_ANABELIAN_D31_MAIN_HOOK
    if std::env::args().any(|a| a == "--audit-anabelian-d31") {
        let fresh = std::env::args()
            .any(|a| a == "--anabelian-fresh" || a == "--anabelian-d31-fresh");
        if let Err(err) = anabelian_la2_sieve::run_anabelian_d31_cli(fresh) {
            eprintln!("[ANABELIAN-D31-ERROR] {}", err);
            std::process::exit(1);
        }
        std::process::exit(0);
    }
    // END_ANABELIAN_D31_MAIN_HOOK

    // [ANABELIAN-LA2-HOOK] Pure-Rust Witt-2 Bockstein & Pro-2 Slimness Audit
    if std::env::args().any(|a| a == "--audit-anabelian") {
        let cli_args: Vec<String> = std::env::args().collect();
        if let Err(err) = anabelian_la2_sieve::run_cli_audit_from_args(&cli_args) {
            eprintln!("[ANABELIAN-LA2-ERROR] {}", err);
            std::process::exit(1);
        }
        return;
    }

    if std::env::args().any(|a| a == "--audit-global-718") {
        global_718_master_audit::run_global_718_master_audit_cli();
        return;
    }
    if std::env::args().any(|a| a == "--audit-bglls-indigenous") {
        bglls_indigenous_desup::run_bglls_indigenous_spot_audit_cli();
        return;
    }
    if std::env::args().any(|a| a == "--audit-stage17-all") {
        let ok_a = global_718_master_audit::run_global_718_master_audit_nonfatal();
        let ok_b = bglls_indigenous_desup::run_bglls_indigenous_spot_audit_nonfatal();
        if !ok_a || !ok_b {
            std::process::exit(1);
        }
        return;
    }

    // === BEGIN STAGE 16C CLI DISPATCH ===
    {
        let stage16c_args: Vec<String> = std::env::args().collect();
        if stage16c_args.iter().any(|a| a == "--audit-mb38-svect5") {
            if let Err(e) = crate::mb38_svect5_deform::run_audit_mb38_svect5() {
                eprintln!("[Stage 16C --audit-mb38-svect5] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
    }
    // === END STAGE 16C CLI DISPATCH ===

    // === BEGIN STAGE 16AB CLI DISPATCH ===
    {
        let stage16_args: Vec<String> = std::env::args().collect();
        if stage16_args.iter().any(|a| a == "--audit-carrydiag-normal-forms") {
            if let Err(e) = crate::carrydiag_normal_form_audit::run_audit_carrydiag_normal_forms() {
                eprintln!("[Stage 16B --audit-carrydiag-normal-forms] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
        if stage16_args.iter().any(|a| a == "--audit-prolong-skryabin23") {
            if let Err(e) = crate::prolong_and_skryabin_type23::run_audit_prolong_skryabin23() {
                eprintln!("[Stage 16A --audit-prolong-skryabin23] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
        if stage16_args.iter().any(|a| a == "--audit-stage16-all") {
            if let Err(e) = crate::carrydiag_normal_form_audit::run_audit_carrydiag_normal_forms() {
                eprintln!("[Stage 16B --audit-carrydiag-normal-forms] ERROR: {}", e);
                std::process::exit(1);
            }
            if let Err(e) = crate::prolong_and_skryabin_type23::run_audit_prolong_skryabin23() {
                eprintln!("[Stage 16A --audit-prolong-skryabin23] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
    }
    // === END STAGE 16AB CLI DISPATCH ===

    // === BEGIN STAGE 15BCD CLI DISPATCH ===
    {
        let stage15_args: Vec<String> = std::env::args().collect();
        if stage15_args.iter().any(|a| a == "--audit-wk-outer-descent") {
            if let Err(e) = crate::contragredient_and_outer_descent::run_audit_wk_outer_descent() {
                eprintln!("[Stage 15B --audit-wk-outer-descent] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
        if stage15_args.iter().any(|a| a == "--audit-bizass-chevalley") {
            if let Err(e) = crate::bizassenhaus_kap34_chevalley::run_audit_bizass_chevalley() {
                eprintln!("[Stage 15C --audit-bizass-chevalley] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
        if stage15_args.iter().any(|a| a == "--audit-desuperized-lie") {
            if let Err(e) = crate::desuperized_lie_census::run_audit_desuperized_lie() {
                eprintln!("[Stage 15D --audit-desuperized-lie] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
        if stage15_args.iter().any(|a| a == "--audit-stage15-all") {
            if let Err(e) = crate::contragredient_and_outer_descent::run_audit_wk_outer_descent() {
                eprintln!("[Stage 15B --audit-wk-outer-descent] ERROR: {}", e);
                std::process::exit(1);
            }
            if let Err(e) = crate::bizassenhaus_kap34_chevalley::run_audit_bizass_chevalley() {
                eprintln!("[Stage 15C --audit-bizass-chevalley] ERROR: {}", e);
                std::process::exit(1);
            }
            if let Err(e) = crate::desuperized_lie_census::run_audit_desuperized_lie() {
                eprintln!("[Stage 15D --audit-desuperized-lie] ERROR: {}", e);
                std::process::exit(1);
            }
            return;
        }
    }
    // === END STAGE 15BCD CLI DISPATCH ===


    // === BEGIN STAGE 14C & 15A CLI DISPATCH ===
    {
        let stage14c_15a_args: Vec<String> = std::env::args().collect();
        if stage14c_15a_args.iter().any(|a| a == "--audit-super-galois") {
            match crate::super_galois_centroid::run_audit_super_galois() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-super-galois] {}", e); std::process::exit(1); }
            }
        }
        if stage14c_15a_args.iter().any(|a| a == "--audit-super-d127-d255") {
            match crate::char2_super_hunter_256::run_audit_super_d127_d255() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-super-d127-d255] {}", e); std::process::exit(1); }
            }
        }
    }
    // === END STAGE 14C & 15A CLI DISPATCH ===
    // === BEGIN STAGE 14A CLI DISPATCH ===
    if std::env::args().any(|a| a == "--audit-procedural-d511") {
        if let Err(e) = crate::procedural_d511_invariants::run_audit_procedural_d511() {
            eprintln!("[Stage 14A --audit-procedural-d511] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    // === END STAGE 14A CLI DISPATCH ===

    // === BEGIN STAGE 14B CLI DISPATCH ===
    {
        let stage14b_args: Vec<String> = std::env::args().collect();
        if stage14b_args.iter().any(|a| a == "--audit-super-d63") {
            match crate::char2_lie_super_hunter::run_audit_super_d63() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-super-d63] {}", e); std::process::exit(1); }
            }
        }
        if stage14b_args.iter().any(|a| a == "--audit-super") {
            match crate::char2_lie_super_hunter::run_audit_super() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-super] {}", e); std::process::exit(1); }
            }
        }
    }
    // === END STAGE 14B CLI DISPATCH ===
    // === BEGIN STAGE 13 CLI DISPATCH ===
    {
        let stage13_args: Vec<String> = std::env::args().collect();
        if stage13_args.iter().any(|a| a == "--audit-cochain-h2") {
            match crate::cochain_graded_h2::run_audit_cochain_h2() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-cochain-h2] {}", e); std::process::exit(1); }
            }
        }
        if stage13_args.iter().any(|a| a == "--audit-carry-stacking") {
            match crate::carry_cocycle_stacking::run_audit_carry_stacking() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-carry-stacking] {}", e); std::process::exit(1); }
            }
        }
        // [--audit-super handled in Stage 14B dispatch above]
        if stage13_args.iter().any(|a| a == "--audit-galois-centroid") {
            match crate::galois_scalar_centroid::run_audit_galois_centroid() {
                Ok(_) => std::process::exit(0),
                Err(e) => { eprintln!("[ERROR --audit-galois-centroid] {}", e); std::process::exit(1); }
            }
        }
    }
    // === END STAGE 13 CLI DISPATCH ===
    if std::env::args().any(|a| a == "--audit-hasse-sieve") {
        hasse_rational_sieve::run_phase1_hasse_sieve_audit();
        return;
    }
    if std::env::args().any(|a| a == "--audit-stage13f") {
        dgrid_arbitrary_dim::run_stage13f_full_89_and_6d_7d_8d_audit();
        return;
    }
    if std::env::args().any(|a| a == "--audit-stage13e-bridge") {
        dgrid_arbitrary_dim::run_stage13e_native_bitlie128_bridge();
        return;
    }
    if std::env::args().any(|a| a == "--audit-stage13e") {
        dgrid_arbitrary_dim::run_stage13e_alternating_and_bridge();
        return;
    }
    if std::env::args().any(|a| a == "--audit-4d-5d") {
        dgrid_arbitrary_dim::run_stage13d_4d_5d_census();
        return;
    }

    if std::env::args().any(|a| a == "--audit-dgrid") {
        dgrid_arbitrary_dim::run_dgrid_stage13_audit();
        return;
    }

    if std::env::args().any(|a| a == "--audit-fano-cocycle-d127") {
        if let Err(e) = theorem_e_d127::run_audit_fano_cocycle_d127() {
            eprintln!("[NO_INV d=127 Audit] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().any(|a| a == "--prove-theorem-f-d255-d511") {
        if let Err(e) = theorem_f_d255_d511::run_theorem_f_d255_d511_prover() {
            eprintln!("[Theorem F] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().any(|a| a == "--prove-theorem-e3-d127") {
        if let Err(e) = theorem_e_d127::run_theorem_e3_d127_prover() {
            eprintln!("[Theorem E3 d=127] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().any(|a| a == "--prove-theorem-e2-d127") {
        if let Err(e) = theorem_e_d127::run_theorem_e2_d127_prover() {
            eprintln!("[Theorem E2 d=127] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().any(|a| a == "--prove-theorem-e-d127") {
        if let Err(e) = theorem_e_d127::run_theorem_e_d127_prover() {
            eprintln!("[Theorem E d=127] ERROR: {}", e);
            std::process::exit(1);
        }
        return;
    }
    if std::env::args().any(|a| a == "--audit-triality-fano") {
        triality_fano_d63_d127::run_triality_fano_audit();
        return;
    }

    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--sync-future-cloudflare-db" || a == "--deploy-cloudflare-db") {
        if let Err(e) = future_cloudflare_db_sync::run_cli_cloudflare_db_sync(&args) {
            eprintln!("[STAGE18 CF SYNC ERROR] {}", e);
            std::process::exit(1);
        }
        return;
    }
    if args.iter().any(|a| a == "--audit-future-8paper") {
        if let Err(e) = future_8paper_suite::run_cli_future_8paper_audit(&args) {
            eprintln!("[STAGE18 ERROR] {}", e);
            std::process::exit(1);
        }
        return;
    }

    if args.len() > 1 && args[1] == "--audit-filtered" {
        let results = run_filtered_extension_audit();
        filtered_ext_d31::audit_canonical_16_strata_blocks();
        println!("=== Stage 11 Audit Complete ===");
        println!("Total simple filtered extensions (mu != 0) discovered: {}", results.len());
        for (i, res) in results.iter().enumerate() {
            println!(
                "  [{i}] {} + {} | dim(om,mu,gauge)=({},{},{}) | om=0x{:x}, mu=0x{:x} | Der={}, H2={}, Z2={}, ad=[{}..{}], brackets={}",
                res.seed_name,
                res.module_label,
                res.dim_omega,
                res.dim_mu,
                res.dim_gauge,
                res.omega_mask,
                res.mu_mask,
                res.dim_der,
                res.dim_h2,
                res.dim_z2,
                res.ad_rank_min,
                res.ad_rank_max,
                res.brackets.len()
            );
        }
    } else {
        println!("Usage: cargo run --release -- --audit-filtered");
        println!("Or run tests via: cargo test --release");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stage11_filtered_extensions() {
        let results = run_filtered_extension_audit();
        filtered_ext_d31::audit_canonical_16_strata_blocks();
        println!("Verified {} simple filtered extensions (mu != 0).", results.len());
    }
}
