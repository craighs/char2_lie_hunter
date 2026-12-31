//! Library root for `char2_lie_hunter` (native & `wasm32-unknown-unknown` compatible).
//! Exports the zero-dependency binary catalog schema, matrix-free procedural
//! characteristic-2 Lie algebra dispatcher (`d <= 2048`), and live verifier.

extern crate self as char2_lie_hunter;

pub mod catalog_schema;
pub mod procedural_d64_catalog_dispatch;
pub mod wasm_verifier;

// [CHAR2_KERNEL_WIRED_V1] Re-export canonical characteristic-2 kernel
pub use char2_kernel;

#[cfg(test)]
mod char2_kernel_smoke {
    #[test]
    fn verify_hunter_links_char2_kernel() {
        assert_eq!(char2_kernel::bitmat::gf2_rank(&[11, 6, 13, 0]), 2);
        assert_eq!(
            char2_kernel::bitmat::gf2_rank_words(&[vec![11, 1], vec![6, 0], vec![13, 1]]),
            2
        );
        assert_eq!(char2_kernel::hasse_schmidt::hs_action_laurent(-3, 1), (1, -4));
        assert!(char2_kernel::lie_stratum::assert_no_dense_tensor_ge_64(64).is_err());
    }
}
