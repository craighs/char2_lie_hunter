//! Library root for `char2_lie_hunter` (native & `wasm32-unknown-unknown` compatible).
//! Exports the zero-dependency binary catalog schema, matrix-free procedural
//! characteristic-2 Lie algebra dispatcher (`d <= 2048`), and live verifier.

extern crate self as char2_lie_hunter;

pub mod catalog_schema;
pub mod procedural_d64_catalog_dispatch;
pub mod wasm_verifier;
