//! Phase B On-the-Fly Multi-CAS Exporter (`wasm32-unknown-unknown` & Native)
//! Generates downloadable SageMath (.sage), GAP4 (.g), Lean 4 (.lean),
//! LaTeX Specimen Card (.tex), and Canonical Zenodo JSON (.json) files directly
//! from an `AlgebraMeta` + `DecodedTensor`.

#![allow(dead_code)]

use crate::catalog_schema::{AlgebraMeta, DecodedTensor};
use crate::wasm_verifier::LiveAuditReport;
use std::fmt::Write;

/// Extract canonical sorted `(i, j, k)` non-zero F_2 triples from any `DecodedTensor`.
pub fn extract_triples_from_decoded(tensor: &DecodedTensor) -> Vec<(u16, u16, u16)> {
    let mut out = Vec::new();
    match tensor {
        DecodedTensor::ProceduralOnly => {}
        DecodedTensor::DenseBitPackedU32 {
            dimension,
            is_superalgebra,
            pair_masks,
            square_masks,
        } => {
            let d = *dimension;
            let mut idx = 0usize;
            for i in 0..d {
                for j in (i + 1)..d {
                    if let Some(&mask) = pair_masks.get(idx) {
                        for k in 0..d {
                            if (mask & (1u32 << k)) != 0 {
                                out.push((i, j, k));
                            }
                        }
                    }
                    idx += 1;
                }
            }
            if *is_superalgebra {
                for (i, &mask) in square_masks.iter().enumerate() {
                    for k in 0..d {
                        if (mask & (1u32 << k)) != 0 {
                            out.push((i as u16, i as u16, k));
                        }
                    }
                }
            }
        }
        DecodedTensor::SparseTriplesU16 { triples, .. } => {
            out.extend_from_slice(triples);
        }
    }
    out
}

/// 1. SageMath (.sage) Export Generator
pub fn export_sagemath(meta: &AlgebraMeta, tensor: &DecodedTensor) -> String {
    let triples = extract_triples_from_decoded(tensor);
    let sha_hex = LiveAuditReport::to_hex(&meta.sha256);
    let mut s = String::with_capacity(4096);

    let _ = writeln!(s, "# ==========================================================================");
    let _ = writeln!(s, "# char2_lie_hunter :: SageMath Verification Script");
    let _ = writeln!(s, "# Algebra ID : {}", meta.id);
    if !meta.aliases.is_empty() {
        let _ = writeln!(s, "# Aliases    : {}", meta.aliases.join(", "));
    }
    let _ = writeln!(s, "# Stage      : {}{} | Family: {}", meta.stage, meta.sub_stage, meta.family);
    let _ = writeln!(s, "# Dimension  : {} (Superalgebra: {})", meta.dimension, meta.is_superalgebra);
    let _ = writeln!(s, "# Invariants : Stratum={} | dim Der(L)={} | dim H^1={} | dim H^2={}",
        meta.stratum_id, meta.derivation_dim, meta.h1_dim, meta.h2_dim);
    let _ = writeln!(s, "# SHA-256    : {}", sha_hex);
    let _ = writeln!(s, "# ==========================================================================\n");
    let _ = writeln!(s, "F = GF(2)");
    let _ = writeln!(s, "d = {}", meta.dimension);
    let _ = writeln!(s, "names = [f'e{{i}}' for i in range(d)]");
    let _ = writeln!(s, "sc_dict = {{}}");

    if triples.is_empty() {
        let _ = writeln!(s, "# NOTE: Procedural / high-dimension census entry (source: {})", meta.source_file);
    } else {
        let mut grouped: std::collections::BTreeMap<(u16, u16), Vec<u16>> = std::collections::BTreeMap::new();
        for (i, j, k) in triples {
            grouped.entry((i, j)).or_default().push(k);
        }
        for ((i, j), ks) in grouped {
            let terms: Vec<String> = ks.iter().map(|k| format!("'e{}': F(1)", k)).collect();
            let _ = writeln!(s, "sc_dict[('e{}', 'e{}')] = {{{}}}", i, j, terms.join(", "));
        }
        if !meta.is_superalgebra {
            let _ = writeln!(s, "\nL = LieAlgebra(F, sc_dict, names=names)");
            let _ = writeln!(s, "print('Constructed char-2 Lie algebra:', L)");
            let _ = writeln!(s, "print('Dimension:', L.dimension())");
            let _ = writeln!(s, "print('Derived series length / perfect check:', L.derived_subalgebra().dimension() == d)");
        }
    }
    s
}

/// 2. GAP4 / MeatAxe (.g) Export Generator
pub fn export_gap4(meta: &AlgebraMeta, tensor: &DecodedTensor) -> String {
    let triples = extract_triples_from_decoded(tensor);
    let sha_hex = LiveAuditReport::to_hex(&meta.sha256);
    let mut s = String::with_capacity(4096);

    let _ = writeln!(s, "# ==========================================================================");
    let _ = writeln!(s, "# char2_lie_hunter :: GAP4 / MeatAxe Structure Constant Table");
    let _ = writeln!(s, "# Algebra ID : {} (Stage {}{}, d={})", meta.id, meta.stage, meta.sub_stage, meta.dimension);
    let _ = writeln!(s, "# SHA-256    : {}", sha_hex);
    let _ = writeln!(s, "# ==========================================================================\n");
    let _ = writeln!(s, "d := {};;", meta.dimension);
    let _ = writeln!(s, "T := EmptySCTable( d, Zero(GF(2)), \"antisymmetric\" );;");

    let mut grouped: std::collections::BTreeMap<(u16, u16), Vec<u16>> = std::collections::BTreeMap::new();
    for (i, j, k) in triples {
        grouped.entry((i, j)).or_default().push(k);
    }
    for ((i, j), ks) in grouped {
        // GAP uses 1-based indexing and [coeff1, basis1, coeff2, basis2, ...]
        let entries: Vec<String> = ks.iter().map(|k| format!("One(GF(2)), {}", k + 1)).collect();
        let _ = writeln!(s, "SetEntrySCTable( T, {}, {}, [ {} ] );;", i + 1, j + 1, entries.join(", "));
    }
    let _ = writeln!(s, "\nL := LieAlgebraByStructureConstants( GF(2), T );;");
    let _ = writeln!(s, "Print(\"Loaded char-2 Lie algebra \", \"{}\", \" of dimension \", Dimension(L), \"\\n\");", meta.id);
    let _ = writeln!(s, "Print(\"IsLieDerivedSubalgebraPerfect: \", Dimension(LieDerivedSubalgebra(L)) = d, \"\\n\");");
    s
}

/// 3. Lean 4 (.lean) Formal Structure Constant Specification
pub fn export_lean4(meta: &AlgebraMeta, tensor: &DecodedTensor) -> String {
    let triples = extract_triples_from_decoded(tensor);
    let sha_hex = LiveAuditReport::to_hex(&meta.sha256);
    let safe_ident: String = meta
        .id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();

    let mut s = String::with_capacity(4096);
    let _ = writeln!(s, "/-!");
    let _ = writeln!(s, "  char2_lie_hunter :: Lean 4 Basis Structure Specification");
    let _ = writeln!(s, "  Algebra ID : {}", meta.id);
    let _ = writeln!(s, "  Stage      : {}{} | Family: {}", meta.stage, meta.sub_stage, meta.family);
    let _ = writeln!(s, "  Dimension  : {} | SHA-256: {}", meta.dimension, sha_hex);
    let _ = writeln!(s, "-/\n");
    let _ = writeln!(s, "namespace Char2LieHunter.{}", safe_ident);
    let _ = writeln!(s, "def dimension : Nat := {}", meta.dimension);
    let _ = writeln!(s, "def stage : Nat := {}", meta.stage);
    let _ = writeln!(s, "def isSuperalgebra : Bool := {}", meta.is_superalgebra);
    let _ = writeln!(s, "def derivationDim : Nat := {}", meta.derivation_dim);
    let _ = writeln!(s, "def h2Dim : Nat := {}", meta.h2_dim);
    let _ = writeln!(s, "\n/-- Non-zero F_2 structure constant triples (i, j, k) with [e_i, e_j] -> e_k -/");
    let _ = writeln!(s, "def nonZeroBrackets : List (Nat × Nat × Nat) := [");
    for (idx, (i, j, k)) in triples.iter().enumerate() {
        let sep = if idx + 1 < triples.len() { "," } else { "" };
        let _ = writeln!(s, "  ({}, {}, {}){}", i, j, k, sep);
    }
    let _ = writeln!(s, "]");
    let _ = writeln!(s, "end Char2LieHunter.{}", safe_ident);
    s
}

/// 4. LaTeX (.tex) Specimen Card
pub fn export_latex_card(meta: &AlgebraMeta, audit: &LiveAuditReport) -> String {
    let mut s = String::with_capacity(2048);
    let escaped_id = meta.id.replace('_', "\\_");
    let escaped_fam = meta.family.replace('_', "\\_");
    let escaped_src = meta.source_file.replace('_', "\\_");

    let _ = writeln!(s, "% char2_lie_hunter :: LaTeX Specimen Card for {}", meta.id);
    let _ = writeln!(s, "\\begin{{table}}[htbp]");
    let _ = writeln!(s, "\\centering");
    let _ = writeln!(s, "\\caption{{Characteristic-2 Simple Lie Specimen: \\texttt{{{}}}}}", escaped_id);
    let _ = writeln!(s, "\\begin{{tabular}}{{ll}}");
    let _ = writeln!(s, "\\hline");
    let _ = writeln!(s, "\\textbf{{Property}} & \\textbf{{Certified Value}} \\\\");
    let _ = writeln!(s, "\\hline");
    let _ = writeln!(s, "Canonical ID & \\texttt{{{}}} \\\\", escaped_id);
    let _ = writeln!(s, "Discovery Stage & Stage {}{} (\\texttt{{{}}}) \\\\", meta.stage, meta.sub_stage, escaped_src);
    let _ = writeln!(s, "Family / Mechanism & \\texttt{{{}}} \\\\", escaped_fam);
    let _ = writeln!(s, "Dimension $d$ & ${}$ ($\\bar{{0}}: {}, \\bar{{1}}: {}$) \\\\", meta.dimension, meta.even_dim, meta.odd_dim);
    let _ = writeln!(s, "Invariant Stratum & ${}$ \\\\", meta.stratum_id);
    let _ = writeln!(s, "Cohomology $(\\dim \\mathfrak{{der}}, \\dim H^1, \\dim H^2)$ & $({}, {}, {})$ \\\\", meta.derivation_dim, meta.h1_dim, meta.h2_dim);
    let _ = writeln!(s, "Non-Zero $\\mathbb{{F}}_2$ Brackets & ${}$ \\\\", meta.nnz_brackets);
    let _ = writeln!(s, "Jacobi Triples Verified & ${}$ (Violations: ${}$) \\\\", audit.jacobi_triples_checked, audit.jacobi_violations);
    let _ = writeln!(s, "Derived Ideal $\\dim [L,L]$ & ${}$ (Center $\\dim Z(L) = {}$) \\\\", audit.derived_dim, audit.center_dim);
    let _ = writeln!(s, "SHA-256 Fingerprint & \\texttt{{{}...}} \\\\", &audit.sha256_hex[..24]);
    let _ = writeln!(s, "\\hline");
    let _ = writeln!(s, "\\end{{tabular}}");
    let _ = writeln!(s, "\\end{{table}}");
    s
}

/// 5. Canonical Zenodo JSON (.json) Export Generator
pub fn export_zenodo_json(meta: &AlgebraMeta, tensor: &DecodedTensor, audit: &LiveAuditReport) -> String {
    let triples = extract_triples_from_decoded(tensor);
    let mut s = String::with_capacity(4096);
    let _ = writeln!(s, "{{");
    let _ = writeln!(s, "  \"id\": {:?},", meta.id);
    let _ = write!(s, "  \"aliases\": [");
    for (idx, alias) in meta.aliases.iter().enumerate() {
        if idx > 0 {
            let _ = write!(s, ", ");
        }
        let _ = write!(s, "{:?}", alias);
    }
    let _ = writeln!(s, "],");
    let _ = writeln!(s, "  \"source_file\": {:?},", meta.source_file);
    let _ = writeln!(s, "  \"stage\": {},", meta.stage);
    let _ = writeln!(s, "  \"sub_stage\": {:?},", meta.sub_stage);
    let _ = writeln!(s, "  \"dimension\": {},", meta.dimension);
    let _ = writeln!(s, "  \"even_dim\": {},", meta.even_dim);
    let _ = writeln!(s, "  \"odd_dim\": {},", meta.odd_dim);
    let _ = writeln!(s, "  \"is_superalgebra\": {},", meta.is_superalgebra);
    let _ = writeln!(s, "  \"is_simple\": {},", meta.is_simple);
    let _ = writeln!(s, "  \"family\": {:?},", meta.family);
    let _ = writeln!(s, "  \"stratum_id\": {},", meta.stratum_id);
    let _ = writeln!(s, "  \"invariants\": {{");
    let _ = writeln!(s, "    \"derivation_dim\": {},", meta.derivation_dim);
    let _ = writeln!(s, "    \"h1_dim\": {},", meta.h1_dim);
    let _ = writeln!(s, "    \"h2_dim\": {},", meta.h2_dim);
    let _ = writeln!(s, "    \"h3_dim\": {},", meta.h3_dim);
    let _ = writeln!(s, "    \"killing_radical_dim\": {},", meta.killing_radical_dim);
    let _ = writeln!(s, "    \"centroid_dim\": {},", meta.centroid_dim);
    let _ = writeln!(s, "    \"derived_dim\": {},", audit.derived_dim);
    let _ = writeln!(s, "    \"center_dim\": {}", audit.center_dim);
    let _ = writeln!(s, "  }},");
    let _ = writeln!(s, "  \"sha256\": {:?},", audit.sha256_hex);
    let _ = writeln!(s, "  \"nnz_brackets\": {},", triples.len());
    let _ = write!(s, "  \"brackets\": [");
    for (idx, (i, j, k)) in triples.iter().enumerate() {
        if idx > 0 {
            let _ = write!(s, ",");
        }
        let _ = write!(s, "[{},{},{}]", i, j, k);
    }
    let _ = writeln!(s, "]");
    let _ = writeln!(s, "}}");
    s
}
