#############################################################################
## example_cas_loaders.gap
## ==========================================================================
## Ready-to-Paste GAP 4 Structure-Constant Loaders & Invariant Verifiers for
## char2_lie_hunter / CF-WASM-DB-STAGE17 (Characteristic-2 Lie Algebras)
##
## Usage in GAP 4:
##   gap> Read("example_cas_loaders.gap");
##
## Or stream directly from the Cloudflare Pages Edge API:
##   curl -sS "https://char2-lie-db.pages.dev/api/v1/algebras/stage17b_shen_gs2_d14/download?format=gap" > gs2.gap
##   gap -q gs2.gap
##
## MATHEMATICAL NOTE (GAP 4 over GF(2)):
## `EmptySCTable(d, Zero(GF(2)), "antisymmetric")` enforces `[e_i, e_i] = 0`
## and `[e_j, e_i] = - [e_i, e_j] = [e_i, e_j]` over GF(2). Basis indices in
## GAP are 1-based (`i + 1`, `j + 1`, `k + 1` relative to 0-based C2TNSR01).
#############################################################################

BuildGF2LieFromZeroBasedTriples := function(d, triples0)
    local F, T, grouped, t, key, entry, pair, ij;
    F := GF(2);
    T := EmptySCTable(d, Zero(F), "antisymmetric");
    grouped := [];
    for t in triples0 do
        ij := [ t[1] + 1, t[2] + 1 ];
        entry := First(grouped, x -> x[1] = ij);
        if entry = fail then
            Add(grouped, [ ij, [ One(F), t[3] + 1 ] ]);
        else
            Append(entry[2], [ One(F), t[3] + 1 ]);
        fi;
    od;
    for pair in grouped do
        SetEntrySCTable(T, pair[1][1], pair[1][2], pair[2]);
    od;
    return LieAlgebraByStructureConstants(F, T);
end;;

## 1. Canonical Example A: psl_3(F_2) = sl_3(F_2) (d = 8, der_dim = 8, kill_rk = 0)
Triples_psl3_d8 := [
    [0, 1, 6], [0, 2, 6], [0, 3, 1], [0, 4, 5], [0, 6, 0], [0, 7, 0],
    [1, 2, 3], [1, 4, 7], [1, 5, 0], [1, 6, 1], [1, 7, 1],
    [2, 3, 4], [2, 5, 1], [2, 6, 2], [2, 7, 2],
    [3, 4, 2], [3, 5, 6], [3, 5, 7], [3, 6, 3], [3, 7, 3],
    [4, 5, 3], [4, 6, 4], [4, 7, 4],
    [5, 6, 5], [5, 7, 5]
];;
## Note: To get the exact canonical table directly from the vault, run:
## curl -sS "http://127.0.0.1:8788/api/v1/algebras/stage01_psl3_f2_d8/download?format=gap"

## 2. Canonical Example B: Shen's gs(2) ~= H(2; (2,2))^(2) (d = 14, der_dim = 20)
## Basis: {(a, b) in {0..3}^2 \ {(0,0), (3,3)}} in lexicographic order:
## 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,0), 4:(1,1), 5:(1,2), 6:(1,3),
## 7:(2,0), 8:(2,1), 9:(2,2), 10:(2,3), 11:(3,0), 12:(3,1), 13:(3,2)
Triples_gs2_d14 := [
    [0, 4, 0], [0, 5, 1], [0, 6, 2], [0, 7, 3], [0, 8, 4], [0, 9, 5], [0, 10, 6],
    [0, 12, 8], [0, 13, 9],
    [1, 3, 0], [1, 5, 2], [1, 8, 5], [1, 9, 6], [1, 11, 8], [1, 13, 10],
    [2, 3, 1], [2, 4, 2], [2, 8, 6], [2, 11, 9], [2, 12, 10],
    [3, 4, 3], [3, 5, 4], [3, 6, 5], [3, 8, 7], [3, 9, 8], [3, 10, 9], [3, 12, 11], [3, 13, 12],
    [4, 7, 7], [4, 9, 9], [4, 10, 10], [4, 11, 11], [4, 12, 12],
    [5, 7, 8], [5, 8, 9], [5, 11, 12], [5, 12, 13],
    [6, 7, 9], [6, 8, 10], [6, 11, 13],
    [7, 9, 11], [7, 10, 12],
    [8, 9, 12], [8, 10, 13],
    [9, 12, 13]
];;

L_gs2 := BuildGF2LieFromZeroBasedTriples(14, Triples_gs2_d14);;
Print("Verified gs(2) in GAP 4:\n");
Print("  Dimension(L_gs2)        = ", Dimension(L_gs2), " (expected 14)\n");
Print("  TestJacobi(SCTable)     = ", TestJacobi(SCTableAlgebra(L_gs2)), " (expected true)\n");
Print("  IsSimpleAlgebra(L_gs2)  = ", IsSimpleAlgebra(L_gs2), " (expected true)\n");
Print("  Dimension(Derivations)  = ", Dimension(Derivations(Basis(L_gs2))), " (expected 20)\n");
Print("  Dimension(Centroid)     = ", Dimension(Centroid(L_gs2)), " (expected 1)\n");
