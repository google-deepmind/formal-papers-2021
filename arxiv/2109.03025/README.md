# Linear equations for unordered data vectors in $[D]^k \to \mathbb{Z}^d$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Hofman and Jakub Różycki, *"Linear equations for unordered data vectors in $[D]^k\to{}Z^d$"* (`arXiv:2109.03025`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Linear equations for unordered data vectors in $[D]^k\to{}Z^d$*
- **Author(s)**: Piotr Hofman, Jakub Różycki
- **Copyright**: Copyright © 2022 Piotr Hofman, Jakub Różycki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03025 (`arXiv:2109.03025v2`, initially submitted September 2021; published in Logical Methods in Computer Science, Volume 18, Issue 4, December 12, 2022, `lmcs:8459`); DOI: https://doi.org/10.46298/lmcs-18(4:11)2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Formalized

All declarations live in `namespace Papers.arxiv_2109_03025` and are re-exported by `Papers/arxiv_2109_03025.lean`.

| Paper Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| **Theorem 2.1** (`thm:problem2`): `ℤ`-solvability is in `P` for fixed `k ≥ 1` | `thm_problem2` | `ComplexityEnc.lean` |
| **Theorem 2.2** (`thm:problem1`): `ℕ`-solvability is in `NEXP` (`NExp-Time`) for fixed `k ≥ 1` | `thm_problem1` | `Complexity.lean` |
| **Lemma 3.2** (`lem:red`): Logspace reduction from `ℤ`-solvability to hypergraph `ℤ`-sum | `lem_red` | `ComplexityEnc.lean` |
| **Theorem 3.4 / 9.1** (`thm:core`): Local subset-weight characterization of `ℤ-Sums(Eq(ℋ))` | `Hypergraph.thm_core`, `Hypergraph.dataVec_zSum_iff_locallyZSum`, `Hypergraph.th_simple_graphs` | `Construction.lean` |
| **Section 4** (Claim 4.1, Lemmas 4.4–4.7, `k = 2` graph theorem) | `Hypergraph.thm_core_graph` | `GraphCase.lean` |
| **Lemma 6.3, Theorem 6.5 & Corollary 6.6**: Kneser-graph reduction matrix invertibility | `kneserGraph_eigenvalue_ne_zero`, `cor_Kneser_rank`, `lem_main_matrix_injective`, `lem_main_matrix_rank`, `reductionMatrix_int_eq_zero` | `ReductionMatrix.lean` |
| **Theorem 8.2** (and Lemmas 7.5, 7.10, 8.5–8.9): Expressibility of simple hypergraphs | `Hypergraph.th_expressibility_with_simple` | `Expressibility.lean` |
| **Lemmas 9.2, 9.3, 9.5–9.8**: Raising and inductive hypergraph construction | `Hypergraph.lem_simple_graph_raising`, `Hypergraph.lem_simple_graph_raising_isSimple`, `Hypergraph.lem_simple_graph_raising_inZSums` | `Raising.lean`, `Construction.lean` |
| **Theorem 11.2 & Lemma 11.3** (`lem:Pottier`): Hybrid linear solution sets (Pottier's theorem) | `lem_Pottier`, `thm_Pottier` | `Pottier.lean` |
| **Lemma 11.5** (`lem:bound non rev`): Bound on nonreversible multiplicities in `ℤ^d` | `lem_bound_non_rev` | `Smoothing.lean` |
| **Lemma 11.9** (`lem:smoothing`): Smoothing of reversible data vectors | `lem_smoothing` | `Smoothing.lean` |
| **Lemma 11.10** (`lem:reversibility characterisation`): Reversibility via data projection | `lem_reversibility_characterisation` | `Smoothing.lean` |
| **Corollary 11.11** (`cor:fast test`): Nonreversibility testing is in `P` (uniformly in `k, d`) | `cor_fast_test` | `ComplexityEnc.lean` |
| **Lemma 11.12** (`lem:bounded data solutions`): Bounded nonreversible terms in `ℕ`-solutions | `lem_bounded_data_solutions` | `Smoothing.lean` |
| **Theorem 11.13** (`thm:prob2aux`): Decomposition into reversible `ℤ`-sums and bounded-support `ℕ`-sums | `thm_prob2aux`, `thm_prob2aux_zSums` | `Smoothing.lean` |
| **Examples 1.1, 1.2, 3.5** & non-vacuity witnesses | `ex11_mem_zSolvability`, `ex11_not_mem_nSolvability`, `ex12_mem_zSolvability`, `ex12_not_mem_zSolvability`, `ex12_tri_mem_nonrevProblem` | `Complexity.lean` |

### Supporting Polynomial-Time Solvers Proved Unconditionally

To prove **Theorem 2.1**, **Theorem 2.2**, and **Corollary 11.11** unconditionally under standard Lean axioms, this formalization includes self-contained polynomial-time solvers built on `Cslib` / `CslibFrontier` multi-tape Turing machine complexity (`Cslib.Complexity.P`, `Cslib.Complexity.NEXP`, `Cslib.Complexity.LogSpaceReducible`):

- **Integer linear systems in `P`** (`ModLattice.lean`, `ModLatticePoly.lean`, `IntLinearSolve.lean`): `intLinearSolvable_mem_P` proves `IntLinearSolvable ∈ Cslib.Complexity.P IntLinearSystem.enc` via Bareiss rational elimination (`CslibFrontier`) paired with modulo-`D` lower-triangular lattice reduction.
- **Rational linear programming in `P`** (`EllipsoidGeom.lean`, `EllipsoidPolytope.lean`, `EllipsoidLP.lean`, `EllipsoidLPPoly.lean`): `lpFeasibility_mem_P` proves `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem` via a fixed-precision Khachiyan ellipsoid algorithm with exact Loewner-order volume contraction.

## Formalization Notes

During formalization of `arXiv:2109.03025` (`main.tex`), two minor discrepancies in Section 11 of the source paper were identified and addressed while preserving every downstream theorem and complexity result unconditionally:

1. **Cardinality bound on period vectors in Lemma 11.3 (`lem:Pottier`, `main.tex`):**
   Lemma 11.3 states that the finite set of period vectors `P` of the homogeneous system `M x = 0` over `ℕ^m` (where `M` is a `d × m` integer matrix) satisfies the linear cardinality bound `|P| ≤ d · m` in addition to the entry norm bound on the base and period sets `B, P`. As formalized by the compiling counterexample `Papers.arxiv_2109_03025.lem_Pottier_card_periods_counterexample` (`Pottier.lean`), the cardinality bound `|P| ≤ d · m` does not hold in general: for `d = 1`, `m = 6`, `M = [1, 1, 1, -1, -1, -1]`, and `y = 0`, any generating set `P` of period vectors for `{x ∈ ℕ^6 | x_0 + x_1 + x_2 = x_3 + x_4 + x_5}` satisfies `9 ≤ P.card`, exceeding `d · m = 6` (similarly, for `d = 1`, `m = 4`, `M = [1, 1, -1, -1]`, the Hilbert basis consists of the four minimal nonzero vectors `e_0 + e_2, e_0 + e_3, e_1 + e_2, e_1 + e_3`). Notice that the proofs of Theorem 11.2, Lemma 11.5 (`lem_bound_non_rev`, which uses the `ℓ_∞` bound on the base set `B`), Lemma 11.12, Theorem 11.13, and Theorem 2.2 never use `|P| ≤ d · m`—only finiteness of `B` and `P` and the `ℓ_∞` norm bound are needed. Accordingly, `Papers.arxiv_2109_03025.lem_Pottier` proves the exact hybrid-linear representation of `natSolSet M y` with the `ℓ_∞` bound `familyInfNormNat B, P ≤ (matrixL1InfNorm M + infNorm y + 2) ^ (d + m)` (without the unused `|P| ≤ d · m` clause), and every subsequent result in Section 11 and Section 2 is proved faithfully as stated.

2. **Sign in the proof sketch of Corollary 11.11 (`cor:fast test`, `main.tex`):**
   The proof of Corollary 11.11 writes `∑_{i=1}^k a_i · 𝔓(y_i) = 𝔓(y)` where the intended condition from Lemma 11.10 (`lem:reversibility characterisation`) for reversibility of `y` is `-𝔓(y) ∈ ℚ_+-Sums(𝔓(I))`, i.e., `∑_{i=1}^k a_i · 𝔓(y_i) = -𝔓(y)` with `a_i ≥ 0`. Our LP construction `reversibilityLP` (`ComplexityEnc.lean`) uses the exact `-𝔓(y)` right-hand side required by `lem_reversibility_characterisation` and `isReversible_iff_ratNonneg`.

## Structure of the Worktree

```text
Papers/arxiv_2109_03025.lean          -- Root export module
Papers/arxiv_2109_03025/
  Defs.lean                           -- Data vectors, hypergraphs, subset weights, bridge
  ReductionMatrix.lean                -- Reduction matrices A_k and Kneser invertibility (Sec. 6)
  SimpleHypergraphs.lean              -- Simple hypergraphs and closure operations (Sec. 7-8)
  Expressibility.lean                 -- Expressibility theorem (Theorem 8.2)
  Raising.lean                        -- Raising lemmas (Lemmas 9.2 and 9.5)
  Construction.lean                   -- Inductive construction and Theorem 3.4 / 9.1 (thm_core)
  GraphCase.lean                      -- Direct k = 2 proof (Section 4)
  PottierCone.lean                    -- Cone geometry and minimal kernel bounds
  Pottier.lean                        -- Hybrid linear sets and Pottier's theorem (Sec. 11)
  Smoothing.lean                      -- Reversibility, smoothing, Lemma 11.12, Theorem 11.13
  ModLattice.lean                     -- Modulo-D lower-triangular lattice reduction
  ModLatticePoly.lean                 -- Polynomial-time certificates for ModLattice
  IntLinearSolve.lean                 -- Integer linear systems in P
  EllipsoidGeom.lean                  -- Ellipsoid volume contraction geometry
  EllipsoidPolytope.lean              -- LP polytope ball sandwiching
  EllipsoidLP.lean                    -- Khachiyan ellipsoid decider and correctness
  EllipsoidLPPoly.lean                -- Polynomial-time certificate for LPFeasibility ∈ P
  ComplexityEnc.lean                  -- Encodings, Lemma 3.2, Theorem 2.1, Corollary 11.11
  Complexity.lean                     -- Theorem 2.2 (NEXP) and concrete paper examples
  formalization.yaml                  -- Metadata (v0.4)
  README.md                           -- This file
```
