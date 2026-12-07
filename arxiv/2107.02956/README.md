# Fractional Homomorphism, Weisfeiler-Leman Invariance, and the Sherali-Adams Hierarchy for the Constraint Satisfaction Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Silvia Butti and Victor Dalmau, *"Fractional homomorphism,
Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint Satisfaction
Problem"* (`arXiv:2107.02956`). Every compiled theorem, lemma, corollary, claim, and remark in
`main.tex` is proved unconditionally under standard Lean axioms,
with four minor source-statement discrepancies documented with compiling counterexamples and
sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Fractional homomorphism, Weisfeiler-Leman invariance, and the Sherali-Adams hierarchy for the Constraint Satisfaction Problem*
- **Author(s)**: Silvia Butti, Victor Dalmau
- **Copyright**: Copyright © 2021 Silvia Butti, Victor Dalmau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02956 (`arXiv:2107.02956v1`); arXiv:2107.02956
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Walk`, `Matrix`,
  `doublyStochastic` (`isDoublyStochastic_iff_mem_mathlib`), `Multiset`, `Finset`, `Fintype`,
  `Equiv.Perm`, `LinearIndependent`.
- **`Cslib`**: `Cslib.Logic.IsPolymorphism` (reused directly in `IsSymPolymorphism` and the
  Kun et al. 2012 characterization `blpDecidesCSP_iff_hasSymPolymorphisms`).
- **`CslibFrontier`**: `Matrix.exists_int_nonneg_mulVec_eq` (from
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution`, used to extract positive
  integer-scaled rational solutions of `SA^1(A, B)` in `SheraliAdams1.lean` and of `BLP(A, B)`
  in `Applications.lean`).

## Module Structure

All declarations live in `namespace Papers.arxiv_2107_02956` and are re-exported by
`Papers/arxiv_2107_02956.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core relational structures, constraints, factor graphs, ftrees, tree decompositions, incidence and stochastic matrices, fractional isomorphism, iterated degree sequences, equitable partitions, `SA^k`, star transformation `A*_k`, `WLEquiv`, `BLP`, symmetric polymorphisms, and lifted polytope `P^k_L`. |
| `Indecomposable.lean` | Lemma `le:indecomposable` and `Theorem le:digraph` `(1) ↔ (3)`. |
| `IterDegree.lean` | `Theorem le:digraph` `(2) ↔ (3)` and `(1) ↔ (2)`. |
| `GraphEquiv.lean` | `Theorem le:digraph` `(1) ↔ (5)` for graphs and disjoint-union equitable partitions. |
| `HadamardIndep.lean` | Repaired Claim 4 (`cl:independent`) and literal counterexamples. |
| `FTreeBasic.lean` | Claim 5 (`cl:homproduct`) and ftree branch decomposition. |
| `FTreeGlue.lean` | Pointed ftree gluing and homomorphism-count multiplicativity. |
| `FTreeHom.lean` | Lemma `le:partitiontohom`, Claims 6–9, and Lemma `le:homtopartition`. |
| `DigraphThm.lean` | Full Theorem `le:digraph` (`theorem_digraph`, `theorem_digraph_graph`). |
| `StarSherali.lean` | `(SA5)` (`saSolution_sum_pConstr_eq_one`) and Lemma `le:starkSherali`. |
| `StarLevel1.lean` | Level-1 equivalence remark (`wlEquiv_one_iff_fractionalIso`). |
| `TreewidthFtree.lean` | Treewidth `< k` to star-ftree homomorphism count reduction. |
| `TreewidthHom.lean` | Claim 10 (`homCount_treewidth_iff_star_ftree`) and Lemma `le:homTreewidth`. |
| `SheraliAdams1.lean` | Rational `SA^1` extraction and Claims 1–3 (`sa1_implies_decomp_fin`). |
| `SheraliAdams.lean` | Theorem `thm:SA1`, loop-free `(5)`, Theorem `thm:SAk`, and literal counterexamples for empty labels and universal-`J`. |
| `AppendixA.lean` | Lemma `le:SAkrPk` interleaving `SA^k` and the lifted polytope `P^k`. |
| `Applications.lean` | Section 4 Corollary (plus literal counterexample), loop-free incomparability lemma, `SA^1 ↔ BLP`, Kun et al. (2012) `(3) ↔ (4)`, and Section 4 Application Lemma. |
| `Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses (`C_6` vs `C_3 ⊔ C_3`, `(Fin 2, ≤)`, `K_3` vs `K_2`, `P_3` vs `K_2`). |

## Claim Index

| Paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2107_02956.*`) |
| :--- | :--- |
| Lemma `le:starkSherali` (L294, L621–681) | `saFeasible_iff_star_sa1`, `saSolution_sum_pConstr_eq_one` |
| Theorem `le:digraph` (L332–347, L685–1052) | `theorem_digraph`, `theorem_digraph_graph` |
| Remark on `≡_1` vs fractional isomorphism (L354–356) | `wlEquiv_one_iff_fractionalIso` |
| Lemma `le:homTreewidth` (L358–365, L1056–1153) | `wlEquiv_iff_homCount_treewidth` |
| Theorem `thm:SAk` (L376–383) | `theorem_SAk` |
| Theorem `thm:SA1` (L388–403) | `theorem_SA1`, `theorem_SA1_loopFree` |
| Claims 1–3 (`cla:2`, Claim 2, `cla:3`; L480–527) | `sa1_implies_decomp_fin` |
| Section 4 Corollary (L533–535) | `saFeasible_iff_of_wlEquiv` |
| Section 4 Application Lemma (L547–555) | `csp_wl1_characterization` |
| Loop-Free Incomparability Lemma (L557) | `exists_loopFree_hom_and_csp_iff` |
| Kun et al. (2012) BLP vs symmetric polymorphisms (L544, L557) | `blpDecidesCSP_iff_hasSymPolymorphisms` |
| Appendix A Lemma `le:SAkrPk` (L589–619) | `saPolytope_imp_saFeasible`, `saFeasible_imp_saPolytope` |
| Appendix B Lemma `le:indecomposable` (L685–693) | `indecomposable_mulVec_const`, `indecomposable_matrix_row_col_const` |
| Claim 4 (`cl:independent`; L781–792) | `hadamard_exists_separating`, `hadamard_exists_linearIndependent` |
| Claim 5 (`cl:homproduct`; L865–873) | `homCountPointedConstraint_eq_zero_of_not_canMapTo`, `homCountPointedConstraint_eq_prod` |
| Lemma `le:partitiontohom` (L875–877) | `equitablePartition_homCountPointed_eq` |
| Lemma `le:homtopartition` (L908–916) | `homPartition_isEquitable` |
| Claims 6–9 (L940–1001) | `homPartition_claim6`, `homPartition_claim7`, `homPartition_claim8`, `homPartition_claim9` |
| Claim 10 (L1074–1080) | `homCount_treewidth_iff_star_ftree` |

## Formalization Notes

Four localized statements in `main.tex` (`arXiv:2107.02956`) are
not literally true as typeset; in each case, the paper's intended strengthening/correction is
proved unconditionally together with a compiling counterexample theorem under standard Lean
axioms:

1. **Theorem `thm:SA1`, items `(2)` and `(5)` (`main.tex:392-393, 400-401`)**:
   As stated, the matrix domination inequality `(2)` and loop-free equality `(5)` quantify over
   all labels `ℓ = (R, S) ∈ L`, including the empty coordinate set `S = ∅`. However, for
   `S = ∅`, `(X * M_A^{(R, ∅)})[b, c]` sums `X[b, a]` over all vertices `a ∈ A` not appearing
   in constraint `c`, so summing over `b ∈ B` gives `|A| - |{c}|`, whereas the right-hand side
   sums over `b ∈ B` to `|B|` (for `(2)`) or `|B| - |{c'}|` (for `(5)`), which fails whenever
   `|A| - |{c}| > |B|`. The compiling counterexample
   `Papers.arxiv_2107_02956.theorem_SA1_literal_emptyLabel_counterexample` exhibits loop-free
   undirected graphs `A = K_1 ⊔ K_1 ⊔ K_1 ⊔ K_2` and `B = K_2` with `A → B` and
   `SAFeasible 1 A B` for which both literal `(2)` and literal `(5)` fail at `ℓ = ((), ∅)`.
   Restricting to nonempty coordinate labels `ℓ.IsNonempty` (`S ≠ ∅`) restores the exact
   equivalences `Papers.arxiv_2107_02956.theorem_SA1` and
   `Papers.arxiv_2107_02956.theorem_SA1_loopFree`.

2. **Claim 3 (`cla:3`) and the universal-`J` construction (`main.tex:463-478, 500-502`)**:
   In the proof of `(1) → (4)` of Theorem `thm:SA1`, the index set `J` is defined universally
   over all triples `(R, T, a)` satisfying the coordinate-repetition compatibility condition,
   and `Q^1_j` / `Q^2_j` are asserted to partition the constraints of `X₁` and `X₂`. With this
   universal `J`, distinct triples sharing the same column multisets but different row couplings
   collapse onto the same `Q^1_j` block while remaining disjoint in `Q^2_j`, so `|C_{X₁}| < |C_{X₂}|`
   and `X₁`, `X₂` have no common equitable partition. The compiling counterexample
   `Papers.arxiv_2107_02956.claim3_literal_universalJ_counterexample` demonstrates this failure
   for `m = 2` on `Fin 2` via `T₁ = {![0, 0], ![1, 1]}` and `T₂ = {![0, 1], ![1, 0]}`. Indexing
   blocks by the actual constraints `c ∈ Constraint A` (using the integer-scaled `SA^1` multiset
   for each constraint) ensures disjointness of both `Q^1` and `Q^2` and yields the complete
   proof of `Papers.arxiv_2107_02956.sa1_implies_decomp_fin`.

3. **Section 4 Corollary (`main.tex:533-535`)**:
   The hypothesis is printed as `A ≡_k B` rather than `A ≡_k A'`. The compiling counterexample
   `Papers.arxiv_2107_02956.sec4_corollary_literal_counterexample` takes loop-free graphs
   `A = B = (Fin 2, ∅)` and `A' = K_2`, where `WLEquiv 1 A B` and `SAFeasible 1 A B` hold while
   `¬ SAFeasible 1 A' B`. Under the intended hypothesis `WLEquiv k A A'` (`k ≥ 1`), the
   equivalence is proved in `Papers.arxiv_2107_02956.saFeasible_iff_of_wlEquiv`.

4. **Claim 4 (`cl:independent`, `main.tex:781-792`)**:
   In part `(1)`, when `P_X = {i | ∀ a ∈ X, a_i ≠ 0}` is empty, the literal statement demands a
   vector `a ∈ X` vanishing on every coordinate `i ∉ P_X` (i.e. `0 ∈ X`), which fails even for
   nonempty Hadamard-closed families such as `X = {![1, 0], ![0, 1]}` (`n = 2`), witnessed by the
   compiling counterexample `Papers.arxiv_2107_02956.claim4_part1_literal_counterexample`.
   In part `(2)`, if some coordinate vanishes on every vector in `X`, `D_X` can still contain all
   irreflexive pairs while `X` spans strictly fewer than `n` dimensions, witnessed on
   `X = {![1, 0]}` (`n = 2`) by
   `Papers.arxiv_2107_02956.claim4_part2_literal_counterexample`. Adding `X.Nonempty` and
   `(posSupport X).Nonempty` in part `(1)` yields
   `Papers.arxiv_2107_02956.hadamard_exists_separating`, and assuming every coordinate is
   nonzero on some vector in `X` (`∀ i, ∃ a ∈ X, a i ≠ 0`) in part `(2)` yields
   `Papers.arxiv_2107_02956.hadamard_exists_linearIndependent`, which suffice for the proof of
   Lemma `le:homtopartition`.
