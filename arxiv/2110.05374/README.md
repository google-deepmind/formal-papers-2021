# Formalization of *When Janson meets McDiarmid* (`arXiv:2110.05374`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rui-Ray Zhang, *When Janson meets McDiarmid: Bounded difference inequalities under graph-dependence* (`arXiv:2110.05374v2`; compiled source `main1.tex`).

## Formalization Notes

Compiled source: `main1.tex` (`arXiv:2110.05374v2`).

### 1. Block definition and summation index when `m ∣ n` (Section 2.3, Corollary 2.9)

- **Location**: `main1.tex`, Section 2.3, Corollary 2.9, Eq. (8) (lines 691–696) and Eq. (9) (lines 698–705).
- **Note**: The paper defines `⌊n / m⌋` blocks
  `B_j := {k : (j - 1) m + 1 ≤ k ≤ j m}` for `j ∈ [⌊n / m⌋]`, and defines the final block by complement:
  `B_{⌈n / m⌉} := [n] \ ⋃_{j ∈ [⌊n / m⌋]} B_j`,
  while writing the edge sum in Eq. (8) over `i ∈ [⌊n / m⌋]` with terms `(∑_{j ∈ B_i ∪ B_{i + 1}} c_j)^2`.
  - When `m ∣ n` (with `n, m > 0`), `⌊n / m⌋ = ⌈n / m⌉ = n / m`. Thus the first `⌊n / m⌋` blocks already partition `[n]`, causing the second clause of Eq. (9) to overwrite `B_{n/m}` with `∅`, while the sum index `i = n / m` in Eq. (8) references an undefined block `B_{n/m + 1}` and sums over `n / m` edges instead of the `⌈n / m⌉ - 1 = n / m - 1` edges of the path graph on `⌈n / m⌉` blocks.
  - When `¬ m ∣ n`, `⌈n / m⌉ - 1 = ⌊n / m⌋` and all formulas agree literally (`mDepVarianceProxy_eq_of_not_dvd` in [LocalDependence.lean](Papers/arxiv_2110_05374/LocalDependence.lean)).
- **Formal witness**:
  - `Papers.arxiv_2110_05374.literalDivBlock_eq_empty_of_dvd` in [LocalDependence.lean](Papers/arxiv_2110_05374/LocalDependence.lean) proves that for all `0 < n`, `0 < m` with `m ∣ n`, `[n] \ ⋃_{j ∈ [1, n / m]} B_j = ∅` and `numBlocks n m - 1 ≠ n / m`.
  - `Papers.arxiv_2110_05374.literalDiv_variance_discrepancy_four_two` proves for `n = 4, m = 2` and uniform weights `c_k = 1` that the literal last-block weight `(∑_{k ∈ B_{⌈4/2⌉}} 1)^2 = 0`, whereas the path-graph variance denominator is `mDepVarianceProxy 4 2 (fun _ ↦ 1) = 20`, matching `(2 * 2 * 1)^2 * (4 / 2 - 1) + (2 * 1)^2 = 20`.
- **Formalization**: Following Remark 2.10 (line 732) and the path-grouping proof (lines 767–782), we partition `[n]` into `⌈n / m⌉ = numBlocks n m` consecutive blocks (`mDepBlock n m`), taking the edge sum over `⌈n / m⌉ - 1` adjacent block pairs (`mDepVarianceProxy n m c` in [BlockGrouping.lean](Papers/arxiv_2110_05374/BlockGrouping.lean)). This yields the exact equality `mDepVarianceProxy_eq_of_not_dvd` when `¬ m ∣ n`, the exact expression `(2mc)^2 (n/m - 1) + m^2 c^2` of Remark 2.10 (`mDep_uniform_bounded_differences_of_dvd`) when `m ∣ n`, and `mDep_bounded_differences_inequality` for all `n, m > 0`.

*(Harmless typographical notes in prose not affecting theorem statements: line 423 writes `F_k` for `S_k`, line 501 writes `w_i` for `w_k`, lines 541–542 write `w_i` for `w_k`, line 849 binds `v` twice in `{v ∈ V(G) : {u, v} ∈ E(G)}`, and line 1117 omits subtraction of the mean `E[f(X_{F_k})]` inside an intermediate exponent expression.)*

## Source & Attribution

- **Title**: *When Janson meets McDiarmid: Bounded difference inequalities under graph-dependence*
- **Author(s)**: Rui-Ray Zhang
- **Copyright**: Copyright © 2021 Rui-Ray Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05374 (`arXiv:2110.05374v2`); DOI: https://doi.org/10.1016/j.spl.2021.109272; *Statistics & Probability Letters*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, martingale-difference lemmas, concentration inequalities, concrete examples, and non-vacuity models in `Papers.arxiv_2110_05374` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external axiomatized theorems.

- **Compiled scope**: Formalizes 100% of the active mathematical definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and proofs in `main1.tex` up to `\end{document}` (line 2948), including Section 1 preliminaries (Hamming `c`-Lipschitz observables, McDiarmid's inequality, strong dependency graphs, Janson's inequality), Section 2.1 (forest and tree concentration, Remark 2.3), Section 2.2 (fractional forest covers, `D(G, c)`, forest-decomposable functions, sum corollary, Janson comparison in Remark 2.5, and Example 2.7 on `K_3 ⊔ 6 K_1`), Section 2.3 (`m`-dependence, block factors, Corollary 2.9, Remark 2.10), Section 3 (rooted topological ordering, fringe subtrees, McDiarmid's martingale MGF lemma, suffix conditional independence, Marton-type recursive coupling, martingale difference bounds), and Section 4 (vertex arboricity `a(G)` and fractional vertex arboricity `a_f(G)`).
- **Canonical carriers & hypotheses**: Built on `ProbabilityTheory.IsStrongDependencyGraph` (`PaperLib.Probability.Independence.DependencyGraph`), `ProbabilityTheory.HasBoundedDifferences` (`PaperLib.Probability.Concentration.BoundedDifferences`), `ProbabilityTheory.IsMDependent` (`PaperLib.Probability.Concentration.MDependent`), `SimpleGraph.IsFractionalColoring` / `fractionalChromaticNumber` (`PaperLib.Combinatorics.FractionalColoring`), `SimpleGraph.IsTree` / `IsAcyclic` / `IsTree.treeParent` (`PaperLib.Combinatorics.SimpleGraph.RootedTree`), and `Mathlib` probability/measure-theory libraries. The paper's Standard Borel / Polish product assumption (`Ω_i` Polish) is captured at full generality via `[StandardBorelSpace (α v)]` together with an explicit `[PolishSpace (α v)] [BorelSpace (α v)]` wrapper (`forest_bounded_differences_inequality_of_polishSpace`).
- **Formalization note**: One index-range discrepancy in Corollary 2.9 (Eq. (8)–(9)) when `m ∣ n` is documented with a compiling formal witness and exact repair in `## Formalization Notes`.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2110_05374` under `Papers/arxiv_2110_05374/`:

| Module | Summary & Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2110_05374/Defs.lean) | `IsHammingLipschitz`, `mcdiarmid_inequality`, `isStrongDependencyGraph_{top,induce,reindex}`, neighborhood bridges | Section 1 (Definition 1.1, Eq. (1); Theorem 1.2, Eq. (2); Definition 1.3), Section 3 |
| [ForestOrdering.lean](Papers/arxiv_2110_05374/ForestOrdering.lean) | `forestCompRoot`, `forestOrder`, `forestIsRoot`, `forestParentIdx`, `lt_of_forestParentIdx_eq_some` | Section 3 (Rooted and Ordered forest assumptions) |
| [FringeSubtree.lean](Papers/arxiv_2110_05374/FringeSubtree.lean) | `fringeSubtreeIdx`, `nonFringePrefixFinset`, `nonParentSuffixFinset`, Observations 1–2, `|E| + k = |V|`, `χ_f = 2` | Remark 2.3, Lemma 3.2 |
| [FractionalCover.lean](Papers/arxiv_2110_05374/FractionalCover.lean) | `IsFractionalIndepCover`, `IsFractionalForestCover`, `forestVarianceCost`, `forestDecompConst`, `IsForestDecomposable` | Section 2.2 (Theorem 2.4, Eq. (6); Remark 2.5) |
| [BlockGrouping.lean](Papers/arxiv_2110_05374/BlockGrouping.lean) | `IsPrefixSuffixMDependent`, `mDepGraph`, `IsBlockFactor`, `numBlocks`, `mDepBlock`, `mDepVarianceProxy`, `paulinVarianceProxy` | Section 2.3 (Definition 2.8, Eq. (9)) |
| [ExposureMartingale.lean](Papers/arxiv_2110_05374/ExposureMartingale.lean) | `suffixCondKernel`, `stepCondKernel`, `condExpPrefix`, essential-pair Hoeffding bound, `mcdiarmid_martingale_mgf_le_of_ae` | Section 3, Lemma 3.1 (Eq. (11)–(13)) |
| [MartonCoupling.lean](Papers/arxiv_2110_05374/MartonCoupling.lean) | `condDistrib_nonParentSuffix_ae_eq`, `condProb_nonParentSuffix_eq`, `martonCouplingMeasure`, `martonCoupling_fst_suffix_eq`, `condExpPrefix_sub_le_stepCost` | Section 3, Lemmas 3.2–3.4 (Eq. (14)–(15)) |
| [ForestConcentration.lean](Papers/arxiv_2110_05374/ForestConcentration.lean) | `forestVarianceProxy`, `tree_bounded_differences_inequality`, `forest_bounded_differences_inequality`, `mcdiarmid_of_forest_bot`, `path3CoupleObs_concentration_witness` | Section 2.1 (Theorem 2.1; Theorem 2.2, Eq. (4); Remark 2.3) |
| [DecomposableConcentration.lean](Papers/arxiv_2110_05374/DecomposableConcentration.lean) | `decomposable_bounded_differences_inequality`, `sum_bounded_differences_inequality`, `janson_concentration_inequality`, `exampleGraph` (`K_3 ⊔ 6 K_1`), `vertexArboricity`, `fractionalVertexArboricity` | Section 1 (Theorem 1.4, Eq. (3)), Section 2.2 (Theorem 2.4, Eq. (5)–(6); Corollary 2.6, Eq. (7); Example 2.7), Section 4 |
| [LocalDependence.lean](Papers/arxiv_2110_05374/LocalDependence.lean) | `mDep_bounded_differences_inequality`, `mDepVarianceProxy_eq_of_not_dvd`, `paulin_weakened_of_mDep`, `mDep_uniform_bounded_differences_of_dvd`, `blockFactor_bounded_differences_inequality`, `literalDiv_variance_discrepancy_four_two`, `movingSumBlockFactor_mDep_witness` | Section 2.3 (Corollary 2.9, Eq. (8)–(9); Remark 2.10, Eq. (10)) |
