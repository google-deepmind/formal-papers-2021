# An Instance-optimal Algorithm for Bichromatic Rectangular Visibility

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Jean Cardinal, Justin Dallant, and John Iacono,
*An Instance-optimal Algorithm for Bichromatic Rectangular Visibility* (`arXiv:2106.05638`).

All definitions, lemmas, observations, corollaries, propositions, and theorems from
`main.tex` are formalized and proved unconditionally under
standard Lean axioms inside `namespace Papers.arxiv_2106_05638`, exported through
[Papers/arxiv_2106_05638.lean](Papers/arxiv_2106_05638/).

## Source & Attribution

- **Title**: *An Instance-optimal Algorithm for Bichromatic Rectangular Visibility*
- **Author(s)**: Jean Cardinal, Justin Dallant, John Iacono
- **Copyright**: Copyright © 2021 Jean Cardinal, Justin Dallant, John Iacono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.05638 (`arXiv:2106.05638v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- `Cslib` (`Cslib.Foundations.Control.Monad.Free`, `Cslib.Foundations.Complexity.Query`):
  `Cslib.FreeM` query monad, `Cslib.FreeM.eval`, `Cslib.FreeM.countQueries`, and `Cslib.FreeM.cost`
  for comparison-based (`CompAlg`) and linear-query (`LinCompAlg`) algorithms.
- `CslibFrontier` (`CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalCoercive`,
  `CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.Basis`):
  `MvPolynomial.CriticalSystem.exists_deformedPolynomial_critical_subseq_in_clopen`,
  `MvPolynomial.CriticalSystem.criticalLower_degree`, and `MvPolynomial.PurePower.QuotientAlgebra`
  (`normalBasis`, `NormalIndex`, `projection`, `relationIdeal`) used to give a self-contained proof
  of the Ben-Or open-component lower bound (`ben_or_open_bound`).
- `Mathlib`: finite sets, real analysis, convexity/logarithms, multivariate polynomials,
  analytic functions, and topology.

## Module Overview

| Module | Role |
| :--- | :--- |
| [Papers/arxiv_2106_05638.lean](Papers/arxiv_2106_05638/) | Top-level umbrella exporting all 24 submodules |
| [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) | Core point, box, visibility, safety, structural entropy, and computational-model definitions (`CompAlg`, `LinCompAlg`, `AlgCompTreeAlg`) |
| [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) | Symmetry transforms and geometric lemmas (`lemma_safe`, `lemma_force`, `lemma_shield`, `obs_subbox`, `obs_line_through_point`, `obs_domination_in_safe_box`) |
| [Conform.lean](Papers/arxiv_2106_05638/Conform.lean) | Conforming-subset invariance (`obs_conform_participates`, `obs_conform_safe`, `obs_conform`) |
| [Entropy.lean](Papers/arxiv_2106_05638/Entropy.lean) | Entropy bounds (`h_log_n_le_n_structuralEntropy`, `theorem_structuralEntropy_le_log_h`, `theorem_structuralEntropy_le_log_h_add_two`) |
| [Chips.lean](Papers/arxiv_2106_05638/Chips.lean) | Tree chip-distance bound (`lemma_chips`) and baseline `brutePairsAlg` / `pairsToPartAlg` reductions |
| [LowerBoundKD.lean](Papers/arxiv_2106_05638/LowerBoundKD.lean) | Red/blue kd-trees (`KDTree`), respectful leaf partition, and depth-entropy bound |
| [LowerBoundAdv.lean](Papers/arxiv_2106_05638/LowerBoundAdv.lean) | Adversary state machine (`AdvState`), energy potential, and query answering (`exists_runAdv`) |
| [LowerBound.lean](Papers/arxiv_2106_05638/LowerBound.lean) | Main order-oblivious lower bounds (`theorem_lower_bound_participating`, `theorem_lower_bound_pairs`, `cor_simple_lower_bound`) |
| [CompPrimitives.lean](Papers/arxiv_2106_05638/CompPrimitives.lean) | Comparison primitives, $O(n \log n)$ sorting, deduplication, binary search, and `liftCompToLin` |
| [SelectMedian.lean](Papers/arxiv_2106_05638/SelectMedian.lean) | Linear-time deterministic median-of-medians selection (`selectAxisM`, `partitionMedianM`) |
| [BatchRange.lean](Papers/arxiv_2106_05638/BatchRange.lean) | Chan's batched orthogonal range-emptiness algorithm (`batchRangeEmptinessM`) in $O(m \log r + r^3)$ comparisons |
| [DirectSweep.lean](Papers/arxiv_2106_05638/DirectSweep.lean) | Divide-and-conquer monotone-stack sweep invariants for rectangular visibility |
| [DirectPart.lean](Papers/arxiv_2106_05638/DirectPart.lean) | $O(m \log m)$ direct algorithm for reporting participating points (`directParticipatingM`) |
| [DirectAlgs.lean](Papers/arxiv_2106_05638/DirectAlgs.lean) | $O(m \log m + j)$ direct algorithm for reporting visible red-blue pairs (`directVisiblePairsM`) |
| [CrossSafetyTree.lean](Papers/arxiv_2106_05638/CrossSafetyTree.lean) | 8-orientation symmetries, `CrossSafetyTree` data structure, `lemma_relevant_points_suffice`, and query routines |
| [CrossSafetyQuery.lean](Papers/arxiv_2106_05638/CrossSafetyQuery.lean) | Node-level query proofs (`lemma_case_inside`, `queryCrossSafetyTreeM_spec`) |
| [CrossSafetyForest.lean](Papers/arxiv_2106_05638/CrossSafetyForest.lean) | $O(\sqrt{n}\log n)$ query bound (`theorem_query_cross_safety_tree`), `cor_ne_safety_test`, `lemma_cross_safety_tree_conform`, and 8-orientation `CrossSafetyForest` |
| [CKDTree.lean](Papers/arxiv_2106_05638/CKDTree.lean) | General hereditary $C$-kd-tree construction in $O(n(\mathcal{H}_C(S)+1))$ (`theorem_c_kd_tree`) |
| [CrossSafetyBuild.lean](Papers/arxiv_2106_05638/CrossSafetyBuild.lean) | 1D monochromatic slab preprocessing (`lemma_slab_preprocess`), `theorem_build_cross_safety_tree`, and `buildCrossSafetyForestM` |
| [MainAlgo.lean](Papers/arxiv_2106_05638/MainAlgo.lean) | Algorithm 1 (`mainAlgoM`), abstract `BoxSafetyOracle`, and `theorem_main_algo` |
| [UpperBound.lean](Papers/arxiv_2106_05638/UpperBound.lean) | Instance-optimal algorithms for Problems 1 and 2 (`theorem_instance_optimal_participating`, `theorem_instance_optimal_pairs`) |
| [BenOr.lean](Papers/arxiv_2106_05638/BenOr.lean) | Self-contained proof of Ben-Or's open-component bound for algebraic computation trees (`card_clopen_le_pow`, `ben_or_open_bound`) |
| [LinQueryAlg.lean](Papers/arxiv_2106_05638/LinQueryAlg.lean) | Family $D$ characterization (`IsInDWitness`, `participates_of_isInD`) and linear-time rank-specialized algorithm `linAlgForRank` |
| [Impossibility.lean](Papers/arxiv_2106_05638/Impossibility.lean) | Section 5 impossibility theorem (`proposition_impossibility_linear_queries`) and 4-point non-degenerate witness (`nondegenerate_bichromatic_witness`) |

## Mapping to `main.tex`

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2106_05638.*`) | Module |
| :--- | :--- | :--- |
| Def. 1 (`main.tex:146-154`): Order-oblivious instance-optimality | `CompAlg.IsCorrectParticipating`, `CompAlg.maxRuntimeParticipating`, `optParticipating`, `optPairs`, `IsInstanceOptimalParticipating`, `IsInstanceOptimalPairs` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Def. 2 (`main.tex:166-169`): Dominance, maximal/minimal | `Dominates`, `IsMaximalIn`, `IsMinimalIn` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Def. 3 (`main.tex:171-175`): Visible & participating points | `OpenSpanBox`, `VisibleIn`, `ParticipatesIn`, `participatingPoints`, `visibleRedBluePairs` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Problem 4 (`main.tex:178-180`): Reporting participating points | `CompAlg.IsCorrectParticipating`, `IsInstanceOptimalParticipating` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean), [UpperBound.lean](Papers/arxiv_2106_05638/UpperBound.lean) |
| Problem 5 (`main.tex:182-184`): Reporting visible red-blue pairs | `CompAlg.IsCorrectPairs`, `IsInstanceOptimalPairs` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean), [UpperBound.lean](Papers/arxiv_2106_05638/UpperBound.lean) |
| Def. 6 (`main.tex:188-190`): Quadrant minimal sets | `Quad`, `Quad.dominates`, `IsQuadMinimalIn`, `quadMinimalSet` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Def. 7 (`main.tex:208-214`): Box, $\mathrm{cross}(B)$, quadrants | `Box`, `Box.cross`, `Box.quadrant`, `Box.NoBoundaryPoints` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Def. 8 (`main.tex:232-242`): Cross-safe & safe boxes/subsets | `IsColorCrossSafe`, `IsCrossSafe`, `IsColorSafe`, `IsSafe`, `IsSafeSubset`, `IsCrossSafeSubset` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Def. 9 (`main.tex:246-250`): Respectful partition & $\mathcal{H}(S)$ | `IsPartitionOf`, `IsRespectfulPartition`, `partitionEntropy`, `structuralEntropy` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Theorem 10 (`thm:lower_bound`, `main.tex:253-255`) | `theorem_lower_bound_participating`, `theorem_lower_bound_pairs` | [LowerBound.lean](Papers/arxiv_2106_05638/LowerBound.lean) |
| Lemma 11 (`lemma:safe`, `main.tex:259-261`) | `lemma_safe` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Lemma 12 (`lemma:force`, `main.tex:266-268`) | `lemma_force` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Lemma 13 (`lemma:shield`, `main.tex:273-275`) | `lemma_shield` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Lemma 14 (`lemma:chips`, `main.tex:280-285`) | `lemma_chips` | [Chips.lean](Papers/arxiv_2106_05638/Chips.lean) |
| Corollary 15 (`cor:simple_lower_bound`, `main.tex:343-345`) | `cor_simple_lower_bound`, `h_log_n_le_n_structuralEntropy` | [LowerBound.lean](Papers/arxiv_2106_05638/LowerBound.lean), [Entropy.lean](Papers/arxiv_2106_05638/Entropy.lean) |
| Def. 16 (`main.tex:361-363`): Conforming subset | `ConformsWith` | [Defs.lean](Papers/arxiv_2106_05638/Defs.lean) |
| Observation 17 (`obs:conform`, `main.tex:364-366`) | `obs_conform`, `obs_conform_safe`, `obs_conform_participates` | [Conform.lean](Papers/arxiv_2106_05638/Conform.lean) |
| Observation 18 (`obs:subbox`, `main.tex:368-370`) | `obs_subbox`, `isColorSafe_of_subbox` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Algorithm 1 & Theorem 19 (`alg:main`, `thm:main_algo`, `main.tex:374-397`) | `BoxSafetyOracle`, `mainAlgoM`, `theorem_main_algo` | [MainAlgo.lean](Papers/arxiv_2106_05638/MainAlgo.lean) |
| Def. 20 (`main.tex:438-459`): Cross-safety tree $T_S$ | `PointBox`, `CrossSafetyTree`, `CrossSafetyTree.WellFormed`, `CrossSafetyTree.IsRelevant` | [CrossSafetyTree.lean](Papers/arxiv_2106_05638/CrossSafetyTree.lean) |
| Observation 21 (`obs:line-through-point`, `main.tex:475-478`) | `obs_line_through_point` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Observation 22 (`obs:domination-in-safe-box`, `main.tex:480-482`) | `obs_domination_in_safe_box` | [Geometry.lean](Papers/arxiv_2106_05638/Geometry.lean) |
| Lemma 23 (`lemma:relevant-points-suffice`, `main.tex:486-488`) | `lemma_relevant_points_suffice` | [CrossSafetyTree.lean](Papers/arxiv_2106_05638/CrossSafetyTree.lean) |
| Lemma 24 (`lemma:case-inside`, `main.tex:496-498`) | `queryInsideM`, `queryInsideM_countQueries_le`, `lemma_case_inside` | [CrossSafetyTree.lean](Papers/arxiv_2106_05638/CrossSafetyTree.lean), [CrossSafetyQuery.lean](Papers/arxiv_2106_05638/CrossSafetyQuery.lean) |
| Lemmas 25–27 (`lemma:case-interior-node`, `lemma:case-leaf-side`, `lemma:case-leaf-corner`, `main.tex:509-536`) | `queryCrossSafetyTreeM`, `findCornerLeafM`, `queryCrossSafetyTreeM_spec`, `findCornerLeafM_spec` | [CrossSafetyTree.lean](Papers/arxiv_2106_05638/CrossSafetyTree.lean), [CrossSafetyQuery.lean](Papers/arxiv_2106_05638/CrossSafetyQuery.lean), [CrossSafetyForest.lean](Papers/arxiv_2106_05638/CrossSafetyForest.lean) |
| Theorem 28 (`main.tex:539-541`): Querying $T_S$ | `theorem_query_cross_safety_tree`, `queryCrossSafetyTreeM_spec` | [CrossSafetyForest.lean](Papers/arxiv_2106_05638/CrossSafetyForest.lean), [CrossSafetyQuery.lean](Papers/arxiv_2106_05638/CrossSafetyQuery.lean) |
| Corollary 29 (`cor:ne-safety-test`, `main.tex:545-547`) | `neSafetyPhase1M`, `neSafetyPhase2M`, `cor_ne_safety_test`, `boxSafe_spec` | [CrossSafetyForest.lean](Papers/arxiv_2106_05638/CrossSafetyForest.lean) |
| Lemma 30 (`lemma:cross-safety-tree-conform`, `main.tex:556-558`) | `lemma_cross_safety_tree_conform`, `boxSafe_spec` | [CrossSafetyForest.lean](Papers/arxiv_2106_05638/CrossSafetyForest.lean) |
| Theorem 31 (`thm:C-kd-tree`, `main.tex:571-581`) | `CKDTree`, `buildCKDTreeM`, `theorem_c_kd_tree` | [CKDTree.lean](Papers/arxiv_2106_05638/CKDTree.lean) |
| Lemma 32 (`main.tex:602-604`): Monochromatic slab preprocessing | `buildSlabIdM`, `lemma_slab_preprocess` | [CrossSafetyBuild.lean](Papers/arxiv_2106_05638/CrossSafetyBuild.lean) |
| Theorem 33 (`main.tex:613-615`): Building $T_S$ in $O(n(\mathcal{H}(S)+1))$ | `buildCrossSafetyTreeM`, `theorem_build_cross_safety_tree`, `buildCrossSafetyForestM_spec` | [CrossSafetyBuild.lean](Papers/arxiv_2106_05638/CrossSafetyBuild.lean) |
| Theorem 34 (`main.tex:621-623`) & Problem 2 (`main.tex:351`) | `instanceOptimalParticipatingAlg`, `instanceOptimalParticipatingAlg_spec`, `theorem_instance_optimal_participating`, `instanceOptimalPairsAlg`, `theorem_instance_optimal_pairs` | [UpperBound.lean](Papers/arxiv_2106_05638/UpperBound.lean) |
| Theorem 35 (`main.tex:630-632`): $n(\mathcal{H}(S)+1) \in O(n \log h)$ | `theorem_structuralEntropy_le_log_h`, `theorem_structuralEntropy_le_log_h_add_two` | [Entropy.lean](Papers/arxiv_2106_05638/Entropy.lean) |
| Proposition 36 (`main.tex:679-684`): Impossibility with linear queries | `linAlgForRank`, `linAlgForRank_isCorrect`, `linAlgForRank_linear_on_D`, `ben_or_open_bound`, `proposition_impossibility_linear_queries` | [BenOr.lean](Papers/arxiv_2106_05638/BenOr.lean), [LinQueryAlg.lean](Papers/arxiv_2106_05638/LinQueryAlg.lean), [Impossibility.lean](Papers/arxiv_2106_05638/Impossibility.lean) |
| Joint non-vacuity witness | `nondegenerate_bichromatic_witness` | [Impossibility.lean](Papers/arxiv_2106_05638/Impossibility.lean) |

## Formalization Notes

- **Computational models (`Defs.lean`)**: Following Section 2 (`main.tex:158`), comparison-based
  algorithms (`CompAlg`) and linear-query algorithms (`LinCompAlg`) are represented as
  `Cslib.FreeM` decision trees whose query counts are measured via `Cslib.FreeM.countQueries`,
  augmented by input/output size (`+ n` for Problem 1, `+ n + |output|` for Problem 2) so that
  trivial $\Omega(n)$ and $\Omega(h)$ terms are accounted for directly. Algebraic computation trees
  (`AlgCompTree`, `AlgCompTreeAlg`) perform exact real arithmetic (`+`, `-`, `*`, `/`, with
  explicit nonzero-denominator well-definedness) and sign tests against `0`, matching Ben-Or
  (1983).
- **Quadrant minimal sets (`Defs.lean`, `main.tex:189`)**: In `main.tex:189`, the parenthetical
  comment remarks that the $\mathrm{SE}$-minimal set is the set of maximal points, whereas Figure 1
  (`fig:minimal-sets`) and Definition 8 (`main.tex:235`) consistently place the maximal points in
  the $\mathrm{SW}$-minimal set (points dominated by no other point). The formalization follows
  Figure 1 and Definition 8 (`Quad.dominates_sw_iff`), where `Quad.sw` corresponds to maximal
  points.
- **Preconditions in Corollary 29 (`CrossSafetyForest.lean`, `main.tex:545-547`)**: In
  `cor_ne_safety_test`, the query box is restricted to valid `PointBox n` (whose boundaries are
  point coordinates, as required in the comparison-based model) and includes the non-emptiness
  precondition `hBne : ∃ p ∈ S, (b.toBox σ).mem p`. This repairs an edge case in the proof of
  Corollary 29: when `B ∩ S = ∅`, testing whether `B` contains at least one red point returns
  `false` even though `IsColorCrossSafe` and `IsColorQuadSafe` hold vacuously. Requiring `hBne`
  does not weaken any downstream claim, as Algorithm 1 (`mainAlgoM`) and Lemma 30
  (`lemma_cross_safety_tree_conform`) only test non-empty bounding boxes.
- **Boundary case $h = 0$ in Theorem 35 (`Entropy.lean`, `main.tex:630-632`)**: When $h = 0$
  (monochromatic input), $\log_2 0 = 0$ in Lean while $n(\mathcal{H}(S)+1) = n$. We prove the exact
  $8 n \log_2 h$ bound (`theorem_structuralEntropy_le_log_h`) for every $h > 0$ (which
  automatically implies $h \ge 2$ by `card_participating_ne_one`) and an unconditional variant
  `theorem_structuralEntropy_le_log_h_add_two` with bound $8 n \log_2(h + 2)$ for all $h \ge 0$.
- **Diagonal orientation in Proposition 36 (`LinQueryAlg.lean`, `Impossibility.lean`, `main.tex:679-709`)**:
  Proposition 36 allows linear queries $x(p) - x(q) \ge y(p) - y(q)$ (equivalently
  $x(p) - y(p) \ge x(q) - y(q)$, constant on lines of slope $+1$), while the informal proof text
  places the family $D$ on three lines of slope $-1$. Applying the vertical reflection
  $(x, y) \mapsto (x, -y)$ maps $D$ and the staircase subfamily $D'$ to three lines of slope $+1$
  while preserving axis-aligned rectangular visibility, general position, and the exact linear
  query $x(p) - x(q) \ge y(p) - y(q)$ stated in Proposition 36.
- **Proof-block ordering in Section 4.3 (`main.tex:605-626`)**: In `main.tex`,
  the proof environments at lines 605–610, 616–618, and 624–626 appear one theorem after their
  corresponding statements (proving Theorem 28, Lemma 32, and Theorem 33, respectively). All four
  statements are proved cleanly in `CrossSafetyForest.lean`, `CrossSafetyBuild.lean`, and
  `UpperBound.lean`.
- **Self-contained Ben-Or bound (`BenOr.lean`)**: Rather than axiomatizing Ben-Or's (1983)
  topological lower bound, `ben_or_open_bound` is proved unconditionally under standard Lean axioms
  by reducing each open sign-consistent region to a bounded critical-point system via
  `CslibFrontier.Foundations.Analysis.MvPolynomial.CriticalCoercive` and
  `CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.Basis`.
