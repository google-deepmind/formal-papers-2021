# Formalization of *Interval constraint programming for globally solving catalog-based categorical optimization* (`arXiv:2104.03652v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Charlie Vanaret's paper *Interval constraint programming for globally solving catalog-based categorical optimization* (`arXiv:2104.03652v5`, compiled from `Vanaret.tex` strictly through `\end{document}` at line 901; DOI `10.1007/s10898-023-01362-0`).

Every sound definition, theorem, lemma, algorithm invariant, and numerical trace in the paper—along with a proved counterexample and sharp repair for the minor algebraic simplification mistake in Appendix A.2 (see [Formalization Notes](#formalization-notes))—is formalized in `Papers/arxiv_2104_03652/` and its supporting interval-contractor modules in `PaperLib/Optimization/IntervalContractor/` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

## Source & Attribution

- **Title**: *Interval constraint programming for globally solving catalog-based categorical optimization*
- **Author(s)**: Charlie Vanaret
- **Copyright**: Copyright © 2021 Charlie Vanaret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.03652 (`arXiv:2104.03652v5`); DOI: https://doi.org/10.1007/s10898-023-01362-0
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Minor source simplification slip in Appendix A.2 (`Vanaret.tex:876, 880, 884`, Eq. 12, `arXiv:2104.03652v5`)**: In Appendix A.2 ("Binary decision variables"), substituting the simplex constraint `b₂ = 1 - b₀ - b₁` (in 0-indexed coordinates, matching paper `b₃ = 1 - b₁ - b₂`) into the objective `(-b₀ + 0.5 b₁ + 0.6 b₂)^2 - 5 (0.1 b₀ + 0.2 b₁ - 0.2 b₂)` algebraically simplifies to `(-1.6 b₀ - 0.1 b₁ + 0.6)^2 - 5 (0.3 b₀ + 0.4 b₁ - 0.2)`, whose natural interval evaluation on `b₀, b₁ ∈ [0, 1]` is `[-2.5, 2.21]`. However, inside Eq. 12 (`Vanaret.tex:873-882`), `Vanaret.tex:876` prints `(-0.7 b₀ - 0.1 b₁ + 0.6)^2 - 5 (0.3 b₀ + 0.4 b₁ - 0.2)`, yielding the interval enclosure `[-2.5, 1.36]` (`Vanaret.tex:880`) and asserting at `Vanaret.tex:884` that its upper bound `1.36` coincides with the global optimum. Both the disproof of the printed algebraic identity/enclosure claim (`Papers.arxiv_2104_03652.appendixA_factorized_paper_claim_false`) and the sharp interval enclosure repair (`Papers.arxiv_2104_03652.appendixA_factorized_sharp_repair`, proving `[-2.5, 2.21]`) are formalized under standard Lean axioms in [`Overestimation.lean`](Papers/arxiv_2104_03652/Overestimation.lean).

## Module Map

### Supporting General Theory (`PaperLib`)

- [`PaperLib/Optimization/IntervalContractor/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntervalContractor/Basic.lean) — Finite-set box hulls (`Interval.boxHull`), Galois universal property, convexity and strict infinite relaxation in `ι → ℝ`, Cartesian box products, midpoints (`NonemptyInterval.boxMidpoint`), coordinate bisection (`NonemptyInterval.bisectCoord`), Chabert–Jaulin contractors (`Optimization.IsContractor`), OBBT (`Optimization.obbtContractor`), and optimal finite-set hull contractors (`Optimization.finsetHullContractor`).
- [`PaperLib/Optimization/IntervalContractor/IntervalArith.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntervalContractor/IntervalArith.lean) — Closed real interval endpoint operations, interval multiplication/squaring/cubing, signed cube-root order equivalences (reusing `Mathlib.Algebra.Order.Interval.Basic` arithmetic and `Real.signedCbrt`), and sound elementary backward projection operators (`projAddLeft`, `projSubLeft`, `projMulRight`, `projSq`, `projCube`, `projLe`, `projIcc`).
- [`PaperLib/Optimization/IntervalContractor/Propagation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntervalContractor/Propagation.lean) — Arithmetic syntax trees (`Optimization.IntervalExpr`), bottom-up interval evaluation, top-down `HC4Revise` propagation, scope locality, cylindrical lifts, and awake-set fixed-point termination.

### Paper Formalization (`Papers/arxiv_2104_03652`)

- [`Papers/arxiv_2104_03652.lean`](Papers/arxiv_2104_03652/) — Root module re-exporting all eleven paper formalization modules inside `namespace Papers.arxiv_2104_03652`.
- [`Papers/arxiv_2104_03652/Defs.lean`](Papers/arxiv_2104_03652/Defs.lean) — `MixedCategoricalProblem`, `DiscreteCatalogProblem`, `multiCatalog`, `IsPrunedByBound`, `clutch`, `clutchProd`, `clutchLoop`, `FrameworkState`, `FrameworkStrategies`, `frameworkStep`, `frameworkRun`, and `FrameworkReachable`.
- [`Papers/arxiv_2104_03652/StrategyRules.lean`](Papers/arxiv_2104_03652/StrategyRules.lean) — Specifications `IsQueueExtractor`, `IsChildInserter`, `IsLowerBoundRule`, `IsDynamicFilterRule`, `IsUpperBoundRule`, `IsBranchRule`, canonical instances (`dfsExtract`, `dfsInsertChildren`, `midpointUpperBound`, `bisectContinuousCoord`, `bisectPropertyCoord`), and concrete joint witness.
- [`Papers/arxiv_2104_03652/Reformulation.lean`](Papers/arxiv_2104_03652/Reformulation.lean) — Product-box compactness and open-box interior, discrete-to-property global optimality equivalence, multi-categorical Cartesian reduction (`multiCategoricalProblem`), compactness of the feasible set, and Weierstrass global minimum attainment (`exists_isGlobalMin_of_nonempty`).
- [`Papers/arxiv_2104_03652/BinaryModels.lean`](Papers/arxiv_2104_03652/BinaryModels.lean) — General binary decision-variable encoding (`DiscreteCatalogProblem.IsBinaryFeasible`, `IsBinaryGlobalMin`), epigraph reformulation (`MixedCategoricalProblem.IsEpigraphFeasible`, `IsEpigraphGlobalMin`), and concrete binary encodings of Scenario 1 (Eq. 6) and Scenario 2 (Eq. 7).
- [`Papers/arxiv_2104_03652/Clutch.lean`](Papers/arxiv_2104_03652/Clutch.lean) — Full `CLUTCH` theory: correction and catalog preservation, Galois optimality, 2B/hull coordinate consistency (`clutch_bound_attained`), GAC failure witness (`clutch_not_gac_fin2`), 1D/2D convex-hull comparison, `List.foldl` permutation invariance, incremental non-increasing list filtering (`clutchFilterList`, `clutchLoop_filter_exact`), three-case cardinality trichotomy, refutation pruning, and iterated propagation.
- [`Papers/arxiv_2104_03652/Strategies.lean`](Papers/arxiv_2104_03652/Strategies.lean) — Sum-indexed box bridge (`intervalToSumBox`/`sumBoxToInterval`), breadth-first and priority-queue exploration, convex-relaxation/RLT and interval-arithmetic lower bounding, candidate, tolerance-threshold (`thresholdUpperBound`), and catalog-instantiation (`catalogInstantiationBox`, `catalogMidpointUpperBound`) upper bounding, and round-robin, largest-width, smear-impact, and relaxation-error (`relaxationErrorBranch`) branching.
- [`Papers/arxiv_2104_03652/Filtering.lean`](Papers/arxiv_2104_03652/Filtering.lean) — Sequential `HC4Revise` constraint contractor (`hc4ConstraintsContractor`), dynamic cutoff (`hc4CutoffContractor`), combined problem filter (`hc4ProblemFilter`), single- and multi-catalog coupled `HC4Revise` + `CLUTCH` awake-set fixed-point loops (`hc4ClutchContractor`, `hc4MultiClutchContractor`), and `OBBT` dynamic filtering (`obbtDynamicFilter`).
- [`Papers/arxiv_2104_03652/Framework.lean`](Papers/arxiv_2104_03652/Framework.lean) — Incumbent monotonicity, feasible witness invariance, infeasibility certification, feasible-point survival, `ε`-global optimality (`FrameworkReachable` and literal Algorithm 2 `alg2Init`, `alg2Step`, `Alg2Reachable`, `dfsInsertOne`), concrete `hc4ClutchStrategies` instantiation, and non-degenerate finite termination witnesses.
- [`Papers/arxiv_2104_03652/ExampleScenario1.lean`](Papers/arxiv_2104_03652/ExampleScenario1.lean) — Figure 3 `HC4Revise` evaluation-propagation trace on `2x = z - y^2` and Section 4.2 `Scenario 1` phase-by-phase contractions, branching, and 5-step `frameworkRun` convergence to `27`.
- [`Papers/arxiv_2104_03652/ExampleScenario2.lean`](Papers/arxiv_2104_03652/ExampleScenario2.lean) — Section 4.3 `Scenario 2` six-item catalog problem, dynamic cutoff `y₁ ≤ ∛(27 - 10⁻⁶)`, branching-free trace, and 7-step `frameworkRun` convergence to global optimum `1`.
- [`Papers/arxiv_2104_03652/Overestimation.lean`](Papers/arxiv_2104_03652/Overestimation.lean) — Appendix A (Table 9, Eqs. 8–12) overestimation comparison (`[-1, 2]` vs `[-1.5, 2.21]`), plus disproof and sharp repair (`[-2.5, 2.21]`) for `Vanaret.tex:876, 880, 884` (Eq. 12).

## Source Correspondence

| `Vanaret.tex` Reference | Formalized Results |
| :--- | :--- |
| Sections 1.2, 1.3.2 & 1.4 (Eqs. 1–2, Table 2) | `MixedCategoricalProblem`, `DiscreteCatalogProblem`, `exists_isDiscreteFeasible_iff_isFeasible`, `multiCatalog`, `multiCategoricalProblem`, `isCompact_feasibleSet`, `exists_isGlobalMin_of_nonempty`, `DiscreteCatalogProblem.IsBinaryFeasible`, `MixedCategoricalProblem.IsEpigraphGlobalMin` |
| Section 2 (Algorithm 1, Eqs. 3–4) | `clutch`, `clutchProd`, `clutchLoop`, `clutchLoop_eq_clutch`, `clutchLoop_perm`, `clutch_correction`, `clutch_le_of_isContractor`, `clutch_bound_attained`, `clutch_not_gac_fin2`, `clutchFilterList`, `clutchLoop_filter_exact`, `coe_clutch_eq_convexHull_fin1`, `exists_fin2_convexHull_inter_ssubset_clutch`, `clutch_trichotomy`, `clutch_set_trichotomy`, `disjoint_feasibleSet_of_clutchProd_eq_bot` |
| Section 3 (Algorithm 2) | `frameworkStep`, `frameworkRun`, `FrameworkReachable`, `frameworkRun_ub_le`, `FrameworkReachable.ub_ne_bot_and_spec`, `FrameworkReachable.ub_eq_top_iff_feasibleSet_eq_empty`, `FrameworkReachable.epsilon_optimal_of_isGlobalMin`, `FrameworkReachable.epsilon_optimal_of_continuousOn`, `hc4ClutchStrategies_epsilon_optimal`, `hc4ClutchStrategies_fin1_fin2_witness`, `alg2Init`, `alg2Step`, `Alg2Reachable`, `dfsInsertOne`, `Alg2Reachable.epsilon_optimal_of_continuousOn`, `alg2Reachable_fin1_fin2_witness` |
| Sections 3.1–3.4 (Strategies) | `IsQueueExtractor`, `dfsExtract`, `bfsInsertChildren`, `priorityExtract`, `IsLowerBoundRule`, `convexRelaxationLowerBound`, `intervalExprLowerBound`, `IsDynamicFilterRule`, `IsUpperBoundRule`, `midpointUpperBound`, `candidateUpperBound`, `thresholdUpperBound`, `catalogInstantiationBox`, `catalogMidpointUpperBound`, `IsBranchRule`, `roundRobinBranch`, `largestWidthBranch`, `smearBranch`, `relaxationErrorBranch` |
| Section 3.5 (Figure 3, Algorithm 3) | `fig1_hc4ReviseEq`, `fig1_feasible_subset_result`, `hc4ConstraintsContractor`, `hc4CutoffContractor`, `hc4ProblemFilter`, `hc4ClutchContractor`, `hc4Clutch_awakeReachable_fixedPoint_of_awake_eq_empty`, `exists_hc4Clutch_awakeReachable_fixedPoint_of_closed`, `hc4MultiClutchContractor`, `hc4MultiClutch_awakeReachable_fixedPoint_of_awake_eq_empty`, `obbtDynamicFilter` |
| Sections 4.1–4.2 (Tables 3 & 5, Figures 4–5, Eqs. 5–6) | `scenario1DiscreteProblem`, `scenario1Problem`, `scenario1_isDiscreteFeasible_iff`, `scenario1_isGlobalMin`, `scenario1_globalMinVal`, `scenario1_phase_b_hc4`, `scenario1_phase_b_catalog_partition`, `scenario1_phase_c_clutch`, `scenario1_row3_fixedPoint`, `scenario1_phase_d_branch`, `scenario1_upper_hc4_eq_bot`, `scenario1_phase_e_clutch`, `scenario1_phase_f_hc4`, `scenario1_frameworkRun_converges`, `scenario1BinaryDiscrete`, `scenario1Binary_isBinaryGlobalMin` |
| Sections 4.1 & 4.3 (Tables 4 & 7, Figures 4 & 6, Eqs. 5 & 7) | `scenario2DiscreteProblem`, `scenario2Problem`, `scenario2_isDiscreteFeasible_iff`, `scenario2_feasibleSet_eq_pair`, `scenario2_isGlobalMin`, `scenario2_not_isGlobalMin_item2`, `scenario2_globalMinVal`, `scenario2_phaseB_hc4`, `scenario2_phaseC_clutch`, `scenario2_row3_constraint_fixedPoint`, `scenario2_phaseD_cutoff`, `scenario2_phaseE_clutch`, `scenario2_phaseF_hc4`, `scenario2_branchingFree_trace`, `scenario2_frameworkRun_eq`, `scenario2_frameworkRun_terminates`, `scenario2BinaryDiscrete`, `scenario2Binary_isGlobalMin` |
| Appendix A (Table 9, Eqs. 8–12) | `overestPropMap`, `overestCatalog`, `overestObj`, `overest_catalog_image`, `overestContBox`, `overest_clutch_eq`, `overestContExpr_evalInterval`, `overestContBox_image_eq`, `overestBinExpr_evalInterval`, `overest_bin_strict_overest`, `appendixA_factorized_paper_claim_false`, `appendixA_factorized_sharp_repair` |

## Verification

Verified on Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2104_03652
```
