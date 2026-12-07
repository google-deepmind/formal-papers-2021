# An Exact Method for Fortification Games (`arXiv:2111.13400v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and Kübra Tanınmış
- **Paper**: *An Exact Method for Fortification Games* ([arXiv:2111.13400v2](https://arxiv.org/abs/2111.13400), European Journal of Operational Research, DOI `10.1016/j.ejor.2022.10.038`)
- **Formalized Source**: `main_v2.tex` (`arXiv:2111.13400v2`, compiled LaTeX up to `\end{document}`)
- **Lean Verification**: Formalized in Lean 4 (`v4.36.0`) using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source of Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and Kübra Tanınmış, *An Exact Method for Fortification Games*, `arXiv:2111.13400v2` (`main_v2.tex`). Routine positivity and nonemptiness conventions (such as `0 < g_i` when dividing by `g_i` or `Y₀.Nonempty` for stored recourse cuts) are handled directly in hypotheses and are not listed below.

---

### 1. Integer Feasibility of `(w^*, θ^*)` in `(SEP)` and Theorem 4 (Section 2.4)

- **Source location**: `main_v2.tex` (`arXiv:2111.13400v2`), Section 2.4, lines 616, 653–654, and Theorem 4, line 679.
- **Note**: Line 616 introduces `(w^*, θ^*)` as a solution to the LP relaxation of the current master problem (so `w^* ∈ [0, 1]^n` may be fractional). Lines 653–654 state that if `Φ_F(w^*) ≤ θ^*`, then `(w^*, θ^*)` is feasible for the value-function reformulation `(2)–(3)`, and Theorem 4 (line 679) states that if `Φ_F^ℓ(w^*) ≤ θ^*` (with `ℓ > θ^*`), then `(w^*, θ^*)` is feasible for `(0-1 FG)`. Both `(0-1 FG)` and `(2)–(3)` require `w^* ∈ W ⊆ {0, 1}^n`, so fractional LP-relaxation solutions are not feasible for `(0-1 FG)` or `(2)–(3)` even when all fortification cuts hold and `Φ_F(w^*) ≤ θ^*` (as Section 3.2, lines 784–785 later assumes by taking integer `w^*`). Note that the cut-separation equivalence and the implication `Φ_F^ℓ(w^*) ≤ θ^* → Φ_F(w^*) ≤ θ^*` do hold for fractional `w^*` whenever `X(w^*) ≠ ∅`.
- **Lean counterexample**: `Papers.arxiv_2111_13400.FortificationGame.twoAssetKnapsackGame_fractional_sep_witness` in [`Separation.lean`](Papers/arxiv_2111_13400/Separation.lean) constructs `wFrac = ![0, 1 / 2]` and `θ^* = -3` on the valid two-asset game `twoAssetKnapsackGame`, proving:
  - `Optimization.IsUnitIntervalVec wFrac` and `f ⬝ᵥ wFrac ≤ B_F`,
  - `∀ x ∈ interdictSet, fortCutRHS x wFrac ≤ -3`,
  - `sepOptVal wFrac ≤ -3`, `liftedSepOptVal wFrac (-2) ≤ -3`, and `fortVal wFrac ≤ -3`,
  - yet `¬ IsValueFuncFeasible wFrac (-3)` and `¬ IsFortCutFeasible wFrac (-3)`.
- **Formalization**:
  - `Papers.arxiv_2111_13400.FortificationGame.fortVal_le_of_liftedSepOptVal_le` in [`Separation.lean`](Papers/arxiv_2111_13400/Separation.lean) proves `Φ_F(w^*) ≤ θ^*` from `Φ_F^ℓ(w^*) ≤ θ^*` for any `w^*` with `(interdictSetAt w^*).Nonempty` and `θ^* < ℓ`.
  - `Papers.arxiv_2111_13400.FortificationGame.isValueFuncFeasible_and_isFortCutFeasible_of_sepOptVal_le` and `Papers.arxiv_2111_13400.FortificationGame.isValueFuncFeasible_and_isFortCutFeasible_of_liftedSepOptVal_le` in [`Separation.lean`](Papers/arxiv_2111_13400/Separation.lean) prove feasibility for the value-function reformulation `(2)–(3)` and the fortification-cut reformulation (`(5)` with `(7)`) under the explicit integrality hypothesis `w^* ∈ G.fortSet`.

---

### 2. Missing Initial Budget Guard in Algorithm 1 (`InitialFortificationCuts`, Section 3.1)

- **Source location**: `main_v2.tex` (`arXiv:2111.13400v2`), Section 3.1, Algorithm 1 (`InitialFortificationCuts`), lines 758–771.
- **Note**: For each `i ∈ N` with `y^0_i = 1`, line 760 unconditionally initializes `x̂ ← e_i` and `B̂_I ← B_I - g_i` without checking `g_i ≤ B_I`. Neither Section 1 (`lines 135–141`) nor Section 4.1 (`lines 931–933`) restricts individual asset interdiction costs to `g_i ≤ B_I`, and line 764 explicitly checks `g_i ≤ B̂_I` inside the greedy loop. When `g_i > B_I`, the singleton strategy `x̂ = e_i` violates the interdiction budget (`x̂ ∉ X`), and the resulting inequality generated at line 771 can cut off optimal feasible solutions of `(0-1 FG)`.
- **Lean counterexample**: `Papers.arxiv_2111_13400.FortificationGame.initialCut_invalid_without_budget_guard` in [`Algorithms.lean`](Papers/arxiv_2111_13400/Algorithms.lean) constructs a one-item knapsack fortification game (`f = [2], g = [2], d = [5], c = [-5], B_F = 1, B_I = 1, Y = {0, 1}`) satisfying all standing nonnegativity, strict positivity of budgets, and recourse nonemptiness assumptions, where:
  - `y0 = ![1]` is the unique optimal no-interdiction recourse strategy with `y0 0 = 1`,
  - `B_I < g 0` (`1 < 2`),
  - verbatim Algorithm 1 (`InitialCutRun 0 xHat (1 - 2) 0`) returns `xHat = ![1] ∉ G.interdictSet`,
  - `(0, G.optVal)` is feasible (`IsValueFuncFeasible 0 (-5)`), yet `G.optVal = -5 < 0 = G.fortCutRHS xHat 0`.
- **Formalization**: `Papers.arxiv_2111_13400.FortificationGame.InitialCutRun.mem_interdictSet`, `Papers.arxiv_2111_13400.FortificationGame.InitialCutRun.fortCut_valid`, and `Papers.arxiv_2111_13400.FortificationGame.exists_initialCutRun` in [`Algorithms.lean`](Papers/arxiv_2111_13400/Algorithms.lean) establish feasibility (`xHat ∈ G.interdictSet`) and fortification-cut validity under the hypothesis `G.interdictCost i₀ ≤ G.interdictBudget`.

---

### 3. Omitted Fortification Filter in Algorithm 2 (`GreedyInterdiction`, Section 3.2)

- **Source location**: `main_v2.tex` (`arXiv:2111.13400v2`), Section 3.2, Algorithm 2 (`GreedyInterdiction`), lines 798–815 (specifically line 809).
- **Note**: Algorithm 2 specifies its output as `x̂ ∈ X(w^*)`, where `X(w^*) = {x ∈ X : x ≤ 1 - w^*}`. However, line 809 updates the candidate set as `R_N = {i ∈ N : x̂_i = 0, y^*_i = 1, g_i ≤ B̂_I}` without requiring `w^*_i = 0` (or `x̂_i ≤ 1 - w^*_i`). Although line 811 places `1 - w^*_i` in the ratio numerator `d_i (1 - w^*_i) / g_i`, whenever every asset in `R_N` is fortified (`w^*_i = 1`), the ratio vanishes across the entire nonempty set `R_N`, so `arg max_{i ∈ R_N}` picks a fortified asset `i^*` with `w^*_{i^*} = 1`, sets `x̂_{i^*} ← 1`, and returns `x̂ ∉ X(w^*)`.
- **Lean counterexample**: `Papers.arxiv_2111_13400.FortificationGame.twoAssetKnapsackGame_greedyInterdiction_verbatim_not_mem_interdictSetAt` in [`Algorithms.lean`](Papers/arxiv_2111_13400/Algorithms.lean) evaluates verbatim Algorithm 2 (`VerbatimGreedySepRun`) on `twoAssetKnapsackGame` at its optimal fortification strategy `w^* = ![0, 1]` (`w^* ∈ fortSet`, `fortVal w^* = optVal`), proving that the unique trajectory selects `i^* = 1` (from `y^* = ![0, 1]`) and returns `xHat = ![0, 1] ∉ twoAssetKnapsackGame.interdictSetAt w^*`.
- **Formalization**: `Papers.arxiv_2111_13400.FortificationGame.greedySepCandSet` in [`Algorithms.lean`](Papers/arxiv_2111_13400/Algorithms.lean) adds the filter `w^*_i = 0` to `R_N`, and `Papers.arxiv_2111_13400.FortificationGame.GreedySepRun.mem_interdictSetAt` / `Papers.arxiv_2111_13400.FortificationGame.exists_greedySepRun` prove `x̂ ∈ G.interdictSetAt w^*` in at most `Fintype.card N` steps whenever `0 ≤ G.interdictBudget` and `∀ i, w^*_i ≤ 1`.

## Source & Attribution

- **Title**: *An Exact Method for Fortification Games*
- **Author(s)**: Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, Kübra Tanınmış
- **Copyright**: Copyright © 2021 Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, Kübra Tanınmış (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13400v2 (`arXiv:2111.13400v2`); DOI: https://doi.org/10.1016/j.ejor.2022.10.038
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical models, theorems, corollaries, remarks, algorithmic procedures, and subset-pruning criteria from Sections 1–4 (`lines 133–995`) together with the mathematical validity remarks of Sections 5.1.1 (`lines 1038–1041`) and 5.2.1 (`lines 1288–1293`) of `arXiv:2111.13400v2`:

- **Formalized**:
  - Section 1 (`0-1 FG`, Remark 1): general three-level 0–1 fortification games, feasibility, finiteness and attainment, Big-$M$ and down-monotone prohibition-to-penalty exactness (`Model.lean`).
  - Section 2.1 (Theorem 1): Big-$M$ and fortification-cut single-level MILP reformulations and LP-relaxation dominance over Big-$M$ cuts (`FortificationCut.lean`).
  - Sections 2.2–2.3 (Theorems 2–3, Remarks 2–4, Corollary 1): enumerative, lower-bound, and combined fortification-cut strengthening (`Strengthening.lean`).
  - Section 2.4 (Theorem 4): extreme-point convex-hull equivalence for binary recourse sets, separation problems `(SEP)` and `(SEP-L)`, and optimal attacker response verification (`Separation.lean`, `Algorithms.lean`).
  - Section 3 (Algorithms 1–3): `InitialFortificationCuts`, `GreedyInterdiction`, solution-limit and lower-cutoff stopping criteria, stored recourse cuts, LP existence for exact strengthening, recourse-realizable pruning, and `EnumerativeStrengthening` (`Algorithms.lean`).
  - Sections 4.1 & 5.1.1 (KFG): `KnapsackFortificationGame`, negation duality to the minimization model via down-monotonicity, single-level maximization reformulation, LP-relaxation dual bound, and capacity-based subset pruning (`Knapsack.lean`).
  - Sections 4.2 & 5.2.1 (SPFG): `ShortestPathFortificationGame`, continuous unit $s$–$t$ flow to simple-path exactness on directed multigraphs with cycles, path-substituted fortification cuts, and head/tail arc-pair pruning (`ShortestPath.lean`).
- **Out of scope**: The empirical C++/CPLEX computational benchmarks, benchmark datasets, and branch-and-cut runtime tables/figures in Section 5 are experimental rather than mathematical theorems and are not formalized.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Model.lean](Papers/arxiv_2111_13400/Model.lean) | Section 1 (`eq:P1`, `remark_P1`), Sections 2.1–2.2 | `FortificationGame`, `fortSet`, `interdictSet`, `interdictSetAt`, `recourseObj`, `interdictVal`, `fortVal`, `optVal`, prohibition-to-penalty exactness, `twoAssetKnapsackGame` |
| [FortificationCut.lean](Papers/arxiv_2111_13400/FortificationCut.lean) | Section 2.1 (`theo:fort_cut`, `eq:fort_cut`) | `bigMCutRHS`, `fortCutRHS`, `IsValueFuncFeasible`, `IsBigMCutFeasible`, `IsFortCutFeasible`, `optVal_eq_fortCutReformOptVal`, `fortCut_lpRelax_dominates_bigM` |
| [Strengthening.lean](Papers/arxiv_2111_13400/Strengthening.lean) | Sections 2.2–2.3 (`th:enum`, `remark_liftEnum`, `th:lower`, `remark_liftLB`, `theo:combined_lifting`) | `IsEnumCoeffCond`, `IsEnumStrengtheningCoeff`, `enumCutRHS`, `enumCut_valid`, `boundCutCoeff`, `boundCutRHS`, `recourseMinNoInterdict`, `combinedCutCoeff`, `combinedCut_valid` |
| [Separation.lean](Papers/arxiv_2111_13400/Separation.lean) | Section 2.4 (`section:separation`, Theorem 4), Section 3.2 | `extremePointsRecourse`, `sepFeasible`, `sepOptVal_eq_fortVal`, `liftedSepRHS`, `liftedSepFeasible`, `liftedSepOptVal_gt_iff_fortVal_gt`, `isMaxOn_interdictVal_of_fortCutFeasible`, fractional LP witness |
| [Algorithms.lean](Papers/arxiv_2111_13400/Algorithms.lean) | Section 2.4 (`lines 684–687`), Section 3 (`alg:InitialCuts`, `alg:GreedyInterdiction`, `alg:EnumLift`) | `liftedSepOptVal_eq_fortVal_of_le`, `InitialCutRun`, `exists_initialCutRun`, `GreedySepRun`, `exists_greedySepRun`, `sepCutoffFeasible`, `sepFeasibleSubset`, `isEnumCoeffCond_of_exists_recourse`, `enumStrengthenList` |
| [Knapsack.lean](Papers/arxiv_2111_13400/Knapsack.lean) | Sections 4.1 & 5.1.1 (`section:KIF`) | `KnapsackFortificationGame`, `kfgOptVal_eq_neg_optVal`, `IsKfgFortCutFeasible`, `kfgOptVal_eq_kfgFortCutReformOptVal`, `kfgLPRelaxVal`, `isEnumStrengtheningCoeff_of_kfgLPRelaxVal`, `not_exists_mem_knapsackRecourseSet_of_capacity_lt_sum`, `isEnumCoeffCond_of_sum_weight_le_capacity`, `threeItemKnapsack` |
| [ShortestPath.lean](Papers/arxiv_2111_13400/ShortestPath.lean) | Sections 4.2 & 5.2.1 (`section:SPIF`) | `ShortestPathFortificationGame`, `IsUnitSTFlow`, `spfgFlowOptVal_eq_optVal`, `spfgFlowOptVal_eq_fortCutReformOptVal`, `spfgPathCutRHS_eq_fortCutRHS`, `arrowWalk_isPath_head_ne`, `arrowWalk_isPath_tail_ne`, `isEnumCoeffCond_of_no_same_tail_or_head`, `diamondBidirectionalSPFG` |
| [../arxiv-2111.13400.lean](Papers/arxiv_2111_13400/) | Umbrella export | Publicly re-exports all seven formalization modules |

## Formalization Context

Three minor specification gaps found in `arXiv:2111.13400v2` (fractional `w^*` feasibility in Section 2.4/Theorem 4, missing initial budget guard `g_i ≤ B_I` in Algorithm 1, and missing fortification filter `w^*_i = 0` in Algorithm 2) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Concrete Intended-Domain Witnesses

Every non-trivial carrier and theorem bundle is instantiated and verified on concrete non-degenerate problems satisfying all standing assumptions:

- `Papers.arxiv_2111_13400.FortificationGame.twoAssetKnapsackGame` (`Fin 2` knapsack game verifying penalty equivalence, strict LP dominance of fortification cuts over Big-$M$, strict cut-strengthening, `(SEP)`/`(SEP-L)` strict projection gaps, Algorithm 1–3 trajectories, and the fractional-LP / Algorithm 2 counterexamples).
- `Papers.arxiv_2111_13400.FortificationGame.initialCut_invalid_without_budget_guard` (`Fin 1` knapsack game with `g_0 = 2 > 1 = B_I` witnessing invalid cut generation in unguarded Algorithm 1).
- `Papers.arxiv_2111_13400.FortificationGame.KnapsackFortificationGame.threeItemKnapsack` (`Fin 3` knapsack game verifying negation duality, maximization single-level reformulation, strict LP relaxation gaps at `![1, 0, 0]` and `![0, 1, 0]`, LP-based enumerative strengthening, and capacity pruning of `{1, 2}`).
- `Papers.arxiv_2111_13400.FortificationGame.diamondBidirectionalSPFG` (`Fin 4` directed network with bidirectional cycle `1 ↔ 2` verifying strictly suboptimal cyclic fractional flow, exact flow-to-path three-level equivalence, path-substituted fortification cuts, and tail pruning on `{0 → 1, 0 → 2}`).
