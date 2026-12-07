# Formalization of *Incremental cutting-plane method and its application* (`arXiv:2110.12533v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, unit commitment formulation, Lagrangian dual bridge, and convergence guarantees from Nagisa Sugishita, Andreas Grothey, and Ken McKinnon, *Incremental cutting-plane method and its application* (`arXiv:2110.12533v1`).

## Formalization Notes

### 1. Minimum-downtime window index in Appendix A

- **Source location**: `appendix.tex`, Appendix A, line 93 (`arXiv:2110.12533v1`).
- **Note**: The Appendix A prose (`appendix.tex`, line 11) and parameter list (`appendix.tex`, line 32) define $T^{\mathrm{u}/\mathrm{d}}_g$ as the minimum uptime and minimum downtime of generator $g$, respectively. However, the displayed minimum-downtime inequality (`appendix.tex`, line 93) prints $T^{\mathrm{u}}_g$ in the lower summation index:
  $$\sum_{i=\max\{t-T^{\mathrm{u}}_g+1, 1\}}^{t} \eta_{gi} \le 1 - \alpha_{gt}.$$
- **Mathematical impact and separation witness**: Whenever $T^{\mathrm{u}}_g \neq T^{\mathrm{d}}_g$, using $T^{\mathrm{u}}_g$ alters the feasible set relative to the intended minimum downtime $T^{\mathrm{d}}_g$. In `Papers/arxiv_2110_12533/UnitCommitmentModel.lean`, the theorem `Papers.arxiv_2110_12533.UnitCommitment.minDownErrataPlan_separates_literal_tUp_from_tDn` separates the two bounds on `Papers.arxiv_2110_12533.UnitCommitment.minDownErrataGen` (`tUp = 1`, `tDn = 2`, `initOn = 0`) and `Papers.arxiv_2110_12533.UnitCommitment.minDownErrataPlan`: the schedule is feasible under `{ minDownErrataGen with tDn := minDownErrataGen.tUp }`, yet violates `IsMinDownWindow minDownErrataGen.tDn minDownErrataPlan.on minDownErrataPlan.shutdown` and `IsGenFeasible minDownErrataGen minDownErrataPlan`.
- **Formalization repair**: `Papers.arxiv_2110_12533.UnitCommitment.IsGenFeasible` (`Papers/arxiv_2110_12533/UnitCommitmentModel.lean`) uses `IsMinDownWindow spec.tDn plan.on plan.shutdown`, matching the Appendix A prose and parameter list (`appendix.tex`, lines 11 and 32).

## Source & Attribution

- **Title**: *Incremental cutting-plane method and its application*
- **Author(s)**: Nagisa Sugishita, Andreas Grothey, Ken McKinnon
- **Source**: https://arxiv.org/abs/2110.12533 (`arXiv:2110.12533v1`, 2021-10-24)
- **Copyright**: Copyright © 2021 Nagisa Sugishita, Andreas Grothey, Ken McKinnon (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications**: AI-generated Lean 4 formalization and companion documentation adapted from the source preprint; no endorsement by the original authors is implied.

## Scope

- **Formalized scope**:
  - All compiled mathematical statements in Section 2 (`body.tex`): composite convex problem setup and optimal value/set, Assumption 2.1, subgradient-norm vs. Lipschitz equivalence (Shalev-Shwartz Lemma 2.6), Algorithm 2.2 and proximal well-definedness (strong convexity and unique minimizer), Assumption 2.3, Lemma 2.4 (projected-subgradient representation), Lemma 2.5 (iterate displacement bound), Lemma 2.6 (fundamental quadratic inequality), Proposition 2.7 (constant step-size `liminf` bound), Proposition 2.8 (diminishing step-size `liminf` optimality), and Proposition 2.9 (square-summable iterate convergence to an optimal solution).
  - Appendix A (`appendix.tex`) and the Lagrangian relaxation dual from Section 3 (`body.tex`): single-generator operational feasibility, system load-balance and reserve constraints, compactness of single-generator feasible sets, convexity and uniform subgradient bounds for the Lagrangian dual components, weak duality, and concrete end-to-end convergence witnesses on a `2`-generator, `2`-period unit commitment problem and a nonsmooth `ℝ²` problem (plus a sharpness counterexample for Assumption 2.3).
- **Outside formal proof scope**: Section 3's empirical benchmark tables and runtime plots (Section 3 computational timings on 200-generator National Grid ESO instances), and the un-`\input`ed template files `introduction.tex` and `problem.tex` not included in `main.tex`.
- **Source discrepancy (see `## Formalization Notes`)**: In `appendix.tex` (Appendix A, line 93, `arXiv:2110.12533v1`), the displayed minimum-downtime inequality prints $T^{\mathrm{u}}_g$ in the lower summation index $\sum_{i=\max\{t-T^{\mathrm{u}}_g+1, 1\}}^t \eta_{gi} \le 1 - \alpha_{gt}$ where the prose and parameter list (lines 11 and 32) define $T^{\mathrm{u}/\mathrm{d}}_g$ as minimum uptime/downtime (`tUp` and `tDn`); `Papers.arxiv_2110_12533.UnitCommitment.IsGenFeasible` uses `spec.tDn` via `Papers.arxiv_2110_12533.UnitCommitment.IsMinDownWindow`, and `Papers.arxiv_2110_12533.UnitCommitment.minDownErrataPlan_separates_literal_tUp_from_tDn` formally separates the two bounds.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2110_12533.Model` | Problem setup, `totalObj`, `optimalValue`, `optimalSet`, subgradient-Lipschitz bridge, `cutWindow`, `componentModel`, `regCuttingModel`, strong convexity, proximal `regCuttingArgmin`, `IsIncrementalCuttingPlaneSeq`, existence of trajectories, `EvaluatesAllWithin` |
| `Papers.arxiv_2110_12533.ProjectionLemma` | Finite-sum Moreau–Rockafellar rule, Lemma 2.4 (`exists_alpha_eq_metricProj_sub`), Lemma 2.5 (`norm_succ_sub_le`, `norm_sub_le_windowMax`), Lemma 2.6 (`norm_succ_sub_sq_le` and Euclidean specialization) |
| `Papers.arxiv_2110_12533.Convergence` | Proposition 2.7 (`const_step_convergence`), Proposition 2.8 (`liminf_eq_optimalValue_of_diminishing_step`), Proposition 2.9 (`tendsto_optimalSet_of_sq_summable` and Euclidean specializations) |
| `Papers.arxiv_2110_12533.UnitCommitmentModel` | Appendix A unit commitment MILP (`GeneratorSpec`, `UcProblem`, `UcGenPlan`, `IsGenFeasible`, `IsUcFeasible`), single-unit compactness, Lagrangian dual components, weak duality, `ucSampleProblem`, `minDownErrataPlan_separates_literal_tUp_from_tDn` |
| `Papers.arxiv_2110_12533.UcDualBridge` | Cutting-plane regularity & subgradient bounds for `ucDualComponents`, trajectory existence, and exact dual optimality certificate `ucSampleDualOpt_mem_optimalSet` |
| `Papers.arxiv_2110_12533.Witnesses` | Cyclic evaluation schedule `cyclicSchedule`, harmonic step size `harmonicStep`, end-to-end convergence on `ucSampleProblem` and `absShiftComponents`, and sharpness counterexample for `EvaluatesAllWithin` |

## Source-to-Lean Correspondence

| Compiled source reference | Lean declaration(s) |
|:--- |:--- |
| Section 2, Problem `(2.1)` (`eq_cutting_plane_method_on_convex_problems_problem`) | `Papers.arxiv_2110_12533.Optimization.IncrementalCuttingPlane.totalObj`, `optimalValue`, `optimalSet` |
| Assumption 2.1 (`assumption_cp_on_convex_setup`) & line 64 Lipschitz remark | Explicit convex/subdifferential hypotheses; `nonempty_subdifferential_euclidean_of_convexOn`, `lipschitzOn_of_subdifferential_norm_le`, `lipschitz_iff_forall_mem_subdifferential_norm_le` |
| Algorithm 2.2 (`algo_incremental_cp_on_convex`) & strong convexity / unique minimizer | `cutWindow`, `componentModel`, `regCuttingModel`, `strongConvexOn_regCuttingModel`, `strongConvexOn_half_regCuttingModel`, `existsUnique_isMinOn_regCuttingModel`, `regCuttingArgmin`, `IsIncrementalCuttingPlaneSeq`, `exists_isIncrementalCuttingPlaneSeq` |
| Assumption 2.3 (`assumption_cp_on_convex_algorithm`) & nonempty cut window | `EvaluatesAllWithin`, `cutWindow_nonempty_of_evaluatesAllWithin` |
| Lemma 2.4 (`lemma_cp_on_convex_projection`) | `exists_alpha_eq_metricProj_sub` |
| Lemma 2.5 (`lemma_cp_on_convex_one_step_bound`) | `windowMax`, `norm_succ_sub_le`, `norm_sub_le_windowMax` |
| Lemma 2.6 (`lemma_cp_on_convex_fundamental_inequality`) | `extStep`, `delayedWindowMax`, `norm_succ_sub_sq_le`, `norm_succ_sub_sq_le_of_evaluatesAllWithin`, `norm_succ_sub_sq_le_euclidean_of_evaluatesAllWithin` |
| Proposition 2.7 (`prop_grouped_incremental_method_constant_step size`) | `liminf_eq_bot_of_const_step`, `liminf_le_of_const_step`, `const_step_convergence`, `const_step_convergence_euclidean` |
| Proposition 2.8 (`prop_grouped_incremental_method_diminishing_step size_liminf`) | `liminf_eq_optimalValue_of_diminishing_step`, `liminf_eq_optimalValue_of_diminishing_step_not_summable`, `liminf_eq_optimalValue_of_diminishing_step_euclidean` |
| Proposition 2.9 (`prop_grouped_incremental_method_diminishing_step size_convergence`) | `tendsto_optimalSet_of_sq_summable`, `tendsto_optimalSet_of_sq_summable_not_summable`, `tendsto_optimalSet_of_sq_summable_euclidean` |
| Section 3 (`sec_numerical_experiments`) & Appendix A (`eq:uc_first_constraint`–`eq:uc_last_constraint`) | `Papers.arxiv_2110_12533.UnitCommitment.UcProblem`, `IsGenFeasible`, `IsUcFeasible`, `ucDualComponents`, `ucDual_weak_duality_totalObj`, `ucSample_const_step_convergence`, `ucSample_diminishing_convergence` |
| Appendix A minimum-downtime discrepancy (`appendix.tex`, line 93) | `Papers.arxiv_2110_12533.UnitCommitment.minDownErrataGen`, `minDownErrataPlan`, `minDownErrataPlan_separates_literal_tUp_from_tDn` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2110_12533
```
