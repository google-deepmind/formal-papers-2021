# Distributionally Robust Workload Balancing Among Healthcare Workers (`arXiv:2103.04166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Duy Anh Nguyen, *Workload Balancing Among Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization*, `arXiv:2103.04166v1` (2021), https://arxiv.org/abs/2103.04166.

The following statement-level discrepancies in the compiled source `Fair.tex` (`arXiv:2103.04166v1`) are formally witnessed on genuine paper carriers in [`Papers/arxiv_2103_04166/Errata.lean`](Papers/arxiv_2103_04166/Errata.lean) and repaired in the corresponding formal statements:

1. **Equivalence of interiority and strict linear inequalities (`Fair.tex`, Section 2, line 145)**:
   - *Source statement*: Claims that for a compact polyhedron $\Xi = \{ \xi \in \mathbb{R}^{\lvert \mathcal{I} \rvert} : G\xi \le h \}$, the condition $\mu \in \mathrm{int}(\Xi)$ is equivalent to $G\mu < h$.
   - *Discrepancy*: While $G\mu < h \implies \mu \in \mathrm{int}(\Xi)$ holds (`mem_interior_matrixPolyhedron_of_lt` in `Duality.lean`), the converse fails whenever $(G, h)$ contains a redundant zero inequality $0^\top \xi \le 0$.
   - *Formal counterexample*: `counterexample_interior_matrixPolyhedron_not_strict_lt` in `Errata.lean` exhibits $G = [1, -1, 0]^\top$, $h = (1, 0, 0)^\top$, $\Xi = [0, 1] \subseteq \mathbb{R}^1$, and $\mu = \tfrac{1}{2} \in \mathrm{int}(\Xi)$ with $(G\mu)_2 = 0 = h_2$.
   - *Formalization repair*: Proposition 6.1 (``) and Theorem 3.1 (``) are proved for every $\mu \in \Xi$ on compact polyhedra (strictly generalizing both $\mu \in \mathrm{int}(\Xi)$ and $G\mu < h$), with `_of_strict` specializations provided in `Duality.lean`, `WorstCaseCVaR.lean`, and `Approximation.lean`, and `_of_mem_interior` specializations provided in `Approximation.lean` and `Hyperrectangle.lean`.

2. **Stopping criterion quotient when $g_t < 0$ (`Fair.tex`, Section 3 Algorithm 1 line 365 and Section 4 Algorithm 2 line 519)**:
   - *Source statement*: Both algorithms break when $\lvert g_t - g_{t-1} \rvert / g_t < \theta$ without requiring $g_t > 0$.
   - *Discrepancy*: Under the standing assumption $r_{ij} \in \mathbb{R}$ (`Fair.tex:102`) or whenever the slack penalty $\mathbb{M} v_t > f(x_t)$, an iterate satisfies $g_t < 0$ (and $g_t = 0$ leaves the quotient undefined). When $g_t < 0$, the unguarded quotient $\lvert g_t - g_{t-1} \rvert / g_t$ is nonpositive and satisfies $< \theta$ for every $\theta > 0$, triggering premature termination even across large objective jumps.
   - *Formal counterexample*: `counterexample_unguarded_stopping_ratio_nonpos` in `Errata.lean` constructs a valid Algorithm 2 trajectory (`IsHyperBoxSeqTrajectory`) on $2$ tasks and $2$ workers with $l = (1, 1)$, $u = (3, 3)$, $\mu = (2, 2)$, $\Delta = \tfrac{1}{2}$, $\varepsilon = \tfrac{1}{2}$, $\delta = \tfrac{1}{100}$, $\mathbb{M} = 100$, and $r_{ij} = -1$ whose sequence values satisfy $g_0 \le -\tfrac{79}{2} < -\tfrac{15}{2} \le g_1 \le -2 < 0$ (zero-indexed, corresponding to $t = 1, 2$), giving a relative change $\lvert g_1 - g_0 \rvert / \lvert g_1 \rvert \ge 4$ ($> 400\%$) while $\lvert g_1 - g_0 \rvert / g_1 < 0 < \theta$ holds for every $\theta > 0$.
   - *Formalization repair*: `genericSeqStopStep` in `Algorithm.lean` explicitly requires $0 < g_n$ alongside $\lvert g_n - g_{n-1} \rvert / g_n < \theta$, and `eventually_genericSeqStopStep_lt_tol` / `eventually_stopStep_lt_tol_of_isHyperBoxSeqTrajectory` prove termination with $0 < g_n$ whenever the monotone limit $g_{\lim}$ is strictly positive.

## Source & Attribution

- **Title**: *Workload Balancing Among Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization*
- **Author(s)**: Duy Anh Nguyen
- **Copyright**: Copyright © 2021 Duy Anh Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.04166 (`arXiv:2103.04166v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This folder contains a formalization in Lean 4 (`Papers.arxiv_2103_04166`) of all mathematical definitions, reformulations, duality theorems, conservative approximations, and sequential optimization algorithms in Duy Anh Nguyen's `arXiv:2103.04166v1` (`Fair.tex`). Every formal theorem is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open-conjecture hypotheses.

In particular, Proposition 6.1 (strong moment duality over compact polyhedral mean-support ambiguity sets), Theorem 3.1 (finite-dimensional linear programming reformulation of worst-case CVaR and minimax equality), Corollary 4.1 (explicit split-multiplier box reformulation), and the monotonicity, convergence, stopping-rule, and zero-slack feasibility guarantees of Algorithms 1 and 2 are proved completely from `Mathlib` and reusable `PaperLib` foundations. The empirical Monte Carlo experiments in Section 5 (three simulation histogram, spread, and reward figures and summary averages of violation probabilities and rewards from MATLAB/Gurobi 9 runs) are non-theorem experimental outputs; the mathematical deterministic mean-value benchmark (`eq:mean`), synthetic box bounds, workload spread, empirical violation rate bridge, and intended-domain non-vacuity checks on a concrete 4-task, 2-worker instance are formalized in full.

## Module Map

| Module | Source Coverage (`Fair.tex`, `arXiv:2103.04166v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_04166/Defs.lean` | Sections 1–3, 5 (``, ``, ``) | `cvar`, `taskAssignmentSet`, `workerWorkload`, `workloadDiff`, `workloadSpread`, `workloadFairEvent`, `IsStochasticFairFeasible`, `IsStochasticFairOptimal`, `IsIndividualFairFeasible`, `isStochasticFairFeasible_of_individual_bonferroni` |
| `Papers/arxiv_2103_04166/Duality.lean` | Section 2, Appendix (``, ``, ``) | `meanSupportAmbiguitySet`, `discreteAmbiguityMeasure`, `piecewiseAffineLoss`, `worstCaseExpectedLoss`, `IsMomentDualFeasible`, `exists_primal_max_and_momentDual_min`, `worstCaseExpectedLoss_eq_sInf_momentDualObj` |
| `Papers/arxiv_2103_04166/BoxSupport.lean` | Sections 4–5 (``, ``) | `isCompact_piBox`, `boxConstraintMatrix`, `boxConstraintRHS`, `matrixPolyhedron_boxConstraint_eq`, `IsMeanBenchmarkFeasible`, `IsMeanBenchmarkOptimal`, `exists_isMeanBenchmarkOptimal` |
| `Papers/arxiv_2103_04166/WorstCaseCVaR.lean` | Section 3 (``–``, `` core) | `maxAffineLoss`, `worstCaseLinearCVaR`, `IsCVaRReforDualFeasible`, `exists_worstCaseLinearCVaR_primal_max_and_lp_min`, `worstCaseLinearCVaR_eq_sInf_lp`, `worstCaseLinearCVaR_minimax_eq`, `worstCaseLinearCVaR_eq_wcCvar` |
| `Papers/arxiv_2103_04166/Approximation.lean` | Sections 2–3 (``, ``, ``, ``, ``, ``) | `drFairAllocationSet`, `IsDRFairOptimal`, `scaledWorkloadVec`, `scaledWorkloadConst`, `worstCaseWorkloadCVaR`, `cvarFairAllocationSet`, `IsCVaRFairOptimal`, `IsDRApproxReforFeasible`, `IsDRApproxReforOptimal` |
| `Papers/arxiv_2103_04166/Hyperrectangle.lean` | Sections 4–5 (Corollary 4.1, ``) | `IsBoxCVaRReforDualFeasible`, `worstCaseWorkloadCVaR_hyperrectangle_eq_sInf_lp`, `IsBoxDRApproxReforFeasible`, `IsBoxDRApproxReforOptimal`, `syntheticLowerBound`, `syntheticUpperBound`, `balancedFourTaskAssignment_nonvacuity` |
| `Papers/arxiv_2103_04166/Algorithm.lean` | Section 3 (``, ``, ``, ``, ``) | `scalingSimplexSet`, `uniformScalingMatrix`, `IsScalingSubproblemOptimal`, `IsExplicitScalingLPOptimal`, `IsRelaxedApproxReforOptimal`, `IsGenericSeqTrajectory`, `tendsto_seqObjVal_of_isGenericSeqTrajectory`, `eventually_genericSeqStopStep_lt_tol` |
| `Papers/arxiv_2103_04166/BoxAlgorithm.lean` | Section 4 (``, ``, ``) | `IsBoxRelaxedLPFeasible`, `IsBoxRelaxedLPOptimal`, `IsBoxScalingLPFeasible`, `IsBoxScalingLPOptimal`, `IsHyperBoxSeqTrajectory`, `exists_isHyperBoxSeqTrajectory`, `balancedFourTask_hyperBoxSeqTrajectory_nonvacuity` |
| `Papers/arxiv_2103_04166/Errata.lean` | Statement discrepancy counterexamples (`## Formalization Notes`) | `counterexample_interior_matrixPolyhedron_not_strict_lt`, `counterexample_unguarded_stopping_ratio_nonpos` |
| `Papers/arxiv_2103_04166.lean` | Top-level entry point | Publicly exports all submodules of `Papers.arxiv_2103_04166` |

## Upstream Reusable Foundations Used

- [`PaperLib.Optimization.Conic.WorstCaseCvar`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/WorstCaseCvar.lean): `ProbabilityTheory.cvar`, `ProbabilityTheory.cvar_def`, `ProbabilityTheory.wcCvar`, and `ProbabilityTheory.wcCvar_def`.
- [`PaperLib.Optimization.MeanAmbiguity.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/MeanAmbiguity/Basic.lean): `Optimization.meanAmbiguitySet`, `Optimization.meanAmbiguitySet_def`, and `Optimization.dirac_self_mem_meanAmbiguitySet`.
- [`PaperLib.Optimization.MomentChance.Bonferroni`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Stochastic/MomentChance/Bonferroni.lean): `ChanceConstrained.IsMeasureJCCFeasible`, `ChanceConstrained.IsDRJCCFeasible`, `ChanceConstrained.sampleJCCViolationRate`, and `ChanceConstrained.isMeasureJCCFeasible_of_bonferroni`.
- [`PaperLib.Probability.Decision.RiskMeasure`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/RiskMeasure.lean): `ProbabilityTheory.rockafellarUryasevObj`, `ProbabilityTheory.rvExpectedShortfall`, and `ProbabilityTheory.isLeast_range_rockafellarUryasevObj`.
- [`PaperLib.Optimization.LinearProgramming.RobustDuality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/RobustDuality.lean): `Matrix.matrixPolyhedron`, `Matrix.mem_matrixPolyhedron_iff`, `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`, and `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg`.
- [`PaperLib.Optimization.LinearProgramming.UnrestrictedDual`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/LinearProgramming/UnrestrictedDual.lean): `LinearProgramming.IsUnrestrictedIneqPrimalFeasible`, `LinearProgramming.IsUnrestrictedIneqDualFeasible`, and `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow`.
- [`PaperLib.Analysis.PolyhedralBanach.Hyperrectangle`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PolyhedralBanach/Hyperrectangle.lean): `Convex.piBox`, `Convex.piBox_eq_univ_pi`, `Convex.mem_piBox_iff`, and `Convex.interior_piBox`.

## Verification

All modules compile cleanly and pass zero-`sorry`, zero-warning builds, linters, module-system checks, and axiom verification under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_04166'
lake exe axioms --module 'Papers.arxiv_2103_04166'
```
