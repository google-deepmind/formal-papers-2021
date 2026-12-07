# Labor-right Protecting Dispatch of Meal Delivery Platforms (`arXiv:2109.14156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer to the compiled LaTeX source (`main.tex` and `appendix.tex`) of Wentao Weng and Yang Yu, *Labor-right Protecting Dispatch of Meal Delivery Platforms*, `arXiv:2109.14156v1`.

### 1. Product Index in Normalization Constant $C_1$ and Stability Series

- **Location (`arXiv:2109.14156v1`)**: `main.tex:158` (Assumption 1, ``) and `main.tex:213` (Lemma 1, ``).
- **Note**: Both equations print the tail series as $\sum_{i=1}^{\infty} \prod_{j=1}^{i} \frac{1}{\lambda_i}$ (repeating the outer index $i$ inside the product), rather than $\sum_{i=1}^{\infty} \prod_{j=1}^{i} \frac{1}{\lambda_j}$. For any policy whose post-threshold dispatch rates $\lambda_j$ ($j \ge 1$) are not all identical, the literal expression differs from the normalizing reciprocal of the weights in `main.tex:207` ($\prod_{i=1}^{q_2 - M} \frac{1}{\lambda_i}$), so the resulting weights do not sum to $1$.
- **Lean counterexample**: `Papers.arxiv_2109_14156.exists_isDispatchPolicy_literalC1Typo_ne` (`Papers/arxiv_2109_14156/Stationary.lean`) constructs the admissible policy $\mu = 2$, $\Lambda = 4$, $\lambda_0 = 2$, $\lambda_1 = 4$, $\lambda_k = 2$ ($k \ge 2$) at $M = 0$, $d = 0$, verifying `IsDispatchPolicy 2 4 lam`, convergence (`Summable`) of the literal series, `literalC1Typo lam 0 0 = 4 / 7 ≠ 2 / 3 = stationaryNormConst lam 0 0`, and that the weights normalized by `literalC1Typo` sum to $6 / 7 \ne 1$.
- **Amended formalization**: `stationaryTailTerm` and `stationaryNormConst` (`Defs.lean`) use $\prod_{j=1}^{i} \frac{1}{\lambda_j}$; `tsum_stationaryDist2D`, `isGlobalBalance2D_stationaryDist2D`, and `eq_stationaryDist2D_of_isGlobalBalance2D` (`Stationary.lean`) establish normalization, 2D global balance, and uniqueness.

### 2. Base-Case Branch Guard in Algorithm 1

- **Location (`arXiv:2109.14156v1`)**: `main.tex:265` (Algorithm 1, ``), echoed in `appendix.tex:102`.
- **Note**: The base-case branch checks whether $\frac{\Lambda}{1 - \Lambda} \le T^*$ (printed as $\frac{\Lambda}{1 - \Lambda} \le T$ in `main.tex:265`) and immediately returns $(d, \lambda_0) = (0, \Lambda)$. Under Assumption 1 ($\Lambda > 1$), $\frac{\Lambda}{1 - \Lambda} < 0$, so for every $T^* > 0$ this guard evaluates to true and returns $(0, \Lambda)$ regardless of $T^*$. Whenever $0 < T^* < \frac{1}{\Lambda - 1}$, the returned pair $(0, \Lambda)$ violates the order waiting-time constraint because $\mathbb{E}_{\Lambda, 0}[T_o] - \frac{1}{\mu - 1} = \frac{1/\Lambda}{1 - 1/\Lambda} = \frac{1}{\Lambda - 1} > T^*$.
- **Lean counterexample**: `Papers.arxiv_2109_14156.algo1LiteralWrong_infeasible_witness` (`Papers/arxiv_2109_14156/OptimalDispatch.lean`) verifies at $\mu = 3$, $\Lambda = 2$, $T^* = 1 / 2$ that the constant policy `fun _ ↦ 2` satisfies `IsDispatchPolicy 3 2` and `algo1LiteralWrong (1 / 2) 2 = (0, 2)` yields `expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 = ENNReal.ofReal (3 / 2)`, violating `IsWaitFeasible 3 (1 / 2) (fun _ ↦ 2) ⊤ 0`.
- **Amended formalization**: `optimalDispatch` (`Defs.lean`) uses the intended condition $\frac{1}{\Lambda - 1} \le T^*$ (equivalently $\frac{\hat{\rho}}{1 - \hat{\rho}} \le T^*$ with $\hat{\rho} = 1/\Lambda$), proved admissible, feasible, and globally optimal in `optimalDispatch_spec` (`OptimalDispatch.lean`).

### 3. Order Waiting-Time Equality in Theorem 1 When $T^* > 1 / (\Lambda - 1)$

- **Location (`arXiv:2109.14156v1`)**: `main.tex:272-274` (Theorem 1, ``).
- **Note**: Theorem 1 states that under the parameters $(\lambda_0, d)$ returned by Algorithm 1 for $M = \infty$, the order waiting time satisfies the equality $\mathbb{E}[T_o] = \frac{1}{\mu - 1} + T^*$ and $\mathbb{E}[T_r]$ is minimized. When $T^* > \frac{1}{\Lambda - 1}$, the optimal solution $(d, \lambda_0) = (0, \Lambda)$ already achieves the lower bound $\mathbb{E}[T_r] = 0$, while its order waiting time satisfies strict inequality $\mathbb{E}[T_o] = \frac{1}{\mu - 1} + \frac{1}{\Lambda - 1} < \frac{1}{\mu - 1} + T^*$.
- **Lean counterexample**: `Papers.arxiv_2109_14156.optimalDispatch_strict_lt_witness` (`Papers/arxiv_2109_14156/OptimalDispatch.lean`) proves at $\mu = 3$, $\Lambda = 2$, $T^* = 2$ that `optimalDispatch 2 2 = (0, 2)` satisfies `IsDispatchPolicy 3 2 (fun _ ↦ 2)` and `IsWaitFeasible 3 2 (fun _ ↦ 2) ⊤ 0`, while `expectedOrderWait 3 (fun _ ↦ 2) ⊤ 0 = ENNReal.ofReal (3 / 2) < ENNReal.ofReal (1 / (3 - 1) + 2)`.
- **Amended formalization**: `optimalDispatch_spec` (`OptimalDispatch.lean`) proves `IsWaitFeasible`, global minimization of `expectedRiderWait` over all admissible policies, and the exact characterization `Tstar ≤ 1 / (Λ - 1) ↔ expectedOrderWait = ENNReal.ofReal (1 / (μ - 1) + Tstar)`.

## Source & Attribution

- **Title**: *Labor-right Protecting Dispatch of Meal Delivery Platforms*
- **Author(s)**: Wentao Weng, Yang Yu
- **Copyright**: Copyright © 2021 Wentao Weng, Yang Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14156 (`arXiv:2109.14156v1`); arXiv cs.PF (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all theoretical definitions, algorithms, lemmas, propositions, theorems, and remarks in the compiled LaTeX source (`main.tex` and `appendix.tex`) of `arXiv:2109.14156v1`, together with the Section 6.2 numerical policy-improvement benchmark. All declarations live inside `namespace Papers.arxiv_2109_14156` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

Notes on scope and formalization conventions:

- Section 6 (`main.tex:321-340`) presents numerical simulation plots (Figures 3–4); the discrete-event simulation plots themselves are not replicated, though the analytic Section 6.2 benchmark ($\mu = \Lambda = 3/2$, $\lambda_0 = 6/5$, $M = \infty \to m = 0$, $d = 0$) is verified exactly in `policyImprove_strict_improvement_witness`.
- Order-side series (`expectedOrdersInSystem`, `effectiveOrderArrivalRate`, `expectedOrderWait`, `decoupledPosMean`) are valued in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ (`ℝ≥0∞`) so Proposition 1, Lemma 2, and Theorem 2 hold unconditionally under Assumption 1 even when a finite-$M$ policy has infinite first moment, and `IsWaitFeasible` precludes infinite-delay policies.
- In Section 4.1 (`OptimalDispatch.lean`), the tacit positive-patience domain assumption $T^* > 0$ (`main.tex:134`, `appendix.tex:81`) is made explicit on Algorithm 1 and Theorem 1 (`optimalDispatch_infeasible_nonpos` shows no admissible policy is wait-feasible at $M = \infty$ when $T^* \le 0$).
- Three statement/algorithm discrepancies in `arXiv:2109.14156v1` (the Lemma 1 normalization index typo, the Algorithm 1 branch guard, and strict inequality in Theorem 1 when $T^* > 1/(\Lambda - 1)$) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source item (`arXiv:2109.14156v1`) | Lean module | Main declarations (`Papers.arxiv_2109_14156`) |
|:--- |:--- |:--- |
| Section 2: Two-sided queueing model, disclosure signal $\theta$, Assumption 1 (``), admissible policies, CTMC generators, and Little's Law expectations | `Defs.lean` | `DispatchState`, `BufferState`, `disclosureSignal`, `IsStableDispatch`, `IsDispatchPolicy`, `dispatchGen`, `IsGlobalBalance2D`, `decoupledIntGen`, `IsDetailedBalance1D`, `IsGlobalBalance1D`, `stationaryDist2D`, `decoupledDist1D`, `expectedOrderWait`, `expectedRiderWait`, `IsWaitFeasible` |
| Section 3.1: Proposition 1 (`main.tex:177-179`) | `Stationary.lean` | `one_div_le_expectedOrderWait`, `one_div_le_expectedOrderWait_top` |
| Section 3.2.1 & Appendix: Lemma 1 (``, `main.tex:201-215`, `appendix.tex:1-43`) | `Stationary.lean` | `hasSum_stationaryDist2D`, `isGlobalBalance2D_stationaryDist2D`, `eq_stationaryDist2D_of_isGlobalBalance2D`, `exists_isDispatchPolicy_literalC1Typo_ne` |
| Section 3.2.2: Queue decoupling (``) & Lemma 2 (``, `main.tex:216-238`) | `Stationary.lean` | `hasSum_stationaryDist2D_q1`, `decoupledDist1D_detailed_balance`, `decoupledDist1D_global_balance`, `tsum_decoupledDist1D_mul_decoupledIntGen_eq_zero`, `eq_decoupledDist1D_of_isGlobalBalance1D`, `effectiveOrderArrivalRate_eq_one`, `effectiveRiderArrivalRate_eq_one`, `expectedOrderWait_eq_one_div_add_decoupledPosMean`, `expectedRiderWait_eq_neg_decoupledNegMean` |
| Section 3.2.3 & Appendix: Lemma 3 (``, `main.tex:242-252`, `appendix.tex:44-71`) | `Stationary.lean` | `expectedOrderWait_top`, `expectedOrderWait_top_eq_excessDelay`, `expectedRiderWait_top`, `expectedRiderWait_top_eq_constantRate`, `expectedRiderWait_top_eq_sub_div` |
| Section 4.1: Algorithm 1 (``, `main.tex:262-269`) | `Defs.lean`, `OptimalDispatch.lean` | `excessDelay`, `constantRateRiderWait`, `algo1Threshold`, `algo1Gamma`, `optimalDispatch`, `algo1LiteralWrong`, `isDispatchPolicy_optimalDispatch`, `algo1LiteralWrong_infeasible_witness` |
| Appendix: Lemma 4 (``, `appendix.tex:76-98`) | `OptimalDispatch.lean` | `constantRateRiderWait_algo1Gamma_strictMono`, `algo1_h_strictMono`, `expectedRiderWait_algo1Gamma_strictMono` |
| Section 4.1 & Appendix: Theorem 1 (``, `main.tex:272-274`, `appendix.tex:99-105`) | `OptimalDispatch.lean` | `optimalDispatch_minimizes_constantRateRiderWait`, `optimalDispatch_const_optimality`, `optimalDispatch_spec`, `optimalDispatch_strict_lt_witness`, `optimalDispatch_infeasible_nonpos` |
| Section 4.2 & Appendix: Algorithm 2 (``), Theorem 2 (``), Remark 1 (`main.tex:281-304`, `appendix.tex:106-145`) | `Defs.lean`, `PolicyImprovement.lean` | `policyImproveNormSum`, `policyImproveTau`, `isDispatchPolicy_policyImproveTau`, `stationaryNormConst_policyImproveTau`, `decoupledDist1D_policyImproveTau_eq_of_le`, `expectedRiderWait_policyImproveTau`, `expectedOrderWait_policyImproveTau_le`, `expectedOrderWait_policyImproveTau_eq_iff`, `expectedOrderWait_policyImproveTau_eq_only_if`, `expectedOrderWait_policyImproveTau_top_le`, `expectedRiderWait_policyImproveTau_top`, `expectedOrderWait_policyImproveTau_top_eq_iff`, `policyImprove_strict_improvement_witness` |
| Section 5 & Appendix: Theorem 3 (``, `main.tex:313-319`, `appendix.tex:147-170`) | `Tradeoff.lean` | `neg_log_le_two_mul_one_sub`, `tradeoff_kernel_ineq`, `tradeoff_rho_d_ge_three_of_feasible`, `tradeoff_sum_lower_bound`, `tradeoff_core_bound`, `tradeoff_lower_bound`, `tradeoff_nonvacuity_witness` |

## Upstream Carrier Integration

The decoupled 1D Markov chain $Q^*$ on $\{q \in \mathbb{Z} : q \ge -d\}$ is connected directly to `ProbabilityTheory.intBirthDeathGen` (`PaperLib.Probability.Queueing.BirthDeath`) via `decoupledIntGen`, with stationarity proved in `tsum_decoupledDist1D_mul_decoupledIntGen_eq_zero`.
