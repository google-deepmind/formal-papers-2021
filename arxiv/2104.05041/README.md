# A Phase Transition Phenomenon for Ruin Probabilities in a Network of Agents and Objects

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of Rukuang Huang, *A Phase Transition Phenomenon for Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`, April 2021).

### 1. Boundary Equality Between $\{P^Q < 1\}$ and $\{\sum_{j=1}^d (\xi_j - 1) I_j \ge 0\}$

- **Source location**: `explain_phase_transition.tex`, Section 3, line 23 (`\mathbb{P}(P^Q < 1) = \mathbb{P}(\sum_{j=1}^d (\xi_j - 1) I_j \ge 0)`).
- **Note**: By Equation `\eqref{ruinparameter}`, for a nonempty group $Q \subseteq \{1,\dots,q\}$,
  $$P^Q = \frac{\sum_{j=1}^d I_j}{\sum_{j=1}^d \xi_j I_j}$$
  whenever $\sum_{j=1}^d I_j > 0$ (and $P^Q = 0$ when $\sum_{j=1}^d I_j = 0$). Whenever $\sum_{j=1}^d I_j > 0$ and $\sum_{j=1}^d (\xi_j - 1) I_j = 0$, one has $P^Q = 1$, so the strict inequality $P^Q < 1$ fails even though $\sum_{j=1}^d (\xi_j - 1) I_j \ge 0$ holds. When this boundary event has positive probability, $\mathbb{P}(P^Q < 1) < \mathbb{P}(\sum_{j=1}^d (\xi_j - 1) I_j \ge 0)$.
- **Formalized counterexample**: [`boundary_networkPKParam_lt_one_ne_sum_nonneg`](Papers/arxiv_2104_05041/NormalMixture.lean) constructs a valid network with $q = 1$, $d = 2$, $K = 1$, $L = 1$, $\xi_0 = 1/2$, $\xi_1 = 3/2$, and $p = 1/2$, proving
  $$\mathbb{P}(P^Q < 1) = \frac{1}{2} \ne \frac{3}{4} = \mathbb{P}\!\left(\sum_{j=1}^2 (\xi_j - 1) I_j \ge 0\right).$$
- **Formalized statement**: [`networkPKParam_lt_one_iff`](Papers/arxiv_2104_05041/Model.lean) proves the exact equivalence
  $$P^Q < 1 \iff \left(\sum_{j=1}^d I_j = 0 \;\lor\; \sum_{j=1}^d (\xi_j - 1) I_j > 0\right),$$
  yielding the two-sided sandwich inclusions
  $$\left\{\sum_{j=1}^d (\xi_j - 1) I_j > 0\right\} \subseteq \{P^Q < 1\} \subseteq \left\{\sum_{j=1}^d (\xi_j - 1) I_j \ge 0\right\}$$
  ([`sum_invObjectLoadRatio_sub_one_pos_imp_lt_one`](Papers/arxiv_2104_05041/Model.lean) and [`networkPKParam_lt_one_imp_sum_nonneg`](Papers/arxiv_2104_05041/Model.lean)). Because the Gaussian law is continuous, both endpoints have the same normal approximation bound in Theorem 3.1 ([`abs_prob_networkPKParam_lt_one_sub_normalMixture_le`](Papers/arxiv_2104_05041/NormalMixture.lean), [`abs_prob_networkPKParam_lt_one_sub_normalMixture_le_cond`](Papers/arxiv_2104_05041/NormalMixture.lean)).

### 2. Missing Lower-Bound Hypothesis on $p_{kl}$ in Corollary 3.2 (Part 1)

- **Source location**: `explain_phase_transition.tex`, Section 3, Corollary 3.2 (``, lines 181–184).
- **Note**: Part 1 of Corollary 3.2 assumes $p_{kl} = O(d^{-\beta})$ for some $0 < \beta < 1$ together with $0 < D_1 < D_2$ and $D_1 \le |\xi_j - 1| \le D_2$, and concludes that $|\mathbb{P}(P^Q < 1) - \mathbb{P}(N > 0)| \to 0$ as $d \to \infty$. Because $p_{kl} = O(d^{-\beta})$ is only an upper bound, it allows strictly positive sub-critical edge probabilities such as $p_{kl} = d^{-2}$ (for which $0 < p_{kl} < 1$ and $\sigma^2(c) > 0$ for every configuration $c$, satisfying Theorem 3.1's non-degeneracy requirement) as well as the degenerate case $p_{kl} = 0$. When $q = K = L = 1$, $Q = \{0\}$, $\xi_j = 1/2$, and $p = d^{-2}$ ($d \ge 2$), one has $\sigma^2(c) > 0$, $\mu(c) < 0$ so $\mathbb{P}(N > 0) < 1/2$, while $\mathbb{P}(P^Q < 1) = (1 - d^{-2})^d \ge 1 - d^{-1}$, giving $|\mathbb{P}(P^Q < 1) - \mathbb{P}(N > 0)| \ge 1/2 - d^{-1} \not\to 0$. (In contrast, Part 2 of Corollary 3.2 requires no extra lower bound on $p_{kl}$: the uniform drift separation $\mu(c) \in (-\infty, m) \cup (M, \infty)$ automatically implies $p_{kl} \ge b'\,d^{-\beta}$ for all sufficiently large $d$.)
- **Formalized counterexamples**: [`corollary_asymptotic_pos_var_seq_counterexample`](Papers/arxiv_2104_05041/PhaseTransition.lean) constructs an explicit sequence of valid models with $0 < p_{kl} \le d^{-1/2}$ and strictly positive variance $\sigma^2(c) > 0$ for every $d \ge 2$ and $c$, satisfying all standing hypotheses of Corollary 3.2 Part 1 while $|\mathbb{P}(P^Q < 1) - \mathbb{P}(N > 0)| \ge 1/2 - d^{-1}$ for every $d \ge 2$ (and hence does not converge to $0$); [`corollary_asymptotic_zero_edge_counterexample`](Papers/arxiv_2104_05041/PhaseTransition.lean) also records the degenerate $p_{kl} = 0$ case.
- **Formalized statements**: [`tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero`](Papers/arxiv_2104_05041/PhaseTransition.lean) proves Part 1 of Corollary 3.2 under the two-sided asymptotic scale $b\,d^{-\beta} \le p_{kl} \le B\,d^{-\beta}$ ($0 < b \le B$, $0 < \beta < 1$, $0 < D_1 \le |\xi_j - 1| \le D_2$), and [`tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero`](Papers/arxiv_2104_05041/PhaseTransition.lean) proves Part 2 with only the paper's upper bound $p_{kl} \le B\,d^{-\beta}$ and uniform drift gap $\mu(c) \in (-\infty, m) \cup (M, \infty)$.

## Source & Attribution

- **Title**: *A Phase Transition Phenomenon for Ruin Probabilities in a Network of Agents and Objects*
- **Author(s)**: Rukuang Huang
- **Copyright**: Copyright © 2021 Rukuang Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05041 (`arXiv:2104.05041v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and exact threshold identities from Rukuang Huang's preprint *A Phase Transition Phenomenon for Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`, April 2021). Empirical Monte-Carlo simulation plots (Figure 1) and numerical simulation columns in Table 1 are non-theorem illustrations; the exact algebraic threshold assertions for both Table 1 (`ns < 50,000` vs. `ns > 50,000`) and Figure 1 (`ns < 5` vs. `ns > 5`) are formally proved.

- **Canonical carriers**: Compound Poisson Cramér–Lundberg risk processes, exponential inter-arrival and claim laws (`expMeasure`), Gaussian mixture laws (`gaussianReal`) and CDFs, Stein normal equation solutions, Poisson laws (`poissonMeasure`), and total-variation distances (`MeasureTheory.tvDist`) are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types.
- **Self-contained proofs**: Both the exponential-claim Cramér–Lundberg ruin formula (via a renewal integral equation, first-order ODE, and strong law of large numbers) and Stein's Berry–Esseen inequality with explicit constant `47 / 5 = 9.4` (Chen, Goldstein, and Shao 2011, Theorem 3.6) are proved from scratch under standard Lean axioms.
- **Source clarifications**: Two edge-case inaccuracies in Section 3 of the source TeX (`{P^Q < 1}` vs. `{∑ (ξ_j - 1) I_j ≥ 0}` on boundary configurations with `P^Q = 1`, and the missing lower bound `b d^{-β} ≤ p_{kl}` in Corollary 3.2 Part 1) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Module | Key Declarations |
| --- | --- | --- |
| Umbrella export | [`Papers/arxiv_2104_05041.lean`](Papers/arxiv_2104_05041/) | Re-exports all 12 submodules below |
| Section 2 (`model_setting.tex`) | [`Model.lean`](Papers/arxiv_2104_05041/Model.lean) | `RiskParams`, `propWeight` (`\eqref{rQ}`), `weightedAdj` (`\eqref{weightcondition}`), `networkPKParam` (`\eqref{ruinparameter}`), `networkPKParam_lt_one_iff`, `agentPortfolioProcess` |
| Section 2 (`model_setting.tex`) | [`StochasticBlockModel.lean`](Papers/arxiv_2104_05041/StochasticBlockModel.lean) | `sbmJointMeasure`, `sbm_edge_prob`, `typeConfigQProb`, `sbm_prob_typeConfigQ_and_groupEdges`, `sbm_prob_typeConfigQ_pred`, `jointMeasure`, `summativeRuinProb` |
| Section 2 & 3 (`model_setting.tex`, `visualize_phase_transition.tex`) | [`UnivariateRuin.lean`](Papers/arxiv_2104_05041/UnivariateRuin.lean) | `expStep_weakRuinProb_eq_of_lt`, `expStep_weakRuinProb_eq_one_of_le`, `objectWeakRuinProb_eq_one_of_one_lt_objectLoadRatio` |
| Section 2 (`model_setting.tex`) | [`ExponentialRaceMerge.lean`](Papers/arxiv_2104_05041/ExponentialRaceMerge.lean) | `stepMeasure`, `mergeStep`, `mergeSeq`, `map_mergeSeq_eq` |
| Section 2 (`model_setting.tex`) | [`PoissonSuperposition.lean`](Papers/arxiv_2104_05041/PoissonSuperposition.lean) | `seqCompoundSum_mergeSeq`, `ae_validPair_stepMeasure`, `map_scaledObjectSeq_eq`, `exists_finset_merge` |
| Section 1–2, Theorem 2.1 (`\eqref{ruinexpression}`) | [`SuperpositionRuin.lean`](Papers/arxiv_2104_05041/SuperpositionRuin.lean) | `cond_summativeRuinProb_eq`, `summativeRuinProb_eq`, `summativeRuinProb_eq_cond`, `summativeRuinProb_eq_one_iff`, `log_summativeRuinProb_eq_zero_of_prob_lt_one_eq_zero`, `joint_main_theorems_nonvacuous` |
| Section 3 (Stein Berry–Esseen helper) | [`SteinConcentration.lean`](Papers/arxiv_2104_05041/SteinConcentration.lean) | `integral_abs_mul_integral_sq_le_integral_abs_cube`, `leave_one_out_interval_prob_le` |
| Section 3 (Stein Berry–Esseen helper) | [`SteinRampBound.lean`](Papers/arxiv_2104_05041/SteinRampBound.lean) | `steinRamp`, `lipschitzWith_steinRamp`, `steinRamp_upper_bound` |
| Section 3 (Stein Berry–Esseen helper) | [`SteinBerryEsseen.lean`](Papers/arxiv_2104_05041/SteinBerryEsseen.lean) | `chen_goldstein_shao_berryEsseen_le` (Stein's Berry–Esseen bound with constant `47 / 5`) |
| Section 3, Theorem 3.1 (`\eqref{thebound}`) | [`NormalMixture.lean`](Papers/arxiv_2104_05041/NormalMixture.lean) | `configMean`, `configVar`, `normalMixtureLaw`, `normalMixturePosProb`, `standardizedGroupEdge`, `cond_integral_abs_standardizedGroupEdge_cube_eq`, `abs_prob_networkPKParam_lt_one_sub_normalMixture_le`, `abs_prob_networkPKParam_lt_one_sub_normalMixture_le_cond`, `boundary_networkPKParam_lt_one_ne_sum_nonneg` |
| Section 3, Corollary 3.2, Example 3.3 | [`PhaseTransition.lean`](Papers/arxiv_2104_05041/PhaseTransition.lean) | `corollary_asymptotic_pos_var_seq_counterexample`, `corollary_asymptotic_zero_edge_counterexample`, `tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero`, `tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero`, `bipartite_bernoulli_phase_transition`, `bernoulli_table_one_threshold`, `bernoulli_figure_one_threshold` |
| Section 3, Remark 3.4 & Asymptotic Non-Vacuity | [`SparsePoisson.lean`](Papers/arxiv_2104_05041/SparsePoisson.lean) | `groupEdgeVec`, `mixedPoissonGroupEdgeLaw`, `sparse_poisson_tv_div_two_le`, `tendsto_sparse_poisson_tv_zero`, `asymptotic_main_theorems_nonvacuous` |
