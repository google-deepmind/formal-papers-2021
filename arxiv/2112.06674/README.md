# Recalibration of Predictive Models as Approximate Probabilistic Updates (`arXiv:2112.06674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors:** Evan T. R. Rosenman and Santiago Olivella
* **Title:** *Recalibration of Predictive Models as Approximate Probabilistic Updates*
* **arXiv Version:** `arXiv:2112.06674v1` (https://arxiv.org/abs/2112.06674)
* **Namespace:** `Papers.arxiv_2112_06674`

## Overview and Scope

This directory contains a Lean 4 formalization of `arXiv:2112.06674v1`, proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper analyzes two post-hoc recalibration methods for adjusting an $N$-vector of binary
predictive probabilities $p_i \in (0, 1)$ ($i \in \mathcal{V}$) so that the recalibrated scores
sum to an observed aggregate total $D$:

1. **Logit-shift recalibration (Section 1 & Appendix A):** finding the unique multiplier
   $\alpha > 0$ such that $\tilde p_i = f(p_i, \alpha) = \frac{1}{1 + \frac{1 - p_i}{p_i}\alpha}$
   satisfies $\sum_{i \in \mathcal{V}} \tilde p_i = D$. Appendix A characterizes $\tilde p_i$ as
   the unique global minimizer of the aggregate Bernoulli Kullback–Leibler divergence
   $\sum_{i \in \mathcal{V}} D_{\mathrm{KL}}(\tilde p_i \,\|\, p_i)$ subject to
   $\sum_{i \in \mathcal{V}} \tilde p_i = D$ and shows that for logistic regression probabilities
   $p_i = \frac{e^{\beta_0 + \boldsymbol{x}_i^T \boldsymbol{\beta}}}{1 + e^{\beta_0 + \boldsymbol{x}_i^T \boldsymbol{\beta}}}$,
   the transformation shifts the intercept by $-\log \alpha$.
2. **Exact Poisson–Binomial posterior update (Section 2 & Section 3.1):** modeling independent
   binary outcomes $W_i \sim \mathrm{Bern}(p_i)$ and computing
   $$p_i^\star = \mathbb{P}\!\left(W_i = 1 \;\middle|\; \sum_{j \in \mathcal{V}} W_j = D\right)
     = p_i \frac{\mathbb{P}(\sum_{j \neq i} W_j = D - 1)}
                {\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D)}
     = \frac{1}{1 + \frac{1 - p_i}{p_i}\phi_i},$$
   where $\phi_i = \mathbb{P}(\sum_{j \neq i} W_j = D) / \mathbb{P}(\sum_{j \neq i} W_j = D - 1)$
   is the leave-one-out Poisson–Binomial consecutive-mass ratio.

The formalization covers all mathematical definitions, equations, theorems, and appendix proofs of
the preprint across four Lean modules:

* **Section 1, Section 5 & Appendix A (`LogitShift.lean`):** strict monotonicity and continuity of
  the logit shift, intermediate-value existence and uniqueness of $\alpha > 0$ for
  $0 < D < |\mathcal{V}|$, canonical `InformationTheory.binaryKLDiv`, `InformationTheory.binaryKL`,
  and `InformationTheory.klDiv` bridges on `Optimization.CrossEntropy.bernoulliProdMeasure`,
  Slater's interior feasibility condition (`slater_condition_optProb`), KKT Lagrangian stationarity,
  exact Bregman-type KL decomposition, global optimality and uniqueness of $\tilde p_i$, the
  $-\log \alpha$ logistic regression intercept shift (`logitShiftUnit_logisticProb`), and a
  refutation of the Section 1 (line 74) sign typo $+\log \alpha$
  (`logitShiftUnit_logisticProb_ne_add_log`; see `## Formalization Notes` below).
* **Section 2, Section 3.1, Section 5, Appendix B & Appendix C (`PosteriorBounds.lean`):** strong
  two-index and consecutive log-concavity of the Poisson–Binomial distribution on $\mathbb{Z}$ and
  $\mathbb{N}$ (Wang's inequality, Equation (6)), the adjoining-one-trial recursion (Footnote 1),
  conditional probability realization of $p_i^\star$ on any probability space $(\Omega, P)$
  carrying independent Bernoulli random variables $W_j \sim \mathrm{Bern}(p_j)$ both as a probability
  ratio (`condProb_bernoulli_given_sum_eq_posteriorScore`) and via Mathlib's `ProbabilityTheory.cond`
  (`cond_bernoulli_given_sum_eq_posteriorScore`), the sum-to-$D$ identity $\sum_i p_i^\star = D$,
  Equation (3) ($f(p_i, \phi_i) = p_i^\star$), Theorem 1 ($\min_i \phi_i \le \alpha \le \max_i \phi_i$),
  Theorem 2 ($\mathbb{P}(S = D + 1)/\mathbb{P}(S = D) \le \phi_i \le \mathbb{P}(S = D)/\mathbb{P}(S = D - 1)$),
  and order preservation of $p_i^\star$.
* **Section 3.2 & Appendix D Finite-Sample Bounds (`ErrorBounds.lean`):** Inequality (4) combining
  Theorems 1 and 2 (`double_bounds_alpha_and_phi`), the relative deviation bound on
  $|\alpha - \phi_i| / \phi_i$, the exact second-order Taylor decomposition of
  $\tilde p_i - p_i^\star$ around $\phi_i$, the uniform $1/4$ bound on the linear sensitivity
  factor, the exact finite-sample error bound
  $|\tilde p_i - p_i^\star| \le \frac{1}{4}\left(\frac{\mathbb{P}(S = D)^2}{\mathbb{P}(S = D - 1)\,\mathbb{P}(S = D + 1)} - 1\right)$,
  and Poisson–Binomial variance maximality $\sum_j p_j(1 - p_j) \le |\mathcal{V}| / 4$ with
  equality if and only if $p_j = 1/2$ for all $j$ (`ProbabilityTheory.poissonBinomialVar`).
* **Section 3.2 & Appendix D Asymptotics, Exponential Tilting & Counterexamples (`Asymptotics.lean`):**
  the exact Gaussian density curvature identity
  $\frac{\psi(D)^2}{\psi(D - 1)\,\psi(D + 1)} - 1 = \exp(1 / \sigma^2) - 1$ for
  $\psi(d) = \mathcal{N}(\mu, \sigma^2)(d)$ (`ProbabilityTheory.gaussianPDFReal`) in Equation (8),
  exact exponential tilting invariance showing that replacing $p$ by
  $\tilde p = \mathrm{logitShiftScoreUnit}\,p\,D$ centers the mean at $D$ while preserving the
  consecutive-mass curvature ratio gap identically (`poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit`),
  non-asymptotic and `Asymptotics.IsBigO` forms of Theorem 3 proved via
  `PaperLib.Probability.AntiConcentration.PoissonBinomialCurvature` without any unproved
  curvature hypothesis (`abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var`,
  `bounds_on_error_isBigO_tilted`, `bounds_on_error_isBigO_of_var_isBigO`,
  `bounds_on_error_isBigO_of_sum_eq`, and `bounds_on_error_isBigO_of_const`), non-vacuity witnesses
  (`isBigO_central_fairCoin_ratio_gap`, `heterogeneousCentral_bounds_on_error_witness`, and
  `benchmarkParams_joint_theorems`), and compiling counterexamples at the extreme tail $D_n = 1$
  (`not_isBigO_poissonBinomial_ratio_gap_tail` and `not_isBigO_logitShiftScore_sub_posteriorScore_tail`;
  see `## Formalization Notes` below).

Section 4 of the preprint reports an empirical Monte Carlo simulation study on $1{,}000$ simulated
units and contains no formal mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Section 1, Section 5, Appendix A, Appendix B helper | `Papers/arxiv_2112_06674/LogitShift.lean` | Single-unit logit shift $f(p, \alpha)$, aggregate functions $g(\boldsymbol{p}, \boldsymbol{\alpha})$ and $h(\alpha)$, existence and uniqueness of $\alpha > 0$ solving Equation (1), calibrated scores $\tilde p_i$, order preservation, Bernoulli KL divergence optimization (Equation (5)) bridged to `InformationTheory.klDiv`, Slater's condition, KKT stationarity, global optimality/uniqueness, and logistic regression intercept shift $-\log \alpha$ (plus refutation of the Section 1 $+\log \alpha$ sign typo). |
| Section 2, Section 3.1, Section 5, Appendix B, Appendix C | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Adjoining-one-trial recursion (Footnote 1), Wang's log-concavity inequality for the Poisson–Binomial distribution (Equation (6)), exact posterior update $p_i^\star = p_i \xi_i$ (Equation (2)), conditional probability realization on independent Bernoulli trials (including `ProbabilityTheory.cond`), sum-to-$D$ identity, leave-one-out ratios $\phi_i$, Equation (3), Theorem 1, Theorem 2, Equation (7), and order preservation of $p_i^\star$. |
| Section 3.2, Appendix D (finite-sample bounds) | `Papers/arxiv_2112_06674/ErrorBounds.lean` | Outer consecutive-mass ratios $L(p, D)$ and $U(p, D)$, Inequality (4), relative deviation bound on $|\alpha - \phi_i| / \phi_i$, exact second-order Taylor decomposition of $\tilde p_i - p_i^\star$, uniform $1/4$ sensitivity bound, exact finite-sample ratio-gap error bound on $|\tilde p_i - p_i^\star|$, Poisson–Binomial mean $\mu$, and variance maximality $\sigma^2 \le |\mathcal{V}| / 4$ on `ProbabilityTheory.poissonBinomialVar`. |
| Section 3.2, Appendix D (Equation (8)) | `Papers/arxiv_2112_06674/Asymptotics.lean` | Gaussian density curvature identity (Equation (8)), exponential tilting invariance of consecutive-mass ratios, unconditional tilted-variance / calibrated-mean / comparable-variance forms of Theorem 3, homogeneous calibration identity, homogeneous and heterogeneous central witnesses, extreme-tail counterexamples at $D_n = 1$, and heterogeneous three-voter joint benchmark. |

## Mathematical Fidelity Table

| Source Item | Location | Informal Statement Summary | Lean Declaration(s) | File | Status | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Equation (1) | Section 1, lines 63–66; Section 3.1, line 127 | Unique $\alpha > 0$ solving $h(\alpha) = \sum_{i \in \mathcal{V}} \frac{1}{1 + \frac{1 - p_i}{p_i}\alpha} = D$ and defining $\tilde p_i = f(p_i, \alpha)$ | `logitShiftUnit`, `logitShiftSum`, `existsUnique_pos_logitShiftSum_eq`, `logitShiftAlpha`, `logitShiftScore`, `logitShiftScoreUnit`, `sum_logitShiftScore` | `Papers/arxiv_2112_06674/LogitShift.lean` | Formalized | Proved for any finite index type $\iota$, $p_i \in (0, 1)$, and $0 < D < |\iota|$. |
| Equation (2) | Section 2, lines 98–104 | Posterior update $p_i^\star = \mathbb{P}(W_i = 1 \mid \sum_j W_j = D) = p_i \xi_i$ with $\sum_i p_i^\star = D$ | `posteriorRatioXi`, `posteriorScore`, `measureReal_inter_bernoulli_sum_eq`, `condProb_bernoulli_given_sum_eq_posteriorScore`, `cond_bernoulli_given_sum_eq_posteriorScore`, `sum_posteriorScore` | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Realized via `iIndepFun`, `HasLaw (W j) Ber(1, 0, p j) P`, and `ProbabilityTheory.cond`. |
| Footnote 1 | Section 3.1, line 116 | Adjoining-one-trial recursion $\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = D) = p_i \mathbb{P}(\sum_{j \neq i} W_j = D - 1) + (1 - p_i)\mathbb{P}(\sum_{j \neq i} W_j = D)$ | `poissonBinomialMeasure_real_singleton_recursion`, `poissonBinomialIntPMF_recursion` | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Proved on $\mathbb{N}$ ($D \ge 1$) and unconditionally on $\mathbb{Z}$. |
| Equation (3) | Section 3.1, lines 120–126 | Pointwise and summed identity $f(p_i, \phi_i) = p_i^\star$ and $\sum_{i \in \mathcal{V}} f(p_i, \phi_i) = D$ | `leaveOneOutRatioPhi`, `logitShiftUnit_leaveOneOutRatioPhi`, `sum_logitShiftUnit_leaveOneOutRatioPhi`, `logitShiftVecSum_leaveOneOutRatioPhi` | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Exact match. |
| Theorem 1 | Section 3.1, lines 148–151; Appendix B, lines 332–335 | $\min_i \phi_i \le \alpha \le \max_i \phi_i$ | `logitShiftVecSum`, `logitShiftVecSum_lt_of_le_of_lt`, `inf'_leaveOneOutRatioPhi_le_of_logitShiftSum_eq`, `le_sup'_leaveOneOutRatioPhi_of_logitShiftSum_eq`, `bounds_on_alpha` | `Papers/arxiv_2112_06674/LogitShift.lean`, `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Proved via strict monotonicity of $g(\boldsymbol{p}, \boldsymbol{\alpha})$ as in Appendix B. |
| Equation (6) | Appendix C, lines 338–340 | Wang's log-concavity inequality $\mathbb{P}(\sum_{j \neq i} W_j = D - 2)\,\mathbb{P}(\sum_{j \neq i} W_j = D) \le \mathbb{P}(\sum_{j \neq i} W_j = D - 1)^2$ | `poissonBinomialIntPMF_mul_le_mul`, `poissonBinomialIntPMF_logConcave`, `poissonBinomialIntPMF_leaveOneOut_logConcave`, `poissonBinomialMeasure_leaveOneOut_logConcave`, `poissonBinomialMeasure_leaveOneOut_logConcave_succ` | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Proved by induction on linear Bernoulli generating factors. |
| Equation (7) & Theorem 2 | Section 3.1, lines 165–168; Appendix C, lines 337–359 | Uniform outer bounds $\frac{\mathbb{P}(\sum_j W_j = D + 1)}{\mathbb{P}(\sum_j W_j = D)} \le \phi_i \le \frac{\mathbb{P}(\sum_j W_j = D)}{\mathbb{P}(\sum_j W_j = D - 1)}$ | `leaveOneOut_mul_full_sub_one_le`, `full_add_one_mul_leaveOneOut_sub_one_le`, `bounds_on_phi` | `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Proved by combining log-concavity with the adjoining-one-trial recursion. |
| Inequality (4) | Section 3.2, lines 194–198 | Combined four-step inequality chain $L(p, D) \le \min_i \phi_i \le \alpha \le \max_i \phi_i \le U(p, D)$ | `lowerRatioBound`, `upperRatioBound`, `double_bounds_alpha_and_phi`, `lowerRatioBound_le_logitShiftAlpha_and_le_upperRatioBound` | `Papers/arxiv_2112_06674/ErrorBounds.lean` | Formalized | Exact match. |
| Theorem 3 & Equation (8) | Section 3.2, lines 202–205; Appendix D, lines 360–385 | Relative error bound on $|\alpha - \phi_i| / \phi_i$, Taylor expansion of $\tilde p_i - p_i^\star$, $1/4$ sensitivity bound, Gaussian ratio identity $\frac{\psi(D)^2}{\psi(D - 1)\psi(D + 1)} - 1 = \exp(1 / \sigma^2) - 1$, and $\tilde p_i - p_i^\star = \mathcal{O}(1 / \sum_j p_j(1 - p_j))$ approximation rate | `abs_logitShiftAlpha_sub_leaveOneOutRatioPhi_div_le`, `upperRatioBound_sub_lowerRatioBound_div_eq`, `logitShiftSensitivity`, `abs_logitShiftSensitivity_le_quarter`, `logitShiftScore_sub_posteriorScore_taylor`, `abs_logitShiftScore_sub_posteriorScore_le_quarter_mul_ratio_gap`, `normalDensityPsi_sq_div_sub_one_mul_add_one`, `bounds_on_error_gaussian_isBigO`, `poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit`, `abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var`, `bounds_on_error_isBigO_tilted`, `bounds_on_error_isBigO_of_var_isBigO`, `bounds_on_error_isBigO_of_sum_eq`, `bounds_on_error_isBigO_of_const`, `isBigO_central_fairCoin_ratio_gap`, `heterogeneousCentral_bounds_on_error_witness`, `not_isBigO_poissonBinomial_ratio_gap_tail`, `not_isBigO_logitShiftScore_sub_posteriorScore_tail` | `Papers/arxiv_2112_06674/ErrorBounds.lean`, `Papers/arxiv_2112_06674/Asymptotics.lean` | Repaired (see Formalization Notes) | Proves the exact finite-sample bound, unconditional tilted-variance / calibrated-mean / comparable-variance asymptotic forms via exponential tilting and `PaperLib.Probability.AntiConcentration.PoissonBinomialCurvature` (with zero unproved curvature hypotheses), and tail counterexamples at $D_n = 1$. |
| Variance maximality & homogeneous calibration | Section 3.2, lines 237–238 | Poisson–Binomial variance $\sigma^2 = \sum_j p_j(1 - p_j) \le |\mathcal{V}| / 4$ is maximized if and only if $p_j = 1/2$ for all $j$, where $\tilde p_i = p_i^\star = D / |\mathcal{V}|$ | `poissonBinomialVar_le_card_div_four`, `poissonBinomialVar_eq_card_div_four_iff`, `logitShiftScore_eq_posteriorScore_of_const` | `Papers/arxiv_2112_06674/ErrorBounds.lean`, `Papers/arxiv_2112_06674/Asymptotics.lean` | Formalized | Stated directly on canonical `ProbabilityTheory.poissonBinomialVar`. |
| Order preservation | Section 5, lines 288–289 | Both $\tilde p_i$ and $p_i^\star$ preserve the ordering of the prior probabilities $p_i$ | `logitShiftScore_le_logitShiftScore_iff`, `logitShiftScore_lt_logitShiftScore_iff`, `posteriorScore_le_posteriorScore_iff`, `posteriorScore_lt_posteriorScore_iff` | `Papers/arxiv_2112_06674/LogitShift.lean`, `Papers/arxiv_2112_06674/PosteriorBounds.lean` | Formalized | Both non-strict ($\le$) and strict ($<$) equivalences proved. |
| Equation (5) & KL divergence characterization | Appendix A, lines 302–324 | $\tilde p_i = f(p_i, \alpha)$ uniquely minimizes $\sum_i D_{\mathrm{KL}}(\tilde p_i \,\|\, p_i)$ subject to $\sum_i \tilde p_i = D$ with KKT multiplier $\gamma = \log \alpha$ | `bernoulliKLTerm`, `bernoulliKLTerm_eq_binaryKLDiv`, `logitShiftKLObj`, `logitShiftKLObj_eq_toReal_klDiv_bernoulliProdMeasure`, `slater_condition_optProb`, `logitShiftLagrangian`, `hasDerivAt_logitShiftLagrangian_coord`, `kkt_stationarity_logitShiftUnit`, `deriv_logitShiftLagrangian_at_logitShiftScore`, `logitShiftKLObj_sub_logitShiftUnit`, `logitShiftKLObj_le_of_sum_eq`, `logitShiftKLObj_eq_iff_of_sum_eq`, `klDiv_bernoulliProdMeasure_le_of_sum_eq`, `klDiv_bernoulliProdMeasure_eq_iff_of_sum_eq` | `Papers/arxiv_2112_06674/LogitShift.lean` | Formalized | Bridged to `InformationTheory.klDiv` on `Optimization.CrossEntropy.bernoulliProdMeasure` with Slater feasibility and global optimality/uniqueness. |
| Logistic regression intercept shift | Section 1, line 74; Appendix A, lines 323–330 | For $p_i = \frac{e^{\eta_i}}{1 + e^{\eta_i}}$ with $\eta_i = \beta_0 + X_i \beta$, $f(p_i, \alpha) = \frac{e^{\eta_i - \log \alpha}}{1 + e^{\eta_i - \log \alpha}}$ | `logisticProb`, `logitShiftUnit_logisticProb_eq_one_div`, `logitShiftUnit_logisticProb_eq_shifted_exp`, `logitShiftUnit_logisticProb`, `logitShiftUnit_logisticProb_ne_add_log` | `Papers/arxiv_2112_06674/LogitShift.lean` | Repaired (see Formalization Notes) | Proves Appendix A's $-\log \alpha$ shift and refutes Section 1's $+\log \alpha$ sign typo for all $\alpha > 0, \alpha \ne 1$. |

## Formalization Notes

### 1. Theorem 3 (`main.tex:202–205`) and Appendix D, Equation (8) (`main.tex:364–373`, `arXiv:2112.06674v1`)

* **Observation:** Theorem 3 states that for large sample sizes,
  $\tilde p_i = p_i^\star + \mathcal{O}(1 / \sum_{j \in \mathcal{V}} p_j (1 - p_j))$.
  In Appendix D (`main.tex:364–373`), the derivation starts from the exact
  finite-sample inequality
  $$\frac{|\alpha - \phi_i|}{\phi_i} \le
    \frac{\mathbb{P}\!\left(\sum_{j \in \mathcal{V}} W_j = D\right)^2}
         {\mathbb{P}\!\left(\sum_{j \in \mathcal{V}} W_j = D - 1\right)
          \mathbb{P}\!\left(\sum_{j \in \mathcal{V}} W_j = D + 1\right)} - 1,$$
  and applies the uniform additive local limit bound of Siripraparat and Neammanee (2021),
  $\sup_d |\mathbb{P}(\sum_{j \in \mathcal{V}} W_j = d) - \psi(d)| \le C_1 / \sigma^2$, to replace
  the discrete probability ratio by the Gaussian density ratio
  $\psi(D)^2 / (\psi(D - 1)\,\psi(D + 1)) - 1 = \exp(1 / \sigma^2) - 1 = \mathcal{O}(1 / \sigma^2)$.
  Because the local limit bound is additive, dividing by $\mathbb{P}(\sum_j W_j = D \pm 1)$
  preserves the $\mathcal{O}(1 / \sigma^2)$ relative rate only when $D$ does not lie in an extreme
  tail where the exponentially tilted Poisson–Binomial variance
  $\tilde\sigma^2 = \sum_{j \in \mathcal{V}} \tilde p_j(1 - \tilde p_j)$ collapses relative to
  $\sigma^2 = \sum_{j \in \mathcal{V}} p_j(1 - p_j)$.
* **Counterexamples (proved under standard Lean axioms):**
  * `Papers.arxiv_2112_06674.not_isBigO_poissonBinomial_ratio_gap_tail`: for the fair-coin
    profile $p_{n,j} = 1/2$ on $\mathrm{Fin}(n + 3)$ ($\sigma_n^2 = (n + 3) / 4 \to \infty$) at the
    tail tally $D_n = 1$, the discrete consecutive-mass ratio gap equals $(n + 4)/(n + 2) \ge 1$
    and is not $\mathcal{O}(1 / \sigma_n^2)$.
  * `Papers.arxiv_2112_06674.not_isBigO_logitShiftScore_sub_posteriorScore_tail`: for the
    heterogeneous profile `tailCounterexampleParams n` on $\mathrm{Fin}(n + 3)$ ($p_{n,0} = (n + 1)/(n + 2)$,
    $p_{n,j} = 1/2$ for $j \ne 0$, $\sigma_n^2 \ge (n + 2)/4 \to \infty$) at $D_n = 1$, unit $i = 0$
    satisfies $|\tilde p_{n,0} - p_{n,0}^\star| > 2 / 45$ for all $n \ge 3$ while $1 / \sigma_n^2 \to 0$.
* **Repaired statements:**
  * Exponential tilting invariance
    (`Papers.arxiv_2112_06674.poissonBinomialMeasure_ratio_gap_logitShiftScoreUnit`) shows that
    replacing $p$ by $\tilde p = \mathrm{logitShiftScoreUnit}\,p\,D$ centers the mean at $D$ while
    preserving the discrete curvature ratio gap identically, yielding the finite-sample bound
    $|\tilde p_i - p_i^\star| \le \frac{400}{3\tilde\sigma^2}$ for $\tilde\sigma^2 \ge 534$
    (`Papers.arxiv_2112_06674.abs_logitShiftScore_sub_posteriorScore_le_div_tilted_var`) and the
    sharp asymptotic bounds `Papers.arxiv_2112_06674.bounds_on_error_isBigO_tilted`,
    `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_var_isBigO` (when $\tilde\sigma_n^2 \to \infty$
    and $\sigma_n^2 = \mathcal{O}(\tilde\sigma_n^2)$),
    `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_sum_eq` (unconditionally when
    $\sum_j p_{n,j} = D_n$), and `Papers.arxiv_2112_06674.bounds_on_error_isBigO_of_const`
    (homogeneous populations), alongside the non-vacuity witnesses
    `Papers.arxiv_2112_06674.isBigO_central_fairCoin_ratio_gap` and
    `Papers.arxiv_2112_06674.heterogeneousCentral_bounds_on_error_witness`.

### 2. Logistic Regression Intercept Shift Sign (`main.tex:74` vs. Appendix A `main.tex:326–330`, `arXiv:2112.06674v1`)

* **Observation:** Section 1 (`main.tex:74`) summarizes the logistic-regression characterization as
  shifting the intercept by $+\log(\alpha)$, whereas Appendix A (`main.tex:326–330`)
  explicitly derives the intercept shift $-\log(\alpha)$ under the paper's parametrization
  $p_i = \frac{\exp(\beta_0 + X_i \beta)}{1 + \exp(\beta_0 + X_i \beta)}$ and
  $\tilde p_i = \frac{1}{1 + \frac{1 - p_i}{p_i}\alpha}$.
* **Lean declarations:** `Papers.arxiv_2112_06674.logitShiftUnit_logisticProb` proves the exact
  $-\log(\alpha)$ identity from Appendix A, and
  `Papers.arxiv_2112_06674.logitShiftUnit_logisticProb_ne_add_log` proves under standard Lean
  axioms that $\tilde p_i \ne \mathrm{logisticProb}(\beta_0 + \log \alpha, X_i, \beta)$ for all
  $(\beta_0, X_i, \beta)$ and every $\alpha > 0$ with $\alpha \ne 1$.

## Source & Attribution

* **Title:** *Recalibration of Predictive Models as Approximate Probabilistic Updates*
* **Authors / Creators:** Evan T. R. Rosenman and Santiago Olivella
* **Source:** [https://arxiv.org/abs/2112.06674](https://arxiv.org/abs/2112.06674) (`arXiv:2112.06674v1`)
* **Copyright Notice:** Copyright © 2021 Evan T. R. Rosenman, Santiago Olivella. Retained under the license below.
* **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([full legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties:** Pursuant to Section 5 of CC BY 4.0, the work is provided "as-is" and "as-available", without representations or warranties of any kind, express, implied, statutory, or otherwise.
* **Modification / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2112_06674/`, `Papers/arxiv_2112_06674.lean`, and the accompanying `README.md` file are an AI-generated formalization adapted from the source arXiv preprint `arXiv:2112.06674v1`.
* **Non-Endorsement:** Nothing in this formalization constitutes or implies permission to assert or imply that the original authors or attribution parties endorse this adaptation or its use.
