# Formalization of `arXiv:2106.08610v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Fragile Rates of Linear Feedback Coding Schemes of Gaussian
Channels with Memory* by Charalambos D. Charalambous, Christos Kourtellaris, and Themistoklis
Charalambous (`arXiv:2106.08610v1`).

## Formalization Notes

Source paper: Charalambos D. Charalambous, Christos Kourtellaris, and Themistoklis Charalambous,
*On the Fragile Rates of Linear Feedback Coding Schemes of Gaussian Channels with Memory*,
`arXiv:2106.08610v1` (`AGN_Fed_Comments_2021-06-10_Arxiv.tex`).

The notes below record compiled mathematical discrepancies and clarifications identified during
formalization, each paired with a machine-checked counterexample on canonical carriers and a
verified repaired statement in `namespace Papers.arxiv_2106_08610`.

### 1. Initial gain ratio $\chi_2$ omits a square (Section I-C, Fact 3 eq. (I.25) and `(B2)` eq. (I.34))

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section I-C, Fact 3 (eq. (I.25)) and
  problem `(B2)` (eq. (I.34)).
- **Statement in source**: The initial ratio $\chi_2 = |g_2 / g_1|$ is written as
  $\chi_2 = 1 + \kappa_1 / K_W$ (and $\chi_2 = 1 + \kappa / K_W$ under constant step power).
- **Issue**: From $g_1^2 = \kappa_1$, $\Sigma_1 = K_W / (g_1^2 + K_W)$, and $g_2^2 \Sigma_1 = \kappa_2$,
  one obtains $(g_2 / g_1)^2 = (1 + \kappa_1 / K_W)(\kappa_2 / \kappa_1)$; under constant step power
  $\kappa_1 = \kappa_2 = \kappa > 0$, this gives $\chi_2^2 = 1 + \kappa / K_W$, i.e.,
  $\chi_2 = \sqrt{1 + \kappa / K_W}$, not $1 + \kappa / K_W$.
- **Counterexample**: At $K_W = 1$, $c = 1/2$, $\kappa = 3$, Butman's constant-step-power strategy
  satisfies $\kappa_1 = \kappa_2 = 3$ and $|g_2 / g_1| = 2 \ne 4 = 1 + \kappa / K_W$.
  Formalized in `ButmanReductions.lean` (`counterexample_ihara_8_chi2_unsquared`) and on a genuine
  Gaussian probability space in `ChannelOptimality.lean` (`counterexample_ihara_8_chi2_prob`).
- **Formalized statement**: `butmanChi_zero_sq_eq` proves
  $|g_1 / g_0|^2 = (1 + \kappa_0 / K_W) (\kappa_1 / \kappa_0)$ (in 0-based indexing) and
  `abs_div_butmanB2Gains_eq_butmanB2Chi` proves $|g_{k+1}^* / g_k^*| = \chi_k$ with
  $\chi_0 = \sqrt{1 + \kappa / K_W}$.

### 2. Remark 1.3 omits the nonzero-limit hypothesis $|g| > 0$ (Section I-C, Remark 1.3)

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section I-C, Remark 1.3.
- **Statement in source**: "In fact, if $|g_n|, n=1,2,\ldots$ converges to $|g|$ then necessarily
  $\chi_n, n=1,2,\ldots$ converges to $\chi = 1$, and the value of the lower bound is
  $\frac{1}{2} \log \chi^2 = 0$."
- **Issue**: When $|g| = 0$, the ratio $|g_{n+1} / g_n|$ need not converge to $1$, and
  $\frac{1}{2} \log \chi^2$ can be strictly negative rather than $0$.
- **Counterexample**: The nonzero sequence $g_n = 2^{-n}$ satisfies $|g_n| \to 0$, while
  $\chi_n = |g_{n+1} / g_n| = 1/2 \ne 1$ for all $n$ and $\frac{1}{2} \log (1/2)^2 = -\log 2 \ne 0$.
  Formalized in `RatioTest.lean` (`counterexample_remark_1_3_zero_limit`).
- **Amended statements**: If $|g_n| \to L$ with $L > 0$, then $|g_{n+1} / g_n| \to 1$ and
  $\frac{1}{2} \log 1^2 = 0$ (`ratio_tendsto_one_of_abs_tendsto_pos`). Without requiring $L > 0$,
  if $|g_n|$ is bounded above and $|g_{n+1} / g_n| \to \chi$, then $0 \le \chi \le 1$ and the
  truncated lower bound $\frac{1}{2} \log \max(1, \chi^2)$ vanishes
  (`truncated_rate_zero_of_bddAbove_abs`).

### 3. Initial transmit power $\kappa_1$ in Theorem 2.1(b) (Section II, Theorem 2.1(b))

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section II, Theorem 2.1(b) (initial
  transmit power formula for $\kappa_1$).
- **Statement in source**: $\kappa_1 = \frac{g_1^2 K_\Theta K_{V_1}}{g_1^2 K_\Theta + K_{V_1}}$.
- **Issue**: Because $X_1 = g_1 \Theta$ with $\Theta \sim \mathcal{N}(0, K_\Theta)$, the initial
  transmit power is $\kappa_1 = \mathbb{E}[X_1^2] = g_1^2 K_\Theta$ (as already stated in
  Theorem 2.1(a)); the right-hand side printed in Theorem 2.1(b) is instead $g_1^2 \Sigma_1$.
- **Counterexample**: At $K_\Theta = K_{V_1} = K_W = 1$, $c = 0$, $g_1 = 1$, one has
  $\mathbb{E}[X_1^2] = 1 \ne 1/2 = \frac{g_1^2 K_\Theta K_{V_1}}{g_1^2 K_\Theta + K_{V_1}}$.
  Formalized algebraically in `ButmanReductions.lean` (`counterexample_inn_b_14a`) and on a genuine
  Gaussian probability space in `ChannelOptimality.lean` (`counterexample_inn_b_14a_prob`).
- **Formalized statement**: `stepPowerRec_zero_eq` and `butmanStepPower_eq_noInit` (packaged in
  `theorem_2_1_b_noInit` and `corollary_2_1_b_withInit`) prove $\mathbb{E}[X_1^2] = g_1^2 K_\Theta$.

### 4. Spurious denominator factor $K_\Theta K_{V_1}$ in Theorem 2.1(b) (Section II, Theorem 2.1(b))

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section II, Theorem 2.1(b) (stationary
  mutual information expression, gain-ratio recursion, and proof).
- **Statement in source**: The stationary mutual information and ratio recursion contain the
  normalized power ratio $\frac{\kappa_t}{K_W K_\Theta K_{V_1}}$ rather than $\frac{\kappa_t}{K_W}$.
- **Issue**: In the algebraic derivation in the proof of Theorem 2.1(b), the numerator factor
  $K_\Theta K_{V_1}$ in $g_t^2 (1 - c_t g_{t-1}/g_t)^2 K_\Theta K_{V_1}$ was omitted when
  factoring out $\mathrm{SNR}_{t-1} + K_W K_{V_1}$; dividing by $\kappa_t = g_t^2 K_W K_\Theta K_{V_1}
  / (\mathrm{SNR}_{t-1} + K_W K_{V_1})$ then cancels $K_\Theta K_{V_1}$ and leaves
  $\kappa_t / K_W$, not $\kappa_t / (K_W K_\Theta K_{V_1})$.
- **Counterexample**: At $K_\Theta = 2$, $K_{V_1} = 1$, $K_W = 1$, $c_t = 1/2$, $g_t = (-2)^{t-1}$,
  $n = 2$, the actual mutual information $I(\Theta; Y^2)$ strictly disagrees with the stationary
  mutual information formula printed in Theorem 2.1(b).
  Formalized in `ButmanReductions.lean` (`counterexample_inn_b_15`) and on a genuine Gaussian
  probability space in `ChannelOptimality.lean` (`counterexample_inn_b_15_prob`).
- **Formalized statement**: `butmanMutualInfoFormula_stationary_eq` (and `theorem_2_1_b_noInit`,
  `corollary_2_1_b_withInit`) prove the formula with $\kappa_t / K_W$.

### 5. Missing square on signed gain ratios $\chi_{t+1}$ in Theorem 2.1(b) (Section II, Theorem 2.1(b))

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section II, Theorem 2.1(b) (signed
  gain-ratio mutual information expression, ratio recursion, and proof).
- **Statement in source**: Defining signed $\chi_t := g_t / g_{t-1}$, Theorem 2.1(b) states
  $\chi_{t+1} = \{1 + (1 - c_t / \chi_t)^2 \frac{\kappa_t}{K_{W_t} K_\Theta K_{V_1}}\}
  \frac{\kappa_{t+1}}{\kappa_t}$, and writes $\log(\chi_{t+1} \kappa_t / \kappa_{t+1})$ in the
  mutual information expression.
- **Issue**: Because $\kappa_{t+1} / \kappa_t = (g_{t+1} / g_t)^2 (\Sigma_t / \Sigma_{t-1})$,
  the ratio of successive denominators $(\mathrm{SNR}_t + K_W K_{V_1}) / (\mathrm{SNR}_{t-1} + K_W K_{V_1})$
  equals $\chi_{t+1}^2 \kappa_t / \kappa_{t+1}$, not $\chi_{t+1} \kappa_t / \kappa_{t+1}$. In
  particular, for alternating gains $g_t = (-2)^{t-1}$, $\chi_{t+1} = -2 < 0$, so the unsquared
  recursion is negative while the right-hand side is positive, and the unsquared logarithm argument
  is negative.
- **Counterexample**: At $K_\Theta = 2$, $K_{V_1} = 1$, $K_W = 1$, $c_t = 1/2$, $g_t = (-2)^{t-1}$,
  $\chi_3 = -2 < 0$ violates both the unsquared recursion (with or without the $K_\Theta K_{V_1}$
  denominator) and the unsquared mutual information identity. Formalized in
  `ButmanReductions.lean` (`counterexample_inn_b_16_17`) and on a genuine Gaussian probability space
  in `ChannelOptimality.lean` (`counterexample_inn_b_16_17_prob`).
- **Formalized statement**: `butmanMutualInfoFormula_stationary_eq_chi_sq` (and `theorem_2_1_b_noInit`,
  `corollary_2_1_b_withInit`) prove the recursion and mutual information formula with $\chi_{t+1}^2$
  and $\kappa_t / K_W$.

### 6. Finite-horizon comparison of `(P2)` versus `(B2)` (Section I-D and Observation 1.2)

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Section I-D and Observation 1.2.
- **Statement in source**: Based on numerical optimization in MATLAB, Section I-D and Observation
  1.2 conclude that for finite $n$ (e.g., $n = 10$ at $K_\Theta = K_W = K_V = 1$, $c = 0.5$),
  problem `(P2)` (exact per-step power constraints $g_t^2 \Sigma_{t-1} = \kappa$ for all
  $t = 1, \dots, n$, without imposing Butman's sign condition) produces a sequence $g_1, \dots, g_n$
  with a strictly higher rate than `(B2)`.
- **Issue**: Under exact equal per-step power constraints $g_t^2 \Sigma_{t-1} = \kappa$, the
  triangle inequality $|g_t - c g_{t-1}| \le |g_t| + |c||g_{t-1}|$ together with an inductive
  monotone coupling of $1 / \Sigma_t$ shows that Butman's alternating-sign sequence `butmanB2Gains`
  achieves the exact global maximum of `(P2)` at every finite blocklength $n \in \mathbb{N}$ and
  every $K_W > 0$, $\kappa \ge 0$, $c \in \mathbb{R}$. Hence `(P2)` and `(B2)` have identical optimal
  values for every finite $n$, and no feasible `(P2)` sequence can strictly exceed `(B2)`.
- **Counterexample / disproof**: `butmanP2Rate_eq_butmanB2Rate` and
  `no_butmanP2_strictly_exceeds_butmanB2Rate` in `RateHierarchy.lean` prove
  $\frac{1}{n} C_n^{L,P2}(\kappa, v_0) = \frac{1}{n} C_n^{L,B2}(\kappa, v_0)$ for all
  $K_W > 0$, $\kappa \ge 0$, $c \in \mathbb{R}$, $n \in \mathbb{N}$, and
  `counterexample_observation_1_2_prob` in `ChannelOptimality.lean` establishes that no causal
  linear feedback coding scheme with constant per-step power $\mathbb{E}[X_t^2] = \kappa$ can
  strictly exceed `(B2)` at the paper's parameters $K_\Theta = K_W = 1$, $c = 1/2$.
- **Formalized statement**: The strict finite-horizon suboptimality of `(B2)` occurs when relaxing
  the *constant per-step* power constraint to the *total average* power constraint `(B1)` / `(P1)`:
  `butmanP1Rate_eq_butmanB1Rate` proves `(P1) = (B1)` for all $c \ne 0$, while the strict
  inequality `(B2) < (B1) = (P1)` at $n = 2$ is proved at three parameter settings:
  `counterexample_observation_1_2_prob` uses $(K_W = 1, c = 1/2, \kappa = 1, n = 2)$, whereas
  `butmanB2Rate_strict_lt_butmanB1Rate_fig3` uses $(K_W = 1, c = 1/2, \kappa = 362/225, n = 2)$
  and `butmanB2Rate_strict_lt_butmanB1Rate_two` uses $(K_W = 1, c = 1, \kappa = 362/225, n = 2)$.

### 7. Uniform positive lower bound in perturbation amplification (Abstract and Section I-C Discussion)

- **Location**: `AGN_Fed_Comments_2021-06-10_Arxiv.tex`, Abstract and Section I-C Discussion
  (following Theorem 1.3).
- **Statement in source**: The paper states that if the estimation error is perturbed by
  $\epsilon_n > 0$ "no matter how small", then $|g_n| \epsilon_n \to \infty$ as $n \to \infty$.
- **Issue**: Pointwise positivity $\epsilon_n > 0$ alone does not guarantee divergence if
  $\epsilon_n$ is allowed to decay faster than $|g_n|^{-1}$; for instance, with $g_n = 2^n$ and
  $\epsilon_n = (2^n (n + 1))^{-1} > 0$, one has $|g_n| \epsilon_n = (n + 1)^{-1} \to 0$.
- **Formalized statement**: `perturbation_amplification_tendsto_atTop` and
  `butmanInput_perturbed_amplification` in `RatioTest.lean` establish $|g_n| \epsilon_n \to +\infty$
  under the sharp uniform positive lower bound `0 < ε₀ ∧ ∀ᶠ n, ε₀ ≤ ε n`, formalizing the intended
  fixed-noise-floor fragility statement.

## Source & Attribution

- **Title**: *On the Fragile Rates of Linear Feedback Coding Schemes of Gaussian Channels with Memory*
- **Author(s)**: Charalambos D. Charalambous, Christos Kourtellaris, Themistoklis Charalambous
- **Copyright**: Copyright © 2021 Charalambos D. Charalambous, Christos Kourtellaris, Themistoklis Charalambous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08610 (`arXiv:2106.08610v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, theorem, corollary, observation, fact, and
remark in `arXiv:2106.08610v1` (`AGN_Fed_Comments_2021-06-10_Arxiv.tex`)
is formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axioms. All declarations live in
`namespace Papers.arxiv_2106_08610` and use canonical Gaussian probability, conditional
expectation, differential entropy, and mutual information carriers from `Mathlib`, `TauCeti`, and
`PaperLib`.

Empirical MATLAB simulation plots (Figures I.2 and I.3) are numerical illustrations rather than
mathematical theorems; the analytical claims stated in Section I-D and Observation 1.2 regarding
monotonicity, gain divergence, and the finite-horizon rate comparison among `(B2)`, `(P2)`, `(B1)`,
and `(P1)` are proved formally (including exact resolution of `(P2) = (B2) < (B1) = (P1)` in
`RateHierarchy.lean` and `ChannelOptimality.lean`; see `## Formalization Notes`).

## Module Map

Exported by [`Papers/arxiv_2106_08610.lean`](Papers/arxiv_2106_08610/):

| Module | Contents | Source correspondence |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2106_08610/Defs.lean) | Autoregressive Gaussian noise models (`IsARNoiseNoInit`, `IsARNoiseWithInit`), canonical probability-space existence witnesses, prefix $\sigma$-algebras, conditional-expectation Butman scheme, scalar Kalman recursions, general causal linear feedback functionals (`maxMutualInfoLinearTotal`, `maxMutualInfoLinearPointwise`, and `WithInit` variants), Butman sign strategy, `(B1)`/`(B2)`/`(P1)`/`(P2)` rates, and quartic root predicate | Section I-A (eqs. (I.1)--(I.11), Fig. I.1), Section I-C (Facts 1--7, Assumptions 1.1) |
| [`RatioTest.lean`](Papers/arxiv_2106_08610/RatioTest.lean) | Ratio test for real series and sequences + $L = 1$ inconclusiveness; existence, uniqueness, contraction, and convergence of Butman's quartic root $\chi$ and `(B2)` rate; monotonicity in blocklength $n$; unboundedness of feedback gains when $\chi > 1$; zero-rate regimes; Remark 1.3 counterexample and amended statements; perturbation amplification on `butmanInput` | Abstract, Section I-B (Conclusion `(C)`, Theorem 1.1), Section I-C (Fact 6, Theorem 1.3, Remark 1.3), Section I-D (monotonicity of `(B2)`) |
| [`KalmanFilter.lean`](Papers/arxiv_2106_08610/KalmanFilter.lean) | Explicit deterministic linear Kalman filter, invertible causal innovations-to-output continuous linear equivalence (`innovToOutputCLE`), joint Gaussianity, pairwise orthogonality, mutual independence (`kalmanExplicitInnov_iIndepFun`), marginal Gaussian laws, and exact step power | Section II, Theorem 2.1(a) |
| [`KalmanInnovations.lean`](Papers/arxiv_2106_08610/KalmanInnovations.lean) | Almost-sure equivalence between the explicit linear filter and the conditional-expectation Butman scheme; Gaussian innovations, recursive conditional mean, conditional/unconditional MSE, and transmit power for `IsARNoiseNoInit` and deterministic-drift invariance for `IsARNoiseWithInit` | Section I-A (Remark 1.1), Section II, Theorem 2.1(a) and Corollary 2.1(a) |
| [`KalmanEntropy.lean`](Papers/arxiv_2106_08610/KalmanEntropy.lean) | Unit-determinant invariance of differential entropy (`relDiffEntropy`), Gaussian mutual information formula (`mutualInfoRV_butmanOutput_noInit`, `mutualInfoRV_butmanOutput_withInit`), and differential entropy decomposition $I(\Theta; Y^n) = H(Y^n) - H(V^n) = \sum H(I_t) - H(V_1) - \sum H(W_t)$ | Section II, Theorem 2.1(a) and Corollary 2.1(a) |
| [`ButmanReductions.lean`](Papers/arxiv_2106_08610/ButmanReductions.lean) | Stationary-$K_W$ closed-form MSE, step power, and repaired squared-ratio identities; Butman sign-strategy identities, `butmanB2Gains` construction, constant-power rate reduction to `(B2)`, $c = 0$ boundary analysis, and algebraic counterexamples for eqs. (I.25)/(I.34) and Theorem 2.1(b) | Section I-C (Observation 1.1, Facts 1--5, Assumptions 1.1), Section II (Theorem 2.1(b), Proposition 2.2) |
| [`RateHierarchy.lean`](Papers/arxiv_2106_08610/RateHierarchy.lean) | Boundedness and nonemptiness of feasible sets, nonzero-gain perturbation equivalence for ratio-form suprema, exact equalities `(P2) = (B2)` and `(P1) = (B1)` ($c \ne 0$), monotonicity and limit of `(P2)`, and strict finite-horizon gap `(B2) < (B1)` at Figure I.3 parameters | Section I-B (Theorem 1.2 ratio form), Section I-C (Fact 7), Section I-D & Observation 1.2 |
| [`ChannelOptimality.lean`](Papers/arxiv_2106_08610/ChannelOptimality.lean) | Causal linear feedback optimality reduction (`exists_butman_dominating_causalLinearFeedback_noInit`, `withInit`), measure-theoretic Theorem 1.2(a)--(c), Proposition 2.1, Remark 1.1, Theorem 2.1(b), Corollary 2.1(b), Observation 1.1 & Proposition 2.2, and genuine probability-space formalization notes counterexamples | Section I-A (eq. (I.11), Remark 1.1), Section I-B (Theorem 1.2), Section II (Proposition 2.1, Theorem 2.1(b), Corollary 2.1(b), Proposition 2.2) |

## Verification

Build and audit the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2106_08610
lake exe axioms --module Papers.arxiv_2106_08610
```
