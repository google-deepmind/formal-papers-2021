# Quantification of Fracture Roughness by Change Probabilities and Hurst Exponents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.08661v1`, isolated in `namespace Papers.arxiv_2111_08661` and
located under `Papers/arxiv_2111_08661/`.

## Formalization Notes

The notes below record minor statement discrepancies and implicit boundary conditions encountered
while formalizing the compiled source `arxiv_2021-10-29.tex` of
**Tim Gutjahr, Sina Hale, Karsten Keller, Philipp Blum, and Steffen Winter**, *"Quantification of
fracture roughness by change probabilities and Hurst exponents"*, `arXiv:2111.08661v1` (DOI:
https://doi.org/10.1007/s11004-021-09985-3, licensed under CC BY 4.0). None of these points affect
the paper's main asymptotic conclusions (Theorem 1 and the statistical properties in Section 2.4
under their intended hypotheses); each item below is paired with both the repaired Lean statement
and a compiling counterexample in `namespace Papers.arxiv_2111_08661`.

---

### 1. Increment-Variance Positivity in Equation `(2)`

- **Compiled source (`arXiv:2111.08661v1`, Section 2.1, lines 247–252)**:
  For a zero-mean Gaussian process $(X_t)_{t \in [0, \infty[}$, Equation `(2)` (stated prior to
  Conditions `(A1)`–`(A4)`) writes, for all $\tau \in \,]0, \infty[$,
  $$p(\tau) = 1 - \frac{2}{\pi} \arcsin\!\left(\sqrt{\frac{\mathrm{Cov}(X_\tau - X_0, X_{2\tau} - X_\tau)}{2\sqrt{\mathrm{Var}(X_\tau - X_0)\,\mathrm{Var}(X_{2\tau} - X_\tau)}} + \frac{1}{2}}\right),$$
  without explicitly assuming $\mathrm{Var}(X_\tau - X_0) > 0$ and
  $\mathrm{Var}(X_{2\tau} - X_\tau) > 0$.
- **Note**:
  Without $\mathrm{Var}(X_\tau - X_0) > 0$ and $\mathrm{Var}(X_{2\tau} - X_\tau) > 0$, the
  correlation denominator $2\sqrt{\mathrm{Var}(X_\tau - X_0)\,\mathrm{Var}(X_{2\tau} - X_\tau)}$ in
  Equation `(2)` vanishes, and the quotient admits no consistent real extension across degenerate
  zero-mean Gaussian processes: when both increments vanish almost surely (for example for the
  constant centered Gaussian process $X_t(\omega) = \omega$ with $\omega \sim \mathcal{N}(0, 1)$),
  Definition 1 gives $p(\tau) = 0$, whereas when one increment has positive variance and the other
  vanishes almost surely, Definition 1 gives $p(\tau) = 1/2$.
- **Formalization**:
  - Amended theorem: `Papers.arxiv_2111_08661.changeProb_eq_arcsin_of_isGaussianProcess`
    (`ChangeProbability.lean`), assuming `0 < Var[X τ - X 0; P]` and
    `0 < Var[X (2 * τ) - X τ; P]`.
  - Compiling counterexample:
    `Papers.arxiv_2111_08661.exists_zeroMean_gaussianProcess_arcsin_counterexample`
    (`ProfileRoughness.lean`).

---

### 2. Integer-Delay Scope of Pattern Stationarity `(1)` Under `(A2)` and `(A3)`

- **Compiled source (`arXiv:2111.08661v1`, Section 2.1, lines 240–245)**:
  Following Equation `(1)`, line 244 notes that stationarity of pattern
  occurrences is implied, for a Gaussian process, *"in particular by the conditions `(A2)` and
  `(A3)` imposed later on in this section"*, where `(A3)` (lines 280–282) requires
  $\mathrm{Cov}(X_{t+\tau+1} - X_{t+\tau}, X_{t+1} - X_t)$ to be independent of $t \in [0, \infty[$
  (stationarity of *unit-step* increments).
- **Note**:
  Unit-step covariance stationarity `(A3)` implies shift-invariance of step-$n$ increment
  covariances at all *integer* delays $n \in \mathbb{N}$ via telescoping sums, but does not constrain
  sub-unit increments at non-integer delays $\tau > 0$. Adding a $1$-periodic Gaussian perturbation
  $X_t = B_t^{(3/4)} + \sin(2\pi t)\,Z$ (with independent $Z \sim \mathcal{N}(0, 1)$) leaves all
  unit increments $X_{t+1} - X_t = B_{t+1}^{(3/4)} - B_t^{(3/4)}$ unchanged, so $X$ is an
  everywhere-continuous Gaussian process satisfying all five conditions `(A1)`–`(A5)` and
  Theorem 1 at $H = 3/4$, yet at $\tau = 1/4$ and $t = 1/8$ the shifted change probability differs
  from $p(1/4)$. (In Theorem 1 and Section 2.4, pattern stationarity is only invoked at integer
  delays $\tau \in \mathbb{N}$, where `(A2)` and `(A3)` suffice.)
- **Formalization**:
  - Scoped / generalized theorems:
    `Papers.arxiv_2111_08661.changeProbAt_natCast_eq_changeProb_of_isGaussianProcess`
    (`ChangeProbability.lean`, for all integer delays $n \in \mathbb{N}$ under `(A2)`–`(A3)`) and
    `Papers.arxiv_2111_08661.changeProbAt_eq_changeProb_of_cov_stationary_stepIncrement`
    (`ProfileRoughness.lean`, for arbitrary real $\tau \ge 0$ when step-$\tau$ increments have
    shift-invariant covariances).
  - Compiling counterexample:
    `Papers.arxiv_2111_08661.exists_nonFbm_gaussianProcess_thm1_witness`
    (`ProfileRoughness.lean`).

---

### 3. Positivity of $\mathrm{Var}(X_{2\tau})$ in Proposition 1

- **Compiled source (`arXiv:2111.08661v1`, Section 2.3, Proposition 1, lines 310–316)**:
  Proposition 1 (stated prior to introducing Condition `(A4)` on line 352) assumes that $(X_t)$ is
  a Gaussian process satisfying `(A1)` and `(A2)` with
  $0 < \mathrm{Var}(X_\tau) = \mathrm{Var}(X_{2\tau} - X_\tau)$ for some $\tau > 0$, and concludes
  $$H(\tau) = \frac{1}{2} \log_2\!\left(\frac{\mathrm{Var}(X_{2\tau})}{\mathrm{Var}(X_\tau)}\right).$$
- **Note**:
  The hypotheses of Proposition 1 allow $\mathrm{Var}(X_{2\tau}) = 0$: for the centered Gaussian
  process $X_t(\omega) = \sin(\pi t / (2\tau))\,\omega$ with $\omega \sim \mathcal{N}(0, 1)$,
  `(A1)` and `(A2)` hold with $\mathrm{Var}(X_\tau) = \mathrm{Var}(X_{2\tau} - X_\tau) = 1 > 0$,
  while $X_{2\tau} = 0$ almost surely ($\mathrm{Var}(X_{2\tau}) = 0$) and $p(\tau) = 1 \notin (0,1)$,
  where both $\log_2(\sin(\pi(1 - p(\tau))/2))$ and
  $\log_2(\mathrm{Var}(X_{2\tau}) / \mathrm{Var}(X_\tau))$ hit the singularity of $\log_2$ at $0$.
  Requiring $0 < \mathrm{Var}(X_{2\tau})$ (which holds automatically once `(A4)` is imposed on line
  352) restores the identity across all remaining cases, including the collinear upper boundary
  $\mathrm{Var}(X_{2\tau}) = 4\,\mathrm{Var}(X_\tau)$ where $p(\tau) = 0$ and $H(\tau) = 1$.
- **Formalization**:
  - Amended theorems: `Papers.arxiv_2111_08661.hurstDelay_eq_half_logb_variance_ratio` and
    `Papers.arxiv_2111_08661.hurstDelay_eq_half_logb_variance_ratio_of_pos_variance`
    (`ChangeProbability.lean`).
  - Compiling counterexample:
    `Papers.arxiv_2111_08661.exists_gaussianProcess_propchar_counterexample`
    (`ChangeProbability.lean`).

---

### 4. Hypothesis $H \ge 1/2$ for $C > 0$ in Appendix Lemma 3

- **Compiled source (`arXiv:2111.08661v1`, Appendix, Lemma 3, lines 878–883)**:
  Lemma 3 assumes that $\lim_{\tau \to \infty} c(\tau) / \tau^{2H - 2} = C$ for some constants
  $H \in \mathbb{R}$ and $C \neq 0$, proves the scaling dichotomy for $s > H$ and $s < H$ together
  with existence of the classical Hurst exponent $H$, and concludes in its final sentence:
  *"Consequently, the constant $C$ is positive."*
- **Note**:
  As noted in Section 2.3 (line 382) and in the prose immediately preceding Lemma 3 (line 877),
  deducing $C > 0$ from Lemma 2 requires $H \ge 1/2$ (together with `(A1)`, `(A3)`, and `(A4)`).
  For fractional Brownian motion with $H = 1/4 \in (0, 1/2)$, all conditions `(A1)`–`(A5)` hold and
  the classical Hurst exponent equals $1/4$, while line 364 gives
  $\lim_{\tau \to \infty} c(\tau) / \tau^{2H - 2} = H(2H - 1) = -1/8 < 0$.
- **Formalization**:
  - Unconditional scaling and Hurst-exponent clauses for all $H \in \mathbb{R}$ and $C \neq 0$:
    `Papers.arxiv_2111_08661.tendsto_incrAutocorr_div_rpow_zero_of_gt`,
    `Papers.arxiv_2111_08661.tendsto_incrAutocorr_div_rpow_atTop_or_atBot_of_lt`,
    `Papers.arxiv_2111_08661.lowerHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`,
    `Papers.arxiv_2111_08661.upperHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`, and
    `Papers.arxiv_2111_08661.hasHurstExponent_of_tendsto_incrAutocorr_div_rpow`
    (`HurstAsymptotics.lean`).
  - Repaired positivity clause under $1/2 \le H$:
    `Papers.arxiv_2111_08661.pos_of_tendsto_incrAutocorr_div_rpow` (`HurstAsymptotics.lean`).
  - Compiling counterexample for $H = 1/4$:
    `Papers.arxiv_2111_08661.exists_gaussianProcess_lem3_neg_limit_counterexample`
    (`RoughnessAsymptoticNormality.lean`).

---

### 5. Direction of the Decay Inequality in Equation `(7)`

- **Compiled source (`arXiv:2111.08661v1`, Section 2.4, lines 424–429)**:
  Equation `(7)` states the sufficient condition for asymptotic normality of $\widehat{p}^{(N)}(\tau)$
  as
  $$\lvert c(\tau)\rvert \cdot \tau^\beta \to 0 \quad \text{as } \tau \to \infty \text{ for some } \beta < 0.5,$$
  and remarks that `(7)` is satisfied under `(A5)` when $0 < H < 0.75$.
- **Note**:
  This is a reversed inequality sign ($\beta < 0.5$ in place of $\beta > 0.5$). Because
  $\lvert c(\tau)\rvert \le 1$ by Cauchy–Schwarz under `(A1)` and `(A3)`, the printed condition
  $\beta < 1/2$ holds unconditionally for *every* `(A1)`, `(A3)` Gaussian process (for instance at
  $\beta = -1$), including fractional Brownian motion with $3/4 \le H < 1$, whose integer increment
  autocorrelations fail square-summability and fall outside the central limit regime of Sinn and
  Keller (2011) and Arcones (1994). With $\beta > 1/2$, polynomial decay implies
  $\sum_{m=0}^\infty c(m)^2 < \infty$ (yielding asymptotic normality of $\widehat{p}^{(N)}(k)$ and
  $\widehat{H}^{(N)}(k)$) and is equivalent to $H < 3/4$ under `(A5)` as stated on line 429.
- **Formalization**:
  - Repaired equivalence, square-summability, and asymptotic normality under $\beta > 1/2$:
    `Papers.arxiv_2111_08661.exists_gt_half_tendsto_abs_incrAutocorr_mul_rpow_zero_iff`,
    `Papers.arxiv_2111_08661.exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion`,
    `Papers.arxiv_2111_08661.summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero`
    (`RoughnessEstimation.lean`), and
    `Papers.arxiv_2111_08661.tendstoInDistribution_changeProbEst`,
    `Papers.arxiv_2111_08661.tendstoInDistribution_hurstDelayEst`
    (`RoughnessAsymptoticNormality.lean`).
  - Compiling counterexamples under $\beta < 1/2$ and $3/4 \le H < 1$:
    `Papers.arxiv_2111_08661.exists_lt_half_tendsto_abs_incrAutocorr_mul_rpow_zero` and
    `Papers.arxiv_2111_08661.not_summable_sq_incrAutocorr_of_isFractionalBrownianMotion`
    (`RoughnessEstimation.lean`).

---

### 6. Short-Profile Denominator in the Pooled Directional Estimator (`Section 3.2`, line 541)

- **Compiled source (`arXiv:2111.08661v1`, Section 3.2, Equation `(8)`, lines 531–541)**:
  For $k_{\phi,\Delta}$ parallel profiles $(x^i_{\phi,t})_{t=0}^{m_{\phi,i}}$ ($i = 1, \dots,
  k_{\phi,\Delta}$), where the $i$-th profile has $m_{\phi,i} + 1$ points, Equation `(8)` sums
  delay-$\tau$ change indicators over $j = 0, \dots, m_{\phi,i} - 2\tau$ when $m_{\phi,i} \ge 2\tau$
  and sets $n_{\phi,\tau,i} = 0$ when $m_{\phi,i} < 2\tau$, while line 541 divides the pooled sum
  $\sum_{i=1}^{k_{\phi,\Delta}} n_{\phi,\tau,i}$ by
  $\sum_{i=1}^{k_{\phi,\Delta}} (m_{\phi,i} - 2\tau + 1)$.
- **Note**:
  Along oblique scan angles $\phi$, corner profiles of a rectangular grid can satisfy
  $m_{\phi,i} < 2\tau - 1$. Any such short profile contributes $0$ triples to the numerator
  $n_{\phi,\tau,i}$ while contributing a strictly negative term $m_{\phi,i} - 2\tau + 1 < 0$ to
  $\sum_{i=1}^{k_{\phi,\Delta}} (m_{\phi,i} - 2\tau + 1)$, which can push the unguarded ratio above
  $1$ or below $0$ (for example, at $k = 2$, $\tau = 2$, $m_1 = 4$, $m_2 = 0$, the numerator is $1$
  while the unguarded denominator is $(4 - 4 + 1) + (0 - 4 + 1) = -2 < 0$, giving ratio $-1/2 < 0$).
  Normalizing by the total count of evaluated triples
  $\sum_{i=1}^k \max(m_i + 1 - 2\tau, 0)$ (equivalently restricting the sum to profiles with
  $m_i \ge 2\tau$) coincides with $\sum_{i=1}^k (m_i - 2\tau + 1)$ whenever every profile satisfies
  $m_i \ge 2\tau$ and guarantees values in $[0, 1]$ and exact unbiasedness under pattern
  stationarity.
- **Formalization**:
  - Amended definition and properties: `Papers.arxiv_2111_08661.pooledChangeProbEst`,
    `Papers.arxiv_2111_08661.pooledChangeProbEst_nonneg`,
    `Papers.arxiv_2111_08661.pooledChangeProbEst_le_one`, and
    `Papers.arxiv_2111_08661.integral_pooledChangeProbEst` (`ProfileRoughness.lean`).
  - Compiling counterexample:
    `Papers.arxiv_2111_08661.exists_shortProfile_signedDenom_counterexample`
    (`ProfileRoughness.lean`).

## Source & Attribution

- **Title**: *Quantification of fracture roughness by change probabilities and Hurst exponents*
- **Author(s)**: Tim Gutjahr, Sina Hale, Karsten Keller, Philipp Blum, Steffen Winter
- **Copyright**: Copyright © 2021 Tim Gutjahr, Sina Hale, Karsten Keller, Philipp Blum, Steffen Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08661 (`arXiv:2111.08661v1`, submitted 2021-11-16); DOI: https://doi.org/10.1007/s11004-021-09985-3 (*Mathematical Geosciences*).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithmic
constructions in `arXiv:2111.08661v1` (Sections 1–3 and the Appendix) are formalized in Lean 4 on
canonical `Mathlib`, `TauCeti`, and `PaperLib` probability carriers.

- **Empirical section (Section 4)**:
  Section 4 (*Application to Natural Fracture Surfaces*) reports 1D fractional Brownian motion
  comparison simulations alongside directional roughness evaluations on laser-profilometer and
  handheld laser-scanner point-cloud heightmaps of the Bolu limestone shear fracture and
  Schwentesius sandstone tensile fracture without additional mathematical propositions or theorems;
  the Section 3 directional profile estimators and maximum-delay rule
  (`τ_max = ⌈(w_X · w_Y)^{1/4}⌉`) used there, including concrete evaluations at the `2800 × 2800`
  (`53`) and `2333 × 800` (`37`) benchmark pixel grids, are formalized in `ProfileRoughness.lean`.

## Shared Upstream Carriers Reused

- `ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.HasGaussianLaw`, and
  `ProbabilityTheory.gaussianReal` (`Mathlib.Probability.Distributions.Gaussian.*`)
- `MeasureTheory.TendstoInDistribution` (`Mathlib.MeasureTheory.Function.ConvergenceInDistribution`)
- `ProbabilityTheory.IsFractionalBrownianMotion`, `ProbabilityTheory.fbmCov`, and
  `ProbabilityTheory.exists_continuous_isFractionalBrownianMotion`
  (`PaperLib.Probability.StochasticProcess.FractionalBrownian`)
- `ProbabilityTheory.IsStationaryProcess`, `ProbabilityTheory.IsErgodicProcess`, and
  `ProbabilityTheory.slidingBlockFactor` (`PaperLib.Probability.Ergodic.StationaryProcess`)
- `TauCeti.Probability.pathLaw`, `TauCeti.Probability.shift`, and
  `TauCeti.Probability.processShift` (`TauCeti.Probability.Process.PathLaw.FiniteMarginals`)
- `ProbabilityTheory.measure_mul_lt_zero_of_hasGaussianLaw`
  (`PaperLib.Probability.KacRiceOneDim.FirstMoment`, Sheppard's quadrant identity)
- Slutsky and stochastic delta-method theorems
  (`PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`,
  `PaperLib.Probability.CentralLimitTheorem.MultivariateDelta`)
- `ProbabilityTheory.arcones_gaussian_even_vector_clt`
  (`PaperLib.Probability.CentralLimitTheorem.GaussianChaosArcones`, Arcones's multivariate
  Gaussian chaos CLT, which depends on the upstream external axiom
  `ProbabilityTheory.arcones_gaussian_vector_clt.megatheoremAx`; used for the asymptotic normality
  theorems in `RoughnessAsymptoticNormality.lean`)

## Module Structure and Source Correspondence

| Module | Compiled Source Coverage (`arxiv_2021-10-29.tex`) | Key Declarations (`namespace Papers.arxiv_2111_08661`) |
|:--- |:--- |:--- |
| `PowerSumAsymptotics.lean` | Appendix Lemma 1, Stolz–Cesàro limit bounds, decay exponent algebra | `exists_linear_lt_weighted_rpow_sum`, `tendsto_log_weighted_rpow_sum_div_log`, `not_exists_linear_lt_weighted_rpow_sum_of_lt_neg_one`, `ereal_liminf_le_and_le_limsup_of_tendsto_cesaro`, `exists_gt_half_tendsto_abs_mul_rpow_zero_iff` |
| `GaussianIncrementMixing.lean` | Section 2.2 (line 283) & Section 2.4 (lines 421–424): Gaussian stationarity, mixing, and ergodicity | `isStationaryProcess_of_isGaussianProcess`, `tendsto_measureReal_inter_preimage_shift_of_tendsto_cov_zero`, `isErgodicProcess_of_isGaussianProcess_tendsto_cov_zero`, `ae_tendsto_average_slidingBlock_of_isErgodicProcess`, `tendsto_l1_average_slidingBlock_of_isErgodicProcess` |
| `ChangeProbability.lean` | Sections 2.1–2.3 & Appendix (Equations `(1)`–`(4)`, Proposition 1, and variance–autocorrelation identity) | `changeProbAt`, `changeProb`, `changeProb_comp_strictMono`, `changeProbAt_natCast_eq_changeProb_of_isGaussianProcess`, `changeProb_eq_arcsin_of_isGaussianProcess`, `hurstTransform`, `hurstDelay`, `hurstDelay_eq_half_logb_variance_ratio`, `incrAutocorr`, `variance_natCast_eq_mul_sum_incrAutocorr` |
| `FractionalBrownianRoughness.lean` | Sections 2.2–2.3 (lines 259–299, 359–366): fBm self-affinity, Coeurjolly identity, and autocorrelation asymptotics | `identDistrib_comp_mul_isFractionalBrownianMotion`, `changeProb_eq_changeProb_of_isFractionalBrownianMotion`, `changeProbAt_eq_changeProb_of_isFractionalBrownianMotion`, `changeProb_mem_Ioo_two_thirds_of_isFractionalBrownianMotion`, `hurstDelay_eq_of_isFractionalBrownianMotion`, `incrAutocorr_eq_of_isFractionalBrownianMotion`, `tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion` |
| `HurstAsymptotics.lean` | Section 2.3 & Appendix (Equations `(5)`–`(6)`, Theorem 1, Appendix Lemmas 2–3, Appendix Propositions 2–3) | `HasHurstExponent`, `lowerHurstExp`, `upperHurstExp`, `nonneg_limsup_incrAutocorr_div_rpow`, `hasHurstExponent_of_tendsto_incrAutocorr_div_rpow`, `pos_of_tendsto_incrAutocorr_div_rpow`, `le_one_of_tendsto_incrAutocorr_div_rpow`, `ereal_limsup_log_variance_div_log_le`, `limsup_log_variance_div_log_le`, `hasHurstExponent_and_tendsto_log_variance_div_log`, `tendsto_cesaro_dyadic_hurstDelay`, `dyadic_hurstDelay_bounds_and_limit`, `hurstExponent_and_hurstDelay_bounds` |
| `RoughnessEstimation.lean` | Section 2.4 (lines 414–431): empirical estimators, unbiasedness, consistency, derivative of `h`, and Equation `(7)` | `changeIndicatorAt`, `changeProbEst`, `hurstDelayEst`, `integral_changeProbEst_of_stationary_patterns`, `tendsto_integral_changeProbEst`, `ae_tendsto_changeProbEst_of_tendsto_incrAutocorr_zero`, `tendsto_l1_changeProbEst_of_tendsto_incrAutocorr_zero`, `ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero`, `ae_tendsto_hurstDelayEst_of_isFractionalBrownianMotion`, `deriv_hurstTransform_eq`, `exists_gt_half_tendsto_incrAutocorr_iff_of_isFractionalBrownianMotion` |
| `RoughnessAsymptoticNormality.lean` | Section 2.4 (lines 421–433): integer-delay nondegeneracy, Theorem 1 dyadic estimation, and asymptotic normality | `changeProbAsympVar`, `hurstDelayAsympVar`, `variance_natCast_pos_of_tendsto_incrAutocorr_zero`, `changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero`, `ae_tendsto_cesaro_hurstDelayEst_dyadic`, `eventually_ae_eventually_abs_hurstDelayEst_dyadic_sub_lt`, `tendstoInDistribution_changeProbEst`, `tendstoInDistribution_hurstDelayEst`, `tendstoInDistribution_changeProbEst_of_isFractionalBrownianMotion`, `tendstoInDistribution_hurstDelayEst_of_isFractionalBrownianMotion` |
| `ProfileRoughness.lean` | Figure 1, scale-dependent non-fBm Theorem 1 witness, and Section 3 (Equations `(8)`–`(10)`) | `IsChangePerm`, `card_filter_isChangePerm`, `changeProb_eq_sum_strict_patterns`, `changeProbAt_eq_changeProb_of_cov_stationary_stepIncrement`, `exists_nonFbm_gaussianProcess_thm1_witness`, `profileNumChanges`, `pooledChangeProbEst`, `pooledHurstDelayEst`, `maxDelayPixels`, `disjoint_patternInterval` |

## Formalization Design Notes

- **Domain guards for totalized real operations**: Because `Real.log 0 = 0` in `Mathlib`,
  `HasHurstExponent X P H` (Equation `(5)`) explicitly pairs convergence of
  `1 + (1 / 2) * (Real.log |incrAutocorr X P τ| / Real.log τ)` with eventual nonvanishing
  `∀ᶠ τ in atTop, incrAutocorr X P τ ≠ 0`, preventing processes with eventually zero
  autocorrelation (such as standard Brownian motion at `H = 1 / 2`) from being assigned a spurious
  limit `1`. Similarly, `lowerHurstExp` and `upperHurstExp` (Appendix) take values in
  `EReal` so the infima and `liminf`/`limsup` inequalities in Theorem 1 (Equation `(6)`) and
  Appendix Proposition 2 remain valid without auxiliary boundedness hypotheses, paired
  with real-valued specializations (`limsup_log_variance_div_log_le`, `le_limsup_hurstDelay`,
  `liminf_hurstDelay_le`).
- **Generalizations**: Theorem 1 (`hurstExponent_and_hurstDelay_bounds`) omits the hypothesis
  `H < 1` stated in the paper, as `H ≤ 1` already follows from `|c(τ)| ≤ 1` under `(A1)`, `(A3)`,
  and `(A5)` (`le_one_of_tendsto_incrAutocorr_div_rpow`) and the proof applies verbatim to the
  boundary `H = 1`. Likewise, the asymptotic normality theorems in `RoughnessAsymptoticNormality`
  only require positive unit-step variance `0 < Var[X 1; P]` rather than Lebesgue densities for all
  finite-dimensional increment distributions.
- **Source discrepancies**: Minor statement discrepancies and boundary repairs (with compiling
  counterexamples) are documented in `## Formalization Notes`.
