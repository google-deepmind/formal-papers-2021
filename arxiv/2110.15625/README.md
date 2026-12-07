# Neyman–Pearson Lemma for Bayes Factors (`arXiv:2110.15625`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Neyman-Pearson lemma for Bayes factors*
- **Author**: Andrew Fowlie (Department of Physics and Institute of Theoretical Physics, Nanjing Normal University, Nanjing, Jiangsu 210023, China)
- **Source**: `arXiv:2110.15625v1` — <https://arxiv.org/abs/2110.15625v1> (version `v1`, submitted 2021-10-29)
- **Journal / DOI**: *Communications in Statistics - Theory and Methods*, DOI: <https://doi.org/10.1080/03610926.2021.2007265>
- **Copyright**: Copyright © 2021 Andrew Fowlie (retained under CC BY 4.0)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: Adapted into an AI-generated, machine-checked Lean 4 formalization of the paper's definitions, derivations, theorems, corollaries, statistical models, and measure-theoretic regularity analyses documented in this `README.md`; no endorsement by the original author is implied.

## Module Map

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2110_15625/Defs.lean` | Shared measure-theoretic definitions: `pValueRejectRegion`, `regionType1Error`, `regionPower`, `regionType2Error`, `weightedErrorSum`, `regionWeightedErrorSum`, `simpleLikelihoodRatio`, `lrContourRegion`, `priorPredictiveMeasure`, `marginalDensity`, `bayesFactor`, `bfContourRegion`, `maxNullBayesFactor`, `maxNullBfContourRegion`, `expectedType1Error`, `expectedPower`, `expectedType2Error`, `pointNullType1Error`. |
| `Papers/arxiv_2110_15625/SimpleNeymanPearson.lean` | Sections 1 & 2: uniform *p*-value calibration, Bayes' rule odds update, Type-II vs. power equivalence, weighted error sum `W = w₁ α + w₂ β` minimization and converse, the simple Neyman–Pearson lemma, atomless quantile calibration, and almost-everywhere uniqueness. |
| `Papers/arxiv_2110_15625/BayesFactorNP.lean` | Section 3: Fubini/Tonelli prior-predictive measure and marginal density identities, the Neyman–Pearson lemma for Bayes factors (`B(D) ≥ B₀`), parameter weight-function reweighting (`reweightedPrior`), maximum Type-I error rate `α̂` and point-null Bayes factor `B̂(D)`, simple-null reduction, and Gibbs / Kullback–Leibler inequalities for expected log-Bayes factors. |
| `Papers/arxiv_2110_15625/KarlinRubinBayesFactor.lean` | Sections 4, 5 & Appendix A: sufficient-statistic Markov projection (`ProbabilityTheory.IsSufficientStatistic`), Fisher–Neyman Bayes-factor invariance, Appendix A `TP₂` / MLR monotonicity of Bayes factors, equivalence between pairwise MLR across `θ_C` and universal Bayes-factor monotonicity, and generalized + classical Karlin–Rubin theorems. |
| `Papers/arxiv_2110_15625/Examples.lean` | Concrete measure-theoretic statistical instantiations: uniform `[0, 1]` and standard-normal survival *p*-values, continuous unit-variance Gaussian location family `N(θ, 1)` on `(ℝ, volume)` (including two-sided UMP non-existence, universal strict Bayes-factor monotonicity, prior sensitivity, and strict Gibbs `< 0`), and multi-sample i.i.d. Bernoulli trials on `Fin n → Bool` with sufficient statistic `bernoulliCountTrue`. |
| `Papers/arxiv_2110_15625/Counterexamples.lean` | Machine-checked normalized probability-measure counterexamples on the exact shared definitions certifying necessity of the measure-theoretic support and calibration hypotheses. |

Upstream foundations reused directly without modification include `PaperLib.Probability.Decision.NeymanPearson`, `PaperLib.Statistics.Sufficiency.Factorization`, `PaperLib.Statistics.Sufficiency.TwoMeasureSufficiency`, `Mathlib.InformationTheory.KullbackLeibler.Basic`, `Mathlib.Probability.Distributions.Gaussian.Real`, and `TauCeti.MeasureTheory.Integral.Bind`.

## Section-by-Section Paper Correspondence

| Paper Location (`main.tex`) | Mathematical Content | Lean 4 Declarations (`Papers.arxiv_2110_15625.*`) |
| :--- | :--- | :--- |
| §1, line 117 | *p*-value threshold rejection `{p < α}` & uniform calibration | `pValueRejectRegion`, `regionType1Error_pValueRejectRegion_of_uniform`, `uniform_pValueRejectRegion_type1`, `gaussian_pValueRejectRegion_eq` |
| §1, eqs. `(1.1)`–`(1.2)`, lines 121–129 | Bayes' rule posterior odds update & marginal likelihood (Bayesian evidence) | `marginalDensity`, `marginalDensity_withDensity`, `bayesFactor`, `posterior_odds_eq_bayesFactor_mul_prior_odds` |
| §1, eqs. `(1.3)`–`(1.4)`, lines 131–140 | Frequentist Type-I error `α`, power `1 - β`, Type-II error `β`, equivalence of maximizing `1 - β` and minimizing `β` | `regionType1Error`, `regionPower`, `regionType2Error`, `isMostPowerfulTest_iff_min_type2Error`, `regionPower_le_iff_regionType2Error_le` |
| §1, eq. `(1.5)`, lines 141–146 | Weighted error sum `W = w₁ α + w₂ β` minimization implies maximum power at achieved `α` + LR contour converse | `weightedErrorSum`, `regionWeightedErrorSum`, `maximizes_regionPower_of_min_regionWeightedErrorSum`, `isMostPowerfulTest_of_min_weightedErrorSum`, `weightedErrorSum_npTest_le`, `regionWeightedErrorSum_lrContourRegion_le` |
| §2, eq. `(2.1)`, lines 150–160 | Simple Neyman–Pearson lemma for `R = {D : λ(D) ≥ λ₀}`, atomless exact-size calibration, a.e. uniqueness, non-existence of two-sided UMP tests | `simpleLikelihoodRatio`, `lrContourRegion`, `lrContourRegion_excess_power_le`, `isMostPowerfulTest_lrContourRegion`, `lrContourRegion_maximizes_regionPower`, `lrContourRegion_exact_size_of_no_atom`, `ae_eq_lrContourRegion_of_max_power`, `gaussianLoc_not_exists_twoSided_ump` |
| §3, eq. `(3.1)`, lines 167–171 | Composite models & prior predictive marginal density `p(D \| H) = ∫ p(D \| H, θ) p(θ \| H) dθ` | `priorPredictiveMeasure`, `priorPredictiveMeasure_eq_withDensity_marginalDensity`, `ae_marginalDensity_pos_of_pos` |
| §3, eqs. `(3.2)`–`(3.3)`, lines 171–177 | Expected Type-I error `ᾱ` and expected power `1 - β̄`; Neyman–Pearson lemma for Bayes-factor contours `{B(D) ≥ B₀}` | `expectedType1Error`, `expectedPower`, `expectedType2Error`, `testPower_priorPredictiveMeasure_eq`, `isMostPowerfulTest_bfContourRegion`, `bfContourRegion_maximizes_expectedPower`, `exists_bayesFactor_test_exact_expectedType1Error` |
| §3, lines 178–179 | Parameter weight-function `w(θ)` interpretation via normalized prior reweighting | `reweightedPrior`, `isProbabilityMeasure_reweightedPrior`, `expectedPower_reweightedPrior_eq`, `gaussianLoc_reweightedPrior_power` |
| §3, eqs. `(3.4)`–`(3.5)`, lines 180–191 | Maximum Type-I error `α̂ = P(R \| H₀, θ̂₀)` via Dirac prior `δ(θ₀ - θ̂₀)` and point-null Bayes factor `B̂(D)` | `maxNullBayesFactor`, `maxNullBfContourRegion`, `pointNullType1Error`, `bayesFactor_dirac_left_eq_maxNullBayesFactor`, `expectedType1Error_dirac`, `maxNullBfContourRegion_maximizes_expectedPower` |
| §3, eq. `(3.6)`, lines 192–208 | Gibbs' inequality `∫ (log B - log B̂) p(D \| H₀) dD ≤ 0`, strict `< 0` iff `m₀ ≠ᵐ L₀ θ̂₀`, and exact `-klDiv` identity | `expected_log_bayesFactor_sub_le_zero`, `expected_log_bayesFactor_sub_lt_zero_of_not_ae_eq`, `expected_log_bayesFactor_sub_eq_neg_klDiv`, `gaussianLoc_strict_gibbs_log_bayesFactor` |
| §3, lines 209–211 | Simple null hypothesis reduction (`ᾱ = α̂ = α`, `B = B̂`) | `simple_null_error_rates_and_bf_eq` |
| §4, eqs. `(4.1)`–`(4.3)`, lines 213–229 | Classical one-sided Karlin–Rubin UMP theorem with sufficient statistic `T` and MLR | `exists_stat_test_power_eq_of_isSufficientStatistic`, `isUMPTest_comp_of_isSufficientStatistic`, `classical_karlin_rubin_ump_of_sufficient_mlr`, `gaussianLoc_oneSided_ump_and_maxNullBf`, `bernoulli_bayesFactor_factorization_and_ump` |
| §4, eq. `(4.4)`, lines 230–238 | Fisher–Neyman factorization `p(D \| θ) = h(D) g(T(D) \| θ)` reduces `B(D)` to `B(T(D))` | `bayesFactor_eq_comp_sufficient`, `isSufficientStatistic_bernoulliCountTrue`, `bernoulli_bayesFactor_factorization_and_ump` |
| §4–§5 & Appendix A, eqs. `(A.1)`–`(A.6)`, lines 239–308 | MLR implies `TP₂` and monotone `B(T)` for all priors on `{θ ≤ θ_C}` vs `{θ > θ_C}`; converse recovery via Dirac priors; generalized Karlin–Rubin theorems; prior sensitivity of numerical `B(D)` | `tp2_and_weighted_product_of_mlr`, `marginal_tp2_of_mlr`, `monotoneOn_bayesFactor_of_mlr`, `monotone_bayesFactor_of_mlr`, `strictMono_bayesFactor_of_strict_mlr`, `mlr_across_boundary_iff_forall_prior_bayesFactor_monotone`, `bfContour_eq_statThreshold_of_strictMono`, `generalized_karlin_rubin_expected_size`, `generalized_karlin_rubin_ump_max_size`, `gaussianLoc_bfContour_optimal_and_prior_sensitive` |

## Formalization Notes

### Positivity Conditions in the Expected Log-Bayes-Factor Inequality (Eq. 3.6)

In equation `(3.6)` (`main.tex:194-206`), the paper cancels the common alternative marginal likelihood `p(D | H₁)` inside `log B(D) - log B̂(D)` to rewrite the integrand as `-log(p(D | H₀) / p(D | H₀, θ̂₀))` and apply Gibbs' inequality. Under total real division and `Real.log` (`Real.log 0 = 0`), this algebraic cancellation requires that on `{d | 0 < marginalDensity L₀ π₀ d}` both `0 < marginalDensity L₁ π₁ d` (otherwise `B(d) = B̂(d) = 0`, collapsing `log B(d) - log B̂(d)` to `0` on part of the sample space) and `0 < L₀ θHat₀ d` (`P̄₀ ≪ P₀ θHat₀`, otherwise `B̂(d) = 0` while `B(d) > 0`).

- **Machine-checked counterexamples on the shared definitions**: `Papers.arxiv_2110_15625.counterexample_gibbs_log_bf_alt_support_zero` and `Papers.arxiv_2110_15625.counterexample_gibbs_log_bf_null_support_zero` (in `Counterexamples.lean`) exhibit normalized probability models (`IsProbabilityMeasure`) over `Measure.count` on `Bool` where `θHat₀ = false` maximizes Type-I error on `R = {false}` yet `∫ (log B - log B̂) dP̄₀ > 0` (`(1/4) log 3 > 0` and `(1/2) log 2 > 0`, respectively) when either positivity condition is dropped.
- **Sharp formalized theorems**: `Papers.arxiv_2110_15625.expected_log_bayesFactor_sub_le_zero`, `Papers.arxiv_2110_15625.expected_log_bayesFactor_sub_lt_zero_of_not_ae_eq`, and `Papers.arxiv_2110_15625.expected_log_bayesFactor_sub_eq_neg_klDiv` (in `BayesFactorNP.lean`, instantiated on continuous Gaussians in `Papers.arxiv_2110_15625.gaussianLoc_strict_gibbs_log_bayesFactor`) establish `≤ 0`, strict `< 0` iff `¬ (m₀ =ᵐ[ν] L₀ θHat₀)`, and exact equality with `-(InformationTheory.klDiv PBar₀ PHat₀).toReal` under those sharp `ν`-a.e. support hypotheses.

### Positive Null Marginal Support in Appendix A Monotonicity (Eq. A.6)

In Appendix A (`main.tex:270-308`, equations `(A.2)`–`(A.6)`), the cross-multiplied marginal `TP₂` inequality `p(T | H₁) p(T' | H₀) ≤ p(T' | H₁) p(T | H₀)` holds unconditionally (`Papers.arxiv_2110_15625.marginal_tp2_of_mlr`), whereas dividing by `p(T | H₀) p(T' | H₀)` in equation `(A.6)` to obtain `B(T) ≤ B(T')` requires `0 < marginalDensity g π₀` at `T` and `T'`.

- **Machine-checked counterexample on the shared definitions**: `Papers.arxiv_2110_15625.counterexample_appendix_kr_bayesFactor_outside_null_support` (in `Counterexamples.lean`) constructs the normalized `Uniform(0, θ)` `TP₂` scale family on `(ℝ, volume)` and shows that for `θC = 1`, `π₀ = δ_1`, `π₁ = δ_2`, `bayesFactor g π₀ g π₁ (3 / 2) = 0 < 1 / 2 = bayesFactor g π₀ g π₁ (1 / 2)` (`¬ Monotone` globally on `ℝ`) because `3 / 2` lies outside the null marginal support `(0, 1)`.
- **Sharp formalized theorems**: `Papers.arxiv_2110_15625.monotoneOn_bayesFactor_of_mlr` proves `MonotoneOn` on any domain `U` with positive null marginal density `0 < marginalDensity g π₀ u` (instantiated on `[0, n]` for multi-sample Bernoulli models in `Papers.arxiv_2110_15625.bernoulli_bayesFactor_factorization_and_ump`), while `Papers.arxiv_2110_15625.monotone_bayesFactor_of_mlr` and `Papers.arxiv_2110_15625.strictMono_bayesFactor_of_strict_mlr` prove global `Monotone` / `StrictMono` for strictly positive families such as `gaussianLocDensity`.

### Expected Null Size vs. Boundary Calibration in Generalised Karlin–Rubin (Section 4)

In Section 4 (`main.tex:239-245`) and Section 5 (`main.tex:253`), the paper discusses recasting the Karlin–Rubin theorem via monotone Bayes factors using either the point-null boundary calibration `α̂` (`eq. (3.4)`) or expected Type-I error `ᾱ` (`eq. (3.2)`).

- **Machine-checked counterexample on the shared definitions**: `Papers.arxiv_2110_15625.counterexample_ump_level_bar_alpha_interior_prior` (in `Counterexamples.lean`) shows on `gaussianLocLaw` (`H₀ : θ ≤ 0` vs `H₁ : θ > 0`) that calibrating `φStar = statThresholdTest id 0 1` by `αBar = expectedType1Error gaussianLocLaw (Measure.dirac (-1)) φStar` yields `αBar < pointNullType1Error gaussianLocLaw 0 φStar` and hence `¬ IsUMPTest gaussianLocLaw {θ ≤ 0} {θ > 0} αBar φStar`, because frequentist `IsUMPTest` requires `testPower φ (P θ₀) ≤ α` pointwise for all `θ₀ ∈ Θ₀` including the boundary `θ₀ = 0`.
- **Sharp formalized theorems**: Both exact regimes are proved in `KarlinRubinBayesFactor.lean`: `Papers.arxiv_2110_15625.generalized_karlin_rubin_expected_size` proves uniform optimality across every `θ₁ : Θ₁` and every alternative prior `π₁` within the `π₀`-expected-size-`αBar` test class (`expectedType1Error P₀ π₀ φ ≤ αBar`), while `Papers.arxiv_2110_15625.generalized_karlin_rubin_ump_max_size` proves frequentist `IsUMPTest` under boundary/supremum null calibration `pointNullType1Error`.
