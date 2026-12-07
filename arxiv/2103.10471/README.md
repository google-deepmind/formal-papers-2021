# Stationary underdispersed INAR(1) models based on the backward approach (`arXiv:2103.10471v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emad-Eldin A. A. Aly and Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the backward approach* (`arXiv:2103.10471v1`), formalized inside `namespace Papers.arxiv_2103_10471` entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra `axiom`s.

## Source & Attribution

- **Title**: *Stationary underdispersed INAR(1) models based on the backward approach*
- **Author(s)**: Emad-Eldin AA Aly, Nadjib Bouzar
- **Copyright**: Copyright © 2021 Emad-Eldin AA Aly, Nadjib Bouzar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10471 (`arXiv:2103.10471v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and section calculations in `main.tex` (`arXiv:2103.10471v1`, Sections 1–8 and the Appendix).
- **Canonical carriers**: Built directly over `Mathlib` (`ProbabilityTheory.binomial`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.poissonMeasure`, `Nat.stirlingSecond`, `ProbabilityTheory.moment`, `ProbabilityTheory.variance`), `TauCeti` (`TauCeti.Probability.pgf`, `TauCeti.Probability.logarithmicSeriesMeasure`, `TauCeti.Probability.poissonBinomialMeasure`, `TauCeti.Probability.markovChainLaw`, `MeasureTheory.Measure.convolutionPower`), and `PaperLib` (`PaperLib.Combinatorics.Enumerative.Stirling` for `Nat.signedStirlingFirst`, `PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer` via `QCalculus.QGauss` for `TauCeti.qPochhammer` and `TauCeti.qPochhammerInf`, `PaperLib.Analysis.QCalculus.QGauss`, `PaperLib.Probability.Moments.Central` for `ProbabilityTheory.factorialMoment`, `PaperLib.Probability.Moments.Cumulant` for `ProbabilityTheory.cumulant`, `PaperLib.Probability.Distributions.CountConvergence`).
- **Errata**: Ten compiled formulas or convergence claims in `arXiv:2103.10471v1` fail as printed under the paper's standing assumptions; each is disproved by a compiling counterexample and proved in sharp repaired form, documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Cumulants.lean`](Papers/arxiv_2103_10471/Cumulants.lean) | Stirling numbers, FCGF/CGF cumulants, Smith recursions, dispersion, PCPD | `stirlingSecond_eq_sum`, `factorialCumulant`, `countCumulant`, `IsUnderdispersed`, `IsPCPD`, `signedStirlingFirst_succ_succ_errata_witness` |
| [`InnovationLaws.lean`](Papers/arxiv_2103_10471/InnovationLaws.lean) | Logarithmic($p$), Appendix Lemma 2, Kemp's Poissonian Binomial, Heine($\lambda, q$), double products | `kempPoissonianBinomialMeasure`, `heineBeta`, `heineZeroMass`, `heineMeasure`, `logarithmicSeriesMeasure_printed_variance_counterexample`, `heine_printed_zero_mass_counterexample`, `tprod_one_add_comm_of_summable_abs` |
| [`BinomialThinning.lean`](Papers/arxiv_2103_10471/BinomialThinning.lean) | Section 1 (`bin_thin`, `semi gr`, `inar1_eq`, `func_eq`, Proposition 1) & Section 2 Remark 5 | `binomialThinKernel`, `binomialThinRV`, `inar1Kernel`, `IsINAR1Process`, `proposition_1_stationary_inar1`, `kStepInnovationLaw`, `inar1Kernel_pow_apply`, `pgf_inar1Kernel_pow_apply` |
| [`TailGeneratingFunction.lean`](Papers/arxiv_2103_10471/TailGeneratingFunction.lean) | Section 2 (`tail_gf`, `finite_mean`, affine product bounds) | `tailProb`, `tsum_tailProb_eq_integral`, `one_sub_pgf_eq_one_sub_mul_tsum_tailProb`, `abs_finset_prod_sub_le` |
| [`Foundations.lean`](Papers/arxiv_2103_10471/Foundations.lean) | Section 2 (Theorems 1–3, Remarks 2–3) | `backwardStationaryLaw`, `theorem_1_backwardStationaryLaw`, `theorem_2_factorialCumulant_and_countCumulant`, `theorem_3_stationary_inar1_backward`, `remark_2_hasSum_cumulants`, `remark_3_mean_variance_underdispersed` |
| [`LogarithmicModel.lean`](Papers/arxiv_2103_10471/LogarithmicModel.lean) | Section 3 (Lemma 1, Theorem 4, transitions, moments, cumulants) | `logThinnedParam`, `logThinnedZeroWeight`, `lemma_1_kStepInnovationLaw_eq_finite_mixture`, `theorem_4_stationary_inar1_logarithmic`, `isUnderdispersed_backwardStationaryLaw_logarithmic_iff`, `backwardStationaryLaw_logarithmic_cumulant_moment_pipeline` |
| [`BernoulliModel.lean`](Papers/arxiv_2103_10471/BernoulliModel.lean) | Section 4 & Appendix Theorem 5 (`pmf_Bern`, `tail_Bern`, `Bern1`–`Bern3`, `pcpd_2`, properties) | `bernLogPGF`, `bernPCPDLam`, `bernPCPDWeight`, `hasSum_backwardStationaryLaw_binomial_one_real_singleton`, `pgf_backwardStationaryLaw_binomial_one_eq_qPochhammerInf`, `isPCPD_backwardStationaryLaw_binomial_one`, `not_summable_fcgf_binomial_one_neg_inv`, `factorialMoment_backwardStationaryLaw_binomial_one` |
| [`BinomialModel.lean`](Papers/arxiv_2103_10471/BinomialModel.lean) | Section 5 (Theorem 6, transitions, derivative recursions, moments, cumulants) | `backwardStationaryLaw_binomial_eq_convolutionPower`, `isPCPD_backwardStationaryLaw_binomial`, `isPCPD_backwardStationaryLaw_binomial_printed_counterexample`, `iteratedDeriv_bernLogPGF`, `iteratedDeriv_pgf_backwardStationaryLaw_binomial_rec`, `factorialMoment_backwardStationaryLaw_binomial_rec`, `countCumulant_backwardStationaryLaw_binomial` |
| [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) | Sections 6–7 (Theorems 7–8, transitions, moments, cumulants) & Appendix Remark | `convPrefix`, `poBinLogPGF`, `kempPoissonianBinomial_printed_n_errata_witness`, `poBin_derivatives_moments_and_cumulants`, `heineBetaPowerSum`, `heineLogPGF`, `pgf_backwardStationaryLaw_heineMeasure_eq_prod`, `pgf_backwardStationaryLaw_heineMeasure_eq_exp`, `heine_kStep_printed_thinning_pmf_counterexample`, `heine_printed_variance_counterexample`, `not_summable_fcgf_heine_neg_inv`, `heine_printed_cumulant_counterexample`, `kempPoissonianBinomialMeasure_factorialMoment_and_factorialCumulant` |
| [`ConvolutionExtensions.lean`](Papers/arxiv_2103_10471/ConvolutionExtensions.lean) | Section 8 (convolution factorization, Poisson INAR(1), four Poisson-convolution examples) | `comp_binomialThinKernel_convPrefix`, `backwardStationaryLaw_conv`, `backwardStationaryLaw_convPrefix`, `backwardStationaryLaw_poissonMeasure`, `backwardStationaryLaw_poissonMeasure_conv_and_underdispersed`, `section8_poisson_convolution_examples` |

## Formalization and Notational Notes

- **Semigroup law (Eq. (2), Section 1)**: Eq. (2) denotes equality in distribution of iterated random-variable thinnings (`identDistrib_binomialThinRV_comp`) as well as exact Markov kernel composition (`binomialThinKernel_comp_binomialThinKernel`, `binomialThinKernel_comp_comm`).
- **Transition formulas (Eq. (42), Eq. (52), and Section 3)**: In Section 3 (`main.tex` line 599), $\min(l, k - 1)$ is handled cleanly by splitting $k = 0$ (mass $0$) and $1 \le k$. In Section 4 (Eq. (42), line 746), $k = 0$ is separated as $(1 - p)(1 - \alpha)^l$ alongside the $1 \le k \le l$ formula. In Section 5 (Eq. (52), line 894), the possibly negative exponent $m - k$ for $m < k \le l + m$ is written as the integer power `(m : ℤ) - (k : ℤ)`.
- **Sum start index $j = 0$ in cumulant conversions (Eq. (47), Eq. (60), Eq. (72), Eq. (86))**: Because `Nat.stirlingSecond r 0 = 0` for $1 \le r$ (`stirlingSecond_of_one_le_zero`), the $j = 0$ summand vanishes; Eq. (47) and Eq. (60) explicitly prove equality with both `Finset.Icc 1 r` and `Finset.range (r + 1)` sums (`countCumulant_backwardStationaryLaw_binomial_one_range`, `countCumulant_backwardStationaryLaw_binomial_range`), while Eq. (72) and Eq. (86) formalize the `Finset.Icc 1 r` sum.
- **Parameter label $n$ vs. $m$ in Section 6 (`main.tex` lines 1120–1134)**: The printed mean, variance, and dispersion index of the `Poissonian Binomial(m, q, c)` innovation and INAR(1) marginal write $q^n$ and $q^{2n}$ where the innovation parameter is $m$; `kempPoissonianBinomial_printed_n_errata_witness` disproves all five printed $n$-indexed expressions at $m = 2, n = 1$, `integral_natCast_kempPoissonianBinomialMeasure` and `variance_natCast_kempPoissonianBinomialMeasure` (`InnovationLaws.lean`) prove the innovation formulas with $m$, and `mean_variance_dispersion_backwardStationaryLaw_kempPoissonianBinomialMeasure` proves the stationary marginal statements with $m$.

## Formalization Notes

This document records compiled mathematical discrepancies found in `main.tex` (`arXiv:2103.10471v1`, Aly and Bouzar, 2021) under the paper's standing assumptions. Each discrepancy is accompanied by a compiling Lean 4 counterexample on the paper's canonical objects and the corresponding repaired theorem inside `namespace Papers.arxiv_2103_10471`.

### 1. Variance of the Logarithmic($p$) Innovation Law (Section 3, line 471)

- **Printed claim (`main.tex` line 471)**: For $p \in (0, 1)$, the variance of the logarithmic($p$) distribution is printed as
  $$(\sigma^{(f)})^2 = -\frac{p + \ln \overline{p}}{(\overline{p}\ln \overline{p})^2},$$
  omitting a factor of $p$ in the numerator (whereas the marginal variance formula on lines 620–622 of the same section uses the correct expression with $p$).
- **Counterexample**: `logarithmicSeriesMeasure_printed_variance_counterexample` in [`InnovationLaws.lean`](Papers/arxiv_2103_10471/InnovationLaws.lean) proves at $p = 1/2 \in (0, 1)$ that `variance (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure (1 / 2))` differs from the printed expression.
- **Repair**: `variance_natCast_logarithmicSeriesMeasure` (`InnovationLaws.lean`) proves
  $$\mathrm{Var}(\mathrm{Logarithmic}(p)) = -\frac{p\,(p + \ln(1 - p))}{(1 - p)^2 (\ln(1 - p))^2}.$$

### 2. Recurrence for Signed Stirling Numbers of the First Kind (Section 3, lines 649–651, Eq. (33))

- **Printed claim (`main.tex` line 649)**: The recurrence relation is printed as
  $$s(r + 1, j) = s(r, j - 1) - n\,s(r, j),$$
  with $n$ in place of $r$ (and line 651 writes $s(n, 0) = 0$, which requires $n \ge 1$ since $s(0, 0) = 1$).
- **Counterexample**: `signedStirlingFirst_succ_succ_errata_witness` in [`Cumulants.lean`](Papers/arxiv_2103_10471/Cumulants.lean) demonstrates that substituting $n = 0$ at $(r, j) = (2, 2)$ fails: $s(3, 2) = -3 \ne -1 = s(2, 1) - 0 \cdot s(2, 2)$.
- **Repair**: `Nat.signedStirlingFirst_succ_succ` (`PaperLib.Combinatorics.Enumerative.Stirling`, imported by [`Cumulants.lean`](Papers/arxiv_2103_10471/Cumulants.lean)) proves the standard recurrence $s(r + 1, j + 1) = s(r, j) - r \, s(r, j + 1)$ (together with `Nat.signedStirlingFirst_succ_zero` for $n \ge 1$ and `Nat.signedStirlingFirst_zero_zero`).

### 3. Convergence Domain of the Bernoulli INAR(1) FCGF Series (Section 4, line 804)

- **Printed claim (`main.tex` lines 800–804)**: After writing
  $$\ln \varphi_X(1 + t) = \sum_{r=1}^{\infty} \frac{(-1)^{r+1}(r - 1)!\,p^r}{1 - \alpha^r}\,\frac{t^r}{r!},$$
  line 804 states *"Since the series above converges everywhere, the factorial cumulants of all orders are finite..."*. Under $\alpha, p \in (0, 1)$, the factorial cumulant generating function series has finite radius of convergence $p^{-1} > 1$ rather than converging for all $t \in \mathbb{R}$.
- **Counterexample**: `not_summable_fcgf_binomial_one_neg_inv` in [`BernoulliModel.lean`](Papers/arxiv_2103_10471/BernoulliModel.lean) proves for every $\alpha \in (0, 1)$ and $p > 0$ that at $t = -p^{-1}$ the series is not summable (by comparison with the harmonic series).
- **Repair**: `hasSum_log_pgf_one_add_backwardStationaryLaw_binomial_one` (`BernoulliModel.lean`) establishes the FCGF series on the open disk $|t| < p^{-1}$, and `factorialCumulant_backwardStationaryLaw_binomial_one` establishes the finite factorial cumulants of all orders $r \ge 1$.

### 4. PCPD Weights for the Stationary Binomial($m, p$) INAR(1) Model (Section 5, lines 879–881, Eq. (51))

- **Printed claim (`main.tex` lines 879–881, Eq. (51))**: For $m \ge 1$ and $p < 1/2$, the PCPD parameters are printed as
  $$\lambda = m\sum_{n=1}^{\infty}{\frac{p^{n}}{n(1-\alpha^{n})}}\quad\text{and}\quad a_{n}(p,\alpha)=\frac{(-1)^{n+1}}{\lambda}\sum_{j=n}^{\infty}\binom{j}{n}{\frac{p^{j}}{j(1-\alpha^{j})}},$$
  omitting a factor of $m$ in the numerator of $a_n(p, \alpha)$, so $\sum_{n=1}^\infty a_n(p, \alpha) = 1/m \ne 1$ whenever $m \ge 2$.
- **Counterexample**: `isPCPD_backwardStationaryLaw_binomial_printed_counterexample` in [`BinomialModel.lean`](Papers/arxiv_2103_10471/BinomialModel.lean) proves at $m = 2, \alpha = 1/2, p = 1/4$ that the printed weights sum to $1/2 \ne 1$ and fail `IsPCPD`.
- **Repair**: `isPCPD_backwardStationaryLaw_binomial` (`BinomialModel.lean`) proves `IsPCPD` with $\lambda = m \cdot \mathrm{bernPCPDLam}(\alpha, p)$ and the normalized weights `bernPCPDWeight α p` (canceling the factor of $m$ between numerator and denominator).

### 5. Innovation Parameter $n$ vs. $m$ in Section 6 Moment and Dispersion Formulas (Section 6, lines 1120–1134)

- **Printed claim (`main.tex` lines 1120–1134)**: For the Poissonian Binomial($m, q, c$) innovation sequence and stationary INAR(1) marginal distribution, the printed formulas for $\mu_\varepsilon$, $\sigma_\varepsilon^2$, $\mu_X$, $\sigma_X^2$, and $I_X$ write $q^n$ and $q^{2n}$ (with unbound $n$) in place of $q^m$ and $q^{2m}$.
- **Counterexample**: `kempPoissonianBinomial_printed_n_errata_witness` in [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) proves at $m = 2, n = 1, \alpha = 1/2, q = 1/2, c = 1/2$ that all five printed formulas with $n$ differ from the true values.
- **Repair**: `integral_natCast_kempPoissonianBinomialMeasure` and `variance_natCast_kempPoissonianBinomialMeasure` ([`InnovationLaws.lean`](Papers/arxiv_2103_10471/InnovationLaws.lean)), together with `mean_variance_dispersion_backwardStationaryLaw_kempPoissonianBinomialMeasure` (`PoissonianBinomialAndHeineModels.lean`), prove all five identities with $m$.

### 6. Zero Probability Mass of the Heine($\lambda, q$) Distribution (Section 7, line 1235, Eq. (74))

- **Printed claim (`main.tex` line 1235)**: For $\lambda > 0$ and $q \in (0, 1)$, the zero probability mass is printed as
  $$f_0 = \prod_{j=0}^{\infty} (1 - \lambda q^j)^{-1},$$
  with a minus sign instead of a plus sign.
- **Counterexample**: `heine_printed_zero_mass_counterexample` in [`InnovationLaws.lean`](Papers/arxiv_2103_10471/InnovationLaws.lean) proves at $\lambda = 1/2, q = 1/2$ that $\prod_{j=0}^{\infty} (1 - \frac{1}{2}(\frac{1}{2})^j)^{-1}$ converges to a real number strictly greater than $1$, so it cannot be a probability mass.
- **Repair**: `hasProd_inv_one_add_mul_pow_heineZeroMass` and `heineMeasure_real_singleton` (`InnovationLaws.lean`) prove $f_0 = \prod_{j=0}^{\infty} (1 + \lambda q^j)^{-1} = ((-\lambda; q)_\infty)^{-1}$ and normalization to a probability measure.

### 7. $k$-Step Thinned Heine Component PMF $g_r^{(i)}$ (Section 7, line 1405)

- **Printed claim (`main.tex` line 1405)**: For the $k$-step conditional distribution of the Heine($\lambda, q$) INAR(1) model, the $i$-th thinned component PMF ($0 \le i \le k - 1$) is printed as
  $$g_r^{(i)} = \alpha^{ir} \sum_{l=0}^{\infty} \binom{r + l}{r} (1 - \alpha)^l f_{r+l},$$
  using $(1 - \alpha)^l$ in place of $(1 - \alpha^i)^l$.
- **Counterexample**: `heine_kStep_printed_thinning_pmf_counterexample` in [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) proves at $\alpha = 1/2, \lambda = 1/2, q = 1/2, i = 0, r = 0$ that `((binomialThinKernel ((1/2)^0)) ∘ₘ heineMeasure (1/2) (1/2)).real {0}` differs from the printed series.
- **Repair**: `inar1Kernel_pow_heineMeasure` (`PoissonianBinomialAndHeineModels.lean`) proves the exact formula with $(1 - \alpha^i)^l$.

### 8. Marginal Variance of the Stationary Heine INAR(1) Model (Section 7, line 1416)

- **Printed claim (`main.tex` lines 1415–1417)**: The stationary marginal variance is printed as
  $$\sigma_X^2 = \frac{1}{1 - \alpha^2} \sum_{r=0}^{\infty} \frac{\lambda q^r}{(1 + \lambda q^r)^2},$$
  omitting the $+\alpha \mu_\varepsilon$ term in the numerator required by Eq. (18) ($\sigma_X^2 = (\sigma_\varepsilon^2 + \alpha \mu_\varepsilon)/(1 - \alpha^2)$; note that the dispersion index $I_X$ on lines 1420–1422 includes $+\alpha$).
- **Counterexample**: `heine_printed_variance_counterexample` in [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) proves at $\alpha = 1/2, \lambda = 1, q = 1/2$ that the true variance strictly differs from the printed expression.
- **Repair**: `mean_variance_dispersion_backwardStationaryLaw_heineMeasure` (`PoissonianBinomialAndHeineModels.lean`) proves
  $$\sigma_X^2 = \frac{1}{1 - \alpha^2} \sum_{r=0}^{\infty} \frac{\lambda q^r}{1 + \lambda q^r}\left(\frac{1}{1 + \lambda q^r} + \alpha\right).$$

### 9. Convergence Domain of the Heine INAR(1) FCGF Series (Section 7, line 1435)

- **Printed claim (`main.tex` lines 1432–1435)**: For the Heine INAR(1) FCGF
  $$\ln \varphi_X(1 + t) = \sum_{r=1}^{\infty} \frac{(-1)^{r+1}(r - 1)!\,B_r}{1 - \alpha^r}\,\frac{t^r}{r!},$$
  line 1435 states *"Since the series above converges everywhere, the factorial cumulants of all orders are finite..."*. Because $B_r = \sum_{j=0}^\infty \beta_j^r \ge \beta_0^r$ where $\beta_0 = \lambda/(1 + \lambda) > 0$, the series has finite convergence radius $\beta_0^{-1} = 1 + \lambda^{-1} > 1$.
- **Counterexample**: `not_summable_fcgf_heine_neg_inv` in [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) proves for all $\alpha, q \in (0, 1)$ and $\lambda > 0$ that the FCGF series fails to converge (`¬ Summable`) at $t = -\beta_0^{-1}$.
- **Repair**: `heine_cumulants_and_moments` (`PoissonianBinomialAndHeineModels.lean`) proves the FCGF series identity on the open convergence disk $|t| < \beta_0^{-1} = 1 + \lambda^{-1}$ (with `heineBeta lam q 0` $= \beta_0$) and the exact factorial cumulants for all $r \ge 1$.

### 10. Marginal Cumulant Formula of the Stationary Heine INAR(1) Model (Section 7, line 1446, Eq. (86))

- **Printed claim (`main.tex` line 1446)**: The marginal cumulants are printed as
  $$\kappa_r = \sum_{j=0}^{r} S(r, j)\,(-1)^{j+1}\frac{(j - 1)!\,p^j}{1 - \alpha^j},$$
  carrying over $p^j$ from the Bernoulli section in place of $B_j = \sum_{k=0}^\infty \beta_k^j$.
- **Counterexample**: `heine_printed_cumulant_counterexample` in [`PoissonianBinomialAndHeineModels.lean`](Papers/arxiv_2103_10471/PoissonianBinomialAndHeineModels.lean) proves at $\alpha = 1/2, \lambda = 1, q = 1/2$ that no real scalar $p \in \mathbb{R}$ makes the printed formula hold simultaneously for $r = 1$ and $r = 2$.
- **Repair**: `heine_cumulants_and_moments` (`PoissonianBinomialAndHeineModels.lean`) proves the exact formula with `heineBetaPowerSum lam q j`.
