# Formalization of `arXiv:2111.13487`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Summary of verified discrepancies between compiled statements in `main.tex` (`arXiv:2111.13487v1`) and the true mathematical identities:

1. **§3.2 (`main.tex:450`)**: Mardia bivariate Pareto covariance has `(a - 2)` in the denominator rather than `(a - 2)²`.
2. **§3.2, Lemma 1 (`main.tex:472`)**: Equal-shape independent Pareto product PDF requires `(θ_X θ_Y)^a` rather than `θ_X θ_Y`.
3. **§4.1 (`main.tex:513`)**: Folded `(0, ∞)` Gaussian–Student's t product integral requires `μ_X = 0` (for general `μ_X`, both `-(x - μ_X)²` and `-(x + μ_X)²` terms appear).
4. **§4.1 (`main.tex:531, 534`)**: Independent Gaussian–Student's t product variance is `n_Y / (n_Y - 2) * (σ_X² + μ_X²)`, reducing to `(n_Y / (n_Y - 2)) σ_X²` only when `μ_X = 0`.
5. **§4.3 (`main.tex:622, 625`)**: Independent log-normal–Student's t product variance is `(n_Y / (n_Y - 2)) * exp(2 μ_X + 2 σ_X²)` (decreasing to `E[X²]`, not `Var(X)`).
6. **§4.4 (`main.tex:661, 663`)**: Independent log-normal–Pareto product variance is `θ_Y² a_Y exp(σ_X²) (exp(σ_X²) / (a_Y - 2) - a_Y / (a_Y - 1)²)` (neither linear in `θ_Y` nor equal to `Var(X) Var(Y)`).

This document records verified discrepancies between compiled statements in `main.tex` (`arXiv:2111.13487v1`, Julia Adamska, Łukasz Bielak, Joanna Janczura, Agnieszka Wyłomańska) and the true mathematical identities under all standing and local hypotheses. Every item below is a minor repairable discrepancy: we provide both a formal counterexample on the genuine probability carrier (proved under standard Lean axioms) and a formally proved adjusted formulation.

---

### 1. Mardia Bivariate Pareto Covariance (§3.2, `main.tex:450`, `arXiv:2111.13487v1`)

- **Printed statement**: For a Mardia bivariate Pareto Type I random vector `(X, Y)` with shape `a > 2` and scales `θ_X, θ_Y > 0`, Eq. at `main.tex:450` writes
  $$\mathrm{cov}(X, Y) = \frac{\theta_X \theta_Y}{(a - 1)^2 (a - 2)^2}, \qquad \mathrm{corr}(X, Y) = \frac{1}{a}.$$
- **Note**: The denominator of `\mathrm{cov}(X, Y)` contains an extraneous square on `(a - 2)`. With `Var(X) = a θ_X² / ((a - 1)² (a - 2))` and `Var(Y) = a θ_Y² / ((a - 1)² (a - 2))`, the correlation identity `\mathrm{corr}(X, Y) = 1 / a` (which is correct) requires the true covariance
  $$\mathrm{cov}(X, Y) = \frac{\theta_X \theta_Y}{(a - 1)^2 (a - 2)}.$$
  The printed formula disagrees with the true covariance for every `a > 2` with `a ≠ 3`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_mardiaPareto_covariance_printed_ne` (all `2 < a`, `a ≠ 3`, `0 < θX`, `0 < θY`) and concrete witness `Papers.arxiv_2111_13487.erratum_mardiaPareto_covariance_printed_false` (`a = 4, θ_X = θ_Y = 1`, where `cov(X, Y) = 1/18 ≠ 1/36`) in `Papers/arxiv_2111_13487/Pareto.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.covariance_mardiaPareto`, `Papers.arxiv_2111_13487.covariance_mardiaPareto_of_hasLaw`, and `Papers.arxiv_2111_13487.correlation_mardiaPareto` in `Papers/arxiv_2111_13487/Pareto.lean`.

---

### 2. Missing Exponent in Lemma 1 Equal-Shape Independent Pareto Product PDF (§3.2, Lemma 1, `main.tex:472`, `arXiv:2111.13487v1`)

- **Printed statement**: In Lemma 1, when `X` and `Y` are independent Pareto Type I random variables with equal shapes `a_X = a_Y = a > 0` and scales `θ_X, θ_Y > 0`, `main.tex:472` writes
  $$f_Z(z) = a^2 (\theta_X \theta_Y) z^{-a - 1} \log\!\left(\frac{z}{\theta_X \theta_Y}\right), \qquad z > \theta_X \theta_Y.$$
- **Note**: The exponent `a` on `(θ_X θ_Y)` is missing. Integrating the printed expression over `(θ_X θ_Y, ∞)` yields `(θ_X θ_Y)^{1 - a}`, which is not `1` whenever `a ≠ 1` and `θ_X θ_Y ≠ 1`. The true density is
  $$f_Z(z) = a^2 (\theta_X \theta_Y)^a z^{-a - 1} \log\!\left(\frac{z}{\theta_X \theta_Y}\right), \qquad z > \theta_X \theta_Y.$$
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_lemma1_equal_shape_printed_general` (all `0 < a`, `a ≠ 1`, `0 < θX`, `0 < θY`, `θX * θY ≠ 1`) and concrete witness `Papers.arxiv_2111_13487.erratum_lemma1_equal_shape_printed_false` (`a = 2, θ_X = 2, θ_Y = 1`, where the printed formula integrates to `1/2 ≠ 1` and disagrees with the true density everywhere on `(2, ∞)`) in `Papers/arxiv_2111_13487/Pareto.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.rohatgiIndepPDF_pareto_eq`, `Papers.arxiv_2111_13487.lemma1_indepPareto_map_mul_eq_withDensity`, and `Papers.arxiv_2111_13487.lemma1_indepPareto_pdf_ae_eq` in `Papers/arxiv_2111_13487/Pareto.lean`.

---

### 3. Folded `(0, ∞)` Integral in Gaussian–Student's t Product PDF (§4.1, Eq. (28), `main.tex:513`, `arXiv:2111.13487v1`)

- **Printed statement**: Under general Gaussian mean `μ_X ∈ ℝ`, `σ_X > 0`, and independent Student's t degrees of freedom `n_Y > 0`, the third line of Eq. (28) (`main.tex:513`) folds the full-line integral over `(-∞, ∞)` into
  $$\frac{2 \Gamma((n_Y + 1)/2)}{\pi \sigma_X \sqrt{2 n_Y} \Gamma(n_Y / 2)} \int_0^\infty \frac{1}{x} \exp\!\left\{-\frac{(x - \mu_X)^2}{2 \sigma_X^2}\right\} \left(1 + \frac{z^2}{n_Y x^2}\right)^{-(n_Y + 1)/2} dx.$$
- **Note**: Folding `∫_{-∞}^∞` into `2 ∫_0^∞` requires the integrand to be even in `x`, which holds if and only if `μ_X = 0`. For general `μ_X ∈ ℝ`, splitting at `0` yields
  $$\frac{\Gamma((n_Y + 1)/2)}{\pi \sigma_X \sqrt{2 n_Y} \Gamma(n_Y / 2)} \int_0^\infty \frac{1}{x} \left(\exp\!\left\{-\frac{(x - \mu_X)^2}{2 \sigma_X^2}\right\} + \exp\!\left\{-\frac{(x + \mu_X)^2}{2 \sigma_X^2}\right\}\right) \left(1 + \frac{z^2}{n_Y x^2}\right)^{-(n_Y + 1)/2} dx.$$
  For `μ_X > 0` and `z ≠ 0`, the printed folded integral is strictly larger than the true density (the second line of Eq. (28) at `main.tex:512` over `(-∞, ∞)` is correct for all `μ_X ∈ ℝ`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_gaussStudentT_folded_printed_lt`, `Papers.arxiv_2111_13487.erratum_gaussStudentT_folded_printed_ne` (all `μ_X ≠ 0`, `z ≠ 0`), and concrete witness `Papers.arxiv_2111_13487.erratum_gaussStudentT_folded_printed_false` (`μ_X = 1, σ_X = 1, n_Y = 1, z = 1`) in `Papers/arxiv_2111_13487/GaussianMixed.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.gaussStudentTPDFReal_eq_setIntegral_Ioi` (general `μ_X`) and `Papers.arxiv_2111_13487.gaussStudentTPDFReal_zero_mean_eq_two_mul_Ioi` (`μ_X = 0`) in `Papers/arxiv_2111_13487/GaussianMixed.lean`.

---

### 4. Missing `μ_X²` Term in Gaussian–Student's t Product Variance (§4.1, `main.tex:531, 534`, `arXiv:2111.13487v1`)

- **Printed statement**: Under general `μ_X ∈ ℝ`, `σ_X > 0`, and `n_Y > 2`, `main.tex:531` states `Var(Z) = (n_Y / (n_Y - 2)) σ_X²`, and `main.tex:534` states that `Var(Z)` decreases to `σ_X²` as `n_Y → ∞`.
- **Note**: Since `E[Y] = 0` and `E[X²] = σ_X² + μ_X²`, independence yields
  $$\mathrm{Var}(XY) = \mathbb{E}[X^2]\mathbb{E}[Y^2] - (\mathbb{E}[X]\mathbb{E}[Y])^2 = \frac{n_Y}{n_Y - 2}(\sigma_X^2 + \mu_X^2),$$
  which decreases to `σ_X² + μ_X²` as `n_Y → ∞`. The printed formula holds if and only if `μ_X = 0`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_gaussStudentT_variance_printed_ne` (all `μ_X ≠ 0`, `2 < n_Y`) and concrete witness `Papers.arxiv_2111_13487.erratum_gaussStudentT_variance_printed_false` on `(gaussianReal 1 1).prod (studentTMeasure 4)` (`Var(Z) = 4 ≠ 2`) in `Papers/arxiv_2111_13487/GaussianMixed.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.variance_mul_gaussStudentT`, `Papers.arxiv_2111_13487.variance_mul_gaussStudentT_zero_mean`, and `Papers.arxiv_2111_13487.tendsto_gaussStudentT_variance` in `Papers/arxiv_2111_13487/GaussianMixed.lean`.

---

### 5. Log-Normal–Student's t Product Variance and Limit (§4.3, `main.tex:622, 625`, `arXiv:2111.13487v1`)

- **Printed statement**: For independent `X ~ LogNormal(μ_X, σ_X²)` and `Y ~ t(n_Y)` (`n_Y > 2`), `main.tex:622` writes
  $$\mathrm{Var}(Z) = \frac{n_Y}{n_Y - 2} \exp(\sigma_X^2 - 1)\exp(2\mu_X + \sigma_X^2),$$
  and `main.tex:625` states that `Var(Z)` decreases to `Var(X)` as `n_Y → ∞`.
- **Note**: Two issues compound here: (i) `Var(X) = (\exp(\sigma_X^2) - 1)\exp(2\mu_X + \sigma_X^2)` rather than `\exp(\sigma_X^2 - 1)\exp(2\mu_X + \sigma_X^2)`, and (ii) because `E[X] = \exp(\mu_X + \sigma_X^2 / 2) > 0` while `E[Y] = 0`,
  $$\mathrm{Var}(XY) = \mathbb{E}[X^2]\mathbb{E}[Y^2] = \frac{n_Y}{n_Y - 2}\exp(2\mu_X + 2\sigma_X^2),$$
  which decreases to `E[X²] = exp(2 μ_X + 2 σ_X²) = Var(X) + E[X]² > Var(X)` as `n_Y → ∞`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_logNormalStudentT_variance_printed_ne` (all `μ_X`, `σ_X`, `2 < n_Y`), `Papers.arxiv_2111_13487.erratum_logNormalStudentT_variance_printed_false` (on `(logNormalMeasure 0 1).prod (studentTMeasure 4)`, where `2 e² ≠ 2 e`), and `Papers.arxiv_2111_13487.erratum_logNormalStudentT_limit_gt_varX` / `erratum_logNormalStudentT_limit_ne_varX` in `Papers/arxiv_2111_13487/LogNormalMixed.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.variance_mul_logNormalStudentT`, `Papers.arxiv_2111_13487.variance_mul_logNormalStudentT_eq_mul_secondMoment`, and `Papers.arxiv_2111_13487.tendsto_logNormalStudentT_variance` in `Papers/arxiv_2111_13487/LogNormalMixed.lean`.

---

### 6. Log-Normal–Pareto Product Variance (§4.4, `main.tex:661, 663`, `arXiv:2111.13487v1`)

- **Printed statement**: For independent `X ~ LogNormal(0, σ_X²)` (`σ_X > 0`) and `Y ~ Pareto(θ_Y, a_Y)` (`θ_Y > 0, a_Y > 2`), `main.tex:661` writes
  $$\mathrm{Var}(Z) = \frac{\theta_Y a_Y}{a_Y - 2}\bigl(\exp(\sigma_X^2) - 1\bigr)\exp(\sigma_X^2),$$
  and `main.tex:663` states that `Var(Z)` is the product of the marginal variances `Var(X) Var(Y)`.
- **Note**: Using `E[X] = exp(σ_X² / 2)`, `E[X²] = exp(2 σ_X²)`, `E[Y] = a_Y θ_Y / (a_Y - 1)`, and `E[Y²] = a_Y θ_Y² / (a_Y - 2)`, the true variance is
  $$\mathrm{Var}(XY) = \mathbb{E}[X^2]\mathbb{E}[Y^2] - \mathbb{E}[X]^2 \mathbb{E}[Y]^2 = \theta_Y^2 a_Y \exp(\sigma_X^2)\left(\frac{\exp(\sigma_X^2)}{a_Y - 2} - \frac{a_Y}{(a_Y - 1)^2}\right).$$
  The printed formula is linear rather than quadratic in `θ_Y`, omits the `(a_Y - 1)^{-2}` structure of `E[Y]²`, and `Var(XY) = Var(X) Var(Y) + E[X]² Var(Y) + E[Y]² Var(X) > Var(X) Var(Y)` strictly because `E[X] > 0` and `E[Y] > 0`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_printed_gt_of_one_le`, `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_printed_false` (on `(logNormalMeasure 0 1).prod (paretoMeasure 1 3)`), `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_scaling_false` (quadratic vs. linear scaling at `θ_Y = 2`), and `Papers.arxiv_2111_13487.erratum_logNormalPareto_variance_gt_prod` / `erratum_logNormalPareto_variance_ne_prod` in `Papers/arxiv_2111_13487/LogNormalMixed.lean`.
- **Formal repair**: `Papers.arxiv_2111_13487.variance_mul_logNormalPareto` in `Papers/arxiv_2111_13487/LogNormalMixed.lean`.

---

### Harmless Intermediate / Notational Notes (Not Formalization notes)

- **Appendix A (`main.tex:870`)**: In the `z < 0` differentiation of `F_Z(z)`, the intermediate line omits the factor `1 / θ_Y` on `f_X(z / θ_Y)` and reverses the sign on the integral term; both typos self-correct on `main.tex:872–875`, and Lemma 2 holds as stated. Also, `main.tex:568, 859` refer to `\gamma(\alpha, x) = \int_0^x t^{\alpha - 1} e^{-t} dt` as the "upper incomplete Gamma function" in prose while giving the lower incomplete Gamma integral formula (`TauCeti.lowerIncompleteGamma`).
- **Lemma 3 & Appendix B (`main.tex:650–652, 915–916`)**: When differentiating `F_Z(z)` in Appendix B, an extraneous factor `θ_Y` appears on both the first (`\phi`) term and the third (`-\phi`) term; because those two terms are algebraically opposite (`(1 / (\sigma_X z))\phi(u) - (1 / (\sigma_X z))\phi(u) = 0`), the extra `θ_Y` factors cancel identically and Lemma 3 (Eq. (35)) holds pointwise as printed (proved in `Papers.arxiv_2111_13487.logNormalParetoPDFReal_eq_simple` and `lemma3_logNormalPareto_map_mul_eq_withDensity`).

## Source & Attribution

- **Title**: *On the distribution of the product of two continuous random variables with an application to electricity market transactions. Finite and infinite-variance case*
- **Author(s)**: Julia Adamska, Łukasz Bielak, Joanna Janczura, Agnieszka Wyłomańska
- **Copyright**: Copyright © 2021 Julia Adamska, Łukasz Bielak, Joanna Janczura, Agnieszka Wyłomańska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13487 (`arXiv:2111.13487v1`); arXiv math.PR (2021-11-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes all theoretical results of Adamska, Bielak, Janczura, and Wyłomańska (`arXiv:2111.13487v1`), covering the probability density functions, cumulative distribution functions, moments, asymptotic tail behavior, conditional factorizations, maximum-likelihood / method-of-moments identities, and scale non-identifiability of products `Z = X * Y` of continuous random variables from Gaussian, log-normal, Student's t, and Pareto Type I families (both dependent and independent).

All declarations live in `namespace Papers.arxiv_2111_13487`, are exported by `Papers/arxiv_2111_13487.lean`, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external `megatheorem` or conjecture axioms. All distributions are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability carriers (`gaussianReal`, `multivariateGaussian`, `logNormalMeasure`, `multivariateLogNormalMeasure`, `studentTMeasure`, `multivariateTMeasure`, `chiSquaredMeasure`, `paretoMeasure`, `multivariateParetoMeasure`, `Real.besselK`, `TauCeti.lowerIncompleteGamma`, `HasPDF`, `HasBivariatePDF`).

Six minor repairable discrepancies in printed formulas of `arXiv:2111.13487v1` are documented in `## Formalization Notes`, each accompanied by a formal counterexample theorem on the genuine probability carrier and a proved adjusted formulation.

Numerical Monte Carlo simulations and empirical EPEX SPOT German intraday electricity market plots/histograms in Sections 5–6 (Figures 1–14) and qualitative discussion in Section 7 are empirical/numerical illustrations without formal mathematical claims; the mathematical statements appearing in Section 5 (conditional distribution factorization for Mardia bivariate Pareto simulation, product likelihood, method-of-moments recovery for centered bivariate Gaussian products, and scale-parameter non-identifiability) are formalized.

## Module Map

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `Papers/arxiv_2111_13487.lean` | Entrypoint | Re-exports all seven modules |
| `Papers/arxiv_2111_13487/GeneralProduct.lean` | §1, App. A–B setup | Dependent & independent Rohatgi product PDF theorems (Eqs. (2)–(3)), Euclidean bivariate density bridge, independent product moments, conditional CDF disintegration, piecewise-differentiable CDF-to-density identification |
| `Papers/arxiv_2111_13487/FiniteVariance.lean` | §2.1, §2.1.1 | Bivariate Gaussian density (Eq. (4)), zero-correlation ↔ independence, `ρ = ±1` chi-squared boundary, centered product PDF with `K_0` (Eq. (5)) and Variance-Gamma / GAL identification, Craig's general moments (Eqs. (6)–(7)); bivariate log-normal representation (Eqs. (8)–(9)), covariance (Eq. (10)), joint PDF (Eq. (11)), and log-normal closure under products (Eq. (12)) |
| `Papers/arxiv_2111_13487/StudentT.lean` | §3.1 | Bivariate Student's t scale-mixture construction (Eq. (13)), joint PDF (Eq. (14)), marginals (Eq. (15)), covariance `n ρ / (n - 2)` (Eq. (16)), zero-correlation non-independence, dependent product PDF (Eq. (17)), independent product PDF (Eq. (18)), moments (Eq. (19)), monotonicity, and limits |
| `Papers/arxiv_2111_13487/Pareto.lean` | §3.2, §5 cond. | Mardia bivariate Pareto Type I density (Eq. (20)), marginals (Eq. (21)), survival & conditional factorization (`main.tex:682`), true covariance & correlation `1 / a` (Eq. (22), + Note #1), dependent product PDF (Eq. (23)), **Lemma 1** (Eqs. (24)–(25)) for distinct and equal shapes (+ Note #2), independent moments (Eqs. (26)–(27)) |
| `Papers/arxiv_2111_13487/GaussianMixed.lean` | §4.1, §4.2, App. A | Independent Gaussian–Student's t product PDF (Eq. (28), + Note #3) and moments (Eq. (29), + Note #4); independent Gaussian–Pareto CDF & Appendix A proof of **Lemma 2** (Eq. (30)), power-law tail asymptotic (Eq. (31)), moments (Eq. (32)), and limits |
| `Papers/arxiv_2111_13487/LogNormalMixed.lean` | §4.3, §4.4, App. B | Independent log-normal–Student's t product PDF (Eq. (33)) and moments (Eq. (34), + Note #5); independent log-normal–Pareto CDF & Appendix B proof of **Lemma 3** (Eq. (35), including exact cancellation to 1-term form and tail asymptotic), and moments (Eq. (36), + Note #6) |
| `Papers/arxiv_2111_13487/Estimation.lean` | §5 | Sample product likelihood and log-likelihood equivalence (Eq. (37)), closed-form method-of-moments recovery for centered bivariate Gaussian products (`main.tex:688`), and scale-parameter non-identifiability (`main.tex:690`) |
