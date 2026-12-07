# Martingale Transformations of Brownian Motion with Application to Functional Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Mania and R. Tevzadze, *"Martingale Transformations of Brownian Motion with Application to Functional Equations"* (`arXiv:2108.06694v1`).

## Formalization Notes

The notes below record minor statement and proof-step discrepancies encountered while formalizing M. Mania and R. Tevzadze, *"Martingale Transformations of Brownian Motion with Application to Functional Equations"* (`arXiv:2108.06694v1`, compiled source `main.tex`). Each item includes a compiling Lean 4 counterexample on canonical carriers and the sharp amended statement proved in `namespace Papers.arxiv_2108_06694`.

### 1. Coefficient Non-Vanishing Condition in Theorem 1 (`main.tex`, Section 2, lines 229–236)

- **Compiled source statement**: Theorem 1 asserts that for a measurable strictly positive function `f : ℝ → ℝ`, `f(W_t) / E[f(W_t)]` is a martingale (or right-continuous martingale) if and only if `f(x) = a e^{\lambda x} + b e^{-\lambda x}` (or a.e.) for constants `a ≥ 0`, `b ≥ 0`, `a b ≠ 0`, and `\lambda ∈ ℝ`.
- **Note**: When `\lambda = 0` (e.g., `f(x) = 1` with `a = 1, b = 0, \lambda = 0`) or when one coefficient vanishes with `\lambda ≠ 0` (e.g., `f(x) = e^x` with `a = 1, b = 0, \lambda = 1`), `f` is strictly positive everywhere and `f(W_t) / E[f(W_t)]` is a continuous exponential martingale, yet `a b = 0`. The exact non-degeneracy condition equivalent to strict positivity of `f` is `a + b ≠ 0` (with `a ≥ 0, b ≥ 0`).
- **Counterexample**: `Papers.arxiv_2108_06694.exists_martingale_div_integral_not_mul_ne_zero` in [`Section2.lean`](Papers/arxiv_2108_06694/Section2.lean) instantiates `f(x) = Real.exp x` on canonical Wiener space `(gluedWienerNaturalFiltration, gluedWienerProcess, stdWienerInfinitePi)` and proves that no representation with `a b ≠ 0` exists even Lebesgue almost everywhere.
- **Amended formalization**: `Papers.arxiv_2108_06694.martingale_div_integral_and_ae_isRightContinuous_iff`, `Papers.arxiv_2108_06694.ae_eq_exp_comb_of_martingale_div_integral`, `Papers.arxiv_2108_06694.martingale_div_integral_iff_ae_eq_of_complete`, and `Papers.arxiv_2108_06694.martingale_div_integral_iff_ae_eq` in [`Section2.lean`](Papers/arxiv_2108_06694/Section2.lean) replace `a * b ≠ 0` with `a + b ≠ 0`.

### 2. Regularity Hypothesis in the Exponential Cauchy Equation (`main.tex`, Section 3, proof of Theorem 4, lines 685–691)

- **Compiled source statement**: In proving `i) → ii)` of Theorem 4, the text states that any bounded-from-below solution of `g(t) = g(t - s) g(s)` (`s ≤ t`) on `ℝ^+` has the form `g(t) = e^{c t}`, and infers integrability of `f(W_t)` from `g(t) = e^{c t}`.
- **Note**:
  1. Using a Hamel basis of `ℝ` over `ℚ`, an additive map `h : ℝ →+ ℝ` with `h(1) = 0` and `h(\sqrt{2}) = 1` yields `g(t) = \exp(h(t))`, which is strictly positive (hence globally bounded below by `0`) and satisfies `g(s + t) = g(s) g(t)` on `[0, ∞)` without having the form `\exp(c t)`. Aczél's characterization requires measurability or a strictly positive lower bound on a nondegenerate open interval.
  2. Before `E[f(W_t)]` is known to be finite, `g(t) = E[f(W_t)]` is only defined in `[0, ∞]`, so Gaussian integrability of `f` must be established beforehand.
- **Counterexample**: `Papers.arxiv_2108_06694.exists_add_eq_mul_nnreal_pos_not_exp` in [`QuadraticIntegrability.lean`](Papers/arxiv_2108_06694/QuadraticIntegrability.lean) constructs an explicit Hamel-basis exponential Cauchy solution on `ℝ≥0` bounded below by `0` that is not of the form `t ↦ Real.exp (c * t)`.
- **Amended formalization**: In [`QuadraticIntegrability.lean`](Papers/arxiv_2108_06694/QuadraticIntegrability.lean), `exists_exp_abs_bound_of_measurable_of_pos` uses Steinhaus's sumset theorem and `f(x + y) ≤ 2 f(x) f(y)` to obtain `f(x) ≤ A \exp(B |x|)` and Gaussian integrability of `f`, and `exists_exp_mul_of_add_eq_mul_nnreal_of_measurable` / `exists_exp_mul_of_add_eq_mul_nnreal_of_bddBelow_pos` establish `g(t) = \exp(c t)` under measurability or a positive lower bound on `(a, b)`.

### 3. Degree Convention for Heat Polynomials in Theorem 5 (`main.tex`, Section 4, lines 758–762 and 808–812)

- **Compiled source statement**: Theorem 5 (Eq. (45)) states that `f(t, x) = P(t, x) + c(t)` *"for some heat polynomial P of degree n"*.
- **Note**: As confirmed by Remark 4 and the Appendix expansion `f(t, x) = \sum_{k=0}^n C_k H_k(t, x) + c(t)`, `"degree n"` means total degree **at most** `n` (`IsHeatPolynomialOfDegreeLE n P`) rather than exact degree `n`. For `n = 2`, `f(t, x) = x` satisfies the quadratic-variation growth condition of Theorem 5, whereas no backward heat polynomial `P` of exact total degree `2` satisfies `x = P(t, x) + c(t)`.
- **Counterexample**: `Papers.arxiv_2108_06694.not_exists_isHeatPolynomialOfExactDegree_two_eq_id` in [`HeatPolynomial.lean`](Papers/arxiv_2108_06694/HeatPolynomial.lean) proves that no `P` with `IsHeatPolynomialOfExactDegree 2 P` satisfies `x = P(t, x) + c(t)`.
- **Amended formalization**: `Papers.arxiv_2108_06694.quadVar_bound_martingale_iff_isHeatPolynomialOfDegreeLE` in [`Section4QuadVar.lean`](Papers/arxiv_2108_06694/Section4QuadVar.lean) uses `IsHeatPolynomialOfDegreeLE n P_poly`.

### 4. Distinct Squared Volatilities `σ₁² ≠ σ₂²` and Coefficient Condition in Theorems 6–7 and Corollary 3 (`main.tex`, Section 4, lines 829, 893, 922, 928)

- **Compiled source statement**: Theorems 6 and 7 and Corollary 3 assume the martingale property *"for two different `\sigma_1 ≠ \sigma_2 ≠ 0`"* (and Theorem 7 additionally states `a b ≠ 0` in Eq. (55)).
- **Note**:
  1. In the backward heat equations `\partial_t u + (\sigma_i^2 / 2) \partial_{xx} u = 0`, subtracting the two equations yields the factor `(\sigma_1^2 - \sigma_2^2) / 2`. When `\sigma_1 = 1` and `\sigma_2 = -1`, `\sigma_1 ≠ \sigma_2` and both are nonzero, yet `\sigma_1^2 = \sigma_2^2 = 1`, so any spatially even martingale solution (such as `H_4(t, x) = x^4 - 6 t x^2 + 3 t^2` or a two-frequency mixture `\frac{1}{2}\cosh(x) e^{-t/2} + \frac{1}{2}\cosh(2x) e^{-2t}`) satisfies the martingale property at both `\sigma_1 = 1` and `\sigma_2 = -1` without having the quadratic, affine, or single-frequency exponential form.
  2. In Theorem 7 (Eq. (55)), `f(t, x) = c(t) e^{\lambda x}` (`a = 1, b = 0, \lambda ≠ 0`) or `f(t, x) = c(t)` (`\lambda = 0`) satisfies the normalized martingale property for all `\sigma ∈ ℝ` even though `a b = 0`; the exact condition is `a ≥ 0, b ≥ 0, a + b = 1`.
- **Counterexamples**: `Papers.arxiv_2108_06694.exists_twoScale_sub_integral_martingale_neg_scale_counterexample`, `exists_twoScale_div_integral_martingale_neg_scale_counterexample`, and `exists_twoScale_div_integral_martingale_not_mul_ne_zero` in [`TwoScaleMartingale.lean`](Papers/arxiv_2108_06694/TwoScaleMartingale.lean).
- **Amended formalization**: `Papers.arxiv_2108_06694.twoScale_sub_integral_martingale_tfae`, `twoScale_martingale_tfae`, and `twoScale_div_integral_martingale_tfae` in [`TwoScaleMartingale.lean`](Papers/arxiv_2108_06694/TwoScaleMartingale.lean) state `σ₁ ≠ 0`, `σ₂ ≠ 0`, and `σ₁ ^ 2 ≠ σ₂ ^ 2`, and use `a + b = 1` (`a ≥ 0, b ≥ 0`) in Theorem 7.

### 5. Odd-Index Coefficient Recurrence and Lower Bound in the Appendix (`main.tex`, Appendix, lines 1037 and 1044)

- **Compiled source statement**: For a heat polynomial `f(t, x) = \sum_{k=0}^n a_k(t) x^{n-k}`, the Appendix displays the odd-index equations as `a_{2j+1}'(t) = -\frac{(n - 2j + 3)(n - 2j + 2)}{2} a_{2j-1}(t)` for `0 < 2j + 1 ≤ n` (line 1037) and writes `1 < 2j + 1 ≤ n` in the corresponding integrated recurrence (line 1044).
- **Note**: Because `a_{2j-1}(t)` multiplies `x^{n - 2j + 1}`, differentiating twice in `x` yields `(n - 2j + 1)(n - 2j)`, so the backward heat equation `\partial_t f + \frac{1}{2} \partial_{xx} f = 0` gives `a_{2j+1}'(t) = -\frac{(n - 2j + 1)(n - 2j)}{2} a_{2j-1}(t)` for `1 < 2j + 1 ≤ n` (unifying with the even-index equations as `a_k'(t) = -\frac{(n - k + 2)(n - k + 1)}{2} a_{k-2}(t)` for all `2 ≤ k ≤ n`) rather than the shifted numerator `(n - 2j + 3)(n - 2j + 2)`. In addition, the differential display on line 1037 writes `0 < 2j + 1 ≤ n`, which over-includes `j = 0` (`2j + 1 = 1`, referencing `a_{2j-1} = a_{-1}`), whereas line 1044 tightens the range to `1 < 2j + 1 ≤ n` (`j ≥ 1`). For `n = 3` and `j = 1` (`2j + 1 = 3`, which satisfies `1 < 3 ≤ 3`), the true recurrence gives `a_3'(t) = -a_1(t)` (matching the Appendix's own `n = 3` example `a_3(t) = -C_1 t + C_3` on line 1053), whereas the printed shifted numerator evaluates to `-\frac{4 \cdot 3}{2} a_1(t) = -6 a_1(t)`.
- **Counterexample**: `Papers.arxiv_2108_06694.backwardHeat_sum_pow_degree_three_odd_index_counterexample` in [`ParabolicLiouville.lean`](Papers/arxiv_2108_06694/ParabolicLiouville.lean) exhibits the valid backward heat polynomial `f(t, x) = x^2 - t` (`n = 3` with `a_0 = 0, a_1 = 1, a_2 = 0, a_3(t) = -t`), which solves `\partial_t f + \frac{1}{2} \partial_{xx} f = 0` with `a_1(0) = 1` and `a_3'(0) = -1 ≠ -6`, refuting the printed shifted numerator `-\frac{(n - 2j + 3)(n - 2j + 2)}{2}` at `n = 3, j = 1`.
- **Amended formalization**: `Papers.arxiv_2108_06694.backwardHeat_sum_pow_iff_deriv_coeff` in [`ParabolicLiouville.lean`](Papers/arxiv_2108_06694/ParabolicLiouville.lean) enforces `a_k'(t) = -\frac{(n - k + 2)(n - k + 1)}{2} a_{k-2}(t)` for all `k` with `2 ≤ k ≤ n`.

## Source & Attribution

- **Title**: *Martingale Transformations of Brownian Motion with Application to Functional Equations*
- **Author(s)**: M. Mania, R. Tevzadze
- **Copyright**: Copyright © 2021 M. Mania, R. Tevzadze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06694 (`arXiv:2108.06694v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, examples, and counterexamples in this formalization live inside `namespace Papers.arxiv_2108_06694` and cover the main results and intermediate arguments from Sections 2–4 and the Appendix of `arXiv:2108.06694v1`:

- **Section 2 (Brownian Martingale Transformations)**: multiplicative (`f(W_t) / E[f(W_t)]`), additive mean-compensated (`f(W_t) - E[f(W_t)]`), and uncompensated (`f(W_t)`) Brownian martingale characterizations for Lebesgue measurable (`AEMeasurable f volume`) functions—covering right-continuous versions, unconditional `a.e.` forward directions, complete-filtration `a.e.` equivalences matching the source paper's complete probability space hypothesis, and unaugmented-filtration Borel `a.e.` equivalences (Theorems 1–2 and Corollary 1).
- **Section 3 (Functional Equations)**: reflected Brownian bridge symmetry (Lemma 1), rational quadratic scaling, Gaussian and local integrability of Lebesgue measurable quadratic solutions (Lemma 2 and Remark 1), Steinhaus exponential growth bounds and exponential Cauchy classification on `[0, ∞)`, and three-way martingale characterizations of Lebesgue measurable (`AEMeasurable f volume`) solutions of Cauchy's additive equation, the quadratic functional equation (Theorem 3), and strictly positive Lebesgue measurable solutions of d'Alembert's functional equation (Theorem 4).
- **Section 4 (Time-Dependent Brownian Martingales)**: predictable quadratic-variation growth characterizations of space-time Brownian martingales via backward heat polynomials and Hermite expansions (Theorem 5, Corollary 2, Remark 2, and Remark 4), non-polynomial exponential martingale mixtures (Remark 3), and two-volatility (`σ₁² ≠ σ₂²`) and all-volatility time-dependent martingale characterizations (Theorems 6–7 and Corollary 3).
- **Appendix (Backward Heat Polynomials and Hermite Basis)**: Gaussian Rodrigues formula for space-time Hermite polynomials `H_k(t, x)`, exponential generating function, coefficient ODE recurrence, linear independence, Hermite basis expansion, and the explicit degree-`3` example.

Minor statement and proof-step discrepancies identified during formalization (together with compiling counterexamples on canonical Wiener space and sharp amended statements) are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| [`GaussianHeat.lean`](Papers/arxiv_2108_06694/GaussianHeat.lean) | Sections 2–4 | Backward heat convolution `backwardHeatConv`, Hermite–Rodrigues regularity, conditional expectation bridge formulas, reflected Brownian symmetry (Lemma 1), right-continuous path rigidity, and 1D ODE solvers. |
| [`Section2.lean`](Papers/arxiv_2108_06694/Section2.lean) | Section 2 | Theorems 1a–1b, Theorems 2a–2b, Corollaries 1a–1b (for `AEMeasurable f volume` with right-continuous, unconditional `a.e.` forward, and complete-filtration `a.e.` forms, plus Borel `a.e.` forms), Theorem 1 `a * b ≠ 0` counterexample, and canonical Wiener-space witnesses. |
| [`QuadraticIntegrability.lean`](Papers/arxiv_2108_06694/QuadraticIntegrability.lean) | Section 3 | Quadratic functional equation `IsQuadraticEq`, rational homogeneity, Lemma 2 and Remark 1 for `AEMeasurable f volume`, exponential Cauchy classification on `ℝ≥0` (with Hamel-basis counterexample), and forward martingale implications for quadratic and d'Alembert equations. |
| [`Section3.lean`](Papers/arxiv_2108_06694/Section3.lean) | Section 3 | Three-way martingale equivalences and probabilistic classifications for Lebesgue measurable (`AEMeasurable f volume`) solutions of Cauchy's additive equation, the quadratic equation (Theorem 3), and d'Alembert's equation (Theorem 4). |
| [`HeatPolynomial.lean`](Papers/arxiv_2108_06694/HeatPolynomial.lean) | Section 4 & Appendix | Bivariate backward heat polynomials (`IsHeatPolynomial`, `IsHeatPolynomialOfDegreeLE`, `IsHeatPolynomialOfExactDegree`), Rodrigues formula, generating function, linear independence, Hermite basis theorem, and degree-`3` example. |
| [`HeatMartingale.lean`](Papers/arxiv_2108_06694/HeatMartingale.lean) | Section 4 | Spatial derivative parabolic bounds, Itô integral representation of space-time Hermite and heat polynomials, and predictable quadratic-variation growth bounds. |
| [`QuadVarBound.lean`](Papers/arxiv_2108_06694/QuadVarBound.lean) | Section 4 | Backward-heat smoothing and spatial-gradient parabolic bounds `(∂_x u(t, x))^2 ≤ C (1 + t + x^2)^m` from predictable quadratic-variation dominance. |
| [`ParabolicLiouville.lean`](Papers/arxiv_2108_06694/ParabolicLiouville.lean) | Section 4 & Appendix | Parabolic Liouville theorem on `(0, ∞) × ℝ`, heat-polynomial coefficient ODE recurrence (Appendix), and exponential martingale mixtures `expMartingaleMixture` (Remark 3). |
| [`Section4QuadVar.lean`](Papers/arxiv_2108_06694/Section4QuadVar.lean) | Section 4 | Theorem 5 (Eq. (45)), Corollary 2 (Eq. (47)), Remark 2 (`a.e.` version), Remark 4 (Hermite series form), and degree-`3` Wiener-space witness. |
| [`TwoScaleMartingale.lean`](Papers/arxiv_2108_06694/TwoScaleMartingale.lean) | Section 4 | Theorem 6 (Eq. (48)), Corollary 3 (Eq. (54)), Theorem 7 (Eq. (55)), opposite-sign volatility counterexamples (`σ₁ = 1, σ₂ = -1`), and Wiener-space witnesses. |
