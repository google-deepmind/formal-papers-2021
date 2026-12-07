# Some Estimates of the Generalized Beukers Integral with Techniques of Partial Fraction Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiaowei Wang, *Some Estimates of the Generalized Beukers Integral with Techniques of Partial Fraction Decomposition* (`arXiv:2101.11396v1`, 27 January 2021), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

During the formalization of Xiaowei Wang, *Some Estimates of the Generalized Beukers Integral with Techniques of Partial Fraction Decomposition* (`arXiv:2101.11396v1`), three statement discrepancies in the compiled LaTeX source (`Generalized_Beukers_Integral.tex`) were identified, verified by compiling Lean 4 counterexamples on the canonical carriers of the paper, and repaired in the formalized theorems.

---

### 1. Section 1, Lemma 2 (lines 115–128): Sign Factor in $\mu_{ij}$ and Multiplicity Sum Condition

#### Source Statement (`arXiv:2101.11396v1`)
For distinct complex numbers $c_1, \dots, c_n$, positive integers $b_1, \dots, b_n$, and $x \in \mathbb{C} \setminus \{-c_1, \dots, -c_n\}$, Lemma 2 states
$$\prod_{i=1}^n \frac{1}{(c_i + x)^{b_i}} = \sum_{i=1}^n \sum_{j=1}^{b_i} \frac{\mu_{ij}}{(c_i + x)^j}, \qquad \mu_{ij} = \frac{(-1)^{j - 1}}{(b_i - j)!} \left.\frac{\mathrm{d}^{b_i - j}}{\mathrm{d}z^{b_i - j}}\right|_{z = c_i} \left(\prod_{\ell = 1,\, \ell \ne i}^n \frac{1}{(c_\ell - z)^{b_\ell}}\right),$$
together with $\sum_{i=1}^n \mu_{i1} = 0$.

#### Note
1. **Sign factor**: In the proof of Lemma 2 (lines 160–161), cancelling $(b_i - 1)!$ against $(j - 1)!\binom{b_i - 1}{j - 1} = (b_i - 1)!/(b_i - j)!$ in the denominator $\prod_{\ell=1}^n (-1)^{b_\ell - 1}(b_\ell - 1)!$ omitted the factor $(-1)^{b_i - 1}$, leaving $(-1)^{j - 1}$ in place of $(-1)^{j - 1} / (-1)^{b_i - 1} = (-1)^{b_i - j}$.
2. **Boundary case $n = 1, b_1 = 1$**: Just as $\sum_{i=1}^n \lambda_i = 0$ in Lemma 1 requires $n \ge 2$ (for $n = 1$, $\lambda_1 = 1$), $\sum_{i=1}^n \mu_{i1} = 0$ requires $\sum_{i=1}^n b_i \ge 2$ (for $n = 1, b_1 = 1$, $\mu_{1,1} = 1$).

#### Counterexample and Formalization
- **Lean counterexample** (`Papers.arxiv_2101_11396.paperInhomPfdCoeff_counterexample` in `Papers/arxiv_2101_11396/PartialFractions.lean`): For $r = 2$, $c = (0, 1)$, $b = (2, 1)$, and $x = 2$, the literal printed formula gives $\mu_{0,1} = 1$, $\mu_{0,2} = -1$, and $\mu_{1,1} = 1$, so the right-hand side evaluates to $1/2 - 1/4 + 1/3 = 7/12 \ne 1/12 = \prod_i (c_i + x)^{-b_i}$ and $\mu_{0,1} + \mu_{1,1} = 2 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2101_11396.inhomPfdCoeff` uses the exact sign $(-1)^{b_i - j}$, establishing `inhom_pfd_eq` for all $r \ge 1$ and `sum_inhomPfdCoeff_one_eq_zero` whenever $\sum_i b_i \ge 2$ (with boundary value `sum_inhomPfdCoeff_one_single` when $r = 1$ and $b_0 = 1$).

---

### 2. Section 3, Theorem 5 (lines 490–504): Individual vs. Joint Coprimality of Numerator Coefficients

#### Source Statement (`arXiv:2101.11396v1`)
For $n \ge 2$, $m, a_1, \dots, a_n \ge 0$, and $b_+ = \max\{b_1, \dots, b_r\}$, Theorem 5 states
$$I_m(a_1, \dots, a_n) = \frac{p_1 + p_2 \zeta(m + 2) + \dots + p_n \zeta(m + b_+)}{q}$$
where $p_1, \dots, p_n, q \in \mathbb{Z}$ satisfy $(p_i, q) = 1$ for all $i$, and bounds the divisors of $q$.

#### Note
Requiring **individual** coprimality $\gcd(p_i, q) = 1$ for every coefficient $p_i$ simultaneously with $q > 0$ is impossible in general (and the proof on line 644 indexes $b_+$ numerator coefficients $N''_1, \dots, N''_{b_+}$ rather than $n$). Even when $b_+ = 2$, the reduced denominator $q$ of the rational term $p_1 / q$ need not be coprime to the numerator $p_2$ of $\zeta(m + 2)$.

#### Counterexample and Formalization
- **Lean counterexample** (`Papers.arxiv_2101_11396.theorem5_individual_gcd_counterexample` in `Papers/arxiv_2101_11396/GeneralizedBeukers.lean`): For $n = 2$, $m = 0$, and $a = (2, 2)$, Theorem 1 and Theorem 2 evaluate
  $$I_0(2, 2) = \zeta(2, 3) = \zeta(2) - 1 - \frac{1}{4} = -\frac{5}{4} + \frac{\pi^2}{6} = \frac{-5 + 4 \zeta(2)}{4}.$$
  Here $\gcd(-5, 4, 4) = 1$, whereas $\gcd(4, 4) = 4 \ne 1$. By irrationality of $\pi^2$ (`irrational_pi_sq`), the rational coefficients $-5/4$ and $1$ are unique, so no integers $p_1, p_2$ and $q > 0$ satisfy $\gcd(|p_1|, q) = \gcd(|p_2|, q) = 1$ and $I_0(2, 2) = (p_1 + p_2 \zeta(2)) / q$.
- **Amended formalization**: `Papers.arxiv_2101_11396.genBeukersIntegral_rational_zeta_representation` replaces individual coprimality with **joint** coprimality $\gcd(|p_0|, |p_1|, \dots, |p_{b_+ - 1}|, q) = 1$ over the $b_+$ numerator coefficients $(p_0, p_1, \dots, p_{b_+ - 1})$ and establishes both denominator divisibility bounds for $r = 1$ and $r > 1$.

---

### 3. Section 4, Lemma 5 (lines 723–730): Diagonal Contribution in $6 R_2(n) = J_3(n) + 4 \pi^2 B_n$

#### Source Statement (`arXiv:2101.11396v1`)
For $n \in \mathbb{Z}^+$, Lemma 5 states $J_3(n) = 6 R_2(n)$, where
$$J_3(n) = -\int_{(0,1)^2} \frac{\log^3(x y)\, P_n(x) P_n(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y, \qquad R_2(n) = \int_{(0,1)^4} \frac{x^n \bar{x}^n y^n \bar{y}^n s^n \bar{u}^n}{(1 - f s)^{n + 1}} \frac{\log\bigl(\frac{s \bar{u}}{u \bar{s}}\bigr)}{s - u}\,\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}s\,\mathrm{d}u.$$

#### Note
The iterated-integral derivation of Lemma 5 omits the Poincaré–Bertrand contact term arising when interchanging the singular kernel $(s - t)^{-1}(t - u)^{-1}$ on $(0, 1)^3$ (specifically, at line 792, the double integral of $(w_3 - w_2)^{-1}(w_2 - w_1)^{-1}$ over $(w_1, w_2, w_3) \in (0, 1)^3$ is conditionally convergent and acquires a $\pi^2$ diagonal contribution upon Fubini reordering). Evaluating the inner $z$-integral in $R_2(n)$ gives
$$\int_0^1 \frac{1}{1 - f z} \frac{\log\bigl(\frac{v(1 - z)}{z(1 - v)}\bigr)}{v - z}\,\mathrm{d}z = \frac{1}{1 - f v}\left(\frac{\pi^2}{2} + \frac{1}{2}\Bigl(\log\frac{v}{1 - v} + \log(1 - f)\Bigr)^2\right).$$
After the Möbius change of variables $w = \frac{1 - v}{1 - f v}$ (so that $\log\frac{v}{1 - v} + \log(1 - f) = -\log\frac{w}{1 - w}$), the constant $\pi^2 / 2$ term contributes $3 \pi^2 B_n$ to $6 R_2(n)$ while the $\frac{1}{2}\log^2\!\left(\frac{w}{1 - w}\right)$ term contributes $J_3(n) + \pi^2 B_n$, giving a total diagonal excess of $4 \pi^2 B_n$, where
$$B_n = \int_{(0,1)^3} \frac{x^n (1 - x)^n y^n (1 - y)^n s^n (1 - s)^n}{(1 - (1 - x y) s)^{n + 1}}\,\mathrm{d}x\,\mathrm{d}y\,\mathrm{d}s = -\int_{(0,1)^2} \frac{\log(x y)\, P_n(x) P_n(y)}{1 - x y}\,\mathrm{d}x\,\mathrm{d}y > 0$$
is Beukers' $\zeta(3)$ integral.

#### Counterexample and Formalization
- **Exact identity and strict inequality** (`Papers.arxiv_2101_11396.six_mul_auxIntegralR2_eq`, `Papers.arxiv_2101_11396.zetaFiveApproxIntegral_lt_six_mul_auxIntegralR2`, and `Papers.arxiv_2101_11396.zetaFiveApproxIntegral_ne_six_mul_auxIntegralR2` in `Papers/arxiv_2101_11396/ZetaFiveBounds.lean`): For every $n \in \mathbb{N}$ (in particular every $n \ge 1$),
  $$6 R_2(n) = J_3(n) + 4 \pi^2 B_n \quad \text{with } B_n > 0, \qquad \text{hence } J_3(n) < 6 R_2(n) \text{ and } J_3(n) \ne 6 R_2(n).$$
- **Unconditional main bounds preserved**: Section 4's main inequality $\frac{6}{(n + 1)^4} \le J_3(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$ (`Papers.arxiv_2101_11396.zetaFiveApproxIntegral_bounds`) holds unconditionally for all $n \ge 1$: the upper bound $J_3(n) \le 6 R_2(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$ follows immediately from $B_n > 0$, while the lower bound $\frac{6}{(n + 1)^4} \le J_3(n)$ is proved by a three-way case split:
  - for $n = 1$, direct evaluation $J_3(1) = 120(\zeta(5) - 1) > \frac{6}{2^4}$;
  - for $n = 2$, combining $\frac{12}{3^4} < 6 R_2(2)$ (`twelve_div_pow_four_lt_six_mul_auxIntegralR2`) with the direct bound $B_2 \le \frac{1}{648}$;
  - for $n \ge 3$, combining $\frac{12}{(n + 1)^4} < 6 R_2(n)$ (`twelve_div_pow_four_lt_six_mul_auxIntegralR2`) with the geometric decay bound $B_n \le \frac{1}{4} \cdot 27^{-(n - 1)}$ (`beukersZetaThreeIntegral_le_pow_mul_one`), which yields $4 \pi^2 B_n \le \frac{6}{(n + 1)^4}$.

## Source & Attribution

- **Title**: *Some Estimates of the Generalized Beukers Integral with Techniques of Partial Fraction Decomposition*
- **Author(s)**: Xiaowei Wang
- **Copyright**: Copyright © 2021 Xiaowei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11396v1 (`arXiv:2101.11396v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, lemma, proposition, theorem, and example in `arXiv:2101.11396v1` is formalized inside `namespace Papers.arxiv_2101_11396` under standard Lean axioms:

1. **Section 1 — Partial Fraction Decompositions** (`PartialFractions.lean`):
   - Homogeneous partial fraction decomposition (`hom_pfd_eq`, `exists_hom_pfd`) and vanishing of the residue sum for $n \ge 2$ (`sum_homPfdWeight_eq_zero`), alongside the $n = 1$ boundary value (`sum_homPfdWeight_one`).
   - Inhomogeneous partial fraction decomposition (`inhom_pfd_eq`), consistency with the homogeneous case when all multiplicities equal $1$ (`inhomPfdCoeff_ones_eq_homPfdWeight`), and vanishing of the leading residue sum whenever $\sum_i b_i \ge 2$ (`sum_inhomPfdCoeff_one_eq_zero`, `sum_inhomPfdCoeff_one_eq_zero_of_two_le`), repairing the sign factor $(-1)^{b_i - j}$ with a compiling counterexample (`paperInhomPfdCoeff_counterexample`).
   - Rational specialization at nonnegative integer poles and local/global denominator divisibility bounds (`inhomPfdCoeffRat_den_dvd_local`, `inhomPfdCoeffRat_den_dvd_global`).

2. **Section 2 — Two-Variable Generalized Beukers Integral** (`IntegralSeries.lean`):
   - Series expansion of the shifted unit-square integral $A(t, a, b)$ (`hasSum_genBeukersShiftedIntegral`) and explicit closed-form evaluation of $I_m(a, b)$ (`beukersIntegral2_comm`, `beukersIntegral2_of_lt`, `beukersIntegral2_diag`, `beukersIntegral2_eq`).

3. **Section 3 — General $n$-Variable Representation and Denominator Bounds** (`IntegralSeries.lean`, `GeneralizedBeukers.lean`):
   - Sorted multiset pole-multiplicity representation (`sortedPoleCount`, `sortedPoles`, `sortedMults`) and explicit evaluation of $I_m(a_1, \dots, a_n)$ for $n \ge 2$ in both the single-pole case $r = 1$ (`genBeukersIntegral_eq_of_one`) and the multi-pole case $r \ge 2$ (`genBeukersIntegral_eq_of_two_le`, `genBeukersIntegral_eq`).
   - All four $n = 3$ specializations (`genBeukersIntegral3_all_eq`, `genBeukersIntegral3_strictMono`, `genBeukersIntegral3_two_one`, `genBeukersIntegral3_one_two`) and the one-variable Hurwitz zeta integral specialization $I_m(a) = \zeta(m + 1, a + 1)$ (`beukersIntegral1_eq_hurwitzZeta`, `hurwitz_integral_Ioo_eq_integral_Ioi`, `hurwitz_integral_Ioo_eq_tsum`).
   - Sharp rational-zeta linear form representation with joint coprimality $\gcd(p_0, p_1, \dots, p_{b_+ - 1}, q) = 1$ and denominator divisibility estimates (`genBeukersIntegral_rational_zeta_representation`), together with a counterexample refuting the individual-coprimality condition $(p_i, q) = 1$ (`theorem5_individual_gcd_counterexample`).

4. **Section 4 — Estimates for the $\zeta(5)$ Rational Approximation Integral** (`GeneralizedBeukers.lean`, `ZetaFiveAnalytic.lean`, `DilogarithmKernels.lean`, `ZetaFiveBounds.lean`):
   - Integer-polynomial linear combination identity $-\int_{(0,1)^2} \frac{\log^3(xy) P(x) Q(y)}{1 - xy}\,\mathrm{d}x\,\mathrm{d}y = \alpha \zeta(5) + \beta$ (`integral_log_cube_poly_pair`).
   - Shifted Legendre polynomials $P_n(x)$ via Rodrigues' formula (`shiftedLegendreReal_eq_rodrigues`) and $n$-fold integration by parts (`integral_shiftedLegendreReal_div_linear`).
   - Sharp root-power logarithmic inequalities (`log_bounds_of_two_le`, `lower_log_bound_eq_iff`, `upper_log_bound_eq_iff`) and the canonical integral transform (`canonicalIntegral_transform`).
   - Upper and lower Beta-function estimates on $6 R_2(n)$ (`six_mul_auxIntegralR2_le`, `twelve_div_pow_four_lt_six_mul_auxIntegralR2`, `six_div_pow_four_le_six_mul_auxIntegralR2`), the exact Poincaré–Bertrand identity $6 R_2(n) = J_3(n) + 4 \pi^2 B_n$ (`six_mul_auxIntegralR2_eq`, refuting $J_3(n) = 6 R_2(n)$ in `zetaFiveApproxIntegral_ne_six_mul_auxIntegralR2`), and the unconditional two-sided bounds $\frac{6}{(n + 1)^4} \le J_3(n) \le \frac{6 \pi^2}{(n + 1/2)^2}$ for all $n \ge 1$ (`zetaFiveApproxIntegral_le`, `zetaFiveApproxIntegral_ge`, `zetaFiveApproxIntegral_bounds`).

## Module Map

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_11396.lean` | All | Root module re-exporting all six formalization modules |
| `Papers/arxiv_2101_11396/PartialFractions.lean` | Section 1 (Lemma 1, Lemma 2), Section 3 (Steps 1, 3) | `hom_pfd_eq`, `sum_homPfdWeight_eq_zero`, `inhom_pfd_eq`, `sum_inhomPfdCoeff_one_eq_zero`, `paperInhomPfdCoeff_counterexample`, `inhomPfdCoeffRat_den_dvd_local`, `inhomPfdCoeffRat_den_dvd_global` |
| `Papers/arxiv_2101_11396/IntegralSeries.lean` | Section 2 (Theorem 1), Section 3 (Theorem 2, Example 4 / eq. (3), Step 2) | `beukersIntegral2_eq`, `hasSum_genBeukersIntegral_iteratedDeriv`, `beukersIntegral1_eq_hurwitzZeta`, `genHarmonicRat_den_dvd`, `genHarmonicRat_sub_den_dvd` |
| `Papers/arxiv_2101_11396/GeneralizedBeukers.lean` | Section 3 (Theorem 2, Example 3, Theorem 5), Section 4 (lines 675–679) | `genBeukersIntegral_eq`, `genBeukersIntegral3_*`, `theorem5_individual_gcd_counterexample`, `genBeukersIntegral_rational_zeta_representation`, `integral_log_cube_poly_pair` |
| `Papers/arxiv_2101_11396/ZetaFiveAnalytic.lean` | Section 4 (Lemma 3, Lemma 4, lines 679–899) | `shiftedLegendreReal_eq_rodrigues`, `integral_shiftedLegendreReal_div_linear`, `log_bounds_of_two_le`, `canonicalIntegral_transform`, `six_mul_auxIntegralR2_le`, `twelve_div_pow_four_lt_six_mul_auxIntegralR2`, `beukersZetaThreeIntegral_le_pow_mul_one` |
| `Papers/arxiv_2101_11396/DilogarithmKernels.lean` | Section 4 (lines 801–809, dilogarithmic kernels) | `integral_log_ratio_div_sub`, `integral_log_ratio_sq_div_one_sub` |
| `Papers/arxiv_2101_11396/ZetaFiveBounds.lean` | Section 4 (Lemma 5, Theorem 6) | `beukersZetaThreeIntegral_eq_double_integral`, `six_mul_auxIntegralR2_eq`, `zetaFiveApproxIntegral_ne_six_mul_auxIntegralR2`, `zetaFiveApproxIntegral_bounds` |

See `## Formalization Notes` for detailed notes on three statement discrepancies in `arXiv:2101.11396v1` together with their compiling Lean counterexamples and amended theorems.
