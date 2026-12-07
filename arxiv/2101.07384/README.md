# On a Polynomial Congruence for Eulerian Polynomials (`arXiv:2101.07384v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ira M. Gessel's note *On a polynomial congruence for Eulerian polynomials*
(`arXiv:2101.07384v1`, January 18, 2021), establishing Yoshinaga's modulo-$(t - 1)^{n + 1}$
congruence for Eulerian polynomials via exponential generating functions.

## Formalization Notes

1. **Reduced vs. unreduced denominator in the concluding step (`Eulerian_congruence.tex`, line 77, following Equation (4), `arXiv:2101.07384v1`)**:
   - **Source text**: Having written
     $1 + t e^x + \cdots + t^{m - 1} e^{(m - 1) x} = 1 + t + \cdots + t^{m - 1} + x P(t, x)$
     with $P(t, x) \in \mathbb{Q}[t]\llbracket x \rrbracket$, line 77 states: *"It follows that the
     denominator of the coefficient of $x^n / n!$ in (4) is a constant times a power of
     $1 + t + \cdots + t^{m - 1}$ and is thus not divisible by $t - 1$."*
   - **Mathematical note**: Earlier in lines 57–62 (around Equation (3)), *"the denominator"* of
     a rational function in $K(t)$ refers to its reduced denominator in lowest terms
     (`RatFunc.denom`), since the unreduced denominator $(1 - t^m)^{n + 1}$ is divisible by $t - 1$.
     Expanding $(1 + t + \cdots + t^{m - 1} + x P(t, x))^{-1}$ produces an *unreduced* denominator
     equal to $(1 + t + \cdots + t^{m - 1})^{n + 1}$, so after cancelling common factors with the
     numerator, the reduced denominator always *divides* $(1 + t + \cdots + t^{m - 1})^{n + 1}$.
     When $m$ is prime over $\mathbb{Q}$, $\sum_{i = 0}^{m - 1} t^i = \Phi_m(t)$ is irreducible and
     every reduced denominator is indeed a power of $1 + t + \cdots + t^{m - 1}$. When $m$ is
     composite, however, proper polynomial factors of $1 + t + \cdots + t^{m - 1}$ can survive: for
     $m = 4$, $j = 2$, $n = 1$ over $\mathbb{Q}$, Equation (4) simplifies to
     $(1 - t^2 e^{2 x}) / (1 - t^4 e^{4 x}) = (1 + t^2 e^{2 x})^{-1}$, whose $x^1 / 1!$ coefficient
     is $-2 t^2 / (1 + t^2)^2$ with reduced denominator $(1 + t^2)^2$ of degree $4$, which is not a
     constant multiple of $(1 + t + t^2 + t^3)^k$ (degree $3 k$) for any $k \in \mathbb{N}$.
   - **Impact on main results**: None. Because the reduced denominator divides
     $(1 + t + \cdots + t^{m - 1})^{n + 1}$ and $\sum_{i = 0}^{m - 1} 1^i = m \neq 0$, the paper's
     conclusion that $t - 1$ does not divide the reduced denominator — and hence Yoshinaga's
     congruence (1) — holds without change for every integer $m \ge 1$ and $n \ge 0$.
   - **Lean declarations**:
     - Counterexample at $(m, j, n) = (4, 2, 1)$ over $\mathbb{Q}$:
       `Papers.arxiv_2101_07384.denom_factorial_mul_coeff_one_expDiffQuotient_four_two` and
       `Papers.arxiv_2101_07384.not_exists_denom_coeff_one_expDiffQuotient_four_two_eq_C_mul_geomSum_pow`
       (`Papers/arxiv-2101.07384/ExponentialQuotient.lean`).
     - Repaired general divisibility and non-divisibility by $X - 1$ for all $m \ge 1$:
       `Papers.arxiv_2101_07384.denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow` and
       `Papers.arxiv_2101_07384.not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient`
       (`Papers/arxiv-2101.07384/ExponentialQuotient.lean`).
     - Exact power characterization for prime $m$ over $\mathbb{Q}$:
       `Papers.arxiv_2101_07384.exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow`
       (`Papers/arxiv-2101.07384/ExponentialQuotient.lean`).

## Source & Attribution

- **Title**: *On a polynomial congruence for Eulerian polynomials*
- **Author**: Ira M. Gessel (Department of Mathematics, Brandeis University)
- **Copyright**: Copyright © 2021 Ira M. Gessel (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2101.07384 (`arXiv:2101.07384v1`, dated January 18, 2021;
  compiled source `Eulerian_congruence.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files `Papers/arxiv-2101.07384.lean` and
  `Papers/arxiv-2101.07384/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint by translating and formalizing its mathematical
  definitions, identities, and proofs in Lean 4. No endorsement by or affiliation with the
  original author or copyright holder is implied.

## Module Overview & Source Correspondence

| Source item (`Eulerian_congruence.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Eulerian polynomials $A_n(t)$ and exponential generating function `(2)` (lines 49–53) | `Papers/arxiv-2101.07384/EulerianGenerating.lean` | `Papers.arxiv_2101_07384.eulerianPoly`, `Papers.arxiv_2101_07384.eulerianPoly_eq_sum_weakExcedanceCount`, `Papers.arxiv_2101_07384.one_sub_X_pow_mul_mk_pow_eq_eulerianPoly`, `Papers.arxiv_2101_07384.eulerianGeneratingSeries_eq_inv`, `Papers.arxiv_2101_07384.factorial_mul_coeff_inv_one_sub_X_mul_exp`, `Papers.arxiv_2101_07384.mk_div_one_sub_X_pow_eq_inv_iff` |
| Exponential geometric quotients `(4)` and denominator analysis (lines 65–77) | `Papers/arxiv-2101.07384/ExponentialQuotient.lean` | `Papers.arxiv_2101_07384.expGeomSeries`, `Papers.arxiv_2101_07384.expDiffQuotient`, `Papers.arxiv_2101_07384.expDiffQuotient_eq_expGeomSeries_mul_inv`, `Papers.arxiv_2101_07384.C_mul_inv_sub_inv_eq_sub_expGeomSeries_mul_inv`, `Papers.arxiv_2101_07384.C_mul_inv_sub_inv_eq_sum_expDiffQuotient`, `Papers.arxiv_2101_07384.expGeomSeries_eq_C_add_X_mul`, `Papers.arxiv_2101_07384.denom_factorial_mul_coeff_expDiffQuotient_dvd_geomSum_pow`, `Papers.arxiv_2101_07384.not_X_sub_one_dvd_denom_factorial_mul_coeff_expDiffQuotient`, `Papers.arxiv_2101_07384.exists_denom_factorial_mul_coeff_expDiffQuotient_eq_geomSum_pow` |
| Rational difference `(3)` (lines 57–68) and Yoshinaga's congruence `(1)` (lines 44–48) | `Papers/arxiv-2101.07384/Congruence.lean` | `Papers.arxiv_2101_07384.eulerianRationalDiff`, `Papers.arxiv_2101_07384.X_sub_one_pow_dvd_eulerianPoly_comp_sub_iff_not_dvd_denom`, `Papers.arxiv_2101_07384.not_X_sub_one_dvd_denom_eulerianRationalDiff`, `Papers.arxiv_2101_07384.X_sub_one_pow_dvd_eulerianPoly_comp_sub_div`, `Papers.arxiv_2101_07384.X_sub_one_pow_dvd_eulerianPoly_comp_X_pow_sub`, `Papers.arxiv_2101_07384.eulerianPoly_comp_X_pow_smodEq`, `Papers.arxiv_2101_07384.X_sub_one_pow_dvd_mul_eulerianPoly_comp_X_pow_sub`, `Papers.arxiv_2101_07384.eulerianPoly_comp_X_pow_smodEq_of_isUnit`, `Papers.arxiv_2101_07384.not_X_sub_one_pow_five_dvd_eulerianPoly_three_comp_X_sq_sub` |
| Top-level paper umbrella | `Papers/arxiv-2101.07384.lean` | Re-exports all modules above |
