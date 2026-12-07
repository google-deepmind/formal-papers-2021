# On a Generalized Birnbaum–Saunders Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Beenu Thomas and Chacko V. M.**, *On a generalized Birnbaum Saunders Distribution* (`arXiv:2109.00880v1`).

## Formalization Notes

The items below record mathematical statement discrepancies and formula typographical slips encountered while formalizing `main.tex` (`arXiv:2109.00880v1`), together with their Lean counterexamples (instantiated on genuine carriers satisfying all standing parameter assumptions $\alpha, \alpha_i > 0$, $\beta, \beta_i > 0$, $0 < \nu, \nu_i < 1$, $-1 < \rho < 1$, and $t, t_i > 0$) and amended theorems in `namespace Papers.arxiv_2109_00880`.

---

### 1. Section 3.2, Theorem 1 (`main.tex`, lines 203–205) — Reciprocal Exponent Parameter $\nu$ vs. $\nu^{-1}$

- **Source statement (`arXiv:2109.00880v1`, line 204)**: States that if $T$ has a $\nu$-Birnbaum–Saunders distribution with parameters $\alpha$, $\beta$, and $\nu$, then $T^{-1}$ has a $\nu$-Birnbaum–Saunders distribution with parameters $\alpha$, $\beta^{-1}$, and $\nu^{-1}$.
- **Mathematical note**: Under $T = \beta (\alpha Z / 2 + \sqrt{(\alpha Z / 2)^2 + 1})^{1/\nu}$ with $Z \sim \mathcal{N}(0, 1)$, taking the reciprocal gives $T^{-1} = \beta^{-1} (\alpha (-Z) / 2 + \sqrt{(\alpha (-Z) / 2)^2 + 1})^{1/\nu}$, which has parameters $(\alpha, \beta^{-1}, \nu)$ with the exponent parameter $\nu$ unchanged (and for $0 < \nu < 1$, $\nu^{-1} > 1$ lies outside the stated interval $(0, 1)$). The Jacobian calculation in the proof (`main.tex`, lines 212–214) likewise yields the density with exponent $\nu$, matching Theorem 3 (`main.tex`, lines 325–328).
- **Counterexample & amended theorem** (`Papers/arxiv_2109_00880/Univariate.lean`):
  - Counterexample: `map_inv_nuBSMeasure_ne_inv_nu` proves `(nuBSMeasure 1 1 (1 / 2)).map Inv.inv ≠ nuBSMeasure 1 1⁻¹ (1 / 2)⁻¹`.
  - Amended statements: `map_inv_nuBSMeasure`, `HasLaw.inv_nuBSMeasure`, and `nuBSPDFReal_inv_mul_jac`.

---

### 2. Section 4, Theorem 3, Parts (2) and (3) (`main.tex`, lines 322–329) — Single-Coordinate Reciprocal Correlation Sign $-\rho$ vs. $+\rho$

- **Source statement (`arXiv:2109.00880v1`, lines 326–328)**: For $(T_1, T_2) \sim \nu\text{-BS}(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho)$, Part (2) states $(T_1^{-1}, T_2) \sim \nu\text{-BS}(\alpha_1, \beta_1^{-1}, \nu_1, \alpha_2, \beta_2, \nu_2, \rho)$ and Part (3) states $(T_1, T_2^{-1}) \sim \nu\text{-BS}(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2^{-1}, \nu_2, \rho)$ with unchanged correlation $+\rho$.
- **Mathematical note**: Since $\xi_{\nu_i}((T_i^{-1}) / \beta_i^{-1}) = -\xi_{\nu_i}(T_i / \beta_i)$, inverting both coordinates (Part 1) negates both standard normal components $(Z_1, Z_2) \mapsto (-Z_1, -Z_2)$ and preserves correlation $+\rho$, whereas inverting only one coordinate maps $(Z_1, Z_2)$ to $(-Z_1, Z_2)$ or $(Z_1, -Z_2)$, negating the correlation to $-\rho$. Preserving $+\rho$ under single-coordinate inversion holds if and only if $\rho = 0$.
- **Counterexamples & amended theorems** (`Papers/arxiv_2109_00880/Bivariate.lean`):
  - Counterexamples: `map_inv_fst_bivNuBSMeasure_ne_same_corr` and `map_inv_snd_bivNuBSMeasure_ne_same_corr` at $(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho) = (1, 1, 1/2, 1, 1, 1/2, 1/2)$, together with the exact $\rho = 0$ equivalences `map_inv_fst_bivNuBSMeasure_eq_same_corr_iff` and `map_inv_snd_bivNuBSMeasure_eq_same_corr_iff`.
  - Amended statements: `map_inv_fst_bivNuBSMeasure`, `HasLaw.inv_fst_bivNuBSMeasure`, `map_inv_snd_bivNuBSMeasure`, and `HasLaw.inv_snd_bivNuBSMeasure` (and in general dimension $m$, `map_subsetInv_mvNuBSMeasure` in `Papers/arxiv_2109_00880/Multivariate.lean`).

---

### 3. Section 3.3.1 (`main.tex`, line 247) — Partial Derivative of Log-Likelihood with Respect to $\beta$

- **Source statement (`arXiv:2109.00880v1`, line 247)**: Writes the $\beta$-score implication
  $$\frac{\partial \log L}{\partial \beta} = 0 \implies \frac{n}{\beta} + \frac{\nu}{\alpha^2}\sum_{i=1}^n \left[\frac{\beta^{2\nu-1}}{t_i^{2\nu}} - \frac{t_i^{2\nu}}{\beta^{2\nu+1}}\right] + (\nu + 1)\sum_{i=1}^n \frac{\frac{\beta^\nu}{t_i^{\nu+1}} - \frac{t_i^{\nu-1}}{\beta^\nu}}{(t_i/\beta)^{\nu-1} + (\beta/t_i)^{\nu+1}} = 0.$$
- **Mathematical note**: Differentiating $\log L$ (`main.tex`, lines 233–234) with respect to $\beta > 0$ yields $-n/\beta$ from $-n \log \beta$, $-(\nu/\alpha^2)\sum_{i=1}^n [\beta^{2\nu-1}/t_i^{2\nu} - t_i^{2\nu}/\beta^{2\nu+1}]$ from the quadratic exponent sum, and $\sum_{i=1}^n \frac{(\nu + 1)\beta^\nu / t_i^{\nu+1} - (\nu - 1)t_i^{\nu-1}/\beta^\nu}{(t_i/\beta)^{\nu-1} + (\beta/t_i)^{\nu+1}}$ from the Jacobian logarithm sum (since $\frac{\partial}{\partial \beta}(t_i/\beta)^{\nu-1} = -(\nu - 1)t_i^{\nu-1}/\beta^\nu$ carries factor $\nu - 1$ rather than $\nu + 1$). Even after multiplying by $-1$, the relative signs and the $(\nu - 1)$ coefficient differ from the displayed expression; for $n = 1$, $t_1 = 1$, $\alpha = 1$, $\beta = 1$, $\nu = 1/2$, $\beta = 1$ is a stationary point ($\partial \log L / \partial \beta = 0$) while the displayed left-hand side evaluates to $1 \ne 0$.
- **Counterexample & amended theorem** (`Papers/arxiv_2109_00880/Univariate.lean`):
  - Counterexample: `beta_score_paper_line247_false`.
  - Amended statement: `hasDerivAt_nuBSLogLikelihood_beta`.

---

### 4. Section 3.1 (`main.tex`, lines 197–198) — Sign of $(T/\beta)^{-2\nu}$ in $X^2$ and $4X^2 + 2$

- **Source formula (`arXiv:2109.00880v1`, lines 197–198)**: For $X = \frac{1}{2}[(T/\beta)^\nu - (T/\beta)^{-\nu}]$, writes $X^2 = \frac{1}{4}[(T/\beta)^{2\nu} - (T/\beta)^{-2\nu} - 2]$ and $4X^2 + 2 = (T/\beta)^{2\nu} - (T/\beta)^{-2\nu}$, before writing $= (\beta/T)^{2\nu}[1 + (T/\beta)^{4\nu}]$ and $(T/\beta)^{4\nu} - (4X^2 + 2)(T/\beta)^{2\nu} + 1 = 0$ on lines 198–199.
- **Mathematical note**: Expanding $((T/\beta)^\nu - (T/\beta)^{-\nu})^2$ gives a plus sign $+(T/\beta)^{-2\nu}$, which agrees with the factored right-hand side $(\beta/T)^{2\nu}[1 + (T/\beta)^{4\nu}]$ and the resulting quadratic equation on line 199.
- **Counterexample & amended theorems** (`Papers/arxiv_2109_00880/Univariate.lean`):
  - Counterexample: `nuBSMomentTransform_sq_paper_minus_false` at $(\beta, \nu, t) = (1, 1/2, 1)$.
  - Amended statements: `nuBSMomentTransform_sq`, `four_mul_nuBSMomentTransform_sq_add_two`, `four_mul_nuBSMomentTransform_sq_add_two_eq_mul`, and `nuBSMomentTransform_quadratic_eq_zero`.

---

### 5. Display & Grouping Typographical Notes (`main.tex`, Equations in Sections 2.2, 3, 4, and 4.0.1)

The following typographical slips in displayed equations are corrected in adjacent displays of `arXiv:2109.00880v1` itself; for completeness each is accompanied by a Lean discrepancy check and amended identity:

1. **Section 2.2 classical BVBS joint PDF cross-term (`main.tex`, line 146)**: Repeats $(\sqrt{t_1/\beta_1} - \sqrt{\beta_1/t_1})$ twice in the exponent cross-term instead of $(\sqrt{t_1/\beta_1} - \sqrt{\beta_1/t_1})(\sqrt{t_2/\beta_2} - \sqrt{\beta_2/t_2})$ (cf. lines 136, 163, 294). Amended in `bvbsPDFReal_of_pos`; discrepancy witness in `bvbsPDFReal_ne_repeated_first_coord_cross_term` (`Bivariate.lean`).
2. **Section 3, Equation (5) univariate PDF exponent brace (`main.tex`, lines 189–190)**: Places the Jacobian factor $[(t/\beta)^{\nu-1} + (t/\beta)^{-(\nu+1)}]$ inside the `e^{...}` superscript brace rather than multiplying the exponential on the baseline (cf. lines 212, 228, 317). Amended in `nuBSPDFReal_eq_rpow_neg` and `nuBSMeasure_eq_withDensity`; discrepancy witness in `eq2_literal_ne_deriv_cdf` (`Univariate.lean`).
3. **Section 4 intermediate Jacobian step (`main.tex`, lines 289–290)**: Writes a minus sign in $\frac{\nu_2}{\alpha_2\beta_2}[(t_2/\beta_2)^{\nu_2-1} - (\beta_2/t_2)^{\nu_2+1}]$ before restoring the plus sign in the joint density formula on line 294. Amended in `hasDerivAt_nuBSTransform` and `bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv`; discrepancy witness in `deriv_nuBSTransform_ne_minus_rpow` (`Bivariate.lean`).
4. **Section 4.0.1 bivariate likelihood cross-term exponents (`main.tex`, lines 340–341)**: Omits the $\nu_1$ and $\nu_2$ superscripts on $(\beta_1/t_{1i})$ and $(\beta_2/t_{2i})$ in the likelihood cross-term before restoring them in the log-likelihood on lines 350–351. Amended in `bivNuBSLikelihood_eq_of_pos`; discrepancy witness in `bivNuBSLikelihood_ne_unexponentiated_cross_term` (`Bivariate.lean`).
5. **Section 4.0.1 bivariate log-likelihood denominator brace (`main.tex`, line 349)**: Places $((t_{2i}/\beta_2)^{\nu_2} - (\beta_2/t_{2i})^{\nu_2})^2$ inside the denominator brace `\frac{1}{\alpha_2^2 (...)}` rather than multiplying $1/\alpha_2^2$ on the baseline (cf. line 339). Amended in `bivNuBSLogLikelihood` and `log_bivNuBSLikelihood_eq`; discrepancy witness in `log_bivNuBSLikelihood_ne_denom_sq_typo` (`Bivariate.lean`).

## Source & Attribution

- **Title**: *On a generalized Birnbaum Saunders Distribution*
- **Author(s)**: Beenu Thomas, Chacko V M
- **Copyright**: Copyright © 2021 Beenu Thomas, Chacko V M (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00880v1 (`arXiv:2109.00880`, version `arXiv:2109.00880v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, probability measures, cumulative distribution functions, Lebesgue probability density functions, unimodality properties, moment transformations, marginal distributions, reciprocal invariance theorems, and sample likelihood and score equations across Sections 2, 3, 4, and 5 of `arXiv:2109.00880v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external pillars and zero conditional hypotheses.

The empirical fit of 101 aluminum fatigue-lifetime observations and numerical Kolmogorov–Smirnov summary in Section 5.1 (Tables 1–2, `main.tex` lines 379–419), together with the introductory literature overview in Section 1 and concluding prose remarks in Section 5.2, contain no formal mathematical theorems and are outside the formalization scope. Statement and formula discrepancies in `arXiv:2109.00880v1` (along with compiling Lean counterexamples and amended theorems) are documented in `## Formalization Notes`.

## Module Overview

| Source Section (`main.tex`, `arXiv:2109.00880v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (lines 110–126) & Section 3 (lines 171–256) | `Papers/arxiv_2109_00880/Univariate.lean` | Univariate $\nu$-BS diffeomorphisms (`xiNu`, `nuBSTransform`, `nuBSInvTransform`), Borel probability law (`nuBSMeasure`), CDF (`cdf_nuBSMeasure_of_pos`, Equation (4)), Lebesgue PDF (`nuBSPDFReal`, `nuBSMeasure_eq_withDensity`, Equation (5)), classical $\nu = 1/2$ BS law (`bsMeasure`, `bsPDFReal`), strict unimodality on $(0, \infty)$ for $0 < \nu \le 1$ (`unimodal_nuBSPDFReal`, `existsUnique_mode_nuBSPDFReal`), moment transformation and finite real-order moments (`nuBSMomentTransform`, `nuBSMomentTransform_quadratic_eq_zero`, `integrable_rpow_nuBSMeasure`, `integral_rpow_two_mul_nuBSMeasure`), reciprocal invariance (`map_inv_nuBSMeasure`, `HasLaw.inv_nuBSMeasure`, Theorem 1), and sample likelihood, log-likelihood, partial derivatives, and global $\alpha$-maximizer (`nuBSLikelihood`, `nuBSLogLikelihood`, `nuBSMLEAlpha`, `nuBSLogLikelihood_lt_at_nuBSMLEAlpha`) |
| Section 2.2 (lines 128–148) & Section 4 (lines 257–353) | `Papers/arxiv_2109_00880/Bivariate.lean` | Standard bivariate normal law with correlation $\rho \in (-1, 1)$ (`bivCorrMatrix`, `bivStdNormalMeasure`, `bivStdNormalPDFReal`), bivariate $\nu$-BS law (`bivNuBSMeasure`), joint CDF (`multivariateCdf_bivNuBSMeasure_of_pos`), joint PDF via 2D Jacobian determinant (`bivNuBSPDFReal`, `bivNuBSMeasure_eq_withDensity`), classical $\nu_1 = \nu_2 = 1/2$ BVBS law (`bvbsMeasure`, `bvbsPDFReal`), univariate marginals and marginal density integrals (`map_fst_bivNuBSMeasure`, `map_snd_bivNuBSMeasure`, `setIntegral_Ioi_snd_bivNuBSPDFReal`, Theorem 2), simultaneous and single-coordinate reciprocal transformations (`map_inv_both_bivNuBSMeasure`, `map_inv_fst_bivNuBSMeasure`, `map_inv_snd_bivNuBSMeasure`, Theorem 3), and bivariate sample likelihood and log-likelihood (`bivNuBSLikelihood`, `bivNuBSLogLikelihood`, `log_bivNuBSLikelihood_eq`) |
| Section 2.3 (lines 149–170) & Section 5 (lines 354–369) | `Papers/arxiv_2109_00880/Multivariate.lean` | Positive-definite correlation matrices (`IsCorrelationMatrix`, `IsCorrelationMatrix.abs_lt_one`), coordinatewise $\nu$-BS diffeomorphisms and Fréchet Jacobians on `EuclideanSpace ℝ (Fin m)` (`mvNuBSTransformVec`, `mvNuBSInvTransformVec`, `det_fderiv_mvNuBSTransformVec`), $m$-variate $\nu$-BS and $p$-variate BS probability measures (`mvGenNuBSMeasure`, `mvNuBSMeasure`, `mvBSMeasure`, Definition 1), joint CDFs (`multivariateCdf_mvNuBSMeasure_of_pos`, `multivariateCdf_mvBSMeasure_of_pos`), joint Lebesgue PDFs (`mvNuBSMeasure_eq_withDensity`, `mvBSMeasure_eq_withDensity`, `mvBSPDFReal_of_pos_sqrt`), coordinate and subvector marginals (`map_eval_mvNuBSMeasure`, `map_comp_mvGenNuBSMeasure`), subset-reciprocal and full-reciprocal symmetries (`map_subsetInv_mvNuBSMeasure`, `map_allInv_mvNuBSMeasure`), dimension-one compatibility (`map_fin_one_mvNuBSMeasure`), and a non-diagonal $3 \times 3$ equicorrelation witness (`exampleCorrMatrix3_mvNuBS_witness`) |
| Sections 2–5 umbrella & $m = 2$ compatibility | `Papers/arxiv_2109_00880/Umbrella.lean` | Re-exports all three modules and proves `bivNuBSMeasure_eq_mvNuBSMeasure` identifying the equishape bivariate $\nu$-BS law with the $m = 2$ case of `mvNuBSMeasure` |
