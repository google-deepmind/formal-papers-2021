# The Singular Evolutoids Set and the Extended Evolutoids Front

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front* (`arXiv:2107.08605v2`).

## Source & Attribution

- **Title**: *The Singular Evolutoids Set and the Extended Evolutoids Front*
- **Author(s)**: Michał Zwierzyński (listed in arXiv metadata as M. Zwierzyński)
- **Copyright**: Copyright © 2021 Michał Zwierzyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08605 (`arXiv:2107.08605v2`); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in the compiled LaTeX source (`Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`) is formalized and proved inside `namespace Papers.arxiv_2107_08605` using **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms or external postulates are used.

Where a literal statement or displayed formula in `arXiv:2107.08605v2` contains a mathematical error (Proposition 2.2(i) and Theorem 3.2(i) at infinite-order flat undulations, the denominator typo in eq. (3.2), the sign and extraneous factor in Lemma 4.4 eqs. (4.7)–(4.8), and the resulting sign in Corollary 4.7), we prove the sharp repaired result and also commit a formal counterexample to the literal printed statement in `AsymptoteCounterexample.lean` or `ErrataCounterexamples.lean`; see [Formalization Notes](#formalization-notes) for full details. Illustrative figures (`Figures 1–9`, e.g., plots of rosettes, pentagram, bean curve, and extended front cross-sections) are visual illustrations rather than formal theorems and are not reproduced as graphics.

## Module Map

| Module | Contents |
|---|---|
| `Papers.arxiv_2107_08605.Defs` | Shared definitions on canonical `EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`, `PaperLib.Geometry.Euclidean.PlanarCurve`, `PaperLib.Geometry.WaveFront.Defs`, and `PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic` carriers. |
| `Papers.arxiv_2107_08605.Evolutoids` | Section 2: Definition 2.1, Proposition 2.2(i)–(iv), Proposition 2.3 (oriented area of evolutoids of hedgehogs via Fourier/Parseval), and Corollary 2.4 (oriented area inequality and circle characterization for $1$-hedgehogs). |
| `Papers.arxiv_2107_08605.SingularEvolutoidsSet` | Section 3: Definition 3.1, parameterization eq. (3.1), Theorem 3.2(i)–(iv), and repaired cusp parameterization eq. (3.2). |
| `Papers.arxiv_2107_08605.ExtendedFront` | Section 4: Definition 4.1, Proposition 4.2, wave-front and non-degenerate singular locus analysis of the extended evolutoids front, Lemma 4.3 (geodesic curvature), repaired Lemma 4.4 (singular curvature), and Lemma 4.5 (Gaussian curvature). |
| `Papers.arxiv_2107_08605.WhitneyDensity` | Proposition 2.2(v) and Theorem 3.2(v): density of curves with generic $\alpha$-evolutoids and generic singular evolutoids sets in `ContMDiffMap` on `AddCircle (2 * Real.pi)` in both strong and weak Whitney $C^\infty$ topologies. |
| `Papers.arxiv_2107_08605.GaussBonnetIdentity` | Theorem 4.6 (Gauss–Bonnet identity $\int_M K\,\mathrm{d}A = -2 \int_\Sigma \kappa_s\,\mathrm{d}\tau$ for a generic $k$-hedgehog, including boundary-crossing angle computations) and repaired Corollary 4.7 (periodic integral identity). |
| `Papers.arxiv_2107_08605.ErrataCounterexamples` | Explicit non-circular generic $1$-hedgehog witness (`witnessOvalSupport`) instantiating the main theorems jointly, plus formal counterexamples to errata 2–5 in `arXiv:2107.08605v2`. |
| `Papers.arxiv_2107_08605.AsymptoteCounterexample` | Formal flat-undulation counterexample to literal Proposition 2.2(i) (erratum 1 in `arXiv:2107.08605v2`). |

## Theorem Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2107_08605.*`) |
|---|---|
| Definition 2.1 | `evolutoidLine`, `evolutoid`, `evolutoid_pi_div_two_eq_planarEvolute`, `evolutoid_mem_evolutoidLine` |
| Proposition 2.2(i) (repaired) | `isAsymptoteAt_evolutoidLine_of_finiteOrderCurvatureZero` |
| Proposition 2.2(ii) | `deriv_evolutoid_eq_zero_iff` |
| Proposition 2.2(iii) | `isCuspAt_evolutoid_iff` |
| Proposition 2.2(iv) | `not_isInflectionOrUndulationAt_evolutoid` |
| Proposition 2.2(v) | `dense_hasGenericAlphaEvolutoid`, `dense_hasGenericAlphaEvolutoid_weak` |
| Proposition 2.3 | `orientedArea_hedgehogEvolutoid` |
| Corollary 2.4 | `orientedArea_evolutoid_oneHedgehog_le`, `orientedArea_evolutoid_oneHedgehog_eq_iff_circle` |
| Definition 3.1 & Eq. (3.1) | `singularEvolutoidsSet`, `sesParam`, `evolutoid_arccot_eq_sesParam`, `singularEvolutoidsSet_eq_range_sesParam` |
| Theorem 3.2(i) (repaired) | `contDiffAt_sesParam_of_curvature_ne_zero`, `exists_smooth_ses_extension_at_finiteOrderCurvatureZero`, `exists_smooth_ses_extension_at` |
| Theorem 3.2(ii) | `sesParam_singular_iff`, `sesParam_isCuspAt_iff` |
| Theorem 3.2(iii) & Eq. (3.2) (repaired) | `cuspModelSES`, `sesParamRational_cuspModel`, `isCuspAt_cuspModelSES`, `isCuspAt_ses_of_isCuspAt` |
| Theorem 3.2(iv) | `sesParam_isInflectionOrUndulationAt_iff`, `sesParam_isNonDegenerateInflectionAt_iff` |
| Theorem 3.2(v) | `dense_hasGenericSES`, `dense_hasGenericSES_weak`, `dense_hasGenericAlphaEvolutoid_and_hasGenericSES` |
| Definition 4.1 | `extProj`, `eefCurveFront`, `eefFrontSet`, `eefMap`, `eefNormal` |
| Proposition 4.2 | `extProj_singularSet_eefCurveFront_eq_singularEvolutoidsSet`, `extProj_singularSet_eefMap_eq_hedgehog` |
| Lemma 4.3 (eqs. (4.5)–(4.6)) | `frontGeodesicCurvature_sliceCurve`, `frontGeodesicCurvature_mul_speed_sliceCurve` |
| Lemma 4.4 (repaired eqs. (4.7)–(4.8)) | `frontSingularCurvature_eefSingCurve`, `frontSingularCurvature_eefSingCurve_sign_form`, `frontSingularCurvature_mul_speed_eefSingCurve` |
| Lemma 4.5 (eq. (4.9)) | `gaussCurvature_eefMap`, `gaussCurvature_mul_abs_signedAreaDensity_eefMap` |
| Theorem 4.6 (eq. (4.10)) | `integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature`, `integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature_of_generic` |
| Corollary 4.7 (repaired) | `integral_eef_hedgehog_equation`, `integral_eef_hedgehog_equation_of_generic` |

## Formalization Notes

This document records mathematical inaccuracies identified in the compiled LaTeX source (`Z_SES_and_EEF_2021.tex`) of Michał Zwierzyński, *The Singular Evolutoids Set and the Extended Evolutoids Front* (`arXiv:2107.08605v2`). For each item below, a formal counterexample to the literal printed claim is proved in `Papers/arxiv_2107_08605/AsymptoteCounterexample.lean` or `Papers/arxiv_2107_08605/ErrataCounterexamples.lean` alongside the sharp repaired theorem in the corresponding paper module.

---

### 1. Proposition 2.2(i) — Asymptote property across infinite-order flat undulations

- **Compiled location**: Section 2, Proposition 2.2(i) (``, lines 180–183 of `Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`).
- **Issue**: Proposition 2.2(i) states that for $\alpha \in (0, \pi)$ and any smooth regular curve $C$ with arc-length parameterization $f_C$ that is not locally a straight line, if $f_C(s_0)$ is an inflection or undulation point then the rotated line $\ell_{\alpha, s_0}$ is an asymptote of the $\alpha$-evolutoid $\mathcal{E}_\alpha(C)$. As with Theorem 3.2(i), this requires the curvature $\kappa_C$ to vanish to **finite order** at $s_0$. Without a finite-order vanishing hypothesis, a smooth unit-speed curve can have an infinite-order flat undulation where $\kappa_C(0) = 0$, $\kappa_C(s) > 0$ for all $s \neq 0$ (so $C$ is nowhere locally a straight line), yet the signed distance from $\gamma_\alpha(s)$ to $\ell_{\alpha, 0}$ diverges to $+\infty$ along a sequence $s_k \to 0^+$ where $\kappa_C(s_k)$ dips exponentially faster than the tangent angle $\theta(s_k) = \int_0^{s_k} \kappa_C(u)\,\mathrm{d}u$.
- **Counterexample**: `Papers.arxiv_2107_08605.errata_prop_2_2_i_flat_undulation_not_asymptote` in `AsymptoteCounterexample.lean` constructs the explicit smooth unit-speed curve `flatAsymptoteCurve` with curvature $\kappa(s) = \exp(-1/s^2)\sin^2(1/s) + \exp(-1/s^4)$ for $s \neq 0$ and $\kappa(0) = 0$, verifies `ContDiff ℝ ∞ flatAsymptoteCurve`, `∀ s, IsUnitSpeedAt flatAsymptoteCurve s`, `IsUndulationAt flatAsymptoteCurve 0`, and nowhere-local-linearity (`not_locally_linear_flatAsymptoteCurve`), and proves that for every $\alpha \in (0, \pi)$, `¬ IsAsymptoteAt (evolutoidLine α flatAsymptoteCurve 0) (evolutoid α flatAsymptoteCurve) 0` (the distance from `evolutoid α flatAsymptoteCurve` to `evolutoidLine α flatAsymptoteCurve 0` diverges along $s_k = ((k + 2)\pi)^{-1} \to 0^+$).
- **Repaired statement**: `isAsymptoteAt_evolutoidLine_of_finiteOrderCurvatureZero` in `Evolutoids.lean` establishes that $\ell_{\alpha, s_0}$ is an asymptote of `evolutoid α f` at every point $s_0$ where curvature vanishes to finite order (`HasFiniteOrderCurvatureZeroAt`).

---

### 2. Theorem 3.2(i) — Smoothness across infinite-order flat undulations

- **Compiled location**: Section 3, Theorem 3.2(i) (``, lines 342–345 and proof lines 354–355 of `Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`).
- **Issue**: Theorem 3.2(i) states that for any smooth curve $C$ with at most cusp singularities that is not locally a straight line, the singular evolutoids set $\mathrm{SES}(C)$ admits a smooth parameterization (and the proof invokes a Taylor expansion of $f_C$ across inflection and undulation points). That Taylor-expansion argument requires the curvature $\kappa_C$ to vanish only to **finite order** at each zero-curvature point. Without a finite-order vanishing hypothesis, a smooth unit-speed curve can have an infinite-order flat undulation where $\kappa_C(0) = 0$, $\kappa_C(s) > 0$ for all $s \neq 0$ (so $C$ is nowhere locally a straight line), yet $\kappa_C'(s)$ vanishes along a sequence $t_k \to 0$ where $\gamma_{\mathrm{SES}(C)}(t_k) = f_C(t_k) + \kappa_C(t_k)^{-1}\,\mathbbm{n}_C(t_k)$ diverges to infinity.
- **Counterexample**: `Papers.arxiv_2107_08605.errata_thm_3_2_i_flat_undulation_unbounded` in `ErrataCounterexamples.lean` constructs the explicit smooth unit-speed curve `flatUndulationCurve` with curvature $\kappa(s) = \exp(-1/s^2)\bigl(2 + \sin(1/s^3)\bigr)$ for $s \neq 0$ and $\kappa(0) = 0$, verifies `ContDiff ℝ ∞ flatUndulationCurve`, `∀ s, IsUnitSpeedAt flatUndulationCurve s`, `IsUndulationAt flatUndulationCurve 0`, and nowhere-local-linearity (`not_locally_linear_flatUndulationCurve`), and proves that `sesParam flatUndulationCurve` admits no continuous extension across $s = 0$.
- **Repaired statement**: `exists_smooth_ses_extension_at_finiteOrderCurvatureZero` and `exists_smooth_ses_extension_at` in `SingularEvolutoidsSet.lean` establish smoothness of $\gamma_{\mathrm{SES}(C)}$ at every regular non-inflection point, every point where curvature vanishes to finite order (`HasFiniteOrderCurvatureZeroAt`), and every ordinary cusp.

---

### 3. Proof of Theorem 3.2(iii), eq. (3.2) — Denominator exponent typo

- **Compiled location**: Section 3, proof of Theorem 3.2(iii), eq. (3.2) (``, line 360 of `Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`).
- **Issue**: For the cusp curve $t \mapsto (t^2, t^3)$, the second coordinate of the singular evolutoids set parameterization is printed as
  $$t^3 \cdot \frac{4 - 27 t^2 + 81 t^4}{4 + 81 t^2 + 324 t^2},$$
  with $324 t^2$ in the denominator instead of $324 t^4$ (matching half of the first coordinate's denominator $8 + 162 t^2 + 648 t^4$).
- **Counterexample**: `Papers.arxiv_2107_08605.errata_eq_3_2_literal_denom_false` in `ErrataCounterexamples.lean` evaluates `sesParamRational cuspModel 2` at $t = 2$ and proves that its second coordinate differs from the literal printed formula.
- **Repaired statement**: `cuspModelSES` and `sesParamRational_cuspModel` in `SingularEvolutoidsSet.lean` prove the exact formula with denominator $4 + 81 t^2 + 324 t^4$ for all $t \neq 0$, and `isCuspAt_cuspModelSES` confirms that `cuspModelSES` has an ordinary cusp at $t = 0$.

---

### 4. Lemma 4.4, eqs. (4.7) and (4.8) — Overall sign and extraneous denominator factor

- **Compiled location**: Section 4, Lemma 4.4 (``, eqs. (4.7) and (4.8), lines 668–688 of `Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`).
- **Issue**: Along the singular curve $\gamma(\theta) = \bigl(\mathrm{arccot}(-\rho_C'(\theta)/\rho_C(\theta)),\,\theta\bigr)$ of the extended evolutoids front $\mathfrak{F}(\alpha,\theta) = (\alpha, f_\alpha(\theta))$:
  1. The differential $\mathrm{d}\mathfrak{F}(\partial/\partial\alpha) = \bigl(1,\, \rho_C(\theta)\cos\alpha\cdot \mathbbm{t}_C(\theta+\alpha) + \rho_C(\theta)\sin\alpha\cdot \mathbbm{n}_C(\theta+\alpha)\bigr)$ is never zero, whereas $\mathrm{d}\mathfrak{F}(\partial/\partial\theta) = \bigl(0,\, (\rho_C(\theta)\cos\alpha + \rho_C'(\theta)\sin\alpha)\,\mathbbm{t}_C(\theta+\alpha)\bigr)$ vanishes along $\Sigma$. Thus the null vector field $\eta$ lies along $\partial/\partial\theta$, not along $\partial/\partial\alpha$ as asserted in the proof (line 681).
  2. Taking $\eta$ along $\partial/\partial\theta$ so that $(\gamma', \eta)$ is positively oriented yields $\mathrm{sgn}(\mathrm{d}\lambda(\eta)) = \mathrm{sgn}(\rho_C(\theta))$ rather than $+1$, and the triple product $\det(\hat\gamma', \hat\gamma'', \nu)$ carries the opposite sign to what is printed in eqs. (4.7) and (4.8). Consequently, both eq. (4.7) ($\kappa_s(\theta)$) and eq. (4.8) ($\kappa_s\,\mathrm{d}\tau$) have the **opposite overall sign** from the true singular curvature.
  3. In eq. (4.7), dividing $\det(\hat\gamma', \hat\gamma'', \nu)$ by $\|\hat\gamma'(\theta)\|^3$ cancels the factor $(\rho_C^2 + \rho_C'^2)$ completely; the printed denominator of eq. (4.7) retains an extraneous factor $(\rho_C(\theta)^2 + \rho_C'(\theta)^2)$.
- **Counterexamples**: On the explicit non-circular generic $1$-hedgehog `witnessOvalSupport` ($p(\theta) = 5 + \tfrac{1}{10}\cos(2\theta)$, which satisfies `IsGenericHedgehog 2 witnessOvalSupport`), `errata_lemma_4_4_literal_eq_4_7_false` and `errata_lemma_4_4_literal_eq_4_8_false` in `ErrataCounterexamples.lean` evaluate at the $A_2$-point $\theta = 0$ and prove that the true singular curvature $\kappa_s(0)$ and singular curvature form $\kappa_s(0)\|\hat\gamma'(0)\|$ disagree with the literal printed right-hand sides of eqs. (4.7) and (4.8).
- **Repaired statements**: `frontSingularCurvature_eefSingCurve`, `frontSingularCurvature_eefSingCurve_sign_form`, and `frontSingularCurvature_mul_speed_eefSingCurve` in `ExtendedFront.lean` prove the exact formulas with the corrected minus sign and without the extraneous factor $(\rho_C^2 + \rho_C'^2)$ in $\kappa_s(\theta)$.

---

### 5. Corollary 4.7 — Sign of the right-hand side

- **Compiled location**: Section 4, Corollary 4.7 (``, lines 734–742 of `Z_SES_and_EEF_2021.tex`, `arXiv:2107.08605v2`).
- **Issue**: Theorem 4.6 itself ($\int_M K\,\mathrm{d}A = -2\int_\Sigma \kappa_s\,\mathrm{d}\tau$) holds verbatim. However, substituting the sign-flipped eq. (4.8) of Lemma 4.4 into Theorem 4.6 produces an overall coefficient of $-2$ on the right-hand side of Corollary 4.7 instead of $+2$. Because $\kappa_s\,\mathrm{d}\tau$ carries a leading minus sign, $-2 \int_\Sigma \kappa_s\,\mathrm{d}\tau$ has coefficient $+2$ in front of the explicit integral.
- **Counterexample**: `Papers.arxiv_2107_08605.errata_corollary_4_7_literal_neg_two_false` in `ErrataCounterexamples.lean` evaluates Corollary 4.7 on the generic $1$-hedgehog `witnessOvalSupport` (`IsGenericHedgehog 2 witnessOvalSupport`) and proves that the left-hand side is strictly positive while the literal printed right-hand side with coefficient $-2$ is strictly negative.
- **Repaired statement**: `integral_eef_hedgehog_equation` and `integral_eef_hedgehog_equation_of_generic` in `GaussBonnetIdentity.lean` prove the identity with the corrected coefficient $+2$ on the right-hand side, and `integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature_of_generic` verifies Theorem 4.6 verbatim.
