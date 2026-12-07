# A New First Order Taylor-like Theorem With An Optimized Reduced Remainder (`arXiv:2112.14162v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3.2, Equation (65) (`main.tex` line 737)**
   - **Statement in source**: The classical $C^2$ trapezoid inequality is written with prefactor $(b - a)^2 / 12$:
     $$\left|\int_{a}^{b} f(x)\,dx - (b - a)\frac{f(a) + f(b)}{2}\right| \leq \frac{(b - a)^2}{12}\sup_{a \leq x \leq b} |f''(x)|.$$
   - **Note**: The interval-length exponent in the classical $C^2$ trapezoid bound is cubic rather than quadratic. For $f(x) = x^2$ on $[0, 2]$ (smooth with $f''(x) = 2$ everywhere), $\int_0^2 x^2\,dx = 8/3$ and $(2 - 0)(0 + 4)/2 = 4$, so the left-hand side equals $4/3$, whereas $(2 - 0)^2 / 12 \cdot 2 = 2/3 < 4/3$.
   - **Formalization & repair**:
     - Counterexample: `Papers.arxiv_2112_14162.erratum_eq39_counterexample` (`Papers/arxiv_2112_14162/QuadratureError.lean`).
     - Amended theorem with prefactor $(b - a)^3 / 12$: `Papers.arxiv_2112_14162.standard_c2_trapezoidal_quadrature_error_le` (`Papers/arxiv_2112_14162/QuadratureError.lean`).

2. **Section 3.2, Lemma 3.3 and Equations (67), (71)–(72), (76) (`main.tex` lines 752–820)**
   - **Statement in source**: For any twice differentiable function $f$ on $[a, b]$ satisfying $m_2 \leq f''(x) \leq M_2$, Lemma 3.3 states
     $$\left|\int_{a}^{b} f(x)\,dx - (b - a)\frac{f(a) + f(b)}{2}\right| \leq \frac{(b - a)^3}{24}(M_2 - m_2).$$
   - **Note**: In `main.tex` lines 785–794, the proof applies the forward remainder bound Eq. (3) to $\epsilon_{x,1}(a)$ with $a \leq x \leq b$ as $\frac{x - a}{2} m_2 \leq \epsilon_{x,1}(a) \leq \frac{x - a}{2} M_2$, omitting the sign of $a - x = -(x - a) \leq 0$; the true two-sided bound is $-\frac{x - a}{2} M_2 \leq \epsilon_{x,1}(a) \leq -\frac{x - a}{2} m_2$. As a result, the stated oscillation bound vanishes whenever $f''$ is constant ($m_2 = M_2$), whereas the trapezoid error is nonzero for non-affine quadratics: for $f(x) = x^2$ on $[0, 1]$, $m_2 = M_2 = 2$ gives $(1 - 0)^3 / 24 \cdot (2 - 2) = 0$, while $\left|\int_0^1 x^2\,dx - \frac{1 - 0}{2}(0 + 1)\right| = 1/6 > 0$.
   - **Formalization & repair**:
     - Counterexample: `Papers.arxiv_2112_14162.erratum_classical_c2_trapezoid_counterexample` (`Papers/arxiv_2112_14162/QuadratureError.lean`).
     - Repaired two-sided and modulus bounds $-\frac{(b - a)^3}{12} M_2 \leq E(f) \leq -\frac{(b - a)^3}{12} m_2$ and $|E(f)| \leq \frac{(b - a)^3}{12}\max(|m_2|, |M_2|)$: `Papers.arxiv_2112_14162.classical_c2_trapezoidal_quadrature_error_bounds` and `Papers.arxiv_2112_14162.classical_c2_trapezoidal_quadrature_error_le` (`Papers/arxiv_2112_14162/QuadratureError.lean`).

## Source & Attribution

- **Title**: *A New First Order Taylor-like Theorem With An Optimized Reduced Remainder*
- **Author(s)**: Joel Chaskalovic, Hessam Jamshidipour
- **Copyright**: Copyright © 2021 Joel Chaskalovic, Hessam Jamshidipour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.14162 (`arXiv:2112.14162v2`); arXiv math.NA (2021-12-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, corollaries, and remarks in Sections 2 and 3 (Section 2, Subsection 3.1, and Subsection 3.2) of `main.tex` (`arXiv:2112.14162v2`; Sections 1 and 4 are introductory and concluding narrative prose). All declarations are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, built on canonical `Mathlib` and `PaperLib` quadrature/interpolation carriers (`PaperLib.NumericalAnalysis.Approximation.Trapezoidal`, `PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation`, and `PaperLib.NumericalAnalysis.Quadrature.CorrectedTrapezoid`).

## Module & Source Correspondence

| Paper Reference (`arXiv:2112.14162v2`) | Lean 4 Module | Key Declarations (`namespace Papers.arxiv_2112_14162`) |
| --- | --- | --- |
| Sec. 2, Proposition 2.1, Eqs. (1)–(5) | `Papers/arxiv_2112_14162/TaylorLikeFormula.lean` | `classicalTaylorRemainder`, `classical_first_order_taylor_expansion`, `classical_taylor_remainder_eq_integral`, `classical_taylor_remainder_bounds`, `tendsto_classical_taylor_remainder` |
| Sec. 2, Lemma 2.3, Eq. (11) | `Papers/arxiv_2112_14162/TaylorLikeFormula.lean` | `sum_integral_Icc_tail_eq_sum_integral_unit` |
| Sec. 2, Theorem 2.2, Eqs. (6)–(9), (17)–(33) | `Papers/arxiv_2112_14162/TaylorLikeFormula.lean` | `weightedTaylorRemainder`, `weighted_first_order_taylor_expansion`, `weighted_taylor_remainder_eq_peano`, `panelRemainderLowerPoly`, `panelRemainderUpperPoly`, `panelRemainderSpread_eq_and_min`, `optimal_taylor_weights_iff`, `optimalTaylorRemainder`, `new_first_order_taylor_expansion`, `abs_optimal_taylor_remainder_le`, `tendsto_optimal_taylor_remainder` |
| Sec. 2, Remarks 1–3, Example ($n = 2$), Eqs. (10), (34)–(37) | `Papers/arxiv_2112_14162/TaylorLikeFormula.lean` | `abs_optimal_taylor_remainder_le_max_abs`, `tendsto_optimal_taylor_derivative_sum`, `three_point_taylor_expansion`, `abs_three_point_taylor_remainder_le`, `unnormalizedHalfStepWeight`, `unnormalized_taylor_remainder_eq`, `unnormalized_taylor_remainder_bounds`, `witness_exp_three_point_taylor` |
| Sec. 3.1, Eqs. (38)–(39) | `Papers/arxiv_2112_14162/InterpolationError.lean` | `twoPointTaylorRemainder`, `two_point_taylor_expansion`, `abs_two_point_taylor_remainder_le_of_Icc` |
| Sec. 3.1, Eqs. (40)–(45) | `Papers/arxiv_2112_14162/InterpolationError.lean` | `p1LagrangeInterpolant`, `p1InterpolationError`, `p1LagrangeInterpolant_eq_nodalReconstruct`, `mul_sub_le_sq_div_four`, `abs_p1InterpolationError_le_cauchy_rolle` |
| Sec. 3.1, Lemma 3.1, Eqs. (46)–(51) | `Papers/arxiv_2112_14162/InterpolationError.lean` | `p1LagrangeInterpolant_eq_classical_taylor`, `classical_p1_interpolation_error_le` |
| Sec. 3.1, Lemma 3.2, Eqs. (52)–(59) | `Papers/arxiv_2112_14162/InterpolationError.lean` | `improvedP1Interpolant`, `improvedP1InterpolationError`, `improvedP1Interpolant_eq_two_point_taylor`, `improved_p1_interpolation_error_le` |
| Sec. 3.1, Consequences (1)–(3), Eqs. (60)–(63) | `Papers/arxiv_2112_14162/InterpolationError.lean` | `improved_p1_interpolation_error_le_max_abs`, `mesh_size_ratio_improved_p1`, `improvedP1Interpolant_eq_of_deriv_eq`, `periodic_p1_interpolation_error_le`, `p2LagrangeInterpolant`, `p2_interpolation_error_le`, `witness_sin_periodic_p1_error` |
| Sec. 3.2, Eqs. (64)–(66), (69)–(70) | `Papers/arxiv_2112_14162/QuadratureError.lean` | `integral_p1LagrangeInterpolant_eq_trapezoidalRule`, `trapezoidalQuadratureError`, `c1_trapezoidal_quadrature_error_le`, `erratum_eq39_counterexample`, `standard_c2_trapezoidal_quadrature_error_le` |
| Sec. 3.2, Lemma 3.3, Eqs. (67)–(68), (71)–(76) | `Papers/arxiv_2112_14162/QuadratureError.lean` | `integral_bubble_linear`, `integral_bubble_left_sq`, `integral_bubble_right_sq`, `trapezoidalQuadratureError_eq_classical_taylor`, `erratum_classical_c2_trapezoid_counterexample`, `classical_c2_trapezoidal_quadrature_error_bounds`, `classical_c2_trapezoidal_quadrature_error_le` |
| Sec. 3.2, Lemma 3.4, Eqs. (77)–(80) & Remarks 1–2 | `Papers/arxiv_2112_14162/QuadratureError.lean` | `correctedTrapezoidal_quadrature_error_eq_two_point_taylor`, `new_corrected_trapezoidal_quadrature_error_le`, `cheng_sun_sharp_corrected_trapezoidal_le`, `periodic_c2_trapezoidal_quadrature_error_le`, `witness_exp_corrected_trapezoidal_error` |

See `## Formalization Notes` for two minor prefactor/sign discrepancies documented and repaired in Section 3.2.
