# Distributional Barycenter Problem Through Data-Driven Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, data-driven matrix formulations, adaptive penalty
method, and spherical geometry constructions in Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao,
*Distributional barycenter problem through data-driven flows* (`arXiv:2104.14329v1`, 2021).

## Formalization Notes

This section records minor mathematical and notational discrepancies identified in the compiled
LaTeX source (`TabakTrigilaZhao.tex`, `arXiv:2104.14329v1`, posted 2021-04-29) during
formalization, together with compiling Lean witnesses and the corresponding amended statements.

### 1. Sign in First-Order Optimality Relation for the Quadratic Cost

- **Source location**: Section 3, line 182 of `TabakTrigilaZhao.tex`
  (`arXiv:2104.14329v1`).
- **Source statement**: Following the gradient descent Equation (6),
  $$\dot{T} = -[\nabla_y c(x, y) + \nabla_y F(y, z)]\,\rho(x, z), \quad y = T(x, z),$$
  the text writes for the canonical quadratic cost $c(x, y) = \frac{1}{2}\|x - y\|^2$ that
  $\dot{T} = 0$ yields $x = T^*(x, z) - \nabla_y F^*(y, z)$.
- **Note**: Because $\nabla_y \bigl(\frac{1}{2}\|x - y\|^2\bigr) = y - x$, the first-order
  stationarity condition $\nabla_y c(x, y) + \nabla_y F(y, z) = 0$ reads
  $(y - x) + \nabla_y F(y, z) = 0$, which rearranges to $x = y + \nabla_y F(y, z)$ (with a plus
  sign rather than a minus sign).
- **Lean witness**: `Papers.arxiv_2104_14329.quadraticCost_firstOrder_sign_counterexample` in
  `Papers/arxiv_2104_14329/ContinuousBarycenter.lean` exhibits $F(y) = y$ on $\mathbb{R}$ with
  $x = 1$ and global minimizer $y = 0$, where $x = y + F'(y)$ holds while $x \neq y - F'(y)$.
- **Amended statements**: `Papers.arxiv_2104_14329.hasGradientAt_half_norm_sub_sq_add`,
  `Papers.arxiv_2104_14329.quadraticCost_firstOrder_iff`, and
  `Papers.arxiv_2104_14329.isLocalMin_half_norm_sub_sq_add_eq`.

### 2. Swapped Longitude/Latitude Prose Labels in Spherical Coordinates

- **Source location**: Subsection 6.3, lines 703–709 of
  `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`).
- **Source statement**: The Cartesian parametrization on line 703,
  $$x_1 = \cos\theta\cos\phi, \quad x_2 = \cos\theta\sin\phi, \quad x_3 = \sin\theta,$$
  and the Haversine geodesic distance formula on line 708,
  $$\tilde{c}(x, y) = 2\arcsin\sqrt{\sin^2\!\left(\frac{|\theta_x - \theta_y|}{2}\right)
    + \cos\theta_x\cos\theta_y\sin^2\!\left(\frac{|\phi_x - \phi_y|}{2}\right)},$$
  both treat $\theta$ as latitude and $\phi$ as longitude, whereas the prose on line 706 states
  "$\theta \in [0, 2\pi)$ and $\phi \in [-\pi/2, \pi/2]$ represent longitude and latitude" (and
  Subsection 6.4 later uses $\phi$ for latitude and $\theta$ for longitude).
- **Note**: Substituting $(\text{longitude}, \text{latitude})$ into the Haversine formula
  on line 708 in the order indicated by line 706 does not reproduce the great-circle distance on
  $\mathbb{S}^2$.
- **Lean witness**: `Papers.arxiv_2104_14329.haversineDist_swapped_args_witness` in
  `Papers/arxiv_2104_14329/CostFunctionsAndSphere.lean` shows that evaluating the Haversine
  formula at the equatorial point $(\text{lat}=0, \text{lon}=\pi/2)$ and the north pole
  $(\text{lat}=\pi/2, \text{lon}=\pi/2)$ with $(\text{lon}, \text{lat})$ swapped yields $0$,
  whereas their true spherical distance is $\pi/2$.
- **Amended statements**: `Papers.arxiv_2104_14329.haversineArg_eq_one_sub_dot_div_two` and
  `Papers.arxiv_2104_14329.haversineDist_eq_sphericalDist` establish exact equality between
  `Papers.arxiv_2104_14329.haversineDist lat₁ lon₁ lat₂ lon₂` and `Metric.sphericalDist 1` under
  the consistent parametrization `(cos lat * cos lon, cos lat * sin lon, sin lat)`.

### 3. Typographical Notes

The following minor typographical slips in `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`) are
resolved silently in the formalization using the unambiguous mathematical formulas given in the
adjacent equations:

- **Section 4.3 (line 400)**: The prose says the entries $Z_{ik}$ "add up to zero row-wise",
  immediately followed by the displayed equation $Z_{ik} \ge 0,\ \sum_i Z_{ik} = 1$ (column sums
  equal to $1$, matching Equation (11); the centered matrix $C_{il}$ in Equation (13) has
  zero row sums).
- **Section 5, item 2(b) (line 513)**: The three-branch prose rule for $\lambda^{n+1}$ falls into
  the fallback branch $\lambda^n$ at the exact boundary $\lambda_{\min} = \lambda^{\max}$ when
  $\lambda^n < \lambda^{\max}$; `Papers.arxiv_2104_14329.lambdaNext` uses the standard monotone
  clamp $\min(\lambda^{\max}, \max(\lambda^n, \lambda_{\min}))$, and
  `Papers.arxiv_2104_14329.lambdaNext_eq_strict_ite` confirms exact agreement with the prose
  rule away from $\lambda_{\min} = \lambda^{\max}$.
- **Appendix A (lines 923, 926)**: The displayed expression for $\mathcal{L}_{2,ii}^{yy}$ omits
  the summation subscript $k$ on $f(y_k^n)$, and $\mathcal{L}_{2,ik}^{yw}$ omits the transpose on
  the second gradient factor; `Papers.arxiv_2104_14329.hessL2YY` and
  `Papers.arxiv_2104_14329.hessL2YW` formalize the exact Fréchet derivative blocks
  (`Papers.arxiv_2104_14329.hasFDerivAt_gradL2_diag`). In addition, Equation (25) (line 523)
  writes $\lambda^n$ on the right-hand side instead of $\lambda^{n+1}$, and Appendix A (lines 847,
  878, 895, and 900) cross-references Equations (25) and (26) where Equations (24) and (25) are
  intended.

## Source & Attribution

- **Title**: Distributional barycenter problem through data-driven flows
- **Authors**: Esteban G. Tabak, Giulio Trigila, Wenjun Zhao
- **Copyright**: Copyright © 2021 Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao (retained by
  the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2104.14329](https://arxiv.org/abs/2104.14329)
  (`arXiv:2104.14329v1`, posted 2021-04-29; compiled LaTeX source
  `TabakTrigilaZhao.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and
  without warranties of any kind (see Section 5 of CC BY 4.0,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an
  AI-generated formalization adapted from the source preprint, translating and formally proving the
  paper's mathematical statements and derivations in Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every compiled definition, analytical proposition (Propositions 1–4),
  minimax and variational formulation (Problems 1–2), preconditioning invariance theorem,
  data-driven matrix formulation, adaptive penalty-method guarantee, slaved-center gradient and
  Hessian calculus, and geometric formula across Sections 2–6 and Appendix A of
  `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`) is formalized inside
  `namespace Papers.arxiv_2104_14329` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
  carriers (`TauCeti.WassersteinSpace`, `TauCeti.IsFrechetBarycenter`, `TauCeti.IsCoupling`,
  `Matrix.IsDiagonalScaling`, `Matrix.HasMarginals`, `TauCeti.crossProductMatrix`,
  `Matrix.rodrigues`, `Geometry.Sphere.unitNormal`, and `Metric.sphericalDist`).
- **Numerical experiments**: The empirical numerical simulations and plots in Section 6 (three
  ellipses in $\mathbb{R}^2$, MNIST handwritten-digit experiments, spherical patch plots, and the
  1000-step spherical time-series simulation) are not re-executed; instead, every mathematical cost
  function, smoothing regularization, geodesic distance formula, and Rodrigues half-turn transport
  operator used in Section 6 is formalized and proved.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2104_14329`.

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Sections 2–3 (Propositions 1–2, Problems 1–2) | `Papers/arxiv_2104_14329/ContinuousBarycenter.lean` | `testFunctional`, `integral_pushforward_centered_eq_testFunctional`, `forall_testFunctional_eq_zero_iff`, `empiricalLagrangian`, `quadraticCost_firstOrder_iff`, `isLocalMin_half_norm_sub_sq_add_linearFeature_eq`, `testFunctional_self_nonneg` & `_eq_zero_iff` (Prop. 1), `testFunctional_factorized_nonneg` & `_eq_zero_iff` (Prop. 2) |
| Section 3 (Proposition 3 & general-cost preconditioning) | `Papers/arxiv_2104_14329/Preconditioning.lean` | `meanPrecondMap`, `brenierBarycenter_cost_le`, `meanPrecond_brenierBarycenter_cost_le`, `meanPrecond_isFrechetBarycenter_two_iff` (Prop. 3), `map_symm_precondMeasure`, `isBarycenterMap_comp_iff`, `preconditionedCost_isMinOn_iff`, `meanPrecond_brenierBarycenter_witness` |
| Section 4 (Proposition 4) | `Papers/arxiv_2104_14329/DataDrivenFormulation.lean` | `nadarayaWatsonMatrix`, `ckdeEstimate`, `centeringMatrix`, `existsUnique_symmetric_sinkhorn_bistochastic`, `symmSinkhornMatrix`, `categoricalMatrix`, `dotProduct_centeringMatrix_mulVec_eq`, `trace_mul_nonneg_of_posSemidef_of_quadForm_nonneg`, `dataDrivenTest_nonneg_symmSinkhornMatrix` & `_categoricalMatrix` (Prop. 4), `dataDrivenTestFeature_eq_zero_iff_of_posDef`, `dataDrivenTestFeature_categoricalMatrix_eq_zero_iff` |
| Section 5 & Appendix A | `Papers/arxiv_2104_14329/PenaltyMethod.lean` | `lambdaMin`, `lambdaNext`, `lambdaMin_le_iff_inner_ge`, `exists_step_lt_of_lambdaMin_le`, `lambdaMin_of_stationary`, `posSemidef_one_add_inv_max_abs_eigenvalues_neg_smul`, `exists_dyadic_step_lt_of_hasGradientAt`, `exists_dyadic_step_lt_slaved_center`, `hasGradientAt_slavedKernelObjective_piLp`, `hasGradientAt_slavedFeatureObjective_piLp`, `implicitGDLinearized_iff_eq_sub_smul_symm`, `hasFDerivAt_gradL1_diag`, `hasFDerivAt_gradL2_diag` |
| Section 6 | `Papers/arxiv_2104_14329/CostFunctionsAndSphere.lean` | `smoothAbs`, `abs_smoothAbs_sub_abs_le`, `strictConvexOn_smoothAbs`, `distortionCost`, `distortionTerm_zero_comp_isometry`, `distortionCost_zero_eq_zero_iff`, `haversineDist_eq_sphericalDist`, `haversineDist_northPole_equator`, `rodriguesHalfTurn_eq_one_add_two_smul_sq`, `rodriguesHalfTurn_mem_specialOrthogonalGroup`, `rodriguesHalfTurn_det`, `rodriguesHalfTurn_bisectorAxis_northPole`, `sphericalTimeSeriesStep_bijective` |
| Umbrella export | `Papers/arxiv_2104_14329.lean` | Re-exports all five modules |
