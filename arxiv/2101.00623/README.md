# Formalization of `arXiv:2101.00623v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Liouville-type results in two dimensions for stationary points of functionals with linear growth*
- **Author(s)**: Michael Bildhauer, Martin Fuchs
- **Copyright**: Copyright © 2021 Michael Bildhauer, Martin Fuchs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00623 (`arXiv:2101.00623v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes all results and proofs of Michael Bildhauer and Martin Fuchs, *"Liouville-type results in two dimensions for stationary points of functionals with linear growth"* (`arXiv:2101.00623v2`, 2021), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2101_00623` and are re-exported by [`Papers/arxiv_2101_00623.lean`](Papers/arxiv_2101_00623/).

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`RadialProfileBase.lean`](Papers/arxiv_2101_00623/RadialProfileBase.lean) | Scalar 2D Euler–Lagrange equation `div [∇F(∇u)] = 0` (Eq. (1.1), `N = 1`), weak & linearized weak forms, radial slope `radialSlope`, `C²` regularity of `Z ↦ g ‖Z‖`, and radial/tangential Hessian formulas (Section 4). |
| [`RadialProfile.lean`](Papers/arxiv_2101_00623/RadialProfile.lean) | Convexity, asymptotic slope bounds, Hessian upper bounds, one-dimensional profile solutions, admissible radial profiles `IsAdmissibleRadialProfile g μ` (Eqs. (1.7)–(1.9)), model profiles, and the failure of the Nitsche criterion `∫_1^∞ ((1 + t λ(t)) / (2 + t λ(t))) (dt / t) < ∞` (Section 1 & Section 4, Remark 4.1). |
| [`MuEllipticSystem.lean`](Papers/arxiv_2101_00623/MuEllipticSystem.lean) | Vector-valued 2D Euler–Lagrange system `div [∇F(∇u)] = 0` (`u : ℝ² → ℝ^N`, Eq. (1.1)), Frobenius characterization of affine maps (`hessianMatSq = 0`), weak & linearized weak forms (Eqs. (2.1)–(2.2)), coercive radial weight `auxTheta` (Lemma 2.1 & Remark 2.1), and sharp linear-growth bounds (Section 1, Eqs. (1.2)–(1.3)). |
| [`MuEllipticModels.lean`](Papers/arxiv_2101_00623/MuEllipticModels.lean) | Verification of `C²`, bounded gradient, and two-sided `μ`-elliptic Hessian bounds for `minimalSurfaceDensity` (`μ = 3`), `modelDensityOne`, and `modelDensityTwo` (`μ > 1`, Section 1), plus `linearDriftCounterexampleDensity`. |
| [`RadialCurvature.lean`](Papers/arxiv_2101_00623/RadialCurvature.lean) | Planar quarter-turn frame `perpVec`, tangential curvature density `radialCurvatureDensity`, and the weighted Sternberg–Zumbrun stability inequality (Section 4). |
| [`BernsteinTheorem.lean`](Papers/arxiv_2101_00623/BernsteinTheorem.lean) | Theorem 1.2 (planar Bernstein-type theorem for radially symmetric integrands of linear growth with `μ ≥ 3`, Eqs. (1.7)–(1.9)), proved via level truncation and logarithmic dyadic cutoff (Section 4), plus non-vacuity and sharpness witnesses. |
| [`LiouvilleEstimates.lean`](Papers/arxiv_2101_00623/LiouvilleEstimates.lean) | Second-variation quadratic density `secondVariationDensity`, smooth planar bump cutoffs, quantitative Caccioppoli inequalities (Section 2, Eqs. (2.3)–(2.8)), and annular shifted-flux estimate (Section 3, Eqs. (3.1)–(3.3)). |
| [`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean) | Theorem 1.1(a)–(c) and Remark 1.1(a) (planar Liouville theorems for `μ`-elliptic systems under sublinear, bounded, at-most-linear, and bounded-gradient growth, Eqs. (1.4)–(1.6), Section 3), plus `N = 2` witness and sharpness counterexample. |

## Paper-to-Lean Result Index

| Paper Result (`arXiv:2101.00623v2`) | Lean Declaration (`Papers.arxiv_2101_00623.*`) |
| :--- | :--- |
| Section 1, Eqs. (1.2)–(1.3) linear growth (shifted & unshifted) | `exists_linear_growth_sub_grad_zero`, `exists_linear_growth_of_norm_grad_zero_lt` ([`MuEllipticSystem.lean`](Papers/arxiv_2101_00623/MuEllipticSystem.lean)) |
| Section 1, minimal-surface integrand (`μ = 3`) & two `μ > 1` model families | `contDiff_minimalSurfaceDensity`, `norm_gradient_minimalSurfaceDensity_le`, `hessian_bounds_minimalSurfaceDensity`, `modelDensityOne_properties`, `modelDensityTwo_properties` ([`MuEllipticModels.lean`](Papers/arxiv_2101_00623/MuEllipticModels.lean)) |
| Section 1, Theorem 1.1(a) (`lim_{|x|→∞} |u(x)|/|x| = 0 ⇒ u` constant) | `liouville_const_of_sublinear_growth` ([`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) |
| Section 1, Remark 1.1(a) (`u` bounded `⇒ u` constant) | `liouville_const_of_bddAbove_norm` ([`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) |
| Section 1, Theorem 1.1(b) (`sup_{x∈ℝ²} |∇u(x)| < ∞ ⇒ u` affine) | `liouville_affine_of_iSup_gradMat_lt_top`, `liouville_affine_of_bddAbove_gradMat` ([`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) |
| Section 1, Theorem 1.1(c) (`limsup_{|x|→∞} |u(x)|/|x| < ∞ ⇒ u` affine) | `liouville_affine_of_limsup_div_norm_lt_top` ([`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) |
| Section 1, Theorem 1.2 (2D Bernstein theorem for radial integrands, `μ ≥ 3`) | `bernstein_radial_linear_growth`, `IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution`, `bernstein_exists_unit_profile_and_affine` ([`BernsteinTheorem.lean`](Papers/arxiv_2101_00623/BernsteinTheorem.lean)) |
| Section 2, Lemma 2.1 & Remark 2.1 (coercive radial weight `θ` inequality) | `auxTheta_mul_norm_le_inner_grad_sub`, `norm_le_add_inv_auxTheta_mul_inner_grad_sub`, `norm_le_add_inv_theta_of_monotoneOn` ([`MuEllipticSystem.lean`](Papers/arxiv_2101_00623/MuEllipticSystem.lean)) |
| Section 2, Eqs. (2.3)–(2.8) Caccioppoli inequalities | `secondVariation_cutoff_key_estimate`, `exists_caccioppoli_secondVariation_ball`, `exists_caccioppoli_weighted_hessian_ball`, `exists_caccioppoli_eps_annulus_bound` ([`LiouvilleEstimates.lean`](Papers/arxiv_2101_00623/LiouvilleEstimates.lean)) |
| Section 3, Eqs. (3.1)–(3.3) annular shifted-flux estimate | `exists_annular_inner_grad_sub_le_sup` ([`LiouvilleEstimates.lean`](Papers/arxiv_2101_00623/LiouvilleEstimates.lean)) |
| Section 3, Eqs. (3.4)–(3.5) global `L¹` integrability & vanishing of `D²F(∇u)(∇∂_α u, ∇∂_α u)` | `integrable_secondVariationDensity`, `exists_ball_gradMat_norm_integral_le`, `integral_secondVariationDensity_eq_zero` ([`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) |
| Section 4, weighted Sternberg–Zumbrun inequality & Remark 4.1 Nitsche integral convergence | `weighted_sternberg_zumbrun_radial` ([`RadialCurvature.lean`](Papers/arxiv_2101_00623/RadialCurvature.lean)), `integrableOn_nitscheLambda_ratio_Ici_one` ([`RadialProfile.lean`](Papers/arxiv_2101_00623/RadialProfile.lean)) |

## Witnesses & Sharpness

- Both main theorems are accompanied by explicit intended-domain non-vacuity witnesses (`exists_minimalSurface_bernstein_witness` in [`BernsteinTheorem.lean`](Papers/arxiv_2101_00623/BernsteinTheorem.lean), `exists_vector_minimalSurface_liouville_witness` in [`LiouvilleTheorem.lean`](Papers/arxiv_2101_00623/LiouvilleTheorem.lean)) and hypothesis-sharpness counterexamples (`exists_superlinear_non_affine_euler_solution`, `exists_quadratic_harmonic_non_affine_system_solution`).

## Formalization Notes

- **Section 1 linear-growth remark (`Liouville_linear_extended.tex:173-178`, `arXiv:2101.00623v2`)**: Immediately after Eqs. (1.2) and (1.3), the paper remarks that any `C²(ℝ^{2N})` density `F` satisfying `|∇F(Z)| ≤ M` and `λ (1 + |Z|)^{-μ} |Y|² ≤ D²F(Z)(Y, Y) ≤ Λ (1 + |Z|)^{-1} |Y|²` (`M, λ, Λ > 0`, `μ > 1`) satisfies two-sided linear growth `a |Z| - b ≤ F(Z) ≤ A |Z| + B` with `a, A > 0` and `b, B ≥ 0`. Because Eqs. (1.2)–(1.3) are invariant under subtracting a linear drift `Z ↦ F(Z) - ⟪v₀, Z⟫`, the lower slope bound `a > 0` can fail without controlling `∇F(0)`. Concretely, `Papers.arxiv_2101_00623.linearDriftCounterexampleDensity` (`F(Z) = √(1 + ‖Z‖²) - 2 Z_{(0,0)}` on `ℝ^{2 × 1}`) is verified under standard Lean axioms in `Papers.arxiv_2101_00623.not_exists_linear_growth_lower_of_linear_drift` ([`MuEllipticModels.lean`](Papers/arxiv_2101_00623/MuEllipticModels.lean)) to satisfy `C²`, Eq. (1.2) (`M = 3`), and Eq. (1.3) (`λ = 1`, `Λ = √2`, `μ = 3`) while admitting no `a > 0, b ≥ 0` with `a ‖Z‖ - b ≤ F(Z)`. Two sharp repairs are proved in [`MuEllipticSystem.lean`](Papers/arxiv_2101_00623/MuEllipticSystem.lean): (1) unconditionally under Eqs. (1.2)–(1.3), the drift-adjusted density `F(Z) - ⟪∇F(0), Z⟫` satisfies two-sided linear growth (`Papers.arxiv_2101_00623.exists_linear_growth_sub_grad_zero`); (2) unshifted two-sided linear growth holds whenever `‖∇F(0)‖ < λ / (μ - 1)` (`Papers.arxiv_2101_00623.exists_linear_growth_of_norm_grad_zero_lt`), in particular for every radial density `∇F(0) = 0`. None of Theorems 1.1 or 1.2 is affected, since the Euler–Lagrange equation depends only on `∇F(∇u) - ∇F(0)`.
