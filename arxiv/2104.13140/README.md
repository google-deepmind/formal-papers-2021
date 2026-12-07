# Mixture models for spherical data with applications to protein bioinformatics (`arXiv:2104.13140v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mixture models for spherical data with applications to protein bioinformatics*
- **Author(s)**: Kanti V. Mardia, Stuart Barber, Philippa M. Burdett, John T. Kent, Thomas Hamelryck
- **Copyright**: Copyright © 2021 Kanti V. Mardia, Stuart Barber, Philippa M. Burdett, John T. Kent, Thomas Hamelryck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13140 (`arXiv:2104.13140v1`); arXiv math.ST (2021), source file `d23-for-arxiv.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live strictly in `namespace Papers.arxiv_2104_13140`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or conjectures.

| Module | Sections & Equations | Key Formalized Contents |
| --- | --- | --- |
| [`EulerRotations.lean`](Papers/arxiv_2104_13140/EulerRotations.lean) | `§2.1` (Eq. (3), Eq. (4)), `§2.3` | ZYZ Euler product `Γ = R_φ R_η R_ω`, explicit columns, `SO(3)` surjectivity via `TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`, analytic `HasDerivAt` / `deriv` formulas, and source discrepancy counterexamples |
| [`SphericalKinematics.lean`](Papers/arxiv_2104_13140/SphericalKinematics.lean) | `§1.1` (Eq. (1)), `§4.1`, `§4.4` | Spherical unit-bond map `x(ψ, χ)`, 4-atom hydrogen-bond internal frame and `SE(3)` orbit uniqueness, non-degenerate witness `hbondWitness`, angular separation `d(x, y)`, and area-preserving Schmidt net projection |
| [`KentNormalizingConstant.lean`](Papers/arxiv_2104_13140/KentNormalizingConstant.lean) | `§2.1` (Eq. (5)), `§2.2` (Eq. (7)), `§2.3` | Bessel series `c(κ, β)`, Amos backwards recursion for `I_{ν}(x)` and `r_{ν}(x)`, truncation error bound, high-concentration condition number `(κ + 2β)/(κ - 2β)`, and analytic derivatives `∂c/∂κ`, `∂c/∂β` |
| [`KentDistribution.lean`](Papers/arxiv_2104_13140/KentDistribution.lean) | `§2.1` (Eq. (2)), `§2.2` | Unnormalized kernel and normalized density `f(x; κ, β, Γ)`, exact spherical integral `∫_{S²} k dσ = c(κ, β)`, probability measure `kentMeasure`, uniform case `(0, 0)`, and rotational pushforward `Γᵀ x ~ Kent(κ, β, I)` |
| [`KentHighConcentration.lean`](Papers/arxiv_2104_13140/KentHighConcentration.lean) | `§2.2` (Eq. (6)) | Scaling limit `(κ e^{-κ} / (2π)) c(κ, β) → ((1 - 2d)(1 + 2d))^{-1/2}`, standardized northern-hemisphere density limit, and weak convergence of `(√κ (Γᵀ x)₁, √κ (Γᵀ x)₂)` to `N(0, (1 - 2d)⁻¹) ⊗ N(0, (1 + 2d)⁻¹)` as `κ → ∞`, `β/κ → d ∈ [0, 1/2)` |
| [`KentMLE.lean`](Papers/arxiv_2104_13140/KentMLE.lean) | `§2.3` (Eq. (8)) | Sample mean `x̄` and second moment matrix `S`, sufficient-statistic reduction, existence and optimality of Kent's moment orientation estimator `Γ̂`, and analytic score derivatives w.r.t. `(κ, β, φ, η, ω)` |
| [`KentMixtureEM.lean`](Papers/arxiv_2104_13140/KentMixtureEM.lean) | `§3.1–3.2` (Eq. (9)–Eq. (13)), `§4`, `§5.2` | Finite Kent–uniform mixtures, spherical normalization and `kentMixtureMeasure`, E-step responsibilities, M-step weights and sufficient-statistic decomposition, exact EM log-likelihood monotonicity theorem, sub-unit spherical integral of the bivariate-normal approximation `c̃`, AIC parameter counts, hardened labels, misclassification rate, Adjusted Rand Index, and Table 5 contingency checks |

## Scope

All mathematical definitions, formulas, invariance properties, integral normalizations, high-concentration asymptotics, EM monotonicity theorems, classification metrics, and discrepancy counterexamples in `arXiv:2104.13140v1` (`d23-for-arxiv.tex`) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical optimization experiments (`optim` trajectories on simulated datasets and protein PDB residue coordinates in §§4–5) are empirical data analyses outside the formal mathematical theorems, except for the explicit algebraic and arithmetic checks in §§3.2 and 5.2 (Table 5).

## Formalization Notes

This section records source discrepancies and formalization adjustments relative to the compiled LaTeX source `d23-for-arxiv.tex` (`arXiv:2104.13140v1`, *Mixture models for spherical data with applications to protein bioinformatics* by Kanti V. Mardia, Stuart Barber, Philippa M. Burdett, John T. Kent, and Thomas Hamelryck).

1. **Swapped trigonometric factors in the third column of `Γ` (`§2.1`, Eq. (4), lines 300–304)**:
   - **Printed formula**: The source defines `Γ = R_φ R_η R_ω` (Eq. (3), lines 284–297) and writes the third column entries as `γ_{13} = sin η sin φ`, `γ_{23} = sin η cos φ`, `γ_{33} = cos η`.
   - **Exact discrepancy**: Matrix multiplication of `rotZ φ * rotY η * rotZ ω` produces `[sin η cos φ, sin η sin φ, cos η]ᵀ`, reversing `cos φ` and `sin φ` in the first two coordinates whenever `sin η ≠ 0` and `sin φ ≠ cos φ`.
   - **Lean verification**: [`eulerMatrix_col_two`](Papers/arxiv_2104_13140/EulerRotations.lean) proves the exact third column, and [`eulerMatrix_col_two_ne_paperEulerColTwo`](Papers/arxiv_2104_13140/EulerRotations.lean) exhibits the concrete counterexample at `(φ, η, ω) = (0, π / 2, 0)`.

2. **Incorrect `(3, 3)` entry in `R'_φ` (`§2.3`, lines 437–441)**:
   - **Printed formula**: Differentiating `R_φ` with respect to `φ` is displayed with `(3, 3)` entry `1`:
     `[[-sin φ, -cos φ, 0], [cos φ, -sin φ, 0], [0, 0, 1]]`.
   - **Exact discrepancy**: Because `(R_φ)_{33} = 1` is constant in `φ`, its derivative is `0`, not `1`.
   - **Lean verification**: [`hasDerivAt_rotZ`](Papers/arxiv_2104_13140/EulerRotations.lean) establishes the true derivative matrix `rotZDeriv φ` with `(3, 3)` entry `0`, while [`not_hasDerivAt_rotZ_paperRotZDeriv`](Papers/arxiv_2104_13140/EulerRotations.lean) and [`deriv_eulerMatrix_phi_ne_paperRotZDeriv`](Papers/arxiv_2104_13140/EulerRotations.lean) show that `paperRotZDeriv` fails to be the derivative at every `φ` and yields an unequal derivative of `Γ` at `(0, 0, 0)`.

3. **AIC parameter count when one component is uniform (`§3.2`, line 549)**:
   - **Printed formula**: For a `g`-component mixture containing one parameter-free uniform component, the text writes `k^* = 4g + g - 1 = 5g - 1`.
   - **Exact discrepancy**: Each of the `g_Kent = g - 1` Kent components has `5` parameters and the uniform component has `0` distribution parameters, plus `g - 1 = g_Kent` free mixing weights, giving `k^* = 5(g - 1) + (g - 1) = 6g - 6 = 6 g_Kent` for `g ≥ 1`. This agrees with `5g - 1` only at `g = 5` (`24 = 24`) and disagrees at every other `g ≥ 1` (for example, `0 ≠ 4` at `g = 1`, `g_Kent = 0`, and `6 ≠ 9` at `g = 2`, `g_Kent = 1`).
   - **Lean verification**: [`kentPlusUniformParamCount`](Papers/arxiv_2104_13140/KentMixtureEM.lean) implements `5 g_Kent + g_Kent = 6 g_Kent` for `g_Kent` Kent components plus one uniform component (`g = g_Kent + 1` total components), [`kentPlusUniformParamCount_zero_ne_paperUniformParamCount_one`](Papers/arxiv_2104_13140/KentMixtureEM.lean) certifies `0 ≠ 4` at `g = 1`, [`kentPlusUniformParamCount_one_ne_paperUniformParamCount_two`](Papers/arxiv_2104_13140/KentMixtureEM.lean) certifies `6 ≠ 9` at `g = 2`, and [`kentPlusUniformParamCount_eq_paperUniformParamCount_iff`](Papers/arxiv_2104_13140/KentMixtureEM.lean) proves `kentPlusUniformParamCount (g - 1) = paperUniformParamCount g ↔ g = 5` for all `g ≥ 1`.

4. **Arithmetic inconsistencies in Table 5 (`§5.2`, lines 956–961)**:
   - **Printed numbers**: In the cross-tabulation of `Δ_L` against allocated component `{uniform, h, d, i}`, the `Δ_L = 3` row lists cell counts `11, 10, 244, 0` with row total `263`, while the row totals `102, 263, 3235, 25` appear alongside column totals `81, 3186, 266, 94` and grand total `3627`.
   - **Exact discrepancy**: `11 + 10 + 244 + 0 = 265 ≠ 263`, and `102 + 263 + 3235 + 25 = 3625 ≠ 3627 = 81 + 3186 + 266 + 94`.
   - **Lean verification**: [`table4Counts`](Papers/arxiv_2104_13140/KentMixtureEM.lean), [`table4_row3_sum_ne_printed`](Papers/arxiv_2104_13140/KentMixtureEM.lean), and [`table4_row_totals_sum_ne_grand_total`](Papers/arxiv_2104_13140/KentMixtureEM.lean) (the Lean identifiers retain the `table4*` prefix while referring to compiled Table 5) certify both arithmetic mismatches by kernel reduction.

5. **Coordinate substitution for `SE(3)` orbit uniqueness (`§1.1`, lines 230–238)**:
   - **Source formulation**: The paper reduces the 12 Cartesian coordinates of the four hydrogen-bond atoms `(C, O, H, N)` modulo `SE(3)` and fixed bond lengths `(d_CO, d_HN)` to `(δ, ψ, χ, θ)` (equivalently `(d_CO, d_HN, δ, ψ, χ, θ)` for the full 6-DoF quotient).
   - **Geometric ambiguity**: Even on non-degenerate, non-coplanar configurations, the six variables `(d_CO, d_HN, δ, ψ, χ, θ)` exhibit a 2-fold global `SE(3)` ambiguity: two distinct placements of `N` can share the same `(d_CO, d_HN, δ, ψ, χ, θ)` while having different `‖N - C‖` distances.
   - **Lean formalization**: [`HydrogenBondAtoms.existsUnique_se3_of_eq_internal`](Papers/arxiv_2104_13140/SphericalKinematics.lean) replaces `(d_HN, θ)` with the two local `conFrame` coordinates `(⟪N - O, e₁⟫, ⟪N - O, e₂⟫)` of `N - O`, preserving the 6-DoF `SE(3)` quotient and ensuring unique rigid-motion recovery.
