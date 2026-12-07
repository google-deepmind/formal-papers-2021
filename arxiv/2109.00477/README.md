# Metrics on End-Periodic Manifolds as Models for Dark Matter (`arXiv:2109.00477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Metrics on End-Periodic Manifolds as Models for Dark Matter*
- **Author(s)**: Christopher L Duston
- **Copyright**: Copyright © 2021 Christopher L Duston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00477 (`arXiv:2109.00477v1`); arXiv gr-qc (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical constructions, contour integrals, intrinsic Lorentzian metrics, Levi-Civita curvature invariants, Einstein and covariant-conservation equations, photon geodesics, energy conditions, and asymptotic halo profile comparisons in `MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`) together with the geometric diagrams Figure 1 (``) and Figure 2 (``).

All modules reside inside `namespace Papers.arxiv_2109_00477`, build directly on `Mathlib`, `TauCeti`, and `PaperLib` canonical differential-geometric and complex-analytic carriers, and compile completely `sorry`-free strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems. Statement discrepancies identified in the source preprint during formalization are documented with compiling counterexamples and repairs in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2109_00477/Errata.lean).

## Module Inventory

| Module | Sections / Content | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`EndPeriodicCovers.lean`](Papers/arxiv_2109_00477/EndPeriodicCovers.lean) | Secs. 2–3: smooth end-periodic covers (`IsLocalDiffeomorph` + free `ℤ`-action), end-only periodic manifolds, deck-group pullbacks, conformal rescaling, 4D cylinder instantiations | `EndPeriodicCover`, `EndPeriodicManifold`, `EndPeriodicCover.deckPullbackMetric`, `EndPeriodicCover.isLorentzianMetric_deckPullbackMetric`, `cylinderEndPeriodicCover`, `cylinderEndPeriodicManifold`, `cylinderWarpedLorentzMetric`, `cylinderWarpedLorentzMetric_deckPullback_ne` |
| [`EndPeriodicZTransform.lean`](Papers/arxiv_2109_00477/EndPeriodicZTransform.lean) | Sec. 2: annular Cauchy–Goursat theorem, bilateral Z-transform, contour inversion (`eq:Inverse`), complexified 4D bilinear forms | `circleIntegral_eq_of_differentiableOn_annulus`, `zTransform`, `summable_zTransform_of_decay`, `differentiableOn_zTransform`, `zTransform_inversion`, `zTransform_bilin4_inversion`, `exampleBilateralSpacetimeMetrics` |
| [`SpacetimeCurvature.lean`](Papers/arxiv_2109_00477/SpacetimeCurvature.lean) | Canonical 4D coordinate metric & intrinsic Levi-Civita curvature, divergence, Einstein operator, and Type I WEC bridge | `coordMetric`, `coordDiagMetric`, `isLorentzianMetric_coordDiagMetric`, `christoffelSymbol_coordMetric_eq`, `ricciTensor_coordMetric_eq`, `scalarCurvature_coordMetric_eq`, `einsteinOp_coordMetric_eq`, `divBilin_coordMetric_eq`, `WeakEnergyCondition`, `weakEnergyCondition_diag_iff` |
| [`ExoticFLRW.lean`](Papers/arxiv_2109_00477/ExoticFLRW.lean) | Sec. 4 (`s:E-FLRW`): inner/outer FLRW contours, `ContMDiffNondegenerateMetric` & `grwWarpedMetric` equivalence, `R`, non-vacuum, perfect-fluid inconsistency | `flrwGrr_inner_contour_eq_even`, `flrwGrr_outer_contour_eq_zero_of_nonneg`, `flrwGtt_contour_eq`, `exoticFLRWMetric`, `flrwSpatialMetric`, `monopoleSpatialMetric`, `exoticFLRW_grwWarpedMetric`, `exoticFLRW_scalarCurvature`, `exoticFLRW_non_vacuum`, `exoticFLRW_perfectFluid_inconsistent` |
| [`ExoticFLRWReduction.lean`](Papers/arxiv_2109_00477/ExoticFLRWReduction.lean) | Sec. 4 (`s:E-FLRW`): `t > 1` (`4 → 3`) dimensional reduction and Barriola--Vilenkin monopole pullback & deficit | `flrwReducedStrip`, `exoticFLRWReducedBilin`, `ker_exoticFLRWReducedBilin_eq_span`, `finrank_ker_exoticFLRWReducedBilin`, `exoticFLRWReducedBilin_dim_reduction`, `flrwMonopoleMap`, `flrwSpatialMetric_monopole_pullback`, `flrwMonopole_solidAngle_deficit` |
| [`ExoticFLRWPhoton.lean`](Papers/arxiv_2109_00477/ExoticFLRWPhoton.lean) | Sec. 4 (`s:E-FLRW`): conserved `E`/`L` along static equatorial geodesics, null photon Lagrangian, deflection ODE & integrals (`eq:Deflection`) | `exoticFLRW_null_geodesic_conserved_EL`, `exoticFLRW_null_geodesic_conserved_EL_from`, `exoticFLRW_null_geodesic_lagrangian`, `exoticFLRW_null_geodesic_deflection`, `exoticFLRW_deflection_integral`, `exoticFLRW_total_deflection_angle` |
| [`ExoticFLRWMatter.lean`](Papers/arxiv_2109_00477/ExoticFLRWMatter.lean) | Sec. 5 (`s:E-FLRW-Matter`): Type I tensor `eq:T_FLRW`, intrinsic divergence & Einstein equations vs. `eq:DivT`/`eq:E00`–`eq:E22`, paper solution & WEC violation, repaired WEC solution | `flrwStressOp`, `flrw_divBilin_eq_true`, `flrw_einstein_eq_kappa_stress_iff`, `flrwPaperSol_solves_paper_system`, `flrwPaperSol_violates_wec`, `flrwTrueSolT0`, `flrwTrueSol_einsteinOp_eq`, `flrwTrueSol_divBilin_eq_zero`, `flrwTrueSol_selfConsistent_wec_model` |
| [`ExoticKruskal.lean`](Papers/arxiv_2109_00477/ExoticKruskal.lean) | Sec. 6 (`s:E-Kruskal`, `fig:ExoticKruskal`): Kruskal contours, `C^∞` implicit radius, `(3, 1)` odd/even signature flip (`n ≥ -1`), `T < -1` `4 → 2` collapse, `(t, r)` pullback | `exoticKruskal_contour_ge_neg_one`, `exoticKruskal_contour_lt_neg_one`, `kruskalImplicitRadius`, `exoticKruskalCoeff`, `exoticKruskalTRMetric`, `isLorentzianMetric_exoticKruskalTRMetric`, `exoticKruskal_signature_odd_even`, `finrank_ker_exoticKruskalPastBilin`, `exoticKruskal_singularity_hyperbolas`, `originalKruskal_pullback_eq_schwarzschild`, `exoticKruskal_pullback_eq` |
| [`ConformalSurfaceModel.lean`](Papers/arxiv_2109_00477/ConformalSurfaceModel.lean) | Secs. 7–8 (`s:ConformalSurface`, `s:SurfaceMatterModel`): Laurent Z-transform, Barriola--Vilenkin pullback, intrinsic curvature/conservation/Einstein equations, uniqueness, minimal WEC | `conformalSurface_laurent_zTransform`, `conformalSurfMetric`, `barriolaVilenkin_pullback_eq`, `conformalSurf_scalarCurvature`, `conformalSurfOn_divBilin_eq`, `conformalSurfOn_einstein_iff`, `conformalSurf_solution_uniqueness`, `conformalSurf_isothermal_solves_einstein_and_conservation`, `conformalSurf_isothermal_wec_iff` |
| [`AnisotropicFluidHalo.lean`](Papers/arxiv_2109_00477/AnisotropicFluidHalo.lean) | Sec. 8 (`s:SurfaceMatterModel`, `fig:ModelComparison`): anisotropic fluid decomposition (`S = √3 p`), isothermal mass & flat rotation curve, halo log-log slopes | `anisotropicStressMat_trace`, `anisotropicStressMat_norm_sq`, `anisotropicFluidMixed_diag`, `isothermalEnclosedMass_eq`, `isothermal_flat_rotation_curve`, `isothermalDensity_log_slope`, `betaModelDensity_log_slope`, `nfwDensity_log_slope_atTop`, `nfwDensity_log_slope_nhdsGT_zero` |
| [`Errata.lean`](Papers/arxiv_2109_00477/Errata.lean) | Compiling counterexamples & repairs for verified source discrepancies | `flrw_contour_erratum_witness`, `flrw_monopole_deficit_erratum`, `flrw_perfectFluid_mixed_index_erratum`, `flrw_paperDivT_vs_true_divBilin_erratum`, `flrw_paperE00_and_wec_erratum`, `flrwPaperSol_T0_add_T1_erratum`, `kruskal_exterior_pullback_erratum`, `conformalSurf_barriolaVilenkin_erratum`, `conformalSurf_scalarCurvature_asymptotic_erratum`, `conformalSurf_einstein_T2_typo_erratum`, `conformalSurf_anisotropic_fluid_erratum`, `halo_profiles_slope_erratum` |

## Verification

Root entrypoint: [`../arxiv-2109.00477.lean`](Papers/arxiv_2109_00477/) (`Papers.arxiv_2109_00477`).

```bash
lake build
lake exe runLinter --no-build
```

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `MetricsonEndPeriodicManifolds.tex` (`arXiv:2109.00477v1`) and its accompanying figures Figure 1 (``) and Figure 2 (``). Every mathematical discrepancy is witnessed by compiling Lean counterexamples and repaired statements in [`Errata.lean`](Papers/arxiv_2109_00477/Errata.lean) (and the domain modules below) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Two simple poles `±1/√k` in the Exotic FLRW radial contour integral (Sec. 4, L125–130)

- **Source statement**: Lines 125–130 evaluate the residue of `z^{-(n+1)} (1 - k z²)^{-1}` at `z = 1 / √k` as `-½ k^{n/2}` and write
  `T^n g_{rr} = (2 π i)^{-1} ∮ (a(t)² / (1 - k z²)) z^{-n-1} dz = a(t)² (k^{n/2} - ½ k^{n/2}) = ½ a(t)² k^{n/2}`.
- **Formalization note**: Because `1 - k z² = -k (z - 1/√k)(z + 1/√k)` has two simple poles at `±1/√k`, each pole contributes `-½ k^{n/2}` for even `n = 2m`. Consequently, on the inner disk `0 < s < 1/√|k|` (`|k| s² < 1`) the contour encloses only `z = 0` and equals `a(t)² k^{n/2}` for even `n ≥ 0` (and `0` for odd `n` or `n < 0`), whereas on the outer annulus `s > 1/√|k|` (`|k| s² > 1`) the contour encloses both simple poles `±1/√k`, whose combined residues `-k^{n/2}` cancel the origin residue and yield `0` for all `n ≥ 0` (and `-a(t)² k^{n/2}` for even `n ≤ -2`). The factor `½ a(t)²` appears in the exotic FLRW metric at `n = 0` as a half-residue convention rather than the literal contour value on either annulus.
- **Lean verification**: `flrwGrr_inner_contour_eq_even`, `flrwGrr_inner_contour_eq_odd`, `flrwGrr_outer_contour_eq`, `flrwGrr_outer_contour_eq_zero_of_nonneg`, `flrwGrr_pole_residue_pos`, `flrwGrr_pole_residue_neg`, `flrwGrr_pole_residues_sum_cancel` (`ExoticFLRW.lean`); witness at `a = 1, k = 1, n = 0` in `flrw_contour_erratum_witness` (`Errata.lean`).

---

### 2. Monopole solid-angle deficit on the `t > 1` slice (Sec. 4, L140, L144)

- **Source statement**: For `t > 1` (`n = ⌊t⌋ ≥ 1`), line 140 gives `ds² = a(t)² (½ k^{n/2} dr² + r² dΩ²)`, and line 144 states *"It is most simply related to a monopole metric with a solid angle deficit π(1 - k^{-n/2})."*
- **Formalization note**: For static `a(t) = a₀ > 0` and `α = ½ k^{n/2}` (`k > 0`), the radial rescaling `r̄ = a₀ √α r` pulls back the Barriola–Vilenkin monopole spatial metric `dr̄² + (1 - Δ) r̄² dΩ²` to `a₀² (α dr² + r² dΩ²)` precisely when `1 - Δ = α⁻¹ = 2 k^{-n/2}`. This gives angular deficit parameter `Δ = 1 - 2 k^{-n/2}` and total solid-angle deficit `4π Δ = 4π (1 - 2 k^{-n/2})` (e.g., an angle excess `-4π ≠ 0` at `n = 0, k = 1`, and `2π ≠ 3π/4` at `n = 2, k = 4`), rather than `π (1 - k^{-n/2})`.
- **Lean verification**: `flrwSpatialMetric_monopole_pullback`, `flrwMonopole_solidAngle_deficit` (`ExoticFLRWReduction.lean`); witness `flrw_monopole_deficit_erratum` (`Errata.lean`).

---

### 3. Mixed vs. lowered indices in Sec. 4 perfect-fluid equations and Sec. 5 `(0, 0)` component (``, ``, L159–161, L183, L190, L204–298)

- **Source statement**:
  1. In Section 4 (L159–161), the three perfect-fluid equations write `-Λ + 3 (ȧ/a)² - 1/(r² a²) = 8π ρ`, `½ Λ a² - ½ ȧ² - a ä + 1/(2 r²) = 8π P_r`, and `Λ r² a² - r² ȧ² - 2 r² a ä = 8π P_θ`.
  2. In Section 5, given `T^μ_ν = diag(-T₀(t, r), T₁(t, r), T₂(t, r), T₂(t, r))` (``, L170–176) and `g = diag(-1, ½ a², a² r², a² r² sin² θ)`, the displayed conservation time component (``, L183) is `-(a³ ∂_t T₀ + (5 T₀ a² + 2 T₁ + 4 T₂) ȧ)/(2 a)` and `` (L190) is `-½ κ T₀ a² + 3 ȧ²/a² - 1/(r² a²) = 0`. Using these equations, the paper's separable solution (L204–220) violates the Weak Energy Condition (`` analysis, L289–298).
- **Formalization note**:
  1. In L159–161, the first left-hand side is mixed (`-G^0_0 - Λ`), whereas the second and third left-hand sides carry the spatial metric factors `g_{11} = ½ a²` and `g_{22} = r² a²` (`G_{11} + Λ g_{11}` and `G_{22} + Λ g_{22}`). In the uniform mixed convention `G^μ_ν + Λ δ^μ_ν = 8π T^μ_ν` (used in `exoticFLRW_perfectFluid_inconsistent` and `exoticFLRW_static_perfectFluid_neg_density`), both conclusions stated by the paper—inconsistency of isotropic `P_r = P_θ` and negative static density `ρ < 0` for `Λ ≥ 0`—remain valid.
  2. For `T^μ_ν = diag(-T₀, T₁, T₂, T₂)` lowered by `g` (`T_{00} = T₀`), the true Levi-Civita divergence (`k = 0`) is `-(∂_t T₀ + (ȧ/a)(3 T₀ + T₁ + 2 T₂))` and the true `(0, 0)` Einstein equation is `3 (ȧ/a)² - 1/(r² a²) - κ T₀ = 0`. The paper's `` (L183) and `` (L190) correspond to replacing `T₀` by `½ a(t)² T₀` (`T_{00} = ½ a² T₀`). With the corrected identification `T₀^{true}(t, r) = ½ a(t)² T₀^{paper}(t, r) = (-k₁² + 3 r²) / (κ r² (C₂ k₁ + t)²)`, the metric `a(t) = (C₂ k₁ + t)/k₁` and `(T₀^{true}, T₁, T₂)` solve the true intrinsic Einstein and Levi-Civita conservation equations simultaneously **and** satisfy the Weak Energy Condition globally on the open outer region `2 r² > k₁²` (`T₀ + T₁ = 2/(κ(C₂ k₁ + t)²) > 0`, `T₀ + T₂ = (2 r² - k₁²)/(κ r² (C₂ k₁ + t)²) ≥ 0`).
- **Lean verification**: `flrw_divBilin_eq_true`, `flrw_divBilin_scaled_T0_eq_paperDivT`, `flrw_einstein_eq_kappa_stress_iff`, `flrwPaperSol_solves_paper_system`, `flrwPaperSol_violates_wec`, `flrwTrueSol_einsteinOp_eq`, `flrwTrueSol_divBilin_eq_zero`, `flrwTrueSol_selfConsistent_wec_model` (`ExoticFLRWMatter.lean`); counterexamples and repair witnesses `flrw_perfectFluid_mixed_index_erratum`, `flrw_paperDivT_vs_true_divBilin_erratum`, `flrw_paperE00_and_wec_erratum` (`Errata.lean`).

---

### 4. Non-disjointness of `r < k₁` and `3 r² > k₁²`, and `t < 0` sign of `T₀ + T₁` (Sec. 5, L289–292)

- **Source statement**: Lines 289–292 state that `T₀ > 0` holds for `3 r² > k₁²`, that `T₀ + T₁` is positive everywhere for `√2 < C₂ < √6` and `r < k₁`, and that *"that is inconsistent with the positivity condition on the density above."*
- **Formalization note**: Factoring the numerator of `T₀ + T₁` yields
  `T₀ + T₁ = ((k₁² - r²)(t + C₂ k₁)² + 2 k₁² (3 r² - k₁²)) / (κ r² (C₂ k₁ + t)⁴)`.
  1. The region `r < k₁` is **not** disjoint from `3 r² > k₁²`: on the nonempty spherical shell `k₁ / √3 < r < k₁` (e.g., `r = 4/5` at `k₁ = 1, C₂ = 2`), **both** `T₀ > 0` and `T₀ + T₁ > 0` hold for every `t ≠ -C₂ k₁`.
  2. While `T₀ + T₁ > 0` does hold for `t ≥ 0` under `√2 < C₂ < √6` and `r < k₁`, when `3 r² < k₁²` and `t < 0` approaches `-C₂ k₁` (e.g., `k = K = k₁ = κ = 1`, `C₂ = 2`, `r = 1/2`, `t = -19/10`), `T₀ + T₁ < 0` inside `√2 < C₂ < √6` and `0 < r < k₁`. (The true global obstruction to WEC for `flrwPaperSol` is instead `T₀ + T₂ < 0`.)
- **Lean verification**: `flrwPaperSol_T0_add_T1`, `flrwPaperSolT0_pos_iff`, `flrwPaperSol_T0_add_T1_pos_of_nonneg_time`, `flrwPaperSol_violates_wec` (`ExoticFLRWMatter.lean`); witness `flrwPaperSol_T0_add_T1_erratum` (`Errata.lean`).

---

### 5. Exterior `(t, r)` pullback of the Exotic Kruskal metric (Sec. 6, ``, L333)

- **Source statement**: Rewriting `(16 G² m² / b) (-dT² + dR²) + r² dΩ²` in exterior Schwarzschild coordinates `(t, r)` (`r > 2 G m`), line 333 displays
  `g_{tt} = (r e^{r/(2Gm)} / (G m b)) (2 G m / r - 1)` and
  `g_{rr} = -(r e^{r/(2Gm)} / (G m b)) · (1/8) (32 m² r^{-1} + 12 m + r) (2 G m / r - 1)^{-1}`.
- **Formalization note**: Differentiating `T = √(r/(2Gm) - 1) e^{r/(4Gm)} sinh(t/(4Gm))` and `R = √(r/(2Gm) - 1) e^{r/(4Gm)} cosh(t/(4Gm))` yields `-dT² + dR² = ((2Gm - r) dt² + r² dr² / (r - 2Gm)) e^{r/(2Gm)} / (32 G³ m³)`. Multiplying by `16 G² m² / b` gives
  `g_{tt} = (r e^{r/(2Gm)} / (G m b)) · ½ (2 G m / r - 1)` and
  `g_{rr} = -(r e^{r/(2Gm)} / (G m b)) · ½ (2 G m / r - 1)^{-1} = r² e^{r/(2Gm)} / (2 G m b (r - 2 G m))`.
  The displayed formula omits a factor of `1/2` in `g_{tt}` and introduces a spurious `(1/8)(32 m² r^{-1} + 12 m + r)` factor in `g_{rr}` (note also that Sec. 6 uses upper-case `M` on L303–328 and lower-case `m` in L333).
- **Lean verification**: `originalKruskal_pullback_eq_schwarzschild`, `exoticKruskal_pullback_eq`, `exoticKruskal_pullback_ne_paper_eq333` (`ExoticKruskal.lean`); `kruskal_exterior_pullback_erratum` (`Errata.lean`).

---

### 6. Missing square root in the Barriola–Vilenkin coordinate transformation (Sec. 7, ``, L361–364)

- **Source statement**: Starting from `ds² = f(t) g_n (-dt² + dr²) + r² dΩ²` (L358), lines 361–364 write `t̄ = g_n ∫ f(t') dt'`, `r̄ = f(t̄) g_n r`, and deduce `ds² = -dt̄² + dr̄² + (r̄ / (f(t̄) g_n))² dΩ²`.
- **Formalization note**: Since `dt̄²` and `dr̄²` scale quadratically with the Jacobian, transforming `f(t) g_n (-dt² + dr²)` to `-dt̄² + dr̄²` for constant `f(t) = f₀` requires the square-root rescaling `t̄ = √(f₀ g_n) t`, `r̄ = √(f₀ g_n) r` (giving Barriola–Vilenkin deficit `1 - Δ = (f₀ g_n)^{-1}`). Without the square root, `-dt̄² + dr̄²` leaves an extra factor `f g_n` even when `f` is constant, plus `dt dr` cross terms when `f' ≠ 0`.
- **Lean verification**: `barriolaVilenkin_pullback_eq`, `unrootedSurfaceAnsatz_pullback_eq` (`ConformalSurfaceModel.lean`); witness at `f ≡ 2, g_n = 1` in `conformalSurf_barriolaVilenkin_erratum` (`Errata.lean`).

---

### 7. Asymptotic limit of scalar curvature as `r → ∞` (Sec. 8, L376)

- **Source statement**: After computing `R = (2 g_n f(t)³ - r² f'(t)² + r² f(t) f''(t) - 2 f(t)²) / (g_n r² f(t)³)` (L375), line 376 states *"The curvature vanishes as `r → ∞`, and is singular at `r = 0`."*
- **Formalization note**: At fixed `t`, as `r → ∞`, the `r^{-2}` terms drop out and `R(t, r) → (f(t) f''(t) - f'(t)²) / (g_n f(t)³)`. Thus `R(t, r) → 0` holds when `f f'' - (f')² = 0`—in particular once the Einstein equations force `f` to be constant—rather than for arbitrary non-constant `f(t)` (e.g. `f(t) = t² + 1` at `t = 0` has `R(0, r) → 2 / g_n`).
- **Lean verification**: `conformalSurf_scalarCurvature_tendsto_atTop`, `conformalSurf_scalarCurvature_tendsto_zero` (`ConformalSurfaceModel.lean`); counterexample at `f(t) = t² + 1` in `conformalSurf_scalarCurvature_asymptotic_erratum` (`Errata.lean`).

---

### 8. Typo `b` for `g_n` and off-diagonal constraint in the conformal surface Einstein equations (Sec. 8, L386)

- **Source statement**: Line 386 displays the angular Einstein equation as `-κ r² T₂(t, r) + r² (∂_t f)² / (2 b f(t)³) - r² (∂_t² f) / (2 b f(t)²) = 0`, where `b` does not otherwise appear in the section.
- **Formalization note**: Direct evaluation of the intrinsic mixed Einstein operator `einsteinOp` shows the denominator constant is `2 g_n`, not `2 b`, and that the off-diagonal `(0, 1)` mixed Einstein component forces `f'(t) = 0` on any connected solution with diagonal stress-energy `eq:T_FLRW` (independently confirming that `f(t)` is constant before applying conservation).
- **Lean verification**: `conformalSurfOn_einsteinOp_22`, `conformalSurfOn_einstein_iff` (`ConformalSurfaceModel.lean`); `(2, 2)` component witness at `f(t) = t + 1, g_n = 1, b = 2` in `conformalSurf_einstein_T2_typo_erratum` (`Errata.lean`).

---

### 9. Omitted `+ p g_{ab}` term in the anisotropic fluid decomposition (Sec. 8, L405, L414)

- **Source statement**: Line 405 writes `T_{ab} = (ρ + p) u_a u_b + π_{ab}` with `π_{ab} = √3 S (c_a c_b - ⅓ (u_a u_b + g_{ab}))`, and line 414 reports `T_0^0 = ρ`, `T_1^1 = p + (2/√3) S`, `T_2^2 = p - (1/√3) S`.
- **Formalization note**: Recovering line 414 requires the standard anisotropic fluid decomposition `T_{ab} = (ρ + p) u_a u_b + p g_{ab} + π_{ab}` (missing `+ p g_{ab}` in L405); without `+ p g_{ab}`, `T^2_2 = -(1/√3) S`, so `T^2_2 = 0` would imply `S = 0` instead of `S = √3 p` (L417). Note also that in the `(-, +, +, +)` metric signature of this section, the mixed component `T^0_0` equals `-ρ` (matching `-T₀` in ``), with line 414 writing `ρ` for `-T^0_0`.
- **Lean verification**: `anisotropicFluidMixed_diag` (`AnisotropicFluidHalo.lean`); counterexample at `F = 1, r = 1, θ = π/2, ρ = 1, p = 1, S = √3` in `conformalSurf_anisotropic_fluid_erratum` (`Errata.lean`).

---

### 10. Exponents in the displayed `β`-model, NFW profile, and `fig:ModelComparison` (Sec. 8, L428–430, Figure 2)

- **Source statement**: Line 428 writes `ρ(r) = ρ₀ (1 + (r / r_c))^{-3β/2}`, and lines 429–430 write `"Navarro-Frenk-White (MFW)"` with `ρ(r) = ρ₀ {(r / r_c) (1 + r / r_c)^{-2}}`, plotted alongside the singular isothermal sphere `r^{-2}` in Figure 2 (``).
- **Formalization note**: Comparing Figure 2 (``) in `MetricsonEndPeriodicManifolds.tex` against standard extragalactic profiles clarifies three distinct formulas:
  1. **Isothermal sphere & `β`-model (`L428`)**: In Figure 2 (``), `Here` (`K/r²`, slope `-2`), `β = 0.35`, and `β = 0.8` match the standard `β`-model `ρ₀ (1 + (r / r_c)²)^{-3β/2}` (`r_c = 1`), whose large-`r` log-log slope is `-3β` (`-1.05 > -2` for `β = 0.35` and `-2.4 < -2` for `β = 0.8`). Omitting the inner square on `(r / r_c)²` in L428 gives asymptotic slope `-3β / 2` (`-1.2 > -2` at `β = 0.8`), inverting the plotted ordering relative to `r^{-2}`.
  2. **NFW profile (`L430` vs. standard NFW vs. Figure 2)**: The standard NFW profile `ρ₀ (r / r_c)^{-1} (1 + r / r_c)^{-2}` has inner cusp slope `-1` as `r → 0⁺` and outer slope `-3` as `r → ∞` (`~8.3 × 10^{-4}` at `r = 10` and `~10^{-6}` at `r = 100` for `ρ₀ = r_c = 1`). The red `Navarro-Frenk-White` curve drawn in Figure 2 (``) instead decays with outer slope `-4` (matching `(r / r_c)^{-2} (1 + r / r_c)^{-2}`, passing near `0.25` at `r = 1` and `10^{-8}` at `r = 100`), while the formula printed in L430 omits the negative exponent altogether (`(r / r_c)(1 + r / r_c)^{-2}`, outer slope `-1` and `→ 0` as `r → 0⁺`). (In addition, L429 prints the parenthetical acronym as `MFW`.)
- **Lean verification**: `isothermalDensity_log_slope`, `betaModelDensity_log_slope`, `betaModel_brackets_isothermal`, `nfwDensity_log_slope_atTop`, `nfwDensity_log_slope_nhdsGT_zero` (`AnisotropicFluidHalo.lean`); comparison theorem `halo_profiles_slope_erratum` (`Errata.lean`).
