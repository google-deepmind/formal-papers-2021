module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej,
   "Boussinesq's equations for (2+1)-dimensional gravity-surface waves in an ideal fluid model",
   arXiv:2108.11150, https://arxiv.org/abs/2108.11150, DOI:
   https://doi.org/10.1007/s11071-022-07385-8. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11150.SmoothCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dimensional and Dimensionless Euler Water-Wave Equations and Surface Tension Scaling

This module formalizes the three-dimensional irrotational ideal-fluid water-wave equations in
dimensional and dimensionless variables, the exact mean-curvature surface-tension operator and its
explicit second-derivative form, dimensionless coordinate and field scaling equivalences, concrete
counterexamples documenting sign and anisotropy misprints in the printed surface-tension formulas,
and right-neighborhood asymptotic Taylor remainder bounds across all parameter regimes of
`arXiv:2108.11150v3` (Anna Karczewska and Piotr Rozmej, *Boussinesq's equations for
(2+1)-dimensional surface gravity waves in an ideal fluid model*).

## Main declarations

- `dimMeanCurvatureDiv`, `dimMeanCurvatureDiv_eq`,
  `dimSurfaceTensionPressure`, `dimSurfaceTensionST`,
  `psurf_rhs_sign_counterexample`: capillary mean-curvature divergence, exact
  second-derivative formulas, and smooth counterexample for the `+T` sign in ``.
- `dimLaplaceRes`, `dimKinematicRes`, `dimDynamicRes`,
  `dimBottomRes`: dimensional Euler equations in the volume, at `z = H + η`, and `z = h`.
- `alphaParam`, `betaParam`, `gammaParam`, `deltaParam`,
  `bondNumber`, `dimEta`, `dimPhi`, `dimBottom`:
  dimensionless parameters and `C^∞`-preserving dimensional lifts.
- `scaledSurfaceTensionExact`, `scaledSurfaceTensionPaper`,
  `scaledSurfaceTensionApprox`, `stt_misprint_counterexample`: exact, printed,
  and leading-order scaled surface tension, plus smooth anisotropic counterexample (`β ≠ γ`).
- `scaledLaplaceRes`, `scaledKinematicRes`, `scaledDynamicRes`,
  `scaledDynamicApproxSTRes`, `scaledBottomRes`: dimensionless Euler equations
  and exact zero-residual equivalences with the dimensional system.
- `rpow_neg_three_halves_sub_linear_isBigO_case12`,
  `scaledSurfaceTensionExact_sub_approx_isBigO_case12`,
  `scaledSurfaceTensionExact_sub_approx_isBigO_case3`,
  `scaledSurfaceTensionExact_sub_approx_isBigO_case4`: asymptotic `IsBigO` remainder
  estimates on `𝓝[>] (0 : ℝ)` across Cases 1–4.

## Source correspondence

- `main.tex`:
  - Section 2 (``, ``–``, ``):
    `dimLaplaceRes`, `dimKinematicRes`, `dimDynamicRes`,
    `dimBottomRes`, `dimMeanCurvatureDiv`,
    `dimSurfaceTensionPressure`, `dimSurfaceTensionPressure_eq`.
  - Section 2 (``, ``–``, ``):
    `alphaParam`, `betaParam`, `gammaParam`, `deltaParam`,
    `bondNumber`, `dimEta`, `dimPhi`, `dimBottom`,
    `scaledLaplaceRes`, `scaledKinematicRes`, `scaledDynamicRes`,
    `scaledBottomRes`, `dimLaplaceRes_eq_zero_iff`,
    `dimKinematicRes_eq_zero_iff`, `dimDynamicRes_eq_zero_iff`,
    `dimBottomRes_eq_zero_iff`.
  - Section 5.1 (``): `scaledDynamicApproxSTRes`,
    `scaledDynamicApproxSTRes_eq`.
  - Appendix A (``, ``, ``, ``):
    `dimSurfaceTensionST`, `dimSurfaceTensionST_eq`,
    `dimSurfaceTensionST_dimEta`, `scaledSurfaceTensionExact`,
    `scaledSurfaceTensionApprox`,
    `rpow_neg_three_halves_sub_linear_isBigO_case12`,
    `scaledSurfaceTensionExact_sub_approx_isBigO_case12`,
    `scaledSurfaceTensionExact_sub_approx_isBigO_case3`,
    `scaledSurfaceTensionExact_sub_approx_isBigO_case4`.

## Formalization Notes

- In `` (Section 2, line 89), the middle divergence expression carries `-T` whereas
  the expanded right-hand fraction omits the minus sign (`+T`); Appendix A `` restores
  `-T / ρ`. `dimSurfaceTensionPressure` formalizes `-T ∇ · (∇η / √(1 + |∇η|²))` and
  `psurf_rhs_sign_counterexample` exhibits the discrepancy on `η(x, y, t) = x ^ 2`.
- In `` (Section 2, line 112) and `` (Appendix A, lines 517–518), the first
  numerator group is printed as `β (1 + α² β η_y²) η_xx` instead of `β (1 + α² γ η_y²) η_xx`
  coming from `η_y² = α² γ η̃_ỹ²`. Both are formalized as `scaledSurfaceTensionExact` and
  `scaledSurfaceTensionPaper`, separated for `β ≠ γ` by
  `stt_misprint_counterexample`, and shown to share the leading-order truncation
  `scaledSurfaceTensionApprox`.
-/

@[expose] public section

namespace Papers.arxiv_2108_11150

open Asymptotics Filter Topology

/-! ### Dimensional Mean-Curvature Divergence, Surface Tension, and Euler Residuals -/

private lemma rpow_three_halves_eq_pow_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = Real.sqrt u ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

private lemma partialX_coordX_apply (x y t : ℝ) : partialX (fun x' _ _ ↦ x') x y t = 1 := by
  rw [partialX_apply]; exact deriv_id x

private lemma partialY_coordY_apply (x y t : ℝ) : partialY (fun _ y' _ ↦ y') x y t = 1 := by
  rw [partialY_apply]; exact deriv_id y

private lemma deriv_div_sqrt_one_add_sq {u v : ℝ → ℝ} {x u' v' : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    deriv (fun s ↦ u s / Real.sqrt (1 + u s ^ 2 + v s ^ 2)) x =
      ((1 + v x ^ 2) * u' - u x * v x * v') / (1 + u x ^ 2 + v x ^ 2) ^ ((3 : ℝ) / 2) := by
  set w : ℝ → ℝ := fun s ↦ 1 + u s ^ 2 + v s ^ 2
  have hw_pos : 0 < w x := by dsimp [w]; positivity
  have hsqrt_pos : 0 < Real.sqrt (w x) := Real.sqrt_pos.mpr hw_pos
  have hu2 : HasDerivAt (fun s ↦ u s ^ 2) (u' * u x + u x * u') x := by
    simpa only [sq] using hu.fun_mul hu
  have hv2 : HasDerivAt (fun s ↦ v s ^ 2) (v' * v x + v x * v') x := by
    simpa only [sq] using hv.fun_mul hv
  have hw : HasDerivAt w ((u' * u x + u x * u') + (v' * v x + v x * v')) x :=
    (hu2.const_add 1).add hv2
  have hsqrt := HasDerivAt.sqrt hw hw_pos.ne'
  have hquot := (hu.fun_div hsqrt hsqrt_pos.ne').deriv
  change deriv (fun s ↦ u s / Real.sqrt (w s)) x = _
  rw [hquot, rpow_three_halves_eq_pow_sqrt hw_pos.le]
  have hsq : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt hw_pos.le
  field_simp [hsqrt_pos.ne']; rw [hsq]; dsimp [w]; ring

/-- True two-dimensional capillary mean-curvature divergence
`∂_x (η_x / √(1 + η_x² + η_y²)) + ∂_y (η_y / √(1 + η_x² + η_y²))`
(``, ``). -/
noncomputable def dimMeanCurvatureDiv (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialX (fun x' y' t' ↦
    partialX η x' y' t' / Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t +
  partialY (fun x' y' t' ↦
    partialY η x' y' t' / Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t
theorem dimMeanCurvatureDiv_def (η : ℝ → ℝ → ℝ → ℝ) :
    dimMeanCurvatureDiv η = fun x y t ↦
      partialX (fun x' y' t' ↦ partialX η x' y' t' /
        Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t +
      partialY (fun x' y' t' ↦ partialY η x' y' t' /
        Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t := rfl
@[simp, grind =] theorem dimMeanCurvatureDiv_apply (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimMeanCurvatureDiv η x y t =
      partialX (fun x' y' t' ↦ partialX η x' y' t' /
        Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t +
      partialY (fun x' y' t' ↦ partialY η x' y' t' /
        Real.sqrt (1 + partialX η x' y' t' ^ 2 + partialY η x' y' t' ^ 2)) x y t := rfl

/-- Explicit second-derivative evaluation of `dimMeanCurvatureDiv` for `IsSmooth3 η`. -/
theorem dimMeanCurvatureDiv_eq {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimMeanCurvatureDiv η x y t =
      ((1 + partialY η x y t ^ 2) * partialX (partialX η) x y t +
        (1 + partialX η x y t ^ 2) * partialY (partialY η) x y t -
        2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + partialX η x y t ^ 2 + partialY η x y t ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [dimMeanCurvatureDiv_apply, partialX_apply, partialY_apply]
  have hx := deriv_div_sqrt_one_add_sq (hη.partialX.hasDerivAt_x x y t)
    (hη.partialY.hasDerivAt_x x y t)
  have hcomm : partialY (partialX η) x y t = partialX (partialY η) x y t :=
    congr_fun (congr_fun (congr_fun (partialX_partialY_comm hη).symm x) y) t
  have hpx_y : HasDerivAt (fun y' ↦ partialX η x y' t) (partialX (partialY η) x y t) y := by
    rw [← hcomm]; exact hη.partialX.hasDerivAt_y x y t
  have hy := deriv_div_sqrt_one_add_sq (hη.partialY.hasDerivAt_y x y t) hpx_y
  have heq_y : (fun y' ↦ partialY η x y' t /
      Real.sqrt (1 + partialX η x y' t ^ 2 + partialY η x y' t ^ 2)) =
    (fun y' ↦ partialY η x y' t /
      Real.sqrt (1 + partialY η x y' t ^ 2 + partialX η x y' t ^ 2)) := by ext y'; ring_nf
  have hden : 1 + partialY η x y t ^ 2 + partialX η x y t ^ 2 =
      1 + partialX η x y t ^ 2 + partialY η x y t ^ 2 := by ring
  rw [hx, heq_y, hy, hden]; ring

/-- Dimensional surface-tension pressure `p_s = -T ∇ · (∇η / √(1 + |∇η|²))` (``). -/
noncomputable def dimSurfaceTensionPressure (T : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -T * dimMeanCurvatureDiv η x y t
theorem dimSurfaceTensionPressure_def (T : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimSurfaceTensionPressure T η = fun x y t ↦ -T * dimMeanCurvatureDiv η x y t := rfl
@[simp, grind =] theorem dimSurfaceTensionPressure_apply
    (T : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimSurfaceTensionPressure T η x y t = -T * dimMeanCurvatureDiv η x y t := rfl

/-- Explicit second-derivative formula for `dimSurfaceTensionPressure` on smooth profiles. -/
theorem dimSurfaceTensionPressure_eq
    (T : ℝ) {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimSurfaceTensionPressure T η x y t =
      -T * (((1 + partialY η x y t ^ 2) * partialX (partialX η) x y t +
        (1 + partialX η x y t ^ 2) * partialY (partialY η) x y t -
        2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + partialX η x y t ^ 2 + partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [dimSurfaceTensionPressure_apply, dimMeanCurvatureDiv_eq hη]

/-- On the smooth profile `η(x, y, t) = x ^ 2` with `0 < T`, `dimSurfaceTensionPressure` differs at
`(0, 0, 0)` from the `+T` right-hand side printed in ``. -/
theorem psurf_rhs_sign_counterexample {T : ℝ} (hT : 0 < T) :
    let η : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
    IsSmooth3 η ∧
      dimSurfaceTensionPressure T η 0 0 0 ≠
        T * (((1 + partialY η 0 0 0 ^ 2) * partialX (partialX η) 0 0 0 +
          (1 + partialX η 0 0 0 ^ 2) * partialY (partialY η) 0 0 0 -
          2 * partialX η 0 0 0 * partialY η 0 0 0 * partialX (partialY η) 0 0 0) /
          (1 + partialX η 0 0 0 ^ 2 + partialY η 0 0 0 ^ 2) ^ ((3 : ℝ) / 2)) := by
  dsimp only; set η : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x ^ 2
  have hη : IsSmooth3 η := isSmooth3_coordX.pow 2
  refine ⟨hη, ?_⟩
  rw [dimSurfaceTensionPressure_eq T hη]
  have hx1 : partialX η = fun x _ _ ↦ 2 * x := by
    ext x y t; rw [partialX_sq_apply isSmooth3_coordX, partialX_coordX_apply]; ring
  have hx2 : partialX (partialX η) 0 0 0 = 2 := by
    rw [hx1, partialX_const_mul_apply, partialX_coordX_apply]; ring
  have hy1 : partialY η = fun _ _ _ ↦ 0 := by ext x y t; exact partialY_const_apply (x ^ 2) x y t
  have hx0 : partialX η 0 0 0 = 0 := by rw [hx1]; ring
  have hy0 : partialY η 0 0 0 = 0 := by rw [hy1]
  have hy2 : partialY (partialY η) 0 0 0 = 0 := by rw [hy1]; simp
  have hxy : partialX (partialY η) 0 0 0 = 0 := by rw [hy1]; simp
  rw [hx0, hy0, hx2, hy2, hxy]; norm_num; linarith

/-- Dimensional dynamic surface-tension term `ST = -(T / ρ) ∇ · (∇η / √(1 + |∇η|²))`
(``). -/
noncomputable def dimSurfaceTensionST (T ρ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -(T / ρ) * dimMeanCurvatureDiv η x y t
theorem dimSurfaceTensionST_def (T ρ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimSurfaceTensionST T ρ η = fun x y t ↦ -(T / ρ) * dimMeanCurvatureDiv η x y t := rfl
@[simp, grind =] theorem dimSurfaceTensionST_apply
    (T ρ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimSurfaceTensionST T ρ η x y t = -(T / ρ) * dimMeanCurvatureDiv η x y t := rfl

/-- Dividing `dimSurfaceTensionPressure` by `0 < ρ` gives `dimSurfaceTensionST` (`p_s / ρ = ST`). -/
theorem dimSurfaceTensionPressure_div_rho
    (T : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimSurfaceTensionPressure T η x y t / ρ = dimSurfaceTensionST T ρ η x y t := by
  rw [dimSurfaceTensionPressure_apply, dimSurfaceTensionST_apply]; field_simp [hρ.ne']

/-- Explicit second-derivative formula for `dimSurfaceTensionST` (``). -/
theorem dimSurfaceTensionST_eq
    (T ρ : ℝ) {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimSurfaceTensionST T ρ η x y t =
      -(T / ρ) * (((1 + partialY η x y t ^ 2) * partialX (partialX η) x y t +
        (1 + partialX η x y t ^ 2) * partialY (partialY η) x y t -
        2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + partialX η x y t ^ 2 + partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [dimSurfaceTensionST_apply, dimMeanCurvatureDiv_eq hη]

/-- Dimensional Laplace residual `φ_xx + φ_yy + φ_zz` in the fluid volume (``). -/
noncomputable def dimLaplaceRes (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partial4X (partial4X φ) x y z t + partial4Y (partial4Y φ) x y z t +
    partial4Z (partial4Z φ) x y z t
theorem dimLaplaceRes_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    dimLaplaceRes φ = fun x y z t ↦
      partial4X (partial4X φ) x y z t + partial4Y (partial4Y φ) x y z t +
        partial4Z (partial4Z φ) x y z t := rfl
@[simp, grind =] theorem dimLaplaceRes_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    dimLaplaceRes φ x y z t =
      partial4X (partial4X φ) x y z t + partial4Y (partial4Y φ) x y z t +
        partial4Z (partial4Z φ) x y z t := rfl

/-- Dimensional kinematic free-surface residual `φ_z - (η_x φ_x + η_y φ_y + η_t)` at `z = H + η`
(``). -/
noncomputable def dimKinematicRes (H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4Z φ x y (H + η x y t) t - (partialX η x y t * partial4X φ x y (H + η x y t) t +
    partialY η x y t * partial4Y φ x y (H + η x y t) t + partialT η x y t)
theorem dimKinematicRes_def (H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimKinematicRes H φ η = fun x y t ↦
      partial4Z φ x y (H + η x y t) t - (partialX η x y t * partial4X φ x y (H + η x y t) t +
        partialY η x y t * partial4Y φ x y (H + η x y t) t + partialT η x y t) := rfl
@[simp, grind =] theorem dimKinematicRes_apply (H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimKinematicRes H φ η x y t =
      partial4Z φ x y (H + η x y t) t - (partialX η x y t * partial4X φ x y (H + η x y t) t +
        partialY η x y t * partial4Y φ x y (H + η x y t) t + partialT η x y t) := rfl

/-- Dimensional dynamic free-surface residual `φ_t + (1/2)|∇φ|² + g η + p_s / ρ` at `z = H + η`
(``). -/
noncomputable def dimDynamicRes (g ρ T H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4T φ x y (H + η x y t) t + (1 / 2) * (partial4X φ x y (H + η x y t) t ^ 2 +
    partial4Y φ x y (H + η x y t) t ^ 2 + partial4Z φ x y (H + η x y t) t ^ 2) +
    g * η x y t + dimSurfaceTensionPressure T η x y t / ρ
theorem dimDynamicRes_def (g ρ T H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimDynamicRes g ρ T H φ η = fun x y t ↦
      partial4T φ x y (H + η x y t) t + (1 / 2) * (partial4X φ x y (H + η x y t) t ^ 2 +
        partial4Y φ x y (H + η x y t) t ^ 2 + partial4Z φ x y (H + η x y t) t ^ 2) +
        g * η x y t + dimSurfaceTensionPressure T η x y t / ρ := rfl
@[simp, grind =] theorem dimDynamicRes_apply (g ρ T H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimDynamicRes g ρ T H φ η x y t =
      partial4T φ x y (H + η x y t) t + (1 / 2) * (partial4X φ x y (H + η x y t) t ^ 2 +
        partial4Y φ x y (H + η x y t) t ^ 2 + partial4Z φ x y (H + η x y t) t ^ 2) +
        g * η x y t + dimSurfaceTensionPressure T η x y t / ρ := rfl

/-- Dimensional impenetrable-bottom residual `φ_z - h_x φ_x - h_y φ_y` at `z = h(x, y)`
(``). -/
noncomputable def dimBottomRes (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4Z φ x y (h x y) t -
    partial2X h x y * partial4X φ x y (h x y) t - partial2Y h x y * partial4Y φ x y (h x y) t
theorem dimBottomRes_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    dimBottomRes φ h = fun x y t ↦ partial4Z φ x y (h x y) t -
      partial2X h x y * partial4X φ x y (h x y) t -
      partial2Y h x y * partial4Y φ x y (h x y) t := rfl
@[simp, grind =] theorem dimBottomRes_apply (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimBottomRes φ h x y t = partial4Z φ x y (h x y) t -
      partial2X h x y * partial4X φ x y (h x y) t -
      partial2Y h x y * partial4Y φ x y (h x y) t := rfl

/-! ### Dimensionless Parameters and Coordinate/Field Lifts -/

/-- Wave amplitude parameter `α = a / H` (``). -/
noncomputable def alphaParam (a H : ℝ) : ℝ := a / H
theorem alphaParam_def (a H : ℝ) : alphaParam a H = a / H := rfl
@[simp, grind =] theorem alphaParam_apply (a H : ℝ) : alphaParam a H = a / H := rfl

/-- Longitudinal dispersion parameter `β = (H / L) ^ 2` (``). -/
noncomputable def betaParam (H L : ℝ) : ℝ := (H / L) ^ 2
theorem betaParam_def (H L : ℝ) : betaParam H L = (H / L) ^ 2 := rfl
@[simp, grind =] theorem betaParam_apply (H L : ℝ) : betaParam H L = (H / L) ^ 2 := rfl

/-- Transverse dispersion parameter `γ = (H / l) ^ 2` (``). -/
noncomputable def gammaParam (H l : ℝ) : ℝ := (H / l) ^ 2
theorem gammaParam_def (H l : ℝ) : gammaParam H l = (H / l) ^ 2 := rfl
@[simp, grind =] theorem gammaParam_apply (H l : ℝ) : gammaParam H l = (H / l) ^ 2 := rfl

/-- Bottom-variation parameter `δ = a_h / H` (``). -/
noncomputable def deltaParam (ah H : ℝ) : ℝ := ah / H
theorem deltaParam_def (ah H : ℝ) : deltaParam ah H = ah / H := rfl
@[simp, grind =] theorem deltaParam_apply (ah H : ℝ) : deltaParam ah H = ah / H := rfl

/-- Dimensionless Bond number `τ = T / (ρ g H²)` (``, Appendix A). -/
noncomputable def bondNumber (T ρ g H : ℝ) : ℝ := T / (ρ * g * H ^ 2)
theorem bondNumber_def (T ρ g H : ℝ) : bondNumber T ρ g H = T / (ρ * g * H ^ 2) := rfl
@[simp, grind =] theorem bondNumber_apply (T ρ g H : ℝ) :
    bondNumber T ρ g H = T / (ρ * g * H ^ 2) := rfl

/-- Positivity of `alphaParam a H` for `0 < a` and `0 < H`. -/
theorem alphaParam_pos {a H : ℝ} (ha : 0 < a) (hH : 0 < H) : 0 < alphaParam a H := div_pos ha hH

/-- Positivity of `betaParam H L` for `0 < H` and `0 < L`. -/
theorem betaParam_pos {H L : ℝ} (hH : 0 < H) (hL : 0 < L) : 0 < betaParam H L :=
  pow_pos (div_pos hH hL) 2

/-- Positivity of `gammaParam H l` for `0 < H` and `0 < l`. -/
theorem gammaParam_pos {H l : ℝ} (hH : 0 < H) (hl : 0 < l) : 0 < gammaParam H l :=
  pow_pos (div_pos hH hl) 2

/-- Positivity of `bondNumber T ρ g H` for `0 < T`, `0 < ρ`, `0 < g`, and `0 < H`. -/
theorem bondNumber_pos {T ρ g H : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hg : 0 < g) (hH : 0 < H) :
    0 < bondNumber T ρ g H := by rw [bondNumber_apply]; positivity

/-- Dimensional surface profile `η(x, y, t) = a η̃(x / L, y / l, t / (L / √(g H)))`
(``). -/
noncomputable def dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  a * η (x / L) (y / l) (t / (L / Real.sqrt (g * H)))
theorem dimEta_def (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimEta a L l g H η = fun x y t ↦ a * η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := rfl
@[simp, grind =] theorem dimEta_apply (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimEta a L l g H η x y t = a * η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := rfl

/-- Dimensional velocity potential `(L (a / H) √(g H)) φ̃(x / L, y / l, z / H, t / (L / √(g H)))`
(``). -/
noncomputable def dimPhi (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  (L * (a / H) * Real.sqrt (g * H)) * φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H)))
theorem dimPhi_def (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    dimPhi a L l g H φ = fun x y z t ↦ (L * (a / H) * Real.sqrt (g * H)) *
      φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := rfl
@[simp, grind =] theorem dimPhi_apply (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    dimPhi a L l g H φ x y z t = (L * (a / H) * Real.sqrt (g * H)) *
      φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := rfl

/-- Dimensional bottom topography `h(x, y) = a_h h̃(x / L, y / l)` (`z̃ = δ h̃` in ``). -/
noncomputable def dimBottom (ah L l : ℝ) (h : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := ah * h (x / L) (y / l)
theorem dimBottom_def (ah L l : ℝ) (h : ℝ → ℝ → ℝ) :
    dimBottom ah L l h = fun x y ↦ ah * h (x / L) (y / l) := rfl
@[simp, grind =] theorem dimBottom_apply (ah L l : ℝ) (h : ℝ → ℝ → ℝ) (x y : ℝ) :
    dimBottom ah L l h x y = ah * h (x / L) (y / l) := rfl

private lemma inv_mul_eq_div_aux (s u : ℝ) : s⁻¹ * u = u / s := inv_mul_eq_div s u
private lemma time_scale_eq_div_aux (g H L t : ℝ) :
    Real.sqrt (g * H) / L * t = t / (L / Real.sqrt (g * H)) := by rw [div_div_eq_mul_div]; ring
private lemma dimEta_eq_scale (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    dimEta a L l g H η = fun x y t ↦ a * η (L⁻¹ * x) (l⁻¹ * y) ((Real.sqrt (g * H) / L) * t) := by
  ext x y t; rw [dimEta_apply, inv_mul_eq_div_aux, inv_mul_eq_div_aux, time_scale_eq_div_aux]
private lemma dimPhi_eq_scale (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    dimPhi a L l g H φ = fun x y z t ↦ (L * (a / H) * Real.sqrt (g * H)) *
      φ (L⁻¹ * x) (l⁻¹ * y) (H⁻¹ * z) ((Real.sqrt (g * H) / L) * t) := by
  ext x y z t
  rw [dimPhi_apply, inv_mul_eq_div_aux, inv_mul_eq_div_aux, inv_mul_eq_div_aux,
    time_scale_eq_div_aux]
private lemma dimBottom_eq_scale (ah L l : ℝ) (h : ℝ → ℝ → ℝ) :
    dimBottom ah L l h = fun x y ↦ ah * h (L⁻¹ * x) (l⁻¹ * y) := by
  ext x y; rw [dimBottom_apply, inv_mul_eq_div_aux, inv_mul_eq_div_aux]

/-- Dimensional lift `dimEta` preserves `IsSmooth3`. -/
theorem IsSmooth3.dimEta {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (a L l g H : ℝ) :
    IsSmooth3 (dimEta a L l g H η) := by
  rw [dimEta_eq_scale]; exact (hη.scale L⁻¹ l⁻¹ (Real.sqrt (g * H) / L)).const_mul a

/-- Dimensional lift `dimPhi` preserves `IsSmooth4`. -/
theorem IsSmooth4.dimPhi {φ : ℝ → ℝ → ℝ → ℝ → ℝ} (hφ : IsSmooth4 φ) (a L l g H : ℝ) :
    IsSmooth4 (dimPhi a L l g H φ) := by
  rw [dimPhi_eq_scale]
  exact (hφ.scale L⁻¹ l⁻¹ H⁻¹ (Real.sqrt (g * H) / L)).const_mul (L * (a / H) * Real.sqrt (g * H))

/-- Dimensional lift `dimBottom` preserves `IsSmooth2`. -/
theorem IsSmooth2.dimBottom {h : ℝ → ℝ → ℝ} (hh : IsSmooth2 h) (ah L l : ℝ) :
    IsSmooth2 (dimBottom ah L l h) := by
  rw [dimBottom_eq_scale]; exact (hh.scale L⁻¹ l⁻¹).const_mul ah

/-- Exact `x`-derivative scaling of `dimEta`. -/
theorem partialX_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialX (dimEta a L l g H η) = fun x y t ↦
      (a / L) * partialX η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimEta_eq_scale, partialX_const_mul, partialX_scale]; ext x y t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, time_scale_eq_div_aux g H L t]; ring

/-- Exact `y`-derivative scaling of `dimEta`. -/
theorem partialY_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialY (dimEta a L l g H η) = fun x y t ↦
      (a / l) * partialY η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimEta_eq_scale, partialY_const_mul, partialY_scale]; ext x y t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, time_scale_eq_div_aux g H L t]; ring

/-- Exact `t`-derivative scaling of `dimEta`. -/
theorem partialT_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialT (dimEta a L l g H η) = fun x y t ↦
      (a * Real.sqrt (g * H) / L) * partialT η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimEta_eq_scale, partialT_const_mul, partialT_scale]; ext x y t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, time_scale_eq_div_aux g H L t]; ring

/-- Exact second `x`-derivative scaling of `dimEta`. -/
theorem partialXX_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialX (partialX (dimEta a L l g H η)) = fun x y t ↦
      (a / L ^ 2) * partialX (partialX η) (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partialX (dimEta a L l g H η) = dimEta (a / L) L l g H (partialX η) := by
    rw [partialX_dimEta]; rfl
  rw [h1, partialX_dimEta]; ext x y t; ring

/-- Exact second `y`-derivative scaling of `dimEta`. -/
theorem partialYY_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialY (partialY (dimEta a L l g H η)) = fun x y t ↦
      (a / l ^ 2) * partialY (partialY η) (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partialY (dimEta a L l g H η) = dimEta (a / l) L l g H (partialY η) := by
    rw [partialY_dimEta]; rfl
  rw [h1, partialY_dimEta]; ext x y t; ring

/-- Exact mixed `xy`-derivative scaling of `dimEta`. -/
theorem partialXY_dimEta (a L l g H : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    partialX (partialY (dimEta a L l g H η)) = fun x y t ↦
      (a / (L * l)) * partialX (partialY η) (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partialY (dimEta a L l g H η) = dimEta (a / l) L l g H (partialY η) := by
    rw [partialY_dimEta]; rfl
  rw [h1, partialX_dimEta]; ext x y t; ring

/-- Exact `x`-derivative scaling of `dimPhi` for `0 < L`. -/
theorem partial4X_dimPhi (a : ℝ) {L : ℝ} (l g H : ℝ) (hL : 0 < L) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4X (dimPhi a L l g H φ) = fun x y z t ↦ (a * Real.sqrt (g * H) / H) *
      partial4X φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  rw [dimPhi_eq_scale, partial4X_const_mul, partial4X_scale]; ext x y z t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, inv_mul_eq_div_aux H z,
    time_scale_eq_div_aux g H L t]; field_simp [hL.ne']

/-- Exact `y`-derivative scaling of `dimPhi`. -/
theorem partial4Y_dimPhi (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Y (dimPhi a L l g H φ) = fun x y z t ↦ (L * a * Real.sqrt (g * H) / (H * l)) *
      partial4Y φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  rw [dimPhi_eq_scale, partial4Y_const_mul, partial4Y_scale]; ext x y z t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, inv_mul_eq_div_aux H z,
    time_scale_eq_div_aux g H L t]; ring

/-- Exact `z`-derivative scaling of `dimPhi`. -/
theorem partial4Z_dimPhi (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Z (dimPhi a L l g H φ) = fun x y z t ↦ (L * a * Real.sqrt (g * H) / H ^ 2) *
      partial4Z φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  rw [dimPhi_eq_scale, partial4Z_const_mul, partial4Z_scale]; ext x y z t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, inv_mul_eq_div_aux H z,
    time_scale_eq_div_aux g H L t]; ring

/-- Exact `t`-derivative scaling of `dimPhi` under positive physical scales (`(g a) φ̃_t̃`). -/
theorem partial4T_dimPhi (a : ℝ) {L : ℝ} (l : ℝ) {g H : ℝ}
    (hL : 0 < L) (hg : 0 < g) (hH : 0 < H) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4T (dimPhi a L l g H φ) = fun x y z t ↦
      (g * a) * partial4T φ (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  rw [dimPhi_eq_scale, partial4T_const_mul, partial4T_scale]; ext x y z t; dsimp only
  rw [inv_mul_eq_div_aux L x, inv_mul_eq_div_aux l y, inv_mul_eq_div_aux H z,
    time_scale_eq_div_aux g H L t]
  have hsq : Real.sqrt (g * H) ^ 2 = g * H := Real.sq_sqrt (by positivity)
  have hc : L * (a / H) * Real.sqrt (g * H) * (Real.sqrt (g * H) / L) = g * a := by
    calc L * (a / H) * Real.sqrt (g * H) * (Real.sqrt (g * H) / L)
        = (a / H) * Real.sqrt (g * H) ^ 2 * (L / L) := by ring
      _ = g * a := by rw [hsq]; field_simp [hL.ne', hH.ne']
  rw [← mul_assoc, hc]

/-- Exact second `x`-derivative scaling of `dimPhi` for `0 < L`. -/
theorem partial4XX_dimPhi (a : ℝ) {L : ℝ} (l g H : ℝ) (hL : 0 < L) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4X (partial4X (dimPhi a L l g H φ)) = fun x y z t ↦ (a * Real.sqrt (g * H) / (H * L)) *
      partial4X (partial4X φ) (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partial4X (dimPhi a L l g H φ) = dimPhi (a / L) L l g H (partial4X φ) := by
    rw [partial4X_dimPhi a l g H hL]; ext x y z t; rw [dimPhi_apply]; field_simp [hL.ne']
  rw [h1, partial4X_dimPhi (a / L) l g H hL]; ext x y z t; ring

/-- Exact second `y`-derivative scaling of `dimPhi`. -/
theorem partial4YY_dimPhi (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Y (partial4Y (dimPhi a L l g H φ)) = fun x y z t ↦
      (L * a * Real.sqrt (g * H) / (H * l ^ 2)) *
        partial4Y (partial4Y φ) (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partial4Y (dimPhi a L l g H φ) = dimPhi (a / l) L l g H (partial4Y φ) := by
    rw [partial4Y_dimPhi]; ext x y z t; rw [dimPhi_apply]; ring
  rw [h1, partial4Y_dimPhi]; ext x y z t; ring

/-- Exact second `z`-derivative scaling of `dimPhi`. -/
theorem partial4ZZ_dimPhi (a L l g H : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    partial4Z (partial4Z (dimPhi a L l g H φ)) = fun x y z t ↦ (L * a * Real.sqrt (g * H) / H ^ 3) *
      partial4Z (partial4Z φ) (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  have h1 : partial4Z (dimPhi a L l g H φ) = dimPhi (a / H) L l g H (partial4Z φ) := by
    rw [partial4Z_dimPhi]; ext x y z t; rw [dimPhi_apply]; ring
  rw [h1, partial4Z_dimPhi]; ext x y z t; ring

/-- Exact `x`-derivative scaling of `dimBottom`. -/
theorem partial2X_dimBottom (ah L l : ℝ) (h : ℝ → ℝ → ℝ) :
    partial2X (dimBottom ah L l h) = fun x y ↦ (ah / L) * partial2X h (x / L) (y / l) := by
  rw [dimBottom_eq_scale, partial2X_const_mul, partial2X_scale]
  ext x y; simp only [inv_mul_eq_div_aux]; ring

/-- Exact `y`-derivative scaling of `dimBottom`. -/
theorem partial2Y_dimBottom (ah L l : ℝ) (h : ℝ → ℝ → ℝ) :
    partial2Y (dimBottom ah L l h) = fun x y ↦ (ah / l) * partial2Y h (x / L) (y / l) := by
  rw [dimBottom_eq_scale, partial2Y_const_mul, partial2Y_scale]
  ext x y; simp only [inv_mul_eq_div_aux]; ring

/-! ### Dimensionless Surface Tension, Euler Residuals, and Exact Scaling Equivalences -/

/-- Exact dimensionless surface-tension term obtained by transforming `dimSurfaceTensionST` under
``, with exact first numerator group `β (1 + α² γ η_y²) η_xx`. -/
noncomputable def scaledSurfaceTensionExact
    (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -τ * ((β * (1 + α ^ 2 * γ * partialY η x y t ^ 2) * partialX (partialX η) x y t +
      γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
      2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
    (1 + α ^ 2 * β * partialX η x y t ^ 2 + α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2))
theorem scaledSurfaceTensionExact_def (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledSurfaceTensionExact τ α β γ η = fun x y t ↦
      -τ * ((β * (1 + α ^ 2 * γ * partialY η x y t ^ 2) * partialX (partialX η) x y t +
          γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
          2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + α ^ 2 * β * partialX η x y t ^ 2 +
          α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := rfl
@[simp, grind =] theorem scaledSurfaceTensionExact_apply
    (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledSurfaceTensionExact τ α β γ η x y t =
      -τ * ((β * (1 + α ^ 2 * γ * partialY η x y t ^ 2) * partialX (partialX η) x y t +
          γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
          2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + α ^ 2 * β * partialX η x y t ^ 2 +
          α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := rfl

/-- Dimensionless surface-tension expression printed in `` and ``, where the
first numerator group carries `α² β η_y²` in place of `α² γ η_y²`. -/
noncomputable def scaledSurfaceTensionPaper
    (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -τ * ((β * (1 + α ^ 2 * β * partialY η x y t ^ 2) * partialX (partialX η) x y t +
      γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
      2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
    (1 + α ^ 2 * β * partialX η x y t ^ 2 + α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2))
theorem scaledSurfaceTensionPaper_def (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledSurfaceTensionPaper τ α β γ η = fun x y t ↦
      -τ * ((β * (1 + α ^ 2 * β * partialY η x y t ^ 2) * partialX (partialX η) x y t +
          γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
          2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + α ^ 2 * β * partialX η x y t ^ 2 +
          α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := rfl
@[simp, grind =] theorem scaledSurfaceTensionPaper_apply
    (τ α β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledSurfaceTensionPaper τ α β γ η x y t =
      -τ * ((β * (1 + α ^ 2 * β * partialY η x y t ^ 2) * partialX (partialX η) x y t +
          γ * (1 + α ^ 2 * β * partialX η x y t ^ 2) * partialY (partialY η) x y t -
          2 * α ^ 2 * β * γ * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) /
        (1 + α ^ 2 * β * partialX η x y t ^ 2 +
          α ^ 2 * γ * partialY η x y t ^ 2) ^ ((3 : ℝ) / 2)) := rfl

/-- In the isotropic scaling case `β = γ` (`L = l`), `scaledSurfaceTensionPaper` coincides with
`scaledSurfaceTensionExact`. -/
theorem scaledSurfaceTensionPaper_eq_exact_of_eq
    (τ α β : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledSurfaceTensionPaper τ α β β η x y t = scaledSurfaceTensionExact τ α β β η x y t := rfl

/-- Leading-order dimensionless surface-tension approximation `ST = -τ (β η_xx + γ η_yy)`
(``, ``). -/
noncomputable def scaledSurfaceTensionApprox
    (τ β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  -τ * (β * partialX (partialX η) x y t + γ * partialY (partialY η) x y t)
theorem scaledSurfaceTensionApprox_def (τ β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledSurfaceTensionApprox τ β γ η = fun x y t ↦
      -τ * (β * partialX (partialX η) x y t + γ * partialY (partialY η) x y t) := rfl
@[simp, grind =] theorem scaledSurfaceTensionApprox_apply
    (τ β γ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledSurfaceTensionApprox τ β γ η x y t =
      -τ * (β * partialX (partialX η) x y t + γ * partialY (partialY η) x y t) := rfl

/-- On the smooth profile `η(x, y, t) = x ^ 2 + y`, whenever `0 < τ`, `0 < α`, `0 < β`, `0 < γ`,
and `β ≠ γ`, `scaledSurfaceTensionExact` differs at `(0, 0, 0)` from `scaledSurfaceTensionPaper`
(``, ``). -/
theorem stt_misprint_counterexample {τ α β γ : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β ≠ γ) :
    let η : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ x ^ 2 + y
    IsSmooth3 η ∧
      scaledSurfaceTensionExact τ α β γ η 0 0 0 ≠ scaledSurfaceTensionPaper τ α β γ η 0 0 0 := by
  dsimp only; set η : ℝ → ℝ → ℝ → ℝ := fun x y _ ↦ x ^ 2 + y
  refine ⟨(isSmooth3_coordX.pow 2).add isSmooth3_coordY, ?_⟩
  have hx1 : partialX η = fun x _ _ ↦ 2 * x := by
    ext x y t; have hcy : partialX (fun _ y' _ ↦ y') x y t = 0 := partialX_const_apply y x y t
    rw [partialX_add_apply (isSmooth3_coordX.pow 2) isSmooth3_coordY,
      partialX_sq_apply isSmooth3_coordX, partialX_coordX_apply, hcy]; ring
  have hy1 : partialY η = fun _ _ _ ↦ 1 := by
    ext x y t
    have hcx : partialY (fun x' _ _ ↦ x' ^ 2) x y t = 0 := partialY_const_apply (x ^ 2) x y t
    rw [partialY_add_apply (isSmooth3_coordX.pow 2) isSmooth3_coordY,
      hcx, partialY_coordY_apply]; ring
  have hx2 : partialX (partialX η) 0 0 0 = 2 := by
    rw [hx1, partialX_const_mul_apply, partialX_coordX_apply]; ring
  have hy2 : partialY (partialY η) 0 0 0 = 0 := by rw [hy1]; simp
  have hxy : partialX (partialY η) 0 0 0 = 0 := by rw [hy1]; simp
  have hx0 : partialX η 0 0 0 = 0 := by rw [hx1]; ring
  have hy0 : partialY η 0 0 0 = 1 := by rw [hy1]
  rw [scaledSurfaceTensionExact_apply, scaledSurfaceTensionPaper_apply, hx0, hy0, hx2, hy2, hxy]
  intro heq
  have hden_ne : (1 + α ^ 2 * β * 0 ^ 2 + α ^ 2 * γ * 1 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hden_ne] at heq
  have hfac : 0 < 2 * τ * β * α ^ 2 := by positivity
  exact hβγ (by nlinarith)

/-- Dimensionless Laplace residual `β φ_xx + γ φ_yy + φ_zz` (``). -/
noncomputable def scaledLaplaceRes (β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  β * partial4X (partial4X φ) x y z t + γ * partial4Y (partial4Y φ) x y z t +
    partial4Z (partial4Z φ) x y z t
theorem scaledLaplaceRes_def (β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    scaledLaplaceRes β γ φ = fun x y z t ↦ β * partial4X (partial4X φ) x y z t +
      γ * partial4Y (partial4Y φ) x y z t + partial4Z (partial4Z φ) x y z t := rfl
@[simp, grind =] theorem scaledLaplaceRes_apply
    (β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    scaledLaplaceRes β γ φ x y z t = β * partial4X (partial4X φ) x y z t +
      γ * partial4Y (partial4Y φ) x y z t + partial4Z (partial4Z φ) x y z t := rfl

/-- Dimensionless kinematic free-surface residual
`η_t + α (η_x φ_x + (γ / β) η_y φ_y) - (1 / β) φ_z` at `z = 1 + α η` (``). -/
noncomputable def scaledKinematicRes (α β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partialT η x y t + α * (partialX η x y t * partial4X φ x y (1 + α * η x y t) t +
    (γ / β) * partialY η x y t * partial4Y φ x y (1 + α * η x y t) t) -
    (1 / β) * partial4Z φ x y (1 + α * η x y t) t
theorem scaledKinematicRes_def (α β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledKinematicRes α β γ φ η = fun x y t ↦ partialT η x y t +
      α * (partialX η x y t * partial4X φ x y (1 + α * η x y t) t +
        (γ / β) * partialY η x y t * partial4Y φ x y (1 + α * η x y t) t) -
      (1 / β) * partial4Z φ x y (1 + α * η x y t) t := rfl
@[simp, grind =] theorem scaledKinematicRes_apply (α β γ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledKinematicRes α β γ φ η x y t = partialT η x y t +
      α * (partialX η x y t * partial4X φ x y (1 + α * η x y t) t +
        (γ / β) * partialY η x y t * partial4Y φ x y (1 + α * η x y t) t) -
      (1 / β) * partial4Z φ x y (1 + α * η x y t) t := rfl

/-- Dimensionless dynamic free-surface residual at `z = 1 + α η` with exact surface tension
`scaledSurfaceTensionExact` (``). -/
noncomputable def scaledDynamicRes (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4T φ x y (1 + α * η x y t) t + (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
    (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
    (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
    η x y t + scaledSurfaceTensionExact τ α β γ η x y t
theorem scaledDynamicRes_def (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledDynamicRes α β γ τ φ η = fun x y t ↦ partial4T φ x y (1 + α * η x y t) t +
      (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
        (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
        (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
      η x y t + scaledSurfaceTensionExact τ α β γ η x y t := rfl
@[simp, grind =] theorem scaledDynamicRes_apply (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledDynamicRes α β γ τ φ η x y t = partial4T φ x y (1 + α * η x y t) t +
      (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
        (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
        (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
      η x y t + scaledSurfaceTensionExact τ α β γ η x y t := rfl

/-- Dimensionless dynamic free-surface residual with leading-order surface tension
`scaledSurfaceTensionApprox` (``, Section 5.1, line 429). -/
noncomputable def scaledDynamicApproxSTRes (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4T φ x y (1 + α * η x y t) t + (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
    (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
    (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
    η x y t + scaledSurfaceTensionApprox τ β γ η x y t
theorem scaledDynamicApproxSTRes_def (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    scaledDynamicApproxSTRes α β γ τ φ η = fun x y t ↦ partial4T φ x y (1 + α * η x y t) t +
      (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
        (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
        (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
      η x y t + scaledSurfaceTensionApprox τ β γ η x y t := rfl
@[simp, grind =] theorem scaledDynamicApproxSTRes_apply (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledDynamicApproxSTRes α β γ τ φ η x y t = partial4T φ x y (1 + α * η x y t) t +
      (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
        (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
        (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
      η x y t + scaledSurfaceTensionApprox τ β γ η x y t := rfl

/-- Explicit expansion of `scaledDynamicApproxSTRes` matching `` at `z = 1 + α η`. -/
theorem scaledDynamicApproxSTRes_eq (α β γ τ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledDynamicApproxSTRes α β γ τ φ η x y t =
      partial4T φ x y (1 + α * η x y t) t + (1 / 2) * α * (partial4X φ x y (1 + α * η x y t) t ^ 2 +
        (γ / β) * partial4Y φ x y (1 + α * η x y t) t ^ 2 +
        (1 / β) * partial4Z φ x y (1 + α * η x y t) t ^ 2) +
      η x y t - τ * (β * partialX (partialX η) x y t + γ * partialY (partialY η) x y t) := by
  rw [scaledDynamicApproxSTRes_apply, scaledSurfaceTensionApprox_apply]; ring

/-- Dimensionless impenetrable-bottom residual `φ_z - β δ h_x φ_x - γ δ h_y φ_y` at `z = δ h`
(``). -/
noncomputable def scaledBottomRes (β γ δ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  partial4Z φ x y (δ * h x y) t - β * δ * partial2X h x y * partial4X φ x y (δ * h x y) t -
    γ * δ * partial2Y h x y * partial4Y φ x y (δ * h x y) t
theorem scaledBottomRes_def (β γ δ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    scaledBottomRes β γ δ φ h = fun x y t ↦ partial4Z φ x y (δ * h x y) t -
      β * δ * partial2X h x y * partial4X φ x y (δ * h x y) t -
      γ * δ * partial2Y h x y * partial4Y φ x y (δ * h x y) t := rfl
@[simp, grind =] theorem scaledBottomRes_apply (β γ δ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    scaledBottomRes β γ δ φ h x y t = partial4Z φ x y (δ * h x y) t -
      β * δ * partial2X h x y * partial4X φ x y (δ * h x y) t -
      γ * δ * partial2Y h x y * partial4Y φ x y (δ * h x y) t := rfl

/-- Exact scaling relation between `dimLaplaceRes` (``) and `scaledLaplaceRes`
(``). -/
theorem dimLaplaceRes_dimPhi {L l H : ℝ} (a g : ℝ) (hL : 0 < L) (hl : 0 < l) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    dimLaplaceRes (dimPhi a L l g H φ) x y z t = (L * a * Real.sqrt (g * H) / H ^ 3) *
      scaledLaplaceRes (betaParam H L) (gammaParam H l) φ
        (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) := by
  rw [dimLaplaceRes_apply, partial4XX_dimPhi a l g H hL, partial4YY_dimPhi, partial4ZZ_dimPhi,
    scaledLaplaceRes_apply, betaParam_apply, gammaParam_apply]
  dsimp only; field_simp [hL.ne', hl.ne', hH.ne']

/-- Equivalence of dimensional Laplace `` and dimensionless Laplace ``. -/
theorem dimLaplaceRes_eq_zero_iff {a L l g H : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) :
    dimLaplaceRes (dimPhi a L l g H φ) x y z t = 0 ↔
      scaledLaplaceRes (betaParam H L) (gammaParam H l) φ
        (x / L) (y / l) (z / H) (t / (L / Real.sqrt (g * H))) = 0 := by
  rw [dimLaplaceRes_dimPhi a g hL hl hH]
  have hfac : 0 < L * a * Real.sqrt (g * H) / H ^ 3 := by positivity
  exact mul_eq_zero_iff_left hfac.ne'

/-- Exact scaling relation between `dimKinematicRes` (``) and `scaledKinematicRes`
(``). -/
theorem dimKinematicRes_dimPhi_dimEta {L l H : ℝ} (a g : ℝ) (hL : 0 < L) (hl : 0 < l) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimKinematicRes H (dimPhi a L l g H φ) (dimEta a L l g H η) x y t =
      -(a * Real.sqrt (g * H) / L) *
        scaledKinematicRes (alphaParam a H) (betaParam H L) (gammaParam H l) φ η
          (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimKinematicRes_apply, partial4Z_dimPhi, partial4X_dimPhi a l g H hL, partial4Y_dimPhi,
    partialX_dimEta, partialY_dimEta, partialT_dimEta, dimEta_apply,
    scaledKinematicRes_apply, alphaParam_apply, betaParam_apply, gammaParam_apply]; dsimp only
  have hz : (H + a * η (x / L) (y / l) (t / (L / Real.sqrt (g * H)))) / H =
      1 + a / H * η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by field_simp [hH.ne']
  rw [hz]; field_simp [hL.ne', hl.ne', hH.ne']; ring

/-- Equivalence of dimensional kinematic condition `` and ``. -/
theorem dimKinematicRes_eq_zero_iff {a L l g H : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimKinematicRes H (dimPhi a L l g H φ) (dimEta a L l g H η) x y t = 0 ↔
      scaledKinematicRes (alphaParam a H) (betaParam H L) (gammaParam H l) φ η
        (x / L) (y / l) (t / (L / Real.sqrt (g * H))) = 0 := by
  rw [dimKinematicRes_dimPhi_dimEta a g hL hl hH]
  have hpos : 0 < a * Real.sqrt (g * H) / L := by positivity
  exact mul_eq_zero_iff_left (neg_ne_zero.mpr hpos.ne')

/-- Exact scaling relation between `dimBottomRes` (``) and `scaledBottomRes`
(``). -/
theorem dimBottomRes_dimPhi_dimBottom {L l H : ℝ} (a ah g : ℝ)
    (hL : 0 < L) (hl : 0 < l) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimBottomRes (dimPhi a L l g H φ) (dimBottom ah L l h) x y t =
      (L * a * Real.sqrt (g * H) / H ^ 2) *
        scaledBottomRes (betaParam H L) (gammaParam H l) (deltaParam ah H) φ h
          (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimBottomRes_apply, partial4Z_dimPhi, partial4X_dimPhi a l g H hL, partial4Y_dimPhi,
    partial2X_dimBottom, partial2Y_dimBottom, dimBottom_apply,
    scaledBottomRes_apply, betaParam_apply, gammaParam_apply, deltaParam_apply]; dsimp only
  have hz : ah * h (x / L) (y / l) / H = ah / H * h (x / L) (y / l) := by ring
  rw [hz]; field_simp [hL.ne', hl.ne', hH.ne']

/-- Equivalence of dimensional bottom condition `` and ``. -/
theorem dimBottomRes_eq_zero_iff {a L l g H : ℝ} (ah : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x y t : ℝ) :
    dimBottomRes (dimPhi a L l g H φ) (dimBottom ah L l h) x y t = 0 ↔
      scaledBottomRes (betaParam H L) (gammaParam H l) (deltaParam ah H) φ h
        (x / L) (y / l) (t / (L / Real.sqrt (g * H))) = 0 := by
  rw [dimBottomRes_dimPhi_dimBottom a ah g hL hl hH]
  have hfac : 0 < L * a * Real.sqrt (g * H) / H ^ 2 := by positivity
  exact mul_eq_zero_iff_left hfac.ne'

/-- Exact scaling relation between `dimSurfaceTensionST` (``) and
`scaledSurfaceTensionExact` under `` on smooth surface profiles. -/
theorem dimSurfaceTensionST_dimEta {L l g H ρ : ℝ} (T a : ℝ)
    (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H) (hρ : 0 < ρ)
    {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimSurfaceTensionST T ρ (dimEta a L l g H η) x y t = (g * a) *
      scaledSurfaceTensionExact (bondNumber T ρ g H) (alphaParam a H)
        (betaParam H L) (gammaParam H l) η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimSurfaceTensionST_eq T ρ (hη.dimEta a L l g H),
    partialXX_dimEta, partialYY_dimEta, partialXY_dimEta, partialX_dimEta, partialY_dimEta,
    scaledSurfaceTensionExact_apply, bondNumber_apply, alphaParam_apply,
    betaParam_apply, gammaParam_apply]; dsimp only
  set px := partialX η (x / L) (y / l) (t / (L / Real.sqrt (g * H)))
  set py := partialY η (x / L) (y / l) (t / (L / Real.sqrt (g * H)))
  have hden : 1 + (a / L * px) ^ 2 + (a / l * py) ^ 2 =
      1 + (a / H) ^ 2 * (H / L) ^ 2 * px ^ 2 + (a / H) ^ 2 * (H / l) ^ 2 * py ^ 2 := by
    field_simp [hL.ne', hl.ne', hH.ne']
  rw [hden]
  set D := (1 + (a / H) ^ 2 * (H / L) ^ 2 * px ^ 2 +
    (a / H) ^ 2 * (H / l) ^ 2 * py ^ 2) ^ ((3 : ℝ) / 2)
  have hD0 : D ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hL.ne', hl.ne', hg.ne', hH.ne', hρ.ne', hD0]

/-- Equivalence of `dimSurfaceTensionST = 0` and `scaledSurfaceTensionExact = 0` on smooth
profiles. -/
theorem dimSurfaceTensionST_eq_zero_iff {a L l g H ρ : ℝ} (T : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H) (hρ : 0 < ρ)
    {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimSurfaceTensionST T ρ (dimEta a L l g H η) x y t = 0 ↔
      scaledSurfaceTensionExact (bondNumber T ρ g H) (alphaParam a H)
        (betaParam H L) (gammaParam H l) η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) = 0 := by
  rw [dimSurfaceTensionST_dimEta T a hL hl hg hH hρ hη]
  exact mul_eq_zero_iff_left (mul_pos hg ha).ne'

/-- Exact scaling relation between `dimDynamicRes` (``) and `scaledDynamicRes`
(``) on smooth surface profiles. -/
theorem dimDynamicRes_dimPhi_dimEta {L l g H ρ : ℝ} (T a : ℝ)
    (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H) (hρ : 0 < ρ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimDynamicRes g ρ T H (dimPhi a L l g H φ) (dimEta a L l g H η) x y t = (g * a) *
      scaledDynamicRes (alphaParam a H) (betaParam H L) (gammaParam H l)
        (bondNumber T ρ g H) φ η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by
  rw [dimDynamicRes_apply, dimSurfaceTensionPressure_div_rho T hρ,
    dimSurfaceTensionST_dimEta T a hL hl hg hH hρ hη,
    partial4T_dimPhi a l hL hg hH, partial4X_dimPhi a l g H hL, partial4Y_dimPhi, partial4Z_dimPhi,
    dimEta_apply, scaledDynamicRes_apply, alphaParam_apply, betaParam_apply, gammaParam_apply]
  dsimp only
  have hz : (H + a * η (x / L) (y / l) (t / (L / Real.sqrt (g * H)))) / H =
      1 + a / H * η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) := by field_simp [hH.ne']
  rw [hz]
  have hsq : Real.sqrt (g * H) ^ 2 = g * H := Real.sq_sqrt (by positivity)
  have hx_c : (a * Real.sqrt (g * H) / H) ^ 2 = g * a * (a / H) := by
    calc (a * Real.sqrt (g * H) / H) ^ 2 = (a / H) ^ 2 * Real.sqrt (g * H) ^ 2 := by ring
      _ = g * a * (a / H) := by rw [hsq]; field_simp [hH.ne']
  have hy_c : (L * a * Real.sqrt (g * H) / (H * l)) ^ 2 =
      g * a * (a / H) * ((H / l) ^ 2 / (H / L) ^ 2) := by
    calc (L * a * Real.sqrt (g * H) / (H * l)) ^ 2
        = (a / H) ^ 2 * Real.sqrt (g * H) ^ 2 * (L / l) ^ 2 := by ring
      _ = g * a * (a / H) * ((H / l) ^ 2 / (H / L) ^ 2) := by
          rw [hsq]; field_simp [hL.ne', hl.ne', hH.ne']
  have hz_c : (L * a * Real.sqrt (g * H) / H ^ 2) ^ 2 =
      g * a * (a / H) * (1 / (H / L) ^ 2) := by
    calc (L * a * Real.sqrt (g * H) / H ^ 2) ^ 2
        = (a / H) ^ 2 * Real.sqrt (g * H) ^ 2 * (L / H) ^ 2 := by ring
      _ = g * a * (a / H) * (1 / (H / L) ^ 2) := by rw [hsq]; field_simp [hL.ne', hH.ne']
  rw [mul_pow, mul_pow, mul_pow, hx_c, hy_c, hz_c]; ring

/-- Equivalence of dimensional dynamic condition `` and `` on smooth
profiles. -/
theorem dimDynamicRes_eq_zero_iff {a L l g H ρ : ℝ} (T : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hl : 0 < l) (hg : 0 < g) (hH : 0 < H) (hρ : 0 < ρ)
    (φ : ℝ → ℝ → ℝ → ℝ → ℝ) {η : ℝ → ℝ → ℝ → ℝ} (hη : IsSmooth3 η) (x y t : ℝ) :
    dimDynamicRes g ρ T H (dimPhi a L l g H φ) (dimEta a L l g H η) x y t = 0 ↔
      scaledDynamicRes (alphaParam a H) (betaParam H L) (gammaParam H l)
        (bondNumber T ρ g H) φ η (x / L) (y / l) (t / (L / Real.sqrt (g * H))) = 0 := by
  rw [dimDynamicRes_dimPhi_dimEta T a hL hl hg hH hρ φ hη]
  exact mul_eq_zero_iff_left (mul_pos hg ha).ne'

/-! ### Asymptotic Taylor Expansions of Surface Tension on `𝓝[>] (0 : ℝ)` -/

private noncomputable def rpowRemKernel (u : ℝ) : ℝ :=
  (3 * Real.sqrt (1 + u) ^ 3 + 6 * Real.sqrt (1 + u) ^ 2 + 4 * Real.sqrt (1 + u) + 2) /
    (2 * Real.sqrt (1 + u) ^ 3 * (Real.sqrt (1 + u) + 1) ^ 2)

private lemma continuousAt_rpowRemKernel : ContinuousAt rpowRemKernel 0 := by
  have hs : Continuous (fun u : ℝ ↦ Real.sqrt (1 + u)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  have hnum : Continuous (fun u : ℝ ↦
      3 * Real.sqrt (1 + u) ^ 3 + 6 * Real.sqrt (1 + u) ^ 2 + 4 * Real.sqrt (1 + u) + 2) :=
    (((continuous_const.mul (hs.pow 3)).add (continuous_const.mul (hs.pow 2))).add
      (continuous_const.mul hs)).add continuous_const
  have hden : Continuous (fun u : ℝ ↦ 2 * Real.sqrt (1 + u) ^ 3 * (Real.sqrt (1 + u) + 1) ^ 2) :=
    (continuous_const.mul (hs.pow 3)).mul ((hs.add continuous_const).pow 2)
  exact hnum.continuousAt.div hden.continuousAt (by norm_num)

private lemma rpow_neg_three_halves_sub_linear_eq {u : ℝ} (hu : 0 < 1 + u) :
    (1 + u) ^ (-(3 : ℝ) / 2) - (1 - (3 / 2) * u) = u ^ 2 * rpowRemKernel u := by
  set s := Real.sqrt (1 + u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu
  have hsq : s ^ 2 = 1 + u := Real.sq_sqrt hu.le
  have hu_eq : u = s ^ 2 - 1 := by linarith
  have hneg : (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) := by ring
  rw [hneg, Real.rpow_neg hu.le, rpow_three_halves_eq_pow_sqrt hu.le]
  change (s ^ 3)⁻¹ - (1 - 3 / 2 * u) =
    u ^ 2 * ((3 * s ^ 3 + 6 * s ^ 2 + 4 * s + 2) / (2 * s ^ 3 * (s + 1) ^ 2))
  have hs1 : s + 1 ≠ 0 := by positivity
  rw [hu_eq]; field_simp [hs_pos.ne', hs1]; ring

private lemma one_add_pos_nhds {u : ℝ → ℝ} (hu : Continuous u) (hu0 : u 0 = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + u ε := by
  have h1 : ContinuousAt (fun ε ↦ 1 + u ε) 0 := continuousAt_const.add hu.continuousAt
  have hval : 0 < (fun ε ↦ 1 + u ε) 0 := by simp [hu0]
  exact h1.eventually (lt_mem_nhds hval)

/-- In Case 1 / Case 2 scaling (`α = A ε`, `β = ε`, `γ = G ε`),
`(1 + α² β η_x² + α² γ η_y²)^(-3/2)` agrees with `1 - (3/2) α² β η_x² - (3/2) α² γ η_y²` up to
`O(ε ^ 6)` on `𝓝[>] (0 : ℝ)` (``). -/
theorem rpow_neg_three_halves_sub_linear_isBigO_case12
    (A G : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun ε ↦ (1 + (A * ε) ^ 2 * ε * partialX η x y t ^ 2 +
        (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2) ^ (-(3 : ℝ) / 2) -
      (1 - (3 / 2) * (A * ε) ^ 2 * ε * partialX η x y t ^ 2 -
        (3 / 2) * (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2)) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 6) := by
  set c := A ^ 2 * partialX η x y t ^ 2 + A ^ 2 * G * partialY η x y t ^ 2
  set u : ℝ → ℝ := fun ε ↦ c * ε ^ 3
  have hu_cont : Continuous u := continuous_const.mul (continuous_id.pow 3)
  have hu0 : u 0 = 0 := by simp [u]
  set Q : ℝ → ℝ := fun ε ↦ c ^ 2 * rpowRemKernel (u ε)
  have hker_u0 : ContinuousAt rpowRemKernel (u 0) := by rw [hu0]; exact continuousAt_rpowRemKernel
  have hQ : ContinuousAt Q 0 := continuousAt_const.mul (hker_u0.comp hu_cont.continuousAt)
  have hbase : (fun ε ↦ ε ^ 6 * Q ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 6) :=
    isBigO_pow_nhdsGT_of_eq_mul hQ (fun _ _ ↦ rfl)
  have hpos_nhds := one_add_pos_nhds hu_cont hu0
  have hev : (fun ε ↦ (1 + (A * ε) ^ 2 * ε * partialX η x y t ^ 2 +
        (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2) ^ (-(3 : ℝ) / 2) -
      (1 - (3 / 2) * (A * ε) ^ 2 * ε * partialX η x y t ^ 2 -
        (3 / 2) * (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 6 * Q ε) := by
    refine (hpos_nhds.filter_mono nhdsWithin_le_nhds).mono fun ε hε ↦ ?_
    dsimp only
    have hu_rew : 1 + (A * ε) ^ 2 * ε * partialX η x y t ^ 2 +
        (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2 = 1 + u ε := by dsimp [u, c]; ring
    have hlin_rew : 1 - (3 / 2) * (A * ε) ^ 2 * ε * partialX η x y t ^ 2 -
        (3 / 2) * (A * ε) ^ 2 * (G * ε) * partialY η x y t ^ 2 = 1 - (3 / 2) * u ε := by
      dsimp [u, c]; ring
    rw [hu_rew, hlin_rew, rpow_neg_three_halves_sub_linear_eq hε]; dsimp [u, Q]; ring
  exact hbase.congr' hev.symm EventuallyEq.rfl

private noncomputable def stDenomKernel (u : ℝ) : ℝ :=
  (Real.sqrt (1 + u) ^ 2 + Real.sqrt (1 + u) + 1) /
    (Real.sqrt (1 + u) ^ 3 * (Real.sqrt (1 + u) + 1))

private noncomputable def invSqrtCube (u : ℝ) : ℝ := 1 / Real.sqrt (1 + u) ^ 3

private lemma continuousAt_stDenomKernel : ContinuousAt stDenomKernel 0 := by
  have hs : Continuous (fun u : ℝ ↦ Real.sqrt (1 + u)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  exact (((hs.pow 2).add hs).add continuous_const).continuousAt.div
    ((hs.pow 3).mul (hs.add continuous_const)).continuousAt (by norm_num)

private lemma continuousAt_invSqrtCube : ContinuousAt invSqrtCube 0 :=
  continuousAt_const.div
    ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).pow 3).continuousAt
    (by norm_num)

private lemma st_frac_sub_eq {u N₀ N₁ : ℝ} (hu : 0 < 1 + u) (τ : ℝ) :
    -τ * ((N₀ + N₁) / (1 + u) ^ ((3 : ℝ) / 2)) - (-τ * N₀) =
      -τ * (-(N₀ * u) * stDenomKernel u + N₁ * invSqrtCube u) := by
  set s := Real.sqrt (1 + u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu
  have hsq : s ^ 2 = 1 + u := Real.sq_sqrt hu.le
  have hu_eq : u = s ^ 2 - 1 := by linarith
  rw [rpow_three_halves_eq_pow_sqrt hu.le]
  change -τ * ((N₀ + N₁) / s ^ 3) - -τ * N₀ =
    -τ * (-(N₀ * u) * ((s ^ 2 + s + 1) / (s ^ 3 * (s + 1))) + N₁ * (1 / s ^ 3))
  have hs1 : s + 1 ≠ 0 := by positivity
  rw [hu_eq]; field_simp [hs_pos.ne', hs1]; ring

private lemma st_sub_approx_isBigO (τ : ℝ) (n : ℕ) {F u N₀ N₁ P₀ P₁ : ℝ → ℝ}
    (hu : Continuous u) (hu0 : u 0 = 0) (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (hF : ∀ ε, F ε = -τ * ((N₀ ε + N₁ ε) / (1 + u ε) ^ ((3 : ℝ) / 2)) - (-τ * N₀ ε))
    (h0 : ∀ ε, N₀ ε * u ε = ε ^ n * P₀ ε) (h1 : ∀ ε, N₁ ε = ε ^ n * P₁ ε) :
    F =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
  set Q : ℝ → ℝ := fun ε ↦ -τ * (-P₀ ε * stDenomKernel (u ε) + P₁ ε * invSqrtCube (u ε))
  have hd0 : ContinuousAt stDenomKernel (u 0) := by rw [hu0]; exact continuousAt_stDenomKernel
  have hi0 : ContinuousAt invSqrtCube (u 0) := by rw [hu0]; exact continuousAt_invSqrtCube
  have hQ : ContinuousAt Q 0 := continuousAt_const.mul
    ((hP₀.neg.continuousAt.mul (hd0.comp hu.continuousAt)).add
      (hP₁.continuousAt.mul (hi0.comp hu.continuousAt)))
  have hbase : (fun ε ↦ ε ^ n * Q ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) :=
    isBigO_pow_nhdsGT_of_eq_mul hQ (fun _ _ ↦ rfl)
  have hpos_nhds := one_add_pos_nhds hu hu0
  have hev : F =ᶠ[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n * Q ε) := by
    refine (hpos_nhds.filter_mono nhdsWithin_le_nhds).mono fun ε hε ↦ ?_
    rw [hF ε, st_frac_sub_eq hε τ]
    have h0' := h0 ε; have h1' := h1 ε; dsimp [Q]
    calc -τ * (-(N₀ ε * u ε) * stDenomKernel (u ε) + N₁ ε * invSqrtCube (u ε))
        = -τ * (-(ε ^ n * P₀ ε) * stDenomKernel (u ε) + (ε ^ n * P₁ ε) * invSqrtCube (u ε)) := by
            rw [h0', h1']
      _ = ε ^ n * (-τ * (-P₀ ε * stDenomKernel (u ε) + P₁ ε * invSqrtCube (u ε))) := by ring
  exact hbase.congr' hev.symm EventuallyEq.rfl

private lemma scaledSurfaceTensionExact_sub_approx_isBigO_of_poly
    (τ : ℝ) (n : ℕ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) {α β γ P₀ P₁ : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ)
    (hβ0 : β 0 = 0) (hγ0 : γ 0 = 0) (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (h0 : ∀ ε, (β ε * partialX (partialX η) x y t + γ ε * partialY (partialY η) x y t) *
        (α ε ^ 2 * β ε * partialX η x y t ^ 2 + α ε ^ 2 * γ ε * partialY η x y t ^ 2) =
      ε ^ n * P₀ ε)
    (h1 : ∀ ε, α ε ^ 2 * β ε * γ ε *
        (partialY η x y t ^ 2 * partialX (partialX η) x y t +
          partialX η x y t ^ 2 * partialY (partialY η) x y t -
          2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) =
      ε ^ n * P₁ ε) :
    (fun ε ↦ scaledSurfaceTensionExact τ (α ε) (β ε) (γ ε) η x y t -
        scaledSurfaceTensionApprox τ (β ε) (γ ε) η x y t) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ n) := by
  have hu : Continuous (fun ε ↦
      α ε ^ 2 * β ε * partialX η x y t ^ 2 + α ε ^ 2 * γ ε * partialY η x y t ^ 2) :=
    (((hα.pow 2).mul hβ).mul continuous_const).add (((hα.pow 2).mul hγ).mul continuous_const)
  refine st_sub_approx_isBigO τ n hu (by simp [hβ0, hγ0]) hP₀ hP₁ (fun ε ↦ ?_) h0 h1
  rw [scaledSurfaceTensionExact_apply, scaledSurfaceTensionApprox_apply]
  congr 1; congr 1; congr 1
  · ring
  · congr 1; ring

/-- In Case 1 / Case 2 scaling (`α = A ε`, `β = ε`, `γ = G ε`), `scaledSurfaceTensionExact` agrees
with `scaledSurfaceTensionApprox` up to `O(ε ^ 4)` on `𝓝[>] (0 : ℝ)` (``,
``). -/
theorem scaledSurfaceTensionExact_sub_approx_isBigO_case12
    (τ A G : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun ε ↦ scaledSurfaceTensionExact τ (A * ε) ε (G * ε) η x y t -
        scaledSurfaceTensionApprox τ ε (G * ε) η x y t) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) :=
  scaledSurfaceTensionExact_sub_approx_isBigO_of_poly τ 4 η x y t
    (P₀ := fun _ ↦ (partialX (partialX η) x y t + G * partialY (partialY η) x y t) *
      (A ^ 2 * partialX η x y t ^ 2 + A ^ 2 * G * partialY η x y t ^ 2))
    (P₁ := fun _ ↦ A ^ 2 * G * (partialY η x y t ^ 2 * partialX (partialX η) x y t +
      partialX η x y t ^ 2 * partialY (partialY η) x y t -
      2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t))
    (continuous_const.mul continuous_id) continuous_id (continuous_const.mul continuous_id)
    rfl (mul_zero G) continuous_const continuous_const (fun _ ↦ by ring) (fun _ ↦ by ring)

/-- In Case 1 / Case 2 scaling (`α = A ε`, `β = ε`, `γ = G ε`), `scaledSurfaceTensionPaper` also
agrees with `scaledSurfaceTensionApprox` up to `O(ε ^ 4)` on `𝓝[>] (0 : ℝ)`. -/
theorem scaledSurfaceTensionPaper_sub_approx_isBigO_case12
    (τ A G : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun ε ↦ scaledSurfaceTensionPaper τ (A * ε) ε (G * ε) η x y t -
        scaledSurfaceTensionApprox τ ε (G * ε) η x y t) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 4) := by
  refine st_sub_approx_isBigO τ 4
    (u := fun ε ↦ (A ^ 2 * partialX η x y t ^ 2 + A ^ 2 * G * partialY η x y t ^ 2) * ε ^ 3)
    (N₀ := fun ε ↦ (partialX (partialX η) x y t + G * partialY (partialY η) x y t) * ε)
    (N₁ := fun ε ↦ A ^ 2 * (partialY η x y t ^ 2 * partialX (partialX η) x y t +
      G * partialX η x y t ^ 2 * partialY (partialY η) x y t -
      2 * G * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) * ε ^ 4)
    (P₀ := fun _ ↦ (partialX (partialX η) x y t + G * partialY (partialY η) x y t) *
      (A ^ 2 * partialX η x y t ^ 2 + A ^ 2 * G * partialY η x y t ^ 2))
    (P₁ := fun _ ↦ A ^ 2 * (partialY η x y t ^ 2 * partialX (partialX η) x y t +
      G * partialX η x y t ^ 2 * partialY (partialY η) x y t -
      2 * G * partialX η x y t * partialY η x y t * partialX (partialY η) x y t))
    (continuous_const.mul (continuous_id.pow 3)) (by simp)
    continuous_const continuous_const (fun ε ↦ ?_) (fun _ ↦ by ring) (fun _ ↦ by ring)
  rw [scaledSurfaceTensionPaper_apply, scaledSurfaceTensionApprox_apply]
  congr 1
  · congr 1; congr 1
    · ring
    · congr 1; ring
  · ring

/-- In Case 3 scaling (`α = A ε²`, `β = ε`, `γ = G ε²`), `scaledSurfaceTensionExact` agrees with
`scaledSurfaceTensionApprox` up to `O(ε ^ 6)` on `𝓝[>] (0 : ℝ)` (``, ``). -/
theorem scaledSurfaceTensionExact_sub_approx_isBigO_case3
    (τ A G : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun ε ↦ scaledSurfaceTensionExact τ (A * ε ^ 2) ε (G * ε ^ 2) η x y t -
        scaledSurfaceTensionApprox τ ε (G * ε ^ 2) η x y t) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 6) :=
  scaledSurfaceTensionExact_sub_approx_isBigO_of_poly τ 6 η x y t
    (P₀ := fun ε ↦ (partialX (partialX η) x y t + G * partialY (partialY η) x y t * ε) *
      (A ^ 2 * partialX η x y t ^ 2 + A ^ 2 * G * partialY η x y t ^ 2 * ε))
    (P₁ := fun ε ↦ A ^ 2 * G * (partialY η x y t ^ 2 * partialX (partialX η) x y t +
      partialX η x y t ^ 2 * partialY (partialY η) x y t -
      2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t) * ε)
    (continuous_const.mul (continuous_id.pow 2)) continuous_id
    (continuous_const.mul (continuous_id.pow 2)) rfl (by simp)
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.mul continuous_id)))
    (continuous_const.mul continuous_id) (fun _ ↦ by ring) (fun _ ↦ by ring)

/-- In Case 4 scaling (`α = ε`, `β = B ε²`, `γ = G ε²`), `scaledSurfaceTensionExact` agrees with
`scaledSurfaceTensionApprox` up to `O(ε ^ 6)` on `𝓝[>] (0 : ℝ)` (``). -/
theorem scaledSurfaceTensionExact_sub_approx_isBigO_case4
    (τ B G : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    (fun ε ↦ scaledSurfaceTensionExact τ ε (B * ε ^ 2) (G * ε ^ 2) η x y t -
        scaledSurfaceTensionApprox τ (B * ε ^ 2) (G * ε ^ 2) η x y t) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 6) :=
  scaledSurfaceTensionExact_sub_approx_isBigO_of_poly τ 6 η x y t
    (P₀ := fun _ ↦ (B * partialX (partialX η) x y t + G * partialY (partialY η) x y t) *
      (B * partialX η x y t ^ 2 + G * partialY η x y t ^ 2))
    (P₁ := fun _ ↦ B * G * (partialY η x y t ^ 2 * partialX (partialX η) x y t +
      partialX η x y t ^ 2 * partialY (partialY η) x y t -
      2 * partialX η x y t * partialY η x y t * partialX (partialY η) x y t))
    continuous_id (continuous_const.mul (continuous_id.pow 2))
    (continuous_const.mul (continuous_id.pow 2)) (by simp) (by simp)
    continuous_const continuous_const (fun _ ↦ by ring) (fun _ ↦ by ring)

end Papers.arxiv_2108_11150
