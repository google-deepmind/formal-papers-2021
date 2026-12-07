module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Khuri, Gilbert Weinstein, Sumio
   Yamada, "Balancing Static Vacuum Black Holes with Signed Masses in 4 and 5 Dimensions",
   arXiv:2105.13260 (v2), https://arxiv.org/abs/2105.13260, DOI:
   https://doi.org/10.1103/PhysRevD.104.044063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_13260.MultiRodPotentials
public import Papers.arxiv_2105_13260.WeylPapapetrou4D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 4D Conical Singularities, Signed-Mass Schwarzschild Spacetime, and Komar Mass

Logarithmic angle defects and constant strut forces along axis rods in 4D Weyl–Papapetrou
spacetimes, the positive- and negative-mass 4D Schwarzschild solutions in Weyl–Papapetrou
coordinates (including negative-mass singularity rod asymptotics), and the 4D Komar/ADM sphere
integral at spatial infinity.

## Main declarations

- **Conical singularities & axis strut force**: `wp4AngleDefectExpr`, `wp4AngleDefectExpr_eq_log`,
  `wp4AngleDefectExpr_eq_of_uBar`, `log_two_pi_div_sub_eq_iff`, `HasWp4LogAngleDefectAt`,
  `partialZ_wp4AngleDefectExpr_of_uBar`, `hasWp4LogAngleDefectAt_iff_of_axisRod`, `IsAngleDeficit`,
  `IsAngleSurplus`, `IsBalancedRod`, `wp4AxisForce`, `wp4AxisForce_eq_zero_iff`,
  `wp4AxisForce_pos_iff`, `wp4AxisForce_neg_iff`, `wp4AxisForce_strictAnti`, `wp4MinkowskiU`,
  `wp4MinkowskiAlpha`, `isWp4VacuumOn_wp4Minkowski`, `hasWp4LogAngleDefectAt_wp4Minkowski`.
- **Signed-mass 4D Schwarzschild spacetime**: `realSign`, `wp4SchwarzschildCoord`,
  `poleDist_wp4SchwarzschildCoord_pos`, `poleDist_wp4SchwarzschildCoord_neg`,
  `exp_intervalGreen_wp4SchwarzschildCoord`, `wp4SchwarzschildU`, `wp4SchwarzschildAlpha`,
  `wp4SchwarzschildU_of_pos`, `wp4SchwarzschildU_of_neg`, `wp4SchwarzschildAlpha_eq_closedForm`,
  `isWp4VacuumOn_wp4Schwarzschild`, `hasWp4LogAngleDefectAt_wp4Schwarzschild_north`,
  `hasWp4LogAngleDefectAt_wp4Schwarzschild_south`, `tendsto_wp4SchwarzschildU_horizonRod`,
  `tendsto_wp4SchwarzschildU_nmsRod`, `tendsto_wp4SchwarzschildAlpha_nmsRod`.
- **4D Komar sphere integral**: `wp4Polar`, `wp4PolarRadialDeriv`, `wp4PolarRadialDeriv_eq`,
  `mul_wp4PolarRadialDeriv_eq_euler`, `wp4KomarPolarIntegrand`,
  `wp4KomarPolarIntegrand_eq_cylindrical`, `wp4KomarSphereIntegral`, `wp4KomarMassAtRadius`,
  `wp4KomarMassHodgeAtRadius`, `tendsto_wp4KomarSphereIntegral`.

## Source correspondence

`Khuri_Weinstein_Yamada_NegativeMass.tex` (`arXiv:2105.13260v2`):
- Section 1 (``), ``: `wp4AxisForce`, `IsBalancedRod`,
  `wp4AxisForce_eq_zero_iff`, `wp4AxisForce_pos_iff`, `wp4AxisForce_neg_iff`.
- Section 2 (``), ``: `wp4AngleDefectExpr`,
  `HasWp4LogAngleDefectAt`, `hasWp4LogAngleDefectAt_iff_of_axisRod`.
- Section 2.2 ("The signed mass Schwarzschild solution", ``, ``):
  `wp4SchwarzschildCoord`, `wp4SchwarzschildU`, `wp4SchwarzschildAlpha`,
  `wp4SchwarzschildAlpha_eq_closedForm`, `tendsto_wp4SchwarzschildU_nmsRod`,
  `tendsto_wp4SchwarzschildAlpha_nmsRod`.
- Section 4.3 (``), ``, ``, ``:
  `wp4KomarPolarIntegrand_eq_cylindrical`, `wp4KomarSphereIntegral`, `wp4KomarMassAtRadius`,
  `wp4KomarMassHodgeAtRadius`, `tendsto_wp4KomarSphereIntegral`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter MeasureTheory Set TauCeti.PDE

namespace Papers.arxiv_2105_13260

/-! ### 1. Conical Singularities, Axis Strut Force, and Minkowski Witness -/

section ConicalSingularitiesAndForce

/-- Orbit-space logarithmic angle defect expression $\log \rho + \alpha(\rho, z) - \frac{1}{2}
u(\rho, z)$ measuring conical singularities on 4D Weyl–Papapetrou axis rods. -/
noncomputable def wp4AngleDefectExpr (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log p.1 + α p - (1 / 2) * u p
theorem wp4AngleDefectExpr_def (u α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wp4AngleDefectExpr u α p = Real.log p.1 + α p - (1 / 2) * u p := by rfl
@[simp, grind =] theorem wp4AngleDefectExpr_apply (u α : ℝ × ℝ → ℝ) (ρ z : ℝ) :
    wp4AngleDefectExpr u α (ρ, z) = Real.log ρ + α (ρ, z) - (1 / 2) * u (ρ, z) := by rfl

/-- For $\rho > 0$, `wp4AngleDefectExpr u α p` equals $\log(\rho e^{\alpha - u / 2})$. -/
theorem wp4AngleDefectExpr_eq_log (u α : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hρ : 0 < p.1) :
    wp4AngleDefectExpr u α p = Real.log (p.1 * Real.exp (α p - u p / 2)) := by
  rw [Real.log_mul (ne_of_gt hρ) (Real.exp_ne_zero _), Real.log_exp, wp4AngleDefectExpr_def]; ring

/-- Under $u(\rho, z) = 2 \log \rho + \bar{u}(\rho, z)$, the logarithmic angle defect expression
simplifies to $\alpha(\rho, z) - \frac{1}{2}\bar{u}(\rho, z)$. -/
theorem wp4AngleDefectExpr_eq_of_uBar {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : u p = 2 * Real.log p.1 + uBar p) :
    wp4AngleDefectExpr u α p = α p - (1 / 2) * uBar p := by
  rw [wp4AngleDefectExpr_def, hu]; ring

/-- Relation between the geometric cone angle defect $\theta \in (-\infty, 2\pi)$ and the
logarithmic angle defect $b = \log(2\pi / (2\pi - \theta))$:
$\log(2\pi / (2\pi - \theta)) = b \iff \theta = 2\pi(1 - e^{-b})$. -/
theorem log_two_pi_div_sub_eq_iff {θ b : ℝ} (hθ : θ < 2 * Real.pi) :
    Real.log (2 * Real.pi / (2 * Real.pi - θ)) = b ↔ θ = 2 * Real.pi * (1 - Real.exp (-b)) := by
  have hsub : 0 < 2 * Real.pi - θ := sub_pos.mpr hθ
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdiv : 0 < 2 * Real.pi / (2 * Real.pi - θ) := div_pos h2pi hsub
  refine ⟨fun hb ↦ ?_, fun hθ_eq ↦ ?_⟩
  · have h1 : 2 * Real.pi / (2 * Real.pi - θ) = Real.exp b := by rw [← hb, Real.exp_log hdiv]
    have h2 : 2 * Real.pi = Real.exp b * (2 * Real.pi - θ) := (div_eq_iff hsub.ne').mp h1
    have h3 : 2 * Real.pi * Real.exp (-b) = 2 * Real.pi - θ := by
      have h_id : (2 * Real.pi - θ) * (Real.exp b * Real.exp (-b)) =
          2 * Real.pi * Real.exp (-b) := by
        rw [← mul_assoc, mul_comm (2 * Real.pi - θ) (Real.exp b), ← h2]
      rw [← h_id, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  · have h2 : 2 * Real.pi / (2 * Real.pi - θ) = Real.exp b := by
      rw [show 2 * Real.pi - θ = 2 * Real.pi * Real.exp (-b) by linarith, Real.exp_neg]
      field_simp [h2pi.ne', Real.exp_ne_zero b]
    rw [h2, Real.log_exp]

/-- Pointwise logarithmic angle defect $b$ at $(0, z_0)$ on a 4D Weyl–Papapetrou axis rod:
$\lim_{\rho \to 0^+} (\log \rho + \alpha(\rho, z_0) - \frac{1}{2} u(\rho, z_0)) = b$. -/
def HasWp4LogAngleDefectAt (u α : ℝ × ℝ → ℝ) (z₀ b : ℝ) : Prop :=
  Tendsto (fun ρ ↦ wp4AngleDefectExpr u α (ρ, z₀)) (𝓝[>] 0) (𝓝 b)
theorem hasWp4LogAngleDefectAt_def (u α : ℝ × ℝ → ℝ) (z₀ b : ℝ) :
    HasWp4LogAngleDefectAt u α z₀ b ↔
      Tendsto (fun ρ ↦ wp4AngleDefectExpr u α (ρ, z₀)) (𝓝[>] 0) (𝓝 b) := by rfl
theorem hasWp4LogAngleDefectAt_iff (u α : ℝ × ℝ → ℝ) (z₀ b : ℝ) :
    HasWp4LogAngleDefectAt u α z₀ b ↔
      Tendsto (fun ρ ↦ wp4AngleDefectExpr u α (ρ, z₀)) (𝓝[>] 0) (𝓝 b) := by rfl

/-- Axial derivative of `wp4AngleDefectExpr u α` under $u = 2 \log \rho + \bar{u}$ and the 4D
$\alpha_z$ quadrature equation: $\partial_z(\log \rho + \alpha - \frac{1}{2}u) =
\frac{\rho}{2} \bar{u}_\rho \bar{u}_z$, which vanishes as $\rho \to 0^+$ along smooth axis rods. -/
theorem partialZ_wp4AngleDefectExpr_of_uBar {u uBar α : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hρ : p.1 ≠ 0)
    (hu_r : ∀ᶠ r in 𝓝 p.1, u (r, p.2) = 2 * Real.log r + uBar (r, p.2))
    (hu_z : ∀ᶠ z in 𝓝 p.2, u (p.1, z) = 2 * Real.log p.1 + uBar (p.1, z))
    (huBar_r : DifferentiableAt ℝ (fun r ↦ uBar (r, p.2)) p.1)
    (huBar_z : DifferentiableAt ℝ (fun z ↦ uBar (p.1, z)) p.2)
    (hα_z : DifferentiableAt ℝ (fun z ↦ α (p.1, z)) p.2)
    (hα_eq : partialZ α p = wp4AlphaZRhs u p) :
    partialZ (wp4AngleDefectExpr u α) p = (p.1 / 2) * partialRho uBar p * partialZ uBar p := by
  have hev : (fun z ↦ wp4AngleDefectExpr u α (p.1, z)) =ᶠ[𝓝 p.2]
      fun z ↦ α (p.1, z) - (1 / 2) * uBar (p.1, z) :=
    hu_z.mono fun z hz ↦ wp4AngleDefectExpr_eq_of_uBar hz
  rw [partialZ_def, hev.deriv_eq]
  change partialZ (fun q ↦ α q - (1 / 2) * uBar q) p = _
  rw [partialZ_sub_half_uBar hρ hu_r hu_z huBar_r huBar_z hα_z hα_eq, quadFieldSnd_def]; ring

/-- Constancy of the logarithmic angle defect along an axis rod: when $u(\rho, z) = 2 \log \rho +
\bar{u}(\rho, z)$ near $\rho = 0$ and $\partial_z(\alpha - \frac{1}{2}\bar{u})(0, z) = 0$ on
$(z_1, z_2)$, the logarithmic angle defects at $z_1$ and $z_2$ coincide. -/
theorem hasWp4LogAngleDefectAt_iff_of_axisRod {u uBar α : ℝ × ℝ → ℝ} {z₁ z₂ b : ℝ} (hz : z₁ ≤ z₂)
    (hu : ∀ z ∈ Icc z₁ z₂, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u (ρ, z) = 2 * Real.log ρ + uBar (ρ, z))
    (hlim : ∀ z ∈ Icc z₁ z₂,
      Tendsto (fun ρ ↦ α (ρ, z) - (1 / 2) * uBar (ρ, z)) (𝓝[>] 0)
        (𝓝 (α (0, z) - (1 / 2) * uBar (0, z))))
    (hcont : ContinuousOn (fun z ↦ α (0, z) - (1 / 2) * uBar (0, z)) (Icc z₁ z₂))
    (hderiv : ∀ z ∈ Ioo z₁ z₂, HasDerivAt (fun w ↦ α (0, w) - (1 / 2) * uBar (0, w)) 0 z) :
    HasWp4LogAngleDefectAt u α z₁ b ↔ HasWp4LogAngleDefectAt u α z₂ b := by
  have h_tendsto (z : ℝ) (hz_mem : z ∈ Icc z₁ z₂) :
      Tendsto (fun ρ ↦ wp4AngleDefectExpr u α (ρ, z)) (𝓝[>] 0)
        (𝓝 (α (0, z) - (1 / 2) * uBar (0, z))) :=
    (hlim z hz_mem).congr' (by
      filter_upwards [hu z hz_mem] with ρ hρ; exact (wp4AngleDefectExpr_eq_of_uBar hρ).symm)
  have h_eq : α (0, z₁) - (1 / 2) * uBar (0, z₁) = α (0, z₂) - (1 / 2) * uBar (0, z₂) := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope
        (fun w ↦ α (0, w) - (1 / 2) * uBar (0, w)) (fun _ ↦ 0) hlt hcont hderiv
      have h0 : (α (0, z₂) - (1 / 2) * uBar (0, z₂)) -
          (α (0, z₁) - (1 / 2) * uBar (0, z₁)) = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
      linarith
  have h1 := h_tendsto z₁ (left_mem_Icc.mpr hz)
  have h2 := h_tendsto z₂ (right_mem_Icc.mpr hz)
  rw [← h_eq] at h2; rw [hasWp4LogAngleDefectAt_iff, hasWp4LogAngleDefectAt_iff]
  exact ⟨fun hb ↦ by rwa [tendsto_nhds_unique hb h1], fun hb ↦ by rwa [tendsto_nhds_unique hb h2]⟩

/-- An axis rod with logarithmic angle defect $b$ exhibits an angle deficit when $b > 0$. -/
def IsAngleDeficit (b : ℝ) : Prop := 0 < b
theorem isAngleDeficit_def (b : ℝ) : IsAngleDeficit b ↔ 0 < b := by rfl
@[simp, grind =] theorem isAngleDeficit_iff {b : ℝ} : IsAngleDeficit b ↔ 0 < b := by rfl

/-- An axis rod with logarithmic angle defect $b$ exhibits an angle surplus when $b < 0$. -/
def IsAngleSurplus (b : ℝ) : Prop := b < 0
theorem isAngleSurplus_def (b : ℝ) : IsAngleSurplus b ↔ b < 0 := by rfl
@[simp, grind =] theorem isAngleSurplus_iff {b : ℝ} : IsAngleSurplus b ↔ b < 0 := by rfl

/-- An axis rod with logarithmic angle defect $b$ is balanced (free of conical singularity) when
$b = 0$. -/
def IsBalancedRod (b : ℝ) : Prop := b = 0
theorem isBalancedRod_def (b : ℝ) : IsBalancedRod b ↔ b = 0 := by rfl
@[simp, grind =] theorem isBalancedRod_iff {b : ℝ} : IsBalancedRod b ↔ b = 0 := by rfl

/-- Strut force $F = \frac{1}{4}(e^{-b} - 1)$ exerted by a 4D axis rod with logarithmic angle
defect $b$. -/
noncomputable def wp4AxisForce (b : ℝ) : ℝ := (1 / 4) * (Real.exp (-b) - 1)
theorem wp4AxisForce_def (b : ℝ) : wp4AxisForce b = (1 / 4) * (Real.exp (-b) - 1) := by rfl
@[simp, grind =] theorem wp4AxisForce_zero : wp4AxisForce 0 = 0 := by simp [wp4AxisForce_def]

/-- `wp4AxisForce b` vanishes if and only if $b = 0$. -/
@[simp, grind =] theorem wp4AxisForce_eq_zero_iff {b : ℝ} : wp4AxisForce b = 0 ↔ b = 0 := by
  rw [wp4AxisForce_def, mul_eq_zero]; simp [sub_eq_zero]

/-- `wp4AxisForce b` is strictly positive if and only if $b < 0$ (angle surplus). -/
@[simp, grind =] theorem wp4AxisForce_pos_iff {b : ℝ} : 0 < wp4AxisForce b ↔ b < 0 := by
  rw [wp4AxisForce_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : 0 < -b := Real.exp_lt_exp.mp (by simpa using (by linarith : 1 < Real.exp (-b)))
    linarith
  · have h2 : 1 < Real.exp (-b) := by simpa using Real.exp_lt_exp.mpr (by linarith : 0 < -b)
    linarith

/-- `wp4AxisForce b` is strictly negative if and only if $b > 0$ (angle deficit). -/
@[simp, grind =] theorem wp4AxisForce_neg_iff {b : ℝ} : wp4AxisForce b < 0 ↔ 0 < b := by
  rw [wp4AxisForce_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : -b < 0 := Real.exp_lt_exp.mp (by simpa using (by linarith : Real.exp (-b) < 1))
    linarith
  · have h2 : Real.exp (-b) < 1 := by simpa using Real.exp_lt_exp.mpr (by linarith : -b < 0)
    linarith

/-- `wp4AxisForce` is strictly decreasing in the logarithmic angle defect $b$. -/
theorem wp4AxisForce_strictAnti : StrictAnti wp4AxisForce := by
  intro b₁ b₂ hlt; rw [wp4AxisForce_def, wp4AxisForce_def]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hlt)]

/-- Minkowski 4D Weyl–Papapetrou potential $u(\rho, z) = 2 \log \rho$. -/
noncomputable def wp4MinkowskiU (p : ℝ × ℝ) : ℝ := zAxisGreen p
theorem wp4MinkowskiU_def (p : ℝ × ℝ) : wp4MinkowskiU p = zAxisGreen p := by rfl
@[simp, grind =] theorem wp4MinkowskiU_apply (ρ z : ℝ) :
    wp4MinkowskiU (ρ, z) = 2 * Real.log ρ := by simp [wp4MinkowskiU_def]

/-- Minkowski 4D Weyl–Papapetrou conformal factor $\alpha(\rho, z) = 0$. -/
def wp4MinkowskiAlpha (_ : ℝ × ℝ) : ℝ := 0
theorem wp4MinkowskiAlpha_def (p : ℝ × ℝ) : wp4MinkowskiAlpha p = 0 := by rfl
@[simp, grind =] theorem wp4MinkowskiAlpha_apply (p : ℝ × ℝ) : wp4MinkowskiAlpha p = 0 := by rfl

/-- Minkowski spacetime $(u = 2 \log \rho, \alpha = 0)$ satisfies `IsWp4VacuumOn
meridionalHalfPlane`. -/
theorem isWp4VacuumOn_wp4Minkowski :
    IsWp4VacuumOn meridionalHalfPlane wp4MinkowskiU wp4MinkowskiAlpha := by
  refine isWp4VacuumOn_of_uBar isOpen_meridionalHalfPlane Subset.rfl (uBar := fun _ ↦ 0)
    contDiffOn_zAxisGreen contDiffOn_const contDiffOn_const isAxisymmetricHarmonicOn_zAxisGreen
    (fun p _ ↦ by simp [wp4MinkowskiU_def, zAxisGreen_def]) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · simp [quadFieldFst_def, partialRho_def, partialZ_def]
  · simp [quadFieldSnd_def, partialRho_def, partialZ_def]

/-- Minkowski spacetime has vanishing logarithmic angle defect ($b = 0$) along the entire $z$-axis.
-/
theorem hasWp4LogAngleDefectAt_wp4Minkowski (z₀ : ℝ) :
    HasWp4LogAngleDefectAt wp4MinkowskiU wp4MinkowskiAlpha z₀ 0 := by
  rw [hasWp4LogAngleDefectAt_iff]
  have h : (fun ρ ↦ wp4AngleDefectExpr wp4MinkowskiU wp4MinkowskiAlpha (ρ, z₀)) =
      fun _ ↦ (0 : ℝ) := by ext ρ; simp [wp4AngleDefectExpr_def, wp4MinkowskiU_def, zAxisGreen_def]
  rw [h]; exact tendsto_const_nhds

end ConicalSingularitiesAndForce

/-! ### 2. Signed-Mass 4D Schwarzschild Spacetime in Weyl–Papapetrou Coordinates -/

section SignedMassSchwarzschild4D

/-- Real sign function returning $1$ for $m > 0$, $-1$ for $m < 0$, and $0$ at $0$. -/
noncomputable def realSign (m : ℝ) : ℝ :=
  if 0 < m then 1 else if m < 0 then -1 else 0

theorem realSign_def (m : ℝ) : realSign m = if 0 < m then 1 else if m < 0 then -1 else 0 := by rfl

@[simp, grind =] theorem realSign_of_pos {m : ℝ} (hm : 0 < m) : realSign m = 1 := by
  simp [realSign_def, hm]

@[simp, grind =] theorem realSign_of_neg {m : ℝ} (hm : m < 0) : realSign m = -1 := by
  simp [realSign_def, not_lt.mpr hm.le, hm]

@[simp, grind =] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

theorem realSign_sq_of_ne_zero {m : ℝ} (hm : m ≠ 0) : realSign m ^ 2 = 1 := by
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · simp [realSign_of_neg hneg]
  · exact absurd rfl hm
  · simp [realSign_of_pos hpos]

theorem realSign_mul_abs (m : ℝ) : realSign m * |m| = m := by
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · rw [realSign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [realSign_of_pos hpos, abs_of_pos hpos]; ring

/-- Transformation from Schwarzschild coordinates $(\bar{r}, \theta)$ to 4D Weyl–Papapetrou
orbit-space coordinates $(\rho, z) = (\bar{r} \sin\theta \sqrt{1 - 2m / \bar{r}},
(\bar{r} - m) \cos\theta)$ for signed mass $m$. -/
noncomputable def wp4SchwarzschildCoord (m rBar θ : ℝ) : ℝ × ℝ :=
  (rBar * Real.sin θ * Real.sqrt (1 - 2 * m / rBar), (rBar - m) * Real.cos θ)

theorem wp4SchwarzschildCoord_def (m rBar θ : ℝ) :
    wp4SchwarzschildCoord m rBar θ =
      (rBar * Real.sin θ * Real.sqrt (1 - 2 * m / rBar), (rBar - m) * Real.cos θ) := by rfl

/-- For negative mass $m < 0$, `wp4SchwarzschildCoord m rBar θ` agrees with
$(\bar{r} \sin\theta \sqrt{1 + 2|m| / \bar{r}}, (\bar{r} + |m|) \cos\theta)$. -/
theorem wp4SchwarzschildCoord_of_neg {m : ℝ} (hm : m < 0) (rBar θ : ℝ) :
    wp4SchwarzschildCoord m rBar θ =
      (rBar * Real.sin θ * Real.sqrt (1 + 2 * |m| / rBar), (rBar + |m|) * Real.cos θ) := by
  rw [wp4SchwarzschildCoord_def, abs_of_neg hm]; ext <;> dsimp <;> ring_nf

private theorem poleDist_sq_wp4SchwarzschildCoord {m rBar : ℝ} (hr : 0 < rBar)
    (hmr : 2 * m ≤ rBar) (θ : ℝ) (ε : ℝ) (hε : ε ^ 2 = 1) :
    poleDist (ε * m) (wp4SchwarzschildCoord m rBar θ) ^ 2 =
      (rBar - m - ε * m * Real.cos θ) ^ 2 := by
  have h_nonneg : 0 ≤ 1 - 2 * m / rBar := by
    have : 0 ≤ (rBar - 2 * m) / rBar := div_nonneg (by linarith) hr.le
    rwa [sub_div, div_self hr.ne'] at this
  rw [poleDist_sq, wp4SchwarzschildCoord_def]; dsimp only
  rw [mul_pow, mul_pow, Real.sq_sqrt h_nonneg]
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hr_mul : rBar ^ 2 * (1 - 2 * m / rBar) = rBar ^ 2 - 2 * m * rBar := by
    field_simp [hr.ne']
  calc rBar ^ 2 * Real.sin θ ^ 2 * (1 - 2 * m / rBar) + ((rBar - m) * Real.cos θ - ε * m) ^ 2
      = (rBar ^ 2 * (1 - 2 * m / rBar)) * (1 - Real.cos θ ^ 2) +
          ((rBar - m) * Real.cos θ - ε * m) ^ 2 := by rw [hsin]; ring
    _ = (rBar - m - ε * m * Real.cos θ) ^ 2 +
          m ^ 2 * (1 - Real.cos θ ^ 2) * (ε ^ 2 - 1) := by rw [hr_mul]; ring
    _ = (rBar - m - ε * m * Real.cos θ) ^ 2 := by rw [hε]; ring

/-- Positive-mass Schwarzschild pole distances ($m > 0$, $\bar{r} \ge 2m$):
$r_+ = \bar{r} - m - m \cos\theta$, $r_- = \bar{r} - m + m \cos\theta$, and
$r_+ + r_- = 2(\bar{r} - m)$. -/
theorem poleDist_wp4SchwarzschildCoord_pos {m rBar θ : ℝ} (hm : 0 < m) (hmr : 2 * m ≤ rBar) :
    poleDist m (wp4SchwarzschildCoord m rBar θ) = rBar - m - m * Real.cos θ ∧
      poleDist (-m) (wp4SchwarzschildCoord m rBar θ) = rBar - m + m * Real.cos θ ∧
      poleDist m (wp4SchwarzschildCoord m rBar θ) +
        poleDist (-m) (wp4SchwarzschildCoord m rBar θ) = 2 * (rBar - m) := by
  have hr : 0 < rBar := by linarith
  have hcos := abs_le.mp (Real.abs_cos_le_one θ)
  have h_pos1 : 0 ≤ rBar - m - m * Real.cos θ := by nlinarith
  have h_pos2 : 0 ≤ rBar - m + m * Real.cos θ := by nlinarith
  have hsq1 := poleDist_sq_wp4SchwarzschildCoord hr hmr θ 1 (by norm_num)
  have hsq2 := poleDist_sq_wp4SchwarzschildCoord hr hmr θ (-1) (by norm_num)
  simp only [one_mul, neg_mul] at hsq1 hsq2
  have hp1 : poleDist m (wp4SchwarzschildCoord m rBar θ) = rBar - m - m * Real.cos θ := by
    rw [← Real.sqrt_sq (poleDist_nonneg _ _), hsq1, Real.sqrt_sq h_pos1]
  have hp2 : poleDist (-m) (wp4SchwarzschildCoord m rBar θ) = rBar - m + m * Real.cos θ := by
    rw [← Real.sqrt_sq (poleDist_nonneg _ _), hsq2, sub_neg_eq_add, Real.sqrt_sq h_pos2]
  exact ⟨hp1, hp2, by linarith⟩

/-- Negative-mass Schwarzschild pole distances ($m < 0$, $\bar{r} > 0$):
$r_+ = \bar{r} + |m| - |m| \cos\theta$, $r_- = \bar{r} + |m| + |m| \cos\theta$, and
$r_+ + r_- = 2(\bar{r} + |m|)$. -/
theorem poleDist_wp4SchwarzschildCoord_neg {m rBar θ : ℝ} (hm : m < 0) (hr : 0 < rBar) :
    poleDist |m| (wp4SchwarzschildCoord m rBar θ) = rBar + |m| - |m| * Real.cos θ ∧
      poleDist (-|m|) (wp4SchwarzschildCoord m rBar θ) = rBar + |m| + |m| * Real.cos θ ∧
      poleDist |m| (wp4SchwarzschildCoord m rBar θ) +
        poleDist (-|m|) (wp4SchwarzschildCoord m rBar θ) = 2 * (rBar + |m|) := by
  have hmr : 2 * m ≤ rBar := by linarith
  have habs : |m| = -m := abs_of_neg hm
  have hcos := abs_le.mp (Real.abs_cos_le_one θ)
  have h_pos1 : 0 ≤ rBar + |m| - |m| * Real.cos θ := by nlinarith [abs_pos.mpr hm.ne]
  have h_pos2 : 0 ≤ rBar + |m| + |m| * Real.cos θ := by nlinarith [abs_pos.mpr hm.ne]
  have hsq1 := poleDist_sq_wp4SchwarzschildCoord hr hmr θ (-1) (by norm_num)
  have hsq2 := poleDist_sq_wp4SchwarzschildCoord hr hmr θ 1 (by norm_num)
  have hp1 : poleDist |m| (wp4SchwarzschildCoord m rBar θ) = rBar + |m| - |m| * Real.cos θ := by
    have h1 : poleDist |m| (wp4SchwarzschildCoord m rBar θ) ^ 2 =
        (rBar + |m| - |m| * Real.cos θ) ^ 2 :=
      (congrArg (fun x ↦ poleDist x (wp4SchwarzschildCoord m rBar θ) ^ 2)
        (by rw [habs]; ring : |m| = (-1 : ℝ) * m)).trans (hsq1.trans (by rw [habs]; ring))
    rw [← Real.sqrt_sq (poleDist_nonneg _ _), h1, Real.sqrt_sq h_pos1]
  have hp2 : poleDist (-|m|) (wp4SchwarzschildCoord m rBar θ) = rBar + |m| + |m| * Real.cos θ := by
    have h1 : poleDist (-|m|) (wp4SchwarzschildCoord m rBar θ) ^ 2 =
        (rBar + |m| + |m| * Real.cos θ) ^ 2 :=
      (congrArg (fun x ↦ poleDist x (wp4SchwarzschildCoord m rBar θ) ^ 2)
        (by rw [habs]; ring : -|m| = (1 : ℝ) * m)).trans (hsq2.trans (by rw [habs]; ring))
    rw [← Real.sqrt_sq (poleDist_nonneg _ _), h1, Real.sqrt_sq h_pos2]
  exact ⟨hp1, hp2, by linarith⟩

/-- Recovery of the Schwarzschild redshift factor $1 - 2m / \bar{r} =
\exp(G_{\{-m < z < m\}}(\rho, z))$ in the exterior domain $\bar{r} > 2m > 0$, $\sin\theta > 0$. -/
theorem exp_intervalGreen_wp4SchwarzschildCoord {m rBar θ : ℝ} (hm : 0 < m) (hmr : 2 * m < rBar)
    (hθ : 0 < Real.sin θ) :
    Real.exp (intervalGreen (-m) m (wp4SchwarzschildCoord m rBar θ)) = 1 - 2 * m / rBar := by
  have hr : 0 < rBar := by linarith
  have h_red : 0 < 1 - 2 * m / rBar := by
    have : 0 < (rBar - 2 * m) / rBar := div_pos (by linarith) hr
    rwa [sub_div, div_self hr.ne'] at this
  have hρ : 0 < (wp4SchwarzschildCoord m rBar θ).1 := by
    rw [wp4SchwarzschildCoord_def]; exact mul_pos (mul_pos hr hθ) (Real.sqrt_pos.mpr h_red)
  obtain ⟨_, _, hsum⟩ := poleDist_wp4SchwarzschildCoord_pos hm hmr.le
  rw [intervalGreen_eq_log_poleDist_add hρ, add_comm (poleDist (-m) _), hsum]
  have h_quot : (2 * (rBar - m) + (-m - m)) / (2 * (rBar - m) - (-m - m)) = 1 - 2 * m / rBar := by
    rw [show 2 * (rBar - m) + (-m - m) = 2 * (rBar - 2 * m) by ring,
      show 2 * (rBar - m) - (-m - m) = 2 * rBar by ring,
      mul_div_mul_left _ _ two_ne_zero, sub_div, div_self hr.ne']
  rw [h_quot, Real.exp_log h_red]

private theorem sum_wp4SchwarzschildWeight (m : ℝ) :
    ∑ i : Fin 2, (![realSign m, -realSign m] : Fin 2 → ℝ) i = 0 := by
  simp [Fin.sum_univ_two]

/-- Weyl–Papapetrou metric potential $u(\rho, z)$ of the 4D signed-mass Schwarzschild spacetime
with mass parameter $m \in \mathbb{R}$. -/
noncomputable def wp4SchwarzschildU (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  wp4RayComboU Finset.univ ![realSign m, -realSign m] ![-|m|, |m|] p

theorem wp4SchwarzschildU_def (m : ℝ) (p : ℝ × ℝ) :
    wp4SchwarzschildU m p =
      wp4RayComboU Finset.univ ![realSign m, -realSign m] ![-|m|, |m|] p := by rfl

/-- Weyl–Papapetrou conformal factor $\alpha(\rho, z)$ of the 4D signed-mass Schwarzschild
spacetime with mass parameter $m \in \mathbb{R}$. -/
noncomputable def wp4SchwarzschildAlpha (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  wp4RayComboAlpha Finset.univ ![realSign m, -realSign m] ![-|m|, |m|] p

theorem wp4SchwarzschildAlpha_def (m : ℝ) (p : ℝ × ℝ) :
    wp4SchwarzschildAlpha m p =
      wp4RayComboAlpha Finset.univ ![realSign m, -realSign m] ![-|m|, |m|] p := by rfl

private theorem lowerRayCombo_wp4Schwarzschild (m : ℝ) (p : ℝ × ℝ) :
    lowerRayCombo Finset.univ ![realSign m, -realSign m] ![-|m|, |m|] p =
      -realSign m * intervalGreen (-|m|) |m| p := by
  rw [lowerRayCombo_def, Fin.sum_univ_two, intervalGreen_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- For positive mass $m > 0$ and $\rho > 0$, the Schwarzschild potential satisfies
$u = 2 \log \rho - G_{\{-m < z < m\}} = G_{\{z > m\}} + G_{\{z < -m\}}$. -/
theorem wp4SchwarzschildU_of_pos {m : ℝ} (hm : 0 < m) {p : ℝ × ℝ} (hp : 0 < p.1) :
    wp4SchwarzschildU m p = zAxisGreen p - intervalGreen (-m) m p ∧
      wp4SchwarzschildU m p = upperRayGreen m p + lowerRayGreen (-m) p := by
  have h1 : wp4SchwarzschildU m p = zAxisGreen p - intervalGreen (-m) m p := by
    rw [wp4SchwarzschildU_def, wp4RayComboU_def, lowerRayCombo_wp4Schwarzschild,
      realSign_of_pos hm, abs_of_pos hm]; ring
  refine ⟨h1, ?_⟩
  rw [h1, intervalGreen_def, ← lowerRayGreen_add_upperRayGreen (a := m) hp]; ring

/-- For negative mass $m < 0$ and $\rho > 0$, the Schwarzschild potential satisfies
$u = 2 \log \rho + G_{\{-|m| < z < |m|\}} = G_{\{z > -|m|\}} + G_{\{z < |m|\}}$. -/
theorem wp4SchwarzschildU_of_neg {m : ℝ} (hm : m < 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    wp4SchwarzschildU m p = zAxisGreen p + intervalGreen (-|m|) |m| p ∧
      wp4SchwarzschildU m p = upperRayGreen (-|m|) p + lowerRayGreen |m| p := by
  have h1 : wp4SchwarzschildU m p = zAxisGreen p + intervalGreen (-|m|) |m| p := by
    rw [wp4SchwarzschildU_def, wp4RayComboU_def, lowerRayCombo_wp4Schwarzschild,
      realSign_of_neg hm]; ring
  refine ⟨h1, ?_⟩
  rw [h1, intervalGreen_def, ← lowerRayGreen_add_upperRayGreen (a := -|m|) hp]; ring

/-- Closed-form pole-distance expression for `wp4SchwarzschildAlpha m` for any $m \neq 0$ on
`meridionalHalfPlane`:
$$\alpha = \frac{1}{2} \log\left[\frac{(r_+ + r_-)^2 - 4m^2}{4 r_+ r_-}\right] + \frac{1}{2} u -
\log \rho.$$ -/
theorem wp4SchwarzschildAlpha_eq_closedForm {m : ℝ} (hm : m ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.1) :
    wp4SchwarzschildAlpha m p =
      (1 / 2) * Real.log (((poleDist |m| p + poleDist (-|m|) p) ^ 2 - 4 * m ^ 2) /
          (4 * poleDist |m| p * poleDist (-|m|) p)) +
        (1 / 2) * wp4SchwarzschildU m p - Real.log p.1 := by
  set rp := poleDist |m| p
  set rm := poleDist (-|m|) p
  have hrp : 0 < rp := poleDist_pos_of_fst_pos hp
  have hrm : 0 < rm := poleDist_pos_of_fst_pos hp
  have hs2 : realSign m ^ 2 = 1 := realSign_sq_of_ne_zero hm
  have h_quad_sum :
      ∑ i : Fin 2, ∑ j : Fin 2,
        (![realSign m, -realSign m] : Fin 2 → ℝ) i *
          (![realSign m, -realSign m] : Fin 2 → ℝ) j *
          rayPairQuad ((![-|m|, |m|] : Fin 2 → ℝ) i) ((![-|m|, |m|] : Fin 2 → ℝ) j) p =
      Real.log rm + Real.log rp - 2 * rayPairQuad (-|m|) |m| p := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rayPairQuad_self,
      rayPairQuad_comm |m| (-|m|)]
    calc realSign m * realSign m * Real.log rm +
          realSign m * -realSign m * rayPairQuad (-|m|) |m| p +
          (-realSign m * realSign m * rayPairQuad (-|m|) |m| p +
            -realSign m * -realSign m * Real.log rp)
        = realSign m ^ 2 * (Real.log rm + Real.log rp - 2 * rayPairQuad (-|m|) |m| p) := by ring
      _ = Real.log rm + Real.log rp - 2 * rayPairQuad (-|m|) |m| p := by rw [hs2, one_mul]
  have h_arg_eq : (rm * rp + (p.1 ^ 2 + (p.2 - -|m|) * (p.2 - |m|))) / 2 =
      ((rp + rm) ^ 2 - 4 * m ^ 2) / 4 := by
    have := poleDist_sq |m| p; have := poleDist_sq (-|m|) p; have := sq_abs m; linarith
  have h_num_pos : 0 < (rp + rm) ^ 2 - 4 * m ^ 2 := by
    have hprod := mul_pos
      (add_pos (lowerRayArg_pos_of_fst_pos (a := -|m|) hp)
        (upperRayArg_pos_of_fst_pos (b := |m|) hp))
      (add_pos (upperRayArg_pos_of_fst_pos (b := -|m|) hp)
        (lowerRayArg_pos_of_fst_pos (a := |m|) hp))
    have h_id : (lowerRayArg (-|m|) p + upperRayArg |m| p) *
        (upperRayArg (-|m|) p + lowerRayArg |m| p) = (rp + rm) ^ 2 - 4 * m ^ 2 := by
      rw [lowerRayArg_def, upperRayArg_def, upperRayArg_def, lowerRayArg_def]
      dsimp only [rp, rm]; have := sq_abs m; nlinarith
    rwa [h_id] at hprod
  have h_log : -(1 / 2) * (Real.log rm + Real.log rp - 2 * rayPairQuad (-|m|) |m| p) =
      (1 / 2) * Real.log (((rp + rm) ^ 2 - 4 * m ^ 2) / (4 * rp * rm)) := by
    rw [rayPairQuad_def, h_arg_eq]
    have h4_pos : 0 < ((rp + rm) ^ 2 - 4 * m ^ 2) / 4 := div_pos h_num_pos (by norm_num)
    have h_prod_pos : 0 < rp * rm := mul_pos hrp hrm
    have h_quot : (((rp + rm) ^ 2 - 4 * m ^ 2) / 4) / (rp * rm) =
        ((rp + rm) ^ 2 - 4 * m ^ 2) / (4 * rp * rm) := by rw [div_div]; congr 1; ring
    rw [← h_quot, Real.log_div h4_pos.ne' h_prod_pos.ne', Real.log_mul hrp.ne' hrm.ne']; ring
  rw [wp4SchwarzschildAlpha_def, wp4RayComboAlpha_def, wp4SchwarzschildU_def, wp4RayComboU_def,
    zAxisGreen_def, h_quad_sum]
  linarith [h_log]

/-- The signed-mass 4D Schwarzschild solution satisfies the static axisymmetric vacuum Einstein
system `IsWp4VacuumOn meridionalHalfPlane` for every $m \in \mathbb{R}$. -/
theorem isWp4VacuumOn_wp4Schwarzschild (m : ℝ) :
    IsWp4VacuumOn meridionalHalfPlane (wp4SchwarzschildU m) (wp4SchwarzschildAlpha m) := by
  refine isWp4VacuumOn_of_uBar isOpen_meridionalHalfPlane Subset.rfl
    (uBar := lowerRayCombo Finset.univ ![realSign m, -realSign m] ![-|m|, |m|])
    (contDiffOn_wp4RayComboU _ _ _) (contDiffOn_lowerRayCombo _ _ _)
    (contDiffOn_wp4RayComboAlpha _ _ _) (isAxisymmetricHarmonicOn_wp4RayComboU _ _ _)
    (fun p _ ↦ by rw [wp4SchwarzschildU_def, wp4RayComboU_def, zAxisGreen_def])
    (fun p hp ↦ partialRho_wp4RayComboAlpha_sub_half _ _ _ (sum_wp4SchwarzschildWeight m) hp)
    (fun p hp ↦ partialZ_wp4RayComboAlpha_sub_half _ _ _ (sum_wp4SchwarzschildWeight m) hp)

/-- Vanishing of the full 4D coordinate Ricci curvature tensor `wp4RicciTensor` for the signed-mass
Schwarzschild spacetime on `wp4Domain`. -/
theorem wp4RicciTensor_wp4Schwarzschild_eq_zero (m : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ wp4Domain)
    (j k : Fin 4) :
    wp4RicciTensor (wp4SchwarzschildU m) (wp4SchwarzschildAlpha m) x j k = 0 :=
  (wp4RicciTensor_eq_zero_iff_isWp4VacuumOn isOpen_meridionalHalfPlane Subset.rfl
    (contDiffOn_wp4RayComboU _ _ _) (contDiffOn_wp4RayComboAlpha _ _ _)).mpr
    (isWp4VacuumOn_wp4Schwarzschild m) x (pair_mem_meridionalHalfPlane_iff.mpr hx) j k

/-- Vanishing logarithmic angle defect ($b = 0$) on the semi-infinite north axis rod $z_0 > |m|$. -/
theorem hasWp4LogAngleDefectAt_wp4Schwarzschild_north (m : ℝ) {z₀ : ℝ} (hz : |m| < z₀) :
    HasWp4LogAngleDefectAt (wp4SchwarzschildU m) (wp4SchwarzschildAlpha m) z₀ 0 := by
  rw [hasWp4LogAngleDefectAt_iff]
  refine (tendsto_wp4RayCombo_defect_north Finset.univ ![realSign m, -realSign m] ![-|m|, |m|]
    (sum_wp4SchwarzschildWeight m) ?_).congr fun _ ↦ rfl
  exact Fin.forall_fin_two.mpr
    ⟨fun _ ↦ by simp only [Matrix.cons_val_zero]; linarith [abs_nonneg m],
      fun _ ↦ by simp only [Matrix.cons_val_one]; dsimp; exact hz⟩

/-- Vanishing logarithmic angle defect ($b = 0$) on the semi-infinite south axis rod $z_0 < -|m|$.
-/
theorem hasWp4LogAngleDefectAt_wp4Schwarzschild_south (m : ℝ) {z₀ : ℝ} (hz : z₀ < -|m|) :
    HasWp4LogAngleDefectAt (wp4SchwarzschildU m) (wp4SchwarzschildAlpha m) z₀ 0 := by
  rw [hasWp4LogAngleDefectAt_iff]
  refine (tendsto_wp4RayCombo_defect_south Finset.univ ![realSign m, -realSign m] ![-|m|, |m|]
    (sum_wp4SchwarzschildWeight m) ?_).congr fun _ ↦ rfl
  exact Fin.forall_fin_two.mpr
    ⟨fun _ ↦ by simp only [Matrix.cons_val_zero]; exact hz,
      fun _ ↦ by simp only [Matrix.cons_val_one]; dsimp; linarith [abs_nonneg m]⟩

/-- Boundedness and explicit limit of `wp4SchwarzschildU m` on the horizon rod $(-m, m)$ for
$m > 0$: as $\rho \to 0^+$, $u(\rho, z) \to \log(4 (z + m)(m - z))$. -/
theorem tendsto_wp4SchwarzschildU_horizonRod {m z : ℝ} (hm : 0 < m) (hz1 : -m < z) (hz2 : z < m) :
    Tendsto (fun ρ ↦ wp4SchwarzschildU m (ρ, z)) (𝓝[>] 0)
      (𝓝 (Real.log (4 * (z + m) * (m - z)))) := by
  have ht := (tendsto_intervalGreen_sub_two_log_nhdsWithin_zero hz1 hz2).neg
  rw [neg_neg, sub_neg_eq_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [(wp4SchwarzschildU_of_pos hm (p := (ρ, z)) hρ).1, zAxisGreen_apply]; ring

/-- Negative-mass singularity rod blow-up of $u$: for $m < 0$ and $z \in (-|m|, |m|)$,
$u(\rho, z) - 4 \log \rho \to -\log(4 (z + |m|)(|m| - z))$ as $\rho \to 0^+$. -/
theorem tendsto_wp4SchwarzschildU_nmsRod {m z : ℝ} (hm : m < 0) (hz1 : -|m| < z) (hz2 : z < |m|) :
    Tendsto (fun ρ ↦ wp4SchwarzschildU m (ρ, z) - 4 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-Real.log (4 * (z + |m|) * (|m| - z)))) := by
  have ht := tendsto_intervalGreen_sub_two_log_nhdsWithin_zero hz1 hz2
  rw [sub_neg_eq_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [(wp4SchwarzschildU_of_neg hm (p := (ρ, z)) hρ).1, zAxisGreen_apply]; ring

/-- Negative-mass singularity rod blow-up of $\alpha$: for $m < 0$ and $z \in (-|m|, |m|)$,
$\alpha(\rho, z) - 2 \log \rho$ converges to a finite limit as $\rho \to 0^+$, establishing
$\alpha = 2 \log \rho + O(1)$ on the NMS rod. -/
theorem tendsto_wp4SchwarzschildAlpha_nmsRod {m z : ℝ} (hm : m < 0)
    (hz1 : -|m| < z) (hz2 : z < |m|) :
    Tendsto (fun ρ ↦ wp4SchwarzschildAlpha m (ρ, z) - 2 * Real.log ρ) (𝓝[>] 0)
      (𝓝 (-(1 / 2) * Real.log (4 * (z + |m|) * (|m| - z)) +
        (1 / 2) * Real.log ((2 * |m|) ^ 2 / (4 * (z + |m|) * (|m| - z))) -
        (1 / 2) * (Real.log (z + |m|) + Real.log (|m| - z)))) := by
  have h1 := (tendsto_intervalGreen_sub_two_log_nhdsWithin_zero hz1 hz2).const_mul (1 / 2 : ℝ)
  rw [sub_neg_eq_add] at h1
  have h2 := tendsto_rayPairQuad_nhdsWithin_zero_of_lt_of_gt hz1 hz2
  rw [show |m| - -|m| = 2 * |m| by ring, sub_neg_eq_add] at h2
  have h3a : Tendsto (fun ρ ↦ Real.log (poleDist (-|m|) (ρ, z))) (𝓝[>] 0)
      (𝓝 (Real.log (z + |m|))) := by
    have hc : Continuous fun ρ : ℝ ↦ poleDist (-|m|) (ρ, z) :=
      (continuous_poleDist (-|m|)).comp (continuous_id.prodMk continuous_const)
    have h0 : poleDist (-|m|) (0, z) = z + |m| := by
      rw [poleDist_zero_fst, sub_neg_eq_add, abs_of_pos (by linarith)]
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt.log (by rw [h0]; linarith)).tendsto
  have h3b : Tendsto (fun ρ ↦ Real.log (poleDist |m| (ρ, z))) (𝓝[>] 0)
      (𝓝 (Real.log (|m| - z))) := by
    have hc : Continuous fun ρ : ℝ ↦ poleDist |m| (ρ, z) :=
      (continuous_poleDist |m|).comp (continuous_id.prodMk continuous_const)
    have h0 : poleDist |m| (0, z) = |m| - z := by
      rw [poleDist_zero_fst, abs_of_neg (by linarith), neg_sub]
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt.log (by rw [h0]; linarith)).tendsto
  have htot := (h1.add h2).sub ((h3a.add h3b).const_mul (1 / 2 : ℝ))
  rw [show (1 / 2) * -Real.log (4 * (z + |m|) * (|m| - z)) =
      -(1 / 2) * Real.log (4 * (z + |m|) * (|m| - z)) by ring] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ _
  rw [wp4SchwarzschildAlpha_def, wp4RayComboAlpha_def, lowerRayCombo_wp4Schwarzschild,
    realSign_of_neg hm]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rayPairQuad_self, rayPairQuad_comm |m| (-|m|)]
  ring

end SignedMassSchwarzschild4D

/-! ### 3. 4D Komar Sphere Integral at Spatial Infinity -/

section KomarSphereIntegral4D

/-- Spherical-to-meridional polar coordinate map $(r, \theta) \mapsto (r \sin\theta, r \cos\theta)$.
-/
noncomputable def wp4Polar (r θ : ℝ) : ℝ × ℝ := (r * Real.sin θ, r * Real.cos θ)
theorem wp4Polar_def (r θ : ℝ) : wp4Polar r θ = (r * Real.sin θ, r * Real.cos θ) := by rfl
@[simp, grind =] theorem wp4Polar_fst (r θ : ℝ) : (wp4Polar r θ).1 = r * Real.sin θ := by rfl
@[simp, grind =] theorem wp4Polar_snd (r θ : ℝ) : (wp4Polar r θ).2 = r * Real.cos θ := by rfl

/-- Radial spherical derivative $\partial_r \bar{u}(r \sin\theta, r \cos\theta)$ of an orbit-space
potential $\bar{u}$. -/
noncomputable def wp4PolarRadialDeriv (uBar : ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  deriv (fun s ↦ uBar (wp4Polar s θ)) r

theorem wp4PolarRadialDeriv_def (uBar : ℝ × ℝ → ℝ) (r θ : ℝ) :
    wp4PolarRadialDeriv uBar r θ = deriv (fun s ↦ uBar (wp4Polar s θ)) r := by rfl

/-- Chain-rule decomposition
$\partial_r \bar{u}(r \sin\theta, r \cos\theta) = \bar{u}_\rho \sin\theta + \bar{u}_z \cos\theta$
at any differentiable point. -/
theorem wp4PolarRadialDeriv_eq {uBar : ℝ × ℝ → ℝ} {r θ : ℝ}
    (hd : DifferentiableAt ℝ uBar (wp4Polar r θ)) :
    wp4PolarRadialDeriv uBar r θ =
      partialRho uBar (wp4Polar r θ) * Real.sin θ +
        partialZ uBar (wp4Polar r θ) * Real.cos θ := by
  have hpolar : HasFDerivAt (fun s : ℝ ↦ wp4Polar s θ)
      ((ContinuousLinearMap.toSpanSingleton ℝ (Real.sin θ)).prod
        (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos θ))) r := by
    simpa [wp4Polar_def, one_mul] using
      (((hasDerivAt_id r).mul_const (Real.sin θ)).hasFDerivAt).prodMk
        (((hasDerivAt_id r).mul_const (Real.cos θ)).hasFDerivAt)
  have hcomp := (hd.hasFDerivAt.comp r hpolar).hasDerivAt
  have hfderiv : (fderiv ℝ uBar (wp4Polar r θ)) ((1 : ℝ) • Real.sin θ, (1 : ℝ) • Real.cos θ) =
      partialRho uBar (wp4Polar r θ) * Real.sin θ +
        partialZ uBar (wp4Polar r θ) * Real.cos θ := by
    rw [one_smul, one_smul, show (Real.sin θ, Real.cos θ) =
        Real.sin θ • ((1 : ℝ), (0 : ℝ)) + Real.cos θ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialRho_eq_fderiv hd, ← partialZ_eq_fderiv hd]
    ring
  exact (wp4PolarRadialDeriv_def uBar r θ).trans (hcomp.deriv.trans hfderiv)

/-- Exact bridge $r\,\partial_r \bar{u}(r \sin\theta, r \cos\theta) = (\rho \partial_\rho +
z \partial_z)\bar{u}(\rho, z)$ between the spherical radial derivative and the Euler operator. -/
theorem mul_wp4PolarRadialDeriv_eq_euler {uBar : ℝ × ℝ → ℝ} {r θ : ℝ}
    (hd : DifferentiableAt ℝ uBar (wp4Polar r θ)) :
    r * wp4PolarRadialDeriv uBar r θ =
      (wp4Polar r θ).1 * partialRho uBar (wp4Polar r θ) +
        (wp4Polar r θ).2 * partialZ uBar (wp4Polar r θ) := by
  rw [wp4PolarRadialDeriv_eq hd, wp4Polar_fst, wp4Polar_snd]; ring

/-- Polar-coordinate integrand $\bar{u}_r(r, \theta) \cdot \mathrm{scale}(r, \theta) \cdot r^2
\sin\theta$ of the 4D Komar sphere integral. -/
noncomputable def wp4KomarPolarIntegrand (uBarr scale : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  uBarr r θ * scale r θ * r ^ 2 * Real.sin θ

theorem wp4KomarPolarIntegrand_def (uBarr scale : ℝ → ℝ → ℝ) (r θ : ℝ) :
    wp4KomarPolarIntegrand uBarr scale r θ = uBarr r θ * scale r θ * r ^ 2 * Real.sin θ := by rfl

/-- Cylindrical-to-polar pullback identity on $S^2_r$: pulling back
$\rho \cdot \mathrm{scale}(-\bar{u}_\rho\,dz + \bar{u}_z\,d\rho)$ along $\rho = r \sin\theta$,
$z = r \cos\theta$ yields `wp4KomarPolarIntegrand`. -/
theorem wp4KomarPolarIntegrand_eq_cylindrical (uBarRho uBarZ uBarr scale : ℝ → ℝ → ℝ)
    (r θ : ℝ) (hr : uBarr r θ = uBarRho r θ * Real.sin θ + uBarZ r θ * Real.cos θ) :
    (r * Real.sin θ) * scale r θ *
        (-uBarRho r θ * (-r * Real.sin θ) + uBarZ r θ * (r * Real.cos θ)) =
      wp4KomarPolarIntegrand uBarr scale r θ := by
  rw [wp4KomarPolarIntegrand_def, hr]; ring

/-- Two-dimensional 4D Komar mass integral over the coordinate sphere $S^2_r$:
$M(r) = -\frac{1}{8\pi} \int_0^{2\pi} \int_0^\pi \bar{u}_r(r, \theta)\,\mathrm{scale}(r, \theta)
\,r^2 \sin\theta\,d\theta\,d\phi$. -/
noncomputable def wp4KomarSphereIntegral (uBarr scale : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / (8 * Real.pi)) *
    ∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      wp4KomarPolarIntegrand uBarr scale r θ

theorem wp4KomarSphereIntegral_def (uBarr scale : ℝ → ℝ → ℝ) (r : ℝ) :
    wp4KomarSphereIntegral uBarr scale r =
      -(1 / (8 * Real.pi)) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
          wp4KomarPolarIntegrand uBarr scale r θ := by rfl

/-- Genuine $e^{2\alpha - \bar{u}}$-weighted 4D Komar sphere integral evaluated on orbit-space
potentials $(\bar{u}, \alpha)$ at radius $r$. -/
noncomputable def wp4KomarMassAtRadius (uBar α : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  wp4KomarSphereIntegral (wp4PolarRadialDeriv uBar)
    (fun s θ ↦ Real.exp (2 * α (wp4Polar s θ) - uBar (wp4Polar s θ))) r

theorem wp4KomarMassAtRadius_def (uBar α : ℝ × ℝ → ℝ) (r : ℝ) :
    wp4KomarMassAtRadius uBar α r =
      wp4KomarSphereIntegral (wp4PolarRadialDeriv uBar)
        (fun s θ ↦ Real.exp (2 * α (wp4Polar s θ) - uBar (wp4Polar s θ))) r := by rfl

/-- Exact Hodge-star unweighted 4D Komar sphere integral evaluated on an orbit-space potential
$\bar{u}$ at radius $r$. -/
noncomputable def wp4KomarMassHodgeAtRadius (uBar : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  wp4KomarSphereIntegral (wp4PolarRadialDeriv uBar) (fun _ _ ↦ 1) r

theorem wp4KomarMassHodgeAtRadius_def (uBar : ℝ × ℝ → ℝ) (r : ℝ) :
    wp4KomarMassHodgeAtRadius uBar r =
      wp4KomarSphereIntegral (wp4PolarRadialDeriv uBar) (fun _ _ ↦ 1) r := by rfl

/-- Uniform-in-angle 4D Komar mass limit over $S^2_r$: if for sufficiently large $r$, the polar
integrand is `IntervalIntegrable` on $[0, \pi]$ and
$|(\bar{u}_r(r, \theta)\,\mathrm{scale}(r, \theta)\,r^2 + 2m) \sin\theta| \le E(r)$ for all
$\theta \in [0, \pi]$ with $E(r) \to 0$ as $r \to \infty$, then `wp4KomarSphereIntegral uBarr scale
r` converges to $m$. -/
theorem tendsto_wp4KomarSphereIntegral {uBarr scale : ℝ → ℝ → ℝ} {E : ℝ → ℝ} (m : ℝ)
    (hint : ∀ᶠ r in atTop,
      IntervalIntegrable (wp4KomarPolarIntegrand uBarr scale r) volume 0 Real.pi)
    (hbound : ∀ᶠ r in atTop, ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      |(uBarr r θ * scale r θ * r ^ 2 + 2 * m) * Real.sin θ| ≤ E r)
    (hE : Tendsto E atTop (𝓝 0)) :
    Tendsto (wp4KomarSphereIntegral uBarr scale) atTop (𝓝 m) := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsin_int : ∀ c : ℝ, IntervalIntegrable (fun θ ↦ c * Real.sin θ) volume 0 Real.pi :=
    fun c ↦ (continuous_const.mul Real.continuous_sin).intervalIntegrable 0 Real.pi
  have h_base : ∫ θ in (0 : ℝ)..Real.pi, (-2 * m) * Real.sin θ = -4 * m := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]; ring
  have h_diff_ev : ∀ᶠ r in atTop,
      |wp4KomarSphereIntegral uBarr scale r - m| ≤ (Real.pi / 4) * E r := by
    filter_upwards [hint, hbound] with r hr_int hr_bd
    have h_phi : wp4KomarSphereIntegral uBarr scale r =
        -(1 / 4) * ∫ θ in (0 : ℝ)..Real.pi, wp4KomarPolarIntegrand uBarr scale r θ := by
      rw [wp4KomarSphereIntegral_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]; ring
    have h_m : m = -(1 / 4) * ∫ θ in (0 : ℝ)..Real.pi, (-2 * m) * Real.sin θ := by rw [h_base]; ring
    have h_sub : wp4KomarSphereIntegral uBarr scale r - m =
        -(1 / 4) * ∫ θ in (0 : ℝ)..Real.pi,
          (uBarr r θ * scale r θ * r ^ 2 + 2 * m) * Real.sin θ := by
      conv_lhs => rw [h_phi, h_m]
      rw [← mul_sub, ← intervalIntegral.integral_sub hr_int (hsin_int (-2 * m))]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [wp4KomarPolarIntegrand_def]; ring
    have h_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
      (C := E r) (f := fun θ ↦ (uBarr r θ * scale r θ * r ^ 2 + 2 * m) * Real.sin θ)
      fun θ hθ ↦ by
        rw [uIoc_of_le hpi] at hθ; rw [Real.norm_eq_abs]; exact hr_bd θ ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hpi] at h_norm
    rw [h_sub, abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]; linarith
  have h_zero : Tendsto (fun r ↦ (Real.pi / 4) * E r) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub h_zero)
    (by simpa using tendsto_const_nhds.add h_zero)
    (h_diff_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).2])
    (h_diff_ev.mono fun r hr ↦ by linarith [(abs_sub_le_iff.mp hr).1])

end KomarSphereIntegral4D

end Papers.arxiv_2105_13260
