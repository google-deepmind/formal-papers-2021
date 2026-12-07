module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_01513.WentePolar
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2104_01513.WentePotential
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Wente's Inequality and Cyclic Symmetry for Compactly Supported Test Functions

This module proves Wente's compensated-compactness trilinear inequality for smooth compactly
supported planar functions `c, a, b : ℝ² → ℝ`:

`|(∫ x : ℝ², c x * jac2D a b x)| ≤`
`  √(∫ x : ℝ², ‖∇c x‖²) * √(∫ x : ℝ², ‖∇a x‖²) * √(∫ x : ℝ², ‖∇b x‖²)`,

together with cyclic symmetry `∫ c * jac2D a b = ∫ a * jac2D b c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Wente's Inequality for Smooth Compactly Supported Functions -/

/-- Planar Jacobian determinant `a_x b_y - a_y b_x` for functions `a, b : ℝ² → ℝ`. -/
@[expose] def jac2D (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ a x wBasisX * fderiv ℝ b x wBasisY -
    fderiv ℝ a x wBasisY * fderiv ℝ b x wBasisX

/-- Unfolding equality for `jac2D`. -/
lemma jac2D_def (a b : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    jac2D a b x = fderiv ℝ a x wBasisX * fderiv ℝ b x wBasisY -
      fderiv ℝ a x wBasisY * fderiv ℝ b x wBasisX := rfl

private lemma secondFDeriv_comm_basis {b : E2 → ℝ} (hb : ContDiff ℝ 2 b) (x v w : E2) :
    fderiv ℝ (fun y ↦ fderiv ℝ b y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ b y w) x v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ b) x :=
    (hb.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ b y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ b) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ b y w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ b) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdiff.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact (hb.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

private lemma contDiff_fderiv_apply_one {b : E2 → ℝ} (hb : ContDiff ℝ 2 b) (v : E2) :
    ContDiff ℝ 1 (fun y : E2 ↦ fderiv ℝ b y v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hb.fderiv_right (m := 1) le_rfl)

private lemma integral_jac2D_eq_zero {a b : E2 → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hb_cd : ContDiff ℝ 2 b)
    (ha_supp : HasCompactSupport a) :
    ∫ x : E2, jac2D a b x = 0 := by
  let φ₁ : E2 → ℝ := fun x ↦ a x * fderiv ℝ b x wBasisY
  let φ₂ : E2 → ℝ := fun x ↦ a x * fderiv ℝ b x wBasisX
  have ha1 : ContDiff ℝ 1 a := ha_cd.of_le (by decide)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := ha1.mul (contDiff_fderiv_apply_one hb_cd wBasisY)
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := ha1.mul (contDiff_fderiv_apply_one hb_cd wBasisX)
  have hφ₁_supp : HasCompactSupport φ₁ := ha_supp.mul_right
  have hφ₂_supp : HasCompactSupport φ₂ := ha_supp.mul_right
  have hpt : ∀ x : E2, jac2D a b x = fderiv ℝ φ₁ x wBasisX - fderiv ℝ φ₂ x wBasisY := by
    intro x
    have ha_d : DifferentiableAt ℝ a x := ha1.differentiable one_ne_zero x
    have hby_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y wBasisY) x :=
      (contDiff_fderiv_apply_one hb_cd wBasisY).differentiable one_ne_zero x
    have hbx_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y wBasisX) x :=
      (contDiff_fderiv_apply_one hb_cd wBasisX).differentiable one_ne_zero x
    have hfd1 := (ha_d.hasFDerivAt.mul hby_d.hasFDerivAt).fderiv
    have hfd2 := (ha_d.hasFDerivAt.mul hbx_d.hasFDerivAt).fderiv
    have he1 : fderiv ℝ φ₁ x wBasisX =
        fderiv ℝ a x wBasisX * fderiv ℝ b x wBasisY +
          a x * fderiv ℝ (fun y ↦ fderiv ℝ b y wBasisY) x wBasisX := by
      change fderiv ℝ (a * fun y ↦ fderiv ℝ b y wBasisY) x wBasisX = _
      rw [hfd1]; simp; ring
    have he2 : fderiv ℝ φ₂ x wBasisY =
        fderiv ℝ a x wBasisY * fderiv ℝ b x wBasisX +
          a x * fderiv ℝ (fun y ↦ fderiv ℝ b y wBasisX) x wBasisY := by
      change fderiv ℝ (a * fun y ↦ fderiv ℝ b y wBasisX) x wBasisY = _
      rw [hfd2]; simp; ring
    rw [he1, he2, secondFDeriv_comm_basis hb_cd x wBasisY wBasisX]
    dsimp only [jac2D]; ring
  have hint1 : Integrable (fun x : E2 ↦ fderiv ℝ φ₁ x wBasisX) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (hφ₁_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ₁_supp wBasisX)
  have hint2 : Integrable (fun x : E2 ↦ fderiv ℝ φ₂ x wBasisY) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (hφ₂_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ₂_supp wBasisY)
  rw [funext hpt, integral_sub hint1 hint2,
    integral_fderiv_wBasisX_eq_zero hφ₁_cd hφ₁_supp,
    integral_fderiv_wBasisY_eq_zero hφ₂_cd hφ₂_supp, sub_zero]

lemma integral_mul_jac2D_cyclic {c a b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_cd : ContDiff ℝ 2 c) (ha_cd : ContDiff ℝ 2 a) (hb_cd : ContDiff ℝ 2 b)
    (hc_supp : HasCompactSupport c) (ha_supp : HasCompactSupport a) :
    ∫ x : EuclideanSpace ℝ (Fin 2), c x * jac2D a b x =
      ∫ x : EuclideanSpace ℝ (Fin 2), a x * jac2D b c x := by
  let ca : E2 → ℝ := fun x ↦ c x * a x
  let φ₁ : E2 → ℝ := fun x ↦ ca x * fderiv ℝ b x wBasisY
  let φ₂ : E2 → ℝ := fun x ↦ ca x * fderiv ℝ b x wBasisX
  have hc1 : ContDiff ℝ 1 c := hc_cd.of_le (by decide)
  have ha1 : ContDiff ℝ 1 a := ha_cd.of_le (by decide)
  have hca1 : ContDiff ℝ 1 ca := hc1.mul ha1
  have hca_supp : HasCompactSupport ca := hc_supp.mul_right
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := hca1.mul (contDiff_fderiv_apply_one hb_cd wBasisY)
  have hφ₂_cd : ContDiff ℝ 1 φ₂ := hca1.mul (contDiff_fderiv_apply_one hb_cd wBasisX)
  have hφ₁_supp : HasCompactSupport φ₁ := hca_supp.mul_right
  have hφ₂_supp : HasCompactSupport φ₂ := hca_supp.mul_right
  have hpt : ∀ x : E2, c x * jac2D a b x - a x * jac2D b c x =
      fderiv ℝ φ₁ x wBasisX - fderiv ℝ φ₂ x wBasisY := by
    intro x
    have hc_d : DifferentiableAt ℝ c x := hc1.differentiable one_ne_zero x
    have ha_d : DifferentiableAt ℝ a x := ha1.differentiable one_ne_zero x
    have hca_d : DifferentiableAt ℝ ca x := hca1.differentiable one_ne_zero x
    have hby_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y wBasisY) x :=
      (contDiff_fderiv_apply_one hb_cd wBasisY).differentiable one_ne_zero x
    have hbx_d : DifferentiableAt ℝ (fun y ↦ fderiv ℝ b y wBasisX) x :=
      (contDiff_fderiv_apply_one hb_cd wBasisX).differentiable one_ne_zero x
    have hfdca := (hc_d.hasFDerivAt.mul ha_d.hasFDerivAt).fderiv
    have hfd1 := (hca_d.hasFDerivAt.mul hby_d.hasFDerivAt).fderiv
    have hfd2 := (hca_d.hasFDerivAt.mul hbx_d.hasFDerivAt).fderiv
    have hca_x : fderiv ℝ ca x wBasisX =
        c x * fderiv ℝ a x wBasisX + a x * fderiv ℝ c x wBasisX := by
      change fderiv ℝ (c * a) x wBasisX = _; rw [hfdca]; simp
    have hca_y : fderiv ℝ ca x wBasisY =
        c x * fderiv ℝ a x wBasisY + a x * fderiv ℝ c x wBasisY := by
      change fderiv ℝ (c * a) x wBasisY = _; rw [hfdca]; simp
    have he1 : fderiv ℝ φ₁ x wBasisX =
        fderiv ℝ ca x wBasisX * fderiv ℝ b x wBasisY +
          ca x * fderiv ℝ (fun y ↦ fderiv ℝ b y wBasisY) x wBasisX := by
      change fderiv ℝ (ca * fun y ↦ fderiv ℝ b y wBasisY) x wBasisX = _
      rw [hfd1]; simp; ring
    have he2 : fderiv ℝ φ₂ x wBasisY =
        fderiv ℝ ca x wBasisY * fderiv ℝ b x wBasisX +
          ca x * fderiv ℝ (fun y ↦ fderiv ℝ b y wBasisX) x wBasisY := by
      change fderiv ℝ (ca * fun y ↦ fderiv ℝ b y wBasisX) x wBasisY = _
      rw [hfd2]; simp; ring
    rw [he1, he2, hca_x, hca_y, secondFDeriv_comm_basis hb_cd x wBasisY wBasisX]
    dsimp only [jac2D, ca]; ring
  have hint_l : Integrable (fun x : E2 ↦ c x * jac2D a b x) volume := by
    have hcont : Continuous (fun x : E2 ↦ c x * jac2D a b x) :=
      hc1.continuous.mul
        ((((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
          (ha_cd.continuous_fderiv two_ne_zero)).mul
            ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
              (hb_cd.continuous_fderiv two_ne_zero))).sub
          (((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
            (ha_cd.continuous_fderiv two_ne_zero)).mul
              ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
                (hb_cd.continuous_fderiv two_ne_zero))))
    exact hcont.integrable_of_hasCompactSupport hc_supp.mul_right
  have hint_r : Integrable (fun x : E2 ↦ a x * jac2D b c x) volume := by
    have hcont : Continuous (fun x : E2 ↦ a x * jac2D b c x) :=
      ha1.continuous.mul
        ((((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
          (hb_cd.continuous_fderiv two_ne_zero)).mul
            ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
              (hc_cd.continuous_fderiv two_ne_zero))).sub
          (((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
            (hb_cd.continuous_fderiv two_ne_zero)).mul
              ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
                (hc_cd.continuous_fderiv two_ne_zero))))
    exact hcont.integrable_of_hasCompactSupport ha_supp.mul_right
  have hint1 : Integrable (fun x : E2 ↦ fderiv ℝ φ₁ x wBasisX) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (hφ₁_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ₁_supp wBasisX)
  have hint2 : Integrable (fun x : E2 ↦ fderiv ℝ φ₂ x wBasisY) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (hφ₂_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ₂_supp wBasisY)
  have hzero : ∫ x : E2, (c x * jac2D a b x - a x * jac2D b c x) = 0 := by
    rw [funext hpt, integral_sub hint1 hint2,
      integral_fderiv_wBasisX_eq_zero hφ₁_cd hφ₁_supp,
      integral_fderiv_wBasisY_eq_zero hφ₂_cd hφ₂_supp, sub_zero]
  rw [integral_sub hint_l hint_r] at hzero
  linarith

private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    ∫ t in a..b, |g t * h t| ≤
      √(∫ t in a..b, g t ^ 2) * √(∫ t in a..b, h t ^ 2) := by
  let A : ℝ := √(∫ t in a..b, g t ^ 2)
  let B : ℝ := √(∫ t in a..b, h t ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∫ t in a..b, g t ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∫ t in a..b, h t ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min 1 (ε / (A + B + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  let α : ℝ := (B + δ) / (A + δ)
  have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
  have hpt : ∀ t : ℝ, |g t * h t| ≤ (α / 2) * g t ^ 2 + (2 * α)⁻¹ * h t ^ 2 := by
    intro t
    have h0 : 0 ≤ (√α * |g t| - (√α)⁻¹ * |h t|) ^ 2 := sq_nonneg _
    have hs : √α ^ 2 = α := Real.sq_sqrt hα_pos.le
    have hsa : √α * (√α)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hα_pos)
    have hcross : (√α * |g t|) * ((√α)⁻¹ * |h t|) = |g t| * |h t| := by
      calc (√α * |g t|) * ((√α)⁻¹ * |h t|) = (√α * (√α)⁻¹) * (|g t| * |h t|) := by ring
        _ = |g t| * |h t| := by rw [hsa, one_mul]
    have hexp : (√α * |g t| - (√α)⁻¹ * |h t|) ^ 2 =
        α * g t ^ 2 - 2 * (|g t| * |h t|) + α⁻¹ * h t ^ 2 := by
      calc (√α * |g t| - (√α)⁻¹ * |h t|) ^ 2
          = (√α ^ 2) * |g t| ^ 2 - 2 * ((√α * |g t|) * ((√α)⁻¹ * |h t|)) +
              (√α ^ 2)⁻¹ * |h t| ^ 2 := by ring
        _ = α * g t ^ 2 - 2 * (|g t| * |h t|) + α⁻¹ * h t ^ 2 := by
            rw [hs, hcross, sq_abs, sq_abs]
    have hhalf : (2 * α)⁻¹ = (1 / 2 : ℝ) * α⁻¹ := by field_simp [hα_pos.ne']
    rw [abs_mul, hhalf]
    linarith [h0, hexp]
  have hint0 : IntervalIntegrable (fun t ↦ |g t * h t|) volume a b :=
    (hg.mul hh).abs.intervalIntegrable a b
  have hint1 : IntervalIntegrable (fun t ↦ (α / 2) * g t ^ 2 + (2 * α)⁻¹ * h t ^ 2) volume a b :=
    (((hg.pow 2).const_mul _).add ((hh.pow 2).const_mul _)).intervalIntegrable a b
  have hle : ∫ t in a..b, |g t * h t| ≤
      (α / 2) * A ^ 2 + (2 * α)⁻¹ * B ^ 2 := by
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun t ↦ (α / 2) * g t ^ 2) (g := fun t ↦ (2 * α)⁻¹ * h t ^ 2)
      ((hg.pow 2).const_mul (α / 2) |>.intervalIntegrable a b)
      ((hh.pow 2).const_mul (2 * α)⁻¹ |>.intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hadd
    calc ∫ t in a..b, |g t * h t|
        ≤ ∫ t in a..b, ((α / 2) * g t ^ 2 + (2 * α)⁻¹ * h t ^ 2) :=
          intervalIntegral.integral_mono_on hab hint0 hint1 fun t _ ↦ hpt t
      _ = (α / 2) * (∫ t in a..b, g t ^ 2) + (2 * α)⁻¹ * (∫ t in a..b, h t ^ 2) := hadd
      _ = (α / 2) * A ^ 2 + (2 * α)⁻¹ * B ^ 2 := by rw [hA2, hB2]
  have h1 : (α / 2) * A ^ 2 + (2 * α)⁻¹ * B ^ 2 ≤
      (α / 2) * (A + δ) ^ 2 + (2 * α)⁻¹ * (B + δ) ^ 2 := by
    have hA_le : A ^ 2 ≤ (A + δ) ^ 2 := by nlinarith
    have hB_le : B ^ 2 ≤ (B + δ) ^ 2 := by nlinarith
    have hc1 : 0 ≤ α / 2 := by positivity
    have hc2 : 0 ≤ (2 * α)⁻¹ := by positivity
    nlinarith
  have h2 : (α / 2) * (A + δ) ^ 2 + (2 * α)⁻¹ * (B + δ) ^ 2 = (A + δ) * (B + δ) := by
    dsimp only [α]
    field_simp [(show A + δ ≠ 0 by linarith), (show B + δ ≠ 0 by linarith)]
    ring
  have h3 : (A + δ) * (B + δ) ≤ A * B + ε := by
    have hmul : δ * (A + B + δ) ≤ δ * (A + B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    have hmul2 : δ * (A + B + 1) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (A + B + 1)))
        (by linarith : 0 ≤ A + B + 1)
      simpa only [div_mul_cancel₀ _ (by linarith : A + B + 1 ≠ 0)] using this
    nlinarith
  exact hle.trans (h1.trans (h2.symm ▸ h3))

private lemma hasDerivAt_polarPt_r (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ polarPt ρ θ)
      (Real.cos θ • wBasisX + Real.sin θ • wBasisY) r := by
  have hpol : (fun ρ ↦ polarPt ρ θ) =
      fun ρ ↦ (ρ * Real.cos θ) • wBasisX + (ρ * Real.sin θ) • wBasisY := by
    funext ρ; ext i; fin_cases i <;> simp [polarPt_def]
  rw [hpol]
  have h1 : HasDerivAt (fun ρ ↦ ρ * Real.cos θ) (Real.cos θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  have h2 : HasDerivAt (fun ρ ↦ ρ * Real.sin θ) (Real.sin θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  exact (h1.smul_const wBasisX).add (h2.smul_const wBasisY)

private lemma hasDerivAt_polarPt_theta (r θ : ℝ) :
    HasDerivAt (fun s ↦ polarPt r s)
      ((-(r * Real.sin θ)) • wBasisX + (r * Real.cos θ) • wBasisY) θ := by
  have hpol : (fun s ↦ polarPt r s) =
      fun s ↦ (r * Real.cos s) • wBasisX + (r * Real.sin s) • wBasisY := by
    funext s; ext i; fin_cases i <;> simp [polarPt_def]
  rw [hpol]
  have h1 : HasDerivAt (fun s ↦ r * Real.cos s) (-(r * Real.sin θ)) θ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  have h2 : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  exact (h1.smul_const wBasisX).add (h2.smul_const wBasisY)

private lemma hasDerivAt_comp_polarPt_r {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ g (polarPt ρ θ))
      (Real.cos θ * fderiv ℝ g (polarPt r θ) wBasisX +
        Real.sin θ * fderiv ℝ g (polarPt r θ) wBasisY) r := by
  have hd := (hg.differentiable one_ne_zero (polarPt r θ)).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_polarPt_r r θ)
  refine hd.congr_deriv ?_
  simp [map_add, map_smul, smul_eq_mul]

private lemma hasDerivAt_comp_polarPt_theta {g : E2 → ℝ} (hg : ContDiff ℝ 1 g) (r θ : ℝ) :
    HasDerivAt (fun s ↦ g (polarPt r s))
      (r * (-Real.sin θ * fderiv ℝ g (polarPt r θ) wBasisX +
        Real.cos θ * fderiv ℝ g (polarPt r θ) wBasisY)) θ := by
  have hd := (hg.differentiable one_ne_zero (polarPt r θ)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_polarPt_theta r θ)
  refine hd.congr_deriv ?_
  simp [map_add, map_smul, smul_eq_mul]
  ring

private lemma contDiff_polarPt_pair :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) := by
  have hpol : (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2) • wBasisX + (p.1 * Real.sin p.2) • wBasisY := by
    funext p; ext i; fin_cases i <;> simp [polarPt_def]
  rw [hpol]
  exact ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const).add
    ((contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const)

private lemma polarPt_neg_pi (r : ℝ) : polarPt r (-Real.pi) = polarPt r Real.pi := by
  ext i; fin_cases i <;> simp [polarPt_def]

private lemma abs_integral_log_norm_mul_jac2D_le {a b : E2 → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hb_cd : ContDiff ℝ 2 b)
    (ha_supp : HasCompactSupport a) (hb_supp : HasCompactSupport b) :
    |∫ y : E2, Real.log ‖y‖ * jac2D a b y| ≤
      Real.pi * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
  have ha1 : ContDiff ℝ 1 a := ha_cd.of_le (by decide)
  have hb1 : ContDiff ℝ 1 b := hb_cd.of_le (by decide)
  obtain ⟨Ra, hRa_pos, hRa_zero⟩ := exists_closedBall_tsupport' ha_supp
  obtain ⟨Rb, hRb_pos, hRb_zero⟩ := exists_closedBall_tsupport' hb_supp
  let R : ℝ := max Ra Rb + 1
  have hR_pos : 0 < R := by positivity
  have ha_zero : ∀ y : E2, R ≤ ‖y‖ → a y = 0 :=
    fun y hy ↦ hRa_zero y (by linarith [le_max_left Ra Rb])
  have hfa_zero : ∀ y : E2, R ≤ ‖y‖ → fderiv ℝ a y = 0 :=
    fun y hy ↦ fderiv_eq_zero_outside hRa_zero (by linarith [le_max_left Ra Rb])
  have hfb_zero : ∀ y : E2, R ≤ ‖y‖ → fderiv ℝ b y = 0 :=
    fun y hy ↦ fderiv_eq_zero_outside hRb_zero (by linarith [le_max_right Ra Rb])
  let aθ (r θ : ℝ) : ℝ :=
    r * (-Real.sin θ * fderiv ℝ a (polarPt r θ) wBasisX +
      Real.cos θ * fderiv ℝ a (polarPt r θ) wBasisY)
  let bθ (r θ : ℝ) : ℝ :=
    r * (-Real.sin θ * fderiv ℝ b (polarPt r θ) wBasisX +
      Real.cos θ * fderiv ℝ b (polarPt r θ) wBasisY)
  let ar (r θ : ℝ) : ℝ :=
    Real.cos θ * fderiv ℝ a (polarPt r θ) wBasisX +
      Real.sin θ * fderiv ℝ a (polarPt r θ) wBasisY
  let br (r θ : ℝ) : ℝ :=
    Real.cos θ * fderiv ℝ b (polarPt r θ) wBasisX +
      Real.sin θ * fderiv ℝ b (polarPt r θ) wBasisY
  have har_deriv (r θ : ℝ) : HasDerivAt (fun ρ ↦ a (polarPt ρ θ)) (ar r θ) r :=
    hasDerivAt_comp_polarPt_r ha1 r θ
  have hbr_deriv (r θ : ℝ) : HasDerivAt (fun ρ ↦ b (polarPt ρ θ)) (br r θ) r :=
    hasDerivAt_comp_polarPt_r hb1 r θ
  have haθ_deriv (r θ : ℝ) : HasDerivAt (fun s ↦ a (polarPt r s)) (aθ r θ) θ :=
    hasDerivAt_comp_polarPt_theta ha1 r θ
  have hbθ_deriv (r θ : ℝ) : HasDerivAt (fun s ↦ b (polarPt r s)) (bθ r θ) θ :=
    hasDerivAt_comp_polarPt_theta hb1 r θ
  have hcont_polar : Continuous (fun p : ℝ × ℝ ↦ polarPt p.1 p.2) :=
    contDiff_polarPt_pair.continuous
  have hcont_bθ : Continuous (Function.uncurry bθ) := by
    have hbx : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ b (polarPt p.1 p.2) wBasisX) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
        ((hb1.continuous_fderiv one_ne_zero).comp hcont_polar)
    have hby : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ b (polarPt p.1 p.2) wBasisY) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
        ((hb1.continuous_fderiv one_ne_zero).comp hcont_polar)
    exact continuous_fst.mul
      (((Real.continuous_sin.comp continuous_snd).neg.mul hbx).add
        ((Real.continuous_cos.comp continuous_snd).mul hby))
  have hcont_aθ : Continuous (Function.uncurry aθ) := by
    have hax : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ a (polarPt p.1 p.2) wBasisX) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
        ((ha1.continuous_fderiv one_ne_zero).comp hcont_polar)
    have hay : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ a (polarPt p.1 p.2) wBasisY) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
        ((ha1.continuous_fderiv one_ne_zero).comp hcont_polar)
    exact continuous_fst.mul
      (((Real.continuous_sin.comp continuous_snd).neg.mul hax).add
        ((Real.continuous_cos.comp continuous_snd).mul hay))
  have hcont_jac : Continuous (jac2D a b) :=
    (((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (ha1.continuous_fderiv one_ne_zero)).mul
        ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
          (hb1.continuous_fderiv one_ne_zero))).sub
      (((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
        (ha1.continuous_fderiv one_ne_zero)).mul
          ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
            (hb1.continuous_fderiv one_ne_zero)))
  have hsupp_jac : HasCompactSupport (jac2D a b) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R) fun y hy ↦ by
      rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
      simp [jac2D, hfa_zero y (not_le.mp hgt).le]
  let Φ (r : ℝ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, a (polarPt r θ) * bθ r θ
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hΦ_deriv (r : ℝ) :
      HasDerivAt Φ (∫ θ in (-Real.pi)..Real.pi, r * jac2D a b (polarPt r θ)) r := by
    let B : ℝ × ℝ → ℝ := fun p ↦ b (polarPt p.1 p.2)
    have hB_cd : ContDiff ℝ 2 B := hb_cd.comp contDiff_polarPt_pair
    let A : ℝ × ℝ → ℝ := fun p ↦ a (polarPt p.1 p.2)
    have hA_cd : ContDiff ℝ 2 A := ha_cd.comp contDiff_polarPt_pair
    let F : ℝ → ℝ → ℝ := fun ρ θ ↦ A (ρ, θ) * fderiv ℝ B (ρ, θ) (0, 1)
    have hB_in : ∀ ρ θ, bθ ρ θ = fderiv ℝ B (ρ, θ) (0, 1) := by
      intro ρ θ
      have hd := (hB_cd.of_le (by decide)).differentiable one_ne_zero (ρ, θ)
      have hseg : HasDerivAt (fun s : ℝ ↦ (ρ, s)) ((0 : ℝ), (1 : ℝ)) θ :=
        (hasDerivAt_const θ ρ).prodMk (hasDerivAt_id θ)
      exact (hbθ_deriv ρ θ).unique (hd.hasFDerivAt.comp_hasDerivAt θ hseg)
    have hB_r : ∀ ρ θ, br ρ θ = fderiv ℝ B (ρ, θ) (1, 0) := by
      intro ρ θ
      have hd := (hB_cd.of_le (by decide)).differentiable one_ne_zero (ρ, θ)
      have hseg : HasDerivAt (fun ρ' : ℝ ↦ (ρ', θ)) ((1 : ℝ), (0 : ℝ)) ρ :=
        (hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ θ)
      have hcomp : HasDerivAt (fun ρ' : ℝ ↦ b (polarPt ρ' θ))
          (fderiv ℝ B (ρ, θ) (1, 0)) ρ := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt ρ hseg
      exact (hbr_deriv ρ θ).unique hcomp
    have hF_cd : ContDiff ℝ 1 F.uncurry := by
      have hfdB : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ B p (0, 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
          (hB_cd.fderiv_right (m := 1) le_rfl)
      exact (hA_cd.of_le (by decide)).mul hfdB
    have hIoc_sub : Ioc (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi := Ioc_subset_Icc_self
    have hfderiv := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := r) (u := univ)
      univ_mem (k := Icc (-Real.pi) Real.pi) (s := Ioc (-Real.pi) Real.pi)
      isCompact_Icc measure_Ioc_lt_top.ne hIoc_sub hF_cd.contDiffOn
    have hcont_fdF : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun ρ ↦ F ρ θ) r) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun ρ ↦ F ρ p.2) p.1) := by
        have h1 : ∀ p : ℝ × ℝ, fderiv ℝ (fun ρ ↦ F ρ p.2) p.1 =
            (fderiv ℝ F.uncurry p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
          intro p
          have hseg : HasFDerivAt (fun ρ : ℝ ↦ (ρ, p.2))
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) p.1 :=
            (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
          have h : HasFDerivAt (fun ρ : ℝ ↦ F ρ p.2)
              ((fderiv ℝ F.uncurry p).comp
                ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) p.1 := by
            simpa [Function.comp_def] using
              (hF_cd.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hseg
          rw [h.fderiv]
          ext; simp
        rw [funext h1]
        exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
          (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
            (hF_cd.continuous_fderiv one_ne_zero)
      exact hc.comp (continuous_const.prodMk continuous_id)
    have hderiv_param : HasDerivAt (fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, F ρ θ)
        (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fun ρ ↦ F ρ θ) r 1) r := by
      have h1 := hfderiv.hasDerivAt
      simp_rw [intervalIntegral.integral_of_le hpi_le]
      convert h1 using 1
      exact (ContinuousLinearMap.integral_apply
        (hcont_fdF.continuousOn.integrableOn_Icc.mono_set hIoc_sub) 1).symm
    have hΦ_eq_F : Φ = fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, F ρ θ := by
      funext ρ; refine intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [F, A]; rw [hB_in]
    rw [hΦ_eq_F]
    refine hderiv_param.congr_deriv ?_
    let brθ (θ : ℝ) : ℝ := fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ B p (1, 0)) (r, θ) (0, 1)
    have hbr_hasDeriv (θ : ℝ) : HasDerivAt (fun s ↦ br r s) (brθ θ) θ := by
      rw [show (fun s ↦ br r s) = fun s ↦ fderiv ℝ B (r, s) (1, 0) from funext (hB_r r)]
      have hcd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ B p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hB_cd.fderiv_right (m := 1) le_rfl)
      have hseg : HasDerivAt (fun s : ℝ ↦ (r, s)) ((0 : ℝ), (1 : ℝ)) θ :=
        (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
      have hd : HasDerivAt (fun s ↦ fderiv ℝ B (r, s) (1, 0)) (brθ θ) θ :=
        (hcd1.differentiable one_ne_zero (r, θ)).hasFDerivAt.comp_hasDerivAt θ hseg
      exact hd
    have hschwarz (θ : ℝ) :
        fderiv ℝ (fun ρ ↦ fderiv ℝ B (ρ, θ) (0, 1)) r 1 = brθ θ := by
      have hdiffB : DifferentiableAt ℝ (fderiv ℝ B) (r, θ) :=
        (hB_cd.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hseg : HasDerivAt (fun ρ : ℝ ↦ (ρ, θ)) ((1 : ℝ), (0 : ℝ)) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
      have h1 : HasDerivAt (fun ρ ↦ fderiv ℝ B (ρ, θ) (0, 1))
          (fderiv ℝ (fderiv ℝ B) (r, θ) (1, 0) (0, 1)) r := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (r, θ)
            hdiffB.hasFDerivAt).comp_hasDerivAt r hseg
      have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ B p (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
            (fderiv ℝ (fderiv ℝ B) (r, θ))) (r, θ) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (r, θ)
          hdiffB.hasFDerivAt
      have hbr_eq : brθ θ = fderiv ℝ (fderiv ℝ B) (r, θ) (0, 1) (1, 0) := by
        dsimp only [brθ]
        rw [h2.fderiv]
        rfl
      change deriv (fun ρ ↦ fderiv ℝ B (ρ, θ) (0, 1)) r = _
      rw [h1.deriv, hbr_eq]
      exact (hB_cd.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    let gθ (s : ℝ) : ℝ := a (polarPt r s) * br r s
    let gθ' (s : ℝ) : ℝ := aθ r s * br r s + a (polarPt r s) * brθ s
    have hgθ_deriv (s : ℝ) : HasDerivAt gθ (gθ' s) s :=
      (haθ_deriv r s).mul (hbr_hasDeriv s)
    have hpt_der (θ : ℝ) : fderiv ℝ (fun ρ ↦ F ρ θ) r 1 =
        r * jac2D a b (polarPt r θ) + gθ' θ := by
      have hdA : HasDerivAt (fun ρ ↦ A (ρ, θ)) (ar r θ) r := har_deriv r θ
      have hdB' : HasDerivAt (fun ρ ↦ fderiv ℝ B (ρ, θ) (0, 1)) (brθ θ) r := by
        have hcd2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ B p (0, 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
            (hB_cd.fderiv_right (m := 1) le_rfl)
        have hseg : HasDerivAt (fun ρ : ℝ ↦ (ρ, θ)) ((1 : ℝ), (0 : ℝ)) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
        have hd : HasDerivAt (fun ρ ↦ fderiv ℝ B (ρ, θ) (0, 1))
            (fderiv ℝ (fun p ↦ fderiv ℝ B p (0, 1)) (r, θ) (1, 0)) r := by
          simpa [Function.comp_def] using
            (hcd2.differentiable one_ne_zero (r, θ)).hasFDerivAt.comp_hasDerivAt r hseg
        rw [← hschwarz θ]
        exact hd.congr_deriv hd.deriv.symm
      have hfdF : HasDerivAt (fun ρ ↦ F ρ θ) (ar r θ * fderiv ℝ B (r, θ) (0, 1) +
          A (r, θ) * brθ θ) r := hdA.mul hdB'
      change deriv (fun ρ ↦ F ρ θ) r = _
      rw [hfdF.deriv]
      dsimp only [A, ar, br, aθ, bθ, gθ', jac2D]
      rw [← hB_in r θ]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination (fderiv ℝ a (polarPt r θ) wBasisX * fderiv ℝ b (polarPt r θ) wBasisY -
        fderiv ℝ a (polarPt r θ) wBasisY * fderiv ℝ b (polarPt r θ) wBasisX) * r * hcs
    have hcont_br : Continuous (fun θ : ℝ ↦ br r θ) := by
      have hbx := (ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
        ((hb1.continuous_fderiv one_ne_zero).comp
          (hcont_polar.comp ((continuous_const (y := r)).prodMk continuous_id)))
      have hby := (ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
        ((hb1.continuous_fderiv one_ne_zero).comp
          (hcont_polar.comp ((continuous_const (y := r)).prodMk continuous_id)))
      exact (Real.continuous_cos.mul hbx).add (Real.continuous_sin.mul hby)
    have hcont_brθ : Continuous brθ := by
      have hcd1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ B p (1, 0)) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
          (hB_cd.fderiv_right (m := 1) le_rfl)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
        ((hcd1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
    have hcont_gθ' : Continuous gθ' :=
      ((hcont_aθ.comp (continuous_const.prodMk continuous_id)).mul hcont_br).add
        ((ha1.continuous.comp (hcont_polar.comp (continuous_const.prodMk continuous_id))).mul
          hcont_brθ)
    have hcont_rjac : Continuous (fun θ : ℝ ↦ r * jac2D a b (polarPt r θ)) :=
      continuous_const.mul
        (hcont_jac.comp (hcont_polar.comp (continuous_const.prodMk continuous_id)))
    have hgθ_int : ∫ θ in (-Real.pi)..Real.pi, gθ' θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hgθ_deriv θ)
        (hcont_gθ'.intervalIntegrable _ _)]
      dsimp only [gθ, br]
      rw [polarPt_neg_pi r]
      simp [Real.cos_neg, Real.sin_neg]
    calc ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fun ρ ↦ F ρ θ) r 1
        = ∫ θ in (-Real.pi)..Real.pi, (r * jac2D a b (polarPt r θ) + gθ' θ) :=
          intervalIntegral.integral_congr fun θ _ ↦ hpt_der θ
      _ = (∫ θ in (-Real.pi)..Real.pi, r * jac2D a b (polarPt r θ)) +
            ∫ θ in (-Real.pi)..Real.pi, gθ' θ :=
          intervalIntegral.integral_add (hcont_rjac.intervalIntegrable _ _)
            (hcont_gθ'.intervalIntegrable _ _)
      _ = ∫ θ in (-Real.pi)..Real.pi, r * jac2D a b (polarPt r θ) := by rw [hgθ_int, add_zero]
  have hΦ_zero_at_R : Φ R = 0 := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_,
      intervalIntegral.integral_zero]
    rw [ha_zero (polarPt R θ) (by rw [norm_polarPt hR_pos.le]), zero_mul]
  have hΦ_bound : ∃ CΦ : ℝ, 0 ≤ CΦ ∧ ∀ r : ℝ, 0 ≤ r → |Φ r| ≤ CΦ * r ^ 2 := by
    have hfa_supp : HasCompactSupport (fderiv ℝ a) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R) fun y hy ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hgt; exact hy (hfa_zero y (not_le.mp hgt).le)
    have hfb_supp : HasCompactSupport (fderiv ℝ b) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R) fun y hy ↦ by
        rw [mem_closedBall_zero_iff]; by_contra hgt; exact hy (hfb_zero y (not_le.mp hgt).le)
    obtain ⟨Ma, hMa_nn, hMa⟩ :=
      exists_norm_bound_of_hasCompactSupport (ha1.continuous_fderiv one_ne_zero) hfa_supp
    obtain ⟨Mb, hMb_nn, hMb⟩ :=
      exists_norm_bound_of_hasCompactSupport (hb1.continuous_fderiv one_ne_zero) hfb_supp
    refine ⟨(2 * Real.pi) ^ 2 * (2 * Ma) * (2 * Mb), by positivity, fun r hr ↦ ?_⟩
    have haθ_le (s : ℝ) : |aθ r s| ≤ r * (2 * Ma) := by
      have hx : |fderiv ℝ a (polarPt r s) wBasisX| ≤ Ma := calc
        |fderiv ℝ a (polarPt r s) wBasisX| = ‖fderiv ℝ a (polarPt r s) wBasisX‖ := rfl
        _ ≤ ‖fderiv ℝ a (polarPt r s)‖ * ‖wBasisX‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Ma * 1 := mul_le_mul (hMa _) norm_wBasisX.le (norm_nonneg _) hMa_nn
        _ = Ma := mul_one _
      have hy : |fderiv ℝ a (polarPt r s) wBasisY| ≤ Ma := calc
        |fderiv ℝ a (polarPt r s) wBasisY| = ‖fderiv ℝ a (polarPt r s) wBasisY‖ := rfl
        _ ≤ ‖fderiv ℝ a (polarPt r s)‖ * ‖wBasisY‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Ma * 1 := mul_le_mul (hMa _) norm_wBasisY.le (norm_nonneg _) hMa_nn
        _ = Ma := mul_one _
      dsimp only [aθ]
      rw [abs_mul, abs_of_nonneg hr]
      refine mul_le_mul_of_nonneg_left ?_ hr
      calc |-Real.sin s * fderiv ℝ a (polarPt r s) wBasisX +
              Real.cos s * fderiv ℝ a (polarPt r s) wBasisY|
          ≤ |-Real.sin s * fderiv ℝ a (polarPt r s) wBasisX| +
              |Real.cos s * fderiv ℝ a (polarPt r s) wBasisY| := abs_add_le _ _
        _ = |Real.sin s| * |fderiv ℝ a (polarPt r s) wBasisX| +
              |Real.cos s| * |fderiv ℝ a (polarPt r s) wBasisY| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * Ma + 1 * Ma := by
            gcongr
            · exact Real.abs_sin_le_one s
            · exact Real.abs_cos_le_one s
        _ = 2 * Ma := by ring
    have hbθ_le (θ : ℝ) : |bθ r θ| ≤ r * (2 * Mb) := by
      have hx : |fderiv ℝ b (polarPt r θ) wBasisX| ≤ Mb := calc
        |fderiv ℝ b (polarPt r θ) wBasisX| = ‖fderiv ℝ b (polarPt r θ) wBasisX‖ := rfl
        _ ≤ ‖fderiv ℝ b (polarPt r θ)‖ * ‖wBasisX‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mb * 1 := mul_le_mul (hMb _) norm_wBasisX.le (norm_nonneg _) hMb_nn
        _ = Mb := mul_one _
      have hy : |fderiv ℝ b (polarPt r θ) wBasisY| ≤ Mb := calc
        |fderiv ℝ b (polarPt r θ) wBasisY| = ‖fderiv ℝ b (polarPt r θ) wBasisY‖ := rfl
        _ ≤ ‖fderiv ℝ b (polarPt r θ)‖ * ‖wBasisY‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mb * 1 := mul_le_mul (hMb _) norm_wBasisY.le (norm_nonneg _) hMb_nn
        _ = Mb := mul_one _
      dsimp only [bθ]
      rw [abs_mul, abs_of_nonneg hr]
      refine mul_le_mul_of_nonneg_left ?_ hr
      calc |-Real.sin θ * fderiv ℝ b (polarPt r θ) wBasisX +
              Real.cos θ * fderiv ℝ b (polarPt r θ) wBasisY|
          ≤ |-Real.sin θ * fderiv ℝ b (polarPt r θ) wBasisX| +
              |Real.cos θ * fderiv ℝ b (polarPt r θ) wBasisY| := abs_add_le _ _
        _ = |Real.sin θ| * |fderiv ℝ b (polarPt r θ) wBasisX| +
              |Real.cos θ| * |fderiv ℝ b (polarPt r θ) wBasisY| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * Mb + 1 * Mb := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
        _ = 2 * Mb := by ring
    have hosc (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
        |a (polarPt r θ) - a (polarPt r (-Real.pi))| ≤ (2 * Real.pi) * (r * (2 * Ma)) := by
      have hftc : a (polarPt r θ) - a (polarPt r (-Real.pi)) =
          ∫ s in (-Real.pi)..θ, aθ r s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ haθ_deriv r s)
          ((hcont_aθ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
      rw [hftc]
      calc |∫ s in (-Real.pi)..θ, aθ r s|
          ≤ ∫ s in (-Real.pi)..θ, |aθ r s| :=
            intervalIntegral.abs_integral_le_integral_abs hθ.1
        _ ≤ ∫ s in (-Real.pi)..θ, (r * (2 * Ma)) :=
            intervalIntegral.integral_mono_on hθ.1
              ((hcont_aθ.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun s _ ↦ haθ_le s
        _ = (θ - (-Real.pi)) * (r * (2 * Ma)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (2 * Real.pi) * (r * (2 * Ma)) := by
            gcongr; linarith [hθ.2]
    have hsub_zero : ∫ θ in (-Real.pi)..Real.pi, bθ r θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hbθ_deriv r s)
        ((hcont_bθ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
        polarPt_neg_pi r, sub_self]
    have hΦ_rewrite : Φ r =
        ∫ θ in (-Real.pi)..Real.pi, (a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ := by
      have h1 : IntervalIntegrable (fun θ ↦ a (polarPt r θ) * bθ r θ) volume (-Real.pi) Real.pi :=
        ((ha1.continuous.comp (hcont_polar.comp (continuous_const.prodMk continuous_id))).mul
          (hcont_bθ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun θ ↦ a (polarPt r (-Real.pi)) * bθ r θ)
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul
          (hcont_bθ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h3 := intervalIntegral.integral_sub h1 h2
      rw [intervalIntegral.integral_const_mul, hsub_zero, mul_zero, sub_zero] at h3
      dsimp only [Φ]
      rw [← h3]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hΦ_rewrite]
    calc |∫ θ in (-Real.pi)..Real.pi, (a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ|
        ≤ ∫ θ in (-Real.pi)..Real.pi, |(a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ| :=
          intervalIntegral.abs_integral_le_integral_abs hpi_le
      _ ≤ ∫ θ in (-Real.pi)..Real.pi,
            ((2 * Real.pi) * (r * (2 * Ma))) * (r * (2 * Mb)) := by
          refine intervalIntegral.integral_mono_on hpi_le ?_ intervalIntegrable_const fun θ hθ ↦ ?_
          · exact (((ha1.continuous.comp
              (hcont_polar.comp (continuous_const.prodMk continuous_id))).sub
              continuous_const).mul
                (hcont_bθ.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable _ _
          · rw [abs_mul]
            exact mul_le_mul (hosc θ hθ) (hbθ_le θ) (abs_nonneg _) (by positivity)
      _ = ((2 * Real.pi) ^ 2 * (2 * Ma) * (2 * Mb)) * r ^ 2 := by
          simp [intervalIntegral.integral_const]; ring
  obtain ⟨CΦ, hCΦ_nn, hΦ_r2⟩ := hΦ_bound
  have hΦ_sharp : ∀ r : ℝ, 0 < r →
      r⁻¹ * |Φ r| ≤ Real.pi *
        √(r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ a (polarPt r θ)‖ ^ 2) *
          √(r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
    intro r hr
    have hsub_zero : ∫ θ in (-Real.pi)..Real.pi, bθ r θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hbθ_deriv r s)
        ((hcont_bθ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _),
        polarPt_neg_pi r, sub_self]
    have hΦ_rewrite : Φ r =
        ∫ θ in (-Real.pi)..Real.pi, (a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ := by
      have h1 : IntervalIntegrable (fun θ ↦ a (polarPt r θ) * bθ r θ) volume (-Real.pi) Real.pi :=
        ((ha1.continuous.comp (hcont_polar.comp (continuous_const.prodMk continuous_id))).mul
          (hcont_bθ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun θ ↦ a (polarPt r (-Real.pi)) * bθ r θ)
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul
          (hcont_bθ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      have h3 := intervalIntegral.integral_sub h1 h2
      rw [intervalIntegral.integral_const_mul, hsub_zero, mul_zero, sub_zero] at h3
      dsimp only [Φ]
      rw [← h3]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    have hosc_sharp (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
        |a (polarPt r θ) - a (polarPt r (-Real.pi))| ≤
          (1 / 2 : ℝ) * ∫ s in (-Real.pi)..Real.pi, |aθ r s| := by
      have haθ_int : Continuous (fun s ↦ aθ r s) :=
        hcont_aθ.comp (continuous_const.prodMk continuous_id)
      have h1 : a (polarPt r θ) - a (polarPt r (-Real.pi)) = ∫ s in (-Real.pi)..θ, aθ r s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ haθ_deriv r s)
          (haθ_int.intervalIntegrable _ _)).symm
      have h2 : a (polarPt r Real.pi) - a (polarPt r θ) = ∫ s in θ..Real.pi, aθ r s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ haθ_deriv r s)
          (haθ_int.intervalIntegrable _ _)).symm
      have h3 : |a (polarPt r θ) - a (polarPt r (-Real.pi))| ≤ ∫ s in (-Real.pi)..θ, |aθ r s| := by
        rw [h1]; exact intervalIntegral.abs_integral_le_integral_abs hθ.1
      have h4 : |a (polarPt r θ) - a (polarPt r (-Real.pi))| ≤ ∫ s in θ..Real.pi, |aθ r s| := by
        rw [← polarPt_neg_pi r] at h2
        rw [← abs_neg, neg_sub, h2]
        exact intervalIntegral.abs_integral_le_integral_abs hθ.2
      have hsplit : (∫ s in (-Real.pi)..θ, |aθ r s|) + (∫ s in θ..Real.pi, |aθ r s|) =
          ∫ s in (-Real.pi)..Real.pi, |aθ r s| :=
        intervalIntegral.integral_add_adjacent_intervals
          (haθ_int.abs.intervalIntegrable _ _) (haθ_int.abs.intervalIntegrable _ _)
      linarith
    have ha_l1 : ∫ s in (-Real.pi)..Real.pi, |aθ r s| ≤
        √(2 * Real.pi) * √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) := by
      have hcont_r : Continuous (fun s ↦ aθ r s) :=
        hcont_aθ.comp ((continuous_const (y := r)).prodMk continuous_id)
      have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hpi_le
        (continuous_const (y := (1 : ℝ))) hcont_r
      have hc : ∫ _ in (-Real.pi)..Real.pi, (1 : ℝ) ^ 2 = 2 * Real.pi := by
        simp [intervalIntegral.integral_const]; ring
      rw [hc] at hcs
      simpa only [one_mul] using hcs
    have hb_l1 : ∫ θ in (-Real.pi)..Real.pi, |bθ r θ| ≤
        √(2 * Real.pi) * √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) := by
      have hcont_r : Continuous (fun θ ↦ bθ r θ) :=
        hcont_bθ.comp ((continuous_const (y := r)).prodMk continuous_id)
      have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt hpi_le
        (continuous_const (y := (1 : ℝ))) hcont_r
      have hc : ∫ _ in (-Real.pi)..Real.pi, (1 : ℝ) ^ 2 = 2 * Real.pi := by
        simp [intervalIntegral.integral_const]; ring
      rw [hc] at hcs
      simpa only [one_mul] using hcs
    have ha_grad_bd : ∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2 ≤
        r ^ 2 * ∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpi_le ?_ ?_ fun s _ ↦ ?_
      · exact ((hcont_aθ.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _
      · have hc : Continuous (fun s ↦ r ^ 2 * ‖∇ a (polarPt r s)‖ ^ 2) :=
          continuous_const.mul ((continuous_norm.comp
            ((toDual ℝ E2).symm.continuous.comp ((ha1.continuous_fderiv one_ne_zero).comp
              (hcont_polar.comp (continuous_const.prodMk continuous_id))))).pow 2)
        exact hc.intervalIntegrable _ _
      · have hgr_eq : ‖∇ a (polarPt r s)‖ ^ 2 =
            fderiv ℝ a (polarPt r s) wBasisX ^ 2 + fderiv ℝ a (polarPt r s) wBasisY ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_wBasis
            (ha1.differentiable one_ne_zero _) (ha1.differentiable one_ne_zero _)]
          ring
        have har_sq : r ^ 2 * ar r s ^ 2 + aθ r s ^ 2 =
            r ^ 2 * ‖∇ a (polarPt r s)‖ ^ 2 := by
          have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
          calc r ^ 2 * ar r s ^ 2 + aθ r s ^ 2
              = r ^ 2 * (fderiv ℝ a (polarPt r s) wBasisX ^ 2 +
                  fderiv ℝ a (polarPt r s) wBasisY ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by
                dsimp only [ar, aθ]; ring
            _ = r ^ 2 * ‖∇ a (polarPt r s)‖ ^ 2 := by rw [hcs, hgr_eq, mul_one]
        linarith [mul_nonneg (sq_nonneg r) (sq_nonneg (ar r s))]
    have hb_grad_bd : ∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2 ≤
        r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpi_le ?_ ?_ fun s _ ↦ ?_
      · exact ((hcont_bθ.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _
      · have hc : Continuous (fun s ↦ r ^ 2 * ‖∇ b (polarPt r s)‖ ^ 2) :=
          continuous_const.mul ((continuous_norm.comp
            ((toDual ℝ E2).symm.continuous.comp ((hb1.continuous_fderiv one_ne_zero).comp
              (hcont_polar.comp (continuous_const.prodMk continuous_id))))).pow 2)
        exact hc.intervalIntegrable _ _
      · have hgr_eq : ‖∇ b (polarPt r s)‖ ^ 2 =
            fderiv ℝ b (polarPt r s) wBasisX ^ 2 + fderiv ℝ b (polarPt r s) wBasisY ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_wBasis
            (hb1.differentiable one_ne_zero _) (hb1.differentiable one_ne_zero _)]
          ring
        have hbr_sq : r ^ 2 * br r s ^ 2 + bθ r s ^ 2 =
            r ^ 2 * ‖∇ b (polarPt r s)‖ ^ 2 := by
          have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
          calc r ^ 2 * br r s ^ 2 + bθ r s ^ 2
              = r ^ 2 * (fderiv ℝ b (polarPt r s) wBasisX ^ 2 +
                  fderiv ℝ b (polarPt r s) wBasisY ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by
                dsimp only [br, bθ]; ring
            _ = r ^ 2 * ‖∇ b (polarPt r s)‖ ^ 2 := by rw [hcs, hgr_eq, mul_one]
        linarith [mul_nonneg (sq_nonneg r) (sq_nonneg (br r s))]
    have hΦ_le : |Φ r| ≤
        ((1 / 2 : ℝ) * ∫ s in (-Real.pi)..Real.pi, |aθ r s|) *
          (∫ θ in (-Real.pi)..Real.pi, |bθ r θ|) := by
      rw [hΦ_rewrite]
      calc |∫ θ in (-Real.pi)..Real.pi, (a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ|
          ≤ ∫ θ in (-Real.pi)..Real.pi, |(a (polarPt r θ) - a (polarPt r (-Real.pi))) * bθ r θ| :=
            intervalIntegral.abs_integral_le_integral_abs hpi_le
        _ ≤ ∫ θ in (-Real.pi)..Real.pi,
              ((1 / 2 : ℝ) * ∫ s in (-Real.pi)..Real.pi, |aθ r s|) * |bθ r θ| := by
            refine intervalIntegral.integral_mono_on hpi_le ?_ ?_ fun θ hθ ↦ ?_
            · exact (((ha1.continuous.comp
                (hcont_polar.comp (continuous_const.prodMk continuous_id))).sub
                  continuous_const).mul
                    (hcont_bθ.comp (continuous_const.prodMk continuous_id))).abs.intervalIntegrable
                      _ _
            · exact (continuous_const.mul
                (hcont_bθ.comp (continuous_const.prodMk continuous_id)).abs).intervalIntegrable _ _
            · rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hosc_sharp θ hθ) (abs_nonneg _)
        _ = ((1 / 2 : ℝ) * ∫ s in (-Real.pi)..Real.pi, |aθ r s|) *
              (∫ θ in (-Real.pi)..Real.pi, |bθ r θ|) := by
            rw [intervalIntegral.integral_const_mul]
    have hpi_prod : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    have ha_sqrt_nn : 0 ≤ √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) := Real.sqrt_nonneg _
    have hb_sqrt_nn : 0 ≤ √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) := Real.sqrt_nonneg _
    have hΦ_r_sq : |Φ r| ≤ Real.pi * r ^ 2 *
        √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
          √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
      have ha_r_sq : √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) ≤
          r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) := by
        calc √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2)
            ≤ √(r ^ 2 * ∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) :=
              Real.sqrt_le_sqrt ha_grad_bd
          _ = √(r ^ 2) * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) :=
              Real.sqrt_mul (sq_nonneg r) _
          _ = r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) := by
              rw [Real.sqrt_sq hr.le]
      have hb_r_sq : √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) ≤
          r * √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
        calc √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2)
            ≤ √(r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) :=
              Real.sqrt_le_sqrt hb_grad_bd
          _ = √(r ^ 2) * √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) :=
              Real.sqrt_mul (sq_nonneg r) _
          _ = r * √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
              rw [Real.sqrt_sq hr.le]
      calc |Φ r| ≤ ((1 / 2 : ℝ) * (√(2 * Real.pi) * √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2))) *
              (√(2 * Real.pi) * √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2)) :=
            hΦ_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha_l1 (by positivity)) hb_l1
              (intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ abs_nonneg _) (by positivity))
        _ = Real.pi * √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) *
              √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) := by
            calc ((1 / 2 : ℝ) * (√(2 * Real.pi) * √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2))) *
                  (√(2 * Real.pi) * √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2))
                = (1 / 2 : ℝ) * (√(2 * Real.pi) * √(2 * Real.pi)) *
                    √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) *
                      √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) := by ring
              _ = Real.pi * √(∫ s in (-Real.pi)..Real.pi, aθ r s ^ 2) *
                    √(∫ θ in (-Real.pi)..Real.pi, bθ r θ ^ 2) := by
                  rw [hpi_prod]; ring
        _ ≤ Real.pi * (r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2)) *
              (r * √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)) := by
            gcongr
        _ = Real.pi * r ^ 2 * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
              √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by ring
    have hsqrt_r : √(r * ∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
        √(r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) =
        r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
          √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
      rw [Real.sqrt_mul hr.le, Real.sqrt_mul hr.le]
      calc √r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
            (√r * √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2))
          = (√r * √r) * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
              √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by ring
        _ = r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
              √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
            rw [Real.mul_self_sqrt hr.le]
    calc r⁻¹ * |Φ r| ≤ r⁻¹ * (Real.pi * r ^ 2 *
            √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
              √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hΦ_r_sq (inv_nonneg.2 hr.le)
      _ = Real.pi * (r * √(∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
            √(∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)) := by
          field_simp [hr.ne']
      _ = Real.pi * √(r * ∫ s in (-Real.pi)..Real.pi, ‖∇ a (polarPt r s)‖ ^ 2) *
            √(r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
          rw [← hsqrt_r]; ring
  have hint_log_jac : Integrable (fun y : E2 ↦ Real.log ‖y‖ * jac2D a b y) volume := by
    have h0 : Integrable (fun y : E2 ↦ Real.log ‖y‖ • jac2D a b (0 - y)) volume :=
      integrable_log_norm_mul_comp_sub hcont_jac hsupp_jac 0
    have h1 := ((Measure.measurePreserving_sub_left volume (0 : E2)).integrable_comp_emb
      (Homeomorph.subLeft (0 : E2)).measurableEmbedding).2 h0
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    simp
  let Φ' (r : ℝ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, r * jac2D a b (polarPt r θ)
  have hpolar_lhs : ∫ y : E2, Real.log ‖y‖ * jac2D a b y =
      ∫ r in Ioc (0 : ℝ) R, Real.log r * Φ' r := by
    rw [integral_eq_polar2D hint_log_jac]
    have hcongr : ∫ r in Ioi (0 : ℝ), r • ∫ θ in (-Real.pi)..Real.pi,
          Real.log ‖polarPt r θ‖ * jac2D a b (polarPt r θ) =
        ∫ r in Ioi (0 : ℝ), Real.log r * Φ' r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [smul_eq_mul]
      have h1 : (∫ θ in (-Real.pi)..Real.pi, Real.log ‖polarPt r θ‖ * jac2D a b (polarPt r θ)) =
          Real.log r * ∫ θ in (-Real.pi)..Real.pi, jac2D a b (polarPt r θ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [norm_polarPt (le_of_lt hr)]
      have h2 : Φ' r = r * ∫ θ in (-Real.pi)..Real.pi, jac2D a b (polarPt r θ) :=
        intervalIntegral.integral_const_mul _ _
      rw [h1, h2]; ring
    rw [hcongr, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · have hri : r ∈ Ioi (0 : ℝ) := hr.1
      simp [hr, hri]
    · by_cases hri : r ∈ Ioi (0 : ℝ)
      · have hrR : R ≤ r := by
          by_contra hlt; apply hr; exact ⟨hri, (not_le.mp hlt).le⟩
        have hzero_int : Φ' r = 0 := by
          dsimp only [Φ']
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_,
            intervalIntegral.integral_zero]
          simp [jac2D, hfa_zero (polarPt r θ) (by rw [norm_polarPt (le_of_lt hri)]; exact hrR)]
        simp [hr, hri, hzero_int]
      · simp [hr, hri]
  have hint_logΦ' : IntegrableOn (fun r : ℝ ↦ Real.log r * Φ' r) (Ioc (0 : ℝ) R) volume := by
    obtain ⟨Mj, _, hMj⟩ := exists_norm_bound_of_hasCompactSupport hcont_jac hsupp_jac
    have hcont_dom : Continuous (fun r : ℝ ↦ (2 * Real.pi * Mj) * |r * Real.log r|) :=
      continuous_const.mul continuous_mul_log_Ici.abs
    refine (hcont_dom.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · have hcont_Φ' : Continuous Φ' := by
        have hcont_unc : Continuous (fun p : ℝ × ℝ ↦ p.1 * jac2D a b (polarPt p.1 p.2)) :=
          continuous_fst.mul (hcont_jac.comp hcont_polar)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_unc _ _
      exact (Measurable.mul measurable_id.log hcont_Φ'.measurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hbd : |Φ' r| ≤ 2 * Real.pi * Mj * r := by
        calc |Φ' r| ≤ ∫ θ in (-Real.pi)..Real.pi, |r * jac2D a b (polarPt r θ)| :=
              intervalIntegral.abs_integral_le_integral_abs hpi_le
          _ ≤ ∫ _ in (-Real.pi)..Real.pi, (r * Mj) := by
              refine intervalIntegral.integral_mono_on hpi_le
                ((continuous_const.mul (hcont_jac.comp (hcont_polar.comp
                  (continuous_const.prodMk continuous_id)))).abs.intervalIntegrable _ _)
                intervalIntegrable_const fun θ _ ↦ ?_
              rw [abs_mul, abs_of_nonneg hr.1.le]
              exact mul_le_mul_of_nonneg_left (hMj _) hr.1.le
          _ = 2 * Real.pi * Mj * r := by simp [intervalIntegral.integral_const]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr.1.le]
      calc |Real.log r| * |Φ' r| ≤ |Real.log r| * (2 * Real.pi * Mj * r) :=
            mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = 2 * Real.pi * Mj * (r * |Real.log r|) := by ring
  have hint_invΦ : IntegrableOn (fun r : ℝ ↦ r⁻¹ * Φ r) (Ioc (0 : ℝ) R) volume := by
    have hcont_dom : Continuous (fun r : ℝ ↦ CΦ * r) := continuous_const.mul continuous_id
    refine (hcont_dom.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
    · have hcont_Φ : Continuous Φ := by
        have hcont_unc : Continuous (fun p : ℝ × ℝ ↦ a (polarPt p.1 p.2) * bθ p.1 p.2) :=
          (ha1.continuous.comp hcont_polar).mul hcont_bθ
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_unc _ _
      exact (measurable_id.inv.mul hcont_Φ.measurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr.1]
      calc r⁻¹ * |Φ r| ≤ r⁻¹ * (CΦ * r ^ 2) :=
            mul_le_mul_of_nonneg_left (hΦ_r2 r hr.1.le) (inv_nonneg.2 hr.1.le)
        _ = CΦ * r := by field_simp [hr.1.ne']
  have hΦ_eq_neg : ∫ r in Ioc (0 : ℝ) R, Real.log r * Φ' r =
      - ∫ r in Ioc (0 : ℝ) R, r⁻¹ * Φ r := by
    let ε (n : ℕ) : ℝ := R / ((n : ℝ) + 2)
    have hε_pos (n : ℕ) : 0 < ε n := by positivity
    have hε_lt (n : ℕ) : ε n < R := by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      dsimp only [ε]
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
    have hstep (n : ℕ) :
        ∫ r in (ε n)..R, Real.log r * Φ' r =
          - Real.log (ε n) * Φ (ε n) - ∫ r in (ε n)..R, r⁻¹ * Φ r := by
      have hprod (r : ℝ) (hr : r ∈ uIcc (ε n) R) :
          HasDerivAt (fun t ↦ Real.log t * Φ t) (r⁻¹ * Φ r + Real.log r * Φ' r) r := by
        have hrr : r ∈ Icc (ε n) R := by rwa [uIcc_of_le (hε_lt n).le] at hr
        have hr_ne : r ≠ 0 := (lt_of_lt_of_le (hε_pos n) hrr.1).ne'
        exact (Real.hasDerivAt_log hr_ne).mul (hΦ_deriv r)
      have hint_sum :
          IntervalIntegrable (fun r ↦ r⁻¹ * Φ r + Real.log r * Φ' r) volume (ε n) R := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt n).le]
        exact (hint_invΦ.mono_set (Ioc_subset_Ioc_left (hε_pos n).le)).add
          (hint_logΦ'.mono_set (Ioc_subset_Ioc_left (hε_pos n).le))
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint_sum
      have hint1 : IntervalIntegrable (fun r ↦ r⁻¹ * Φ r) volume (ε n) R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt n).le).2
          (hint_invΦ.mono_set (Ioc_subset_Ioc_left (hε_pos n).le))
      have hint2 : IntervalIntegrable (fun r ↦ Real.log r * Φ' r) volume (ε n) R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hε_lt n).le).2
          (hint_logΦ'.mono_set (Ioc_subset_Ioc_left (hε_pos n).le))
      rw [intervalIntegral.integral_add hint1 hint2] at hibp
      rw [hΦ_zero_at_R, mul_zero, zero_sub] at hibp
      linarith
    have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ r in (ε n)..R, Real.log r * Φ' r)
        atTop (𝓝 (∫ r in Ioc (0 : ℝ) R, Real.log r * Φ' r)) := by
      have heq (n : ℕ) : ∫ r in (ε n)..R, Real.log r * Φ' r =
          ∫ r in Ioc (0 : ℝ) R, (Ioc (ε n) R).indicator (fun r ↦ Real.log r * Φ' r) r := by
        symm
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (Ioc_subset_Ioc_left (hε_pos n).le),
          intervalIntegral.integral_of_le (hε_lt n).le]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖Real.log r * Φ' r‖)
        (fun n ↦ (hint_logΦ'.aestronglyMeasurable.indicator measurableSet_Ioc))
        hint_logΦ'.norm ?_ ?_
      · intro n; filter_upwards with r
        by_cases hr : r ∈ Ioc (ε n) R
        · simp [hr]
        · rw [Set.indicator_of_notMem hr, norm_zero]; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hev : ∀ᶠ n : ℕ in atTop, ε n < r := hε_tend.eventually (gt_mem_nhds hr.1)
        exact tendsto_atTop_of_eventually_const (i₀ := Nat.floor (R / r) + 3) fun n hn ↦ by
          have hlt : ε n < r := by
            dsimp only [ε]
            rw [div_lt_iff₀ (by positivity)]
            have h1 : (Nat.floor (R / r) : ℝ) + 1 ≤ (n : ℝ) := by
              have : Nat.floor (R / r) + 1 ≤ n := by omega
              exact_mod_cast this
            have h2 : R / r < (Nat.floor (R / r) : ℝ) + 1 := Nat.lt_floor_add_one (R / r)
            have h3 : R / r < (n : ℝ) + 2 := by linarith
            calc R = r * (R / r) := by field_simp [hr.1.ne']
              _ < r * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left h3 hr.1
          simp [Set.mem_Ioc.mpr ⟨hlt, hr.2⟩]
    have hlim_rhs_int : Tendsto (fun n : ℕ ↦ ∫ r in (ε n)..R, r⁻¹ * Φ r)
        atTop (𝓝 (∫ r in Ioc (0 : ℝ) R, r⁻¹ * Φ r)) := by
      have heq (n : ℕ) : ∫ r in (ε n)..R, r⁻¹ * Φ r =
          ∫ r in Ioc (0 : ℝ) R, (Ioc (ε n) R).indicator (fun r ↦ r⁻¹ * Φ r) r := by
        symm
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (Ioc_subset_Ioc_left (hε_pos n).le),
          intervalIntegral.integral_of_le (hε_lt n).le]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖r⁻¹ * Φ r‖)
        (fun n ↦ (hint_invΦ.aestronglyMeasurable.indicator measurableSet_Ioc))
        hint_invΦ.norm ?_ ?_
      · intro n; filter_upwards with r
        by_cases hr : r ∈ Ioc (ε n) R
        · simp [hr]
        · rw [Set.indicator_of_notMem hr, norm_zero]; positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact tendsto_atTop_of_eventually_const (i₀ := Nat.floor (R / r) + 3) fun n hn ↦ by
          have hlt : ε n < r := by
            dsimp only [ε]
            rw [div_lt_iff₀ (by positivity)]
            have h1 : (Nat.floor (R / r) : ℝ) + 1 ≤ (n : ℝ) := by
              have : Nat.floor (R / r) + 1 ≤ n := by omega
              exact_mod_cast this
            have h2 : R / r < (Nat.floor (R / r) : ℝ) + 1 := Nat.lt_floor_add_one (R / r)
            have h3 : R / r < (n : ℝ) + 2 := by linarith
            calc R = r * (R / r) := by field_simp [hr.1.ne']
              _ < r * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left h3 hr.1
          simp [Set.mem_Ioc.mpr ⟨hlt, hr.2⟩]
    have hlim_bd : Tendsto (fun n : ℕ ↦ - Real.log (ε n) * Φ (ε n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun n : ℕ ↦ CΦ * ε n * |ε n * Real.log (ε n)|)
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_neg]
        calc |Real.log (ε n)| * |Φ (ε n)|
            ≤ |Real.log (ε n)| * (CΦ * (ε n) ^ 2) :=
              mul_le_mul_of_nonneg_left (hΦ_r2 (ε n) (hε_pos n).le) (abs_nonneg _)
          _ = CΦ * (ε n) * |(ε n) * Real.log (ε n)| := by
              rw [abs_mul, abs_of_pos (hε_pos n)]; ring
      · have hmul_log : Tendsto (fun n : ℕ ↦ |(ε n) * Real.log (ε n)|) atTop (𝓝 0) := by
          have h0 := (continuous_mul_log_Ici.abs.continuousAt (x := (0 : ℝ))).tendsto.comp hε_tend
          simpa [Function.comp_def, abs_mul] using h0
        simpa using ((tendsto_const_nhds (x := CΦ)).mul hε_tend).mul hmul_log
    have hlim_rhs : Tendsto (fun n : ℕ ↦ - Real.log (ε n) * Φ (ε n) - ∫ r in (ε n)..R, r⁻¹ * Φ r)
        atTop (𝓝 (- ∫ r in Ioc (0 : ℝ) R, r⁻¹ * Φ r)) := by
      simpa using hlim_bd.sub hlim_rhs_int
    rw [show (fun n : ℕ ↦ ∫ r in (ε n)..R, Real.log r * Φ' r) =
        fun n : ℕ ↦ - Real.log (ε n) * Φ (ε n) - ∫ r in (ε n)..R, r⁻¹ * Φ r from funext hstep]
      at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hga_cont : Continuous
      (fun r : ℝ ↦ √(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ a (polarPt r θ)‖ ^ 2)) := by
    have hc : Continuous (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, ‖∇ a (polarPt r θ)‖ ^ 2) := by
      have hu : Continuous (fun p : ℝ × ℝ ↦ ‖∇ a (polarPt p.1 p.2)‖ ^ 2) :=
        ((continuous_norm.comp ((toDual ℝ E2).symm.continuous.comp
          ((ha1.continuous_fderiv one_ne_zero).comp hcont_polar))).pow 2)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu _ _
    exact Real.continuous_sqrt.comp ((continuous_const.max continuous_id).mul hc)
  have hgb_cont : Continuous
      (fun r : ℝ ↦ √(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)) := by
    have hc : Continuous (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2) := by
      have hu : Continuous (fun p : ℝ × ℝ ↦ ‖∇ b (polarPt p.1 p.2)‖ ^ 2) :=
        ((continuous_norm.comp ((toDual ℝ E2).symm.continuous.comp
          ((hb1.continuous_fderiv one_ne_zero).comp hcont_polar))).pow 2)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu _ _
    exact Real.continuous_sqrt.comp ((continuous_const.max continuous_id).mul hc)
  have hcs_r := intervalIntegral_mul_le_sqrt_mul_sqrt hR_pos.le hga_cont hgb_cont
  have hpolar_sq {g : E2 → ℝ} (hg1 : ContDiff ℝ 1 g)
      (hg_zero : ∀ y : E2, R ≤ ‖y‖ → fderiv ℝ g y = 0) :
      ∫ r in (0 : ℝ)..R,
          (√(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ g (polarPt r θ)‖ ^ 2)) ^ 2 =
        ∫ x : E2, ‖∇ g x‖ ^ 2 := by
    have hint_g : Integrable (fun x : E2 ↦ ‖∇ g x‖ ^ 2) volume := by
      have hsupp : HasCompactSupport (fun x : E2 ↦ ‖∇ g x‖ ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) R)
          fun y hy ↦ by
          rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
          simp [gradient, hg_zero y (not_le.mp hgt).le]
      exact ((continuous_norm.comp ((toDual ℝ E2).symm.continuous.comp
        (hg1.continuous_fderiv one_ne_zero))).pow 2).integrable_of_hasCompactSupport hsupp
    rw [integral_eq_polar2D hint_g, intervalIntegral.integral_of_le hR_pos.le]
    have hlhs : ∫ r in Ioc (0 : ℝ) R,
          (√(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ g (polarPt r θ)‖ ^ 2)) ^ 2 =
        ∫ r in Ioc (0 : ℝ) R, r • ∫ θ in (-Real.pi)..Real.pi, ‖∇ g (polarPt r θ)‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [smul_eq_mul, max_eq_right hr.1.le, Real.sq_sqrt]
      exact mul_nonneg hr.1.le (intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ sq_nonneg _)
    rw [hlhs, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · have hri : r ∈ Ioi (0 : ℝ) := hr.1
      simp [hr, hri]
    · by_cases hri : r ∈ Ioi (0 : ℝ)
      · have hrR : R ≤ r := by
          by_contra hlt; apply hr; exact ⟨hri, (not_le.mp hlt).le⟩
        have hzero_int : ∫ θ in (-Real.pi)..Real.pi, ‖∇ g (polarPt r θ)‖ ^ 2 = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_,
            intervalIntegral.integral_zero]
          simp [gradient, hg_zero (polarPt r θ) (by rw [norm_polarPt (le_of_lt hri)]; exact hrR)]
        simp [hr, hri, hzero_int]
      · simp [hr, hri]
  have hpolar_a := hpolar_sq ha1 hfa_zero
  have hpolar_b := hpolar_sq hb1 hfb_zero
  rw [hpolar_lhs, hΦ_eq_neg, abs_neg]
  calc |∫ r in Ioc (0 : ℝ) R, r⁻¹ * Φ r|
      ≤ ∫ r in Ioc (0 : ℝ) R, |r⁻¹ * Φ r| := abs_integral_le_integral_abs
    _ ≤ ∫ r in (0 : ℝ)..R, Real.pi *
          |√(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ a (polarPt r θ)‖ ^ 2) *
            √(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)| := by
        rw [intervalIntegral.integral_of_le hR_pos.le]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun r hr ↦ ?_
        · exact hint_invΦ.norm
        · exact (continuous_const.mul
            (hga_cont.mul hgb_cont).abs).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        · rw [abs_mul, abs_inv, abs_of_pos hr.1,
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
            max_eq_right hr.1.le, ← mul_assoc]
          exact hΦ_sharp r hr.1
    _ = Real.pi * ∫ r in (0 : ℝ)..R,
          |√(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ a (polarPt r θ)‖ ^ 2) *
            √(max 0 r * ∫ θ in (-Real.pi)..Real.pi, ‖∇ b (polarPt r θ)‖ ^ 2)| :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ Real.pi * (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) := by
        gcongr
        rw [hpolar_a, hpolar_b] at hcs_r
        exact hcs_r
    _ = Real.pi * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by ring

private lemma abs_logPotential_jac2D_le {a b : E2 → ℝ}
    (ha_cd : ContDiff ℝ 2 a) (hb_cd : ContDiff ℝ 2 b)
    (ha_supp : HasCompactSupport a) (hb_supp : HasCompactSupport b) (z₀ : E2) :
    |logPotential (jac2D a b) z₀| ≤
      (1 / 2 : ℝ) * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
  let a₁ : E2 → ℝ := fun y ↦ a (z₀ - y)
  let b₁ : E2 → ℝ := fun y ↦ b (z₀ - y)
  have ha1 : ContDiff ℝ 2 a₁ := ha_cd.comp (contDiff_const.sub contDiff_id)
  have hb1 : ContDiff ℝ 2 b₁ := hb_cd.comp (contDiff_const.sub contDiff_id)
  have hsub_supp {g : E2 → ℝ} (hg : HasCompactSupport g) :
      HasCompactSupport (fun y : E2 ↦ g (z₀ - y)) := by
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' hg
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E2) (R + ‖z₀‖)) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    exact hR (z₀ - y) (by linarith [norm_sub_norm_le y z₀, norm_sub_rev z₀ y])
  have ha1_supp : HasCompactSupport a₁ := hsub_supp ha_supp
  have hb1_supp : HasCompactSupport b₁ := hsub_supp hb_supp
  have hjac_eq (y : E2) : jac2D a₁ b₁ y = jac2D a b (z₀ - y) := by
    have hfd_sub {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) (v : E2) :
        fderiv ℝ (fun w : E2 ↦ g (z₀ - w)) y v = -fderiv ℝ g (z₀ - y) v := by
      have hd := (hg.differentiable (by decide) (z₀ - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const z₀ y).sub (hasFDerivAt_id y))
      have hfeq : fderiv ℝ (fun w : E2 ↦ g (z₀ - w)) y = fderiv ℝ (g ∘ HSub.hSub z₀) y := rfl
      rw [hfeq, hd.fderiv]
      simp
    dsimp only [jac2D, a₁, b₁]
    rw [hfd_sub ha_cd wBasisX, hfd_sub hb_cd wBasisY, hfd_sub ha_cd wBasisY, hfd_sub hb_cd wBasisX]
    ring
  have hgrad_norm {g : E2 → ℝ} (hg : ContDiff ℝ 2 g) :
      ∫ y : E2, ‖∇ (fun w : E2 ↦ g (z₀ - w)) y‖ ^ 2 = ∫ x : E2, ‖∇ g x‖ ^ 2 := by
    have hpt (y : E2) : ‖∇ (fun w : E2 ↦ g (z₀ - w)) y‖ ^ 2 = ‖∇ g (z₀ - y)‖ ^ 2 := by
      have hd := (hg.differentiable (by decide) (z₀ - y)).hasFDerivAt.comp y
        ((hasFDerivAt_const z₀ y).sub (hasFDerivAt_id y))
      have hgr : ∇ (fun w : E2 ↦ g (z₀ - w)) y = -∇ g (z₀ - y) := by
        change (toDual ℝ E2).symm (fderiv ℝ (g ∘ HSub.hSub z₀) y) =
          -(toDual ℝ E2).symm (fderiv ℝ g (z₀ - y))
        rw [hd.fderiv, zero_sub, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, map_neg]
      rw [hgr, norm_neg]
    simp_rw [hpt]
    exact MeasureTheory.integral_sub_left_eq_self (fun x : E2 ↦ ‖∇ g x‖ ^ 2) volume z₀
  have hbound := abs_integral_log_norm_mul_jac2D_le ha1 hb1 ha1_supp hb1_supp
  rw [hgrad_norm ha_cd, hgrad_norm hb_cd] at hbound
  have heq_pot : ∫ y : E2, Real.log ‖y‖ * jac2D a b (z₀ - y) =
      ∫ y : E2, Real.log ‖y‖ * jac2D a₁ b₁ y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hjac_eq y]
  rw [logPotential_def, heq_pot, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.2 (by positivity))]
  calc (2 * Real.pi)⁻¹ * |∫ y : E2, Real.log ‖y‖ * jac2D a₁ b₁ y|
      ≤ (2 * Real.pi)⁻¹ * (Real.pi * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 / 2 : ℝ) * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
        field_simp [Real.pi_ne_zero]

lemma abs_integral_mul_jac2D_le {c a b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc_cd : ContDiff ℝ 2 c) (ha_cd : ContDiff ℝ 4 a) (hb_cd : ContDiff ℝ 4 b)
    (hc_supp : HasCompactSupport c) (ha_supp : HasCompactSupport a)
    (hb_supp : HasCompactSupport b) :
    |∫ x : EuclideanSpace ℝ (Fin 2), c x * jac2D a b x| ≤
      √(∫ x : EuclideanSpace ℝ (Fin 2), ‖∇ c x‖ ^ 2) *
        √(∫ x : EuclideanSpace ℝ (Fin 2), ‖∇ a x‖ ^ 2) *
          √(∫ x : EuclideanSpace ℝ (Fin 2), ‖∇ b x‖ ^ 2) := by
  have ha2 : ContDiff ℝ 2 a := ha_cd.of_le (by decide)
  have hb2 : ContDiff ℝ 2 b := hb_cd.of_le (by decide)
  have hjac_cd : ContDiff ℝ 3 (jac2D a b) := by
    have hax : ContDiff ℝ 3 (fun y : E2 ↦ fderiv ℝ a y wBasisX) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp (ha_cd.fderiv_right (by decide))
    have hay : ContDiff ℝ 3 (fun y : E2 ↦ fderiv ℝ a y wBasisY) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp (ha_cd.fderiv_right (by decide))
    have hbx : ContDiff ℝ 3 (fun y : E2 ↦ fderiv ℝ b y wBasisX) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp (hb_cd.fderiv_right (by decide))
    have hby : ContDiff ℝ 3 (fun y : E2 ↦ fderiv ℝ b y wBasisY) :=
      (ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp (hb_cd.fderiv_right (by decide))
    exact (hax.mul hby).sub (hay.mul hbx)
  have hjac_supp : HasCompactSupport (jac2D a b) := by
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' ha_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    simp [jac2D, fderiv_eq_zero_outside hR (by linarith)]
  have hjac_int : ∫ x : E2, jac2D a b x = 0 := integral_jac2D_eq_zero ha2 hb2 ha_supp
  let u : E2 → ℝ := logPotential (jac2D a b)
  obtain ⟨hu_grad_int, hu_f_int, hu_energy⟩ :=
    integral_norm_gradient_logPotential_sq_eq hjac_cd hjac_supp hjac_int
  have hpot_bd : ∀ z : E2, |u z| ≤
      (1 / 2 : ℝ) * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) :=
    abs_logPotential_jac2D_le ha2 hb2 ha_supp hb_supp
  have ha_mem : MemLp (fun x : E2 ↦ ‖∇ a x‖) 2 volume := by
    have hc : Continuous (fun x : E2 ↦ ‖∇ a x‖) :=
      (continuous_norm.comp (ha2.continuous_fderiv (by decide))).congr fun x ↦ by simp [gradient]
    refine hc.memLp_of_hasCompactSupport ?_
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' ha_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    simp [gradient, fderiv_eq_zero_outside hR (by linarith)]
  have hb_mem : MemLp (fun x : E2 ↦ ‖∇ b x‖) 2 volume := by
    have hc : Continuous (fun x : E2 ↦ ‖∇ b x‖) :=
      (continuous_norm.comp (hb2.continuous_fderiv (by decide))).congr fun x ↦ by simp [gradient]
    refine hc.memLp_of_hasCompactSupport ?_
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' hb_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    simp [gradient, fderiv_eq_zero_outside hR (by linarith)]
  have hjac_l1 : ∫ x : E2, |jac2D a b x| ≤
      √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
    have hpt_le (x : E2) : |jac2D a b x| ≤ ‖∇ a x‖ * ‖∇ b x‖ := by
      have ha_sq : ‖∇ a x‖ ^ 2 =
          fderiv ℝ a x wBasisX ^ 2 + fderiv ℝ a x wBasisY ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_wBasis
          (ha2.differentiable (by decide) x) (ha2.differentiable (by decide) x)]
        ring
      have hb_sq : ‖∇ b x‖ ^ 2 =
          fderiv ℝ b x wBasisX ^ 2 + fderiv ℝ b x wBasisY ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_wBasis
          (hb2.differentiable (by decide) x) (hb2.differentiable (by decide) x)]
        ring
      have hsq : jac2D a b x ^ 2 ≤ (‖∇ a x‖ * ‖∇ b x‖) ^ 2 := by
        rw [mul_pow, ha_sq, hb_sq]
        dsimp only [jac2D]
        nlinarith [sq_nonneg (fderiv ℝ a x wBasisX * fderiv ℝ b x wBasisX +
          fderiv ℝ a x wBasisY * fderiv ℝ b x wBasisY)]
      have hab_nn : 0 ≤ ‖∇ a x‖ * ‖∇ b x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hab_nn)
    have hint_l1 : Integrable (fun x : E2 ↦ |jac2D a b x|) volume :=
      (hjac_cd.continuous.abs).integrable_of_hasCompactSupport hjac_supp.abs
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha_mem hb_mem
    have hcs_sqrt : ∫ x : E2, ‖∇ a x‖ * ‖∇ b x‖ ≤
        √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    calc ∫ x : E2, |jac2D a b x|
        ≤ ∫ x : E2, ‖∇ a x‖ * ‖∇ b x‖ :=
          integral_mono hint_l1 (ha_mem.integrable_mul hb_mem) hpt_le
      _ ≤ √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := hcs_sqrt
  have hu_grad_bd : √(∫ z : E2, ‖∇ u z‖ ^ 2) ≤
      √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2) := by
    let M : ℝ := (1 / 2 : ℝ) * √(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)
    have hM_nn : 0 ≤ M := by positivity
    have huf_le : ∫ z : E2, u z * jac2D a b z ≤
        (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) ^ 2 := by
      calc ∫ z : E2, u z * jac2D a b z
          ≤ ∫ z : E2, M * |jac2D a b z| := by
            refine integral_mono hu_f_int
              (((hjac_cd.continuous.abs).integrable_of_hasCompactSupport hjac_supp.abs).const_mul M)
              fun z ↦ ?_
            calc u z * jac2D a b z ≤ |u z * jac2D a b z| := le_abs_self _
              _ = |u z| * |jac2D a b z| := abs_mul _ _
              _ ≤ M * |jac2D a b z| := mul_le_mul_of_nonneg_right (hpot_bd z) (abs_nonneg _)
        _ = M * ∫ z : E2, |jac2D a b z| := integral_const_mul _ _
        _ ≤ M * (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hjac_l1 hM_nn
        _ = (1 / 2 : ℝ) * (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) ^ 2 := by
            dsimp only [M]; ring
        _ ≤ (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) ^ 2 := by
            nlinarith [sq_nonneg (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2))]
    rw [hu_energy]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, huf_le⟩
  have hu_cd : ContDiff ℝ 2 u := contDiff_two_logPotential (hjac_cd.of_le (by decide)) hjac_supp
  have hibp := integral_inner_gradient_eq_neg_mul_laplacian hc_cd hc_supp hu_cd
  have hpois : - ∫ x : E2, c x * Δ u x = ∫ x : E2, c x * jac2D a b x := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [u]
    rw [laplacian_logPotential_eq_neg hjac_cd hjac_supp x]
    ring
  have hc_grad_mem : MemLp (fun x : E2 ↦ ‖∇ c x‖) 2 volume := by
    have hc : Continuous (fun x : E2 ↦ ‖∇ c x‖) :=
      continuous_norm.comp
        ((toDual ℝ E2).symm.continuous.comp (hc_cd.continuous_fderiv two_ne_zero))
    refine hc.memLp_of_hasCompactSupport ?_
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' hc_supp
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    simp [gradient, fderiv_eq_zero_outside hR (by linarith)]
  have hu_grad_mem : MemLp (fun x : E2 ↦ ‖∇ u x‖) 2 volume := by
    have hc : Continuous (fun x : E2 ↦ ‖∇ u x‖) :=
      continuous_norm.comp
        ((toDual ℝ E2).symm.continuous.comp (hu_cd.continuous_fderiv two_ne_zero))
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
    simpa [Real.norm_eq_abs, sq_abs] using hu_grad_int
  have hcs_cu := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hc_grad_mem hu_grad_mem
  have hcs_cu_sqrt : ∫ x : E2, ‖∇ c x‖ * ‖∇ u x‖ ≤
      √(∫ x : E2, ‖∇ c x‖ ^ 2) * √(∫ z : E2, ‖∇ u z‖ ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hcs_cu
    rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact h1
  have hint_inner : Integrable (fun x : E2 ↦ ⟪∇ c x, ∇ u x⟫_ℝ) volume := by
    refine (hc_grad_mem.integrable_mul hu_grad_mem).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · have hc1 : Continuous (∇ c) :=
        (toDual ℝ E2).symm.continuous.comp (hc_cd.continuous_fderiv two_ne_zero)
      have hc2 : Continuous (∇ u) :=
        (toDual ℝ E2).symm.continuous.comp (hu_cd.continuous_fderiv two_ne_zero)
      exact (hc1.inner hc2).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
  calc |∫ x : E2, c x * jac2D a b x|
      = |∫ x : E2, ⟪∇ c x, ∇ u x⟫_ℝ| := by rw [← hpois, ← hibp]
    _ ≤ ∫ x : E2, |⟪∇ c x, ∇ u x⟫_ℝ| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ ⟪∇ c x, ∇ u x⟫_ℝ)
    _ ≤ ∫ x : E2, ‖∇ c x‖ * ‖∇ u x‖ :=
        integral_mono hint_inner.abs (hc_grad_mem.integrable_mul hu_grad_mem) fun x ↦
          abs_real_inner_le_norm _ _
    _ ≤ √(∫ x : E2, ‖∇ c x‖ ^ 2) * √(∫ z : E2, ‖∇ u z‖ ^ 2) := hcs_cu_sqrt
    _ ≤ √(∫ x : E2, ‖∇ c x‖ ^ 2) * (√(∫ x : E2, ‖∇ a x‖ ^ 2) * √(∫ x : E2, ‖∇ b x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hu_grad_bd (Real.sqrt_nonneg _)
    _ = √(∫ x : E2, ‖∇ c x‖ ^ 2) * √(∫ x : E2, ‖∇ a x‖ ^ 2) *
          √(∫ x : E2, ‖∇ b x‖ ^ 2) := by ring


end Papers.arxiv_2104_01513
