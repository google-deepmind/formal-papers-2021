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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_01513.WentePolar
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Logarithmic Potential and Poisson Identity on `ℝ²`

This module establishes integration-by-parts identities and properties of the planar logarithmic
potential `logPotential f x = -(2π)⁻¹ ∫_y log ‖x - y‖ f(y)` for smooth compactly supported
functions `f ∈ C_c^∞(ℝ²; ℝ)`: `C²` regularity (`contDiff_two_logPotential`), the pointwise Poisson
identity `Δ (logPotential f) = -f` (`laplacian_logPotential_eq_neg`), far-field decay of the
potential and its gradient for zero-mean `f` (`norm_logPotential_le_div`,
`norm_fderiv_logPotential_le_div_sq`), and the Dirichlet energy identity
`∫ ‖∇ (logPotential f)‖² = ∫ (logPotential f) * f` (`integral_norm_gradient_logPotential_sq_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 2. Integration by Parts on `ℝ²` and the Logarithmic Potential -/

private lemma b0_eq_wBasisX : EuclideanSpace.basisFun (Fin 2) ℝ 0 = wBasisX := by
  ext i; fin_cases i <;> simp [wBasisX_def]

private lemma b1_eq_wBasisY : EuclideanSpace.basisFun (Fin 2) ℝ 1 = wBasisY := by
  ext i; fin_cases i <;> simp [wBasisY_def]

private lemma hasDerivAt_coordX {h : E2 → ℝ} (x₀ x₁ : ℝ)
    (hh : DifferentiableAt ℝ h (WithLp.toLp 2 ![x₀, x₁])) :
    HasDerivAt (fun s ↦ h (WithLp.toLp 2 ![s, x₁]))
      (fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisX) x₀ := by
  have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, x₁]) wBasisX x₀ := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![s, x₁]) =
        fun s : ℝ ↦ s • wBasisX + x₁ • wBasisY := by
      funext s; ext i; fin_cases i <;> simp
    rw [heq]
    simpa [one_smul] using ((hasDerivAt_id x₀).smul_const wBasisX).add_const (x₁ • wBasisY)
  exact (hh.hasFDerivAt.comp_hasDerivAt x₀ hline).congr_deriv (by simp)

private lemma hasDerivAt_coordY {h : E2 → ℝ} (x₀ x₁ : ℝ)
    (hh : DifferentiableAt ℝ h (WithLp.toLp 2 ![x₀, x₁])) :
    HasDerivAt (fun s ↦ h (WithLp.toLp 2 ![x₀, s]))
      (fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisY) x₁ := by
  have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![x₀, s]) wBasisY x₁ := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ![x₀, s]) =
        fun s : ℝ ↦ x₀ • wBasisX + s • wBasisY := by
      funext s; ext i; fin_cases i <;> simp
    rw [heq]
    simpa [one_smul] using (((hasDerivAt_id x₁).smul_const wBasisY).const_add (x₀ • wBasisX))
  exact (hh.hasFDerivAt.comp_hasDerivAt x₁ hline).congr_deriv (by simp)

lemma exists_closedBall_tsupport' {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : HasCompactSupport h) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → h x = 0 := by
  obtain ⟨R, hR⟩ := hh.isCompact.isBounded.subset_closedBall (0 : E2)
  refine ⟨max R 1 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport h := subset_tsupport h hne
  have hx' : ‖x‖ ≤ R := by simpa [dist_zero_right] using mem_closedBall_iff_norm.mp (hR hmem)
  have h1 : R ≤ max R 1 := le_max_left R 1
  linarith

lemma fderiv_eq_zero_outside {h : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hzero : ∀ x, R ≤ ‖x‖ → h x = 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : R < ‖x‖) :
    fderiv ℝ h x = 0 := by
  have heq : h =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hzero y hy.le
  rw [heq.fderiv_eq]; simp

lemma hasCompactSupport_fderiv_apply {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_supp : HasCompactSupport h) (v : EuclideanSpace ℝ (Fin 2)) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ h x v) := by
  obtain ⟨R, _, hzero⟩ := exists_closedBall_tsupport' hh_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
    fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  change fderiv ℝ h x v ≠ 0 at hx
  exact hx (by rw [fderiv_eq_zero_outside hzero (by linarith)]; simp)

lemma integral_fderiv_wBasisX_eq_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_cd : ContDiff ℝ 1 h) (hh_supp : HasCompactSupport h) :
    ∫ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ h x wBasisX = 0 := by
  obtain ⟨R, hR, hzero⟩ := exists_closedBall_tsupport' hh_supp
  have hcont : Continuous (fun x : E2 ↦ fderiv ℝ h x wBasisX) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp (hh_cd.continuous_fderiv one_ne_zero)
  have hint_deriv : Integrable (fun x : E2 ↦ fderiv ℝ h x wBasisX) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply hh_supp wBasisX)
  rw [integral_e2_eq_prod]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ h (WithLp.toLp 2 ![p.1, p.2]) wBasisX)
      (volume.prod volume) := by
    have hmp := measurePreserving_e2ProdEquiv.symm
    have h0 := (hmp.integrable_comp_emb e2ProdEquiv.symm.measurableEmbedding).mpr hint_deriv
    refine h0.congr (ae_of_all _ fun p ↦ ?_)
    simp [e2ProdEquiv_symm_apply]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [MeasureTheory.integral_prod_symm
    (fun p : ℝ × ℝ ↦ fderiv ℝ h (WithLp.toLp 2 ![p.1, p.2]) wBasisX) hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x₁ ↦ ?_)
  dsimp only
  have hftc : ∫ x₀ in (-R - 1)..(R + 1), fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisX =
      h (WithLp.toLp 2 ![R + 1, x₁]) - h (WithLp.toLp 2 ![-R - 1, x₁]) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x₀ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) (fun x₀ _ ↦ ?_) ?_
    · exact hasDerivAt_coordX x₀ x₁ (hh_cd.differentiable one_ne_zero _)
    · have hline : Continuous (fun x₀ : ℝ ↦ WithLp.toLp 2 ![x₀, x₁]) := by fun_prop
      exact (hcont.comp hline).intervalIntegrable _ _
  have hv_right : h (WithLp.toLp 2 ![R + 1, x₁]) = 0 := by
    refine hzero _ ?_
    have h0 : |R + 1| ≤ ‖WithLp.toLp 2 ![R + 1, x₁]‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![R + 1, x₁]) 0
    linarith [abs_of_pos (by linarith : 0 < R + 1)]
  have hv_left : h (WithLp.toLp 2 ![-R - 1, x₁]) = 0 := by
    refine hzero _ ?_
    have h0 : |-R - 1| ≤ ‖WithLp.toLp 2 ![-R - 1, x₁]‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![-R - 1, x₁]) 0
    have habs : |-R - 1| = R + 1 := by
      rw [abs_of_neg (by linarith)]; ring
    linarith
  have hvanish : ∫ x₀ : ℝ, fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisX =
      ∫ x₀ in (-R - 1)..(R + 1), fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisX := by
    rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    by_cases hx₀ : x₀ ∈ Ioc (-R - 1) (R + 1)
    · rw [Set.indicator_of_mem hx₀]
    · rw [Set.indicator_of_notMem hx₀]
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx₀
      have habs : R < |x₀| := by
        rcases hx₀ with hle | hgt
        · linarith [neg_le_abs x₀]
        · linarith [le_abs_self x₀]
      have hnorm : R < ‖WithLp.toLp 2 ![x₀, x₁]‖ := by
        have h0 : |x₀| ≤ ‖WithLp.toLp 2 ![x₀, x₁]‖ := by
          simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x₀, x₁]) 0
        linarith
      dsimp only
      rw [fderiv_eq_zero_outside hzero hnorm]
      simp
  rw [hvanish, hftc, hv_right, hv_left, sub_zero]
  rfl

lemma integral_fderiv_wBasisY_eq_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_cd : ContDiff ℝ 1 h) (hh_supp : HasCompactSupport h) :
    ∫ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ h x wBasisY = 0 := by
  obtain ⟨R, hR, hzero⟩ := exists_closedBall_tsupport' hh_supp
  have hcont : Continuous (fun x : E2 ↦ fderiv ℝ h x wBasisY) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp (hh_cd.continuous_fderiv one_ne_zero)
  have hint_deriv : Integrable (fun x : E2 ↦ fderiv ℝ h x wBasisY) volume :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply hh_supp wBasisY)
  rw [integral_e2_eq_prod]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ h (WithLp.toLp 2 ![p.1, p.2]) wBasisY)
      (volume.prod volume) := by
    have hmp := measurePreserving_e2ProdEquiv.symm
    have h0 := (hmp.integrable_comp_emb e2ProdEquiv.symm.measurableEmbedding).mpr hint_deriv
    refine h0.congr (ae_of_all _ fun p ↦ ?_)
    simp [e2ProdEquiv_symm_apply]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [MeasureTheory.integral_prod
    (fun p : ℝ × ℝ ↦ fderiv ℝ h (WithLp.toLp 2 ![p.1, p.2]) wBasisY) hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  have hftc : ∫ x₁ in (-R - 1)..(R + 1), fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisY =
      h (WithLp.toLp 2 ![x₀, R + 1]) - h (WithLp.toLp 2 ![x₀, -R - 1]) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x₁ : ℝ ↦ h (WithLp.toLp 2 ![x₀, x₁])) (fun x₁ _ ↦ ?_) ?_
    · exact hasDerivAt_coordY x₀ x₁ (hh_cd.differentiable one_ne_zero _)
    · have hline : Continuous (fun x₁ : ℝ ↦ WithLp.toLp 2 ![x₀, x₁]) := by fun_prop
      exact (hcont.comp hline).intervalIntegrable _ _
  have hv_right : h (WithLp.toLp 2 ![x₀, R + 1]) = 0 := by
    refine hzero _ ?_
    have h1 : |R + 1| ≤ ‖WithLp.toLp 2 ![x₀, R + 1]‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x₀, R + 1]) 1
    linarith [abs_of_pos (by linarith : 0 < R + 1)]
  have hv_left : h (WithLp.toLp 2 ![x₀, -R - 1]) = 0 := by
    refine hzero _ ?_
    have h1 : |-R - 1| ≤ ‖WithLp.toLp 2 ![x₀, -R - 1]‖ := by
      simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x₀, -R - 1]) 1
    have habs : |-R - 1| = R + 1 := by
      rw [abs_of_neg (by linarith)]; ring
    linarith
  have hvanish : ∫ x₁ : ℝ, fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisY =
      ∫ x₁ in (-R - 1)..(R + 1), fderiv ℝ h (WithLp.toLp 2 ![x₀, x₁]) wBasisY := by
    rw [intervalIntegral.integral_of_le (by linarith),
        ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x₁ ↦ ?_)
    by_cases hx₁ : x₁ ∈ Ioc (-R - 1) (R + 1)
    · rw [Set.indicator_of_mem hx₁]
    · rw [Set.indicator_of_notMem hx₁]
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx₁
      have habs : R < |x₁| := by
        rcases hx₁ with hle | hgt
        · linarith [neg_le_abs x₁]
        · linarith [le_abs_self x₁]
      have hnorm : R < ‖WithLp.toLp 2 ![x₀, x₁]‖ := by
        have h1 : |x₁| ≤ ‖WithLp.toLp 2 ![x₀, x₁]‖ := by
          simpa using PiLp.norm_apply_le (WithLp.toLp 2 ![x₀, x₁]) 1
        linarith
      dsimp only
      rw [fderiv_eq_zero_outside hzero hnorm]
      simp
  rw [hvanish, hftc, hv_right, hv_left, sub_zero]
  rfl

lemma integral_mul_fderiv_dir_eq_neg {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g) (hf_supp : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin 2))
    (hv_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x * fderiv ℝ g x v) volume)
    (hv_int' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ f x v * g x) volume)
    (hz : v = wBasisX ∨ v = wBasisY) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x * fderiv ℝ g x v =
      - ∫ x : EuclideanSpace ℝ (Fin 2), fderiv ℝ f x v * g x := by
  have hsum : ∫ x : E2, fderiv ℝ (fun y ↦ f y * g y) x v = 0 := by
    have hcd : ContDiff ℝ 1 (fun y ↦ f y * g y) := hf_cd.mul hg_cd
    have hsupp : HasCompactSupport (fun y ↦ f y * g y) := hf_supp.mul_right
    rcases hz with rfl | rfl
    · exact integral_fderiv_wBasisX_eq_zero hcd hsupp
    · exact integral_fderiv_wBasisY_eq_zero hcd hsupp
  have hprod : (fun x : E2 ↦ fderiv ℝ (fun y ↦ f y * g y) x v) =
      fun x : E2 ↦ f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
    funext x
    have hf' := (hf_cd.differentiable one_ne_zero x).hasFDerivAt
    have hg' := (hg_cd.differentiable one_ne_zero x).hasFDerivAt
    have hfg : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
      hf'.mul hg'
    rw [hfg.fderiv]
    simp [smul_eq_mul, mul_comm]
  rw [hprod, integral_add hv_int hv_int'] at hsum
  linarith

lemma laplacian_eq_fderiv_fderiv_wBasis {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ g x =
      fderiv ℝ (fun y ↦ fderiv ℝ g y wBasisX) x wBasisX +
        fderiv ℝ (fun y ↦ fderiv ℝ g y wBasisY) x wBasisY := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlap := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g b) x
  rw [hlap, Fin.sum_univ_two, b0_eq_wBasisX, b1_eq_wBasisY]
  have hdir (v : E2) :
      iteratedFDeriv ℝ 2 g x ![v, v] = fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have hev := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    have heq : (fun y ↦ fderiv ℝ g y v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g := rfl
    rw [heq, hev]
    rfl
  rw [hdir wBasisX, hdir wBasisY]

lemma inner_gradient_eq_wBasis {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ⟪∇ f x, ∇ g x⟫_ℝ =
      fderiv ℝ f x wBasisX * fderiv ℝ g x wBasisX +
        fderiv ℝ f x wBasisY * fderiv ℝ g x wBasisY := by
  have h0 (h : E2 → ℝ) (hh : DifferentiableAt ℝ h x) : ∇ h x 0 = fderiv ℝ h x wBasisX := by
    have hi : ⟪wBasisX, ∇ h x⟫_ℝ = (∇ h x).ofLp 0 := by
      simpa [wBasisX_def, one_mul] using EuclideanSpace.inner_single_left 0 (1 : ℝ) (∇ h x)
    rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient]
  have h1 (h : E2 → ℝ) (hh : DifferentiableAt ℝ h x) : ∇ h x 1 = fderiv ℝ h x wBasisY := by
    have hi : ⟪wBasisY, ∇ h x⟫_ℝ = (∇ h x).ofLp 1 := by
      simpa [wBasisY_def, one_mul] using EuclideanSpace.inner_single_left 1 (1 : ℝ) (∇ h x)
    rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      h0 f hf, h1 f hf, h0 g hg, h1 g hg]
  ring

lemma continuous_laplacian_of_contDiff {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (Δ g) := by
  have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y wBasisX) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp (hg.fderiv_right (m := 1) le_rfl)
  have h2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y wBasisY) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp (hg.fderiv_right (m := 1) le_rfl)
  have heq : Δ g = fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y wBasisX) x wBasisX +
      fderiv ℝ (fun y ↦ fderiv ℝ g y wBasisY) x wBasisY :=
    funext (laplacian_eq_fderiv_fderiv_wBasis hg)
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (h1.continuous_fderiv one_ne_zero)).add
    ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp (h2.continuous_fderiv one_ne_zero))

lemma integral_inner_gradient_eq_neg_mul_laplacian
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hu_cd : ContDiff ℝ 2 u) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ⟪∇ φ x, ∇ u x⟫_ℝ =
      - ∫ x : EuclideanSpace ℝ (Fin 2), φ x * Δ u x := by
  have hx1_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y wBasisX) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp (hu_cd.fderiv_right (m := 1) le_rfl)
  have hy1_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y wBasisY) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp (hu_cd.fderiv_right (m := 1) le_rfl)
  have hφ1_cd : ContDiff ℝ 1 φ := hφ_cd.of_le one_le_two
  have hint_x : Integrable (fun x : E2 ↦ fderiv ℝ φ x wBasisX * fderiv ℝ u x wBasisX) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp (hφ1_cd.continuous_fderiv one_ne_zero)
      |>.mul hx1_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ_supp wBasisX |>.mul_right)
  have hint_y : Integrable (fun x : E2 ↦ fderiv ℝ φ x wBasisY * fderiv ℝ u x wBasisY) volume :=
    ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp (hφ1_cd.continuous_fderiv one_ne_zero)
      |>.mul hy1_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ_supp wBasisY |>.mul_right)
  have hint_xx : Integrable (fun x : E2 ↦
      φ x * fderiv ℝ (fun y ↦ fderiv ℝ u y wBasisX) x wBasisX) volume :=
    (hφ_cd.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (hx1_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hint_yy : Integrable (fun x : E2 ↦
      φ x * fderiv ℝ (fun y ↦ fderiv ℝ u y wBasisY) x wBasisY) volume :=
    (hφ_cd.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (hy1_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport hφ_supp.mul_right
  have hpt : (fun x : E2 ↦ ⟪∇ φ x, ∇ u x⟫_ℝ) =
      fun x : E2 ↦ fderiv ℝ φ x wBasisX * fderiv ℝ u x wBasisX +
        fderiv ℝ φ x wBasisY * fderiv ℝ u x wBasisY := by
    funext x
    exact inner_gradient_eq_wBasis (hφ_cd.differentiable two_ne_zero x)
      (hu_cd.differentiable two_ne_zero x)
  have hpt_lap : (fun x : E2 ↦ φ x * Δ u x) =
      fun x : E2 ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ u y wBasisX) x wBasisX +
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ u y wBasisY) x wBasisY := by
    funext x
    rw [laplacian_eq_fderiv_fderiv_wBasis hu_cd x, mul_add]
  have hx_ibp := integral_mul_fderiv_dir_eq_neg hφ1_cd hx1_cd hφ_supp wBasisX
    hint_xx hint_x (Or.inl rfl)
  have hy_ibp := integral_mul_fderiv_dir_eq_neg hφ1_cd hy1_cd hφ_supp wBasisY
    hint_yy hint_y (Or.inr rfl)
  rw [hpt, hpt_lap, integral_add hint_x hint_y, integral_add hint_xx hint_yy]
  linarith

lemma integral_mul_laplacian_eq_integral_laplacian_mul
    {φ u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) (hu_cd : ContDiff ℝ 2 u) :
    ∫ x : EuclideanSpace ℝ (Fin 2), φ x * Δ u x =
      ∫ x : EuclideanSpace ℝ (Fin 2), Δ φ x * u x := by
  have h1 := integral_inner_gradient_eq_neg_mul_laplacian hφ_cd hφ_supp hu_cd
  have hφx1_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y wBasisX) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp (hφ_cd.fderiv_right (m := 1) le_rfl)
  have hφy1_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ φ y wBasisY) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp (hφ_cd.fderiv_right (m := 1) le_rfl)
  have hu1_cd : ContDiff ℝ 1 u := hu_cd.of_le one_le_two
  have hint_x : Integrable (fun x : E2 ↦ fderiv ℝ φ x wBasisX * fderiv ℝ u x wBasisX) volume :=
    (hφx1_cd.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (hu1_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ_supp wBasisX |>.mul_right)
  have hint_y : Integrable (fun x : E2 ↦ fderiv ℝ φ x wBasisY * fderiv ℝ u x wBasisY) volume :=
    (hφy1_cd.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (hu1_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hφ_supp wBasisY |>.mul_right)
  have hint_xx : Integrable (fun x : E2 ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisX) x wBasisX * u x) volume :=
    (((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (hφx1_cd.continuous_fderiv one_ne_zero)).mul hu_cd.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hφ_supp wBasisX)
        wBasisX).mul_right)
  have hint_yy : Integrable (fun x : E2 ↦
      fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisY) x wBasisY * u x) volume :=
    (((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (hφy1_cd.continuous_fderiv one_ne_zero)).mul hu_cd.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hφ_supp wBasisY)
        wBasisY).mul_right)
  have hpt : (fun x : E2 ↦ ⟪∇ φ x, ∇ u x⟫_ℝ) =
      fun x : E2 ↦ fderiv ℝ φ x wBasisX * fderiv ℝ u x wBasisX +
        fderiv ℝ φ x wBasisY * fderiv ℝ u x wBasisY := by
    funext x
    exact inner_gradient_eq_wBasis (hφ_cd.differentiable two_ne_zero x)
      (hu_cd.differentiable two_ne_zero x)
  have hpt_lap : (fun x : E2 ↦ Δ φ x * u x) =
      fun x : E2 ↦ fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisX) x wBasisX * u x +
        fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisY) x wBasisY * u x := by
    funext x
    rw [laplacian_eq_fderiv_fderiv_wBasis hφ_cd x, add_mul]
  have hx_ibp := integral_mul_fderiv_dir_eq_neg hφx1_cd hu1_cd
    (hasCompactSupport_fderiv_apply hφ_supp wBasisX) wBasisX
    (hint_x.congr (ae_of_all _ fun _ ↦ by ring)) hint_xx (Or.inl rfl)
  have hy_ibp := integral_mul_fderiv_dir_eq_neg hφy1_cd hu1_cd
    (hasCompactSupport_fderiv_apply hφ_supp wBasisY) wBasisY
    (hint_y.congr (ae_of_all _ fun _ ↦ by ring)) hint_yy (Or.inr rfl)
  have h2 : ∫ x : E2, ⟪∇ φ x, ∇ u x⟫_ℝ = - ∫ x : E2, Δ φ x * u x := by
    rw [hpt, hpt_lap, integral_add hint_x hint_y, integral_add hint_xx hint_yy]
    have hx' : ∫ x : E2, fderiv ℝ φ x wBasisX * fderiv ℝ u x wBasisX =
        - ∫ x : E2, fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisX) x wBasisX * u x := by
      simpa [mul_comm] using hx_ibp
    have hy' : ∫ x : E2, fderiv ℝ φ x wBasisY * fderiv ℝ u x wBasisY =
        - ∫ x : E2, fderiv ℝ (fun y ↦ fderiv ℝ φ y wBasisY) x wBasisY * u x := by
      simpa [mul_comm] using hy_ibp
    linarith
  linarith

/-- Planar logarithmic potential `-(2π)⁻¹ ∫_{ℝ²} log ‖y‖ f(z - y) dy`. -/
@[expose] def logPotential (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.pi)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), Real.log ‖y‖ * f (z - y)

/-- Unfolding equality for `logPotential`. -/
lemma logPotential_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    logPotential f z =
      -(2 * Real.pi)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), Real.log ‖y‖ * f (z - y) := rfl

lemma exists_norm_bound_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hg_supp.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : g x = 0
  · simp [hx]
  · exact (hC x (subset_tsupport g hx)).trans (le_max_left _ _)

private lemma hasCompactSupport_fderiv_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E2 → F} (hg : HasCompactSupport g) :
    HasCompactSupport (fderiv ℝ g) := by
  obtain ⟨R, _, hzero_norm⟩ := exists_closedBall_tsupport' (h := fun w ↦ ‖g w‖) hg.norm
  have hzero : ∀ w, R ≤ ‖w‖ → g w = 0 := fun w hw ↦ norm_eq_zero.mp (hzero_norm w hw)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
    fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  apply hw
  have heq : g =ᶠ[𝓝 w] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
    exact hzero y (by linarith)
  rw [heq.fderiv_eq]; simp

lemma integrable_log_norm_mul_comp_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖ • g (z - y)) volume := by
  obtain ⟨R, _, hzero⟩ := exists_closedBall_tsupport' (h := fun w ↦ ‖g w‖) hg_supp.norm
  have hzero' : ∀ w, R ≤ ‖w‖ → g w = 0 := fun w hw ↦ norm_eq_zero.mp (hzero w hw)
  let R₁ := ‖z‖ + R + 1
  obtain ⟨M, hM_nn, hMg⟩ := exists_norm_bound_of_hasCompactSupport hg_cont hg_supp
  have hbound : Integrable (fun y : E2 ↦ M * (ball (0 : E2) R₁).indicator
      (fun w ↦ |Real.log ‖w‖|) y) volume :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_log_norm_ball R₁).abs).const_mul M
  have hmeas : AEStronglyMeasurable (fun y : E2 ↦ Real.log ‖y‖ • g (z - y)) volume := by
    have hm_log : Measurable (fun y : E2 ↦ Real.log ‖y‖) :=
      Real.measurable_log.comp continuous_norm.measurable
    have hm_g : Measurable (fun y : E2 ↦ g (z - y)) :=
      (hg_cont.comp (continuous_const.sub continuous_id)).measurable
    exact (hm_log.smul hm_g).aestronglyMeasurable
  refine hbound.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : E2) R₁
  · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg (z - y)) (abs_nonneg _)
  · have hy_not : y ∉ ball (0 : E2) R₁ := hy
    rw [mem_ball_zero_iff, not_lt] at hy
    have hzy : R ≤ ‖z - y‖ := by
      have := norm_sub_norm_le y z
      rw [norm_sub_rev] at this
      linarith
    rw [hzero' (z - y) hzy, smul_zero, norm_zero, Set.indicator_of_notMem hy_not, mul_zero]

private lemma hasFDerivAt_integral_log_norm_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {g : E2 → F} (hg_cd : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) (z₀ : E2) :
    HasFDerivAt (fun z : E2 ↦ ∫ y : E2, Real.log ‖y‖ • g (z - y))
      (∫ y : E2, Real.log ‖y‖ • fderiv ℝ g (z₀ - y)) z₀ := by
  obtain ⟨R, _, hzero_norm⟩ := exists_closedBall_tsupport' (h := fun w ↦ ‖g w‖) hg_supp.norm
  have hzero : ∀ w, R ≤ ‖w‖ → g w = 0 := fun w hw ↦ norm_eq_zero.mp (hzero_norm w hw)
  have hdf_cont : Continuous (fderiv ℝ g) := hg_cd.continuous_fderiv one_ne_zero
  have hdf_supp : HasCompactSupport (fderiv ℝ g) :=
    hasCompactSupport_fderiv_of_hasCompactSupport hg_supp
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_bound_of_hasCompactSupport hdf_cont hdf_supp
  let R₁ := ‖z₀‖ + 1 + R + 1
  let bound : E2 → ℝ := fun y ↦ M * (ball (0 : E2) R₁).indicator (fun w ↦ |Real.log ‖w‖|) y
  have hbound_int : Integrable bound volume :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_log_norm_ball R₁).abs).const_mul M
  have hm_log : Measurable (fun y : E2 ↦ Real.log ‖y‖) :=
    Real.measurable_log.comp continuous_norm.measurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z₀ 1)
    (F' := fun z y ↦ Real.log ‖y‖ • fderiv ℝ g (z - y))
    (ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun z ↦ ?_
    have hm_g : Measurable (fun y : E2 ↦ g (z - y)) :=
      (hg_cd.continuous.comp (continuous_const.sub continuous_id)).measurable
    exact (hm_log.smul hm_g).aestronglyMeasurable
  · exact integrable_log_norm_mul_comp_sub hg_cd.continuous hg_supp z₀
  · have hm_df : Measurable (fun y : E2 ↦ fderiv ℝ g (z₀ - y)) :=
      (hdf_cont.comp (continuous_const.sub continuous_id)).measurable
    exact (hm_log.smul hm_df).aestronglyMeasurable
  · refine ae_of_all _ fun y z hz ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ ball (0 : E2) R₁
    · dsimp only [bound]
      rw [Set.indicator_of_mem hy, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (z - y)) (abs_nonneg _)
    · have hy_not : y ∉ ball (0 : E2) R₁ := hy
      rw [mem_ball_zero_iff, not_lt] at hy
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hd : ‖z - z₀‖ < 1 := mem_ball.mp hz
        have htri : ‖z₀ + (z - z₀)‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le z₀ (z - z₀)
        have heq : z₀ + (z - z₀) = z := by abel
        rw [heq] at htri; linarith
      have hzy : R < ‖z - y‖ := by
        have := norm_sub_norm_le y z
        rw [norm_sub_rev] at this
        linarith
      have hdf0 : fderiv ℝ g (z - y) = 0 := by
        have heq : g =ᶠ[𝓝 (z - y)] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzy] with w hw
          exact hzero w hw.le
        rw [heq.fderiv_eq]; simp
      dsimp only [bound]
      rw [hdf0, norm_zero, mul_zero, Set.indicator_of_notMem hy_not, mul_zero]
  · refine ae_of_all _ fun y z _ ↦ ?_
    have hsub : HasFDerivAt (fun w : E2 ↦ w - y) (ContinuousLinearMap.id ℝ E2) z :=
      (hasFDerivAt_id z).sub_const y
    have hcomp := (hg_cd.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z hsub
    exact hcomp.const_smul (Real.log ‖y‖)

lemma hasFDerivAt_logPotential {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (logPotential f)
      (-(2 * Real.pi)⁻¹ • ∫ y : EuclideanSpace ℝ (Fin 2),
        Real.log ‖y‖ • fderiv ℝ f (z₀ - y)) z₀ := by
  exact (hasFDerivAt_integral_log_norm_mul hf_cd hf_supp z₀).const_mul (-(2 * Real.pi)⁻¹)

lemma fderiv_logPotential_apply {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (logPotential f) z v = logPotential (fun w ↦ fderiv ℝ f w v) z := by
  rw [(hasFDerivAt_logPotential hf_cd hf_supp z).fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hint : Integrable (fun y : E2 ↦ Real.log ‖y‖ • fderiv ℝ f (z - y)) volume :=
    integrable_log_norm_mul_comp_sub (hf_cd.continuous_fderiv one_ne_zero)
      (hasCompactSupport_fderiv_of_hasCompactSupport hf_supp) z
  rw [ContinuousLinearMap.integral_apply hint v]
  simp [logPotential, smul_eq_mul]

lemma contDiff_two_logPotential {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cd : ContDiff ℝ 2 f)
    (hf_supp : HasCompactSupport f) :
    ContDiff ℝ 2 (logPotential f) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_logPotential (hf_cd.of_le one_le_two) hf_supp z).differentiableAt,
    by simp, ?_⟩
  have hdf_cd : ContDiff ℝ 1 (fderiv ℝ f) := hf_cd.fderiv_right (m := 1) le_rfl
  have hdf_supp : HasCompactSupport (fderiv ℝ f) :=
    hasCompactSupport_fderiv_of_hasCompactSupport hf_supp
  have heq : fderiv ℝ (logPotential f) =
      fun z ↦ -(2 * Real.pi)⁻¹ • ∫ y : E2, Real.log ‖y‖ • fderiv ℝ f (z - y) := by
    funext z
    exact (hasFDerivAt_logPotential (hf_cd.of_le one_le_two) hf_supp z).fderiv
  rw [heq]
  refine ContDiff.const_smul (-(2 * Real.pi)⁻¹) ?_
  change ContDiff ℝ ((0 : ℕ) + 1) _
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_integral_log_norm_mul hdf_cd hdf_supp z).differentiableAt,
    by simp, ?_⟩
  have heq2 : fderiv ℝ (fun z ↦ ∫ y : E2, Real.log ‖y‖ • fderiv ℝ f (z - y)) =
      fun z ↦ ∫ y : E2, Real.log ‖y‖ • fderiv ℝ (fderiv ℝ f) (z - y) := by
    funext z
    exact (hasFDerivAt_integral_log_norm_mul hdf_cd hdf_supp z).fderiv
  rw [heq2, Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
  intro z₀
  let G := fderiv ℝ (fderiv ℝ f)
  have hG_cont : Continuous G := hdf_cd.continuous_fderiv one_ne_zero
  have hG_supp : HasCompactSupport G := hasCompactSupport_fderiv_of_hasCompactSupport hdf_supp
  obtain ⟨R, _, hzero_norm⟩ := exists_closedBall_tsupport' (h := fun w ↦ ‖G w‖) hG_supp.norm
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_hasCompactSupport hG_cont hG_supp
  let R₁ := ‖z₀‖ + 1 + R + 1
  have hbound : Integrable (fun y : E2 ↦ M * (ball (0 : E2) R₁).indicator
      (fun w ↦ |Real.log ‖w‖|) y) volume :=
    ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_log_norm_ball R₁).abs).const_mul M
  refine continuousAt_of_dominated (bound := fun y ↦ M * (ball (0 : E2) R₁).indicator
      (fun w ↦ |Real.log ‖w‖|) y) ?_ ?_ hbound ?_
  · refine Eventually.of_forall fun z ↦ ?_
    have hm_log : Measurable (fun y : E2 ↦ Real.log ‖y‖) :=
      Real.measurable_log.comp continuous_norm.measurable
    exact (hm_log.smul (hG_cont.comp
      (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
  · refine eventually_nhds_iff.mpr ⟨ball z₀ 1, fun z hz ↦ ae_of_all _ fun y ↦ ?_,
        isOpen_ball, mem_ball_self one_pos⟩
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : y ∈ ball (0 : E2) R₁
    · rw [Set.indicator_of_mem hy, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM (z - y)) (abs_nonneg _)
    · have hy_not : y ∉ ball (0 : E2) R₁ := hy
      rw [mem_ball_zero_iff, not_lt] at hy
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hd : ‖z - z₀‖ < 1 := mem_ball.mp hz
        have htri : ‖z₀ + (z - z₀)‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le z₀ (z - z₀)
        have heq : z₀ + (z - z₀) = z := by abel
        rw [heq] at htri; linarith
      have hzy : R ≤ ‖z - y‖ := by
        have := norm_sub_norm_le y z
        rw [norm_sub_rev] at this
        linarith
      have hG0 : fderiv ℝ (fderiv ℝ f) (z - y) = 0 := norm_eq_zero.mp (hzero_norm (z - y) hzy)
      rw [hG0, norm_zero, mul_zero, Set.indicator_of_notMem hy_not, mul_zero]
  · refine ae_of_all _ fun y ↦ ?_
    change ContinuousAt (fun x : E2 ↦ Real.log ‖y‖ • G (x - y)) z₀
    exact (continuousAt_const : ContinuousAt (fun _ : E2 ↦ Real.log ‖y‖) z₀).smul
      (hG_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const))

private lemma laplacian_logPotential_eq_self {f : E2 → ℝ} (hf_cd : ContDiff ℝ 3 f)
    (hf_supp : HasCompactSupport f) (z : E2) :
    Δ (logPotential f) z = logPotential (Δ f) z := by
  have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by decide)
  have hu_cd : ContDiff ℝ 2 (logPotential f) := contDiff_two_logPotential hf2 hf_supp
  rw [laplacian_eq_fderiv_fderiv_wBasis hu_cd z]
  have hdir (v : E2) :
      fderiv ℝ (fun y ↦ fderiv ℝ (logPotential f) y v) z v =
        logPotential (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y v) w v) z := by
    have hv_cd : ContDiff ℝ 1 (fun w : E2 ↦ fderiv ℝ f w v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf2.fderiv_right (m := 1) le_rfl)
    have heq : (fun y ↦ fderiv ℝ (logPotential f) y v) =
        logPotential (fun w ↦ fderiv ℝ f w v) := by
      funext y
      exact fderiv_logPotential_apply (hf_cd.of_le (by decide)) hf_supp y v
    rw [heq, fderiv_logPotential_apply hv_cd (hasCompactSupport_fderiv_apply hf_supp v) z v]
  rw [hdir wBasisX, hdir wBasisY]
  have hx_supp : HasCompactSupport (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y wBasisX) w wBasisX) :=
    hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hf_supp wBasisX) wBasisX
  have hy_supp : HasCompactSupport (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y wBasisY) w wBasisY) :=
    hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hf_supp wBasisY) wBasisY
  have hx_cont : Continuous (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y wBasisX) w wBasisX) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
      (((ContinuousLinearMap.apply ℝ ℝ wBasisX).contDiff.comp
        (hf2.fderiv_right (m := 1) le_rfl)).continuous_fderiv one_ne_zero)
  have hy_cont : Continuous (fun w ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y wBasisY) w wBasisY) :=
    (ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (((ContinuousLinearMap.apply ℝ ℝ wBasisY).contDiff.comp
        (hf2.fderiv_right (m := 1) le_rfl)).continuous_fderiv one_ne_zero)
  have hix := integrable_log_norm_mul_comp_sub hx_cont hx_supp z
  have hiy := integrable_log_norm_mul_comp_sub hy_cont hy_supp z
  simp only [logPotential, smul_eq_mul] at hix hiy ⊢
  rw [← mul_add, ← integral_add hix hiy]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [laplacian_eq_fderiv_fderiv_wBasis hf2 (z - y), mul_add]

private lemma laplacian_regKernel (ε : ℝ) (hε : 0 < ε) (y : E2) :
    ContDiff ℝ 2 (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ε ^ 2)) ∧
    Δ (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ε ^ 2)) y =
      2 * ε ^ 2 / (‖y‖ ^ 2 + ε ^ 2) ^ 2 := by
  let L : E2 → ℝ := fun w ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ε ^ 2)
  have hnorm_cd : ContDiff ℝ ⊤ (fun w : E2 ↦ ‖w‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  have hpos : ∀ w : E2, ‖w‖ ^ 2 + ε ^ 2 ≠ 0 := fun w ↦ by positivity
  have hcd : ContDiff ℝ 2 L :=
    contDiff_const.mul (ContDiff.log (hnorm_cd.of_le (by decide)) hpos)
  refine ⟨hcd, ?_⟩
  have hsq_deriv (w : E2) :
      HasFDerivAt (fun x : E2 ↦ ‖x‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    have hinner : HasFDerivAt (fun x : E2 ↦ ‖x‖ ^ 2)
        (fderivInnerCLM ℝ (w, w) ∘SL
          ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2))) w := by
      simpa only [real_inner_self_eq_norm_sq, id_eq] using
        (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
    refine (hinner.add_const (ε ^ 2)).congr_fderiv ?_
    ext v
    simp [fderivInnerCLM_apply, smul_eq_mul, real_inner_comm]
    ring
  have hfd (w : E2) : fderiv ℝ L w = (‖w‖ ^ 2 + ε ^ 2)⁻¹ • innerSL ℝ w := by
    have h1 := hsq_deriv w
    have h2 : HasFDerivAt (fun x : E2 ↦ Real.log (‖x‖ ^ 2 + ε ^ 2))
        ((‖w‖ ^ 2 + ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w)) w := by
      refine ((Real.hasDerivAt_log (hpos w)).comp_hasFDerivAt w h1).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have h3 : HasFDerivAt L
        ((1 / 2 : ℝ) • ((‖w‖ ^ 2 + ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w))) w :=
      h2.const_mul (1 / 2 : ℝ)
    rw [h3.fderiv]
    ext v
    simp [smul_eq_mul]
    ring
  have hdir_fd (v : E2) (hv : ‖v‖ = 1) (w : E2) :
      fderiv ℝ (fun x ↦ fderiv ℝ L x v) w v =
        ((‖w‖ ^ 2 + ε ^ 2) - 2 * ⟪w, v⟫_ℝ ^ 2) / (‖w‖ ^ 2 + ε ^ 2) ^ 2 := by
    have heq : (fun x : E2 ↦ fderiv ℝ L x v) =
        fun x : E2 ↦ (innerSL ℝ v x) * (‖x‖ ^ 2 + ε ^ 2)⁻¹ := by
      funext x; rw [hfd x]; simp [smul_eq_mul, mul_comm, real_inner_comm]
    rw [heq]
    have hnum : HasFDerivAt (fun x : E2 ↦ innerSL ℝ v x) (innerSL ℝ v) w :=
      (innerSL ℝ v).hasFDerivAt
    have hden : HasFDerivAt (fun x : E2 ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹)
        (-((‖w‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w)) w :=
      (hasDerivAt_inv (hpos w)).comp_hasFDerivAt w (hsq_deriv w)
    have hprod := hnum.mul hden
    have hfp : (fun x : E2 ↦ innerSL ℝ v x * (‖x‖ ^ 2 + ε ^ 2)⁻¹) =
        (fun x : E2 ↦ innerSL ℝ v x) * fun x : E2 ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹ := rfl
    rw [hfp, hprod.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [hvv, ← real_inner_comm v w]
    have hne : ‖w‖ ^ 2 + ε ^ 2 ≠ 0 := hpos w
    field_simp [hne]
    ring
  rw [laplacian_eq_fderiv_fderiv_wBasis hcd y,
      hdir_fd wBasisX norm_wBasisX y, hdir_fd wBasisY norm_wBasisY y]
  have hsq : ⟪y, wBasisX⟫_ℝ ^ 2 + ⟪y, wBasisY⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
    have hx : ⟪y, wBasisX⟫_ℝ = y 0 := by simp [wBasisX_def, EuclideanSpace.inner_single_right]
    have hy : ⟪y, wBasisY⟫_ℝ = y 1 := by simp [wBasisY_def, EuclideanSpace.inner_single_right]
    rw [hx, hy, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [← add_div]
  congr 1
  linarith [hsq]

private lemma integral_comp_smul_e2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (h : E2 → F) :
    ∫ y : E2, h y = (c ^ 2) • ∫ η : E2, h (c • η) := by
  have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E2)) h c (hR := hc.le)
  rw [finrank_euclideanSpace_fin] at h1
  rw [h1, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_smul]

lemma laplacian_logPotential_eq_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_cd : ContDiff ℝ 3 f)
    (hf_supp : HasCompactSupport f) (z : EuclideanSpace ℝ (Fin 2)) :
    Δ (logPotential f) z = -f z := by
  rw [laplacian_logPotential_eq_self hf_cd hf_supp z]
  let g : E2 → ℝ := fun y ↦ f (z - y)
  have hg_cd3 : ContDiff ℝ 3 g := hf_cd.comp (contDiff_const.sub contDiff_id)
  have hg_cd2 : ContDiff ℝ 2 g := hg_cd3.of_le (by decide)
  have hg_supp : HasCompactSupport g := by
    obtain ⟨R, _, hzero⟩ := exists_closedBall_tsupport' hf_supp
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E2) (‖z‖ + R + 1)) fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    apply hy
    refine hzero (z - y) ?_
    have := norm_sub_norm_le y z
    rw [norm_sub_rev] at this
    linarith
  have hlap_g (y : E2) : Δ g y = Δ f (z - y) := by
    have heq_fd (w : E2) : fderiv ℝ g w = -fderiv ℝ f (z - w) := by
      have hs : HasFDerivAt (fun x : E2 ↦ z - x) (-ContinuousLinearMap.id ℝ E2) w := by
        simpa [sub_eq_add_neg] using (hasFDerivAt_id w).neg.const_add z
      exact ((hf_cd.differentiable (by decide) (z - w)).hasFDerivAt.comp w hs).fderiv.trans
        (by ext v; simp)
    have hdir (v : E2) (w : E2) :
        fderiv ℝ (fun x ↦ fderiv ℝ g x v) w v =
          fderiv ℝ (fun x ↦ fderiv ℝ f x v) (z - w) v := by
      have hsub : (fun x : E2 ↦ fderiv ℝ g x v) =
          -((fun y ↦ fderiv ℝ f y v) ∘ fun x : E2 ↦ z - x) := by
        funext x; simp [heq_fd x]
      have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by decide)
      have hv_diff : DifferentiableAt ℝ (fun x : E2 ↦ fderiv ℝ f x v) (z - w) :=
        ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
          (hf2.fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero (z - w)
      have hs : HasFDerivAt (fun x : E2 ↦ z - x) (-ContinuousLinearMap.id ℝ E2) w := by
        simpa [sub_eq_add_neg] using (hasFDerivAt_id w).neg.const_add z
      have hc := (hv_diff.hasFDerivAt.comp w hs).neg
      rw [hsub, hc.fderiv]
      simp
    rw [laplacian_eq_fderiv_fderiv_wBasis hg_cd2 y,
        laplacian_eq_fderiv_fderiv_wBasis (hf_cd.of_le (by decide)) (z - y),
        hdir wBasisX y, hdir wBasisY y]
  obtain ⟨R, hR, hzero_g⟩ := exists_closedBall_tsupport' hg_supp
  have hlap_g_cont : Continuous (Δ g) := continuous_laplacian_of_contDiff hg_cd2
  have hlap_g_supp : HasCompactSupport (Δ g) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    push Not at hgt
    apply hy
    have hloc : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
      exact hzero_g w (by linarith)
    have hloc_fd : ∀ v : E2, (fun w ↦ fderiv ℝ g w v) =ᶠ[𝓝 y] 0 := by
      intro v
      filter_upwards [hloc.eventually_nhds] with w hw
      have hw' : g =ᶠ[𝓝 w] 0 := hw
      simp [hw'.fderiv_eq]
    rw [laplacian_eq_fderiv_fderiv_wBasis hg_cd2 y,
        (hloc_fd wBasisX).fderiv_eq, (hloc_fd wBasisY).fderiv_eq]
    simp
  have hlap_zero : ∀ y, R + 1 < ‖y‖ → Δ g y = 0 := by
    intro y hy
    have hloc : g =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w hw
      exact hzero_g w (by linarith)
    have hloc_fd : ∀ v : E2, (fun w ↦ fderiv ℝ g w v) =ᶠ[𝓝 y] 0 := by
      intro v
      filter_upwards [hloc.eventually_nhds] with w hw
      have hw' : g =ᶠ[𝓝 w] 0 := hw
      simp [hw'.fderiv_eq]
    rw [laplacian_eq_fderiv_fderiv_wBasis hg_cd2 y,
        (hloc_fd wBasisX).fderiv_eq, (hloc_fd wBasisY).fderiv_eq]
    simp
  obtain ⟨Mlap, hMlap_nn, hMlap⟩ := exists_norm_bound_of_hasCompactSupport hlap_g_cont hlap_g_supp
  obtain ⟨Mg, hMg_nn, hMg⟩ := exists_norm_bound_of_hasCompactSupport hg_cd2.continuous hg_supp
  have hlog_eq : logPotential (Δ f) z = -(2 * Real.pi)⁻¹ * ∫ y : E2, Real.log ‖y‖ * Δ g y := by
    simp only [logPotential]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [hlap_g y]
  rw [hlog_eq]
  let I_eps (ε : ℝ) : ℝ := ∫ y : E2, ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2)) * Δ g y
  have hlim1 : Tendsto I_eps (𝓝[>] 0) (𝓝 (∫ y : E2, Real.log ‖y‖ * Δ g y)) := by
    let Clog := (1 / 2 : ℝ) * |Real.log ((R + 2) ^ 2 + 1)|
    let bound : E2 → ℝ := fun y ↦
      Mlap * (ball (0 : E2) (R + 2)).indicator (fun w ↦ |Real.log ‖w‖| + Clog) y
    have hbound_int : Integrable bound volume := by
      have h1 : Integrable ((ball (0 : E2) (R + 2)).indicator (fun w : E2 ↦ |Real.log ‖w‖|))
          volume :=
        (integrable_indicator_iff measurableSet_ball).2 (integrableOn_log_norm_ball (R + 2)).abs
      have h2 : Integrable ((ball (0 : E2) (R + 2)).indicator (fun _ : E2 ↦ Clog)) volume :=
        (integrable_indicator_iff measurableSet_ball).2
          (integrableOn_const (C := Clog) (hs := measure_ball_lt_top.ne))
      refine ((h1.add h2).congr (ae_of_all _ fun y ↦ ?_)).const_mul Mlap
      by_cases hy : y ∈ ball (0 : E2) (R + 2) <;> simp [hy]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
      have hcdL := (laplacian_regKernel ε hε 0).1
      exact (hcdL.continuous.mul hlap_g_cont).aestronglyMeasurable
    · refine Filter.Eventually.mono (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)) fun ε hε ↦ ?_
      rcases hε with ⟨hε_pos, hε_lt⟩
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E2))] with y hy0
      change ‖((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2)) * Δ g y‖ ≤ bound y
      by_cases hy : y ∈ ball (0 : E2) (R + 2)
      · rw [Real.norm_eq_abs, abs_mul]
        have hy_norm : ‖y‖ < R + 2 := mem_ball_zero_iff.mp hy
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hlo : Real.log ‖y‖ ≤ (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2) := by
          have h1 : Real.log (‖y‖ ^ 2) ≤ Real.log (‖y‖ ^ 2 + ε ^ 2) :=
            Real.log_le_log (sq_pos_of_pos hy_pos) (by linarith [sq_nonneg ε])
          rw [Real.log_pow, Nat.cast_ofNat] at h1
          linarith
        have hhi : (1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2) ≤
            (1 / 2 : ℝ) * Real.log ((R + 2) ^ 2 + 1) := by
          have h1 : Real.log (‖y‖ ^ 2 + ε ^ 2) ≤ Real.log ((R + 2) ^ 2 + 1) := by
            refine Real.log_le_log (by positivity) ?_
            have hysq : ‖y‖ ^ 2 ≤ (R + 2) ^ 2 := by nlinarith [norm_nonneg y]
            have hesq : ε ^ 2 ≤ 1 := by nlinarith
            linarith
          linarith
        have habs : |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2)| ≤ |Real.log ‖y‖| + Clog := by
          have hc : (1 / 2 : ℝ) * Real.log ((R + 2) ^ 2 + 1) ≤ Clog := by
            dsimp [Clog]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
          have hCnn : 0 ≤ Clog := by positivity
          rw [abs_le]
          constructor <;> linarith [neg_abs_le (Real.log ‖y‖), le_abs_self (Real.log ‖y‖)]
        have hdg : |Δ g y| ≤ Mlap := hMlap y
        have hbd : |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2)| * |Δ g y| ≤
            (|Real.log ‖y‖| + Clog) * Mlap :=
          mul_le_mul habs hdg (abs_nonneg _) (by positivity)
        simpa [bound, hy, mul_comm] using hbd
      · have hy_ge : R + 2 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
        have hzero : Δ g y = 0 := hlap_zero y (by linarith)
        simp [bound, hy, hzero]
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E2))] with y hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + ε ^ 2)) * Δ g y) 0 := by
        refine (ContinuousAt.mul continuousAt_const ?_).mul continuousAt_const
        exact Real.continuousAt_log (by positivity) |>.comp
          (continuousAt_const.add (continuousAt_id.pow 2))
      have hval : ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + (0 : ℝ) ^ 2)) * Δ g y =
          Real.log ‖y‖ * Δ g y := by
        simp [Real.log_pow]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto I_eps (𝓝[>] 0) (𝓝 ((2 * Real.pi) * f z)) := by
    have hI_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        I_eps ε = ∫ η : E2, (2 / (‖η‖ ^ 2 + 1) ^ 2) * g (ε • η) := by
      refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
      change 0 < ε at hε
      let Lε : E2 → ℝ := fun w ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ε ^ 2)
      have hLε := laplacian_regKernel ε hε
      have hcdLε : ContDiff ℝ 2 Lε := (hLε 0).1
      have hibp := (integral_mul_laplacian_eq_integral_laplacian_mul hg_cd2 hg_supp hcdLε).symm
      dsimp only [I_eps]
      have hcomm : (∫ y : E2, Lε y * Δ g y) = ∫ y : E2, Δ Lε y * g y := by
        calc (∫ y : E2, Lε y * Δ g y)
            = ∫ y : E2, Δ g y * Lε y := integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
          _ = ∫ y : E2, g y * Δ Lε y := hibp
          _ = ∫ y : E2, Δ Lε y * g y := integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
      rw [hcomm, integral_comp_smul_e2 hε, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [Lε]
      rw [(hLε (ε • η)).2, norm_smul, Real.norm_of_nonneg hε.le]
      have hne1 : ‖η‖ ^ 2 + 1 ≠ 0 := by positivity
      have hne2 : (ε * ‖η‖) ^ 2 + ε ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', hne1, hne2]
    have hlim_rhs : Tendsto
        (fun ε : ℝ ↦ ∫ η : E2, (2 / (‖η‖ ^ 2 + 1) ^ 2) * g (ε • η))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi) * f z)) := by
      have heq_lim : (2 * Real.pi) * f z =
          ∫ η : E2, (2 / (‖η‖ ^ 2 + 1) ^ 2) * g 0 := by
        have hg0 : g 0 = f z := by simp [g]
        rw [hg0, integral_mul_const, integral_cauchyKernel2D]
      rw [heq_lim]
      let bound2 : E2 → ℝ := fun η ↦ (2 / (‖η‖ ^ 2 + 1) ^ 2) * Mg
      have hbound2_int : Integrable bound2 volume := integrable_cauchyKernel2D.mul_const Mg
      refine tendsto_integral_filter_of_dominated_convergence bound2 ?_ ?_ hbound2_int ?_
      · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ?_
        have hcont : Continuous (fun η : E2 ↦ (2 / (‖η‖ ^ 2 + 1) ^ 2) * g (ε • η)) := by
          refine Continuous.mul (continuous_const.div ?_ fun η ↦ by positivity) ?_
          · exact ((continuous_norm.pow 2).add continuous_const).pow 2
          · have hsm : Continuous (fun η : E2 ↦ ε • η) :=
              (continuous_const : Continuous fun _ : E2 ↦ ε).smul continuous_id
            exact hg_cd2.continuous.comp hsm
        exact hcont.aestronglyMeasurable
      · refine eventually_nhdsWithin_of_forall fun ε _ ↦ ae_of_all _ fun η ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hMg (ε • η)) (by positivity)
      · refine ae_of_all _ fun η ↦ ?_
        have hsm : ContinuousAt (fun ε : ℝ ↦ ε • η) 0 := continuousAt_id.smul continuousAt_const
        have hcont : ContinuousAt (fun ε : ℝ ↦ (2 / (‖η‖ ^ 2 + 1) ^ 2) * g (ε • η)) 0 :=
          continuousAt_const.mul (hg_cd2.continuous.continuousAt.comp hsm)
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim_rhs.congr' (hI_eq.mono fun ε hε ↦ hε.symm)
  have heq : ∫ y : E2, Real.log ‖y‖ * Δ g y = (2 * Real.pi) * f z :=
    tendsto_nhds_unique hlim1 hlim2
  rw [heq]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

private lemma integrable_log_norm_sub_left_mul {g : E2 → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (z : E2) :
    Integrable (fun y : E2 ↦ Real.log ‖z - y‖ * g y) volume := by
  have hint := integrable_log_norm_mul_comp_sub hg_cont hg_supp z
  have h0 := (Measure.measurePreserving_sub_left volume z).integrable_comp_emb
    (Homeomorph.subLeft z).measurableEmbedding (g := fun y : E2 ↦ Real.log ‖y‖ * g (z - y))
  have hinv : (fun y : E2 ↦ Real.log ‖y‖ * g (z - y)) ∘ (fun t : E2 ↦ z - t) =
      fun y : E2 ↦ Real.log ‖z - y‖ * g y := by
    funext y; simp [sub_sub_cancel]
  rw [hinv] at h0
  exact h0.mpr (by simpa [smul_eq_mul] using hint)

private lemma integral_log_norm_mul_sub_eq {g : E2 → ℝ} (z : E2) :
    ∫ y : E2, Real.log ‖y‖ * g (z - y) = ∫ y : E2, Real.log ‖z - y‖ * g y := by
  have hs := MeasureTheory.integral_sub_left_eq_self
    (fun y : E2 ↦ Real.log ‖z - y‖ * g y) volume z
  simpa [sub_sub_cancel] using hs

lemma norm_logPotential_le_div {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_int : ∫ x : EuclideanSpace ℝ (Fin 2), f x = 0) :
    ∃ R₀ C₁ : ℝ, 0 < R₀ ∧ 0 ≤ C₁ ∧ ∀ z : EuclideanSpace ℝ (Fin 2),
      R₀ ≤ ‖z‖ → |logPotential f z| ≤ C₁ / ‖z‖ := by
  obtain ⟨R, hR_pos, hzero⟩ := exists_closedBall_tsupport' hf_supp
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_bound_of_hasCompactSupport hf_cont hf_supp
  let R₀ := 2 * R + 2
  let C₁ := (2 * Real.pi)⁻¹ * (volume.real (closedBall (0 : E2) R) * (2 * R * M))
  refine ⟨R₀, C₁, by positivity, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have h1 : Integrable (fun y : E2 ↦ Real.log ‖z - y‖ * f y) volume :=
    integrable_log_norm_sub_left_mul hf_cont hf_supp z
  have h2 : Integrable (fun y : E2 ↦ Real.log ‖z‖ * f y) volume :=
    (hf_cont.integrable_of_hasCompactSupport hf_supp).const_mul (Real.log ‖z‖)
  have hzero2 : ∫ y : E2, Real.log ‖z‖ * f y = 0 := by rw [integral_const_mul, hf_int, mul_zero]
  have hlog_eq : ∫ y : E2, Real.log ‖y‖ * f (z - y) =
      ∫ y : E2, (Real.log ‖z - y‖ - Real.log ‖z‖) * f y := by
    rw [integral_log_norm_mul_sub_eq]
    simp_rw [sub_mul]
    rw [integral_sub h1 h2, hzero2, sub_zero]
  have hint_sub : Integrable (fun y : E2 ↦ (Real.log ‖z - y‖ - Real.log ‖z‖) * f y) volume := by
    simp_rw [sub_mul]; exact h1.sub h2
  let B := closedBall (0 : E2) R
  have hbound_int : Integrable (B.indicator fun _ : E2 ↦ (2 * R / ‖z‖) * M) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hpt : ∀ y : E2, ‖(Real.log ‖z - y‖ - Real.log ‖z‖) * f y‖ ≤
      B.indicator (fun _ : E2 ↦ (2 * R / ‖z‖) * M) y := by
    intro y
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      have hy_le : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
      have hzy_ge : ‖z‖ / 2 ≤ ‖z - y‖ := by linarith [norm_sub_norm_le z y]
      have hzy_le : ‖z - y‖ ≤ ‖z‖ + R := (norm_sub_le z y).trans (by linarith)
      have hzy_pos : 0 < ‖z - y‖ := by linarith
      let x := ‖z - y‖ / ‖z‖
      have hx_pos : 0 < x := div_pos hzy_pos hz_pos
      have hx_hi : Real.log x ≤ 2 * R / ‖z‖ := by
        have h1' : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
        have h2' : x - 1 ≤ R / ‖z‖ := by
          rw [div_sub_one hz_pos.ne', div_le_div_iff_of_pos_right hz_pos]; linarith
        have h3' : R / ‖z‖ ≤ 2 * R / ‖z‖ := by gcongr; linarith
        linarith
      have hx_lo : -(2 * R / ‖z‖) ≤ Real.log x := by
        have h1' : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx_pos)
        rw [Real.log_inv] at h1'
        have h2' : x⁻¹ - 1 ≤ 2 * R / ‖z‖ := by
          rw [show x⁻¹ = ‖z‖ / ‖z - y‖ from inv_div ‖z - y‖ ‖z‖, div_sub_one hzy_pos.ne']
          calc (‖z‖ - ‖z - y‖) / ‖z - y‖
              ≤ R / ‖z - y‖ :=
                div_le_div_of_nonneg_right (by linarith [norm_sub_norm_le z y]) hzy_pos.le
            _ ≤ R / (‖z‖ / 2) := div_le_div_of_nonneg_left hR_pos.le (by positivity) hzy_ge
            _ = 2 * R / ‖z‖ := by ring
        linarith
      have hlog_abs : |Real.log ‖z - y‖ - Real.log ‖z‖| ≤ 2 * R / ‖z‖ := by
        rw [← Real.log_div hzy_pos.ne' hz_pos.ne']; exact abs_le.mpr ⟨hx_lo, hx_hi⟩
      exact mul_le_mul hlog_abs (hM y) (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hy,
        hzero y (le_of_not_ge (by simpa [B, mem_closedBall_zero_iff] using hy)), abs_zero, mul_zero]
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (integral_mono hint_sub.norm hbound_int hpt)
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hnorm_le
  rw [logPotential, hlog_eq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * |∫ y : E2, (Real.log ‖z - y‖ - Real.log ‖z‖) * f y|
      ≤ (2 * Real.pi)⁻¹ * (volume.real B * ((2 * R / ‖z‖) * M)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = C₁ / ‖z‖ := by dsimp only [C₁, B]; ring

lemma norm_fderiv_logPotential_le_div_sq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_supp : HasCompactSupport f)
    (hf_int : ∫ x : EuclideanSpace ℝ (Fin 2), f x = 0) :
    ∃ R₀ C₂ : ℝ, 0 < R₀ ∧ 0 ≤ C₂ ∧ ∀ z : EuclideanSpace ℝ (Fin 2),
      R₀ ≤ ‖z‖ → ‖fderiv ℝ (logPotential f) z‖ ≤ C₂ / ‖z‖ ^ 2 := by
  obtain ⟨R, hR_pos, hzero⟩ := exists_closedBall_tsupport' hf_supp
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_bound_of_hasCompactSupport hf_cd.continuous hf_supp
  let R₀ := 2 * R + 2
  let C₂' := (2 * Real.pi)⁻¹ * (volume.real (closedBall (0 : E2) R) * (16 * R * M))
  refine ⟨R₀, 2 * C₂', by positivity, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  let χ : ContDiffBump (0 : E2) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let g : E2 → ℝ := fun y ↦ χ y * ((1 / 2 : ℝ) * Real.log (‖z - y‖ ^ 2))
  have hg_cd : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hyz : y = z
    · subst hyz
      have hloc : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show R + 2 < ‖y‖ by linarith)] with w hw
        simp [g, χ.zero_of_le_dist (by simpa [dist_zero_right] using hw.le)]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hloc
    · have hne : ‖z - y‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz)))
      exact (χ.contDiffAt (n := 1)).mul (contDiffAt_const.mul
        (((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)).contDiffAt.log hne))
  have hgrad_g (y : E2) (hy : ‖y‖ ≤ R) (e : E2) :
      fderiv ℝ g y e = -(⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2) := by
    have heq : g =ᶠ[𝓝 y] fun w ↦ (1 / 2 : ℝ) * Real.log (‖z - w‖ ^ 2) := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball
        (mem_ball_zero_iff.mpr (by dsimp only [χ]; linarith))] with w hw
      simp [g, hw]
    rw [heq.fderiv_eq]
    have hsq_ne : ‖z - y‖ ^ 2 ≠ 0 := by
      have : 0 < ‖z - y‖ := by linarith [norm_sub_norm_le z y]
      exact pow_ne_zero 2 this.ne'
    have hinner : HasFDerivAt (fun x : E2 ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (z - y)) (z - y) := by
      have h0 : HasFDerivAt (fun x : E2 ↦ ‖x‖ ^ 2)
          (fderivInnerCLM ℝ (z - y, z - y) ∘SL
            ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2))) (z - y) := by
        simpa only [real_inner_self_eq_norm_sq, id_eq] using
          (hasFDerivAt_id (z - y)).inner ℝ (hasFDerivAt_id (z - y))
      refine h0.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm v (z - y)]
      ring
    have hsub : HasFDerivAt (fun w : E2 ↦ z - w) (-ContinuousLinearMap.id ℝ E2) y := by
      simpa [sub_eq_add_neg] using (hasFDerivAt_id y).neg.const_add z
    have hcomp : HasFDerivAt (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log (‖z - w‖ ^ 2))
        ((1 / 2 : ℝ) • ((‖z - y‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (z - y))) ∘SL
          (-ContinuousLinearMap.id ℝ E2)) y :=
      (((Real.hasDerivAt_log hsq_ne).comp_hasFDerivAt (z - y) hinner).comp y hsub).const_mul (1 / 2)
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, FunLike.coe_neg,
      ContinuousLinearMap.id_apply, Pi.smul_apply, Function.comp_apply, Pi.neg_apply,
      map_neg, innerSL_apply_apply, smul_eq_mul]
    ring
  have hdir_bound (e : E2) (he_norm : ‖e‖ = 1) (he_basis : e = wBasisX ∨ e = wBasisY) :
      |fderiv ℝ (logPotential f) z e| ≤ C₂' / ‖z‖ ^ 2 := by
    rw [fderiv_logPotential_apply hf_cd hf_supp z e, logPotential]
    have hdf_cont : Continuous (fun w : E2 ↦ fderiv ℝ f w e) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hf_cd.continuous_fderiv one_ne_zero)
    have hdf_supp : HasCompactSupport (fun w : E2 ↦ fderiv ℝ f w e) :=
      hasCompactSupport_fderiv_apply hf_supp e
    have hg_mul : (fun y : E2 ↦ Real.log ‖z - y‖ * fderiv ℝ f y e) =
        fun y : E2 ↦ fderiv ℝ f y e * g y := by
      funext y
      by_cases hy : ‖y‖ ≤ R
      · have h1 : g y = Real.log ‖z - y‖ := by
          dsimp only [g]
          rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by dsimp only [χ]; linarith)),
            one_mul, Real.log_pow, Nat.cast_ofNat]; ring
        rw [h1, mul_comm]
      · rw [fderiv_eq_zero_outside hzero (not_le.mp hy)]; simp
    have hv_int : Integrable (fun y : E2 ↦ f y * fderiv ℝ g y e) volume :=
      (hf_cd.continuous.mul ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hg_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport hf_supp.mul_right
    have hv_int' : Integrable (fun y : E2 ↦ fderiv ℝ f y e * g y) volume :=
      (hdf_cont.mul hg_cd.continuous).integrable_of_hasCompactSupport hdf_supp.mul_right
    have hibp := integral_mul_fderiv_dir_eq_neg hf_cd hg_cd hf_supp e hv_int hv_int' he_basis
    have hfg_pt : ∀ y : E2, f y * fderiv ℝ g y e = -((⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2) * f y) := by
      intro y
      by_cases hy : ‖y‖ ≤ R
      · rw [hgrad_g y hy e]; ring
      · rw [hzero y (le_of_not_ge hy)]; simp
    have hfg_int : Integrable (fun y : E2 ↦ (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2) * f y) volume := by
      refine hv_int.neg.congr (ae_of_all _ fun y ↦ ?_)
      simp [hfg_pt y]
    have hf_int' : Integrable (fun y : E2 ↦ (⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y) volume :=
      (hf_cd.continuous.integrable_of_hasCompactSupport hf_supp).const_mul _
    have hf_zero : ∫ y : E2, (⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y = 0 := by
      rw [integral_const_mul, hf_int, mul_zero]
    have hval_eq : ∫ y : E2, Real.log ‖y‖ * fderiv ℝ f (z - y) e =
        ∫ y : E2, (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y := by
      rw [integral_log_norm_mul_sub_eq (g := fun y ↦ fderiv ℝ f y e), hg_mul]
      have h1 : ∫ y : E2, f y * fderiv ℝ g y e =
          - ∫ y : E2, (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2) * f y := by
        rw [funext hfg_pt, integral_neg]
      have h2 : ∫ y : E2, (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y =
          ∫ y : E2, (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2) * f y := by
        simp_rw [sub_mul]; rw [integral_sub hfg_int hf_int', hf_zero, sub_zero]
      linarith
    rw [hval_eq]
    let B := closedBall (0 : E2) R
    have hdiff_int : Integrable
        (fun y : E2 ↦ (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y) volume := by
      simp_rw [sub_mul]; exact hfg_int.sub hf_int'
    have hbound_int : Integrable (B.indicator fun _ : E2 ↦ (16 * R / ‖z‖ ^ 2) * M) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    have hpt : ∀ y : E2, ‖(⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y‖ ≤
        B.indicator (fun _ : E2 ↦ (16 * R / ‖z‖ ^ 2) * M) y := by
      intro y
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        have hy_le : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
        have hzy_ge : ‖z‖ / 2 ≤ ‖z - y‖ := by linarith [norm_sub_norm_le z y]
        have hzy_pos : 0 < ‖z - y‖ := by linarith
        have h1 : |⟪y, e⟫_ℝ| ≤ R := calc
          |⟪y, e⟫_ℝ| ≤ ‖y‖ * ‖e‖ := abs_real_inner_le_norm y e
          _ ≤ R * 1 := mul_le_mul hy_le he_norm.le (norm_nonneg e) hR_pos.le
          _ = R := mul_one _
        have h2 : |⟪z, e⟫_ℝ| ≤ ‖z‖ := by
          simpa [he_norm] using abs_real_inner_le_norm z e
        have h3 : |‖z‖ ^ 2 - ‖z - y‖ ^ 2| ≤ 3 * R * ‖z‖ := by
          have hid : ‖z‖ ^ 2 - ‖z - y‖ ^ 2 = 2 * ⟪z, y⟫_ℝ - ‖y‖ ^ 2 := by
            rw [norm_sub_sq_real]; ring
          have hyz_le : ‖y‖ ≤ ‖z‖ := by linarith
          have hzy_in : |⟪z, y⟫_ℝ| ≤ R * ‖z‖ :=
            (abs_real_inner_le_norm z y).trans (by rw [mul_comm]; gcongr)
          have hy2 : ‖y‖ ^ 2 ≤ R * ‖z‖ := by nlinarith [norm_nonneg y]
          rw [hid]
          calc |2 * ⟪z, y⟫_ℝ - ‖y‖ ^ 2| ≤ |2 * ⟪z, y⟫_ℝ| + |‖y‖ ^ 2| := abs_sub _ _
            _ = 2 * |⟪z, y⟫_ℝ| + ‖y‖ ^ 2 := by rw [abs_mul, abs_of_pos two_pos, abs_sq]
            _ ≤ 3 * R * ‖z‖ := by linarith
        have hnum_eq : ⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2 =
            (-⟪y, e⟫_ℝ * ‖z‖ ^ 2 + ⟪z, e⟫_ℝ * (‖z‖ ^ 2 - ‖z - y‖ ^ 2)) /
              (‖z - y‖ ^ 2 * ‖z‖ ^ 2) := by
          rw [inner_sub_left]; field_simp [hzy_pos.ne', hz_pos.ne']; ring
        have hnum_bd : |-⟪y, e⟫_ℝ * ‖z‖ ^ 2 + ⟪z, e⟫_ℝ * (‖z‖ ^ 2 - ‖z - y‖ ^ 2)| ≤
            4 * R * ‖z‖ ^ 2 := by
          calc |-⟪y, e⟫_ℝ * ‖z‖ ^ 2 + ⟪z, e⟫_ℝ * (‖z‖ ^ 2 - ‖z - y‖ ^ 2)|
              ≤ |-⟪y, e⟫_ℝ * ‖z‖ ^ 2| + |⟪z, e⟫_ℝ * (‖z‖ ^ 2 - ‖z - y‖ ^ 2)| := abs_add_le _ _
            _ = |⟪y, e⟫_ℝ| * ‖z‖ ^ 2 + |⟪z, e⟫_ℝ| * |‖z‖ ^ 2 - ‖z - y‖ ^ 2| := by
                rw [abs_mul, abs_neg, abs_mul, abs_sq]
            _ ≤ R * ‖z‖ ^ 2 + ‖z‖ * (3 * R * ‖z‖) := by gcongr
            _ = 4 * R * ‖z‖ ^ 2 := by ring
        have hden_pos : 0 < ‖z - y‖ ^ 2 * ‖z‖ ^ 2 :=
          mul_pos (sq_pos_of_pos hzy_pos) (sq_pos_of_pos hz_pos)
        have hden_bd : (1 / 4 : ℝ) * ‖z‖ ^ 4 ≤ ‖z - y‖ ^ 2 * ‖z‖ ^ 2 := by
          have h4 : (‖z‖ / 2) ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg ‖z‖]
        have hker_bd : |⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2| ≤ 16 * R / ‖z‖ ^ 2 := by
          rw [hnum_eq, abs_div, abs_of_pos hden_pos]
          calc |-⟪y, e⟫_ℝ * ‖z‖ ^ 2 + ⟪z, e⟫_ℝ * (‖z‖ ^ 2 - ‖z - y‖ ^ 2)| /
                (‖z - y‖ ^ 2 * ‖z‖ ^ 2)
              ≤ (4 * R * ‖z‖ ^ 2) / ((1 / 4 : ℝ) * ‖z‖ ^ 4) :=
                div_le_div₀ (by positivity) hnum_bd (by positivity) hden_bd
            _ = 16 * R / ‖z‖ ^ 2 := by field_simp [hz_pos.ne']; ring
        exact mul_le_mul hker_bd (hM y) (abs_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hy,
          hzero y (le_of_not_ge (by simpa [B, mem_closedBall_zero_iff] using hy)),
          abs_zero, mul_zero]
    have hnorm_le := (norm_integral_le_integral_norm _).trans
      (integral_mono hdiff_int.norm hbound_int hpt)
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hnorm_le
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    calc (2 * Real.pi)⁻¹ *
          |∫ y : E2, (⟪z - y, e⟫_ℝ / ‖z - y‖ ^ 2 - ⟪z, e⟫_ℝ / ‖z‖ ^ 2) * f y|
        ≤ (2 * Real.pi)⁻¹ * (volume.real B * ((16 * R / ‖z‖ ^ 2) * M)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = C₂' / ‖z‖ ^ 2 := by dsimp only [C₂', B]; ring
  have hbx := hdir_bound wBasisX norm_wBasisX (Or.inl rfl)
  have hby := hdir_bound wBasisY norm_wBasisY (Or.inr rfl)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_dec : v = (v 0) • wBasisX + (v 1) • wBasisY := by
    ext i; fin_cases i <;> simp [wBasisX_def, wBasisY_def]
  have happly : fderiv ℝ (logPotential f) z v =
      v 0 * fderiv ℝ (logPotential f) z wBasisX +
        v 1 * fderiv ℝ (logPotential f) z wBasisY := by
    conv_lhs => rw [hv_dec]; simp [map_add, map_smul, smul_eq_mul]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  rw [Real.norm_eq_abs, happly]
  calc |v 0 * fderiv ℝ (logPotential f) z wBasisX +
        v 1 * fderiv ℝ (logPotential f) z wBasisY|
      ≤ |v 0| * |fderiv ℝ (logPotential f) z wBasisX| +
          |v 1| * |fderiv ℝ (logPotential f) z wBasisY| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ ‖v‖ * (C₂' / ‖z‖ ^ 2) + ‖v‖ * (C₂' / ‖z‖ ^ 2) :=
        add_le_add (mul_le_mul hv0 hbx (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hv1 hby (abs_nonneg _) (norm_nonneg _))
    _ = (2 * C₂') / ‖z‖ ^ 2 * ‖v‖ := by ring

lemma integral_norm_gradient_logPotential_sq_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cd : ContDiff ℝ 3 f) (hf_supp : HasCompactSupport f)
    (hf_int : ∫ x : EuclideanSpace ℝ (Fin 2), f x = 0) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖∇ (logPotential f) z‖ ^ 2) volume ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ logPotential f z * f z) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin 2), ‖∇ (logPotential f) z‖ ^ 2 =
        ∫ z : EuclideanSpace ℝ (Fin 2), logPotential f z * f z := by
  let u := logPotential f
  have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by decide)
  have hu_cd : ContDiff ℝ 2 u := contDiff_two_logPotential hf2 hf_supp
  have hu_cont : Continuous u := hu_cd.continuous
  have hgrad_cont : Continuous (fun z : E2 ↦ ‖∇ u z‖ ^ 2) := by
    refine ((continuous_norm.comp (hu_cd.continuous_fderiv two_ne_zero)).pow 2).congr fun z ↦ ?_
    simp [gradient]
  obtain ⟨R, hR_pos, hzero⟩ := exists_closedBall_tsupport' hf_supp
  obtain ⟨R₁, C₁, hR₁_pos, hC₁_nn, hdecay1⟩ :=
    norm_logPotential_le_div hf_cd.continuous hf_supp hf_int
  obtain ⟨R₂, C₂, hR₂_pos, hC₂_nn, hdecay2⟩ :=
    norm_fderiv_logPotential_le_div_sq (hf_cd.of_le (by decide)) hf_supp hf_int
  let R₀ := max R₁ R₂
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hR₁_pos (le_max_left _ _)
  have hint_grad : Integrable (fun z : E2 ↦ ‖∇ u z‖ ^ 2) volume := by
    have h_in : IntegrableOn (fun z : E2 ↦ ‖∇ u z‖ ^ 2) (closedBall (0 : E2) R₀) volume :=
      hgrad_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) R₀)
    have h_out : IntegrableOn (fun z : E2 ↦ ‖∇ u z‖ ^ 2) (closedBall (0 : E2) R₀)ᶜ volume := by
      have hdom : IntegrableOn (fun z : E2 ↦ C₂ ^ 2 * ‖z‖ ^ (-4 : ℝ))
          (closedBall (0 : E2) R₀)ᶜ volume :=
        (integrableOn_norm_rpow_neg_four_compl hR₀_pos).const_mul (C₂ ^ 2)
      refine hdom.mono' (hgrad_cont.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with z hz
      have hz_ge : R₀ ≤ ‖z‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hz)
      have hnorm : ‖∇ u z‖ ≤ C₂ / ‖z‖ ^ 2 := by
        simpa [gradient] using hdecay2 z ((le_max_right R₁ R₂).trans hz_ge)
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₀_pos hz_ge
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖∇ u z‖ ^ 2 ≤ (C₂ / ‖z‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have heq : (C₂ / ‖z‖ ^ 2) ^ 2 = C₂ ^ 2 * ‖z‖ ^ (-4 : ℝ) := by
        rw [div_pow, ← pow_mul, div_eq_mul_inv, Real.rpow_neg hz_pos.le,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith
    rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : E2) R₀)]
    exact h_in.union h_out
  have hint_uf : Integrable (fun z : E2 ↦ u z * f z) volume :=
    (hu_cont.mul hf_cd.continuous).integrable_of_hasCompactSupport hf_supp.mul_left
  refine ⟨hint_grad, hint_uf, ?_⟩
  let ψ : ContDiffBump (0 : E2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_supp_fd : HasCompactSupport (fderiv ℝ ψ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 3)
      fun w hw ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have hloc : (ψ : E2 → ℝ) =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      exact ψ.zero_of_le_dist (by simpa [dist_zero_right, ψ] using by linarith)
    exact hw (by rw [hloc.fderiv_eq]; simp)
  obtain ⟨Cψ, hCψ_nn, hCψ⟩ := exists_norm_bound_of_hasCompactSupport
    ((ψ.contDiff (n := 1)).continuous_fderiv one_ne_zero) hψ_supp_fd
  let Rmax := max R (max R₀ 1) + 2
  have hRmax_pos : 0 < Rmax := by positivity
  let χ (n : ℕ) (z : E2) : ℝ := ψ (((n : ℝ) + Rmax)⁻¹ • z)
  have hχ_cd (n : ℕ) : ContDiff ℝ 2 (χ n) :=
    (ψ.contDiff (n := 2)).comp (contDiff_id.const_smul ((n : ℝ) + Rmax)⁻¹)
  have hχ_supp (n : ℕ) : HasCompactSupport (χ n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E2) (2 * ((n : ℝ) + Rmax))) fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; apply hz
    refine ψ.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity)),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hgt.le
  have hχ_one (n : ℕ) (z : E2) (hz : ‖z‖ ≤ (n : ℝ) + Rmax) : χ n z = 1 := by
    refine ψ.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity)),
      inv_mul_eq_div, div_le_one (by positivity)]
    exact hz
  have hχ_fderiv (n : ℕ) (z : E2) :
      fderiv ℝ (χ n) z = ((n : ℝ) + Rmax)⁻¹ • fderiv ℝ ψ (((n : ℝ) + Rmax)⁻¹ • z) := by
    let m : ℝ := (n : ℝ) + Rmax
    have hs : HasFDerivAt (fun w : E2 ↦ m⁻¹ • w) (m⁻¹ • ContinuousLinearMap.id ℝ E2) z :=
      (hasFDerivAt_id z).const_smul m⁻¹
    have hc : HasFDerivAt (χ n) ((fderiv ℝ (ψ : E2 → ℝ) (m⁻¹ • z)).comp
        (m⁻¹ • ContinuousLinearMap.id ℝ E2)) z :=
      ((ψ.contDiff (n := 1)).differentiable one_ne_zero (m⁻¹ • z)).hasFDerivAt.comp z hs
    rw [hc.fderiv]
    ext v; dsimp [m]; simp
  have hstep (n : ℕ) :
      ∫ z : E2, χ n z * ‖∇ u z‖ ^ 2 =
        (∫ z : E2, u z * f z) - ∫ z : E2, u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ := by
    let φ : E2 → ℝ := fun z ↦ χ n z * u z
    have hibp := integral_inner_gradient_eq_neg_mul_laplacian ((hχ_cd n).mul hu_cd)
      ((hχ_supp n).mul_right) hu_cd
    have hrhs : - ∫ z : E2, φ z * Δ u z = ∫ z : E2, u z * f z := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [φ]
      rw [laplacian_logPotential_eq_neg hf_cd hf_supp z]
      by_cases hz : ‖z‖ ≤ R
      · rw [hχ_one n z (by linarith [le_max_left R (max R₀ 1)])]; ring
      · rw [hzero z (le_of_not_ge hz)]; ring
    have hlhs_pt : ∀ z : E2, ⟪∇ φ z, ∇ u z⟫_ℝ =
        χ n z * ‖∇ u z‖ ^ 2 + u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ := by
      intro z
      have hfd : fderiv ℝ φ z = χ n z • fderiv ℝ u z + u z • fderiv ℝ (χ n) z :=
        (((hχ_cd n).differentiable two_ne_zero z).hasFDerivAt.mul
          (hu_cd.differentiable two_ne_zero z).hasFDerivAt).fderiv
      have hgr : ∇ φ z = χ n z • ∇ u z + u z • ∇ (χ n) z := by
        change (toDual ℝ E2).symm (fderiv ℝ φ z) = _
        rw [hfd, map_add, map_smul, map_smul]; rfl
      rw [hgr, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp
    have h1 : Integrable (fun z : E2 ↦ χ n z * ‖∇ u z‖ ^ 2) volume := by
      refine hint_grad.mono' (((hχ_cd n).continuous.mul hgrad_cont).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ψ.nonneg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) ψ.le_one
    have h2 : Integrable (fun z : E2 ↦ u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ) volume := by
      have hsupp2 : HasCompactSupport (fun z : E2 ↦ u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E2) (2 * ((n : ℝ) + Rmax) + 1)) fun z hz ↦ ?_
        rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt; apply hz
        have hloc : χ n =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (show 2 * ((n : ℝ) + Rmax) < ‖z‖ by linarith)] with w hw
          refine ψ.zero_of_le_dist ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity)),
            inv_mul_eq_div, le_div_iff₀ (by positivity)]
          exact hw.le
        have hgr0 : ∇ (χ n) z = 0 := by
          change (toDual ℝ E2).symm (fderiv ℝ (χ n) z) = 0
          rw [hloc.fderiv_eq]; simp
        simp [hgr0]
      exact (hu_cont.mul (((toDual ℝ E2).symm.continuous.comp
        ((hχ_cd n).continuous_fderiv two_ne_zero)).inner ((toDual ℝ E2).symm.continuous.comp
          (hu_cd.continuous_fderiv two_ne_zero)))).integrable_of_hasCompactSupport hsupp2
    rw [funext hlhs_pt, integral_add h1 h2] at hibp
    dsimp only [φ, E2] at hrhs hibp
    linarith
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ∫ z : E2, χ n z * ‖∇ u z‖ ^ 2)
      atTop (𝓝 (∫ z : E2, ‖∇ u z‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖∇ u z‖ ^ 2)
      (fun n ↦ ((hχ_cd n).continuous.mul hgrad_cont).aestronglyMeasurable) hint_grad ?_ ?_
    · intro n; filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ψ.nonneg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) ψ.le_one
    · filter_upwards with z
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [hχ_one n z (by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]), one_mul]
  have hlim_err : Tendsto (fun n : ℕ ↦ ∫ z : E2, u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ) atTop (𝓝 0) := by
    have herr_bd (n : ℕ) : ‖∫ z : E2, u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ‖ ≤
        (16 * C₁ * Cψ * C₂) / ((n : ℝ) + Rmax) ^ 2 := by
      let m : ℝ := (n : ℝ) + Rmax
      have hm_pos : 0 < m := by positivity
      have hm_ge_R₀ : R₀ ≤ m := by
        dsimp only [m, Rmax]; linarith [le_max_right R (max R₀ 1), le_max_left R₀ 1]
      let B2 := closedBall (0 : E2) (2 * m)
      have hzero_out : ∀ z, z ∉ B2 → u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ = 0 := by
        intro z hz; rw [mem_closedBall_zero_iff, not_le] at hz
        have hloc : χ n =ᶠ[𝓝 z] fun _ ↦ 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
          refine ψ.zero_of_le_dist ?_
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le),
            inv_mul_eq_div, le_div_iff₀ hm_pos]; exact hw.le
        have hgr0 : ∇ (χ n) z = 0 := by
          change (toDual ℝ E2).symm (fderiv ℝ (χ n) z) = 0; rw [hloc.fderiv_eq]; simp
        simp [hgr0]
      have hzero_in : ∀ z, ‖z‖ < m → u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ = 0 := by
        intro z hz
        have hloc : χ n =ᶠ[𝓝 z] fun _ ↦ 1 := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
          exact hχ_one n w hw.le
        have hgr0 : ∇ (χ n) z = 0 := by
          change (toDual ℝ E2).symm (fderiv ℝ (χ n) z) = 0; rw [hloc.fderiv_eq]; simp
        simp [hgr0]
      have hpt : ∀ z : E2, ‖u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ‖ ≤
          B2.indicator (fun _ : E2 ↦ (C₁ * Cψ * C₂) / m ^ 4) z := by
        intro z
        by_cases hz : z ∈ B2
        · rw [Set.indicator_of_mem hz]
          by_cases hzm : ‖z‖ < m
          · rw [hzero_in z hzm, norm_zero]; positivity
          · push Not at hzm
            have hu_bd : |u z| ≤ C₁ / m :=
              (hdecay1 z ((le_max_left R₁ R₂).trans (hm_ge_R₀.trans hzm))).trans
                (div_le_div_of_nonneg_left hC₁_nn hm_pos hzm)
            have hgu_bd : ‖∇ u z‖ ≤ C₂ / m ^ 2 := by
              have h0 := hdecay2 z ((le_max_right R₁ R₂).trans (hm_ge_R₀.trans hzm))
              have h1 : C₂ / ‖z‖ ^ 2 ≤ C₂ / m ^ 2 :=
                div_le_div_of_nonneg_left hC₂_nn (sq_pos_of_pos hm_pos) (by nlinarith)
              simpa [gradient] using h0.trans h1
            have hgc_bd : ‖∇ (χ n) z‖ ≤ Cψ / m := by
              have h0 : ‖fderiv ℝ (χ n) z‖ ≤ Cψ / m := by
                rw [hχ_fderiv n z, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm_pos.le),
                  inv_mul_eq_div]
                exact div_le_div_of_nonneg_right (hCψ (m⁻¹ • z)) hm_pos.le
              simpa [gradient] using h0
            rw [Real.norm_eq_abs, abs_mul]
            calc |u z| * |⟪∇ (χ n) z, ∇ u z⟫_ℝ|
                ≤ |u z| * (‖∇ (χ n) z‖ * ‖∇ u z‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
              _ ≤ (C₁ / m) * ((Cψ / m) * (C₂ / m ^ 2)) :=
                  mul_le_mul hu_bd (mul_le_mul hgc_bd hgu_bd (norm_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = (C₁ * Cψ * C₂) / m ^ 4 := by field_simp [hm_pos.ne']
        · rw [Set.indicator_of_notMem hz, hzero_out z hz, norm_zero]
      have hint_err : Integrable (fun z : E2 ↦ u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ) volume := by
        refine (hu_cont.mul (((toDual ℝ E2).symm.continuous.comp
          ((hχ_cd n).continuous_fderiv two_ne_zero)).inner ((toDual ℝ E2).symm.continuous.comp
            (hu_cd.continuous_fderiv two_ne_zero)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (2 * m))
            fun z hz ↦ by by_contra hnot; exact hz (hzero_out z hnot))
      have hint_dom : Integrable (B2.indicator fun _ : E2 ↦ (C₁ * Cψ * C₂) / m ^ 4) volume :=
        (integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      have h1 := (norm_integral_le_integral_norm _).trans (integral_mono hint_err.norm hint_dom hpt)
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at h1
      have hvol : volume.real B2 ≤ 16 * m ^ 2 := by
        have h0 := volumeReal_closedBall_e2_le (2 * m) (by positivity); linarith
      calc ‖∫ z : E2, u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ‖
          ≤ volume.real B2 * ((C₁ * Cψ * C₂) / m ^ 4) := h1
        _ ≤ (16 * m ^ 2) * ((C₁ * Cψ * C₂) / m ^ 4) :=
            mul_le_mul_of_nonneg_right hvol (by positivity)
        _ = (16 * C₁ * Cψ * C₂) / m ^ 2 := by field_simp [hm_pos.ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) herr_bd ?_)
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + Rmax) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ z : E2, χ n z * ‖∇ u z‖ ^ 2)
      atTop (𝓝 (∫ z : E2, u z * f z)) := by
    rw [show (fun n : ℕ ↦ ∫ z : E2, χ n z * ‖∇ u z‖ ^ 2) =
        fun n : ℕ ↦ (∫ z : E2, u z * f z) - ∫ z : E2, u z * ⟪∇ (χ n) z, ∇ u z⟫_ℝ from funext hstep]
    simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ z : E2, u z * f z)).sub hlim_err
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end Papers.arxiv_2104_01513
