module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2101_00623.RadialCurvature
public import Papers.arxiv_2101_00623.RadialProfile

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Planar Bernstein Theorem for Radial Variational Integrals of Linear Growth

This module proves the scalar two-dimensional Bernstein theorem in Lean with standard axioms for
`arXiv:2101.00623v2`: every global `C²` stationary point `u : ℝ² → ℝ` of a strictly convex radial
energy density `F(Z) = g(‖Z‖)` of linear growth satisfying `g'_+(0) = 0`, `g''_+(t) > 0` for
`t > 0`, `a₁ t - a₂ ≤ g(t) ≤ a₃ t + a₄`, and `g''_+(t) ≤ a₅ (1 + t)^(-μ)` with `μ ≥ 3` is an
affine function on `ℝ²`, without any a priori growth or boundedness assumption on `u` or `∇ u`.

Building on `Papers.arxiv_2101_00623.RadialCurvature`, the proof proceeds unconditionally in
Lean with standard axioms through three stages:
- **Smooth level-truncation Caccioppoli bound**: testing the weak Euler–Lagrange equation against
  `η_R² Ψ_R(u)` to bound `∫_{B_R ∩ {|u| ≤ R}} (1 + ‖∇ u‖) ≤ C R²`.
- **Ambient graph radius and logarithmic dyadic cutoff**: controlling `‖∇ u‖² D²F(∇ u)(∇ ρ, ∇ ρ)`
  on `ρ = √(‖x‖² + u(x)² + 16)` via `μ ≥ 3` and decomposing `{2^m ≤ ρ ≤ 2^(2m)}` into `m` dyadic
  shells to force `radialCurvatureDensity g u ≡ 0`.
- **Hessian vanishing, constancy of `∇ u`, one-dimensional profile reduction, and witnesses**:
  deducing `fderiv ℝ (∇ u) = 0` on `{∇ u ≠ 0}`, global constancy of `∇ u` by connectedness,
  affinity of `u`, connection to unit-direction profile solutions, a joint non-vacuity witness on
  the minimal-surface integrand `g(t) = √(1 + t²)`, and a hypothesis-sharpness counterexample on
  the superlinear profile `g(t) = t² / 2`.

## Main declarations

* `Papers.arxiv_2101_00623.bernstein_radial_linear_growth`,
  `Papers.arxiv_2101_00623.IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution`,
  `Papers.arxiv_2101_00623.bernstein_exists_unit_profile_and_affine`
* `Papers.arxiv_2101_00623.exists_minimalSurface_bernstein_witness`,
  `Papers.arxiv_2101_00623.exists_superlinear_non_affine_euler_solution`

## Source correspondence

* Section 1, Theorem 1.2 and Remark 1.2(a, c, d): `bernstein_radial_linear_growth`,
  `IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution`,
  `exists_minimalSurface_bernstein_witness`, `exists_superlinear_non_affine_euler_solution`.
* Section 4, Proof of Theorem 1.2 (Caccioppoli level truncation, logarithmic cutoff, and 1D profile
  reduction): `bernstein_radial_linear_growth`, `bernstein_exists_unit_profile_and_affine`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00623

/-! ### Section 3: Smooth Level-Truncation Caccioppoli Bound -/

section LevelTruncationCaccioppoli

private lemma linear_lower_coercive_slope {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ≥ 0,
      t ≤ c₁ + c₂ * (derivWithin g (Set.Ici 0) t * t) := by
  let g₁ := derivWithin g (Set.Ici 0)
  have hg₁_1_pos : 0 < g₁ 1 := derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one
  refine ⟨1, zero_lt_one, (g₁ 1)⁻¹, inv_pos.2 hg₁_1_pos, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have hnn : 0 ≤ g₁ t := by
      rw [← hg0]; exact (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn self_mem_Ici ht ht
    have hmul_nn : 0 ≤ (g₁ 1)⁻¹ * (g₁ t * t) := by positivity
    linarith
  · push Not at ht1
    have hle : g₁ 1 ≤ g₁ t :=
      (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn zero_le_one ht ht1.le
    have h1 : g₁ 1 * t ≤ g₁ t * t := mul_le_mul_of_nonneg_right hle ht
    have h2 : t ≤ (g₁ 1)⁻¹ * (g₁ t * t) := by
      calc t = (g₁ 1)⁻¹ * (g₁ 1 * t) := by field_simp [hg₁_1_pos.ne']
        _ ≤ (g₁ 1)⁻¹ * (g₁ t * t) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hg₁_1_pos.le)
    linarith

private lemma exists_unit_bump_grad_bound :
    ∃ (η₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (Cη : ℝ),
      0 < Cη ∧ ContDiff ℝ 1 η₀ ∧ HasCompactSupport η₀ ∧
      (∀ x, 0 ≤ η₀ x ∧ η₀ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, η₀ x = 1) ∧
      (tsupport η₀ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
      (∀ x, ‖∇ η₀ x‖ ≤ Cη) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let b : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_c1 : ContDiff ℝ 1 (b : E → ℝ) := b.contDiff
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hb_c1.continuous_gradient one_ne_zero).continuousOn
  refine ⟨b, max M 1, by positivity, hb_c1, b.hasCompactSupport,
    fun x ↦ ⟨b.nonneg, b.le_one⟩, fun x hx ↦ b.one_of_mem_closedBall hx,
    by rw [b.tsupport_eq], fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) 2
  · exact (hM x hx).trans (le_max_left M 1)
  · have hx' : x ∉ tsupport (b : E → ℝ) := by rwa [b.tsupport_eq]
    rw [TauCeti.gradient_of_notMem_tsupport hx', norm_zero]; positivity

private lemma level_truncation_caccioppoli_bound {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) {a₃ a₄ : ℝ}
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hup : ∀ t ≥ 0, g t ≤ a₃ * t + a₄)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u) :
    ∃ Cgrad > 0, ∀ R : ℝ, 1 ≤ R →
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∩ {x | |u x| ≤ R},
        (1 + ‖∇ u x‖) ≤ Cgrad * R ^ 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  have hweak := (isScalarEulerSolution_iff_weakForm hF hu).1 hsol
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hcoerc⟩ := linear_lower_coercive_slope hg hg0 hg2_pos
  obtain ⟨η₀, Cη, hCη_pos, hη₀_c1, _, hη₀_01, hη₀_one, hη₀_tsupp, hη₀_grad⟩ :=
    exists_unit_bump_grad_bound
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have ha₃_pos : 0 < a₃ :=
    (derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one).trans_le
      (derivWithin_le_linear_slope hg hg2_pos hup 1 zero_le_one)
  let V₀ : ℝ := volume.real (Metric.closedBall (0 : E) 2)
  have hV₀_val : V₀ = 4 * Real.pi := by
    dsimp [V₀]
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_two, ENNReal.toReal_ofReal Real.pi_nonneg]
    ring
  have hV₀_pos : 0 < V₀ := by rw [hV₀_val]; exact mul_pos (by norm_num) Real.pi_pos
  let Cgrad : ℝ := (1 + c₁) * V₀ + 8 * c₂ * a₃ * Cη * V₀
  refine ⟨Cgrad, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  let ηR : E → ℝ := fun x ↦ η₀ (R⁻¹ • x)
  let ΨR : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, χ₀ (t / R)
  let φ : E → ℝ := fun x ↦ (ηR x) ^ 2 * ΨR (u x)
  have hηR_c1 : ContDiff ℝ 1 ηR := hη₀_c1.comp (contDiff_id.const_smul R⁻¹)
  have hηR_grad : ∀ x : E, ∇ ηR x = R⁻¹ • ∇ η₀ (R⁻¹ • x) := fun x ↦ by
    have hs : HasFDerivAt (fun y : E ↦ R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hd := (hη₀_c1.differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left]
    change fderiv ℝ (η₀ ∘ fun y : E ↦ R⁻¹ • y) x v = ⟪R⁻¹ • ∇ η₀ (R⁻¹ • x), v⟫
    rw [(hd.comp x hs).fderiv]; simp [inner_smul_left, inner_gradient_left]
  have hηR_tsupp : tsupport ηR ⊆ Metric.closedBall (0 : E) (2 * R) := by
    have hpre : Function.support ηR = (fun x : E ↦ R⁻¹ • x) ⁻¹' Function.support η₀ := rfl
    have hsub : Function.support ηR ⊆ Metric.closedBall (0 : E) (2 * R) := by
      intro x hx
      rw [hpre, mem_preimage] at hx
      have hx' := hη₀_tsupp (subset_tsupport _ hx)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
        inv_mul_le_iff₀ hR_pos] at hx'
      rw [mem_closedBall_zero_iff]; linarith
    exact closure_minimal hsub isClosed_closedBall
  have hηR_supp : HasCompactSupport ηR :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * R))
      (fun _ hx ↦ hηR_tsupp (subset_tsupport _ hx))
  have hχ_cont : Continuous (fun t : ℝ ↦ χ₀ (t / R)) :=
    χ₀.continuous.comp (continuous_id.div_const R)
  have hΨ_der : ∀ s : ℝ, HasDerivAt ΨR (χ₀ (s / R)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hχ_cont.intervalIntegrable 0 s)
      hχ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hχ_cont.continuousAt
  have hΨ_c1 : ContDiff ℝ 1 ΨR := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun s ↦ (hΨ_der s).differentiableAt, (funext fun s ↦ (hΨ_der s).deriv) ▸ hχ_cont⟩
  have hΨ_bound : ∀ s : ℝ, |ΨR s| ≤ 4 * R := fun s ↦ by
    have hχ_zero : ∀ t : ℝ, 2 * R ≤ |t| → χ₀ (t / R) = 0 := fun t ht ↦ by
      apply χ₀.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos]; exact ht
    let I : ℝ → ℝ := (Set.Icc (-(2 * R)) (2 * R)).indicator (fun _ ↦ (1 : ℝ))
    have hI_int : Integrable I volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hI_bound : ∀ t : ℝ, ‖χ₀ (t / R)‖ ≤ I t := fun t ↦ by
      rw [Real.norm_of_nonneg χ₀.nonneg]
      dsimp [I]
      by_cases ht : t ∈ Set.Icc (-(2 * R)) (2 * R)
      · rw [indicator_of_mem ht]; exact χ₀.le_one
      · rw [indicator_of_notMem ht]
        have hge : 2 * R ≤ |t| := by
          by_contra hlt; push Not at hlt; exact ht (abs_lt.1 hlt |>.imp le_of_lt le_of_lt)
        rw [hχ_zero t hge]
    have hI_int_val : ∫ t, I t = 4 * R := by
      dsimp [I]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by linarith)]
      ring
    have h1 : |ΨR s| ≤ ∫ t in Set.uIoc 0 s, ‖χ₀ (t / R)‖ := by
      dsimp [ΨR]
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := fun t : ℝ ↦ χ₀ (t / R)) (a := 0) (b := s) (μ := volume)
    have h2 : ∫ t in Set.uIoc 0 s, ‖χ₀ (t / R)‖ ≤ ∫ t, I t := by
      have hm : ∫ t in Set.uIoc 0 s, ‖χ₀ (t / R)‖ ≤ ∫ t in Set.uIoc 0 s, I t := by
        refine setIntegral_mono_on (hχ_cont.norm.integrableOn_uIoc) (hI_int.integrableOn)
          measurableSet_uIoc fun t _ ↦ hI_bound t
      exact hm.trans (setIntegral_le_integral hI_int
        (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    exact h1.trans (h2.trans_eq hI_int_val)
  have hφ_c1 : ContDiff ℝ 1 φ := (hηR_c1.pow 2).mul (hΨ_c1.comp (hu.of_le (by norm_num)))
  have hηR_sq_supp : HasCompactSupport (fun x : E ↦ (ηR x) ^ 2) := by
    have heq : (fun x : E ↦ (ηR x) ^ 2) = fun x ↦ ηR x * ηR x := funext fun x ↦ sq (ηR x)
    rw [heq]; exact hηR_supp.mul_right (f' := ηR)
  have hφ_supp : HasCompactSupport φ := hηR_sq_supp.mul_right
  have hφ_grad : ∀ x : E,
      ∇ φ x = (2 * ηR x * ΨR (u x)) • ∇ ηR x + ((ηR x) ^ 2 * χ₀ (u x / R)) • ∇ u x :=
    fun x ↦ by
      have hdη := hηR_c1.differentiable one_ne_zero x
      have hdΨu := (hΨ_der (u x)).differentiableAt.comp x (hu.differentiable (by norm_num) x)
      have hgrad_Ψu : ∇ (fun y : E ↦ ΨR (u y)) x = χ₀ (u x / R) • ∇ u x := by
        refine ext_inner_right ℝ fun v ↦ ?_
        rw [inner_gradient_left]
        have hf := (hΨ_der (u x)).comp_hasFDerivAt x (hu.differentiable (by norm_num) x).hasFDerivAt
        change fderiv ℝ (ΨR ∘ u) x v = _
        rw [hf.fderiv]; simp [inner_smul_left, inner_gradient_left]
      have hprod := gradient_mul_apply (hdη.fun_pow 2) hdΨu
      change ∇ φ x = ΨR (u x) • ∇ (fun y ↦ ηR y ^ 2) x + ηR x ^ 2 • ∇ (fun y ↦ ΨR (u y)) x at hprod
      rw [hprod, gradient_sq_apply hdη, hgrad_Ψu, smul_smul, smul_smul]
      congr 1; ring_nf
  have hw := hweak φ hφ_c1 hφ_supp
  simp_rw [hφ_grad, inner_add_right, inner_smul_right] at hw
  have hV_norm_bound : ∀ Z : E, ‖∇ F Z‖ ≤ a₃ := fun Z ↦ by
    rw [gradient_comp_norm hg hg0 Z, norm_smul, Real.norm_of_nonneg]
    · by_cases hZ : Z = 0
      · subst hZ; simp [ha₃_pos.le]
      · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
        rw [radialSlope_of_ne_zero g hZ_pos.ne', div_mul_cancel₀ _ hZ_pos.ne']
        exact derivWithin_le_linear_slope hg hg2_pos hup ‖Z‖ hZ_pos.le
    · by_cases hZ : Z = 0
      · subst hZ; simp [derivWithin_g2_zero_nonneg hg hg2_pos]
      · exact (radialSlope_pos_of_pos hg hg0 hg2_pos (norm_pos_iff.2 hZ)).le
  have hV_inner_eq : ∀ x : E,
      ⟪∇ F (∇ u x), ∇ u x⟫ = derivWithin g (Set.Ici 0) ‖∇ u x‖ * ‖∇ u x‖ := fun x ↦ by
    rw [gradient_comp_norm hg hg0 (∇ u x), inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq]
    by_cases hZ : ∇ u x = 0
    · simp [hZ]
    · have hZ_pos : 0 < ‖∇ u x‖ := norm_pos_iff.2 hZ
      rw [radialSlope_of_ne_zero g hZ_pos.ne']; field_simp [hZ_pos.ne']
  have hF_grad_cont : Continuous (fun x : E ↦ ∇ F (∇ u x)) :=
    (hF.continuous_gradient (by norm_num)).comp (hu.continuous_gradient (by norm_num))
  have hint1 : Integrable (fun x : E ↦ (2 * ηR x * ΨR (u x)) * ⟪∇ F (∇ u x), ∇ ηR x⟫) := by
    have hc := ((hηR_c1.continuous.const_mul 2).mul
      (hΨ_c1.continuous.comp hu.continuous)).mul
      (hF_grad_cont.inner (hηR_c1.continuous_gradient one_ne_zero))
    have hs : HasCompactSupport (fun x : E ↦ (2 * ηR x * ΨR (u x)) * ⟪∇ F (∇ u x), ∇ ηR x⟫) := by
      convert (hηR_supp.mul_right :
        HasCompactSupport fun x ↦ ηR x * (2 * ΨR (u x) * ⟪∇ F (∇ u x), ∇ ηR x⟫)) using 2 with x
      dsimp only [Pi.mul_apply]; ring
    exact hc.integrable_of_hasCompactSupport hs
  have hint2 : Integrable (fun x : E ↦ ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫) :=
    (((hηR_c1.continuous.pow 2).mul (hχ_cont.comp hu.continuous)).mul
      (hF_grad_cont.inner (hu.continuous_gradient (by norm_num)))).integrable_of_hasCompactSupport
      ((hηR_sq_supp.mul_right).mul_right)
  rw [integral_add hint1 hint2] at hw
  have hmain_int : ∫ x : E, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ =
      -∫ x : E, (2 * ηR x * ΨR (u x)) * ⟪∇ F (∇ u x), ∇ ηR x⟫ := by linarith
  have hbound_rhs : -∫ x : E, (2 * ηR x * ΨR (u x)) * ⟪∇ F (∇ u x), ∇ ηR x⟫ ≤
      8 * a₃ * Cη * V₀ * R ^ 2 := by
    have hpt : ∀ x : E, -(2 * ηR x * ΨR (u x) * ⟪∇ F (∇ u x), ∇ ηR x⟫) ≤
        (Metric.closedBall (0 : E) (2 * R)).indicator (fun _ ↦ 8 * a₃ * Cη) x := fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : E) (2 * R)
      · rw [indicator_of_mem hx]
        have hη_b : |ηR x| ≤ 1 := by
          rw [abs_of_nonneg (hη₀_01 (R⁻¹ • x)).1]; exact (hη₀_01 (R⁻¹ • x)).2
        have hgrad_η_b : ‖∇ ηR x‖ ≤ Cη / R := by
          rw [hηR_grad x, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hη₀_grad (R⁻¹ • x)) hR_pos.le
        have hcs : |⟪∇ F (∇ u x), ∇ ηR x⟫| ≤ a₃ * (Cη / R) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hV_norm_bound (∇ u x)) hgrad_η_b (norm_nonneg _) ha₃_pos.le)
        have hΨ_b := hΨ_bound (u x)
        have habs : |-(2 * ηR x * ΨR (u x) * ⟪∇ F (∇ u x), ∇ ηR x⟫)| ≤ 8 * a₃ * Cη := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
          calc 2 * |ηR x| * |ΨR (u x)| * |⟪∇ F (∇ u x), ∇ ηR x⟫|
              ≤ 2 * 1 * (4 * R) * (a₃ * (Cη / R)) := by gcongr
            _ = 8 * a₃ * Cη := by field_simp [hR_pos.ne']; norm_num
        exact (le_abs_self _).trans habs
      · rw [indicator_of_notMem hx]
        have h0 : ηR x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηR_tsupp h)
        simp [h0]
    have hind_int : Integrable
        ((Metric.closedBall (0 : E) (2 * R)).indicator (fun _ ↦ 8 * a₃ * Cη)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    rw [← integral_neg]
    refine (integral_mono hint1.neg hind_int hpt).trans_eq ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_nonneg, hV₀_val]
    ring
  let S : Set E := Metric.closedBall (0 : E) R ∩ {x | |u x| ≤ R}
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.inter (measurableSet_le hu.continuous.abs.measurable measurable_const)
  have hS_sub : S ⊆ Metric.closedBall (0 : E) (2 * R) :=
    inter_subset_left.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : E) R).inter_right (isClosed_le hu.continuous.abs continuous_const)
  have hS_vol : volume.real S ≤ V₀ * R ^ 2 := by
    refine (measureReal_mono hS_sub measure_closedBall_lt_top.ne).trans_eq ?_
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal Real.pi_nonneg, hV₀_val]
    ring
  have hint_lhs_on : IntegrableOn (fun x : E ↦ 1 + ‖∇ u x‖) S volume :=
    ((continuous_const.add
      (hu.continuous_gradient (by norm_num)).norm).continuousOn).integrableOn_compact
      hS_compact
  have hint_c2_on : IntegrableOn
      (fun x : E ↦ (1 + c₁) + c₂ * (((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫))
      S volume :=
    (integrableOn_const (hs := hS_compact.measure_lt_top.ne)).add
      ((hint2.integrableOn).const_mul c₂)
  have hpt_on : ∀ x ∈ S,
      1 + ‖∇ u x‖ ≤ (1 + c₁) + c₂ * (((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫) := by
    intro x ⟨hxB, hxU⟩
    have hη_one : ηR x = 1 := hη₀_one (R⁻¹ • x) <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le),
        inv_mul_le_one₀ hR_pos]
      exact mem_closedBall_zero_iff.1 hxB
    have hχ_one : χ₀ (u x / R) = 1 := χ₀.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos,
        div_le_one hR_pos]
      exact hxU
    have hgrad_le := hcoerc ‖∇ u x‖ (norm_nonneg _)
    rw [hη_one, one_pow, hχ_one, mul_one, one_mul, hV_inner_eq x]
    linarith
  have hmono_on := setIntegral_mono_on hint_lhs_on hint_c2_on hS_meas hpt_on
  have hsum_on :
      ∫ x in S, ((1 + c₁) + c₂ * (((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫)) =
        (1 + c₁) * volume.real S +
          c₂ * ∫ x in S, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ := by
    rw [integral_add (integrableOn_const (hs := hS_compact.measure_lt_top.ne))
        (hint2.integrableOn.const_mul c₂),
      setIntegral_const, smul_eq_mul, mul_comm (volume.real S), integral_const_mul]
  have hset_le_global :
      ∫ x in S, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ ≤
        ∫ x : E, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ := by
    refine setIntegral_le_integral hint2 (Eventually.of_forall fun x ↦ ?_)
    have hinner_nn : 0 ≤ ⟪∇ F (∇ u x), ∇ u x⟫ := by
      rw [hV_inner_eq x]
      have hg1_nn : 0 ≤ derivWithin g (Set.Ici 0) ‖∇ u x‖ := by
        have hmono : derivWithin g (Set.Ici 0) 0 ≤ derivWithin g (Set.Ici 0) ‖∇ u x‖ :=
          (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn self_mem_Ici
            (norm_nonneg _) (norm_nonneg _)
        simpa [hg0] using hmono
      exact mul_nonneg hg1_nn (norm_nonneg _)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) χ₀.nonneg) hinner_nn
  calc ∫ x in S, (1 + ‖∇ u x‖)
      ≤ (1 + c₁) * volume.real S +
          c₂ * ∫ x in S, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ :=
        hmono_on.trans_eq hsum_on
    _ ≤ (1 + c₁) * (V₀ * R ^ 2) +
          c₂ * ∫ x : E, ((ηR x) ^ 2 * χ₀ (u x / R)) * ⟪∇ F (∇ u x), ∇ u x⟫ := by gcongr
    _ ≤ (1 + c₁) * (V₀ * R ^ 2) + c₂ * (8 * a₃ * Cη * V₀ * R ^ 2) := by
        gcongr; exact hmain_int ▸ hbound_rhs
    _ = Cgrad * R ^ 2 := by dsimp [Cgrad]; ring

end LevelTruncationCaccioppoli

/-! ### Section 4: Ambient Graph Radius, Logarithmic Cutoff, and Curvature Vanishing -/

section LogarithmicCutoff

private lemma hessian_comp_norm_add_le {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (Z X Y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) Z (X + Y) (X + Y) ≤
      2 * fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) Z X X +
        2 * fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) Z Y Y := by
  let A := fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) Z
  have hnn : 0 ≤ A (X - Y) (X - Y) := hessian_comp_norm_nonneg hg hg0 hg2_pos Z (X - Y)
  have hsymm : A X Y = A Y X := hessian_comp_norm_symm hg hg0 Z X Y
  have hexp_sub : A (X - Y) (X - Y) = A X X - 2 * A X Y + A Y Y := by
    simp only [map_sub, sub_apply, hsymm]; ring
  have hexp_add : A (X + Y) (X + Y) = A X X + 2 * A X Y + A Y Y := by
    simp only [map_add, add_apply, hsymm]; ring
  linarith

private lemma deriv_bump_zero_of_mem_Ioc_zero_one {b : ContDiffBump (0 : ℝ)}
    (hb_in : b.rIn = 1) {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : deriv b s = 0 := by
  have hb_c1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hcont : Continuous (deriv (b : ℝ → ℝ)) := hb_c1.continuous_deriv le_rfl
  have hzero_on : Set.EqOn (deriv (b : ℝ → ℝ)) (fun _ ↦ 0) (Set.Ioo 0 1) := fun t ht ↦ by
    have hball : t ∈ Metric.ball (0 : ℝ) b.rIn := by
      rw [hb_in, mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    rw [(b.eventuallyEq_one_of_mem_ball hball).deriv_eq]; simp
  have hmem : s ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨hs.1.le, hs.2⟩
  exact hzero_on.closure hcont continuous_const hmem

private lemma deriv_bump_zero_of_two_le {b : ContDiffBump (0 : ℝ)}
    (hb_out : b.rOut = 2) {s : ℝ} (hs : 2 ≤ s) : deriv b s = 0 := by
  have hb_c1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  have hcont : Continuous (deriv (b : ℝ → ℝ)) := hb_c1.continuous_deriv le_rfl
  have hzero_on : Set.EqOn (deriv (b : ℝ → ℝ)) (fun _ ↦ 0) (Set.Ioi 2) := fun t ht ↦ by
    have ht_not : t ∉ tsupport (b : ℝ → ℝ) := by
      rw [b.tsupport_eq, hb_out, mem_closedBall_zero_iff, Real.norm_eq_abs]
      rw [mem_Ioi] at ht; linarith [le_abs_self t]
    rw [(notMem_tsupport_iff_eventuallyEq.1 ht_not).deriv_eq]; simp
  have hmem : s ∈ closure (Set.Ioi (2 : ℝ)) := by rw [closure_Ioi]; exact hs
  exact hzero_on.closure hcont continuous_const hmem

private lemma dyadic_shell_cover_of_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy1 : (2 : ℝ) ^ m ≤ y) (hy2 : y ≤ (2 : ℝ) ^ (2 * m)) :
    ∃ k ∈ Finset.Ico m (2 * m), (2 : ℝ) ^ k ≤ y ∧ y ≤ (2 : ℝ) ^ (k + 1) := by
  have hstep : ∀ d : ℕ, 1 ≤ d → (2 : ℝ) ^ m ≤ y → y ≤ (2 : ℝ) ^ (m + d) →
      ∃ k ∈ Finset.Ico m (m + d), (2 : ℝ) ^ k ≤ y ∧ y ≤ (2 : ℝ) ^ (k + 1) := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro _ hlo hhi
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact ⟨m, Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self m⟩, hlo, hhi⟩
      · by_cases hmid : y ≤ (2 : ℝ) ^ (m + d)
        · obtain ⟨k, hk, hk1, hk2⟩ := ih hd_pos hlo hmid
          exact ⟨k, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1,
            (Finset.mem_Ico.1 hk).2.trans (Nat.lt_succ_self _)⟩, hk1, hk2⟩
        · push Not at hmid
          exact ⟨m + d, Finset.mem_Ico.2 ⟨Nat.le_add_right m d, Nat.lt_succ_self _⟩,
            hmid.le, hhi⟩
  have h2m : m + m = 2 * m := by ring
  rw [← h2m] at hy2 ⊢
  exact hstep m hm hy1 hy2

private lemma setIntegral_biUnion_le_sum {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {f : E → ℝ} {ι : Type*}
    (t : Finset ι) (S : ι → Set E) (hs : ∀ i ∈ t, MeasurableSet (S i))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : ∀ i ∈ t, IntegrableOn f (S i) μ) :
    ∫ x in ⋃ i ∈ t, S i, f x ∂μ ≤ ∑ i ∈ t, ∫ x in S i, f x ∂μ := by
  classical
  have hS_union : MeasurableSet (⋃ i ∈ t, S i) := Finset.measurableSet_biUnion t hs
  have hint1 := (integrable_indicator_iff hS_union).2 (integrableOn_finset_iUnion.2 hf_int)
  have hint2 : ∀ i ∈ t, Integrable ((S i).indicator f) μ := fun i hi ↦
    (integrable_indicator_iff (hs i hi)).2 (hf_int i hi)
  rw [← integral_indicator hS_union]
  have hsum_eq : (∑ i ∈ t, ∫ x in S i, f x ∂μ) = ∑ i ∈ t, ∫ x, (S i).indicator f x ∂μ :=
    Finset.sum_congr rfl fun i hi ↦ (integral_indicator (hs i hi)).symm
  rw [hsum_eq, ← integral_finsetSum t hint2]
  refine integral_mono hint1 (integrable_finsetSum t hint2) fun x ↦ ?_
  by_cases hx : x ∈ ⋃ i ∈ t, S i
  · rw [indicator_of_mem hx]
    obtain ⟨i₀, hi₀, hx₀⟩ := mem_iUnion₂.1 hx
    calc f x = (S i₀).indicator f x := (indicator_of_mem hx₀ f).symm
      _ ≤ ∑ i ∈ t, (S i).indicator f x :=
          Finset.single_le_sum (fun i _ ↦ indicator_nonneg (fun y _ ↦ hf_nonneg y) x) hi₀
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun y _ ↦ hf_nonneg y) x

private lemma radialCurvatureDensity_eq_zero_of_grad_ne_zero {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) {a₃ a₄ a₅ μ : ℝ} (ha₅ : 0 < a₅)
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hup : ∀ t ≥ 0, g t ≤ a₃ * t + a₄)
    (hg2_le : ∀ t ≥ 0,
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ))
    (hμ : 3 ≤ μ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u) :
    ∀ x, ∇ u x ≠ 0 → radialCurvatureDensity g u x = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  obtain ⟨Cgrad, -, hCaccioppoli⟩ :=
    level_truncation_caccioppoli_bound hg hg0 hg2_pos hup hu hsol
  obtain ⟨Lam, hLam_pos, hHess_up⟩ :=
    exists_hessian_comp_norm_upper_bound hg hg0 hg2_pos hup hg2_le ha₅ (by linarith)
  let ρ : E → ℝ := fun x ↦ Real.sqrt (‖x‖ ^ 2 + (u x) ^ 2 + 16)
  have hρ_ge_four : ∀ x : E, 4 ≤ ρ x := fun x ↦ by
    dsimp [ρ]
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + (u x) ^ 2 + 16) := by
          apply Real.sqrt_le_sqrt
          have h1 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (u x) ^ 2 := sq_nonneg _
          linarith
  have hρ_pos : ∀ x : E, 0 < ρ x := fun x ↦ by linarith [hρ_ge_four x]
  have hρ_c1 : ContDiff ℝ 1 ρ := by
    have hrad_c1 : ContDiff ℝ 1 (fun x : E ↦ ‖x‖ ^ 2 + (u x) ^ 2 + 16) := by
      have heq : (fun x : E ↦ ‖x‖ ^ 2 + (u x) ^ 2 + 16) =
          fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 + (u x) ^ 2 + 16 := by
        ext x; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      have hp0 : ContDiff ℝ 1 (fun x : E ↦ x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).contDiff
      have hp1 : ContDiff ℝ 1 (fun x : E ↦ x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).contDiff
      exact (((hp0.pow 2).add (hp1.pow 2)).add ((hu.of_le (by norm_num)).pow 2)).add contDiff_const
    exact hrad_c1.sqrt fun x ↦ by positivity
  have hρ_grad : ∀ x : E, ∇ ρ x = (ρ x)⁻¹ • x + (u x / ρ x) • ∇ u x := fun x ↦ by
    have hpos_rad : 0 < ‖x‖ ^ 2 + (u x) ^ 2 + 16 := by positivity
    have hsq1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
      simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hsq2 : HasFDerivAt (fun y : E ↦ (u y) ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
      simpa [mul_comm (u x) 2] using (hu.differentiable (by norm_num) x).hasFDerivAt.pow 2
    have hsqrt : HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2 + (u y) ^ 2 + 16))
        ((1 / (2 * Real.sqrt (‖x‖ ^ 2 + (u x) ^ 2 + 16))) •
          ((2 : ℝ) • innerSL ℝ x + (2 * u x) • fderiv ℝ u x)) x :=
      ((hsq1.add hsq2).add_const 16).sqrt hpos_rad.ne'
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hsqrt.fderiv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, inner_add_left,
      inner_smul_left, conj_trivial, inner_gradient_left]
    change 1 / (2 * ρ x) * (2 * ⟪x, v⟫ + 2 * u x * fderiv ℝ u x v) =
      (ρ x)⁻¹ * ⟪x, v⟫ + u x / ρ x * fderiv ℝ u x v
    field_simp [(hρ_pos x).ne']
  have hρ_sub : ∀ R : ℝ, 1 ≤ R →
      {x : E | ρ x ≤ R} ⊆ Metric.closedBall (0 : E) R ∩ {x | |u x| ≤ R} := by
    intro R hR x hx
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hsq : ‖x‖ ^ 2 + (u x) ^ 2 + 16 ≤ R ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (u x)]) hR_pos.le).2
    · exact abs_le.2 (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖x‖]) hR_pos.le)
  have hρ_caccioppoli : ∀ R : ℝ, 1 ≤ R →
      ∫ x in {x : E | ρ x ≤ R}, (1 + ‖∇ u x‖) ≤ Cgrad * R ^ 2 := by
    intro R hR
    let S : Set E := Metric.closedBall (0 : E) R ∩ {x : E | |u x| ≤ R}
    have hS_compact : IsCompact S := (isCompact_closedBall (0 : E) R).inter_right
      (isClosed_le (continuous_abs.comp hu.continuous)
        (continuous_const : Continuous fun _ : E ↦ R))
    have hintS : IntegrableOn (fun x : E ↦ 1 + ‖∇ u x‖) S volume :=
      (continuous_const.add
        (hu.continuous_gradient (by norm_num)).norm).continuousOn.integrableOn_compact hS_compact
    exact (setIntegral_mono_set hintS (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ hρ_sub R hR hx)).trans (hCaccioppoli R hR)
  let Cρ : ℝ := 2 * Lam + 2 * a₅
  have hρ_quad_bound : ∀ x : E,
      ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ρ x) (∇ ρ x) ≤ Cρ * (1 + ‖∇ u x‖) := by
    intro x
    let Z := ∇ u x
    let X : E := (ρ x)⁻¹ • x
    let Y : E := (u x / ρ x) • Z
    have hX_norm : ‖X‖ ≤ 1 := by
      dsimp [X]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hρ_pos x).le),
        inv_mul_le_one₀ (hρ_pos x)]
      have hsq : ‖x‖ ^ 2 ≤ (ρ x) ^ 2 := by
        dsimp [ρ]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (u x)]
      exact (abs_le_of_sq_le_sq' hsq (hρ_pos x).le).2
    have hY_coeff : |u x / ρ x| ≤ 1 := by
      rw [abs_div, abs_of_pos (hρ_pos x), div_le_one (hρ_pos x)]
      have hsq : (u x) ^ 2 ≤ (ρ x) ^ 2 := by
        dsimp [ρ]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖x‖]
      exact abs_le.2 (abs_le_of_sq_le_sq' hsq (hρ_pos x).le)
    have hpiece1 : ‖Z‖ ^ 2 * fderiv ℝ (fderiv ℝ F) Z X X ≤ Lam * ‖Z‖ := by
      have h1 := hHess_up Z X
      have hXsq : ‖X‖ ^ 2 ≤ 1 := by
        rw [← one_pow 2]; exact pow_le_pow_left₀ (norm_nonneg _) hX_norm 2
      have h2 : Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖X‖ ^ 2 ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) := by
        calc Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖X‖ ^ 2
            ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * 1 := by gcongr
          _ = Lam * (1 + ‖Z‖) ^ (-1 : ℝ) := mul_one _
      have h3 : ‖Z‖ ^ 2 * (Lam * (1 + ‖Z‖) ^ (-1 : ℝ)) ≤ Lam * ‖Z‖ := by
        rw [Real.rpow_neg_one]
        have hden : 0 < 1 + ‖Z‖ := by positivity
        rw [show ‖Z‖ ^ 2 * (Lam * (1 + ‖Z‖)⁻¹) = Lam * (‖Z‖ * (‖Z‖ / (1 + ‖Z‖))) by ring]
        have hratio : ‖Z‖ / (1 + ‖Z‖) ≤ 1 := (div_le_one hden).2 (by linarith [norm_nonneg Z])
        have hmul := mul_le_mul_of_nonneg_left hratio (norm_nonneg Z)
        rw [mul_one] at hmul
        exact mul_le_mul_of_nonneg_left hmul hLam_pos.le
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)).trans h3
    have hpiece2 : ‖Z‖ ^ 2 * fderiv ℝ (fderiv ℝ F) Z Y Y ≤ a₅ * ‖Z‖ := by
      by_cases hZ : Z = 0
      · simp [hZ]
      · have hA_Z : fderiv ℝ (fderiv ℝ F) Z Z Z =
            derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ * ‖Z‖ ^ 2 := by
          rw [hessian_comp_norm_self_dir hg hg0 hZ Z, real_inner_self_eq_norm_sq]
        have hA_Y : fderiv ℝ (fderiv ℝ F) Z Y Y =
            (u x / ρ x) ^ 2 * fderiv ℝ (fderiv ℝ F) Z Z Z := by
          dsimp [Y]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
        have hA_Z_nn := hessian_comp_norm_nonneg hg hg0 hg2_pos Z Z
        have hY_le : fderiv ℝ (fderiv ℝ F) Z Y Y ≤ fderiv ℝ (fderiv ℝ F) Z Z Z := by
          rw [hA_Y]
          have hcsq : (u x / ρ x) ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hY_coeff 2; rwa [sq_abs, one_pow] at this
          nlinarith
        have hpow_le : (1 + ‖Z‖) ^ (-μ) ≤ (1 + ‖Z‖) ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg Z]) (by linarith)
        have hpow_eq : (1 + ‖Z‖) ^ (-3 : ℝ) = ((1 + ‖Z‖) ^ 3)⁻¹ := by
          rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have hg2_bound : derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ ≤
            a₅ * ((1 + ‖Z‖) ^ 3)⁻¹ :=
          (hg2_le ‖Z‖ (norm_nonneg _)).trans
            ((mul_le_mul_of_nonneg_left hpow_le ha₅.le).trans_eq (by rw [hpow_eq]))
        have hratio : ‖Z‖ ^ 4 * ((1 + ‖Z‖) ^ 3)⁻¹ ≤ ‖Z‖ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc ‖Z‖ ^ 4 = ‖Z‖ * ‖Z‖ ^ 3 := by ring
            _ ≤ ‖Z‖ * (1 + ‖Z‖) ^ 3 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 3) (norm_nonneg _)
        calc ‖Z‖ ^ 2 * fderiv ℝ (fderiv ℝ F) Z Y Y
            ≤ ‖Z‖ ^ 2 * fderiv ℝ (fderiv ℝ F) Z Z Z := mul_le_mul_of_nonneg_left hY_le (sq_nonneg _)
          _ = ‖Z‖ ^ 4 * derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ := by
              rw [hA_Z]; ring
          _ ≤ ‖Z‖ ^ 4 * (a₅ * ((1 + ‖Z‖) ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left hg2_bound (pow_nonneg (norm_nonneg _) 4)
          _ = a₅ * (‖Z‖ ^ 4 * ((1 + ‖Z‖) ^ 3)⁻¹) := by ring
          _ ≤ a₅ * ‖Z‖ := mul_le_mul_of_nonneg_left hratio ha₅.le
    have hadd := hessian_comp_norm_add_le hg hg0 hg2_pos Z X Y
    rw [hρ_grad x]
    have h1 := mul_le_mul_of_nonneg_left hadd (sq_nonneg ‖Z‖)
    have hZ_nn : 0 ≤ ‖Z‖ := norm_nonneg _
    nlinarith
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hβ₀_c1 : ContDiff ℝ 1 (β₀ : ℝ → ℝ) := β₀.contDiff
  obtain ⟨Cβ₀, hCβ₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    (hβ₀_c1.continuous_deriv le_rfl).continuousOn
  let Cβ : ℝ := max Cβ₀ 1
  have hCβ_pos : 0 < Cβ := by positivity
  have hβ_deriv_bound : ∀ s : ℝ, |deriv β₀ s| ≤ Cβ := fun s ↦ by
    by_cases hs : s ∈ Metric.closedBall (0 : ℝ) 2
    · exact (hCβ₀ s hs).trans (le_max_left Cβ₀ 1)
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs; push Not at hs
      have ht_not : s ∉ tsupport (β₀ : ℝ → ℝ) := by
        rw [β₀.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hs.not_ge
      rw [(notMem_tsupport_iff_eventuallyEq.1 ht_not).deriv_eq]; simp [hCβ_pos.le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Ctot : ℝ := 4 * Cgrad * Cρ * Cβ ^ 2 / (Real.log 2) ^ 2
  have hφm_supp_lemma : ∀ m : ℕ, 1 ≤ m →
      HasCompactSupport (fun x : E ↦ β₀ (Real.log (ρ x) / ((m : ℝ) * Real.log 2))) := by
    intro m hm
    have hLm_pos : 0 < (m : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.2 hm) hlog2_pos
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) ((2 : ℝ) ^ (2 * m))) fun x hx ↦ ?_
    have hs_mem : Real.log (ρ x) / ((m : ℝ) * Real.log 2) ∈ Function.support (β₀ : ℝ → ℝ) :=
      Function.mem_support.1 hx
    rw [β₀.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hs_mem
    have hlt_log : Real.log (ρ x) < 2 * ((m : ℝ) * Real.log 2) :=
      (div_lt_iff₀ hLm_pos).1 (abs_lt.1 hs_mem).2
    have hexp_eq : 2 * ((m : ℝ) * Real.log 2) = Real.log ((2 : ℝ) ^ (2 * m)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [hexp_eq, Real.log_lt_log_iff (hρ_pos x) (by positivity)] at hlt_log
    rw [mem_closedBall_zero_iff]
    have hnorm_le_ρ : ‖x‖ ≤ ρ x := by
      have hsq : ‖x‖ ^ 2 ≤ (ρ x) ^ 2 := by
        dsimp [ρ]; rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (u x)]
      exact (abs_le_of_sq_le_sq' hsq (hρ_pos x).le).2
    exact hnorm_le_ρ.trans hlt_log.le
  have hcutoff_bound : ∀ m : ℕ, 1 ≤ m →
      ∫ x : E, (β₀ (Real.log (ρ x) / ((m : ℝ) * Real.log 2))) ^ 2 *
          radialCurvatureDensity g u x ≤ Ctot / (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    let Lm : ℝ := (m : ℝ) * Real.log 2
    have hLm_pos : 0 < Lm := mul_pos hm_pos hlog2_pos
    let φm : E → ℝ := fun x ↦ β₀ (Real.log (ρ x) / Lm)
    have hlogρ_c1 : ContDiff ℝ 1 (fun x : E ↦ Real.log (ρ x)) :=
      hρ_c1.log fun x ↦ (hρ_pos x).ne'
    have hφm_c1 : ContDiff ℝ 1 φm := (hβ₀_c1.comp (hlogρ_c1.div_const Lm)).of_le le_rfl
    have hφm_supp : HasCompactSupport φm := hφm_supp_lemma m hm
    have hsz := weighted_sternberg_zumbrun_radial hg hg0 hg2_pos hu hsol hφm_c1 hφm_supp
    have hφm_grad : ∀ x : E,
        ∇ φm x = (deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) • ∇ ρ x := fun x ↦ by
      have hd_log := (hρ_c1.differentiable one_ne_zero x).hasFDerivAt.log (hρ_pos x).ne'
      have hd_div : HasFDerivAt (fun y : E ↦ Real.log (ρ y) / Lm)
          ((Lm * ρ x)⁻¹ • fderiv ℝ ρ x) x := by
        have h2 := hd_log.mul_const Lm⁻¹
        have h3 : (fun y : E ↦ Real.log (ρ y) / Lm) = fun y ↦ Real.log (ρ y) * Lm⁻¹ :=
          funext fun y ↦ div_eq_mul_inv _ _
        rw [h3]; convert h2 using 1; ext v; simp [smul_eq_mul]; ring
      have hd_β : HasDerivAt (β₀ : ℝ → ℝ) (deriv β₀ (Real.log (ρ x) / Lm))
          (Real.log (ρ x) / Lm) :=
        (hβ₀_c1.differentiable one_ne_zero _).hasDerivAt
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left]
      change fderiv ℝ ((β₀ : ℝ → ℝ) ∘ fun y : E ↦ Real.log (ρ y) / Lm) x v =
        ⟪(deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) • ∇ ρ x, v⟫
      rw [(hd_β.comp_hasFDerivAt x hd_div).fderiv]
      simp [inner_smul_left, inner_gradient_left]; ring
    let integrand : E → ℝ := fun x ↦
      ‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φm x) (∇ φm x)
    have hint_rhs : Integrable integrand volume := by
      have hA_cont : Continuous (fun x : E ↦ fderiv ℝ (fderiv ℝ F) (∇ u x)) :=
        ((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
          (hu.continuous_gradient (by norm_num))
      exact (((hu.continuous_gradient (by norm_num)).norm.pow 2).mul
        ((hA_cont.clm_apply (hφm_c1.continuous_gradient one_ne_zero)).clm_apply
          (hφm_c1.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
        (hφm_supp.gradient.mono fun x hx h0 ↦ hx (by dsimp [integrand]; rw [h0, map_zero]; simp))
    have hint_nn : ∀ x : E, 0 ≤ integrand x := fun x ↦
      mul_nonneg (sq_nonneg _) (hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) _)
    let Sk : ℕ → Set E := fun k ↦ {x : E | (2 : ℝ) ^ k ≤ ρ x ∧ ρ x ≤ (2 : ℝ) ^ (k + 1)}
    let U : Set E := ⋃ k ∈ Finset.Ico m (2 * m), Sk k
    have hSk_meas : ∀ k : ℕ, MeasurableSet (Sk k) := fun k ↦
      (measurableSet_le measurable_const hρ_c1.continuous.measurable).inter
        (measurableSet_le hρ_c1.continuous.measurable measurable_const)
    have houtside : ∀ x : E, x ∉ U → integrand x = 0 := fun x hx ↦ by
      have hnot : ¬ ((2 : ℝ) ^ m ≤ ρ x ∧ ρ x ≤ (2 : ℝ) ^ (2 * m)) := fun ⟨hlo, hhi⟩ ↦ by
        obtain ⟨k, hk, hk1, hk2⟩ := dyadic_shell_cover_of_pos hm hlo hhi
        exact hx (mem_iUnion₂.2 ⟨k, hk, hk1, hk2⟩)
      have hderiv0 : deriv β₀ (Real.log (ρ x) / Lm) = 0 := by
        rcases lt_or_ge (ρ x) ((2 : ℝ) ^ m) with hlt | hge
        · have hlog_pos : 0 < Real.log (ρ x) := Real.log_pos (by linarith [hρ_ge_four x])
          have hlog_le : Real.log (ρ x) / Lm ≤ 1 := by
            rw [div_le_one hLm_pos]
            have hpow := Real.log_lt_log (hρ_pos x) hlt
            rw [Real.log_pow] at hpow; exact hpow.le
          exact deriv_bump_zero_of_mem_Ioc_zero_one rfl ⟨div_pos hlog_pos hLm_pos, hlog_le⟩
        · have hgt : (2 : ℝ) ^ (2 * m) < ρ x := by
            by_contra hle; exact hnot ⟨hge, not_lt.1 hle⟩
          have hlog_ge : 2 ≤ Real.log (ρ x) / Lm := by
            rw [le_div_iff₀ hLm_pos]
            have hpow := Real.log_lt_log (by positivity) hgt
            rw [Real.log_pow] at hpow
            have heq : 2 * Lm = ((2 * m : ℕ) : ℝ) * Real.log 2 := by
              dsimp [Lm]; push_cast; ring
            linarith
          exact deriv_bump_zero_of_two_le rfl hlog_ge
      have hg0_x : ∇ φm x = 0 := by rw [hφm_grad x, hderiv0, zero_mul, zero_smul]
      simp [integrand, hg0_x]
    have hRHS_eq : ∫ x : E, integrand x = ∫ x in U, integrand x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    have hSk_bound : ∀ k ∈ Finset.Ico m (2 * m),
        ∫ x in Sk k, integrand x ≤ Ctot / (m : ℝ) ^ 2 := fun k _ ↦ by
      have hk_pow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hconst_nn : 0 ≤ Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) * Cρ := by positivity
      have hSk_sub : Sk k ⊆ {x : E | ρ x ≤ (2 : ℝ) ^ (k + 1)} := fun x hx ↦ hx.2
      have hSk_compact : IsCompact {x : E | ρ x ≤ (2 : ℝ) ^ (k + 1)} :=
        (isCompact_closedBall (0 : E) ((2 : ℝ) ^ (k + 1))).of_isClosed_subset
          (isClosed_le hρ_c1.continuous continuous_const)
          (fun _ hx ↦ (hρ_sub ((2 : ℝ) ^ (k + 1)) (one_le_pow₀ (by norm_num)) hx).1)
      have hdom_ball : IntegrableOn (fun x : E ↦ 1 + ‖∇ u x‖)
          {x : E | ρ x ≤ (2 : ℝ) ^ (k + 1)} volume :=
        (continuous_const.add
          (hu.continuous_gradient (by norm_num)).norm).continuousOn.integrableOn_compact
          hSk_compact
      have hint_Sk_dom := (hdom_ball.mono_set hSk_sub).const_mul
        (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) * Cρ)
      have hpt_Sk : ∀ x ∈ Sk k,
          integrand x ≤ (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) * Cρ) * (1 + ‖∇ u x‖) := by
        intro x hx
        have hderiv_sq : (deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) ^ 2 ≤
            Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) := by
          have h1 : |deriv β₀ (Real.log (ρ x) / Lm)| ^ 2 ≤ Cβ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hβ_deriv_bound _) 2
          rw [sq_abs] at h1
          have h3 : ((Lm * ρ x)⁻¹) ^ 2 ≤ (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2)⁻¹ := by
            have hinv_sq : ((ρ x) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k) ^ 2)⁻¹ :=
              inv_anti₀ (sq_pos_of_pos hk_pow_pos) (pow_le_pow_left₀ hk_pow_pos.le hx.1 2)
            rw [mul_inv, mul_pow, inv_pow, inv_pow, mul_inv]
            exact mul_le_mul_of_nonneg_left hinv_sq (inv_nonneg.2 (sq_nonneg Lm))
          calc (deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) ^ 2
              = (deriv β₀ (Real.log (ρ x) / Lm)) ^ 2 * ((Lm * ρ x)⁻¹) ^ 2 := by ring
            _ ≤ Cβ ^ 2 * (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2)⁻¹ :=
                mul_le_mul h1 h3 (by positivity) (by positivity)
            _ = Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) := (div_eq_mul_inv _ _).symm
        have hquad_x : integrand x =
            (deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) ^ 2 *
              (‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ρ x) (∇ ρ x)) := by
          dsimp [integrand]; rw [hφm_grad x]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
        have hA_ρ_nn := mul_nonneg (sq_nonneg ‖∇ u x‖)
          (hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) (∇ ρ x))
        rw [hquad_x]
        calc (deriv β₀ (Real.log (ρ x) / Lm) * (Lm * ρ x)⁻¹) ^ 2 *
              (‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ρ x) (∇ ρ x))
            ≤ (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2)) *
                (‖∇ u x‖ ^ 2 * fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ ρ x) (∇ ρ x)) :=
              mul_le_mul_of_nonneg_right hderiv_sq hA_ρ_nn
          _ ≤ (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2)) * (Cρ * (1 + ‖∇ u x‖)) :=
              mul_le_mul_of_nonneg_left (hρ_quad_bound x) (by positivity)
          _ = (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) * Cρ) * (1 + ‖∇ u x‖) := by ring
      have hm1 := setIntegral_mono_on hint_rhs.integrableOn hint_Sk_dom (hSk_meas k) hpt_Sk
      rw [integral_const_mul] at hm1
      have hm2 : ∫ x in Sk k, (1 + ‖∇ u x‖) ≤ Cgrad * ((2 : ℝ) ^ (k + 1)) ^ 2 :=
        (setIntegral_mono_set hdom_ball (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall fun _ hx ↦ hSk_sub hx)).trans
          (hρ_caccioppoli ((2 : ℝ) ^ (k + 1)) (one_le_pow₀ (by norm_num)))
      have hm3 := mul_le_mul_of_nonneg_left hm2 hconst_nn
      have hcalc : (Cβ ^ 2 / (Lm ^ 2 * ((2 : ℝ) ^ k) ^ 2) * Cρ) *
            (Cgrad * ((2 : ℝ) ^ (k + 1)) ^ 2) = Ctot / (m : ℝ) ^ 2 := by
        rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
        dsimp [Ctot, Lm]; field_simp [hk_pow_pos.ne', hm_pos.ne', hlog2_pos.ne']; ring
      exact (hm1.trans hm3).trans_eq hcalc
    have hsum_shells := setIntegral_biUnion_le_sum (Finset.Ico m (2 * m)) Sk
      (fun k _ ↦ hSk_meas k) hint_nn (fun k _ ↦ hint_rhs.integrableOn)
    have hsum_bound : ∑ k ∈ Finset.Ico m (2 * m), ∫ x in Sk k, integrand x ≤ Ctot / (m : ℝ) := by
      calc ∑ k ∈ Finset.Ico m (2 * m), ∫ x in Sk k, integrand x
          ≤ ∑ _k ∈ Finset.Ico m (2 * m), Ctot / (m : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ hSk_bound k hk
        _ = ((Finset.Ico m (2 * m)).card : ℝ) * (Ctot / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (m : ℝ) * (Ctot / (m : ℝ) ^ 2) := by
            rw [Nat.card_Ico, show 2 * m - m = m by omega]
        _ = Ctot / (m : ℝ) := by field_simp [hm_pos.ne']
    exact hsz.trans (hRHS_eq.trans_le (hsum_shells.trans hsum_bound))
  have hball_zero : ∀ R₀ : ℝ, 0 < R₀ →
      ∫ x in Metric.ball (0 : E) R₀, radialCurvatureDensity g u x = 0 := by
    intro R₀ hR₀
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) R₀).exists_bound_of_continuousOn
      hρ_c1.continuous.continuousOn
    have hball_le : ∀ m : ℕ, 1 ≤ m → M₀ ≤ (2 : ℝ) ^ m →
        ∫ x in Metric.ball (0 : E) R₀, radialCurvatureDensity g u x ≤ Ctot / (m : ℝ) := by
      intro m hm hM₀_le
      let Lm : ℝ := (m : ℝ) * Real.log 2
      have hLm_pos : 0 < Lm := mul_pos (Nat.cast_pos.2 hm) hlog2_pos
      have hint_phi : Integrable (fun x : E ↦
          (β₀ (Real.log (ρ x) / Lm)) ^ 2 * radialCurvatureDensity g u x) volume := by
        have hφm_c1 : ContDiff ℝ 1 (fun x : E ↦ β₀ (Real.log (ρ x) / Lm)) :=
          (hβ₀_c1.comp ((hρ_c1.log fun x ↦ (hρ_pos x).ne').div_const Lm)).of_le le_rfl
        have hdom : Integrable (fun x : E ↦
            (β₀ (Real.log (ρ x) / Lm)) ^ 2 *
              ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (∇ u x)
                (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))
                (fderiv ℝ (∇ u) x (EuclideanSpace.single α 1))) volume :=
          ((hφm_c1.continuous.pow 2).mul
            (continuous_sum_hessian_basis hg hg0 hu)).integrable_of_hasCompactSupport
            ((hφm_supp_lemma m hm).mono fun x hx h0 ↦
              hx (by dsimp only [Pi.mul_apply, Pi.pow_apply] at h0 ⊢; rw [h0]; simp))
        refine hdom.mono' ((hφm_c1.continuous.pow 2).aestronglyMeasurable.mul
          (aestronglyMeasurable_radialCurvatureDensity hg hg0 hu)) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (radialCurvatureDensity_nonneg hg hg0 hg2_pos u x))]
        exact mul_le_mul_of_nonneg_left
          (radialCurvatureDensity_le_sum_hessian_basis hg hg0 hg2_pos u x) (sq_nonneg _)
      have hint_ball : IntegrableOn (radialCurvatureDensity g u) (Metric.ball (0 : E) R₀) volume :=
        (integrableOn_radialCurvatureDensity_of_isCompact hg hg0 hg2_pos hu
          (isCompact_closedBall (0 : E) R₀)).mono_set ball_subset_closedBall
      have hpt_ball : ∀ x ∈ Metric.ball (0 : E) R₀,
          radialCurvatureDensity g u x ≤
            (β₀ (Real.log (ρ x) / Lm)) ^ 2 * radialCurvatureDensity g u x := by
        intro x hx
        have hρ_le : ρ x ≤ (2 : ℝ) ^ m := by
          have hb := hM₀ x (ball_subset_closedBall hx)
          rw [Real.norm_of_nonneg (hρ_pos x).le] at hb; exact hb.trans hM₀_le
        have hβ_one : β₀ (Real.log (ρ x) / Lm) = 1 := by
          apply β₀.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.log_pos (by linarith [hρ_ge_four x])), abs_of_pos hLm_pos,
            div_le_one hLm_pos]
          have h1 := Real.log_le_log (hρ_pos x) hρ_le
          rwa [Real.log_pow] at h1
        rw [hβ_one, one_pow, one_mul]
      have h1 := setIntegral_mono_on hint_ball hint_phi.integrableOn measurableSet_ball hpt_ball
      have h2 := setIntegral_le_integral (s := Metric.ball (0 : E) R₀) hint_phi
        (Eventually.of_forall fun x ↦
          mul_nonneg (sq_nonneg _) (radialCurvatureDensity_nonneg hg hg0 hg2_pos u x))
      exact (h1.trans h2).trans (hcutoff_bound m hm)
    have hnn_int : 0 ≤ ∫ x in Metric.ball (0 : E) R₀, radialCurvatureDensity g u x :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦
        radialCurvatureDensity_nonneg hg hg0 hg2_pos u x
    have hle_zero : ∫ x in Metric.ball (0 : E) R₀, radialCurvatureDensity g u x ≤ 0 := by
      have htend_pow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      have hev_le : ∀ᶠ m : ℕ in atTop,
          ∫ x in Metric.ball (0 : E) R₀, radialCurvatureDensity g u x ≤ Ctot / (m : ℝ) :=
        ((eventually_ge_atTop 1).and (htend_pow.eventually_ge_atTop M₀)).mono
          fun m ⟨hm1, hm2⟩ ↦ hball_le m hm1 hm2
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat Ctot) hev_le
    linarith
  intro x hx_ne
  by_contra hne0
  have hpos : 0 < radialCurvatureDensity g u x :=
    lt_of_le_of_ne (radialCurvatureDensity_nonneg hg hg0 hg2_pos u x) (Ne.symm hne0)
  let R₀ : ℝ := ‖x‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hx_in : x ∈ Metric.ball (0 : E) R₀ ∩ {y : E | ∇ u y ≠ 0} :=
    ⟨by rw [mem_ball_zero_iff]; dsimp [R₀]; linarith, hx_ne⟩
  have hopen_nz : IsOpen {y : E | ∇ u y ≠ 0} :=
    isOpen_ne_fun (hu.continuous_gradient (by norm_num)) continuous_const
  have hcont_at : ContinuousAt (radialCurvatureDensity g u) x :=
    (continuousOn_radialCurvatureDensity_grad_ne_zero hg hg0 hu x hx_ne).continuousAt
      (hopen_nz.mem_nhds hx_ne)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (hcont_at.preimage_mem_nhds (Ioi_mem_nhds (by linarith : radialCurvatureDensity g u x / 2 < _)))
    ((isOpen_ball.inter hopen_nz).mem_nhds hx_in))
  have hball_int : IntegrableOn (radialCurvatureDensity g u) (Metric.ball (0 : E) R₀) volume :=
    (integrableOn_radialCurvatureDensity_of_isCompact hg hg0 hg2_pos hu
      (isCompact_closedBall (0 : E) R₀)).mono_set ball_subset_closedBall
  have hr_sub_ball : Metric.ball x r ⊆ Metric.ball (0 : E) R₀ := fun y hy ↦ (hr_sub hy).2.1
  have hlower := setIntegral_mono_set hball_int
    (Eventually.of_forall fun y ↦ radialCurvatureDensity_nonneg hg hg0 hg2_pos u y)
    (Eventually.of_forall hr_sub_ball)
  have hconst_le : ∫ _y in Metric.ball x r, (radialCurvatureDensity g u x / 2) ≤
      ∫ y in Metric.ball x r, radialCurvatureDensity g u y :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hball_int.mono_set hr_sub_ball) measurableSet_ball fun y hy ↦ (hr_sub hy).1.le
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hvol_pos : 0 < volume.real (Metric.ball x r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
  have hpos_int := mul_pos hvol_pos (by linarith : 0 < radialCurvatureDensity g u x / 2)
  linarith [hball_zero R₀ hR₀_pos]

end LogarithmicCutoff

/-! ### Section 5: Hessian Vanishing, Constancy of Gradient, Affinity, and Witnesses -/

section BernsteinMain

private lemma fderiv_gradient_eq_zero_of_grad_ne_zero {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {a₃ a₄ a₅ μ : ℝ} (ha₅ : 0 < a₅)
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hup : ∀ t ≥ 0, g t ≤ a₃ * t + a₄)
    (hg2_le : ∀ t ≥ 0,
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ))
    (hμ : 3 ≤ μ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ∇ u x ≠ 0) :
    fderiv ℝ (∇ u) x = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let F : E → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  let Z := ∇ u x
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hx
  let ν : E := ‖Z‖⁻¹ • Z
  let τ : E := ‖Z‖⁻¹ • perpVec Z
  obtain ⟨b, hb0, hb1⟩ := exists_planar_adapted_orthonormalBasis hx
  have hcurv0 : radialCurvatureDensity g u x = 0 :=
    radialCurvatureDensity_eq_zero_of_grad_ne_zero hg ha₅ hg0 hg2_pos hup hg2_le hμ hu hsol x hx
  rw [radialCurvatureDensity_of_grad_ne_zero g hx] at hcurv0
  have hmin_le := min_hessian_comp_norm_le hg hg0 hx (fderiv ℝ (∇ u) x τ)
  rw [hcurv0] at hmin_le
  have hm_pos : 0 < min (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖)
      (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) :=
    lt_min (hg2_pos ‖Z‖ hZ_pos)
      (div_pos (derivWithin_pos_of_pos hg hg0 hg2_pos hZ_pos) hZ_pos)
  have hHτ_sq : ‖fderiv ℝ (∇ u) x τ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖fderiv ℝ (∇ u) x τ‖]
  have hHτ : fderiv ℝ (∇ u) x τ = 0 := by
    have h0 : ‖fderiv ℝ (∇ u) x τ‖ = 0 := by nlinarith [norm_nonneg (fderiv ℝ (∇ u) x τ)]
    exact norm_eq_zero.1 h0
  have htr := hsol.trace_hessian_orthonormalBasis_eq_zero hF hu x b
  rw [Fin.sum_univ_two, hb0, hb1, hHτ, map_zero, zero_apply, add_zero] at htr
  have hA_Z : fderiv ℝ (fderiv ℝ F) Z (fderiv ℝ (∇ u) x ν) Z = 0 := by
    have hsm : fderiv ℝ (fderiv ℝ F) Z (fderiv ℝ (∇ u) x ν) (‖Z‖⁻¹ • Z) =
        ‖Z‖⁻¹ * fderiv ℝ (fderiv ℝ F) Z (fderiv ℝ (∇ u) x ν) Z := map_smul _ _ _
    change fderiv ℝ (fderiv ℝ F) Z (fderiv ℝ (∇ u) x ν) (‖Z‖⁻¹ • Z) = 0 at htr
    rw [hsm, mul_eq_zero] at htr
    exact htr.resolve_left (inv_ne_zero hZ_pos.ne')
  dsimp [F] at hA_Z
  rw [hessian_comp_norm_symm hg hg0 Z (fderiv ℝ (∇ u) x ν) Z,
    hessian_comp_norm_self_dir hg hg0 hx (fderiv ℝ (∇ u) x ν)] at hA_Z
  have hinner_Z : ⟪Z, fderiv ℝ (∇ u) x ν⟫ = 0 :=
    (mul_eq_zero.1 hA_Z).resolve_left (hg2_pos ‖Z‖ hZ_pos).ne'
  have hinner_ν : ⟪fderiv ℝ (∇ u) x ν, ν⟫ = 0 := by
    change ⟪fderiv ℝ (∇ u) x ν, ‖Z‖⁻¹ • Z⟫ = 0
    rw [inner_smul_right, real_inner_comm, hinner_Z, mul_zero]
  have hinner_τ : ⟪fderiv ℝ (∇ u) x ν, τ⟫ = 0 := by
    rw [hessian_u_symm hu x ν τ, hHτ, inner_zero_right]
  have hHν : fderiv ℝ (∇ u) x ν = 0 := by
    rw [← b.sum_repr' (fderiv ℝ (∇ u) x ν), Fin.sum_univ_two, hb0, hb1]
    change ⟪‖Z‖⁻¹ • Z, fderiv ℝ (∇ u) x ν⟫ • ν + ⟪‖Z‖⁻¹ • perpVec Z, fderiv ℝ (∇ u) x ν⟫ • τ = 0
    rw [real_inner_comm (fderiv ℝ (∇ u) x ν) ν, hinner_ν,
      real_inner_comm (fderiv ℝ (∇ u) x ν) τ, hinner_τ, zero_smul, zero_smul, add_zero]
  ext v
  have hv : ⟪ν, v⟫ • ν + ⟪τ, v⟫ • τ = v := by
    have hrep := b.sum_repr' v
    rw [Fin.sum_univ_two, hb0, hb1] at hrep
    exact hrep
  have hlin : fderiv ℝ (∇ u) x v = ⟪ν, v⟫ • fderiv ℝ (∇ u) x ν + ⟪τ, v⟫ • fderiv ℝ (∇ u) x τ := by
    calc fderiv ℝ (∇ u) x v
        = fderiv ℝ (∇ u) x (⟪ν, v⟫ • ν + ⟪τ, v⟫ • τ) := congrArg (fderiv ℝ (∇ u) x) hv.symm
      _ = ⟪ν, v⟫ • fderiv ℝ (∇ u) x ν + ⟪τ, v⟫ • fderiv ℝ (∇ u) x τ := by
          rw [map_add, (fderiv ℝ (∇ u) x).map_smul ⟪ν, v⟫ ν, (fderiv ℝ (∇ u) x).map_smul ⟪τ, v⟫ τ]
  have hval : fderiv ℝ (∇ u) x v = 0 := by
    rw [hlin, hHν, hHτ, smul_zero, smul_zero, add_zero]
  exact congrArg (fun z : E ↦ z _) hval

private lemma gradient_eq_const_of_fderiv_zero_on_ne {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hzero : ∀ x, ∇ u x ≠ 0 → fderiv ℝ (∇ u) x = 0) :
    ∀ x y : EuclideanSpace ℝ (Fin 2), ∇ u x = ∇ u y := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hu1 : ContDiff ℝ 1 (∇ u) := hu.gradient_right (m := 1) (by norm_num)
  by_cases hall : ∀ z : E, ∇ u z = 0
  · intro x y; rw [hall x, hall y]
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hto_x₀ : ∀ x : E, ∇ u x = ∇ u x₀ := by
      intro x
      let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      let S : Set ℝ := {t : ℝ | ∇ u (γ t) = ∇ u x₀}
      have hS_closed : IsClosed S :=
        isClosed_singleton.preimage ((hu.continuous_gradient (by norm_num)).comp hγ_cont)
      have hS_open : IsOpen S := by
        rw [Metric.isOpen_iff]
        intro t₀ ht₀
        have hne_t₀ : ∇ u (γ t₀) ≠ 0 := by
          change ∇ u (γ t₀) = ∇ u x₀ at ht₀; rwa [ht₀]
        have hopen_nz : IsOpen {z : E | ∇ u z ≠ 0} :=
          isOpen_ne_fun (hu.continuous_gradient (by norm_num)) continuous_const
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen_nz (γ t₀) hne_t₀
        have hconst_ball : ∀ z ∈ Metric.ball (γ t₀) r, ∇ u z = ∇ u (γ t₀) := fun z hz ↦ by
          refine (convex_ball (γ t₀) r).is_const_of_fderivWithin_eq_zero
            (hu1.differentiable one_ne_zero).differentiableOn (fun w hw ↦ ?_)
            hz (Metric.mem_ball_self hr_pos)
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw]; exact hzero w (hr_sub hw)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1
          (hγ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ t₀) hr_pos))
        refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
        change ∇ u (γ t) = ∇ u x₀
        rw [hconst_ball (γ t) (hδ_sub ht)]; exact ht₀
      have hpre := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
        S Sᶜ hS_closed hS_open.isClosed_compl (fun t _ ↦ em (t ∈ S))
      have h0_in : (Set.Icc (0 : ℝ) 1 ∩ S).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by
        change ∇ u (γ 0) = ∇ u x₀; simp [γ]⟩
      have h1_in : (1 : ℝ) ∈ S := by
        by_contra h1_not
        rcases hpre h0_in ⟨1, ⟨zero_le_one, le_rfl⟩, h1_not⟩ with ⟨z, -, hzS, hzSc⟩
        exact hzSc hzS
      change ∇ u (γ 1) = ∇ u x₀ at h1_in
      simpa [γ] using h1_in
    intro x y; rw [hto_x₀ x, hto_x₀ y]

/-- Scalar two-dimensional Bernstein theorem for radial integrands of linear growth (Theorem 1.2 of
`arXiv:2101.00623v2`), proved unconditionally in Lean under standard Lean axioms: every global `C²`
stationary point `u : ℝ² → ℝ` of `Z ↦ g ‖Z‖` under strict convexity `g'_+(0) = 0`, `g''_+ > 0`,
upper linear growth `g(t) ≤ a₃ t + a₄`, and decay `g''_+(t) ≤ a₅ (1 + t)^(-μ)` with `3 ≤ μ` is an
affine function on `ℝ²`. (The lower linear bound `a₁ t - a₂ ≤ g(t)` and constant sign conditions
of Eq. (1.8) follow automatically from `g'_+(0) = 0`, `g''_+ > 0`, and upper linear growth; see
`IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution` for the bundled statement.) -/
theorem bernstein_radial_linear_growth {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {a₃ a₄ a₅ μ : ℝ}
    (ha₅ : 0 < a₅)
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hup : ∀ t ≥ 0, g t ≤ a₃ * t + a₄)
    (hg2_le : ∀ t ≥ 0,
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ))
    (hμ : 3 ≤ μ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, u x = f x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hgrad_const : ∀ x y : E, ∇ u x = ∇ u y :=
    gradient_eq_const_of_fderiv_zero_on_ne hu fun x hx ↦
      fderiv_gradient_eq_zero_of_grad_ne_zero hg ha₅ hg0 hg2_pos hup hg2_le hμ hu hsol hx
  let w : E := ∇ u 0
  let φ : E → ℝ := fun x ↦ u x - (⟪w, x⟫ + u 0)
  have hφ_diff : Differentiable ℝ φ :=
    (hu.differentiable (by norm_num)).sub
      (((innerSL ℝ w).differentiable).add (differentiable_const (u 0)))
  have hφ_fderiv : ∀ x : E, fderiv ℝ φ x = 0 := fun x ↦ by
    have h1 := ((hu.differentiable (by norm_num) x).hasFDerivAt.sub
      (((innerSL ℝ w).hasFDerivAt (x := x)).add_const (u 0))).fderiv
    change fderiv ℝ φ x = fderiv ℝ u x - innerSL ℝ w at h1
    rw [h1, sub_eq_zero]
    ext v; rw [← inner_gradient_left, innerSL_apply_apply, hgrad_const x 0]
  let f : E →ᵃ[ℝ] ℝ := (innerSL ℝ w).toLinearMap.toAffineMap + AffineMap.const ℝ E (u 0)
  refine ⟨f, fun x ↦ ?_⟩
  have hconst := is_const_of_fderiv_eq_zero hφ_diff hφ_fderiv x 0
  have h0 : φ 0 = 0 := by simp [φ]
  rw [h0] at hconst
  have hux : u x = ⟪w, x⟫ + u 0 := sub_eq_zero.1 hconst
  rw [hux]; rfl

/-- Bundled statement of Theorem 1.2 of `arXiv:2101.00623v2` taking an `IsAdmissibleRadialProfile`
predicate (encoding Eqs. (1.7)–(1.9) with all constants `a₁, a₃, a₅ > 0`, `a₂, a₄ ≥ 0`) together
with `3 ≤ μ`. -/
theorem IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution {g : ℝ → ℝ} {μ : ℝ}
    (hg : IsAdmissibleRadialProfile g μ) (hμ : 3 ≤ μ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, u x = f x := by
  obtain ⟨hc2, hg0, hg2_pos, ⟨_, _, _, _, a₃, _, a₄, _, hlin⟩, ⟨a₅, ha₅, hg2_le⟩⟩ :=
    (isAdmissibleRadialProfile_def g μ).1 hg
  exact bernstein_radial_linear_growth hc2 ha₅ hg0 hg2_pos (fun t ht ↦ (hlin t ht).2)
    hg2_le hμ hu hsol

/-- Symmetry-reduction form of the planar Bernstein theorem: under the hypotheses of
`IsAdmissibleRadialProfile` with `3 ≤ μ`, any `C²` stationary point `u : ℝ² → ℝ` factors through
a `C²` one-dimensional profile `u_tilde : ℝ → ℝ` along a unit vector `ω`, and coincides with an
affine map on `ℝ²` via `affine_of_oneDim_profile_solution`. -/
theorem bernstein_exists_unit_profile_and_affine {g : ℝ → ℝ} {μ : ℝ}
    (hg : IsAdmissibleRadialProfile g μ) (hμ : 3 ≤ μ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u) :
    ∃ ω : EuclideanSpace ℝ (Fin 2), ‖ω‖ = 1 ∧
      ∃ u_tilde : ℝ → ℝ, ContDiff ℝ 2 u_tilde ∧
        (∀ x, u x = u_tilde ⟪ω, x⟫) ∧
        ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, u x = f x := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨hc2, hg0, hg2_pos, -, -⟩ := (isAdmissibleRadialProfile_def g μ).1 hg
  obtain ⟨f₀, hf₀⟩ := hg.exists_affineMap_of_isScalarEulerSolution hμ hu hsol
  let L : E →L[ℝ] ℝ := f₀.linear.toContinuousLinearMap
  let w : E := (InnerProductSpace.toDual ℝ E).symm L
  have hu_repr : ∀ x : E, u x = ⟪w, x⟫ + f₀ 0 := fun x ↦ by
    rw [hf₀ x]; have hd := congr_fun f₀.decomp x; dsimp [w, L]; simpa using hd
  by_cases hw : w = 0
  · let ω : E := EuclideanSpace.single 0 (1 : ℝ)
    have hω : ‖ω‖ = 1 := by simp [ω, PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)]
    let u_tilde : ℝ → ℝ := fun _ ↦ f₀ 0
    have hu_tilde : ContDiff ℝ 2 u_tilde := contDiff_const
    have hprof : ∀ x : E, u x = u_tilde ⟪ω, x⟫ := fun x ↦ by simp [hu_repr x, hw, u_tilde]
    have hsol_prof : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) (fun x ↦ u_tilde ⟪ω, x⟫) := by
      have heq : (fun x : E ↦ u_tilde ⟪ω, x⟫) = u := funext fun x ↦ (hprof x).symm
      rwa [heq]
    obtain ⟨-, ⟨f, hf⟩⟩ := affine_of_oneDim_profile_solution hc2 hg0 hg2_pos hω hu_tilde hsol_prof
    exact ⟨ω, hω, u_tilde, hu_tilde, hprof, f, fun x ↦ (hprof x).trans (hf x)⟩
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    let ω : E := ‖w‖⁻¹ • w
    have hω : ‖ω‖ = 1 := by
      simp [ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_pos.le), hw_pos.ne']
    let u_tilde : ℝ → ℝ := fun s ↦ ‖w‖ * s + f₀ 0
    have hu_tilde : ContDiff ℝ 2 u_tilde := (contDiff_const.mul contDiff_id).add contDiff_const
    have hprof : ∀ x : E, u x = u_tilde ⟪ω, x⟫ := fun x ↦ by
      rw [hu_repr x]; dsimp [u_tilde, ω]; rw [inner_smul_left, conj_trivial]
      field_simp [hw_pos.ne']
    have hsol_prof : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) (fun x ↦ u_tilde ⟪ω, x⟫) := by
      have heq : (fun x : E ↦ u_tilde ⟪ω, x⟫) = u := funext fun x ↦ (hprof x).symm
      rwa [heq]
    obtain ⟨-, ⟨f, hf⟩⟩ := affine_of_oneDim_profile_solution hc2 hg0 hg2_pos hω hu_tilde hsol_prof
    exact ⟨ω, hω, u_tilde, hu_tilde, hprof, f, fun x ↦ (hprof x).trans (hf x)⟩

/-- Joint intended-domain non-vacuity witness for `bernstein_radial_linear_growth` and
`IsAdmissibleRadialProfile.exists_affineMap_of_isScalarEulerSolution`: the minimal-surface radial
profile `g(t) = √(1 + t²)` with `μ = 3` and the unbounded, non-sublinear affine solution
`u(x) = 3 x₀ - 4 x₁ + 5` simultaneously satisfy every hypothesis of the Bernstein theorem while
lying outside bounded and `o(‖x‖)` growth classes. -/
theorem exists_minimalSurface_bernstein_witness :
    ∃ (g : ℝ → ℝ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdmissibleRadialProfile g μ ∧ 3 ≤ μ ∧ ContDiff ℝ 2 u ∧
        IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u ∧
        (¬ ∃ C : ℝ, ∀ x, |u x| ≤ C) ∧
        (¬ Tendsto (fun x ↦ |u x| / ‖x‖)
          (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) (𝓝 0)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
  let u : E → ℝ := fun x ↦ 3 * x 0 - 4 * x 1 + 5
  let L : E →L[ℝ] ℝ := 3 • EuclideanSpace.proj (𝕜 := ℝ) 0 - 4 • EuclideanSpace.proj (𝕜 := ℝ) 1
  let f : E →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap + AffineMap.const ℝ E 5
  have hu_eq : u = f := by
    ext x
    change 3 * x 0 - 4 * x 1 + 5 =
      ((3 • EuclideanSpace.proj (𝕜 := ℝ) 0 - 4 • EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) x) + 5
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, nsmul_eq_mul]
    norm_num
    rfl
  have hu_c2 : ContDiff ℝ 2 u := by
    have hp0 : ContDiff ℝ 2 (fun x : E ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 2 (fun x : E ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).contDiff
    exact ((contDiff_const.mul hp0).sub (contDiff_const.mul hp1)).add contDiff_const
  have hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u := by
    rw [hu_eq]; exact isScalarEulerSolution_affineMap (fun Z ↦ g ‖Z‖) f
  have hunbdd : ¬ ∃ C : ℝ, ∀ x : E, |u x| ≤ C := by
    rintro ⟨C, hC⟩
    let k : ℕ := Nat.ceil (max C 0) + 1
    let x : E := (k : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    have hkx : C < (k : ℝ) := by
      have hk1 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have hk2 : (k : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [k]
      linarith [le_max_left C 0]
    have hux : u x = 3 * (k : ℝ) + 5 := by simp [u, x]
    have hle := hC x
    rw [hux, abs_of_nonneg (by positivity)] at hle; linarith
  have hnot_sublin : ¬ Tendsto (fun x : E ↦ |u x| / ‖x‖) (Bornology.cobounded E) (𝓝 0) := by
    intro htend
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    let seq : ℕ → E := fun n ↦ (n : ℝ) • e₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 (1 : ℝ)]
    have hseq_norm : ∀ n : ℕ, ‖seq n‖ = (n : ℝ) := fun n ↦ by simp [seq, norm_smul, he₀]
    have hseq_cob : Tendsto seq atTop (Bornology.cobounded E) := by
      rw [← tendsto_norm_atTop_iff_cobounded]; simp_rw [hseq_norm]
      exact tendsto_natCast_atTop_atTop
    have htend_seq := htend.comp hseq_cob
    have hge3 : ∀ᶠ n : ℕ in atTop, 3 ≤ |u (seq n)| / ‖seq n‖ := by
      refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      have huseq : u (seq n) = 3 * (n : ℝ) + 5 := by
        change 3 * ((n : ℝ) • e₀) 0 - 4 * ((n : ℝ) • e₀) 1 + 5 = 3 * (n : ℝ) + 5
        rw [PiLp.smul_apply, PiLp.smul_apply]
        change 3 * ((n : ℝ) * 1) - 4 * ((n : ℝ) * 0) + 5 = 3 * (n : ℝ) + 5
        ring
      rw [huseq, hseq_norm n, abs_of_nonneg (by positivity), le_div_iff₀ hn_pos]; linarith
    have h3le0 : (3 : ℝ) ≤ 0 := ge_of_tendsto htend_seq hge3
    norm_num at h3le0
  exact ⟨g, 3, u, sqrt_one_add_sq_radial_profile, le_rfl, hu_c2, hsol, hunbdd, hnot_sublin⟩

/-- Hypothesis-sharpness witness showing that linear growth and `μ ≥ 3` decay cannot be dropped
from `bernstein_radial_linear_growth`: the quadratic superlinear profile `g(t) = t² / 2` satisfies
`g ∈ C²([0, ∞))`, `g'_+(0) = 0`, and `g''_+(t) = 1 > 0` for all `t > 0`, yet the harmonic saddle
`u(x) = x₀² - x₁²` is a `C²` solution of `IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u` that is not
affine. -/
theorem exists_superlinear_non_affine_euler_solution :
    ∃ (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiffOn ℝ 2 g (Set.Ici 0) ∧
      derivWithin g (Set.Ici 0) 0 = 0 ∧
      (∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) ∧
      ContDiff ℝ 2 u ∧
      IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, u x = f x := by
  let E := EuclideanSpace ℝ (Fin 2)
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  let u : E → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
  have hg_c2 : ContDiff ℝ 2 g := (contDiff_id.pow 2).div_const 2
  have hg_der1 : ∀ t : ℝ, HasDerivAt g t t := fun t ↦ by
    simpa [pow_one] using ((hasDerivAt_id t).pow 2).div_const 2
  have hg₁_on : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = t := fun t ht ↦
    (hg_der1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hg0 : derivWithin g (Set.Ici 0) 0 = 0 := hg₁_on 0 self_mem_Ici
  have hg₂_on : ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t = 1 := fun t ht ↦ by
    rw [derivWithin_congr hg₁_on (hg₁_on t ht)]
    exact (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hu_c2 : ContDiff ℝ 2 u := by
    have hp0 : ContDiff ℝ 2 (fun x : E ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 2 (fun x : E ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).contDiff
    exact (hp0.pow 2).sub (hp1.pow 2)
  have hF_eq : (fun Z : E ↦ g ‖Z‖) = fun Z : E ↦ ((Z 0) ^ 2 + (Z 1) ^ 2) * (2 : ℝ)⁻¹ := by
    ext Z; dsimp [g]
    have hnsq : ‖Z‖ ^ 2 = (Z 0) ^ 2 + (Z 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnsq, div_eq_mul_inv]
  have hgrad_F : ∀ Z : E, ∇ (fun W : E ↦ g ‖W‖) Z = Z := fun Z ↦ by
    rw [hF_eq]
    have hfd : HasFDerivAt (fun W : E ↦ ((W 0) ^ 2 + (W 1) ^ 2) * (2 : ℝ)⁻¹)
        (innerSL ℝ Z) Z := by
      have h0 : HasFDerivAt (fun W : E ↦ (W 0) ^ 2)
          ((2 * Z 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ)) Z := by
        simpa [mul_comm (Z 0) 2] using
          ((EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt (x := Z)).pow 2
      have h1 : HasFDerivAt (fun W : E ↦ (W 1) ^ 2)
          ((2 * Z 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)) Z := by
        simpa [mul_comm (Z 1) 2] using
          ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt (x := Z)).pow 2
      refine ((h0.add h1).mul_const (2 : ℝ)⁻¹).congr_fderiv ?_
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply]
      have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) v = v 0 := rfl
      have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) v = v 1 := rfl
      rw [hp0, hp1, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, innerSL_apply_apply]
  have hgrad_u : ∀ y : E, ∇ u y =
      (2 * y 0) • EuclideanSpace.single 0 (1 : ℝ) -
        (2 * y 1) • EuclideanSpace.single 1 (1 : ℝ) := fun y ↦ by
    have h0 : HasFDerivAt (fun W : E ↦ (W 0) ^ 2)
        ((2 * y 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ)) y := by
      simpa [mul_comm (y 0) 2] using
        ((EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
    have h1 : HasFDerivAt (fun W : E ↦ (W 1) ^ 2)
        ((2 * y 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ)) y := by
      simpa [mul_comm (y 1) 2] using
        ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left]
    change fderiv ℝ ((fun W : E ↦ (W 0) ^ 2) - fun W : E ↦ (W 1) ^ 2) y v = _
    rw [(h0.sub h1).fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left, conj_trivial]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ) v = v 0 := rfl
    have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ) v = v 1 := rfl
    rw [hp0, hp1]
    simp only [RCLike.conj_to_real, one_mul]
  have hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u := by
    intro x
    have hgrad_F' : ∀ y : E, ∇ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g ‖Z‖) (∇ u y) = ∇ u y :=
      fun y ↦ hgrad_F (∇ u y)
    have hcoord0 : (fun y : E ↦ ∇ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g ‖Z‖) (∇ u y) 0) =
        fun y : E ↦ 2 * y 0 := by
      ext y; rw [hgrad_F', hgrad_u, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
      change (2 * y 0) * 1 - (2 * y 1) * 0 = 2 * y 0; ring
    have hcoord1 : (fun y : E ↦ ∇ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g ‖Z‖) (∇ u y) 1) =
        fun y : E ↦ -2 * y 1 := by
      ext y; rw [hgrad_F', hgrad_u, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]
      change (2 * y 0) * 0 - (2 * y 1) * 1 = -2 * y 1; ring
    rw [divVecField_def, Fin.sum_univ_two, hcoord0, hcoord1]
    have hf0 := ((EuclideanSpace.proj (𝕜 := ℝ) 0 : E →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul 2
    have hf1 := ((EuclideanSpace.proj (𝕜 := ℝ) 1 : E →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul (-2)
    change fderiv ℝ (fun y : E ↦ 2 * EuclideanSpace.proj (𝕜 := ℝ) 0 y) x
          (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y : E ↦ (-2) * EuclideanSpace.proj (𝕜 := ℝ) 1 y) x
          (EuclideanSpace.single 1 1) = 0
    rw [hf0.fderiv, hf1.fderiv]
    simp only [Fin.isValue, smul_apply, smul_eq_mul, neg_smul, neg_apply]
    change 2 * (1 : ℝ) + -(2 * (1 : ℝ)) = 0; norm_num
  have hnot_affine : ¬ ∃ f : E →ᵃ[ℝ] ℝ, ∀ x, u x = f x := by
    rintro ⟨f, hf⟩
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    have h0 := hf 0; have h1 := hf e₀; have h2 := hf ((2 : ℝ) • e₀)
    have hf2 : f ((2 : ℝ) • e₀) = 2 * (f e₀ - f 0) + f 0 := by
      have hlin := congr_fun f.decomp ((2 : ℝ) • e₀)
      have hlin1 := congr_fun f.decomp e₀
      simp only [Pi.add_apply, LinearMap.map_smul, smul_eq_mul] at hlin hlin1
      linarith
    have hu0 : u 0 = 0 := by simp [u]
    have hu1 : u e₀ = 1 := by simp [u, e₀]
    have hu2 : u ((2 : ℝ) • e₀) = 4 := by
      change ((2 : ℝ) • e₀) 0 ^ 2 - ((2 : ℝ) • e₀) 1 ^ 2 = 4
      rw [PiLp.smul_apply, PiLp.smul_apply]
      change ((2 : ℝ) * 1) ^ 2 - ((2 : ℝ) * 0) ^ 2 = 4
      norm_num
    linarith
  exact ⟨g, u, hg_c2.contDiffOn, hg0, fun t ht ↦ by rw [hg₂_on t ht.le]; exact zero_lt_one,
    hu_c2, hsol, hnot_affine⟩

end BernsteinMain

end Papers.arxiv_2101_00623

end
