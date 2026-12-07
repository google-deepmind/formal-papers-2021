/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.L2Theory
public import Papers.arxiv_2112_14002.Orthogonality

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Optimal Polynomial Approximants in $L^p$: Location of Zeros in $H^p(\mathbb{D})$

This module formalizes Section 5.1–5.4 (Propositions 5.1, 5.2, 5.4, and Theorem 5.3) of
Raymond Centner's paper *Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`)
under standard Lean axioms:

- **Proposition 5.1 (`sqrt_one_sub_norm_rpow_le_norm_zero`)**: For $1 < p < \infty$,
  $f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$, any zero $z_0 \in \mathbb{D}$
  of $q_{n,p}[f, 1]$ satisfies $\sqrt{1 - \|q_{n,p}[f, 1] f - 1\|_p^p} \le |z_0|$.
- **Proposition 5.2 (`eval_zero_eq_zero_tfae`, `opa_eq_zero_iff_eval_zero_eq_zero`,
  `opa_eval_zero_eq_zero_iff`)**: For $1 < p < \infty$, $f \in H^p(\mathbb{D}) \setminus \{0\}$,
  and $n \in \mathbb{N}$, $f(0) = 0 \iff q_{n,p}[f, 1] \equiv 0 \iff q_{n,p}[f, 1](0) = 0$.
- **Theorem 5.3 (`sqrt_one_sub_norm_opa_zero_pos`,
  `opa_zeroFree_ball_sqrt_one_sub_norm_opa_zero`)**: For $1 < p < \infty$, $f \in H^p(\mathbb{D})$
  with $f(0) \neq 0$, and $n \in \mathbb{N}$, $q_{n,p}[f, 1]$ is zero-free on the nonempty open
  disk $|z| < \sqrt{1 - \|q_{0,p}[f, 1] f - 1\|_p^p}$.
- **Proposition 5.4 (`opaZeroModuli`, `infZeroModulus`, `opaZeroModuli_nonempty`,
  `opaZeroModuli_subset_one`, `infZeroModulus_one_le`)**: For $1 < p < \infty$ and $n \ge 1$, the
  infimal modulus $M_n$ of zeros of $q_{n,p}[f, 1]$ over $f \in H^p$ with $f(0) \neq 0$ satisfies
  $M_1 \le M_n$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial InnerProductSpace

namespace Papers.arxiv_2112_14002

/-! ### Hardy-Space Boundary and Evaluation Helpers -/

private lemma isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  infer_instance

/-- A nonzero function in $H^p(\mathbb{D})$ has a nonzero boundary function in $L^p(\mathbb{T})$. -/
theorem boundaryLp_ne_zero_of_ne_zero (p : ℝ) [Fact (1 ≤ p)] {f : Complex.DiskHardySpace p}
    (hf : f ≠ 0) :
    Complex.DiskHardySpace.boundaryLp p f ≠ 0 :=
  fun h ↦ hf ((Complex.DiskHardySpace.boundaryLp p).injective (by simpa using h))

/-- If $f \in H^p(\mathbb{D})$ satisfies $f(0) \neq 0$, then its boundary function in
$L^p(\mathbb{T})$ is nonzero. -/
theorem boundaryLp_ne_zero_of_eval_zero_ne_zero (p : ℝ) [Fact (1 ≤ p)]
    {f : Complex.DiskHardySpace p} (hf0 : f 0 ≠ 0) :
    Complex.DiskHardySpace.boundaryLp p f ≠ 0 := by
  refine boundaryLp_ne_zero_of_ne_zero p fun hf ↦ hf0 ?_
  rw [hf, Complex.DiskHardySpace.zero_apply]

/-- Point evaluation at $0$ is bounded by the $H^p$ norm: $|f(0)| \le \|f\|_{H^p}$. -/
theorem norm_eval_zero_le_norm (p : ℝ) [Fact (1 ≤ p)] (f : Complex.DiskHardySpace p) :
    ‖f 0‖ ≤ ‖f‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hprob : IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure :=
    isProbabilityMeasure_circleMeasure
  have hle := Complex.DiskHardySpace.radialMean_le_norm_rpow f
    (Set.left_mem_Ico.mpr zero_lt_one)
  have hrm0 : Complex.DiskHardySpace.radialMean p f 0 = ‖f 0‖ ^ p := by
    rw [Complex.DiskHardySpace.radialMean_def]
    simp [MeasureTheory.probReal_univ]
  rw [hrm0] at hle
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hle

/-- Mean-value property at $0$ for $H^p(\mathbb{D})$: $f(0) = \int_{\mathbb{T}} f \, d\theta$. -/
theorem eval_zero_eq_integral_boundaryLp (p : ℝ) [Fact (1 ≤ p)] (f : Complex.DiskHardySpace p) :
    f 0 = ∫ θ, (Complex.DiskHardySpace.boundaryLp p f :
      AddCircle (1 : ℝ) → ℂ) θ ∂circleMeasure := by
  have h := Complex.DiskHardySpace.integral_boundaryLp_mul_star_fourier p 0 f
  have h0 : Complex.DiskHardySpace.taylorCoeffCLM p 0 f = f 0 := by
    rw [Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
    simp
  rw [h0] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp [fourier_apply]

/-! ### Section 5.1: Proposition 5.1 (Zero Modulus Lower Bound via Möbius Weighted Composition) -/

private lemma mobius_denom_re_pos {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 < (1 - star z₀ * z).re := by
  have hle : ‖star z₀ * z‖ ≤ ‖z₀‖ := by
    rw [norm_mul, norm_star]
    have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
    nlinarith [norm_nonneg z₀]
  have hre : (star z₀ * z).re ≤ ‖star z₀ * z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma mobius_denom_ne_zero {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - star z₀ * z ≠ 0 := by
  intro h
  have hpos := mobius_denom_re_pos hz₀ hz
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma norm_mobius_sq_sub {z₀ z : ℂ} :
    ‖1 - star z₀ * z‖ ^ 2 - ‖z₀ - z‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  have hC : (((‖1 - star z₀ * z‖ ^ 2 - ‖z₀ - z‖ ^ 2 : ℝ) : ℂ)) =
      (((1 - ‖z₀‖ ^ 2) * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) := by
    have hsq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := fun w ↦ by
      rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rw [hsq, hsq, hsq, hsq]
    simp only [star_sub, star_one, star_mul', star_star]
    ring
  exact Complex.ofReal_injective hC

private lemma norm_mobius_le_one {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖(z₀ - z) / (1 - star z₀ * z)‖ ≤ 1 := by
  have hden : 0 < ‖1 - star z₀ * z‖ := norm_pos_iff.mpr (mobius_denom_ne_zero hz₀ hz)
  rw [norm_div, div_le_one hden]
  have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
  have h1 : 0 ≤ 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  have h2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsq : ‖z₀ - z‖ ^ 2 ≤ ‖1 - star z₀ * z‖ ^ 2 := by
    linarith [norm_mobius_sq_sub (z₀ := z₀) (z := z), mul_nonneg h1 h2]
  nlinarith [norm_nonneg (z₀ - z), norm_nonneg (1 - star z₀ * z)]

private lemma norm_mobius_eq_one_of_norm_eq_one {z₀ z : ℂ} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z₀ - z) / (1 - star z₀ * z)‖ = 1 := by
  have hcl : z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hz]
  have hden : 0 < ‖1 - star z₀ * z‖ := norm_pos_iff.mpr (mobius_denom_ne_zero hz₀ hcl)
  rw [norm_div, div_eq_one_iff_eq hden.ne']
  have hsq : ‖1 - star z₀ * z‖ ^ 2 = ‖z₀ - z‖ ^ 2 := by
    have h := norm_mobius_sq_sub (z₀ := z₀) (z := z)
    rw [hz] at h
    linarith
  nlinarith [norm_nonneg (z₀ - z), norm_nonneg (1 - star z₀ * z)]

private lemma poisson_kernel_re_eq {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (t : ℝ) :
    ((1 + star z₀ * Complex.exp (Complex.I * (t : ℂ))) /
        (1 - star z₀ * Complex.exp (Complex.I * (t : ℂ)))).re =
      (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 := by
  set u : ℂ := star z₀ * Complex.exp (Complex.I * (t : ℂ))
  have hu_norm : ‖u‖ = ‖z₀‖ := by
    rw [norm_mul, norm_star, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcl : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hden : 1 - u ≠ 0 := mobius_denom_ne_zero hz₀ hcl
  have hdiv : (1 + u) / (1 - u) = ((1 + u) * star (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : (1 - u) * star (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hstar_ne : star (1 - u) ≠ 0 := star_ne_zero.mpr hden
    rw [← hmul, mul_div_mul_right _ _ hstar_ne]
  rw [hdiv, Complex.div_ofReal_re]
  congr 1
  have hre_num : ((1 + u) * star (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    have h1 : (1 + u) * star (1 - u) = 1 + (u - star u) - u * star u := by
      simp only [star_sub, star_one]; ring
    have h2 : (u - star u).re = 0 := by
      simp
    have h3 : (u * star u).re = ‖u‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, Complex.sub_re, Complex.add_re, Complex.one_re, h2, h3]
    ring
  rw [hre_num, hu_norm]

private lemma integral_poisson_kernel_eq_two_pi {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2 = 2 * Real.pi := by
  let h : ℂ → ℂ := fun z ↦ (1 + star z₀ * z) / (1 - star z₀ * z)
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ h z := fun z hz ↦
    ((differentiableAt_const 1).add ((differentiableAt_const _).mul differentiableAt_id)).div
      ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
      (mobius_denom_ne_zero hz₀ hz)
  have hdc : DiffContOnCl ℂ h (ball (0 : ℂ) 1) := by
    refine ⟨fun z hz ↦ (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt
  have hcauchy := hdc.circleIntegral_sub_inv_smul (w := (0 : ℂ)) (mem_ball_self zero_lt_one)
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hcauchy
  have hcirc : ∮ z in C(0, 1), (z - 0)⁻¹ • h z = (2 * Real.pi * Complex.I : ℂ) := by
    simpa using hcauchy
  have hcirc_int : ∮ z in C(0, 1), (z - 0)⁻¹ • h z =
      Complex.I * ∫ t in (0 : ℝ)..(2 * Real.pi), h (Complex.exp (Complex.I * (t : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_circleMap, circleMap]
    simp only [zero_add, sub_zero, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hexp : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_comm (t : ℂ) Complex.I]
    field_simp [hexp]
  have hintC : ∫ t in (0 : ℝ)..(2 * Real.pi), h (Complex.exp (Complex.I * (t : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [hcirc_int] at hcirc
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hcirc]
    push_cast
    ring
  have hcont' : ContinuousOn (fun t : ℝ ↦ h (Complex.exp (Complex.I * (t : ℂ))))
      (Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    refine fun t _ ↦ ?_
    have hcl : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hexp_cont : Continuous fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hcomp : ContinuousAt (fun s : ℝ ↦ h (Complex.exp (Complex.I * (s : ℂ)))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (hdiff _ hcl).continuousAt (hexp_cont.continuousAt (x := t))
    exact hcomp.continuousWithinAt
  have hre := congrArg Complex.re hintC
  rw [Complex.ofReal_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (hcont'.intervalIntegrable)] at hre
  calc
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
      = ∫ t in (0 : ℝ)..(2 * Real.pi), (h (Complex.exp (Complex.I * (t : ℂ)))).re :=
        intervalIntegral.integral_congr fun t _ ↦ (poisson_kernel_re_eq hz₀ t).symm
    _ = 2 * Real.pi := hre

private lemma mobius_angle_integral_eq {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {G : ℂ → ℝ}
    (hG : ContinuousOn G (Metric.sphere (0 : ℂ) 1)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      G ((z₀ - Complex.exp (Complex.I * (t : ℂ))) /
          (1 - star z₀ * Complex.exp (Complex.I * (t : ℂ)))) *
        ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), G (Complex.exp (Complex.I * (u : ℂ))) := by
  let k : ℝ → ℝ := fun t ↦
    (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2
  have hk_cont : Continuous k := by
    refine continuous_const.div ?_ fun t ↦ ?_
    · exact ((continuous_const.sub (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm).pow 2
    · have hcl : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (mobius_denom_ne_zero hz₀ hcl))
  let φ : ℂ → ℂ := fun z ↦ (z₀ - z) / (1 - star z₀ * z)
  have hφ1_norm : ‖φ 1‖ = 1 := norm_mobius_eq_one_of_norm_eq_one hz₀ norm_one
  let α₀ : ℝ := Complex.arg (φ 1)
  let α : ℝ → ℝ := fun t ↦ α₀ + ∫ u in (0 : ℝ)..t, k u
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (k t) t := fun t ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 t)
      (hk_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hk_cont.continuousAt
    exact h1.const_add α₀
  have hφ_exp : ∀ t : ℝ, φ (Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * (α t : ℂ)) := by
    let ψ : ℝ → ℂ := fun t ↦
      φ (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (-(Complex.I * (α t : ℂ)))
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
      set e : ℂ := Complex.exp (Complex.I * (t : ℂ))
      have he_norm : ‖e‖ = 1 := by
        simp only [e]
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have he_cl : e ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, he_norm]
      have hden : 1 - star z₀ * e ≠ 0 := mobius_denom_ne_zero hz₀ he_cl
      have he_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
          (Complex.I * e) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
        rw [mul_comm]
        exact h1.cexp
      have hφ_deriv : HasDerivAt (fun s : ℝ ↦ φ (Complex.exp (Complex.I * (s : ℂ))))
          ((-Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) ^ 2) t := by
        have hnum : HasDerivAt (fun s : ℝ ↦ z₀ - Complex.exp (Complex.I * (s : ℂ)))
            (-(Complex.I * e)) t := he_deriv.const_sub z₀
        have hden' : HasDerivAt (fun s : ℝ ↦ 1 - star z₀ * Complex.exp (Complex.I * (s : ℂ)))
            (-(star z₀ * (Complex.I * e))) t :=
          (he_deriv.const_mul (star z₀)).const_sub (1 : ℂ)
        refine (hnum.div hden' hden).congr_deriv ?_
        have hzz : z₀ * star z₀ = (‖z₀‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rw [← hzz]
        ring
      have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (α s : ℂ))))
          ((-(Complex.I * (k t : ℂ))) * Complex.exp (-(Complex.I * (α t : ℂ)))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (α s : ℂ)) (k t : ℂ) t :=
          (hα_deriv t).ofReal_comp
        have h2 : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (α s : ℂ)))
            (-(Complex.I * (k t : ℂ))) t := (h1.const_mul Complex.I).neg
        rw [mul_comm]
        exact h2.cexp
      refine (hφ_deriv.mul hexp_deriv).congr_deriv ?_
      have hstar_e : star e * e = 1 := by
        rw [Complex.star_def, Complex.conj_mul', he_norm, Complex.ofReal_one, one_pow]
      have hden_sq : ((‖1 - star z₀ * e‖ ^ 2 : ℝ) : ℂ) =
          -star e * (1 - star z₀ * e) * (z₀ - e) := by
        have h1 : ((‖1 - star z₀ * e‖ ^ 2 : ℝ) : ℂ) =
            (1 - star z₀ * e) * star (1 - star z₀ * e) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [h1]
        simp only [star_sub, star_one, star_mul', star_star]
        have h2 : 1 - z₀ * star e = -star e * (z₀ - e) := by
          calc
            1 - z₀ * star e = star e * e - z₀ * star e := by rw [hstar_e]
            _ = -star e * (z₀ - e) := by ring
        rw [h2]
        ring
      have hden_sq_ne : ((‖1 - star z₀ * e‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden))
      have hcancel : (-(Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) ^ 2) +
          φ e * (-(Complex.I * (k t : ℂ))) = 0 := by
        simp only [φ, k, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_pow]
        rw [show (1 - (‖z₀‖ : ℂ) ^ 2) / (‖1 - star z₀ * e‖ : ℂ) ^ 2 =
            ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / ((‖1 - star z₀ * e‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          hden_sq]
        have hfac : -star e * (1 - star z₀ * e) * (z₀ - e) ≠ 0 := by
          rw [← hden_sq]; exact hden_sq_ne
        have hquot : (z₀ - e) / (-star e * (1 - star z₀ * e) * (z₀ - e)) =
            -(e / (1 - star z₀ * e)) := by
          rw [← neg_div, div_eq_div_iff hfac hden]
          calc
            (z₀ - e) * (1 - star z₀ * e)
                = (star e * e) * ((z₀ - e) * (1 - star z₀ * e)) := by rw [hstar_e, one_mul]
            _ = -e * (-star e * (1 - star z₀ * e) * (z₀ - e)) := by ring
        have hterm2 : (z₀ - e) / (1 - star z₀ * e) *
            -(Complex.I * (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
              (-star e * (1 - star z₀ * e) * (z₀ - e)))) =
            Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / (1 - star z₀ * e) ^ 2 := by
          calc
            (z₀ - e) / (1 - star z₀ * e) *
                -(Complex.I * (((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) /
                  (-star e * (1 - star z₀ * e) * (z₀ - e))))
              = -(Complex.I * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) *
                  ((z₀ - e) / (-star e * (1 - star z₀ * e) * (z₀ - e))) := by ring
            _ = -(Complex.I * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) *
                  -(e / (1 - star z₀ * e)) := by rw [hquot]
            _ = Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) / (1 - star z₀ * e) ^ 2 := by
                field_simp [hden]
        rw [hterm2]
        push_cast
        ring
      have hstep : (-Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) ^ 2 *
          Complex.exp (-(Complex.I * (α t : ℂ))) +
          φ e * (-(Complex.I * (k t : ℂ)) * Complex.exp (-(Complex.I * (α t : ℂ)))) =
          ((-(Complex.I * e * ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ)) / (1 - star z₀ * e) ^ 2) +
            φ e * (-(Complex.I * (k t : ℂ)))) * Complex.exp (-(Complex.I * (α t : ℂ))) := by
        ring
      rw [hstep, hcancel, zero_mul]
    have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hψ_deriv t).differentiableAt)
      (fun t ↦ (hψ_deriv t).deriv)
    intro t
    have ht0 := hconst t 0
    have hψ0 : ψ 0 = 1 := by
      simp only [ψ, α, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        intervalIntegral.integral_same, add_zero, α₀]
      have harg := Complex.norm_mul_exp_arg_mul_I (φ 1)
      rw [hφ1_norm, Complex.ofReal_one, one_mul,
        mul_comm (Complex.arg (φ 1) : ℂ) Complex.I] at harg
      calc
        φ 1 * Complex.exp (-(Complex.I * ((φ 1).arg : ℂ)))
            = Complex.exp (Complex.I * ((φ 1).arg : ℂ)) *
                Complex.exp (-(Complex.I * ((φ 1).arg : ℂ))) := by
              congr 1; exact harg.symm
        _ = Complex.exp (Complex.I * ((φ 1).arg : ℂ) +
              -(Complex.I * ((φ 1).arg : ℂ))) := by rw [← Complex.exp_add]
        _ = 1 := by rw [add_neg_cancel, Complex.exp_zero]
    rw [hψ0] at ht0
    calc
      φ (Complex.exp (Complex.I * (t : ℂ)))
          = φ (Complex.exp (Complex.I * (t : ℂ))) *
              (Complex.exp (-(Complex.I * (α t : ℂ))) * Complex.exp (Complex.I * (α t : ℂ))) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = ψ t * Complex.exp (Complex.I * (α t : ℂ)) := by rw [← mul_assoc]
      _ = 1 * Complex.exp (Complex.I * (α t : ℂ)) := by rw [ht0]
      _ = Complex.exp (Complex.I * (α t : ℂ)) := one_mul _
  let g : ℝ → ℝ := fun u ↦ G (Complex.exp (Complex.I * (u : ℂ)))
  have hg_cont : Continuous g :=
    hG.comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      fun u ↦ by rw [mem_sphere_zero_iff_norm, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp only [g]
    congr 1
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      simpa only [mul_comm, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  have hα0 : α 0 = α₀ := by simp only [α, intervalIntegral.integral_same, add_zero]
  have hα2pi : α (2 * Real.pi) = α₀ + 2 * Real.pi := by
    simp only [α, k]
    rw [integral_poisson_kernel_eq_two_pi hz₀]
  have hch : ∫ t in (0 : ℝ)..(2 * Real.pi), g (α t) * k t =
      ∫ u in (α 0)..(α (2 * Real.pi)), g u :=
    intervalIntegral.integral_comp_mul_deriv (fun t _ ↦ hα_deriv t) hk_cont.continuousOn hg_cont
  have hlhs : ∫ t in (0 : ℝ)..(2 * Real.pi),
      G (φ (Complex.exp (Complex.I * (t : ℂ)))) * k t =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g (α t) * k t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [g, hφ_exp t]
  rw [hlhs, hch, hα0, hα2pi]
  have hper := hg_per.intervalIntegral_add_eq α₀ 0
  simpa only [zero_add] using hper

private lemma weighted_mobius_eval_bound {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (F : Complex.DiskHardySpace p) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z₀‖ ^ 2) * ‖F z₀‖ ^ p ≤ ‖F‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have h1z₀_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  let φ : ℂ → ℂ := fun z ↦ (z₀ - z) / (1 - star z₀ * z)
  let ψ : ℂ → ℂ := fun z ↦
    ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) ^ ((1 / p : ℝ) : ℂ) * (1 - star z₀ * z) ^ ((-(2 / p) : ℝ) : ℂ)
  have hψ_diff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ ψ z := fun z hz ↦ by
    have hslit : 1 - star z₀ * z ∈ Complex.slitPlane := Or.inl (mobius_denom_re_pos hz₀_lt hz)
    have hinner : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - star z₀ * w) z :=
      (differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id)
    exact (differentiableAt_const _).mul (hinner.cpow_const hslit)
  have hψ_norm_rpow : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖ψ z‖ ^ p = (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * z‖ ^ 2 := fun z hz ↦ by
    have hden : 1 - star z₀ * z ≠ 0 := mobius_denom_ne_zero hz₀_lt hz
    have h1 : ‖((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) ^ ((1 / p : ℝ) : ℂ)‖ = (1 - ‖z₀‖ ^ 2) ^ (1 / p) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1z₀_pos, Complex.ofReal_re]
    have h2 : ‖(1 - star z₀ * z) ^ ((-(2 / p) : ℝ) : ℂ)‖ = ‖1 - star z₀ * z‖ ^ (-(2 / p)) := by
      rw [Complex.cpow_def_of_ne_zero hden, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hden)]
    rw [show ψ z = _ from rfl, norm_mul, h1, h2,
      Real.mul_rpow (Real.rpow_nonneg h1z₀_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul h1z₀_pos.le, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel hp0.ne', Real.rpow_one,
      show -(2 / p) * p = -(2 : ℝ) by field_simp [hp0.ne'],
      Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]
  have hstep_s : ∀ s : ℝ, 0 ≤ s → s < 1 →
      (1 - ‖z₀‖ ^ 2) * ‖F ((s : ℂ) * z₀)‖ ^ p ≤ ‖F‖ ^ p := by
    intro s hs0 hs1
    let H : ℂ → ℂ := fun z ↦ ψ z * F ((s : ℂ) * φ z)
    have hsφ_ball : ∀ z ∈ closedBall (0 : ℂ) 1, (s : ℂ) * φ z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      calc s * ‖φ z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left (norm_mobius_le_one hz₀_lt hz) hs0
        _ < 1 := by linarith
    have hH_diff : ∀ z ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ H z := fun z hz ↦ by
      have hφ_diff : DifferentiableAt ℂ φ z :=
        ((differentiableAt_const z₀).sub differentiableAt_id).div
          ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
          (mobius_denom_ne_zero hz₀_lt hz)
      have hF_diff : DifferentiableAt ℂ F ((s : ℂ) * φ z) :=
        F.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hsφ_ball z hz))
      exact (hψ_diff z hz).mul (hF_diff.comp z (hφ_diff.const_mul (s : ℂ)))
    have hH_cont : ContinuousOn H (closedBall (0 : ℂ) 1) :=
      fun z hz ↦ (hH_diff z hz).continuousAt.continuousWithinAt
    have hmono : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (1 - ‖z₀‖ ^ 2) * ‖F ((s : ℂ) * z₀)‖ ^ p ≤
          (2 * Real.pi)⁻¹ *
            ∫ t in (0 : ℝ)..(2 * Real.pi),
              ‖H ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p := by
      intro r hr
      have hm := Complex.DiskHardySpace.radialMean_mono hp0
        (fun z hz ↦ (hH_diff z (ball_subset_closedBall hz)).differentiableWithinAt)
        le_rfl hr.1 hr.2
      have hrm0 : Complex.DiskHardySpace.radialMean p H 0 =
          (1 - ‖z₀‖ ^ 2) * ‖F ((s : ℂ) * z₀)‖ ^ p := by
        have hprob : IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure :=
          isProbabilityMeasure_circleMeasure
        rw [Complex.DiskHardySpace.radialMean_def]
        simp only [Complex.ofReal_zero, zero_mul, integral_const, MeasureTheory.probReal_univ,
          one_smul]
        have hφ0 : φ 0 = z₀ := by simp [φ]
        rw [show H 0 = ψ 0 * F ((s : ℂ) * z₀) by simp [H, hφ0], norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          hψ_norm_rpow 0 (mem_closedBall_self zero_le_one)]
        simp
      rw [hrm0, Complex.DiskHardySpace.radialMean_eq_intervalIntegral] at hm
      exact hm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hH_cont
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have htend_int : Tendsto
        (fun r : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖H ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (max M 0) ^ p) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        have hc : ContinuousOn
            (fun t : ℝ ↦ ‖H ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))‖ ^ p)
            (Set.uIcc 0 (2 * Real.pi)) := by
          have hexp_r : Continuous fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) :=
            continuous_const.mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
          refine ((hH_cont.comp hexp_r.continuousOn fun t _ ↦ ?_).norm).rpow_const
            (fun _ _ ↦ Or.inr hp0.le)
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2.le
        exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        filter_upwards with t _
        have hmem : (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2.le
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) ((hM _ hmem).trans (le_max_left M 0)) hp0.le
      · filter_upwards with t _
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
            (𝓝[<] (1 : ℝ)) (𝓝 (Complex.exp (Complex.I * (t : ℂ)))) := by
          have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) :=
            Complex.continuous_ofReal.mul continuous_const
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        have hmem : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        exact (((hH_diff _ hmem).continuousAt.tendsto.comp h1).norm).rpow_const (Or.inr hp0.le)
    have hle_lim : (1 - ‖z₀‖ ^ 2) * ‖F ((s : ℂ) * z₀)‖ ^ p ≤
        (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p :=
      ge_of_tendsto (htend_int.const_mul (2 * Real.pi)⁻¹) (by
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact hmono r hr)
    have heq_mean : (2 * Real.pi)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p =
        Complex.DiskHardySpace.radialMean p F s := by
      rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral]
      congr 1
      have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖H (Complex.exp (Complex.I * (t : ℂ)))‖ ^ p =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖F ((s : ℂ) * φ (Complex.exp (Complex.I * (t : ℂ))))‖ ^ p *
              ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * Complex.exp (Complex.I * (t : ℂ))‖ ^ 2) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hmem : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        dsimp only [H]
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          hψ_norm_rpow _ hmem, mul_comm]
      rw [hcongr]
      have hG_cont : ContinuousOn (fun w : ℂ ↦ ‖F ((s : ℂ) * w)‖ ^ p)
          (Metric.sphere (0 : ℂ) 1) := by
        have hmul_s : Continuous fun w : ℂ ↦ (s : ℂ) * w := continuous_const.mul continuous_id
        refine ((F.continuousOn.comp hmul_s.continuousOn fun w hw ↦ ?_).norm).rpow_const
          (fun _ _ ↦ Or.inr hp0.le)
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, hw, mul_one]
        exact hs1
      exact mobius_angle_integral_eq hz₀_lt hG_cont
    exact hle_lim.trans
      (heq_mean.trans_le (Complex.DiskHardySpace.radialMean_le_norm_rpow F ⟨hs0, hs1⟩))
  have htend_s : Tendsto (fun s : ℝ ↦ (1 - ‖z₀‖ ^ 2) * ‖F ((s : ℂ) * z₀)‖ ^ p)
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 - ‖z₀‖ ^ 2) * ‖F z₀‖ ^ p)) := by
    have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝 z₀) := by
      have hc : Continuous (fun s : ℝ ↦ (s : ℂ) * z₀) :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hF_at : ContinuousAt F z₀ := F.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
    exact ((hF_at.tendsto.comp h1).norm.rpow_const (Or.inr hp0.le)).const_mul (1 - ‖z₀‖ ^ 2)
  exact le_of_tendsto htend_s (by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
    exact hstep_s s hs.1 hs.2)

/-- **Proposition 5.1 (`\label{propzero5}`)**: Let $1 < p < \infty$,
$f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$. If there exists
$z_0 \in \mathbb{D}$ with $q_{n,p}[f, 1](z_0) = 0$, then
$\sqrt{1 - \|q_{n,p}[f, 1] f - 1\|_p^p} \le |z_0|$. -/
theorem sqrt_one_sub_norm_rpow_le_norm_zero {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f : Complex.DiskHardySpace p) (hf : f ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hroot : (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_ne_zero p hf)).eval z₀ = 0) :
    Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_ne_zero p hf)) - constOneLp (ENNReal.ofReal p)‖ ^ p) ≤ ‖z₀‖ := by
  set Q := opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
    (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
    (boundaryLp_ne_zero_of_ne_zero p hf)
  set F : Complex.DiskHardySpace p := polyMulHardy p Q f - constOneHardy p
  have hnorm : ‖F‖ = ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) Q -
      constOneLp (ENNReal.ofReal p)‖ := by
    rw [← (Complex.DiskHardySpace.boundaryLp p).norm_map F, map_sub, boundaryLp_polyMulHardy,
      boundaryLp_constOneHardy]
  have hFz₀ : F z₀ = -1 := by
    simp only [F, Complex.DiskHardySpace.sub_apply, polyMulHardy_apply_of_mem p Q f hz₀,
      constOneHardy_apply_of_mem p hz₀, hroot, zero_mul, zero_sub]
  have hbd := weighted_mobius_eval_bound hp1 F hz₀
  rw [hFz₀, norm_neg, norm_one, Real.one_rpow, mul_one, hnorm] at hbd
  have hsq : 1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) Q -
      constOneLp (ENNReal.ofReal p)‖ ^ p ≤ ‖z₀‖ ^ 2 := by linarith
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg z₀, hsq⟩

/-! ### Section 5.2: Proposition 5.2 (Vanishing of the OPA at $0$) -/

private lemma opa_eq_zero_of_eval_mul_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f : Complex.DiskHardySpace p) (hf : f ≠ 0)
    (h0 : (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_ne_zero p hf)).eval 0 * f 0 = 0) :
    opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_ne_zero p hf) = 0 := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  set f_bd := Complex.DiskHardySpace.boundaryLp p f
  have hf_bd : f_bd ≠ 0 := boundaryLp_ne_zero_of_ne_zero p hf
  set Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f_bd (constOneLp p') hf_bd
  set F : Complex.DiskHardySpace p := polyMulHardy p Q f - constOneHardy p
  have hnorm : ‖F‖ = ‖polyMulLp p' f_bd Q - constOneLp p'‖ := by
    rw [← (Complex.DiskHardySpace.boundaryLp p).norm_map F, map_sub, boundaryLp_polyMulHardy,
      boundaryLp_constOneHardy]
  have hF0 : F 0 = -1 := by
    simp only [F, Complex.DiskHardySpace.sub_apply, polyMulHardy_apply_zero,
      constOneHardy_apply_of_mem p (mem_ball_self zero_lt_one), h0, zero_sub]
  have hge1 : 1 ≤ ‖polyMulLp p' f_bd Q - constOneLp p'‖ := by
    have h := norm_eval_zero_le_norm p F
    rw [hF0, norm_neg, norm_one, hnorm] at h
    exact h
  have hle1 : ‖polyMulLp p' f_bd Q - constOneLp p'‖ ≤ 1 := by
    have h := norm_opa_sub_le_norm (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f_bd
      (constOneLp p') hf_bd
    rwa [norm_constOneLp p'] at h
  have heq1 : ‖polyMulLp p' f_bd Q - constOneLp p'‖ = 1 := le_antisymm hle1 hge1
  rw [opa_eq_iff, isOPA_iff_forall_le]
  refine ⟨Submodule.zero_mem _, fun q hq ↦ ?_⟩
  rw [map_zero, zero_sub, norm_neg, norm_constOneLp p']
  exact heq1.symm.trans_le
    (opa_norm_le (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n f_bd (constOneLp p') hf_bd hq)

/-- **Proposition 5.2 (`\label{propzero}`)**: For $1 < p < \infty$,
$f \in H^p(\mathbb{D}) \setminus \{0\}$, and $n \in \mathbb{N}$, the conditions
(i) $f(0) = 0$, (ii) $q_{n,p}[f, 1] \equiv 0$, and (iii) $q_{n,p}[f, 1](0) = 0$ are equivalent. -/
theorem eval_zero_eq_zero_tfae {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f : Complex.DiskHardySpace p) (hf : f ≠ 0) :
    List.TFAE [
      f 0 = 0,
      opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_ne_zero p hf) = 0,
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_ne_zero p hf)).eval 0 = 0] := by
  tfae_have 1 → 2 := fun hf0 ↦
    opa_eq_zero_of_eval_mul_eq_zero hp1 n f hf (by rw [hf0, mul_zero])
  tfae_have 2 → 3 := fun hQ ↦ by rw [hQ, Polynomial.eval_zero]
  tfae_have 3 → 1 := fun hQ0 ↦ by
    have hQ : opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_ne_zero p hf) = 0 :=
      opa_eq_zero_of_eval_mul_eq_zero hp1 n f hf (by rw [hQ0, zero_mul])
    have horth := (eq_opa_iff_integral_eq_zero hp1 n (Complex.DiskHardySpace.boundaryLp p f)
      (constOneLp (ENNReal.ofReal p)) (boundaryLp_ne_zero_of_ne_zero p hf)
      (Submodule.zero_mem (polySubspace n))).mpr hQ.symm 0 (Nat.zero_le n)
    have hneg_int : ∫ θ, star ((Complex.DiskHardySpace.boundaryLp p f :
        AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure = 0 := by
      have heq : ∫ θ, ((‖(polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) 0 -
          constOneLp (ENNReal.ofReal p) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 1) : ℝ) : ℂ) *
          complexSgn ((polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) 0 -
            constOneLp (ENNReal.ofReal p) : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 0) * star ((Complex.DiskHardySpace.boundaryLp p f :
            AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure =
          -∫ θ, star ((Complex.DiskHardySpace.boundaryLp p f :
            AddCircle (1 : ℝ) → ℂ) θ) ∂circleMeasure := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) circleMeasure,
          constOneLp_ae_eq (ENNReal.ofReal p)] with θ hz h1
        have hval : (polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) 0 -
            constOneLp (ENNReal.ofReal p) : AddCircle (1 : ℝ) → ℂ) θ = -1 := by
          rw [Pi.sub_apply, map_zero, hz, h1]
          simp
        rw [hval, norm_neg, norm_one, Real.one_rpow, Complex.ofReal_one, one_mul,
          complexSgn_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), norm_neg, norm_one,
          Complex.ofReal_one, div_one, pow_zero, star_one, mul_one, neg_one_mul]
      rw [heq, neg_eq_zero] at horth
      exact horth
    rw [eval_zero_eq_integral_boundaryLp p f]
    have hconj : star (∫ θ, (Complex.DiskHardySpace.boundaryLp p f :
        AddCircle (1 : ℝ) → ℂ) θ ∂circleMeasure) = 0 := by
      simpa [Complex.star_def, integral_conj] using hneg_int
    exact star_eq_zero.mp hconj
  tfae_finish

/-- Equivalence $q_{n,p}[f, 1] = 0 \iff f(0) = 0$ from Proposition 5.2. -/
theorem opa_eq_zero_iff_eval_zero_eq_zero {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f : Complex.DiskHardySpace p) (hf : f ≠ 0) :
    opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_ne_zero p hf) = 0 ↔ f 0 = 0 :=
  ((eval_zero_eq_zero_tfae hp1 n f hf).out 2 1)

/-- Equivalence $q_{n,p}[f, 1](0) = 0 \iff f(0) = 0$ from Proposition 5.2. -/
theorem opa_eval_zero_eq_zero_iff {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ)
    (f : Complex.DiskHardySpace p) (hf : f ≠ 0) :
    (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_ne_zero p hf)).eval 0 = 0 ↔ f 0 = 0 :=
  ((eval_zero_eq_zero_tfae hp1 n f hf).out 3 1)

/-! ### Section 5.3: Theorem 5.3 (Uniform Zero-Free Disk for All Degrees) -/

/-- The radius $\sqrt{1 - \|q_{0,p}[f, 1] f - 1\|_p^p}$ in Theorem 5.3 is strictly positive
whenever $f \in H^p(\mathbb{D})$ satisfies $f(0) \neq 0$. -/
theorem sqrt_one_sub_norm_opa_zero_pos {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0) :
    0 < Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, Complex.DiskHardySpace.zero_apply])
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  set f_bd := Complex.DiskHardySpace.boundaryLp p f
  have hf_bd : f_bd ≠ 0 := boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0
  set q₀ := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0 f_bd (constOneLp p') hf_bd
  have hle1 : ‖polyMulLp p' f_bd q₀ - constOneLp p'‖ ≤ 1 := by
    have h := norm_opa_sub_le_norm (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0 f_bd
      (constOneLp p') hf_bd
    rwa [norm_constOneLp p'] at h
  have hlt1 : ‖polyMulLp p' f_bd q₀ - constOneLp p'‖ < 1 := by
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    have hq₀0 : q₀ = 0 := by
      rw [opa_eq_iff, isOPA_iff_forall_le]
      refine ⟨Submodule.zero_mem _, fun q hq ↦ ?_⟩
      rw [map_zero, zero_sub, norm_neg, norm_constOneLp p']
      exact heq.symm.trans_le
        (opa_norm_le (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0 f_bd (constOneLp p') hf_bd hq)
    exact hf0 ((opa_eq_zero_iff_eval_zero_eq_zero hp1 0 f hf).mp hq₀0)
  have hrpow : ‖polyMulLp p' f_bd q₀ - constOneLp p'‖ ^ p < 1 := by
    simpa [Real.one_rpow] using Real.rpow_lt_rpow (norm_nonneg _) hlt1 hp0
  exact Real.sqrt_pos.mpr (sub_pos.mpr hrpow)

/-- **Theorem 5.3 (`\label{main}`)**: Let $1 < p < \infty$, $f \in H^p(\mathbb{D})$ with
$f(0) \neq 0$, and $n \in \mathbb{N}$. Then $q_{n,p}[f, 1]$ is zero-free in the open disk
$|z| < \sqrt{1 - \|q_{0,p}[f, 1] f - 1\|_p^p}$. -/
theorem opa_zeroFree_ball_sqrt_one_sub_norm_opa_zero {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0) (n : ℕ) :
    ZeroFreeOn (Metric.ball (0 : ℂ) (Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p)
      (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p)))
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) := by
  have hp0 : 0 < p := by linarith
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, Complex.DiskHardySpace.zero_apply])
  rw [zeroFreeOn_iff]
  intro z hz hroot
  rw [mem_ball_zero_iff] at hz
  have hR_le : Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith [Real.rpow_nonneg (norm_nonneg (polyMulLp (ENNReal.ofReal p)
      (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p))) p]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_lt_of_le hz hR_le)
  have h51 := sqrt_one_sub_norm_rpow_le_norm_zero hp1 n f hf hz_ball hroot
  have hmono := norm_opa_sub_mono (one_lt_ofReal hp1) ENNReal.ofReal_ne_top (Nat.zero_le n)
    (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
    (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)
  have hrpow : ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p ≤
      ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hmono hp0.le
  have hsq_le : Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 0
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p) ≤
      Real.sqrt (1 - ‖polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f)
      (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)) -
      constOneLp (ENNReal.ofReal p)‖ ^ p) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-! ### Section 5.4: Proposition 5.4 (Reduction of the Infimal Zero Modulus to Degree $1$) -/

/-- The set $E_n$ of moduli $|z|$ of zeros $z \in \mathbb{C}$ of $q_{n,p}[f, 1]$ as $f$ ranges
over $H^p(\mathbb{D})$ with $f(0) \neq 0$. -/
def opaZeroModuli (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (z : ℂ) (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0),
    r = ‖z‖ ∧
    (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)).eval z = 0}

/-- Membership characterization for `opaZeroModuli`. -/
@[simp]
theorem mem_opaZeroModuli_iff (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ) (r : ℝ) :
    r ∈ opaZeroModuli p hp1 n ↔
      ∃ (z : ℂ) (f : Complex.DiskHardySpace p) (hf0 : f 0 ≠ 0),
        r = ‖z‖ ∧
        (opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
          (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
          (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)).eval z = 0 :=
  Iff.rfl

/-- The infimal modulus $M_n = \inf E_n$ of zeros of degree-$n$ OPAs over $f \in H^p(\mathbb{D})$
with $f(0) \neq 0$. -/
noncomputable def infZeroModulus (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ) : ℝ :=
  sInf (opaZeroModuli p hp1 n)

/-- Definitional formula for `infZeroModulus`. -/
theorem infZeroModulus_def (p : ℝ) [Fact (1 ≤ p)] (hp1 : 1 < p) (n : ℕ) :
    infZeroModulus p hp1 n = sInf (opaZeroModuli p hp1 n) := by
  simp only [infZeroModulus]

/-- For every $1 < p < \infty$ and $n \ge 1$, the set $E_n$ of OPA zero moduli is nonempty. -/
theorem opaZeroModuli_nonempty {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    (opaZeroModuli p hp1 n).Nonempty := by
  have hp0 : 0 < p := by linarith
  let g : ℂ → ℂ := fun z ↦ (1 - (1 / 2 : ℂ) * z ^ n)⁻¹
  have hden_ge : ∀ z ∈ ball (0 : ℂ) 1, (1 / 2 : ℝ) ≤ ‖1 - (1 / 2 : ℂ) * z ^ n‖ := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpow : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    have hmul : ‖(1 / 2 : ℂ) * z ^ n‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      linarith
    have hrev := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * z ^ n)
    rw [norm_one] at hrev
    linarith
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - (1 / 2 : ℂ) * z ^ n ≠ 0 := fun z hz h0 ↦ by
    have h := hden_ge z hz
    rw [h0, norm_zero] at h
    norm_num at h
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := fun z hz ↦ by
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (1 / 2 : ℂ) * w ^ n) z :=
      (differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const (1 / 2 : ℂ)).mul (differentiableAt_id.pow n))
    exact (h1.inv (hden_ne z hz)).differentiableWithinAt
  have hg_bdd : Complex.DiskHardySpace.SatisfiesHardyBound p g := by
    refine ⟨2 ^ p, fun r hr ↦ ?_⟩
    have hprob : IsProbabilityMeasure PolydiscHardyCore.unitCircleMeasure :=
      isProbabilityMeasure_circleMeasure
    rw [Complex.DiskHardySpace.radialMean_def]
    have hle : ∀ θ : AddCircle (1 : ℝ),
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p ≤ 2 ^ p := fun θ ↦ by
      have hmem : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr.2
      have hgnorm : ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ≤ 2 := by
        dsimp only [g]
        rw [norm_inv]
        have h := hden_ge _ hmem
        have hpos : 0 < ‖1 - (1 / 2 : ℂ) * ((r : ℂ) * PolydiscHardyCore.circleChar θ) ^ n‖ :=
          by linarith
        rw [inv_le_iff_one_le_mul₀ hpos]
        linarith
      exact Real.rpow_le_rpow (norm_nonneg _) hgnorm hp0.le
    calc
      ∫ θ, ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure
          ≤ ∫ _ : AddCircle (1 : ℝ), (2 : ℝ) ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
                Real.rpow_nonneg (norm_nonneg _) p) (integrable_const _)
              (Eventually.of_forall hle)
      _ = 2 ^ p := by simp [MeasureTheory.probReal_univ]
  let f : Complex.DiskHardySpace p :=
    Complex.DiskHardySpace.mkOfDifferentiableOn g hg_diff hg_bdd
  have hf0 : f 0 ≠ 0 := by
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hg_diff hg_bdd
      (mem_ball_self zero_lt_one)]
    simp [g, zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
  let Q : ℂ[X] := 1 - Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ n
  have hQ_mem : Q ∈ polySubspace n := by
    rw [mem_polySubspace_iff_natDegree]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hQf_hardy : polyMulHardy p Q f = constOneHardy p := by
    ext z hz
    rw [polyMulHardy_apply_of_mem p Q f hz, constOneHardy_apply_of_mem p hz,
      Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hg_diff hg_bdd hz]
    simp only [Q, g, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_inv_cancel₀ (hden_ne z hz)
  have hQf_bd : polyMulLp (ENNReal.ofReal p) (Complex.DiskHardySpace.boundaryLp p f) Q =
      constOneLp (ENNReal.ofReal p) := by
    have h := congrArg (Complex.DiskHardySpace.boundaryLp p) hQf_hardy
    rwa [boundaryLp_polyMulHardy, boundaryLp_constOneHardy] at h
  have hopa_eq : opa (ENNReal.ofReal p) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp (ENNReal.ofReal p))
      (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0) = Q := by
    rw [opa_eq_iff, isOPA_iff_forall_le]
    refine ⟨hQ_mem, fun q _ ↦ ?_⟩
    rw [hQf_bd, sub_self, norm_zero]
    exact norm_nonneg _
  let z₀ : ℂ := ((2 : ℝ) ^ (1 / (n : ℝ)) : ℝ)
  have hz₀_pow : z₀ ^ n = 2 := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hreal : ((2 : ℝ) ^ (1 / (n : ℝ))) ^ n = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        one_div_mul_cancel hnR, Real.rpow_one]
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simpa [z₀] using this
  have hroot : Q.eval z₀ = 0 := by
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hz₀_pow]
    norm_num
  refine ⟨‖z₀‖, z₀, f, hf0, rfl, ?_⟩
  rw [hopa_eq]
  exact hroot

/-- Inclusion $E_n \subseteq E_1$ of OPA zero moduli for all $n \ge 1$ (Proposition 5.4). -/
theorem opaZeroModuli_subset_one {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    opaZeroModuli p hp1 n ⊆ opaZeroModuli p hp1 1 := by
  rintro r ⟨z₀, f, hf0, rfl, hroot⟩
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, Complex.DiskHardySpace.zero_apply])
  set Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
    (Complex.DiskHardySpace.boundaryLp p f) (constOneLp p')
    (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0)
  have hQ0_ne : Q.eval 0 ≠ 0 := fun h ↦
    hf0 ((opa_eval_zero_eq_zero_iff hp1 n f hf).mp h)
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0_ne (by rw [h, Polynomial.eval_zero])
  obtain ⟨r_poly, hQ_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hr_ne : r_poly ≠ 0 := fun h ↦ hQ_ne (by rw [hQ_fac, h, mul_zero])
  have hr_deg : r_poly.natDegree ≤ n - 1 := by
    have hQ_deg : Q.natDegree ≤ n := mem_polySubspace_iff_natDegree.mp
      (opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
        (Complex.DiskHardySpace.boundaryLp p f) (constOneLp p')
        (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0))
    have hmul_deg :
        Q.natDegree = (Polynomial.X - Polynomial.C z₀).natDegree + r_poly.natDegree := by
      rw [hQ_fac]
      exact Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hr_ne
    rw [Polynomial.natDegree_X_sub_C] at hmul_deg
    omega
  let h : Complex.DiskHardySpace p := polyMulHardy p r_poly f
  have hr0_ne : r_poly.eval 0 ≠ 0 := by
    intro hr0
    apply hQ0_ne
    rw [hQ_fac, Polynomial.eval_mul, hr0, mul_zero]
  have hh0 : h 0 ≠ 0 := by
    rw [show h 0 = r_poly.eval 0 * f 0 from polyMulHardy_apply_zero p r_poly f]
    exact mul_ne_zero hr0_ne hf0
  have hlin_mem : Polynomial.X - Polynomial.C z₀ ∈ polySubspace 1 := by
    rw [mem_polySubspace_iff_natDegree, Polynomial.natDegree_X_sub_C]
  have hopa1 : opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (Complex.DiskHardySpace.boundaryLp p h) (constOneLp p')
      (boundaryLp_ne_zero_of_eval_zero_ne_zero p hh0) = Polynomial.X - Polynomial.C z₀ := by
    rw [opa_eq_iff, isOPA_iff_forall_le]
    refine ⟨hlin_mem, fun q hq ↦ ?_⟩
    have hqr_mem : q * r_poly ∈ polySubspace n := by
      rw [mem_polySubspace_iff_natDegree] at hq ⊢
      have hle := Polynomial.natDegree_mul_le (p := q) (q := r_poly)
      omega
    have hmul_h : ∀ u : ℂ[X],
        polyMulLp p' (Complex.DiskHardySpace.boundaryLp p h) u =
          polyMulLp p' (Complex.DiskHardySpace.boundaryLp p f) (u * r_poly) := fun u ↦ by
      rw [show Complex.DiskHardySpace.boundaryLp p h =
          polyMulLp p' (Complex.DiskHardySpace.boundaryLp p f) r_poly from
        boundaryLp_polyMulHardy p r_poly f, ← polyMulLp_mul]
    rw [hmul_h (Polynomial.X - Polynomial.C z₀), hmul_h q, ← hQ_fac]
    exact opa_norm_le (one_lt_ofReal hp1) ENNReal.ofReal_ne_top n
      (Complex.DiskHardySpace.boundaryLp p f) (constOneLp p')
      (boundaryLp_ne_zero_of_eval_zero_ne_zero p hf0) hqr_mem
  refine ⟨z₀, h, hh0, rfl, ?_⟩
  rw [hopa1]
  simp

/-- **Proposition 5.4 (`\label{lem}`)**: For $1 < p < \infty$ and every $n \ge 1$, the infimal
zero modulus satisfies $M_1 \le M_n$. -/
theorem infZeroModulus_one_le {p : ℝ} [Fact (1 ≤ p)] (hp1 : 1 < p) {n : ℕ} (hn : 1 ≤ n) :
    infZeroModulus p hp1 1 ≤ infZeroModulus p hp1 n := by
  rw [infZeroModulus_def, infZeroModulus_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (opaZeroModuli_nonempty hp1 hn) (opaZeroModuli_subset_one hp1 hn)
  rintro r ⟨z, _, _, rfl, _⟩
  exact norm_nonneg z


end Papers.arxiv_2112_14002
