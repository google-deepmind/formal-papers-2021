module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.CellConvergenceTaylorSymm

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete–Continuous Residual (lines 573–595) and Uniform `O(1/N)` $C^m$ Bounds

Expresses the splitting consistency residual `discContResidual v σ hσ c N` between the continuous
cell corrector $\chi_c$ (`continuousCellCorrector`) and the discrete one-step flow operator
`flowOp2D v σ (1 / N)` as a fourth-order Taylor integral remainder
(`discContResidual_eq_taylor_integral`) using `integral_stepDiffFun_odd_deriv_eq_zero` and
`integral_stepDiffFun_deriv2_eq_two_kolmogorovOp`, and establishes spatial zero mean
(`isMeanZeroSpace_discContResidual`), smoothness (`isSmoothSpaceTime_discContResidual`), and
uniform-in-`(N, q)` $O(1/N)$ derivative bounds (`norm_iteratedFDeriv_discContResidual_lift_le`),
supporting Section 4.3 (`sec:ConvergenceDiscreteProblem`, Theorem 4.6 `thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».VelocityField.toGeneralVelocityField_val`,
  `Papers.«arxiv-2106.00953».discContResidual`,
  `Papers.«arxiv-2106.00953».discContResidual_apply`,
  `Papers.«arxiv-2106.00953».one_div_N_mul_discContResidual`
* `Papers.«arxiv-2106.00953».isMeanZeroSpace_discContResidual`,
  `Papers.«arxiv-2106.00953».discContResidual_eq_taylor_integral`
* `Papers.«arxiv-2106.00953».isSmoothSpaceTime_discContResidual`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_discContResidual_lift_le`

## Source correspondence

* Compiled source `TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`),
  Section 4.3 (`sec:ConvergenceDiscreteProblem`), consistency bounds (lines 573–609).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

section ResidualBounds

/-- Consistency residual `(573)`–`(585)` between the continuous cell corrector $\chi_c$ and the
discrete one-step operator `(I - I_{1/N})`, shifted so that
`(χ_c - w_{c,N}) = discreteCell2D v σ N (discContResidual v σ hσ c N)`. -/
def discContResidual (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0) (c : Fin 2) (N : ℕ)
    (q : SpaceTimeTorus 2) : ℝ :=
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  let p : SpaceTimeTorus 2 := (q.1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), q.2)
  (N : ℝ) * (χ p - flowOp2D v σ (1 / (N : ℝ)) χ p) - v.val c q

/-- Pointwise evaluation of `discContResidual`. -/
@[simp] theorem discContResidual_apply (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0) (c : Fin 2)
    (N : ℕ) (q : SpaceTimeTorus 2) :
    discContResidual v σ hσ c N q =
      let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
      let p : SpaceTimeTorus 2 := (q.1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), q.2)
      (N : ℝ) * (χ p - flowOp2D v σ (1 / (N : ℝ)) χ p) - v.val c q := by
  rfl

/-- Exact algebraic form `(1/N) * discContResidual ... (p.1 + 1/(2N), p.2)` needed for `(490)`. -/
theorem one_div_N_mul_discContResidual (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0) (c : Fin 2)
    {N : ℕ} (hN : 0 < N) (p : SpaceTimeTorus 2) :
    let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
    (1 / (N : ℝ)) * discContResidual v σ hσ c N
        (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) =
      (χ p - flowOp2D v σ (1 / (N : ℝ)) χ p) -
        (1 / (N : ℝ)) * v.val c (p.1 + ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle), p.2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [discContResidual_apply]
  dsimp only
  simp only [add_sub_cancel_right]
  field_simp [hN0]

/-- Spatial zero-mean property of `discContResidual`. -/
theorem isMeanZeroSpace_discContResidual (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0) (c : Fin 2)
    (N : ℕ) : IsMeanZeroSpace 2 (discContResidual v σ hσ c N) := by
  rw [isMeanZeroSpace_iff]
  intro τ
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  have hχ_mean : IsMeanZeroSpace 2 χ := continuousCellCorrector_meanZero _ σ hσ c
  obtain ⟨Mχ, _, hMχ⟩ := hχ_sm.exists_abs_le
  let τ' : UnitAddCircle := τ - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)
  have hfl_sm : StronglyMeasurable (flowOp2D v σ (1 / (N : ℝ)) χ) := by
    rw [flowOp2D_def]
    exact hχ_sm.measurable.stronglyMeasurable.integral_kernel
  have hfl_bd : ∀ p, |flowOp2D v σ (1 / (N : ℝ)) χ p| ≤ Mχ := fun p ↦ by
    rw [flowOp2D_apply]
    refine abs_integral_le_integral_abs.trans ?_
    have hint : Integrable χ (spaceTimeStepKernel2D v σ (1 / (N : ℝ)) p) :=
      .of_bound hχ_sm.measurable.aestronglyMeasurable Mχ (Eventually.of_forall fun q ↦ by
        simpa only [Real.norm_eq_abs] using hMχ q)
    simpa [measure_univ] using integral_mono hint.abs (integrable_const Mχ) fun q ↦ hMχ q
  have hi_χ : Integrable (fun x : UnitAddTorus (Fin 2) ↦ χ (τ', x)) volume :=
    (hχ_sm.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi_fl : Integrable (fun x : UnitAddTorus (Fin 2) ↦
      flowOp2D v σ (1 / (N : ℝ)) χ (τ', x)) volume :=
    .of_bound (hfl_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      Mχ (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hfl_bd (τ', x))
  have hi_v : Integrable (fun x : UnitAddTorus (Fin 2) ↦ v.val c (τ, x)) volume :=
    ((v.smooth c).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfl_mean : ∫ x : UnitAddTorus (Fin 2), flowOp2D v σ (1 / (N : ℝ)) χ (τ', x) = 0 := by
    have hstep : ∀ x : UnitAddTorus (Fin 2), flowOp2D v σ (1 / (N : ℝ)) χ (τ', x) =
        ∫ y : UnitAddTorus (Fin 2), χ (τ' + ((1 / (N : ℝ) : ℝ) : UnitAddCircle), y)
          ∂(stepKernel2D v σ (1 / (N : ℝ)) τ' x) := fun x ↦
      flowOp2D_eq_integral_stepKernel2D v σ (1 / (N : ℝ)) hχ_sm.measurable.stronglyMeasurable
        hMχ τ' x
    simp_rw [hstep]
    have hinv := (stepKernel2D_invariant_volume v σ (1 / (N : ℝ)) τ').def
    have hcomp : (stepKernel2D v σ (1 / (N : ℝ)) τ' ∘ₖ
        Kernel.const Unit (volume : Measure (UnitAddTorus (Fin 2)))) () = volume := by
      rw [Kernel.comp_const, Kernel.const_apply, hinv]
    have hint_y : Integrable (fun y : UnitAddTorus (Fin 2) ↦
        χ (τ' + ((1 / (N : ℝ) : ℝ) : UnitAddCircle), y))
        ((stepKernel2D v σ (1 / (N : ℝ)) τ' ∘ₖ Kernel.const Unit volume) ()) := by
      rw [hcomp]
      exact (hχ_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have heq := (Kernel.integral_comp hint_y).symm
    simp only [Kernel.const_apply, hcomp] at heq
    rw [heq]
    exact isMeanZeroSpace_iff.mp hχ_mean _
  have hsub1 : (fun x : UnitAddTorus (Fin 2) ↦ discContResidual v σ hσ c N (τ, x)) =
      fun x ↦ (N : ℝ) * (χ (τ', x) - flowOp2D v σ (1 / (N : ℝ)) χ (τ', x)) - v.val c (τ, x) :=
    rfl
  have heq_sub2 : (fun x : UnitAddTorus (Fin 2) ↦ χ (τ', x)) -
      (fun x : UnitAddTorus (Fin 2) ↦ flowOp2D v σ (1 / (N : ℝ)) χ (τ', x)) =
      fun x ↦ χ (τ', x) - flowOp2D v σ (1 / (N : ℝ)) χ (τ', x) :=
    funext fun x ↦ Pi.sub_apply _ _ x
  have hdiff_int : Integrable
      (fun x : UnitAddTorus (Fin 2) ↦ χ (τ', x) - flowOp2D v σ (1 / (N : ℝ)) χ (τ', x))
      volume := by
    rw [← heq_sub2]
    exact hi_χ.sub hi_fl
  have hmul_int : Integrable (fun x : UnitAddTorus (Fin 2) ↦
      (N : ℝ) * (χ (τ', x) - flowOp2D v σ (1 / (N : ℝ)) χ (τ', x))) volume :=
    hdiff_int.const_mul (N : ℝ)
  have hs1 := integral_sub hmul_int hi_v
  have hs2 := integral_sub hi_χ hi_fl
  rw [hsub1, hs1, integral_const_mul, hs2, isMeanZeroSpace_iff.mp hχ_mean τ', hfl_mean, sub_self,
    mul_zero, isMeanZeroSpace_iff.mp (v.meanZero c) τ, sub_zero]

/-- Component equality between `v.toGeneralVelocityField.val` and `v.val`. -/
theorem VelocityField.toGeneralVelocityField_val (v : VelocityField 2) (c : Fin 2)
    (p : SpaceTimeTorus 2) :
    v.toGeneralVelocityField.val c p = v.val c p := by
  have hsin_per : Function.Periodic (fun u : ℝ ↦ Real.sin (2 * Real.pi * u)) 1 := fun u ↦ by
    dsimp only
    have h : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi]
  let g : UnitAddCircle → ℝ := Function.Periodic.lift hsin_per
  have proof_aux : ∀ k : Fin 2, v.toGeneralVelocityField.val k p = v.val k p := by
    intro k
    let f : SpaceTimeTorus 2 → ℝ := fun q ↦ g (q.2 k - p.2 k)
    have htau : partialTau f p = 0 := by
      have hc : (fun s : ℝ ↦ f (p.1 + (s : UnitAddCircle), p.2)) = fun _ ↦ f p :=
        funext fun _ ↦ rfl
      rw [partialTau_apply, hc, deriv_const]
    have hspace_ne : ∀ j : Fin 2, j ≠ k → partialSpace j f p = 0 := fun j hj ↦ by
      have hc : (fun s : ℝ ↦ f (p.1, fun i ↦ p.2 i + if i = j then (s : UnitAddCircle) else 0)) =
          fun _ ↦ f p := funext fun _ ↦ by
        simp [f, hj.symm]
      rw [partialSpace_apply, hc, deriv_const]
    have hspace_eq : partialSpace k f p = 2 * Real.pi := by
      have hfun : (fun s : ℝ ↦ f (p.1, fun i ↦ p.2 i + if i = k then (s : UnitAddCircle) else 0)) =
          fun s : ℝ ↦ Real.sin (2 * Real.pi * s) := funext fun s ↦ by
        simp only [f, ↓reduceIte, add_sub_cancel_left]
        exact Function.Periodic.lift_coe hsin_per s
      rw [partialSpace_apply, hfun]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 := by
        have hlin := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)
        simpa only [mul_one] using hlin.sin
      rw [hd.deriv]
      simp
    have hkol := kolmogorovOp_eq_sum_splitOps v 0 f p
    rw [kolmogorovOp_apply, splitOp1_apply, splitOp2_apply, splitOp3_apply, splitOp4_apply] at hkol
    by_cases hk0 : k = 0
    · subst hk0
      have h1 := hspace_ne 1 (by decide)
      simp only [Fin.sum_univ_two, Fin.isValue, htau, hspace_eq, h1, mul_zero, add_zero, zero_add,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at hkol
      exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hkol
    · have hk1 : k = 1 := Fin.ext (by have := k.isLt; have := Fin.val_ne_of_ne hk0; omega)
      subst hk1
      have h0 := hspace_ne 0 (by decide)
      simp only [Fin.sum_univ_two, Fin.isValue, htau, hspace_eq, h0, mul_zero, add_zero, zero_add,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul] at hkol
      exact mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hkol
  exact proof_aux c

private lemma inv_sqrt_nat_props {N : ℕ} (hN : 0 < N) :
    0 < 1 / Real.sqrt (N : ℝ) ∧ 1 / Real.sqrt (N : ℝ) ≤ 1 ∧
      (1 / Real.sqrt (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact ⟨by positivity,
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr hN1) (Real.sqrt_nonneg _),
    by rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]⟩

/-- Fourth-order Taylor integral remainder identity for `liftFun2 (discContResidual v σ hσ c N)`.
-/
theorem discContResidual_eq_taylor_integral (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) {N : ℕ} (hN : 0 < N) (q : STVec) :
    let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
    let h := 1 / Real.sqrt (N : ℝ)
    liftFun2 (discContResidual v σ hσ c N) q =
      -((N : ℝ) / 6) * ∫ ζ : Fin 2 → ℝ,
        (∫ s in (0 : ℝ)..h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s)
        ∂stdGaussian2D := by
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  let h : ℝ := 1 / Real.sqrt (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := (inv_sqrt_nat_props hN).1
  have hh_le1 : h ≤ 1 := (inv_sqrt_nat_props hN).2.1
  have hh_sq : h ^ 2 = 1 / (N : ℝ) := (inv_sqrt_nat_props hN).2.2
  have hh_half : h ^ 2 / 2 = 1 / (2 * (N : ℝ)) := by rw [hh_sq]; ring
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  obtain ⟨Mχ, _, hMχ⟩ := hχ_sm.exists_abs_le
  have hfl : flowOp2D v σ (1 / (N : ℝ)) χ
      (((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)),
        (spaceTimeLift q.1 q.2).2) =
      ∫ ζ : Fin 2 → ℝ, liftFun2 χ (stepPath1 v σ q ζ h) ∂stdGaussian2D := by
    rw [flowOp2D_eq_integral_stepKernel2D v σ (1 / (N : ℝ))
        hχ_sm.measurable.stronglyMeasurable hMχ,
      stepKernel2D_apply]
    have hfm : Measurable (fun ζ : Fin 2 → ℝ ↦
        torusStepDet2D v (1 / (N : ℝ))
          ((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle))
          (spaceTimeLift q.1 q.2).2 +
          fun i ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * ζ i : ℝ) : UnitAddCircle)) :=
      measurable_const.add (measurable_pi_iff.mpr fun i ↦ AddCircle.measurable_mk'.comp
        (measurable_const.mul (measurable_pi_apply i)))
    have hχ_slice : AEStronglyMeasurable (fun y : UnitAddTorus (Fin 2) ↦
        χ (((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)) +
          ((1 / (N : ℝ) : ℝ) : UnitAddCircle), y))
        (stdGaussian2D.map fun ζ : Fin 2 → ℝ ↦
          torusStepDet2D v (1 / (N : ℝ))
            ((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle))
            (spaceTimeLift q.1 q.2).2 +
            fun i ↦ ((σ * Real.sqrt (1 / (N : ℝ)) * ζ i : ℝ) : UnitAddCircle)) :=
      ((hχ_sm.continuous.comp
        (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    rw [integral_map hfm.aemeasurable hχ_slice]
    refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
    have hsqrt : Real.sqrt (1 / (N : ℝ)) = h := by
      dsimp only [h]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hτ1 : ((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)) +
        ((1 / (N : ℝ) : ℝ) : UnitAddCircle) = ((q.1 + h ^ 2 / 2 : ℝ) : UnitAddCircle) := by
      rw [spaceTimeLift_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
      congr 1; rw [← hh_half, ← hh_sq]; ring
    have hτ0 : (spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle) =
        ((q.1 - h ^ 2 / 2 : ℝ) : UnitAddCircle) := by
      rw [spaceTimeLift_apply, ← QuotientAddGroup.mk_sub, hh_half]
    have hdet := torusStepDet2D_coe v (1 / (N : ℝ)) (q.1 - h ^ 2 / 2) q.2
    have hsub_sp : (spaceTimeLift q.1 q.2).2 = fun i ↦ (q.2 i : UnitAddCircle) := by
      rw [spaceTimeLift_apply]
    rw [hτ1, hτ0, hsub_sp, hdet, hsqrt]
    simp only [liftFun2_apply, spaceTimeLift_apply, stepPath1_apply, ← hh_sq]
    refine congrArg χ (Prod.ext rfl (funext fun i ↦ ?_))
    dsimp only
    simp [QuotientAddGroup.mk_add]
  have hχp : χ (((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)),
      (spaceTimeLift q.1 q.2).2) = liftFun2 χ (stepPath2 q h) := by
    simp only [liftFun2_apply, spaceTimeLift_apply, stepPath2_apply, ← QuotientAddGroup.mk_sub,
      hh_half]
  have h1_int :
      Integrable (fun ζ : Fin 2 → ℝ ↦ liftFun2 χ (stepPath1 v σ q ζ h)) stdGaussian2D := by
    have hζ_cont : Continuous fun ζ : Fin 2 → ℝ ↦ stepPath1 v σ q ζ h := by
      simp_rw [stepPath1_eq]
      exact (continuous_const.add continuous_const).add
        (continuous_const.prodMk (continuous_id.const_smul (σ * h)))
    refine .of_bound
      ((contDiff_liftFun2 hχ_sm).continuous.comp hζ_cont).measurable.aestronglyMeasurable Mχ
      (Eventually.of_forall fun ζ ↦ by rw [Real.norm_eq_abs, liftFun2_apply]; exact hMχ _)
  have hlhs_eq : liftFun2 (discContResidual v σ hσ c N) q =
      -(N : ℝ) * (∫ ζ : Fin 2 → ℝ, stepDiffFun v σ χ q ζ h ∂stdGaussian2D) -
        liftFun2 (v.val c) q := by
    rw [liftFun2_apply, discContResidual_apply]
    change (N : ℝ) * (χ (((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)),
          (spaceTimeLift q.1 q.2).2) -
        flowOp2D v σ (1 / (N : ℝ)) χ
          (((spaceTimeLift q.1 q.2).1 - ((1 / (2 * (N : ℝ)) : ℝ) : UnitAddCircle)),
            (spaceTimeLift q.1 q.2).2)) -
        v.val c (spaceTimeLift q.1 q.2) = _
    have hsub_int2 := integral_sub (integrable_const (liftFun2 χ (stepPath2 q h))) h1_int
    have hc_int : liftFun2 χ (stepPath2 q h) =
        ∫ _ : Fin 2 → ℝ, liftFun2 χ (stepPath2 q h) ∂stdGaussian2D := by
      rw [integral_const, probReal_univ, one_smul]
    have hneg : (fun ζ : Fin 2 → ℝ ↦ liftFun2 χ (stepPath2 q h) -
        liftFun2 χ (stepPath1 v σ q ζ h)) =
        fun ζ ↦ -stepDiffFun v σ χ q ζ h := funext fun ζ ↦ by
      rw [stepDiffFun_apply]; ring
    rw [hχp, hfl]
    conv_lhs => rw [hc_int, ← hsub_int2, hneg, integral_neg]
    rw [← liftFun2_apply (v.val c) q]
    ring
  have hcd_s : ∀ ζ : Fin 2 → ℝ, ContDiff ℝ ∞ (fun s : ℝ ↦ stepDiffFun v σ χ q ζ s) := fun ζ ↦
    (contDiff_stepDiffFun_joint v σ hχ_sm ζ).comp (contDiff_const.prodMk contDiff_id)
  have htay : ∀ ζ : Fin 2 → ℝ, stepDiffFun v σ χ q ζ h =
      h * iteratedDeriv 1 (stepDiffFun v σ χ q ζ) 0 +
      (h ^ 2 / 2) * iteratedDeriv 2 (stepDiffFun v σ χ q ζ) 0 +
      (h ^ 3 / 6) * iteratedDeriv 3 (stepDiffFun v σ χ q ζ) 0 +
      (1 / 6 : ℝ) * ∫ s in (0 : ℝ)..h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s :=
    fun ζ ↦ by
      have hcd4 : ContDiffOn ℝ ((3 + 1 : ℕ) : ℕ∞ω) (fun s ↦ stepDiffFun v σ χ q ζ s)
          (uIcc (0 : ℝ) h) := (hcd_s ζ).contDiffOn.of_le (by simp)
      have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := h) (n := 3) hcd4
      have huIcc : uIcc (0 : ℝ) h = Set.Icc 0 h := uIcc_of_le hh_pos.le
      have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) h) := huIcc ▸ uniqueDiffOn_Icc hh_pos
      have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
      have hpol : taylorWithinEval (stepDiffFun v σ χ q ζ) 3 (uIcc (0 : ℝ) h) 0 h =
          h * iteratedDeriv 1 (stepDiffFun v σ χ q ζ) 0 +
          (h ^ 2 / 2) * iteratedDeriv 2 (stepDiffFun v σ χ q ζ) 0 +
          (h ^ 3 / 6) * iteratedDeriv 3 (stepDiffFun v σ χ q ζ) 0 := by
        rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h0_mem : (0 : ℝ) ∈ uIcc 0 h := left_mem_uIcc
        have hidk : ∀ k : ℕ, iteratedDerivWithin k (stepDiffFun v σ χ q ζ) (uIcc 0 h) 0 =
            iteratedDeriv k (stepDiffFun v σ χ q ζ) 0 := fun k ↦
          iteratedDerivWithin_eq_iteratedDeriv huniq
            ((hcd_s ζ).contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))) h0_mem
        have hz0 : stepDiffFun v σ χ q ζ 0 = 0 := by
          have hdet0 : liftStepDet2D v 0 q.1 q.2 = q.2 := by
            ext i; fin_cases i <;> simp
          rw [stepDiffFun_apply, stepPath1_apply, stepPath2_apply]
          simp [hdet0]
        simp_rw [hidk, sub_zero, smul_eq_mul, iteratedDeriv_zero, hz0]
        norm_num only [Nat.factorial]
        ring
      have hint_eq : (∫ t in (0 : ℝ)..h, ((h - t) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ)) •
            iteratedDerivWithin (3 + 1) (stepDiffFun v σ χ q ζ) (uIcc 0 h) t) =
          (1 / 6 : ℝ) * ∫ s in (0 : ℝ)..h, (h - s) ^ 3 *
            iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have hid4 := iteratedDerivWithin_eq_iteratedDeriv huniq
          ((hcd_s ζ).contDiffAt.of_le (by simp : ((3 + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))) ht
        rw [hid4, smul_eq_mul, hfac3]
        change ((h - t) ^ 3 / 6) * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) t =
          (1 / 6) * ((h - t) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) t)
        ring
      rw [hpol, hint_eq] at hrem
      linarith
  have hint_deriv : ∀ k : ℕ,
      Integrable (fun ζ : Fin 2 → ℝ ↦ iteratedDeriv k (stepDiffFun v σ χ q ζ) 0) stdGaussian2D :=
    fun k ↦ by
      obtain ⟨Ck, hCk_nn, hCk_bd⟩ := norm_iteratedFDeriv_stepDiffFun_deriv_le v σ hχ_sm k 0
      have hcd_k : Continuous fun ζ : Fin 2 → ℝ ↦ iteratedDeriv k (stepDiffFun v σ χ q ζ) 0 :=
        ((contDiff_stepDiffFun_iteratedDeriv v σ hχ_sm k).comp
          (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
      exact ((integrable_one_add_norm_pow_stdGaussian2D k).const_mul Ck).mono'
        hcd_k.measurable.aestronglyMeasurable (Eventually.of_forall fun ζ ↦ by
          have h0 := hCk_bd q 0 (left_mem_Icc.mpr zero_le_one) ζ
          rw [norm_iteratedFDeriv_zero, zero_add] at h0
          exact h0)
  let rem : (Fin 2 → ℝ) → ℝ := fun ζ ↦
    ∫ s in (0 : ℝ)..h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s
  have hrem_int : Integrable rem stdGaussian2D := by
    obtain ⟨Cd4, hCd4_nn, hCd4_bd⟩ := norm_iteratedFDeriv_stepDiffFun_deriv_le v σ hχ_sm 4 0
    have hcont_g : Continuous fun a : (Fin 2 → ℝ) × ℝ ↦
        (h - a.2) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q a.1) a.2 :=
      ((continuous_const.sub continuous_snd).pow 3).mul
        ((contDiff_stepDiffFun_iteratedDeriv v σ hχ_sm 4).comp
          (contDiff_const.prodMk contDiff_id)).continuous
    have hsm : StronglyMeasurable rem := by
      have heq : rem = fun ζ ↦
          ∫ s in Set.Ioc (0 : ℝ) h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s :=
        funext fun ζ ↦ intervalIntegral.integral_of_le hh_pos.le
      rw [heq]
      exact hcont_g.measurable.stronglyMeasurable.integral_prod_right
    refine ((integrable_one_add_norm_pow_stdGaussian2D 4).const_mul (h ^ 3 * Cd4 * h)).mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
    have hbd_s : ∀ s ∈ uIoc (0 : ℝ) h,
        ‖(h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s‖ ≤
          h ^ 3 * Cd4 * (1 + ‖ζ‖) ^ 4 := fun s hs ↦ by
      rw [uIoc_of_le hh_pos.le] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hh_le1⟩
      have hhs_nn : 0 ≤ h - s := sub_nonneg.mpr hs.2
      have hhs_le : h - s ≤ h := sub_le_self h hs.1.le
      have hpow : |(h - s) ^ 3| ≤ h ^ 3 := by
        rw [abs_of_nonneg (pow_nonneg hhs_nn 3)]
        exact pow_le_pow_left₀ hhs_nn hhs_le 3
      have hd4 := hCd4_bd q s hs01 ζ
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at hd4
      rw [Real.norm_eq_abs, abs_mul]
      calc |(h - s) ^ 3| * |iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s|
          ≤ h ^ 3 * (Cd4 * (1 + ‖ζ‖) ^ 4) :=
            mul_le_mul hpow hd4 (abs_nonneg _) (by positivity)
        _ = h ^ 3 * Cd4 * (1 + ‖ζ‖) ^ 4 := by ring
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hh_pos.le] at hnorm_le
    dsimp only [rem]
    refine hnorm_le.trans_eq ?_
    ring
  have hstep_eq : ∫ ζ : Fin 2 → ℝ, stepDiffFun v σ χ q ζ h ∂stdGaussian2D =
      (h ^ 2 / 2) * (2 * kolmogorovOp v.toGeneralVelocityField σ χ (spaceTimeLift q.1 q.2)) +
        (1 / 6 : ℝ) * ∫ ζ : Fin 2 → ℝ, rem ζ ∂stdGaussian2D := by
    have hi1 := (hint_deriv 1).const_mul h
    have hi2 := (hint_deriv 2).const_mul (h ^ 2 / 2)
    have hi3 := (hint_deriv 3).const_mul (h ^ 3 / 6)
    have hir := hrem_int.const_mul (1 / 6 : ℝ)
    have ha1 := integral_add hi1 hi2
    have ha2 := integral_add (hi1.add hi2) hi3
    have ha3 := integral_add ((hi1.add hi2).add hi3) hir
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    rw [integral_congr_ae (Eventually.of_forall htay)]
    change ∫ ζ : Fin 2 → ℝ, (h * iteratedDeriv 1 (stepDiffFun v σ χ q ζ) 0 +
        (h ^ 2 / 2) * iteratedDeriv 2 (stepDiffFun v σ χ q ζ) 0 +
        (h ^ 3 / 6) * iteratedDeriv 3 (stepDiffFun v σ χ q ζ) 0 + (1 / 6 : ℝ) * rem ζ)
      ∂stdGaussian2D = _
    rw [ha3, ha2, ha1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_stepDiffFun_odd_deriv_eq_zero v σ q odd_one,
      integral_stepDiffFun_odd_deriv_eq_zero v σ q (by decide : Odd 3),
      integral_stepDiffFun_deriv2_eq_two_kolmogorovOp v σ hχ_sm q]
    ring
  have hvc : v.toGeneralVelocityField.val c (spaceTimeLift q.1 q.2) =
      v.val c (spaceTimeLift q.1 q.2) := v.toGeneralVelocityField_val c (spaceTimeLift q.1 q.2)
  rw [hlhs_eq, hstep_eq, continuousCellCorrector_eq v.toGeneralVelocityField σ hσ c
    (spaceTimeLift q.1 q.2), hvc, ← liftFun2_apply (v.val c) q, hh_half]
  change -(N : ℝ) * (1 / (2 * (N : ℝ)) * (2 * -liftFun2 (v.val c) q) +
      1 / 6 * ∫ ζ : Fin 2 → ℝ, rem ζ ∂stdGaussian2D) - liftFun2 (v.val c) q =
    -((N : ℝ) / 6) * ∫ ζ : Fin 2 → ℝ, rem ζ ∂stdGaussian2D
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  generalize (∫ ζ : Fin 2 → ℝ, rem ζ ∂stdGaussian2D) = I
  field_simp [hN0]
  ring

private def unitResidualIntegrand (v : VelocityField 2) (σ : ℝ) (hσ : σ ≠ 0) (c : Fin 2) (N : ℕ)
    (z : STVec) (a : (Fin 2 → ℝ) × ℝ) : ℝ :=
  if a.2 ∈ Set.Icc (0 : ℝ) 1 then
    (1 - a.2) ^ 3 * iteratedDeriv 4
      (stepDiffFun v σ (continuousCellCorrector v.toGeneralVelocityField σ hσ c) z a.1)
      ((1 / Real.sqrt (N : ℝ)) * a.2)
  else 0

private lemma discContResidual_eq_unit_integral (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) {N : ℕ} (hN : 0 < N) (q : STVec) :
    liftFun2 (discContResidual v σ hσ c N) q =
      -(1 / (6 * (N : ℝ))) * ∫ a : (Fin 2 → ℝ) × ℝ,
        unitResidualIntegrand v σ hσ c N q a
        ∂(stdGaussian2D.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  let h : ℝ := 1 / Real.sqrt (N : ℝ)
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := (inv_sqrt_nat_props hN).1
  have hh_le1 : h ≤ 1 := (inv_sqrt_nat_props hN).2.1
  have hsq : h ^ 2 = 1 / (N : ℝ) := (inv_sqrt_nat_props hN).2.2
  have hh_pow4 : h ^ 4 = 1 / (N : ℝ) ^ 2 := by
    calc h ^ 4 = (h ^ 2) ^ 2 := by ring
      _ = (1 / (N : ℝ)) ^ 2 := by rw [hsq]
      _ = 1 / (N : ℝ) ^ 2 := by ring
  have hinner : ∀ ζ : Fin 2 → ℝ,
      (∫ s in (0 : ℝ)..h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s) =
        h ^ 4 * ∫ u : ℝ, unitResidualIntegrand v σ hσ c N q (ζ, u) ∂ν := fun ζ ↦ by
    let φ : ℝ → ℝ := fun s ↦ (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := h) φ
      hh_pos.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hchange : (∫ s in (0 : ℝ)..h, φ s) = h * ∫ u in (0 : ℝ)..1, φ (h * u) := by
      have hmul' := congrArg (h * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at hmul'
      exact hmul'.symm
    have hphi : (fun u : ℝ ↦ φ (h * u)) =
        fun u ↦ h ^ 3 * ((1 - u) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) (h * u)) := by
      ext u; dsimp only [φ]; ring
    rw [hchange, hphi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    have hcongr : (∫ u in Set.Icc (0 : ℝ) 1,
        (1 - u) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) (h * u)) =
        ∫ u : ℝ, unitResidualIntegrand v σ hσ c N q (ζ, u) ∂ν := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      simp [unitResidualIntegrand, hu, χ, h]
    rw [hcongr]
    ring
  obtain ⟨Cd4, hCd4_nn, hCd4_bd⟩ := norm_iteratedFDeriv_stepDiffFun_deriv_le v σ hχ_sm 4 0
  have hcont_g : Continuous fun a : (Fin 2 → ℝ) × ℝ ↦
      (1 - a.2) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q a.1) (h * a.2) :=
    ((continuous_const.sub continuous_snd).pow 3).mul
      ((contDiff_stepDiffFun_iteratedDeriv v σ hχ_sm 4).comp
        (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).continuous
  have hmeas_u : Measurable (unitResidualIntegrand v σ hσ c N q) := by
    change Measurable fun a : (Fin 2 → ℝ) × ℝ ↦
      if a.2 ∈ Set.Icc (0 : ℝ) 1 then
        (1 - a.2) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q a.1) (h * a.2)
      else 0
    exact hcont_g.measurable.ite (measurable_snd measurableSet_Icc) measurable_const
  have hInt_prod : Integrable (unitResidualIntegrand v σ hσ c N q) (stdGaussian2D.prod ν) := by
    have hdom : Integrable (fun a : (Fin 2 → ℝ) × ℝ ↦
        (Cd4 * (1 + ‖a.1‖) ^ 4) * (1 : ℝ)) (stdGaussian2D.prod ν) :=
      ((integrable_one_add_norm_pow_stdGaussian2D 4).const_mul Cd4).mul_prod (integrable_const 1)
    refine hdom.mono' hmeas_u.aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
    dsimp only [unitResidualIntegrand]
    split_ifs with ha
    · have hs01 : h * a.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hh_pos.le ha.1, (mul_le_mul_of_nonneg_left ha.2 hh_pos.le).trans
          (by simpa only [mul_one] using hh_le1)⟩
      have h1u : |(1 - a.2) ^ 3| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha.2) 3)]
        exact pow_le_one₀ (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1)
      have hd4 := hCd4_bd q (h * a.2) hs01 a.1
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at hd4
      rw [Real.norm_eq_abs, abs_mul, mul_one]
      calc |(1 - a.2) ^ 3| * |iteratedDeriv 4 (stepDiffFun v σ χ q a.1) (h * a.2)|
          ≤ 1 * (Cd4 * (1 + ‖a.1‖) ^ 4) := mul_le_mul h1u hd4 (abs_nonneg _) zero_le_one
        _ = Cd4 * (1 + ‖a.1‖) ^ 4 := one_mul _
    · rw [norm_zero, mul_one]
      exact mul_nonneg hCd4_nn (pow_nonneg (by positivity) 4)
  have heq := discContResidual_eq_taylor_integral v hσ c hN q
  have hcongr_in : (∫ ζ : Fin 2 → ℝ,
      (∫ s in (0 : ℝ)..h, (h - s) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ q ζ) s)
      ∂stdGaussian2D) =
      h ^ 4 * ∫ ζ : Fin 2 → ℝ, ∫ u : ℝ, unitResidualIntegrand v σ hσ c N q (ζ, u) ∂ν
        ∂stdGaussian2D := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hinner)
  rw [heq]
  change -((N : ℝ) / 6) * _ = _
  rw [hcongr_in, ← MeasureTheory.integral_prod _ hInt_prod, hh_pow4]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcoeff : -((N : ℝ) / 6) * (1 / (N : ℝ) ^ 2) = -(1 / (6 * (N : ℝ))) := by
    field_simp [hN0]
  rw [← mul_assoc, hcoeff]

private lemma discContResidual_smooth_and_bound (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) (m : ℕ) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ {N : ℕ}, 0 < N → ∀ q₀ : STVec,
      ContDiffAt ℝ (m : ℕ∞ω) (liftFun2 (discContResidual v σ hσ c N)) q₀ ∧
      ‖iteratedFDeriv ℝ m (liftFun2 (discContResidual v σ hσ c N)) q₀‖ ≤ CR / (N : ℝ) := by
  let χ := continuousCellCorrector v.toGeneralVelocityField σ hσ c
  have hχ_sm : IsSmoothSpaceTime 2 χ := continuousCellCorrector_smooth _ σ hσ c
  choose Ck hCk_nn hCk_bd using fun j : ℕ ↦ norm_iteratedFDeriv_stepDiffFun_deriv_le v σ hχ_sm 4 j
  let CR : ℝ := (1 / 6 : ℝ) * (Ck m * ∫ ζ : Fin 2 → ℝ, (1 + ‖ζ‖) ^ (m + 4) ∂stdGaussian2D)
  have hCR_nn : 0 ≤ CR := by
    have hint_nn : 0 ≤ ∫ ζ : Fin 2 → ℝ, (1 + ‖ζ‖) ^ (m + 4) ∂stdGaussian2D :=
      integral_nonneg fun ζ ↦ pow_nonneg (by positivity) _
    exact mul_nonneg (by positivity) (mul_nonneg (hCk_nn m) hint_nn)
  refine ⟨CR, hCR_nn, fun {N} hN q₀ ↦ ?_⟩
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let P : Measure ((Fin 2 → ℝ) × ℝ) := stdGaussian2D.prod ν
  let h : ℝ := 1 / Real.sqrt (N : ℝ)
  have hh_pos : 0 < h := (inv_sqrt_nat_props hN).1
  have hh_le1 : h ≤ 1 := (inv_sqrt_nat_props hN).2.1
  let G : STVec × ((Fin 2 → ℝ) × ℝ) → ℝ := fun w ↦
    (1 - w.2.2) ^ 3 * iteratedDeriv 4 (stepDiffFun v σ χ w.1 w.2.1) (h * w.2.2)
  have hG_cd : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub (contDiff_snd.comp contDiff_snd)).pow 3).mul
      ((contDiff_stepDiffFun_iteratedDeriv v σ hχ_sm 4).comp
        (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))))
  let F : STVec → (Fin 2 → ℝ) × ℝ → ℝ := unitResidualIntegrand v σ hσ c N
  have hF_cd : ∀ a : (Fin 2 → ℝ) × ℝ, ContDiff ℝ ∞ fun z : STVec ↦ F z a := fun a ↦ by
    by_cases ha : a.2 ∈ Set.Icc (0 : ℝ) 1
    · have heq : (fun z : STVec ↦ F z a) = fun z ↦ G (z, a) := funext fun z ↦ by
        simp [F, unitResidualIntegrand, G, ha, χ, h]
      rw [heq]
      exact hG_cd.comp (contDiff_id.prodMk contDiff_const)
    · have heq : (fun z : STVec ↦ F z a) = fun _ ↦ 0 := funext fun z ↦ by
        simp [F, unitResidualIntegrand, ha]
      rw [heq]
      exact contDiff_const
  have hzero_d : ∀ (j : ℕ) (x : STVec),
      iteratedFDeriv ℝ j (fun _ : STVec ↦ (0 : ℝ)) x = 0 := fun j x ↦ by
    cases j with
    | zero => ext _; simp
    | succ j =>
      exact congrFun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := STVec) (Nat.succ_ne_zero j) (0 : ℝ)) x
  have hF_meas : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1,
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ F z a) x) P :=
    fun j _ x _ ↦ by
      have heq : (fun a : (Fin 2 → ℝ) × ℝ ↦ iteratedFDeriv ℝ j (fun z ↦ F z a) x) =
          (Set.univ ×ˢ Set.Icc (0 : ℝ) 1).indicator
            (fun a ↦ iteratedFDeriv ℝ j (fun z ↦ G (z, a)) x) := funext fun a ↦ by
        by_cases ha : a.2 ∈ Set.Icc (0 : ℝ) 1
        · have heq_z : (fun z : STVec ↦ F z a) = fun z ↦ G (z, a) := funext fun z ↦ by
            simp [F, unitResidualIntegrand, G, ha, χ, h]
          rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ a.1) ha), heq_z]
        · have heq_z : (fun z : STVec ↦ F z a) = fun _ : STVec ↦ (0 : ℝ) := funext fun z ↦ by
            simp [F, unitResidualIntegrand, ha]
          rw [Set.indicator_of_notMem (fun hmem ↦ ha (Set.mem_prod.mp hmem).2), heq_z, hzero_d]
      rw [heq]
      exact (continuous_iteratedFDeriv_fst hG_cd j x).aestronglyMeasurable.indicator
        (MeasurableSet.univ.prod measurableSet_Icc)
  let L : ℕ → (Fin 2 → ℝ) × ℝ → ℝ := fun j a ↦ (Ck j * (1 + ‖a.1‖) ^ (j + 4)) * (1 : ℝ)
  have hL_int : ∀ j ≤ m, Integrable (L j) P := fun j _ ↦
    ((integrable_one_add_norm_pow_stdGaussian2D (j + 4)).const_mul (Ck j)).mul_prod
      (integrable_const (1 : ℝ))
  let H_step : STVec × ((Fin 2 → ℝ) × ℝ) → ℝ := fun w ↦
    iteratedDeriv 4 (stepDiffFun v σ χ w.1 w.2.1) w.2.2
  have hH_step_cd : ContDiff ℝ ∞ H_step := contDiff_stepDiffFun_iteratedDeriv v σ hχ_sm 4
  have hF_bd : ∀ j ≤ m, ∀ x ∈ Metric.ball q₀ 1, ∀ a,
      ‖iteratedFDeriv ℝ j (fun z ↦ F z a) x‖ ≤ L j a := fun j _ x _ a ↦ by
    dsimp only [L]
    rw [mul_one]
    by_cases ha : a.2 ∈ Set.Icc (0 : ℝ) 1
    · let g_a : STVec → ℝ := fun z ↦ iteratedDeriv 4 (stepDiffFun v σ χ z a.1) (h * a.2)
      have heq_g : g_a = fun z ↦ H_step (z, (a.1, h * a.2)) := rfl
      have hg_cd : ContDiff ℝ ∞ g_a := by
        rw [heq_g]
        exact hH_step_cd.comp (contDiff_id.prodMk contDiff_const)
      have heq_z : (fun z : STVec ↦ F z a) = ((1 - a.2) ^ 3) • g_a := by
        ext z
        simp only [F, unitResidualIntegrand, ha, ↓reduceIte, χ, h, g_a, Pi.smul_apply, smul_eq_mul]
      rw [heq_z, iteratedFDeriv_const_smul_apply (hg_cd.contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
      have h1u : |(1 - a.2) ^ 3| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha.2) 3)]
        exact pow_le_one₀ (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1)
      have hs01 : h * a.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hh_pos.le ha.1, (mul_le_mul_of_nonneg_left ha.2 hh_pos.le).trans
          (by simpa only [mul_one] using hh_le1)⟩
      have hdk := hCk_bd j x (h * a.2) hs01 a.1
      calc |(1 - a.2) ^ 3| * ‖iteratedFDeriv ℝ j g_a x‖
          ≤ 1 * (Ck j * (1 + ‖a.1‖) ^ (j + 4)) :=
            mul_le_mul h1u hdk (norm_nonneg _) zero_le_one
        _ = Ck j * (1 + ‖a.1‖) ^ (j + 4) := one_mul _
    · have heq_z : (fun z : STVec ↦ F z a) = fun _ : STVec ↦ (0 : ℝ) := funext fun z ↦ by
        simp [F, unitResidualIntegrand, ha]
      rw [heq_z, hzero_d, norm_zero]
      exact mul_nonneg (hCk_nn j) (pow_nonneg (by positivity) _)
  have hdiff := contDiffAt_and_iteratedFDeriv_integral_of_bound (x₀ := q₀) one_pos m hF_cd
    hF_meas hL_int hF_bd
  have hlift_eq : liftFun2 (discContResidual v σ hσ c N) =
      (-(1 / (6 * (N : ℝ))) : ℝ) • fun q : STVec ↦ ∫ a, F q a ∂P := by
    ext q
    rw [Pi.smul_apply, smul_eq_mul]
    exact discContResidual_eq_unit_integral v hσ c hN q
  refine ⟨?_, ?_⟩
  · rw [hlift_eq]
    exact hdiff.1.const_smul (-(1 / (6 * (N : ℝ))))
  · rw [hlift_eq, iteratedFDeriv_const_smul_apply hdiff.1, norm_smul, Real.norm_eq_abs, hdiff.2]
    have hcoeff_abs : |-(1 / (6 * (N : ℝ)))| = 1 / (6 * (N : ℝ)) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hint_bd : ‖∫ a, iteratedFDeriv ℝ m (fun z ↦ F z a) q₀ ∂P‖ ≤ ∫ a, L m a ∂P := by
      refine norm_integral_le_of_norm_le (hL_int m le_rfl) (Eventually.of_forall fun a ↦ ?_)
      exact hF_bd m le_rfl q₀ (Metric.mem_ball_self one_pos) a
    have hν1 : ∫ _ : ℝ, (1 : ℝ) ∂ν = 1 := by
      rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, mul_one]
    have hLm_int : ∫ a : (Fin 2 → ℝ) × ℝ, L m a ∂P =
        Ck m * ∫ ζ : Fin 2 → ℝ, (1 + ‖ζ‖) ^ (m + 4) ∂stdGaussian2D := by
      dsimp only [P, L]
      rw [MeasureTheory.integral_prod_mul (fun ζ : Fin 2 → ℝ ↦ Ck m * (1 + ‖ζ‖) ^ (m + 4))
          (fun _ : ℝ ↦ (1 : ℝ)), hν1, mul_one, integral_const_mul]
    rw [hcoeff_abs]
    calc (1 / (6 * (N : ℝ))) * ‖∫ a, iteratedFDeriv ℝ m (fun z ↦ F z a) q₀ ∂P‖
        ≤ (1 / (6 * (N : ℝ))) * ∫ a, L m a ∂P :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = CR / (N : ℝ) := by rw [hLm_int]; dsimp only [CR]; ring

/-- Joint $C^\infty$ smoothness of `discContResidual v σ hσ c N` on `SpaceTimeTorus 2`. -/
theorem isSmoothSpaceTime_discContResidual (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) {N : ℕ} (hN : 0 < N) :
    IsSmoothSpaceTime 2 (discContResidual v σ hσ c N) := by
  rw [isSmoothSpaceTime_iff]
  have hcd : ∀ m : ℕ, ContDiff ℝ (m : ℕ∞ω) (liftFun2 (discContResidual v σ hσ c N)) := fun m ↦ by
    obtain ⟨_, _, hbd⟩ := discContResidual_smooth_and_bound v hσ c m
    exact contDiff_iff_contDiffAt.mpr fun q₀ ↦ (hbd hN q₀).1
  have heq : (fun p : ℝ × (Fin 2 → ℝ) ↦ discContResidual v σ hσ c N (spaceTimeLift p.1 p.2)) =
      liftFun2 (discContResidual v σ hσ c N) := funext fun p ↦ (liftFun2_apply _ p).symm
  rw [heq]
  exact contDiff_infty.mpr hcd

/-- Uniform-in-`(N, q)` $O(1/N)$ bound on all `m`-th space-time derivatives of `discContResidual`.
-/
theorem norm_iteratedFDeriv_discContResidual_lift_le (v : VelocityField 2) {σ : ℝ} (hσ : σ ≠ 0)
    (c : Fin 2) (m : ℕ) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ {N : ℕ}, 0 < N → ∀ q : STVec,
      ‖iteratedFDeriv ℝ m (liftFun2 (discContResidual v σ hσ c N)) q‖ ≤ CR / (N : ℝ) := by
  obtain ⟨CR, hCR_nn, hbd⟩ := discContResidual_smooth_and_bound v hσ c m
  exact ⟨CR, hCR_nn, fun hN q ↦ (hbd hN q).2⟩

end ResidualBounds

end Papers.arxiv_2106_00953
