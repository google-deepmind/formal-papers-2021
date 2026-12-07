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

public import Papers.arxiv_2106_00953.CellConvergenceUniform

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Splitting Taylor Path, Gaussian Moments, and Uniform `s`-Derivative Bounds

Builds the Gaussian moment calculus on `stdGaussian2D` and the symmetric splitting discrepancy path
`stepDiffFun v σ f q ζ s = liftFun2 f (stepPath1 v σ q ζ s) - liftFun2 f (stepPath2 q s)` at time
step $\Delta t = s^2$, together with uniform-in-`(q, s)` derivative bounds for all `(j, k)` orders,
supporting Section 4.3 (`thm:disc-to-cont`) of `TDFlows-JSCV6.tex`
(`arXiv:2106.00953v1`).

## Main declarations

* `Papers.«arxiv-2106.00953».integral_stdGaussian2D_neg`,
  `Papers.«arxiv-2106.00953».integrable_one_add_norm_pow_stdGaussian2D`,
  `Papers.«arxiv-2106.00953».integral_stdGaussian2D_eval_eq_zero`,
  `Papers.«arxiv-2106.00953».integrable_eval_mul_stdGaussian2D`,
  `Papers.«arxiv-2106.00953».integral_stdGaussian2D_eval_mul_eval`
* `Papers.«arxiv-2106.00953».stepDetOffset`, `Papers.«arxiv-2106.00953».stepPath1`,
  `Papers.«arxiv-2106.00953».stepPath2`, `Papers.«arxiv-2106.00953».stepDiffFun`,
  `Papers.«arxiv-2106.00953».contDiff_stepDiffFun_joint`,
  `Papers.«arxiv-2106.00953».contDiff_stepDiffFun_iteratedDeriv`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_stepDiffFun_le`,
  `Papers.«arxiv-2106.00953».norm_iteratedFDeriv_stepDiffFun_deriv_le`

## Source correspondence

* Supporting Gaussian-moment and splitting-path derivative machinery for Section 4.3
  (`thm:disc-to-cont`, lines 573–609) of `TDFlows-JSCV6.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2106_00953

/-! ### 1. Gaussian Symmetry, Polynomial Moments, and Quadratic Expectations -/

section GaussianMoments

private lemma map_neg_stdGaussian2D : stdGaussian2D.map Neg.neg = stdGaussian2D := by
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [stdGaussian2D_def] using measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hneg1 : (gaussianReal 0 (1 : ℝ≥0)).map Neg.neg = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hprod_neg : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ -p) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hcomp : (fun p : ℝ × ℝ ↦ -p) = Prod.map Neg.neg Neg.neg := rfl
    rw [hcomp, ← Measure.map_prod_map _ _ measurable_neg measurable_neg, hneg1]
  have hcomp_eq : (Neg.neg : (Fin 2 → ℝ) → (Fin 2 → ℝ)) =
      MeasurableEquiv.finTwoArrow.symm ∘ (fun p : ℝ × ℝ ↦ -p) ∘ MeasurableEquiv.finTwoArrow := by
    ext z c
    fin_cases c <;> simp [MeasurableEquiv.finTwoArrow]
  rw [hcomp_eq, ← Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable
      (measurable_neg.comp MeasurableEquiv.finTwoArrow.measurable),
    ← Measure.map_map measurable_neg MeasurableEquiv.finTwoArrow.measurable,
    hmp2.map_eq, hprod_neg, hmp2.symm.map_eq]

/-- Negation invariance of `stdGaussian2D`:
`∫ ζ, f (-ζ) ∂stdGaussian2D = ∫ ζ, f ζ ∂stdGaussian2D`. -/
theorem integral_stdGaussian2D_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) :
    ∫ ζ : Fin 2 → ℝ, f (-ζ) ∂stdGaussian2D = ∫ ζ : Fin 2 → ℝ, f ζ ∂stdGaussian2D := by
  let negEq : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.neg (Fin 2 → ℝ)
  have hmp : MeasurePreserving negEq stdGaussian2D stdGaussian2D :=
    ⟨measurable_neg, map_neg_stdGaussian2D⟩
  exact hmp.integral_comp' f

private lemma integrable_abs_pow_gaussianReal (m : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal 0 1) := by
  by_cases hm : m = 0
  · subst hm; exact (integrable_const (1 : ℝ)).congr (ae_of_all _ fun x ↦ by simp)
  have hmem : MemLp (id : ℝ → ℝ) (m : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal m
  have hp0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h1 := hmem.integrable_norm_rpow (by exact_mod_cast hp0) ENNReal.coe_ne_top
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  simp [Real.norm_eq_abs, Real.rpow_natCast]

/-- Polynomial moment integrability `(1 + ‖ζ‖)^m` under `stdGaussian2D` for all `m : ℕ`. -/
theorem integrable_one_add_norm_pow_stdGaussian2D (m : ℕ) :
    Integrable (fun ζ : Fin 2 → ℝ ↦ (1 + ‖ζ‖) ^ m) stdGaussian2D := by
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [stdGaussian2D_def] using measurePreserving_finTwoArrow (gaussianReal 0 1)
  have hi0 : Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ m) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_abs_pow_gaussianReal m).comp_fst (gaussianReal 0 1)
  have hi1 : Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ m) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_abs_pow_gaussianReal m).comp_snd (gaussianReal 0 1)
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦ (3 : ℝ) ^ m * (1 + |p.1| ^ m + |p.2| ^ m))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (((integrable_const (1 : ℝ)).add hi0).add hi1).const_mul ((3 : ℝ) ^ m)
  have hdom : Integrable (fun ζ : Fin 2 → ℝ ↦ (3 : ℝ) ^ m * (1 + |ζ 0| ^ m + |ζ 1| ^ m))
      stdGaussian2D := by
    have heq : (fun ζ : Fin 2 → ℝ ↦ (3 : ℝ) ^ m * (1 + |ζ 0| ^ m + |ζ 1| ^ m)) =
        (fun p : ℝ × ℝ ↦ (3 : ℝ) ^ m * (1 + |p.1| ^ m + |p.2| ^ m)) ∘
          MeasurableEquiv.finTwoArrow := rfl
    rw [heq]
    exact (hmp2.integrable_comp hdom_prod.aestronglyMeasurable).mpr hdom_prod
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun ζ ↦ ?_)
  have hnorm_le : ‖ζ‖ ≤ |ζ 0| + |ζ 1| := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro c; fin_cases c <;> simp [Real.norm_eq_abs, abs_nonneg]
  have hpow1 : (1 + ‖ζ‖) ^ m ≤ (1 + |ζ 0| + |ζ 1|) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  have hpow2 : (1 + |ζ 0| + |ζ 1|) ^ m ≤ (3 : ℝ) ^ m * (1 + |ζ 0| ^ m + |ζ 1| ^ m) := by
    let u : Fin 3 → ℝ := ![1, |ζ 0|, |ζ 1|]
    have hsum : (∑ i : Fin 3, u i) ^ m ≤ (3 : ℝ) ^ m * ∑ i : Fin 3, u i ^ m := by
      have hm_le := finset_sum_pow_le Finset.univ Finset.univ_nonempty (x := u)
        (fun i _ ↦ by fin_cases i <;> simp [u, abs_nonneg]) m
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using hm_le
    simpa [u, Fin.sum_univ_three, add_assoc] using hsum
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpow1.trans hpow2

/-- First moment of each coordinate under `stdGaussian2D` vanishes. -/
theorem integral_stdGaussian2D_eval_eq_zero (c : Fin 2) :
    ∫ ζ : Fin 2 → ℝ, ζ c ∂stdGaussian2D = 0 := by
  have h := integral_stdGaussian2D_neg (fun ζ : Fin 2 → ℝ ↦ ζ c)
  have hneg : (∫ ζ : Fin 2 → ℝ, (-ζ) c ∂stdGaussian2D) =
      -(∫ ζ : Fin 2 → ℝ, ζ c ∂stdGaussian2D) := by
    simp_rw [Pi.neg_apply]
    exact integral_neg _
  linarith

/-- Quadratic product integrability under `stdGaussian2D`. -/
theorem integrable_eval_mul_stdGaussian2D (c₁ c₂ : Fin 2) :
    Integrable (fun ζ : Fin 2 → ℝ ↦ ζ c₁ * ζ c₂) stdGaussian2D := by
  refine (integrable_one_add_norm_pow_stdGaussian2D 2).mono' (by fun_prop)
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |ζ c₁| ≤ 1 + ‖ζ‖ := by
    have := norm_le_pi_norm ζ c₁
    rw [Real.norm_eq_abs] at this; linarith
  have h2 : |ζ c₂| ≤ 1 + ‖ζ‖ := by
    have := norm_le_pi_norm ζ c₂
    rw [Real.norm_eq_abs] at this; linarith
  calc |ζ c₁| * |ζ c₂| ≤ (1 + ‖ζ‖) * (1 + ‖ζ‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (1 + ‖ζ‖) ^ 2 := (sq _).symm

/-- Exact covariance `∫ ζ, ζ c₁ * ζ c₂ ∂stdGaussian2D = if c₁ = c₂ then 1 else 0`. -/
theorem integral_stdGaussian2D_eval_mul_eval (c₁ c₂ : Fin 2) :
    ∫ ζ : Fin 2 → ℝ, ζ c₁ * ζ c₂ ∂stdGaussian2D = if c₁ = c₂ then 1 else 0 := by
  have hmp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      stdGaussian2D ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [stdGaussian2D_def] using measurePreserving_finTwoArrow (gaussianReal 0 1)
  have h1_int : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (integrable_abs_pow_gaussianReal 2).congr (ae_of_all _ fun x ↦ by simp [sq_abs])
  have hx0 : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have hx2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  fin_cases c₁ <;> fin_cases c₂
  · change ∫ ζ : Fin 2 → ℝ, ζ 0 * ζ 0 ∂stdGaussian2D = 1
    have hcomp : (∫ ζ : Fin 2 → ℝ, ζ 0 * ζ 0 ∂stdGaussian2D) =
        ∫ ζ : Fin 2 → ℝ, (MeasurableEquiv.finTwoArrow ζ).1 ^ 2 ∂stdGaussian2D := by
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp [MeasurableEquiv.finTwoArrow, sq]
    rw [hcomp, hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦ p.1 ^ 2),
      integral_prod _ (h2_int.comp_fst (gaussianReal 0 1))]
    simp [hx2]
  · change ∫ ζ : Fin 2 → ℝ, ζ 0 * ζ 1 ∂stdGaussian2D = 0
    have hcomp : (∫ ζ : Fin 2 → ℝ, ζ 0 * ζ 1 ∂stdGaussian2D) =
        ∫ ζ : Fin 2 → ℝ,
          (MeasurableEquiv.finTwoArrow ζ).1 * (MeasurableEquiv.finTwoArrow ζ).2
          ∂stdGaussian2D := by
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp [MeasurableEquiv.finTwoArrow]
    rw [hcomp, hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦ p.1 * p.2),
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hx0, mul_zero]
  · change ∫ ζ : Fin 2 → ℝ, ζ 1 * ζ 0 ∂stdGaussian2D = 0
    have hcomp : (∫ ζ : Fin 2 → ℝ, ζ 1 * ζ 0 ∂stdGaussian2D) =
        ∫ ζ : Fin 2 → ℝ,
          (MeasurableEquiv.finTwoArrow ζ).1 * (MeasurableEquiv.finTwoArrow ζ).2
          ∂stdGaussian2D := by
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp [MeasurableEquiv.finTwoArrow, mul_comm]
    rw [hcomp, hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦ p.1 * p.2),
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hx0, mul_zero]
  · change ∫ ζ : Fin 2 → ℝ, ζ 1 * ζ 1 ∂stdGaussian2D = 1
    have hcomp : (∫ ζ : Fin 2 → ℝ, ζ 1 * ζ 1 ∂stdGaussian2D) =
        ∫ ζ : Fin 2 → ℝ, (MeasurableEquiv.finTwoArrow ζ).2 ^ 2 ∂stdGaussian2D := by
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      simp [MeasurableEquiv.finTwoArrow, sq]
    rw [hcomp, hmp2.integral_comp' (g := fun p : ℝ × ℝ ↦ p.2 ^ 2),
      integral_prod _ (h2_int.comp_snd (gaussianReal 0 1))]
    simp [hx2]

end GaussianMoments

/-! ### 2. One-Step Splitting Path and Uniform Derivative Bounds -/

section SplittingTaylorPath

/-- Deterministic space-time offset at `q` for step parameter `s` (`Δt = s^2`). -/
def stepDetOffset (v : VelocityField 2) (q : STVec) (s : ℝ) : STVec :=
  (s ^ 2 / 2,
    ![s ^ 2 * liftFun2 (v.val 0) q,
      s ^ 2 * v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1])])

/-- Forward splitting endpoint `stepPath1 v σ q ζ s` at `Δt = s^2`. -/
def stepPath1 (v : VelocityField 2) (σ : ℝ) (q : STVec) (ζ : Fin 2 → ℝ) (s : ℝ) :
    STVec :=
  (q.1 + s ^ 2 / 2, liftStepDet2D v (s ^ 2) (q.1 - s ^ 2 / 2) q.2 + (σ * s) • ζ)

/-- Backward half-step basepoint `stepPath2 q s = (q.1 - s^2 / 2, q.2)`. -/
def stepPath2 (q : STVec) (s : ℝ) : STVec :=
  (q.1 - s ^ 2 / 2, q.2)

/-- Symmetric one-step splitting discrepancy
`liftFun2 f (stepPath1 v σ q ζ s) - liftFun2 f (stepPath2 q s)` at time step `Δt = s ^ 2`. -/
def stepDiffFun (v : VelocityField 2) (σ : ℝ) (f : SpaceTimeTorus 2 → ℝ) (q : STVec)
    (ζ : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  liftFun2 f (stepPath1 v σ q ζ s) - liftFun2 f (stepPath2 q s)

/-- Pointwise evaluation of `stepDetOffset`. -/
@[simp] theorem stepDetOffset_apply (v : VelocityField 2) (q : STVec) (s : ℝ) :
    stepDetOffset v q s =
      (s ^ 2 / 2,
        ![s ^ 2 * liftFun2 (v.val 0) q,
          s ^ 2 * v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1])]) :=
  by rfl

/-- Pointwise evaluation of `stepPath1`. -/
@[simp] theorem stepPath1_apply (v : VelocityField 2) (σ : ℝ) (q : STVec) (ζ : Fin 2 → ℝ)
    (s : ℝ) :
    stepPath1 v σ q ζ s =
      (q.1 + s ^ 2 / 2, liftStepDet2D v (s ^ 2) (q.1 - s ^ 2 / 2) q.2 + (σ * s) • ζ) :=
  by rfl

/-- Pointwise evaluation of `stepPath2`. -/
@[simp] theorem stepPath2_apply (q : STVec) (s : ℝ) :
    stepPath2 q s = (q.1 - s ^ 2 / 2, q.2) :=
  by rfl

/-- Pointwise evaluation of `stepDiffFun`. -/
@[simp] theorem stepDiffFun_apply (v : VelocityField 2) (σ : ℝ) (f : SpaceTimeTorus 2 → ℝ)
    (q : STVec) (ζ : Fin 2 → ℝ) (s : ℝ) :
    stepDiffFun v σ f q ζ s = liftFun2 f (stepPath1 v σ q ζ s) - liftFun2 f (stepPath2 q s) :=
  by rfl

/-- Expansion `stepPath1 v σ q ζ s = q + stepDetOffset v q s + (0, (σ * s) • ζ)`. -/
theorem stepPath1_eq (v : VelocityField 2) (σ : ℝ) (q : STVec) (ζ : Fin 2 → ℝ) (s : ℝ) :
    stepPath1 v σ q ζ s = q + stepDetOffset v q s + (0, (σ * s) • ζ) := by
  refine Prod.ext (by simp [stepPath1, stepDetOffset, add_zero]) ?_
  ext c
  have htm : (q.1 - s ^ 2 / 2) + s ^ 2 / 2 = q.1 := by ring
  fin_cases c
  · change liftStepDet2D v (s ^ 2) (q.1 - s ^ 2 / 2) q.2 0 + ((σ * s) • ζ) 0 =
        q.2 0 + s ^ 2 * liftFun2 (v.val 0) q + ((σ * s) • ζ) 0
    rw [liftStepDet2D_zero, htm, ← liftFun2_apply (v.val 0) q]
  · change liftStepDet2D v (s ^ 2) (q.1 - s ^ 2 / 2) q.2 1 + ((σ * s) • ζ) 1 =
        q.2 1 + s ^ 2 * v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1]) +
          ((σ * s) • ζ) 1
    rw [liftStepDet2D_one, htm, ← liftFun2_apply (v.val 0) q]

/-- Joint $C^\infty$ regularity of `stepDetOffset`. -/
theorem contDiff_stepDetOffset (v : VelocityField 2) :
    ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepDetOffset v p.1 p.2) := by
  have hv0 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ liftFun2 (v.val 0) p.1) :=
    (contDiff_liftFun2 (v.smooth 0)).comp contDiff_fst
  have hv1 : ContDiff ℝ ∞ (liftFun2 (v.val 1)) := contDiff_liftFun2 (v.smooth 1)
  have hx1 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp (contDiff_snd.comp contDiff_fst)).add
      ((contDiff_snd.pow 2).mul hv0)
  have hx2 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ p.1.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp (contDiff_snd.comp contDiff_fst)
  have hmid : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦
      (p.1.1, ![p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1, p.1.2 1])) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_pi.mpr fun j ↦ by
      fin_cases j
      · exact hx1
      · exact hx2)
  refine ((contDiff_snd.pow 2).div_const 2).prodMk (contDiff_pi.mpr fun c ↦ ?_)
  fin_cases c
  · dsimp only
    exact (contDiff_snd.pow 2).mul hv0
  · dsimp only
    change ContDiff ℝ ∞ fun p : STVec × ℝ ↦
      p.2 ^ 2 * v.val 1 (spaceTimeLift p.1.1 ![p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1,
        p.1.2 1])
    have heq' : (fun p : STVec × ℝ ↦ p.2 ^ 2 * v.val 1
        (spaceTimeLift p.1.1 ![p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1, p.1.2 1])) =
        fun p : STVec × ℝ ↦ p.2 ^ 2 * liftFun2 (v.val 1)
          (p.1.1, ![p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1, p.1.2 1]) :=
      funext fun p ↦ by
        congr 1
        exact (liftFun2_apply (v.val 1)
          (p.1.1, ![p.1.2 0 + p.2 ^ 2 * liftFun2 (v.val 0) p.1, p.1.2 1])).symm
    rw [heq']
    exact (contDiff_snd.pow 2).mul (hv1.comp hmid)

private lemma periodic_stepDetOffset (v : VelocityField 2) (q : STVec) (s : ℝ)
    (m₀ m₁ m₂ : ℤ) :
    stepDetOffset v (q.1 + m₀, ![q.2 0 + m₁, q.2 1 + m₂]) s = stepDetOffset v q s := by
  have hm_int : ∀ (z : ℤ), ((z : ℝ) : UnitAddCircle) = 0 := fun z ↦ by
    have hz : ((z • (1 : ℝ) : ℝ) : UnitAddCircle) = 0 := by simp
    simpa only [zsmul_eq_mul, mul_one] using hz
  have hv0_per : liftFun2 (v.val 0) (q.1 + m₀, ![q.2 0 + m₁, q.2 1 + m₂]) =
      liftFun2 (v.val 0) q := by
    simp only [liftFun2_apply, spaceTimeLift_apply]
    congr 2
    · rw [QuotientAddGroup.mk_add, hm_int, add_zero]
    · ext c
      fin_cases c
      · change ((q.2 0 + (m₁ : ℝ) : ℝ) : UnitAddCircle) = (q.2 0 : UnitAddCircle)
        rw [QuotientAddGroup.mk_add, hm_int, add_zero]
      · change ((q.2 1 + (m₂ : ℝ) : ℝ) : UnitAddCircle) = (q.2 1 : UnitAddCircle)
        rw [QuotientAddGroup.mk_add, hm_int, add_zero]
  have hv1_per : v.val 1 (spaceTimeLift (q.1 + m₀)
        ![(q.2 0 + m₁) + s ^ 2 * liftFun2 (v.val 0) q, q.2 1 + m₂]) =
      v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1]) := by
    simp only [spaceTimeLift_apply]
    congr 2
    · rw [QuotientAddGroup.mk_add, hm_int, add_zero]
    · ext c
      fin_cases c
      · change (((q.2 0 + (m₁ : ℝ)) + s ^ 2 * liftFun2 (v.val 0) q : ℝ) : UnitAddCircle) =
          ((q.2 0 + s ^ 2 * liftFun2 (v.val 0) q : ℝ) : UnitAddCircle)
        rw [add_right_comm (q.2 0) (m₁ : ℝ), QuotientAddGroup.mk_add, hm_int, add_zero]
      · change ((q.2 1 + (m₂ : ℝ) : ℝ) : UnitAddCircle) = (q.2 1 : UnitAddCircle)
        rw [QuotientAddGroup.mk_add, hm_int, add_zero]
  refine Prod.ext rfl ?_
  ext c
  fin_cases c
  · change s ^ 2 * liftFun2 (v.val 0) (q.1 + ↑m₀, ![q.2 0 + ↑m₁, q.2 1 + ↑m₂]) =
        s ^ 2 * liftFun2 (v.val 0) q
    rw [hv0_per]
  · change s ^ 2 * v.val 1 (spaceTimeLift (q.1 + ↑m₀)
        ![![q.2 0 + ↑m₁, q.2 1 + ↑m₂] 0 +
            s ^ 2 * liftFun2 (v.val 0) (q.1 + ↑m₀, ![q.2 0 + ↑m₁, q.2 1 + ↑m₂]),
          ![q.2 0 + ↑m₁, q.2 1 + ↑m₂] 1]) =
        s ^ 2 * v.val 1 (spaceTimeLift q.1 ![q.2 0 + s ^ 2 * liftFun2 (v.val 0) q, q.2 1])
    rw [hv0_per]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      congrArg (s ^ 2 * ·) hv1_per

private lemma exists_norm_iteratedFDeriv_stepDetOffset_le (v : VelocityField 2) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : STVec) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ‖iteratedFDeriv ℝ m (fun p : STVec × ℝ ↦ stepDetOffset v p.1 p.2) (q, s)‖ ≤ B := by
  let K : Set (STVec × ℝ) :=
    ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) ×ˢ
      Set.Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨((0, 0), 0),
    ⟨⟨left_mem_Icc.mpr zero_le_one, fun _ _ ↦ left_mem_Icc.mpr zero_le_one⟩,
      left_mem_Icc.mpr zero_le_one⟩⟩
  have hcd := contDiff_stepDetOffset v
  have hcont : Continuous (fun p : STVec × ℝ ↦
      ‖iteratedFDeriv ℝ m (fun r : STVec × ℝ ↦ stepDetOffset v r.1 r.2) p‖) :=
    (hcd.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨pmax, _, hmax⟩ := hK.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨max ‖iteratedFDeriv ℝ m (fun r : STVec × ℝ ↦ stepDetOffset v r.1 r.2) pmax‖ 0,
    le_max_right _ _, fun q s hs ↦ ?_⟩
  let q₀ : STVec := (q.1 - ⌊q.1⌋, ![q.2 0 - ⌊q.2 0⌋, q.2 1 - ⌊q.2 1⌋])
  let sh : STVec := ((⌊q.1⌋ : ℝ), ![(⌊q.2 0⌋ : ℝ), (⌊q.2 1⌋ : ℝ)])
  have hq_eq : q = q₀ + sh := by
    refine Prod.ext (by simp [q₀, sh]) ?_
    ext c; fin_cases c <;> simp [q₀, sh]
  have hq₀K : (q₀, s) ∈ K := ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun c _ ↦ by
    fin_cases c <;> exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, hs⟩
  have hcomp : (fun z : STVec × ℝ ↦ stepDetOffset v (z + (sh, 0)).1 (z + (sh, 0)).2) =
      fun z ↦ stepDetOffset v z.1 z.2 := funext fun z ↦ by
    have hz1 : (z + (sh, 0)).1 = (z.1.1 + ⌊q.1⌋, ![z.1.2 0 + ⌊q.2 0⌋, z.1.2 1 + ⌊q.2 1⌋]) := by
      refine Prod.ext rfl ?_
      ext c; fin_cases c <;> simp [sh]
    have hz2 : (z + (sh, 0)).2 = z.2 := add_zero z.2
    rw [hz1, hz2, periodic_stepDetOffset]
  have hshift := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun r : STVec × ℝ ↦ stepDetOffset v r.1 r.2) m (sh, (0 : ℝ)) (q₀, s)
  rw [hcomp] at hshift
  have hp_eq : (q, s) = (q₀, s) + (sh, (0 : ℝ)) := by
    rw [hq_eq]
    exact Prod.ext rfl (add_zero s).symm
  rw [hp_eq, ← hshift]
  exact (hmax hq₀K).trans (le_max_left _ _)

private lemma norm_iteratedFDeriv_stepPath1_le (v : VelocityField 2) (σ : ℝ) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : STVec) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ ζ : Fin 2 → ℝ,
      1 ≤ k → ‖iteratedFDeriv ℝ k (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) (q, s)‖ ≤
        A * (1 + ‖ζ‖) := by
  obtain ⟨B, hB_nn, hB_bd⟩ := exists_norm_iteratedFDeriv_stepDetOffset_le v k
  refine ⟨1 + B + |σ|, by positivity, fun q s hs ζ hk ↦ ?_⟩
  let L₁ : STVec × ℝ →L[ℝ] STVec := ContinuousLinearMap.fst ℝ STVec ℝ
  let Lζ : STVec × ℝ →L[ℝ] STVec :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ ((0 : ℝ), (σ * p.2) • ζ)
        map_add' := fun p₁ p₂ ↦ Prod.ext (add_zero 0).symm (by
          simp only [Prod.snd_add, mul_add, add_smul])
        map_smul' := fun r p ↦ Prod.ext (smul_zero r).symm (by
          ext c; simp [smul_eq_mul]; ring) }
      (|σ| * ‖ζ‖)
      (fun p ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
          abs_mul]
        have hp2 : |p.2| ≤ ‖p‖ := by
          simpa only [Real.norm_eq_abs] using norm_snd_le p
        calc |σ| * |p.2| * ‖ζ‖ = |σ| * ‖ζ‖ * |p.2| := by ring
          _ ≤ |σ| * ‖ζ‖ * ‖p‖ := mul_le_mul_of_nonneg_left hp2 (by positivity))
  let H : STVec × ℝ → STVec := fun p ↦ stepDetOffset v p.1 p.2
  have hL₁_norm : ‖L₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa [L₁] using norm_fst_le p
  have hLζ_norm : ‖Lζ‖ ≤ |σ| * ‖ζ‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hH_cd : ContDiff ℝ ∞ H := contDiff_stepDetOffset v
  have hL_cd : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ L₁ p + Lζ p) :=
    (L₁ + Lζ).contDiff
  have hsplit : (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) =
      (fun p ↦ L₁ p + Lζ p) + H := funext fun p ↦ by
    rw [stepPath1_eq]
    dsimp only [Pi.add_apply, L₁, Lζ, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.coe_fst', H]
    abel
  rw [hsplit, iteratedFDeriv_add_apply (hL_cd.contDiffAt.of_le (by simp))
    (hH_cd.contDiffAt.of_le (by simp))]
  have hlin_bd : ‖iteratedFDeriv ℝ k (fun p : STVec × ℝ ↦ L₁ p + Lζ p) (q, s)‖ ≤
      1 + |σ| * ‖ζ‖ := by
    have heq : (fun p : STVec × ℝ ↦ L₁ p + Lζ p) = fun p ↦ (L₁ + Lζ) p + 0 := funext fun p ↦ by
      simp
    rw [heq]
    refine (norm_iteratedFDeriv_clm_add_const_le (L₁ + Lζ) 0 hk (q, s)).trans ?_
    exact (norm_add_le L₁ Lζ).trans (add_le_add hL₁_norm hLζ_norm)
  have h1z : (1 : ℝ) ≤ 1 + ‖ζ‖ := le_add_of_nonneg_right (norm_nonneg ζ)
  calc ‖iteratedFDeriv ℝ k (fun p ↦ L₁ p + Lζ p) (q, s) + iteratedFDeriv ℝ k H (q, s)‖
      ≤ ‖iteratedFDeriv ℝ k (fun p ↦ L₁ p + Lζ p) (q, s)‖ + ‖iteratedFDeriv ℝ k H (q, s)‖ :=
        norm_add_le _ _
    _ ≤ (1 + |σ| * ‖ζ‖) + B := add_le_add hlin_bd (hB_bd q s hs)
    _ ≤ (1 + B) * (1 + ‖ζ‖) + |σ| * (1 + ‖ζ‖) := by nlinarith [hB_nn, abs_nonneg σ]
    _ = (1 + B + |σ|) * (1 + ‖ζ‖) := by ring

private lemma norm_iteratedFDeriv_stepPath2_le (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : STVec) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ k →
      ‖iteratedFDeriv ℝ k (fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) (q, s)‖ ≤ A := by
  let L₁ : STVec × ℝ →L[ℝ] STVec := ContinuousLinearMap.fst ℝ STVec ℝ
  let Q : STVec × ℝ → STVec := fun p ↦ (-(p.2 ^ 2 / 2), 0)
  have hQ_cd : ContDiff ℝ ∞ Q :=
    (((contDiff_snd.pow 2).div_const 2).neg).prodMk contDiff_const
  have hL₁_norm : ‖L₁‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa [L₁] using norm_fst_le p
  let K : Set (STVec × ℝ) := {((0 : STVec))} ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨((0, 0), 0), ⟨by simp, left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨pmax, _, hmax⟩ := hK.exists_isMaxOn hK_ne
    ((hQ_cd.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
  refine ⟨1 + max ‖iteratedFDeriv ℝ k Q pmax‖ 0, by positivity, fun q s hs hk ↦ ?_⟩
  have hsplit : (fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) = (fun p ↦ L₁ p + 0) + Q :=
    funext fun p ↦ by
      refine Prod.ext (by simp [stepPath2, L₁, Q, sub_eq_add_neg]) ?_
      simp [stepPath2, L₁, Q]
  rw [hsplit, iteratedFDeriv_add_apply
    ((L₁.contDiff.add contDiff_const).contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hQ_cd.contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω)))]
  have hlin_bd := (norm_iteratedFDeriv_clm_add_const_le L₁ 0 hk (q, s)).trans hL₁_norm
  have hq_eq : iteratedFDeriv ℝ k Q (q, s) = iteratedFDeriv ℝ k Q ((0 : STVec), s) := by
    have hcomp : (fun z : STVec × ℝ ↦ Q (z + (q, 0))) = Q := funext fun z ↦ by
      simp [Q]
    have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Q) k (q, (0 : ℝ)) ((0 : STVec), s)
    rw [hcomp] at hsh
    have hp : (q, s) = ((0 : STVec), s) + (q, (0 : ℝ)) :=
      Prod.ext (zero_add q).symm (add_zero s).symm
    rw [hp, ← hsh]
  have hq_bd : ‖iteratedFDeriv ℝ k Q (q, s)‖ ≤ max ‖iteratedFDeriv ℝ k Q pmax‖ 0 := by
    rw [hq_eq]
    exact (hmax ⟨Set.mem_singleton _, hs⟩).trans (le_max_left _ _)
  exact (norm_add_le _ _).trans (add_le_add hlin_bd hq_bd)

/-- Joint `(q, s)` smoothness of `stepDiffFun` for fixed `ζ`. -/
theorem contDiff_stepDiffFun_joint (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) (ζ : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepDiffFun v σ f p.1 ζ p.2) := by
  have hf_cd := contDiff_liftFun2 hf
  have hγ1 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) := by
    have heq : (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) =
        fun p ↦ p.1 + stepDetOffset v p.1 p.2 + (0, (σ * p.2) • ζ) := funext fun p ↦
      stepPath1_eq v σ p.1 ζ p.2
    rw [heq]
    exact (contDiff_fst.add (contDiff_stepDetOffset v)).add
      (contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).smul contDiff_const))
  have hγ2 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) :=
    ((contDiff_fst.comp contDiff_fst).sub ((contDiff_snd.pow 2).div_const 2)).prodMk
      (contDiff_snd.comp contDiff_fst)
  exact (hf_cd.comp hγ1).sub (hf_cd.comp hγ2)

private abbrev FullStepArg := STVec × ((Fin 2 → ℝ) × ℝ)

private def timeDerivFull (H : FullStepArg → ℝ) (w : FullStepArg) : ℝ :=
  fderiv ℝ H w ((0 : STVec), ((0 : Fin 2 → ℝ), (1 : ℝ)))

private lemma contDiff_timeDerivFull {H : FullStepArg → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (timeDerivFull H) :=
  (hH.fderiv_right (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private lemma contDiff_iterate_timeDerivFull {H : FullStepArg → ℝ} (hH : ContDiff ℝ ∞ H) (k : ℕ) :
    ContDiff ℝ ∞ (timeDerivFull^[k] H) := by
  induction k with
  | zero => exact hH
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_timeDerivFull ih

private lemma iteratedDeriv_eq_iterate_timeDerivFull {H : FullStepArg → ℝ} (hH : ContDiff ℝ ∞ H)
    (k : ℕ) (q : STVec) (ζ : Fin 2 → ℝ) (s : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ H (q, (ζ, u))) s = (timeDerivFull^[k] H) (q, (ζ, s)) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : (iteratedDeriv k fun u : ℝ ↦ H (q, (ζ, u))) =
        (timeDerivFull^[k] H) ∘ fun u : ℝ ↦ (q, (ζ, u)) := funext fun u ↦ ih u
    have hd : HasDerivAt (fun u : ℝ ↦ (q, (ζ, u)))
        ((0 : STVec), ((0 : Fin 2 → ℝ), (1 : ℝ))) s :=
      (hasDerivAt_const s q).prodMk ((hasDerivAt_const s ζ).prodMk (hasDerivAt_id s))
    have hcomp := (((contDiff_iterate_timeDerivFull hH k).differentiable
      (by decide) (q, (ζ, s))).hasFDerivAt).comp_hasDerivAt s hd
    rw [hfun, hcomp.deriv]
    rfl

/-- Joint `(q, ζ, s)` smoothness of `iteratedDeriv k (stepDiffFun v σ f q ζ) s` for all `k`. -/
theorem contDiff_stepDiffFun_iteratedDeriv (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) (k : ℕ) :
    ContDiff ℝ ∞ (fun w : STVec × ((Fin 2 → ℝ) × ℝ) ↦
      iteratedDeriv k (stepDiffFun v σ f w.1 w.2.1) w.2.2) := by
  let H : FullStepArg → ℝ := fun w ↦ stepDiffFun v σ f w.1 w.2.1 w.2.2
  have hf_cd := contDiff_liftFun2 hf
  have hγ1 : ContDiff ℝ ∞ (fun w : FullStepArg ↦ stepPath1 v σ w.1 w.2.1 w.2.2) := by
    have heq : (fun w : FullStepArg ↦ stepPath1 v σ w.1 w.2.1 w.2.2) =
        fun w ↦ w.1 + stepDetOffset v w.1 w.2.2 + (0, (σ * w.2.2) • w.2.1) := funext fun w ↦
      stepPath1_eq v σ w.1 w.2.1 w.2.2
    rw [heq]
    exact (contDiff_fst.add ((contDiff_stepDetOffset v).comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).add
      (contDiff_const.prodMk ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).smul
        (contDiff_fst.comp contDiff_snd)))
  have hγ2 : ContDiff ℝ ∞ (fun w : FullStepArg ↦ stepPath2 w.1 w.2.2) :=
    ((contDiff_fst.comp contDiff_fst).sub
      (((contDiff_snd.comp contDiff_snd).pow 2).div_const 2)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hH : ContDiff ℝ ∞ H := (hf_cd.comp hγ1).sub (hf_cd.comp hγ2)
  have heq : (fun w : FullStepArg ↦ iteratedDeriv k (stepDiffFun v σ f w.1 w.2.1) w.2.2) =
      timeDerivFull^[k] H := funext fun w ↦
    iteratedDeriv_eq_iterate_timeDerivFull hH k w.1 w.2.1 w.2.2
  rw [heq]
  exact contDiff_iterate_timeDerivFull hH k

/-- Uniform bound on all `(q, s)`-derivatives of `stepDiffFun` for `s ∈ [0, 1]`. -/
theorem norm_iteratedFDeriv_stepDiffFun_le (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : STVec) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ ζ : Fin 2 → ℝ,
      ‖iteratedFDeriv ℝ m (fun p : STVec × ℝ ↦ stepDiffFun v σ f p.1 ζ p.2) (q, s)‖ ≤
        C * (1 + ‖ζ‖) ^ m := by
  choose Mf hMf_nn hMf_bd using fun k : ℕ ↦ exists_norm_iteratedFDeriv_liftFun2_le hf k
  choose A₁ hA1_nn hA1_bd using fun k : ℕ ↦ norm_iteratedFDeriv_stepPath1_le v σ k
  choose A₂ hA2_nn hA2_bd using fun k : ℕ ↦ norm_iteratedFDeriv_stepPath2_le k
  let Amax : ℝ := 1 + (∑ k ∈ Finset.range (m + 1), A₁ k) + ∑ k ∈ Finset.range (m + 1), A₂ k
  have hAmax_ge : 1 ≤ Amax := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range (m + 1), A₁ k := Finset.sum_nonneg fun k _ ↦ hA1_nn k
    have h2 : 0 ≤ ∑ k ∈ Finset.range (m + 1), A₂ k := Finset.sum_nonneg fun k _ ↦ hA2_nn k
    dsimp only [Amax]; linarith
  let Msum : ℝ := ∑ c : OrderedFinpartition m, Mf c.length
  have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun c _ ↦ hMf_nn c.length
  let C : ℝ := 2 * Amax ^ m * Msum
  refine ⟨C, by positivity, fun q s hs ζ ↦ ?_⟩
  have hf_cd := contDiff_liftFun2 hf
  have hγ1 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) := by
    have heq : (fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) =
        fun p ↦ p.1 + stepDetOffset v p.1 p.2 + (0, (σ * p.2) • ζ) := funext fun p ↦
      stepPath1_eq v σ p.1 ζ p.2
    rw [heq]
    exact (contDiff_fst.add (contDiff_stepDetOffset v)).add
      (contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).smul contDiff_const))
  have hγ2 : ContDiff ℝ ∞ (fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) :=
    ((contDiff_fst.comp contDiff_fst).sub ((contDiff_snd.pow 2).div_const 2)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hsplit : (fun p : STVec × ℝ ↦ stepDiffFun v σ f p.1 ζ p.2) =
      liftFun2 f ∘ (fun p ↦ stepPath1 v σ p.1 ζ p.2) -
        liftFun2 f ∘ (fun p ↦ stepPath2 p.1 p.2) := rfl
  rw [hsplit, iteratedFDeriv_sub_apply
    ((hf_cd.comp hγ1).contDiffAt.of_le (by simp)) ((hf_cd.comp hγ2).contDiffAt.of_le (by simp))]
  have h1z : 1 ≤ 1 + ‖ζ‖ := le_add_of_nonneg_right (norm_nonneg ζ)
  have hcomp1 := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
    (hf_cd.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hγ1.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (B := Amax * (1 + ‖ζ‖)) fun k hk1 hkm ↦ by
      have hAk : A₁ k ≤ Amax := by
        have hs1 : A₁ k ≤ ∑ r ∈ Finset.range (m + 1), A₁ r :=
          Finset.single_le_sum (f := A₁) (fun r _ ↦ hA1_nn r)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
        have hs2 : 0 ≤ ∑ r ∈ Finset.range (m + 1), A₂ r := Finset.sum_nonneg fun r _ ↦ hA2_nn r
        dsimp only [Amax]; linarith
      exact (hA1_bd k q s hs ζ hk1).trans (mul_le_mul_of_nonneg_right hAk (by positivity))
  have hcomp2 := ContDiffAt.norm_iteratedFDeriv_comp_le_sum
    (hf_cd.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (hγ2.contDiffAt.of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    (B := Amax) fun k hk1 hkm ↦ by
      have hAk : A₂ k ≤ Amax := by
        have hs1 : 0 ≤ ∑ r ∈ Finset.range (m + 1), A₁ r := Finset.sum_nonneg fun r _ ↦ hA1_nn r
        have hs2 : A₂ k ≤ ∑ r ∈ Finset.range (m + 1), A₂ r :=
          Finset.single_le_sum (f := A₂) (fun r _ ↦ hA2_nn r)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
        dsimp only [Amax]; linarith
      exact (hA2_bd k q s hs hk1).trans hAk
  have hmax1 : max 1 (Amax * (1 + ‖ζ‖)) = Amax * (1 + ‖ζ‖) :=
    max_eq_right (one_le_mul_of_one_le_of_one_le hAmax_ge h1z)
  have hmax2 : max 1 Amax = Amax := max_eq_right hAmax_ge
  rw [hmax1, mul_pow] at hcomp1
  rw [hmax2] at hcomp2
  have hs1 : ∑ c : OrderedFinpartition m,
      ‖iteratedFDeriv ℝ c.length (liftFun2 f) (stepPath1 v σ q ζ s)‖ ≤ Msum :=
    Finset.sum_le_sum fun c _ ↦ hMf_bd c.length _
  have hs2 : ∑ c : OrderedFinpartition m,
      ‖iteratedFDeriv ℝ c.length (liftFun2 f) (stepPath2 q s)‖ ≤ Msum :=
    Finset.sum_le_sum fun c _ ↦ hMf_bd c.length _
  have hbd1 : ‖iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2)
      (q, s)‖ ≤ Amax ^ m * Msum * (1 + ‖ζ‖) ^ m := by
    calc ‖iteratedFDeriv ℝ m _ (q, s)‖
        ≤ Amax ^ m * (1 + ‖ζ‖) ^ m * ∑ c : OrderedFinpartition m,
            ‖iteratedFDeriv ℝ c.length (liftFun2 f) (stepPath1 v σ q ζ s)‖ := hcomp1
      _ ≤ Amax ^ m * (1 + ‖ζ‖) ^ m * Msum :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = Amax ^ m * Msum * (1 + ‖ζ‖) ^ m := by ring
  have hbd2 : ‖iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) (q, s)‖ ≤
      Amax ^ m * Msum * (1 + ‖ζ‖) ^ m := by
    have h1pow : (1 : ℝ) ≤ (1 + ‖ζ‖) ^ m := one_le_pow₀ h1z
    calc ‖iteratedFDeriv ℝ m _ (q, s)‖
        ≤ Amax ^ m * ∑ c : OrderedFinpartition m,
            ‖iteratedFDeriv ℝ c.length (liftFun2 f) (stepPath2 q s)‖ := hcomp2
      _ ≤ Amax ^ m * Msum := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ ≤ Amax ^ m * Msum * (1 + ‖ζ‖) ^ m := le_mul_of_one_le_right (by positivity) h1pow
  calc ‖iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) (q, s) -
          iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) (q, s)‖
      ≤ ‖iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath1 v σ p.1 ζ p.2) (q, s)‖ +
          ‖iteratedFDeriv ℝ m (liftFun2 f ∘ fun p : STVec × ℝ ↦ stepPath2 p.1 p.2) (q, s)‖ :=
        norm_sub_le _ _
    _ ≤ Amax ^ m * Msum * (1 + ‖ζ‖) ^ m + Amax ^ m * Msum * (1 + ‖ζ‖) ^ m :=
        add_le_add hbd1 hbd2
    _ = C * (1 + ‖ζ‖) ^ m := by dsimp only [C]; ring

private def timeDerivOp (H : STVec × ℝ → ℝ) (p : STVec × ℝ) : ℝ :=
  fderiv ℝ H p ((0 : STVec), (1 : ℝ))

private lemma contDiff_timeDerivOp {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (timeDerivOp H) :=
  (hH.fderiv_right (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private lemma contDiff_iterate_timeDerivOp {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (k : ℕ) :
    ContDiff ℝ ∞ (timeDerivOp^[k] H) := by
  induction k with
  | zero => exact hH
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_timeDerivOp ih

private lemma iteratedDeriv_eq_iterate_timeDerivOp {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (k : ℕ) (q : STVec) (s : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ H (q, u)) s = (timeDerivOp^[k] H) (q, s) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : (iteratedDeriv k fun u : ℝ ↦ H (q, u)) =
        (timeDerivOp^[k] H) ∘ fun u : ℝ ↦ (q, u) := funext fun u ↦ ih u
    have hd : HasDerivAt (fun u : ℝ ↦ (q, u)) ((0 : STVec), (1 : ℝ)) s :=
      (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
    have hcomp := (((contDiff_iterate_timeDerivOp hH k).differentiable
      (by decide) (q, s)).hasFDerivAt).comp_hasDerivAt s hd
    rw [hfun, hcomp.deriv]
    rfl

private lemma norm_iteratedFDeriv_timeDerivOp_le {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (j : ℕ) (p : STVec × ℝ) :
    ‖iteratedFDeriv ℝ j (timeDerivOp H) p‖ ≤ ‖iteratedFDeriv ℝ (j + 1) H p‖ := by
  let eval1 : ((STVec × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : STVec), (1 : ℝ))
  have heval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    have h1 : ‖((0 : STVec), (1 : ℝ))‖ = 1 := by
      change max ‖(0 : STVec)‖ ‖(1 : ℝ)‖ = 1
      simp
    calc ‖eval1 M‖ = ‖M ((0 : STVec), (1 : ℝ))‖ := rfl
      _ ≤ ‖M‖ * ‖((0 : STVec), (1 : ℝ))‖ := M.le_opNorm _
      _ = 1 * ‖M‖ := by rw [h1, mul_one, one_mul]
  have hcomp := eval1.iteratedFDeriv_comp_left
    ((hH.fderiv_right (by decide : ((∞ : ℕ∞ω) + 1) ≤ (∞ : ℕ∞ω))).contDiffAt.of_le
      (by simp : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
    le_rfl (x := p)
  have heq : timeDerivOp H = eval1 ∘ fderiv ℝ H := rfl
  rw [heq, hcomp]
  refine (eval1.norm_compContinuousMultilinearMap_le _).trans ?_
  calc ‖eval1‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ H) p‖
      ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ H) p‖ :=
        mul_le_mul_of_nonneg_right heval1 (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (j + 1) H p‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma norm_iteratedFDeriv_iterate_timeDerivOp_le {H : STVec × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (k j : ℕ) (p : STVec × ℝ) :
    ‖iteratedFDeriv ℝ j (timeDerivOp^[k] H) p‖ ≤ ‖iteratedFDeriv ℝ (j + k) H p‖ := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖iteratedFDeriv ℝ j (timeDerivOp (timeDerivOp^[k] H)) p‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) (timeDerivOp^[k] H) p‖ :=
          norm_iteratedFDeriv_timeDerivOp_le (contDiff_iterate_timeDerivOp hH k) j p
      _ ≤ ‖iteratedFDeriv ℝ (j + 1 + k) H p‖ := ih (j + 1)
      _ = ‖iteratedFDeriv ℝ (j + (k + 1)) H p‖ := by rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- Uniform-in-`(q, s)` derivative bound for `iteratedDeriv k (stepDiffFun v σ f · ζ)`. -/
theorem norm_iteratedFDeriv_stepDiffFun_deriv_le (v : VelocityField 2) (σ : ℝ)
    {f : SpaceTimeTorus 2 → ℝ} (hf : IsSmoothSpaceTime 2 f) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : STVec) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ ζ : Fin 2 → ℝ,
      ‖iteratedFDeriv ℝ j (fun z : STVec ↦ iteratedDeriv k (stepDiffFun v σ f z ζ) s) q‖ ≤
        C * (1 + ‖ζ‖) ^ (j + k) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := norm_iteratedFDeriv_stepDiffFun_le v σ hf (j + k)
  refine ⟨C, hC_nn, fun q s hs ζ ↦ ?_⟩
  let H : STVec × ℝ → ℝ := fun p ↦ stepDiffFun v σ f p.1 ζ p.2
  have hH_cd : ContDiff ℝ ∞ H := contDiff_stepDiffFun_joint v σ hf ζ
  let G : STVec × ℝ → ℝ := timeDerivOp^[k] H
  have hG_cd : ContDiff ℝ ∞ G := contDiff_iterate_timeDerivOp hH_cd k
  let ι : STVec →ᴬ[ℝ] STVec × ℝ :=
    { toFun := fun z ↦ (z, s)
      linear := LinearMap.inl ℝ STVec ℝ
      map_vadd' := fun p w ↦ by simp
      cont := by fun_prop }
  have hι_norm : ‖ι.contLinear‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [one_mul]; change ‖(z, (0 : ℝ))‖ ≤ ‖z‖
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg z)]
  have hfn : (fun z : STVec ↦ iteratedDeriv k (stepDiffFun v σ f z ζ) s) = G ∘ ⇑ι := funext fun z ↦
    iteratedDeriv_eq_iterate_timeDerivOp hH_cd k z s
  have hTS : HasFTaylorSeriesUpTo (⊤ : ℕ∞) G (ftaylorSeries ℝ G) := hG_cd.ftaylorSeries
  have hTS_comp : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (G ∘ ⇑ι)
      (fun z n ↦ (ftaylorSeries ℝ G (ι z) n).compContinuousLinearMap fun _ ↦ ι.contLinear) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp
      ((hTS.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ι)
  have hcomp_eq : iteratedFDeriv ℝ j (G ∘ ⇑ι) q =
      (iteratedFDeriv ℝ j G (q, s)).compContinuousLinearMap fun _ ↦ ι.contLinear := by
    rw [← hTS_comp.eq_iteratedFDeriv (by simp) q, ← hTS.eq_iteratedFDeriv (by simp) (q, s)]
    rfl
  rw [hfn, hcomp_eq]
  refine ((iteratedFDeriv ℝ j G (q, s)).norm_compContinuousLinearMap_le _).trans ?_
  have hprod_le : ∏ _i : Fin j, ‖ι.contLinear‖ ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hι_norm
  calc ‖iteratedFDeriv ℝ j G (q, s)‖ * ∏ _i : Fin j, ‖ι.contLinear‖
      ≤ ‖iteratedFDeriv ℝ j G (q, s)‖ * 1 := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j G (q, s)‖ := mul_one _
    _ ≤ ‖iteratedFDeriv ℝ (j + k) H (q, s)‖ :=
        norm_iteratedFDeriv_iterate_timeDerivOp_le hH_cd k j (q, s)
    _ ≤ C * (1 + ‖ζ‖) ^ (j + k) := hC_bd q s hs ζ

end SplittingTaylorPath

end Papers.arxiv_2106_00953
