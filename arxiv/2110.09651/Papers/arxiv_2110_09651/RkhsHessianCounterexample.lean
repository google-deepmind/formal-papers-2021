module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Liu, "Estimating the Arc Length of the
   Optimal ROC Curve and Lower Bounding the Maximal AUC", arXiv:2110.09651v3,
   https://arxiv.org/abs/2110.09651. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09651.RkhsCounterexamples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Probability.Density

/-!
# Appendix E Hessian-Difference Counterexample on a Four-Point Model

Formalizes Erratum #3 (Appendix E, `\label{sec:proof.them.1}`, lines 1263–1288) of Song Liu,
*Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal AUC*
(`arXiv:2110.09651v3`, `neurips_2022.tex`):

On the 4-point RKHS model `(fourPointPosMeasure, fourPointNegMeasure, fourPointFeature,
fourPointTarget)` on `Fin 4 → EuclideanSpace ℝ (Fin 2)` satisfying **all** standing assumptions
of Theorem 1 and Appendix E (Assumption 1 `IsStationaryScoreTarget`, Assumption 2
`HasLocalInteriorRegion`, Assumption 3 `InHessianRangePow ... 1`), bounded features `‖φ x‖ ≤ 1`,
`closedBall v* δ ⊆ arcFeasibleSet`, and the sharp line 1284 radius bound
`δ ≤ (4 * max B₊ B₋)⁻¹`, the constrained minimizer `ṽ` satisfies
`‖ũ‖ ^ 2 / 2 < ⟪s̃, (hessianOp v* - hessianOp (v* + α • ũ)) ũ⟫_ℝ` both at the midpoint
`α = 1 / 2` and for every `α ∈ [0, 1]` solving the Appendix E MVT equation.

## Main declarations

- `fourPointEta`, `fourPointFeature`, `fourPointPosWeights`, `fourPointNegWeights`,
  `fourPointPosMeasure`, `fourPointNegMeasure`, `fourPointTarget`:
  4-point RKHS model on `Fin 4 → EuclideanSpace ℝ (Fin 2)`.
- `isStationaryScoreTarget_fourPoint`: verification of Assumption 1 (`IsStationaryScoreTarget`).
- `hasLocalInteriorRegion_fourPoint`: verification of Assumption 2 (`HasLocalInteriorRegion`).
- `inHessianRangePow_fourPoint`: verification of Assumption 3 (`InHessianRangePow ... 1`).
- `exists_appE_hessianDiff_gt_half_normSq`: counterexample to Appendix E line 1287
  (`a ≤ ‖ũ‖² / 2`) under all standing assumptions.

## Source correspondence

`neurips_2022.tex`: App. E (`\label{sec:proof.them.1}`,
lines 1263–1288).

## Formalization notes

- Appendix E (`arXiv:2110.09651v3`, lines 1263–1288): `a ≤ ‖ũ‖² / 2` fails under
  `δ ≤ (4 * max(B₊, B₋))⁻¹` even when Assumptions 1, 2, and 3 all hold.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2110_09651

section FourPointModel

/-- Small vertical perturbation parameter `η = 10⁻⁶` for the 4-point model. -/
noncomputable def fourPointEta : ℝ := (10 : ℝ)⁻¹ ^ 6

/-- Feature map `φ : Fin 4 → EuclideanSpace ℝ (Fin 2)` for the 4-point model. -/
noncomputable def fourPointFeature (x : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match x with
  | 0 => WithLp.toLp 2 ![3 / 10, 5 * fourPointEta]
  | 1 => WithLp.toLp 2 ![3 / 5, -9 * fourPointEta]
  | 2 => WithLp.toLp 2 ![9 / 10, 9 * fourPointEta]
  | 3 => WithLp.toLp 2 ![3 / 10, 0]

/-- Positive class probability weights on `Fin 4`. -/
noncomputable def fourPointPosWeights (x : Fin 4) : ℝ :=
  match x with
  | 0 => 185411 / 708448
  | 1 => 196375 / 531336
  | 2 => 1429445 / 6376032
  | 3 => 1363 / 9432

/-- Negative class probability weights on `Fin 4`. -/
noncomputable def fourPointNegWeights (x : Fin 4) : ℝ :=
  match x with
  | 0 => 732047 / 1771120
  | 1 => 1526861 / 3985020
  | 2 => 2447209 / 15940080
  | 3 => 1 / 20

/-- Positive class probability measure on `Fin 4`. -/
noncomputable def fourPointPosMeasure : Measure (Fin 4) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (fourPointPosWeights x)

/-- Negative class probability measure on `Fin 4`. -/
noncomputable def fourPointNegMeasure : Measure (Fin 4) :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (fourPointNegWeights x)

/-- Stationary score vector `v* = ((10 / 3) * arcsin (5 / 13), 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fourPointTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(10 / 3 : ℝ) * Real.arcsin (5 / 13), 0]

private lemma fourPointEta_pos : 0 < fourPointEta := by norm_num [fourPointEta]

private lemma fourPointPosWeights_pos (x : Fin 4) : 0 < fourPointPosWeights x := by
  fin_cases x <;> norm_num [fourPointPosWeights]

private lemma fourPointNegWeights_pos (x : Fin 4) : 0 < fourPointNegWeights x := by
  fin_cases x <;> norm_num [fourPointNegWeights]

private lemma fourPointPosWeights_sum : ∑ x : Fin 4, fourPointPosWeights x = 1 := by
  simp [Fin.sum_univ_four, fourPointPosWeights]; norm_num

private lemma fourPointNegWeights_sum : ∑ x : Fin 4, fourPointNegWeights x = 1 := by
  simp [Fin.sum_univ_four, fourPointNegWeights]; norm_num

instance instIsProbabilityMeasureFourPointPos : IsProbabilityMeasure fourPointPosMeasure := by
  refine ⟨?_⟩
  rw [fourPointPosMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun x ↦ (fourPointPosWeights_pos x).le),
    integral_count, fourPointPosWeights_sum, ENNReal.ofReal_one]

instance instIsProbabilityMeasureFourPointNeg : IsProbabilityMeasure fourPointNegMeasure := by
  refine ⟨?_⟩
  rw [fourPointNegMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ fun x ↦ (fourPointNegWeights_pos x).le),
    integral_count, fourPointNegWeights_sum, ENNReal.ofReal_one]

private lemma integral_fourPointPos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) :
    ∫ x : Fin 4, f x ∂fourPointPosMeasure =
      fourPointPosWeights 0 • f 0 + fourPointPosWeights 1 • f 1 +
      fourPointPosWeights 2 • f 2 + fourPointPosWeights 3 • f 3 := by
  rw [fourPointPosMeasure, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun x ↦ (fourPointPosWeights_pos x).le),
    integral_count, Fin.sum_univ_four]

private lemma integral_fourPointNeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 4 → E) :
    ∫ x : Fin 4, f x ∂fourPointNegMeasure =
      fourPointNegWeights 0 • f 0 + fourPointNegWeights 1 • f 1 +
      fourPointNegWeights 2 • f 2 + fourPointNegWeights 3 • f 3 := by
  rw [fourPointNegMeasure, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_of_finite _).aemeasurable
      (ae_of_all _ fun x ↦ (fourPointNegWeights_pos x).le),
    integral_count, Fin.sum_univ_four]

private lemma inner_fourPointFeature (u : EuclideanSpace ℝ (Fin 2)) (x : Fin 4) :
    ⟪u, fourPointFeature x⟫_ℝ = u 0 * (fourPointFeature x) 0 + u 1 * (fourPointFeature x) 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma fourPoint_inner_0 (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, fourPointFeature 0⟫_ℝ = (3 / 10 : ℝ) * z 0 + 5 * fourPointEta * z 1 := by
  rw [inner_fourPointFeature]; simp [fourPointFeature]; ring

private lemma fourPoint_inner_1 (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, fourPointFeature 1⟫_ℝ = (3 / 5 : ℝ) * z 0 - 9 * fourPointEta * z 1 := by
  rw [inner_fourPointFeature]; simp [fourPointFeature]; ring

private lemma fourPoint_inner_2 (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, fourPointFeature 2⟫_ℝ = (9 / 10 : ℝ) * z 0 + 9 * fourPointEta * z 1 := by
  rw [inner_fourPointFeature]; simp [fourPointFeature]; ring

private lemma fourPoint_inner_3 (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, fourPointFeature 3⟫_ℝ = (3 / 10 : ℝ) * z 0 := by
  rw [inner_fourPointFeature]; simp [fourPointFeature]; ring

private lemma fourPoint_sin_one : Real.sin (Real.arcsin (5 / 13)) = 5 / 13 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

private lemma fourPoint_cos_one : Real.cos (Real.arcsin (5 / 13)) = 12 / 13 := by
  rw [Real.cos_arcsin, show (1 - (5 / 13 : ℝ) ^ 2) = (12 / 13) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma fourPoint_sin_two : Real.sin (2 * Real.arcsin (5 / 13)) = 120 / 169 := by
  rw [Real.sin_two_mul, fourPoint_sin_one, fourPoint_cos_one]; norm_num

private lemma fourPoint_cos_two : Real.cos (2 * Real.arcsin (5 / 13)) = 119 / 169 := by
  rw [Real.cos_two_mul, fourPoint_cos_one]; norm_num

private lemma fourPoint_sin_three : Real.sin (3 * Real.arcsin (5 / 13)) = 2035 / 2197 := by
  rw [show 3 * Real.arcsin (5 / 13) = 2 * Real.arcsin (5 / 13) + Real.arcsin (5 / 13) by ring,
    Real.sin_add, fourPoint_sin_two, fourPoint_cos_two, fourPoint_sin_one, fourPoint_cos_one]
  norm_num

private lemma fourPoint_cos_three : Real.cos (3 * Real.arcsin (5 / 13)) = 828 / 2197 := by
  rw [show 3 * Real.arcsin (5 / 13) = 2 * Real.arcsin (5 / 13) + Real.arcsin (5 / 13) by ring,
    Real.cos_add, fourPoint_cos_two, fourPoint_sin_two, fourPoint_cos_one, fourPoint_sin_one]
  norm_num

private lemma arcsin_five_thirteenths_bounds :
    (38 / 100 : ℝ) < Real.arcsin (5 / 13) ∧ Real.arcsin (5 / 13) < 2 / 5 := by
  have hpi := Real.pi_gt_three
  constructor
  · refine (Real.lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩).mpr ?_
    linarith [Real.sin_lt (x := 38 / 100) (by norm_num)]
  · refine (Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩).mpr ?_
    linarith [Real.sin_gt_sub_cube (x := 2 / 5) (by norm_num)]

/-- Every feature vector `fourPointFeature x` has norm at most `1`. -/
theorem norm_fourPointFeature_le_one (x : Fin 4) : ‖fourPointFeature x‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases x <;> simp [fourPointFeature, fourPointEta] <;> norm_num

private lemma inner_fourPointTarget_zero :
    ⟪fourPointTarget, fourPointFeature 0⟫_ℝ = Real.arcsin (5 / 13) := by
  rw [fourPoint_inner_0]; simp [fourPointTarget]; ring

private lemma inner_fourPointTarget_one :
    ⟪fourPointTarget, fourPointFeature 1⟫_ℝ = 2 * Real.arcsin (5 / 13) := by
  rw [fourPoint_inner_1]; simp [fourPointTarget]; ring

private lemma inner_fourPointTarget_two :
    ⟪fourPointTarget, fourPointFeature 2⟫_ℝ = 3 * Real.arcsin (5 / 13) := by
  rw [fourPoint_inner_2]; simp [fourPointTarget]; ring

private lemma inner_fourPointTarget_three :
    ⟪fourPointTarget, fourPointFeature 3⟫_ℝ = Real.arcsin (5 / 13) := by
  rw [fourPoint_inner_3]; simp [fourPointTarget]; ring

private lemma inner_fourPointTarget_mem_Icc (x : Fin 4) :
    ⟪fourPointTarget, fourPointFeature x⟫_ℝ ∈ Set.Icc (19 / 50 : ℝ) (6 / 5) := by
  obtain ⟨hlo, hhi⟩ := arcsin_five_thirteenths_bounds
  match x with
  | 0 => rw [inner_fourPointTarget_zero]; exact ⟨by linarith, by linarith⟩
  | 1 => rw [inner_fourPointTarget_one]; exact ⟨by linarith, by linarith⟩
  | 2 => rw [inner_fourPointTarget_two]; exact ⟨by linarith, by linarith⟩
  | 3 => rw [inner_fourPointTarget_three]; exact ⟨by linarith, by linarith⟩

private lemma popGradArcLoss_fourPointTarget :
    popGradArcLoss fourPointPosMeasure fourPointNegMeasure
      fourPointFeature fourPointTarget = 0 := by
  rw [popGradArcLoss_apply, integral_fourPointPos, integral_fourPointNeg,
    inner_fourPointTarget_zero, inner_fourPointTarget_one,
    inner_fourPointTarget_two, inner_fourPointTarget_three,
    fourPoint_sin_one, fourPoint_cos_one, fourPoint_sin_two, fourPoint_cos_two,
    fourPoint_sin_three, fourPoint_cos_three]
  ext i; fin_cases i <;>
    simp [fourPointPosWeights, fourPointNegWeights, fourPointFeature, fourPointEta] <;> norm_num

private lemma strictMono_popGrad_inner {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ x, ⟪v, fourPointFeature x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))
    (hw : ∀ x, ⟪w, fourPointFeature x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2))
    (hgrad_v : popGradArcLoss fourPointPosMeasure fourPointNegMeasure fourPointFeature v = 0)
    (hgrad_w : popGradArcLoss fourPointPosMeasure fourPointNegMeasure fourPointFeature w = 0) :
    v = w := by
  have hzero : ⟪popGradArcLoss fourPointPosMeasure fourPointNegMeasure fourPointFeature v -
      popGradArcLoss fourPointPosMeasure fourPointNegMeasure fourPointFeature w, v - w⟫_ℝ = 0 := by
    rw [hgrad_v, hgrad_w, sub_self, inner_zero_left]
  rw [popGradArcLoss_apply, popGradArcLoss_apply, integral_fourPointPos, integral_fourPointNeg,
    integral_fourPointPos, integral_fourPointNeg] at hzero
  have hcos_anti (x : Fin 4) : 0 ≤ (-Real.cos ⟪v, fourPointFeature x⟫_ℝ -
      (-Real.cos ⟪w, fourPointFeature x⟫_ℝ)) *
      (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ) := by
    have hpi : Real.pi / 2 ≤ Real.pi := half_le_self Real.pi_pos.le
    rcases le_total ⟪v, fourPointFeature x⟫_ℝ ⟪w, fourPointFeature x⟫_ℝ with hle | hge
    · have hc := Real.strictAntiOn_cos.antitoneOn ⟨(hv x).1, (hv x).2.trans hpi⟩
        ⟨(hw x).1, (hw x).2.trans hpi⟩ hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hc := Real.strictAntiOn_cos.antitoneOn ⟨(hw x).1, (hw x).2.trans hpi⟩
        ⟨(hv x).1, (hv x).2.trans hpi⟩ hge
      exact mul_nonneg (by linarith) (by linarith)
  have hsin_mono (x : Fin 4) : 0 ≤ (Real.sin ⟪v, fourPointFeature x⟫_ℝ -
      Real.sin ⟪w, fourPointFeature x⟫_ℝ) *
      (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ) := by
    have hneg_pi : -(Real.pi / 2) ≤ 0 := neg_nonpos.mpr Real.pi_div_two_pos.le
    rcases le_total ⟪v, fourPointFeature x⟫_ℝ ⟪w, fourPointFeature x⟫_ℝ with hle | hge
    · have hs := Real.strictMonoOn_sin.monotoneOn ⟨hneg_pi.trans (hv x).1, (hv x).2⟩
        ⟨hneg_pi.trans (hw x).1, (hw x).2⟩ hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hs := Real.strictMonoOn_sin.monotoneOn ⟨hneg_pi.trans (hw x).1, (hw x).2⟩
        ⟨hneg_pi.trans (hv x).1, (hv x).2⟩ hge
      exact mul_nonneg (by linarith) (by linarith)
  have hexp : ∑ x : Fin 4, (fourPointPosWeights x *
        ((-Real.cos ⟪v, fourPointFeature x⟫_ℝ - (-Real.cos ⟪w, fourPointFeature x⟫_ℝ)) *
          (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ)) +
      fourPointNegWeights x *
        ((Real.sin ⟪v, fourPointFeature x⟫_ℝ - Real.sin ⟪w, fourPointFeature x⟫_ℝ) *
          (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real] at hzero
    have hcomm (x : Fin 4) : ⟪fourPointFeature x, v - w⟫_ℝ =
        ⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ := by
      rw [real_inner_comm, inner_sub_left]
    simp_rw [hcomm] at hzero
    linarith
  have hterm_nn (x : Fin 4) : 0 ≤ fourPointPosWeights x *
        ((-Real.cos ⟪v, fourPointFeature x⟫_ℝ - (-Real.cos ⟪w, fourPointFeature x⟫_ℝ)) *
          (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ)) +
      fourPointNegWeights x *
        ((Real.sin ⟪v, fourPointFeature x⟫_ℝ - Real.sin ⟪w, fourPointFeature x⟫_ℝ) *
          (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ)) :=
    add_nonneg (mul_nonneg (fourPointPosWeights_pos x).le (hcos_anti x))
      (mul_nonneg (fourPointNegWeights_pos x).le (hsin_mono x))
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hexp
  have heq_inner (x : Fin 4) : ⟪v, fourPointFeature x⟫_ℝ = ⟪w, fourPointFeature x⟫_ℝ := by
    have hx := hall_zero x (Finset.mem_univ x)
    have hsin_z : (Real.sin ⟪v, fourPointFeature x⟫_ℝ - Real.sin ⟪w, fourPointFeature x⟫_ℝ) *
        (⟪v, fourPointFeature x⟫_ℝ - ⟪w, fourPointFeature x⟫_ℝ) = 0 := by
      have hp := mul_nonneg (fourPointPosWeights_pos x).le (hcos_anti x)
      have hq := fourPointNegWeights_pos x
      nlinarith [hsin_mono x]
    rcases mul_eq_zero.mp hsin_z with hs | hd
    · have hneg_pi : -(Real.pi / 2) ≤ 0 := neg_nonpos.mpr Real.pi_div_two_pos.le
      exact Real.strictMonoOn_sin.injOn ⟨hneg_pi.trans (hv x).1, (hv x).2⟩
        ⟨hneg_pi.trans (hw x).1, (hw x).2⟩ (sub_eq_zero.mp hs)
    · exact sub_eq_zero.mp hd
  have h0 := heq_inner 0
  have h3 := heq_inner 3
  rw [inner_fourPointFeature, inner_fourPointFeature] at h0 h3
  simp only [fourPointFeature, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, add_zero] at h0 h3
  have hv0 : v 0 = w 0 := by linarith
  have hv1 : v 1 = w 1 := by
    have hdiff : (v 1 - w 1) * (5 * fourPointEta) = 0 := by linarith [hv0, h0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
      (mul_pos (by norm_num) fourPointEta_pos).ne')
  ext i; fin_cases i <;> assumption

/-- Verification of **Assumption 1** (`IsStationaryScoreTarget`) on the 4-point model. -/
theorem isStationaryScoreTarget_fourPoint :
    IsStationaryScoreTarget fourPointPosMeasure fourPointNegMeasure
      fourPointFeature fourPointTarget := by
  have hfeas (x : Fin 4) : ⟪fourPointTarget, fourPointFeature x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2) := by
    have hm := inner_fourPointTarget_mem_Icc x
    exact ⟨by linarith [hm.1], by linarith [hm.2, Real.pi_gt_three]⟩
  refine ⟨popGradArcLoss_fourPointTarget, hfeas, fun w hw_grad hw_feas ↦ ?_⟩
  exact (strictMono_popGrad_inner hfeas hw_feas popGradArcLoss_fourPointTarget hw_grad).symm

/-- Verification of **Assumption 2** (`HasLocalInteriorRegion`) on the 4-point model with
shrinking radius `δ n = (1 / 10) * (n + 1)⁻¹`. -/
theorem hasLocalInteriorRegion_fourPoint :
    HasLocalInteriorRegion fourPointPosMeasure fourPointNegMeasure fourPointFeature
      fourPointTarget (fun n : ℕ ↦ (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹) := by
  refine ⟨fun m n hmn ↦ mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) (by norm_num),
    fun n ↦ by positivity, ?_⟩
  have heq_one : ∀ p : ℕ × ℕ,
      ((Measure.pi fun _ : Fin p.1 ↦ fourPointPosMeasure).prod
        (Measure.pi fun _ : Fin p.2 ↦ fourPointNegMeasure)).real
        {ω : (Fin p.1 → Fin 4) × (Fin p.2 → Fin 4) |
          ∀ v ∈ Metric.closedBall fourPointTarget
              ((fun n : ℕ ↦ (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹) (min p.1 p.2)),
            (∀ i, ⟪v, fourPointFeature (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
            (∀ j, ⟪v, fourPointFeature (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} = 1 := fun p ↦ by
    have huniv : {ω : (Fin p.1 → Fin 4) × (Fin p.2 → Fin 4) |
        ∀ v ∈ Metric.closedBall fourPointTarget
            ((fun n : ℕ ↦ (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹) (min p.1 p.2)),
          (∀ i, ⟪v, fourPointFeature (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
          (∀ j, ⟪v, fourPointFeature (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have hcast_nn : (0 : ℝ) ≤ ((min p.1 p.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hr_le : (1 / 10 : ℝ) * (((min p.1 p.2 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 / 10 :=
        mul_le_of_le_one_right (by norm_num) (inv_le_one_of_one_le₀ (by linarith))
      have hstep (x : Fin 4) : ⟪v, fourPointFeature x⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2) := by
        have hd : |⟪v, fourPointFeature x⟫_ℝ - ⟪fourPointTarget, fourPointFeature x⟫_ℝ| ≤
            1 / 10 := by
          rw [← inner_sub_left]
          calc |⟪v - fourPointTarget, fourPointFeature x⟫_ℝ|
              ≤ ‖v - fourPointTarget‖ * ‖fourPointFeature x‖ := abs_real_inner_le_norm _ _
            _ ≤ (1 / 10) * 1 := mul_le_mul (hv.trans hr_le) (norm_fourPointFeature_le_one x)
                (norm_nonneg _) (by norm_num)
            _ = 1 / 10 := mul_one _
        rw [abs_le] at hd
        have hm := inner_fourPointTarget_mem_Icc x
        exact ⟨by linarith [hm.1], by linarith [hm.2, Real.pi_gt_three]⟩
      exact ⟨fun i ↦ hstep (ω.1 i), fun j ↦ hstep (ω.2 j)⟩
    rw [huniv, probReal_univ]
  have hfun : (fun p : ℕ × ℕ ↦
      ((Measure.pi fun _ : Fin p.1 ↦ fourPointPosMeasure).prod
        (Measure.pi fun _ : Fin p.2 ↦ fourPointNegMeasure)).real
        {ω : (Fin p.1 → Fin 4) × (Fin p.2 → Fin 4) |
          ∀ v ∈ Metric.closedBall fourPointTarget
              ((fun n : ℕ ↦ (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹) (min p.1 p.2)),
            (∀ i, ⟪v, fourPointFeature (ω.1 i)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
            (∀ j, ⟪v, fourPointFeature (ω.2 j)⟫_ℝ ∈ Set.Ioo 0 (Real.pi / 2))}) = fun _ ↦ 1 :=
    funext heq_one
  change Tendsto _ _ _
  rw [hfun]
  exact tendsto_const_nhds

/-- First eigenvalue `μ₀ = 6256461 / 13624000` of `hessianOp` on the 4-point model. -/
noncomputable def fourPointMu0 : ℝ := 6256461 / 13624000

/-- Second eigenvalue `μ₁ = (2089151 / 27248) * η²` of `hessianOp` on the 4-point model. -/
noncomputable def fourPointMu1 : ℝ := (2089151 / 27248 : ℝ) * fourPointEta ^ 2

/-- Regularization parameter `lam = 10⁻¹⁰` for the 4-point counterexample. -/
noncomputable def fourPointLam : ℝ := (10 : ℝ)⁻¹ ^ 10

private lemma fourPoint_hessianOp_apply (u : EuclideanSpace ℝ (Fin 2)) :
    hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget u =
      WithLp.toLp 2 ![fourPointMu0 * u 0, fourPointMu1 * u 1] := by
  have hPos : Integrable (fun x ↦ Real.sin ⟪fourPointTarget, fourPointFeature x⟫_ℝ •
      InnerProductSpace.rankOne ℝ (fourPointFeature x) (fourPointFeature x))
      fourPointPosMeasure := .of_finite
  have hNeg : Integrable (fun x ↦ Real.cos ⟪fourPointTarget, fourPointFeature x⟫_ℝ •
      InnerProductSpace.rankOne ℝ (fourPointFeature x) (fourPointFeature x))
      fourPointNegMeasure := .of_finite
  have hcomm (x : Fin 4) : ⟪fourPointFeature x, u⟫_ℝ =
      u 0 * (fourPointFeature x) 0 + u 1 * (fourPointFeature x) 1 := by
    rw [real_inner_comm, inner_fourPointFeature]
  rw [hessianOp_apply_vec hPos hNeg u, integral_fourPointPos, integral_fourPointNeg,
    inner_fourPointTarget_zero, inner_fourPointTarget_one,
    inner_fourPointTarget_two, inner_fourPointTarget_three,
    fourPoint_sin_one, fourPoint_cos_one, fourPoint_sin_two, fourPoint_cos_two,
    fourPoint_sin_three, fourPoint_cos_three]
  simp only [hcomm]
  ext i; fin_cases i <;>
    simp [fourPointPosWeights, fourPointNegWeights, fourPointFeature,
      fourPointMu0, fourPointMu1] <;> ring

private lemma fourPoint_H_apply (u : EuclideanSpace ℝ (Fin 2)) :
    (hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget +
      fourPointLam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) u =
      WithLp.toLp 2 ![(fourPointMu0 + fourPointLam) * u 0,
        (fourPointMu1 + fourPointLam) * u 1] := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, fourPoint_hessianOp_apply]
  ext i; fin_cases i <;> simp <;> ring

/-- Verification of **Assumption 3** (`InHessianRangePow ... 1`) on the 4-point model. -/
theorem inHessianRangePow_fourPoint :
    InHessianRangePow fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget 1 :=
  by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let s : Set (EuclideanSpace ℝ (Fin 2)) := Set.range e
  let eqv : Fin 2 ≃ s := Equiv.ofInjective e e.orthonormal.linearIndependent.injective
  let b := HilbertBasis.mk ((orthonormal_subtype_range e.orthonormal.linearIndependent.injective).2
    e.orthonormal) (by rw [Subtype.range_coe]; exact le_of_eq e.dense_span.symm)
  let ν : s → ℝ := fun x ↦ if eqv.symm x = 0 then fourPointMu0 else fourPointMu1
  have he0 : e 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [e]
  have he1 : e 1 = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [e]
  have heig : ∀ x : s,
      hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget (b x) =
        ν x • b x := by
    intro x
    have hx_eq : b x = e (eqv.symm x) := by
      rw [show b x = (x : EuclideanSpace ℝ (Fin 2)) by simp [b, HilbertBasis.coe_mk]]
      simpa [eqv] using
        (Equiv.apply_ofInjective_symm e.orthonormal.linearIndependent.injective x).symm
    rw [hx_eq, fourPoint_hessianOp_apply]
    by_cases hk : eqv.symm x = 0
    · rw [hk, show ν x = fourPointMu0 by simp [ν, hk], he0]
      ext j; fin_cases j <;> simp
    · have hk1 : eqv.symm x = 1 := by omega
      rw [hk1, show ν x = fourPointMu1 by simp [ν, hk1], he1]
      ext j; fin_cases j <;> simp
  have hν_pos : ∀ x : s, 0 < ν x := fun x ↦ by
    dsimp [ν]; split_ifs <;> norm_num [fourPointMu0, fourPointMu1, fourPointEta]
  refine ⟨s, b, ν, heig, fun x ↦ (hν_pos x).le, fun x hx ↦ ?_, ?_⟩
  · rw [Real.rpow_one] at hx; exact absurd hx (hν_pos x).ne'
  · rw [HilbertBasis.inSpectralSpace_iff]
    let _ : Fintype s := Fintype.ofFinite s; exact (hasSum_fintype _).summable

end FourPointModel

section FourPointHelpers

private lemma fourPoint_closedBall_subset_arcFeasibleSet :
    Metric.closedBall fourPointTarget (1 / 10) ⊆
      arcFeasibleSet fourPointFeature ![2] ![1] := by
  intro v hv
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  have hstep (x : Fin 4) : ⟪v, fourPointFeature x⟫_ℝ ∈ Set.Icc 0 (Real.pi / 2) := by
    have hd : |⟪v, fourPointFeature x⟫_ℝ - ⟪fourPointTarget, fourPointFeature x⟫_ℝ| ≤ 1 / 10 := by
      rw [← inner_sub_left]
      calc |⟪v - fourPointTarget, fourPointFeature x⟫_ℝ|
          ≤ ‖v - fourPointTarget‖ * ‖fourPointFeature x‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 / 10) * 1 := mul_le_mul hv (norm_fourPointFeature_le_one x) (norm_nonneg _)
            (by norm_num)
        _ = 1 / 10 := mul_one _
    rw [abs_le] at hd
    have hm := inner_fourPointTarget_mem_Icc x
    exact ⟨by linarith [hm.1], by linarith [hm.2, Real.pi_gt_three]⟩
  rw [mem_arcFeasibleSet_iff]
  exact ⟨fun i ↦ hstep (![2] i), fun j ↦ hstep (![1] j)⟩

private lemma fourPoint_resolvent_bound :
    let H := hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget +
      fourPointLam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ bPos bNeg : EuclideanSpace ℝ (Fin 2),
      H bPos = (∫ x, fourPointFeature x ∂fourPointPosMeasure) ∧
      H bNeg = (∫ x, fourPointFeature x ∂fourPointNegMeasure) ∧
      (1 / 10 : ℝ) ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹ := by
  intro H
  have hexp_pos : ∫ x, fourPointFeature x ∂fourPointPosMeasure =
      WithLp.toLp 2 ![5795711 / 10626720, 0] := by
    rw [integral_fourPointPos]
    ext i; fin_cases i <;> simp [fourPointPosWeights, fourPointFeature, fourPointEta] <;> norm_num
  have hexp_neg : ∫ x, fourPointFeature x ∂fourPointNegMeasure =
      WithLp.toLp 2 ![13470971 / 26566800, 0] := by
    rw [integral_fourPointNeg]
    ext i; fin_cases i <;> simp [fourPointNegWeights, fourPointFeature, fourPointEta] <;> norm_num
  let cPos : ℝ := (5795711 / 10626720 : ℝ) / (fourPointMu0 + fourPointLam)
  let cNeg : ℝ := (13470971 / 26566800 : ℝ) / (fourPointMu0 + fourPointLam)
  let bPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cPos, 0]
  let bNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![cNeg, 0]
  have hden : 0 < fourPointMu0 + fourPointLam := by norm_num [fourPointMu0, fourPointLam]
  have hcPos_pos : 0 < cPos := div_pos (by norm_num) hden
  have hcNeg_pos : 0 < cNeg := div_pos (by norm_num) hden
  have hcPos_le : cPos ≤ 5 / 4 := by
    dsimp [cPos]; rw [div_le_iff₀ hden]; norm_num [fourPointMu0, fourPointLam]
  have hcNeg_le : cNeg ≤ 5 / 4 := by
    dsimp [cNeg]; rw [div_le_iff₀ hden]; norm_num [fourPointMu0, fourPointLam]
  have hnorm_pos : ‖bPos‖ = cPos := by
    rw [← Real.sqrt_sq (norm_nonneg bPos), EuclideanSpace.norm_sq_eq]
    simp [bPos, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hcPos_pos.le]
  have hnorm_neg : ‖bNeg‖ = cNeg := by
    rw [← Real.sqrt_sq (norm_nonneg bNeg), EuclideanSpace.norm_sq_eq]
    simp [bNeg, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hcNeg_pos.le]
  refine ⟨bPos, bNeg, ?_, ?_, ?_⟩
  · rw [fourPoint_H_apply, hexp_pos]
    ext i; fin_cases i
    · simp only [bPos, Matrix.cons_val_zero]; exact mul_div_cancel₀ _ hden.ne'
    · simp [bPos]
  · rw [fourPoint_H_apply, hexp_neg]
    ext i; fin_cases i
    · simp only [bNeg, Matrix.cons_val_zero]; exact mul_div_cancel₀ _ hden.ne'
    · simp [bNeg]
  · rw [hnorm_pos, hnorm_neg]
    have hmax_pos : 0 < 4 * max cPos cNeg := mul_pos (by norm_num) (lt_max_of_lt_left hcPos_pos)
    have hmax_le : 4 * max cPos cNeg ≤ 10 := by linarith [max_le hcPos_le hcNeg_le]
    exact (by norm_num : (1 / 10 : ℝ) = (10 : ℝ)⁻¹) ▸ (inv_le_inv₀ (by norm_num) hmax_pos).mpr
      hmax_le

private lemma fourPoint_kkt_bounds {vTilde : EuclideanSpace ℝ (Fin 2)}
    (hvT_mem : vTilde ∈ Metric.closedBall fourPointTarget (1 / 10))
    (hvT_min : IsMinOn (regArcObj fourPointFeature ![2] ![1] fourPointLam)
      (Metric.closedBall fourPointTarget (1 / 10)) vTilde) :
    ‖vTilde - fourPointTarget‖ = 1 / 10 ∧
      -(19 / 200 : ℝ) < (vTilde - fourPointTarget) 0 ∧
      (vTilde - fourPointTarget) 0 < -(3 / 50 : ℝ) ∧
      (3 / 100 : ℝ) < (vTilde - fourPointTarget) 1 ∧
      (vTilde - fourPointTarget) 1 ≤ 1 / 10 := by
  let u : EuclideanSpace ℝ (Fin 2) := vTilde - fourPointTarget
  have hu_le : ‖u‖ ≤ 1 / 10 := by simpa [Metric.mem_closedBall, dist_eq_norm, u] using hvT_mem
  have hu0_abs : |u 0| ≤ 1 / 10 :=
    (show |u 0| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (0 : Fin 2)).trans
      hu_le
  have hu1_abs : |u 1| ≤ 1 / 10 :=
    (show |u 1| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u (1 : Fin 2)).trans
      hu_le
  have hv_eq : vTilde = fourPointTarget + u := by dsimp [u]; abel
  let h₂ : ℝ := ⟪u, fourPointFeature 2⟫_ℝ
  let h₁ : ℝ := ⟪u, fourPointFeature 1⟫_ℝ
  have hh₂_eq : h₂ = (9 / 10 : ℝ) * u 0 + 9 * fourPointEta * u 1 := fourPoint_inner_2 u
  have hh₁_eq : h₁ = (3 / 5 : ℝ) * u 0 - 9 * fourPointEta * u 1 := fourPoint_inner_1 u
  have hh₂_abs : |h₂| ≤ 91 / 1000 := by
    rw [hh₂_eq, abs_le]
    have h1 := abs_le.mp hu0_abs; have h2 := abs_le.mp hu1_abs
    constructor <;> norm_num [fourPointEta] at * <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hh₁_abs : |h₁| ≤ 61 / 1000 := by
    rw [hh₁_eq, abs_le]
    have h1 := abs_le.mp hu0_abs; have h2 := abs_le.mp hu1_abs
    constructor <;> norm_num [fourPointEta] at * <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have ha₂_eq : ⟪vTilde, fourPointFeature 2⟫_ℝ = 3 * Real.arcsin (5 / 13) + h₂ := by
    rw [hv_eq, inner_add_left, inner_fourPointTarget_two]
  have ha₁_eq : ⟪vTilde, fourPointFeature 1⟫_ℝ = 2 * Real.arcsin (5 / 13) + h₁ := by
    rw [hv_eq, inner_add_left, inner_fourPointTarget_one]
  let g : EuclideanSpace ℝ (Fin 2) :=
    gradEmpiricalArcLoss fourPointFeature ![2] ![1] vTilde + fourPointLam • vTilde
  have hg_coord (i : Fin 2) : g i =
      -Real.cos (3 * Real.arcsin (5 / 13) + h₂) * (fourPointFeature 2) i +
        Real.sin (2 * Real.arcsin (5 / 13) + h₁) * (fourPointFeature 1) i +
        fourPointLam * vTilde i := by
    change (gradEmpiricalArcLoss fourPointFeature ![2] ![1] vTilde) i +
        fourPointLam * vTilde i = _
    rw [gradEmpiricalArcLoss_apply]
    simp [ha₂_eq, ha₁_eq]
  have hg1_bounds : -(19 : ℝ) * fourPointEta ≤ g 1 ∧ g 1 ≤ -(7 : ℝ) * fourPointEta := by
    rw [hg_coord 1]
    simp only [fourPointFeature, Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_toLp]
    have hv1 : vTilde 1 = u 1 := by simp [hv_eq, fourPointTarget]
    rw [hv1]
    have hcos_lip := Real.abs_cos_sub_cos_le (3 * Real.arcsin (5 / 13) + h₂)
      (3 * Real.arcsin (5 / 13))
    rw [add_sub_cancel_left] at hcos_lip
    have hcos_lip' := hcos_lip.trans hh₂_abs
    have hsin_lip := Real.abs_sin_sub_sin_le (2 * Real.arcsin (5 / 13) + h₁)
      (2 * Real.arcsin (5 / 13))
    rw [add_sub_cancel_left] at hsin_lip
    have hsin_lip' := hsin_lip.trans hh₁_abs
    rw [fourPoint_cos_three, abs_le] at hcos_lip'
    rw [fourPoint_sin_two, abs_le] at hsin_lip'
    have hu1_b := abs_le.mp hu1_abs
    constructor <;> norm_num [fourPointEta, fourPointLam] at * <;> linarith
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hg1_z : g 1 = 0 := by rw [h0]; simp
    linarith [hg1_bounds.2, fourPointEta_pos]
  have hkkt := isMinOn_closedBall_kkt (by norm_num : (0 : ℝ) < 1 / 10)
    (hasGradientAt_regArcObj fourPointFeature ![2] ![1] fourPointLam vTilde) hvT_mem hvT_min
  obtain ⟨hu_norm, ν, hν_pos, hg_eq⟩ := hkkt.2 hg_ne0
  have hg_eq' : g = -(2 * ν) • u := hg_eq
  have hg0_nu : g 0 = -(2 * ν) * u 0 := by
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg_eq'
    simpa only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using this
  have hg1_nu : g 1 = -(2 * ν) * u 1 := by
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hg_eq'
    simpa only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, neg_mul] using this
  have hu1_pos : 0 < u 1 := by
    have hg1_neg : g 1 < 0 := lt_of_le_of_lt hg1_bounds.2 (by norm_num [fourPointEta])
    nlinarith [hg1_nu, hν_pos, hg1_neg]
  have hg0_approx : |g 0 - (954 / 10985 + (220527 / 219700 : ℝ) * u 0)| ≤ 1 / 200 := by
    rw [hg_coord 0]
    simp only [fourPointFeature, Matrix.cons_val_zero, WithLp.ofLp_toLp]
    have hv0 : vTilde 0 = (10 / 3 : ℝ) * Real.arcsin (5 / 13) + u 0 := by
      simp [hv_eq, fourPointTarget]
    rw [hv0]
    have htc := abs_cos_sub_add_sin_mul_le (3 * Real.arcsin (5 / 13))
      (3 * Real.arcsin (5 / 13) + h₂)
    have hts := abs_sin_sub_sub_cos_mul_le (2 * Real.arcsin (5 / 13))
      (2 * Real.arcsin (5 / 13) + h₁)
    rw [add_sub_cancel_left, fourPoint_cos_three, fourPoint_sin_three] at htc
    rw [add_sub_cancel_left, fourPoint_sin_two, fourPoint_cos_two] at hts
    have hh₂_sq : h₂ ^ 2 ≤ (91 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs h₂]; exact pow_le_pow_left₀ (abs_nonneg h₂) hh₂_abs 2
    have hh₁_sq : h₁ ^ 2 ≤ (61 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs h₁]; exact pow_le_pow_left₀ (abs_nonneg h₁) hh₁_abs 2
    have htc' := abs_le.mp (htc.trans (mul_le_mul_of_nonneg_left hh₂_sq (by norm_num)))
    have hts' := abs_le.mp (hts.trans (mul_le_mul_of_nonneg_left hh₁_sq (by norm_num)))
    obtain ⟨hθ_lo, hθ_hi⟩ := arcsin_five_thirteenths_bounds
    have hu0_b := abs_le.mp hu0_abs
    have hu1_b := abs_le.mp hu1_abs
    rw [hh₂_eq] at htc'
    rw [hh₁_eq] at hts'
    rw [hh₂_eq, hh₁_eq, abs_le]
    constructor <;> norm_num [fourPointEta, fourPointLam] at * <;> linarith
  have hu0_gt : -(19 / 200 : ℝ) < u 0 := by
    by_contra hle
    have hle' : u 0 ≤ -(19 / 200 : ℝ) := not_lt.mp hle
    have hg0_neg : g 0 < 0 := by
      have h1 := (abs_le.mp hg0_approx).2
      linarith
    have hg0_pos : 0 < g 0 := by nlinarith [hg0_nu, hν_pos, hle']
    linarith
  have hsq_u : u 0 ^ 2 + u 1 ^ 2 = 1 / 100 := by
    have hu_norm' : ‖u‖ = 1 / 10 := hu_norm
    have h1 := congr_arg (· ^ 2) hu_norm'
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    norm_num at h1 ⊢
    exact h1
  have hu0_lt : u 0 < -(3 / 50 : ℝ) := by
    by_contra hge
    have hge' : -(3 / 50 : ℝ) ≤ u 0 := not_lt.mp hge
    have hg0_pos : (1 / 50 : ℝ) < g 0 := by
      have h1 := (abs_le.mp hg0_approx).1
      linarith
    have hu0_neg : u 0 < 0 := by
      by_contra hnn
      have h0 : 0 ≤ u 0 := not_lt.mp hnn
      have hneg : g 0 ≤ 0 := hg0_nu ▸ mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg zero_le_two hν_pos.le)) h0
      linarith
    have hcross : g 0 * u 1 = g 1 * u 0 := by rw [hg0_nu, hg1_nu]; ring
    have hu1_ge : (8 / 100 : ℝ) ≤ u 1 := by
      have hle_neg : -u 0 ≤ 3 / 50 := by linarith
      have hu0_sq : u 0 ^ 2 ≤ (3 / 50 : ℝ) ^ 2 := by
        rw [show u 0 ^ 2 = (-u 0) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) hle_neg 2
      have hsq_u1 : (8 / 100 : ℝ) ^ 2 ≤ u 1 ^ 2 := by linarith [hsq_u, hu0_sq]
      by_contra hlt
      have hlt' : u 1 < 8 / 100 := not_le.mp hlt
      have hsq_bad : u 1 ^ 2 < (8 / 100 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith) hlt'
      linarith
    have hlhs_ge : (16 / 10000 : ℝ) ≤ g 0 * u 1 := by
      have := mul_le_mul hg0_pos.le hu1_ge (by norm_num) (by linarith)
      linarith
    have hrhs_le : g 1 * u 0 ≤ 19 * fourPointEta * (3 / 50) := by
      have h1 : -g 1 ≤ 19 * fourPointEta := by linarith [hg1_bounds.1]
      have h2 : -u 0 ≤ 3 / 50 := by linarith [hge']
      have h3 : 0 ≤ -g 1 := by linarith [hg1_bounds.2, fourPointEta_pos]
      have h4 : 0 ≤ -u 0 := by linarith [hu0_neg]
      have hprod := mul_le_mul h1 h2 h4 (by linarith)
      linarith [hprod]
    norm_num [fourPointEta] at hrhs_le
    linarith [hcross, hlhs_ge, hrhs_le]
  have hu1_gt : (3 / 100 : ℝ) < u 1 := by
    have hlt_neg : -u 0 < 19 / 200 := by linarith
    have hu0_sq : u 0 ^ 2 < (19 / 200 : ℝ) ^ 2 := by
      rw [show u 0 ^ 2 = (-u 0) ^ 2 by ring]
      exact sq_lt_sq' (by linarith) hlt_neg
    have hsq_u1 : (3 / 100 : ℝ) ^ 2 < u 1 ^ 2 := by linarith [hsq_u, hu0_sq]
    by_contra hle
    have hle' : u 1 ≤ 3 / 100 := not_lt.mp hle
    have hsq_bad : u 1 ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hu1_pos.le hle' 2
    linarith
  exact ⟨hu_norm, hu0_gt, hu0_lt, hu1_gt, (abs_le.mp hu1_abs).2⟩

private lemma fourPoint_mvt_exists (vTilde sTilde : EuclideanSpace ℝ (Fin 2)) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1] vTilde -
          gradEmpiricalArcLoss fourPointFeature ![2] ![1] fourPointTarget⟫_ℝ =
        ⟪sTilde, empHessianOp fourPointFeature ![2] ![1]
          (fourPointTarget + α • (vTilde - fourPointTarget))
          (vTilde - fourPointTarget)⟫_ℝ := by
  let uTilde := vTilde - fourPointTarget
  let F : ℝ → ℝ := fun t ↦
    ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1] (fourPointTarget + t • uTilde)⟫_ℝ
  have hderiv : ∀ t : ℝ, HasDerivAt F
      ⟪sTilde, empHessianOp fourPointFeature ![2] ![1] (fourPointTarget + t • uTilde) uTilde⟫_ℝ
      t := fun t ↦ by
    have hpath : HasDerivAt (fun τ : ℝ ↦ fourPointTarget + τ • uTilde) uTilde t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const uTilde).const_add _
    have hf := (hasFDerivAt_gradEmpiricalArcLoss fourPointFeature ![2] ![1]
      (fourPointTarget + t • uTilde)).comp_hasDerivAt t hpath
    exact ((innerSL ℝ sTilde).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv (by simp)
  have hcont : ContinuousOn F (Set.Icc 0 1) := fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (Set.Ioo 0 1) :=
    fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
  obtain ⟨α, hα, hmv⟩ := exists_deriv_eq_slope F zero_lt_one hcont hdiff
  refine ⟨α, hα, ?_⟩
  rw [(hderiv α).deriv, sub_zero, div_one] at hmv
  have h1 : fourPointTarget + (1 : ℝ) • uTilde = vTilde := by rw [one_smul]; dsimp [uTilde]; abel
  have h0 : fourPointTarget + (0 : ℝ) • uTilde = fourPointTarget := by simp
  dsimp [F] at hmv
  rw [h1, h0, ← inner_sub_right] at hmv
  exact hmv.symm

private lemma fourPoint_s_bounds {vTilde sTilde : EuclideanSpace ℝ (Fin 2)}
    (hu0_gt : -(19 / 200 : ℝ) < (vTilde - fourPointTarget) 0)
    (hu0_lt : (vTilde - fourPointTarget) 0 < -(3 / 50 : ℝ))
    (hu1_gt : (3 / 100 : ℝ) < (vTilde - fourPointTarget) 1)
    (hs0 : sTilde 0 = (vTilde - fourPointTarget) 0 / (fourPointMu0 + fourPointLam))
    (hs1 : sTilde 1 = (vTilde - fourPointTarget) 1 / (fourPointMu1 + fourPointLam)) :
    (-(1 / 4 : ℝ) < sTilde 0 ∧ sTilde 0 < 0) ∧ (169 : ℝ) ≤ fourPointEta * sTilde 1 := by
  have h0g : -(19 / 200 : ℝ) < (vTilde - fourPointTarget) 0 := hu0_gt
  have h0l : (vTilde - fourPointTarget) 0 < 0 := by linarith only [hu0_lt]
  have h1g : (3 / 100 : ℝ) < (vTilde - fourPointTarget) 1 := hu1_gt
  have hs0_bounds : -(1 / 4 : ℝ) < sTilde 0 ∧ sTilde 0 < 0 := by
    have hden : 0 < fourPointMu0 + fourPointLam := by norm_num [fourPointMu0, fourPointLam]
    rw [hs0]
    refine ⟨(lt_div_iff₀ hden).mpr ?_, div_neg_of_neg_of_pos h0l hden⟩
    have hval : -(1 / 4 : ℝ) * (fourPointMu0 + fourPointLam) ≤ -(19 / 200 : ℝ) := by
      norm_num [fourPointMu0, fourPointLam]
    linarith only [hval, h0g]
  have heta_s1_ge : (169 : ℝ) ≤ fourPointEta * sTilde 1 := by
    have hden : 0 < fourPointMu1 + fourPointLam :=
      by norm_num [fourPointMu1, fourPointLam, fourPointEta]
    rw [hs1, ← mul_div_assoc, le_div_iff₀ hden]
    have hval : (169 : ℝ) * (fourPointMu1 + fourPointLam) ≤
        fourPointEta * (3 / 100 : ℝ) := by
      norm_num [fourPointMu1, fourPointLam, fourPointEta]
    have hmono := mul_le_mul_of_nonneg_left h1g.le fourPointEta_pos.le
    linarith only [hval, hmono]
  exact ⟨hs0_bounds, heta_s1_ge⟩

private lemma fourPoint_mvt_alpha_lower {vTilde sTilde : EuclideanSpace ℝ (Fin 2)}
    (hu0_gt : -(19 / 200 : ℝ) < (vTilde - fourPointTarget) 0)
    (hu0_lt : (vTilde - fourPointTarget) 0 < -(3 / 50 : ℝ))
    (hu1_gt : (3 / 100 : ℝ) < (vTilde - fourPointTarget) 1)
    (hu1_le : (vTilde - fourPointTarget) 1 ≤ 1 / 10)
    (hs0 : sTilde 0 = (vTilde - fourPointTarget) 0 / (fourPointMu0 + fourPointLam))
    (hs1 : sTilde 1 = (vTilde - fourPointTarget) 1 / (fourPointMu1 + fourPointLam))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (heq : ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1] vTilde -
        gradEmpiricalArcLoss fourPointFeature ![2] ![1] fourPointTarget⟫_ℝ =
      ⟪sTilde, empHessianOp fourPointFeature ![2] ![1]
        (fourPointTarget + α • (vTilde - fourPointTarget))
        (vTilde - fourPointTarget)⟫_ℝ) :
    1 / 4 ≤ α := by
  let uTilde := vTilde - fourPointTarget
  have hu0_gt' : -(19 / 200 : ℝ) < uTilde 0 := hu0_gt
  have hu0_lt' : uTilde 0 < -(3 / 50 : ℝ) := hu0_lt
  have hu1_gt' : (3 / 100 : ℝ) < uTilde 1 := hu1_gt
  have hu1_le' : uTilde 1 ≤ 1 / 10 := hu1_le
  let h₂ : ℝ := ⟪uTilde, fourPointFeature 2⟫_ℝ
  let h₁ : ℝ := ⟪uTilde, fourPointFeature 1⟫_ℝ
  let A₂ : ℝ := ⟪sTilde, fourPointFeature 2⟫_ℝ * h₂
  let A₁ : ℝ := ⟪sTilde, fourPointFeature 1⟫_ℝ * h₁
  let D₂ : ℝ := A₂ * h₂
  let D₁ : ℝ := -A₁ * h₁
  have hh₂_eq : h₂ = (9 / 10 : ℝ) * uTilde 0 + 9 * fourPointEta * uTilde 1 :=
    fourPoint_inner_2 uTilde
  have hh₁_eq : h₁ = (3 / 5 : ℝ) * uTilde 0 - 9 * fourPointEta * uTilde 1 :=
    fourPoint_inner_1 uTilde
  have hsφ₂_eq : ⟪sTilde, fourPointFeature 2⟫_ℝ =
      (9 / 10 : ℝ) * sTilde 0 + 9 * fourPointEta * sTilde 1 := fourPoint_inner_2 sTilde
  have hsφ₁_eq : ⟪sTilde, fourPointFeature 1⟫_ℝ =
      (3 / 5 : ℝ) * sTilde 0 - 9 * fourPointEta * sTilde 1 := fourPoint_inner_1 sTilde
  have hh₂_abs : |h₂| ≤ 9 / 100 := by
    rw [hh₂_eq, abs_le]; constructor <;> norm_num [fourPointEta] <;>
      linarith only [hu0_gt', hu0_lt', hu1_gt', hu1_le']
  have hh₁_abs : |h₁| ≤ 6 / 100 := by
    rw [hh₁_eq, abs_le]; constructor <;> norm_num [fourPointEta] <;>
      linarith only [hu0_gt', hu0_lt', hu1_gt', hu1_le']
  obtain ⟨hs0_bounds, heta_s1_ge⟩ := fourPoint_s_bounds hu0_gt hu0_lt hu1_gt hs0 hs1
  let K : ℝ := 9 * fourPointEta * sTilde 1 * uTilde 0 ^ 2
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos (by linarith only [heta_s1_ge]) (sq_pos_of_neg (by linarith only [hu0_lt']))
  have h_s2_bds : (899 / 900 : ℝ) * (9 * fourPointEta * sTilde 1) ≤
        ⟪sTilde, fourPointFeature 2⟫_ℝ ∧
      ⟪sTilde, fourPointFeature 2⟫_ℝ ≤ 9 * fourPointEta * sTilde 1 := by
    rw [hsφ₂_eq]; constructor <;> linarith only [hs0_bounds.1, hs0_bounds.2, heta_s1_ge]
  have h_h2_sq_bds : (809 / 1000 : ℝ) * uTilde 0 ^ 2 ≤ h₂ ^ 2 ∧
      h₂ ^ 2 ≤ (811 / 1000 : ℝ) * uTilde 0 ^ 2 := by
    have hh₂_lin : (9 / 10 : ℝ) * uTilde 0 ≤ h₂ ∧ h₂ ≤ (8999 / 10000 : ℝ) * uTilde 0 := by
      rw [hh₂_eq]; constructor <;> norm_num [fourPointEta] <;>
        linarith only [hu0_lt', hu1_gt', hu1_le']
    have hh₂_neg : h₂ ≤ 0 := by linarith only [hh₂_lin.2, hu0_lt']
    have hlo := pow_le_pow_left₀ (show (0 : ℝ) ≤ (8999 / 10000 : ℝ) * (-uTilde 0) by
        linarith only [hu0_lt']) (show (8999 / 10000 : ℝ) * (-uTilde 0) ≤ -h₂ by
        linarith only [hh₂_lin.2]) 2
    have hhi := pow_le_pow_left₀ (show (0 : ℝ) ≤ -h₂ by linarith only [hh₂_neg])
      (show -h₂ ≤ (9 / 10 : ℝ) * (-uTilde 0) by linarith only [hh₂_lin.1]) 2
    have hsq_pos : 0 ≤ uTilde 0 ^ 2 := sq_nonneg _
    have hsq_eq : (-h₂) ^ 2 = h₂ ^ 2 := by ring
    exact ⟨by
        have h1 : ((8999 / 10000 : ℝ) * (-uTilde 0)) ^ 2 =
            (80982001 / 100000000 : ℝ) * uTilde 0 ^ 2 := by ring
        linarith only [hlo, h1, hsq_pos, hsq_eq],
      by
        have h2 : ((9 / 10 : ℝ) * (-uTilde 0)) ^ 2 = (81 / 100 : ℝ) * uTilde 0 ^ 2 := by ring
        linarith only [hhi, h2, hsq_pos, hsq_eq]⟩
  have hD₂_bounds : (80 / 100 : ℝ) * K ≤ D₂ ∧ D₂ ≤ (82 / 100 : ℝ) * K := by
    have hD₂_eq : D₂ = ⟪sTilde, fourPointFeature 2⟫_ℝ * h₂ ^ 2 := by dsimp [D₂, A₂]; ring
    rw [hD₂_eq]
    have hes_pos : 0 < 9 * fourPointEta * sTilde 1 := by linarith only [heta_s1_ge]
    have hlo := mul_le_mul h_s2_bds.1 h_h2_sq_bds.1
      (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [h_s2_bds.1, hes_pos])
    have hhi := mul_le_mul h_s2_bds.2 h_h2_sq_bds.2 (sq_nonneg h₂) hes_pos.le
    refine ⟨?_, ?_⟩
    · calc (80 / 100 : ℝ) * K ≤ ((899 / 900 : ℝ) * (809 / 1000 : ℝ)) * K :=
          mul_le_mul_of_nonneg_right (by norm_num) hK_pos.le
        _ = (899 / 900 : ℝ) * (9 * fourPointEta * sTilde 1) *
              ((809 / 1000 : ℝ) * uTilde 0 ^ 2) := by dsimp [K]; ring
        _ ≤ _ := hlo
    · calc _ ≤ (9 * fourPointEta * sTilde 1) * ((811 / 1000 : ℝ) * uTilde 0 ^ 2) := hhi
        _ = (811 / 1000 : ℝ) * K := by dsimp [K]; ring
        _ ≤ (82 / 100 : ℝ) * K := mul_le_mul_of_nonneg_right (by norm_num) hK_pos.le
  have h_s1_bds : 9 * fourPointEta * sTilde 1 ≤ -⟪sTilde, fourPointFeature 1⟫_ℝ ∧
      -⟪sTilde, fourPointFeature 1⟫_ℝ ≤ (901 / 900 : ℝ) * (9 * fourPointEta * sTilde 1) := by
    rw [hsφ₁_eq]; constructor <;> linarith only [hs0_bounds.1, hs0_bounds.2, heta_s1_ge]
  have h_h1_sq_bds : (359 / 1000 : ℝ) * uTilde 0 ^ 2 ≤ h₁ ^ 2 ∧
      h₁ ^ 2 ≤ (361 / 1000 : ℝ) * uTilde 0 ^ 2 := by
    have hh₁_lin : (6001 / 10000 : ℝ) * uTilde 0 ≤ h₁ ∧ h₁ ≤ (3 / 5 : ℝ) * uTilde 0 := by
      rw [hh₁_eq]; constructor <;> norm_num [fourPointEta] <;>
        linarith only [hu0_lt', hu1_gt', hu1_le']
    have hh₁_neg : h₁ ≤ 0 := by linarith only [hh₁_lin.2, hu0_lt']
    have hlo := pow_le_pow_left₀ (show (0 : ℝ) ≤ (3 / 5 : ℝ) * (-uTilde 0) by
        linarith only [hu0_lt']) (show (3 / 5 : ℝ) * (-uTilde 0) ≤ -h₁ by
        linarith only [hh₁_lin.2]) 2
    have hhi := pow_le_pow_left₀ (show (0 : ℝ) ≤ -h₁ by linarith only [hh₁_neg])
      (show -h₁ ≤ (6001 / 10000 : ℝ) * (-uTilde 0) by linarith only [hh₁_lin.1]) 2
    have hsq_pos : 0 ≤ uTilde 0 ^ 2 := sq_nonneg _
    have hsq_eq : (-h₁) ^ 2 = h₁ ^ 2 := by ring
    exact ⟨by
        have h1 : ((3 / 5 : ℝ) * (-uTilde 0)) ^ 2 = (9 / 25 : ℝ) * uTilde 0 ^ 2 := by ring
        linarith only [hlo, h1, hsq_pos, hsq_eq],
      by
        have h2 : ((6001 / 10000 : ℝ) * (-uTilde 0)) ^ 2 =
            (36012001 / 100000000 : ℝ) * uTilde 0 ^ 2 := by ring
        linarith only [hhi, h2, hsq_pos, hsq_eq]⟩
  have hD₁_bounds : (35 / 100 : ℝ) * K ≤ D₁ ∧ D₁ ≤ (37 / 100 : ℝ) * K := by
    have hD₁_eq : D₁ = (-⟪sTilde, fourPointFeature 1⟫_ℝ) * h₁ ^ 2 := by dsimp [D₁, A₁]; ring
    rw [hD₁_eq]
    have hes_pos : 0 < 9 * fourPointEta * sTilde 1 := by linarith only [heta_s1_ge]
    have hlo := mul_le_mul h_s1_bds.1 h_h1_sq_bds.1
      (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [h_s1_bds.1, hes_pos])
    have hhi := mul_le_mul h_s1_bds.2 h_h1_sq_bds.2 (sq_nonneg h₁) (by positivity)
    refine ⟨?_, ?_⟩
    · calc (35 / 100 : ℝ) * K ≤ (359 / 1000 : ℝ) * K :=
          mul_le_mul_of_nonneg_right (by norm_num) hK_pos.le
        _ = (9 * fourPointEta * sTilde 1) * ((359 / 1000 : ℝ) * uTilde 0 ^ 2) := by
          dsimp [K]; ring
        _ ≤ _ := hlo
    · calc _ ≤ ((901 / 900 : ℝ) * (9 * fourPointEta * sTilde 1)) *
              ((361 / 1000 : ℝ) * uTilde 0 ^ 2) := hhi
        _ = ((901 / 900 : ℝ) * (361 / 1000 : ℝ)) * K := by dsimp [K]; ring
        _ ≤ (37 / 100 : ℝ) * K := mul_le_mul_of_nonneg_right (by norm_num) hK_pos.le
  let F : ℝ → ℝ := fun t ↦
    ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1] (fourPointTarget + t • uTilde)⟫_ℝ
  let F' : ℝ → ℝ := fun t ↦
    Real.sin (3 * Real.arcsin (5 / 13) + t * h₂) * A₂ +
      Real.cos (2 * Real.arcsin (5 / 13) + t * h₁) * A₁
  let F'' : ℝ → ℝ := fun t ↦
    Real.cos (3 * Real.arcsin (5 / 13) + t * h₂) * D₂ +
      Real.sin (2 * Real.arcsin (5 / 13) + t * h₁) * D₁
  have hF'_eq (t : ℝ) :
      ⟪sTilde, empHessianOp fourPointFeature ![2] ![1] (fourPointTarget + t • uTilde) uTilde⟫_ℝ =
        F' t := by
    rw [empHessianOp_apply]
    simp only [Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one, Matrix.cons_val_zero,
      inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_fourPointTarget_two, inner_fourPointTarget_one]
    dsimp [F', A₂, A₁, h₂, h₁]
    rw [real_inner_comm uTilde (fourPointFeature 2),
      real_inner_comm uTilde (fourPointFeature 1)]
    ring
  have hd1 (t : ℝ) : HasDerivAt F (F' t) t := by
    have hpath : HasDerivAt (fun τ : ℝ ↦ fourPointTarget + τ • uTilde) uTilde t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const uTilde).const_add _
    have hf := (hasFDerivAt_gradEmpiricalArcLoss fourPointFeature ![2] ![1]
      (fourPointTarget + t • uTilde)).comp_hasDerivAt t hpath
    exact ((innerSL ℝ sTilde).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv
      (by simpa [Function.comp_apply] using hF'_eq t)
  have hd2 (t : ℝ) : HasDerivAt F' (F'' t) t := by
    have ha2 : HasDerivAt (fun τ : ℝ ↦ 3 * Real.arcsin (5 / 13) + τ * h₂) h₂ t := by
      simpa using ((hasDerivAt_id t).mul_const h₂).const_add (3 * Real.arcsin (5 / 13))
    have ha1 : HasDerivAt (fun τ : ℝ ↦ 2 * Real.arcsin (5 / 13) + τ * h₁) h₁ t := by
      simpa using ((hasDerivAt_id t).mul_const h₁).const_add (2 * Real.arcsin (5 / 13))
    exact (((Real.hasDerivAt_sin _).comp t ha2).mul_const A₂ |>.add
      (((Real.hasDerivAt_cos _).comp t ha1).mul_const A₁)).congr_deriv
      (by dsimp [F'', D₁, D₂]; ring)
  let m₂ : ℝ := (44 / 100 : ℝ) * K
  let M₂ : ℝ := (68 / 100 : ℝ) * K
  have hF''_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, m₂ ≤ F'' t ∧ F'' t ≤ M₂ := fun t ht ↦ by
    have hcos_bd : 28 / 100 ≤ Real.cos (3 * Real.arcsin (5 / 13) + t * h₂) ∧
        Real.cos (3 * Real.arcsin (5 / 13) + t * h₂) ≤ 47 / 100 := by
      have hlip := Real.abs_cos_sub_cos_le (3 * Real.arcsin (5 / 13) + t * h₂)
        (3 * Real.arcsin (5 / 13))
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1, fourPoint_cos_three] at hlip
      have hle : t * |h₂| ≤ 9 / 100 :=
        (mul_le_mul ht.2 hh₂_abs (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [abs_le] at hlip; constructor <;> linarith only [hlip.1, hlip.2, hle]
    have hsin_bd : 64 / 100 ≤ Real.sin (2 * Real.arcsin (5 / 13) + t * h₁) ∧
        Real.sin (2 * Real.arcsin (5 / 13) + t * h₁) ≤ 78 / 100 := by
      have hlip := Real.abs_sin_sub_sin_le (2 * Real.arcsin (5 / 13) + t * h₁)
        (2 * Real.arcsin (5 / 13))
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1, fourPoint_sin_two] at hlip
      have hle : t * |h₁| ≤ 6 / 100 :=
        (mul_le_mul ht.2 hh₁_abs (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [abs_le] at hlip; constructor <;> linarith only [hlip.1, hlip.2, hle]
    dsimp [F'', m₂, M₂]
    have hD2_lo := mul_le_mul (show (28 / 100 : ℝ) ≤ _ from hcos_bd.1) hD₂_bounds.1
      (by linarith only [hK_pos]) (by linarith only [hcos_bd.1])
    have hD2_hi := mul_le_mul hcos_bd.2 hD₂_bounds.2 (by linarith only [hK_pos, hD₂_bounds.1])
      (by norm_num)
    have hD1_lo := mul_le_mul (show (64 / 100 : ℝ) ≤ _ from hsin_bd.1) hD₁_bounds.1
      (by linarith only [hK_pos]) (by linarith only [hsin_bd.1])
    have hD1_hi := mul_le_mul hsin_bd.2 hD₁_bounds.2 (by linarith only [hK_pos, hD₁_bounds.1])
      (by norm_num)
    constructor <;> linarith only [hK_pos, hD2_lo, hD2_hi, hD1_lo, hD1_hi]
  have hF'c : Continuous F' := continuous_iff_continuousAt.mpr fun τ ↦ (hd2 τ).continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun τ ↦ (hd1 τ).continuousAt
  have hF'_mono : ∀ t ∈ Set.Icc (0 : ℝ) 1, m₂ * t ≤ F' t - F' 0 ∧ F' t - F' 0 ≤ M₂ * t := by
    intro t ht
    let G₁ : ℝ → ℝ := fun τ ↦ F' τ - F' 0 - m₂ * τ
    let G₂ : ℝ → ℝ := fun τ ↦ M₂ * τ - (F' τ - F' 0)
    have hG1d (τ : ℝ) : HasDerivAt G₁ (F'' τ - m₂) τ :=
      ((hd2 τ).sub_const _).sub (((hasDerivAt_id τ).const_mul m₂).congr_deriv (mul_one m₂))
    have hG2d (τ : ℝ) : HasDerivAt G₂ (M₂ - F'' τ) τ :=
      (((hasDerivAt_id τ).const_mul M₂).congr_deriv (mul_one M₂)).sub ((hd2 τ).sub_const _)
    have hG1 : MonotoneOn G₁ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((hF'c.sub continuous_const).sub (continuous_const.mul continuous_id)).continuousOn)
      (fun τ _ ↦ (hG1d τ).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ (hG1d τ).deriv ▸ sub_nonneg.mpr (hF''_bounds τ (interior_subset hτ)).1
    have hG2 : MonotoneOn G₂ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((continuous_const.mul continuous_id).sub (hF'c.sub continuous_const)).continuousOn)
      (fun τ _ ↦ (hG2d τ).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ (hG2d τ).deriv ▸ sub_nonneg.mpr (hF''_bounds τ (interior_subset hτ)).2
    have hg1 := hG1 ⟨le_rfl, zero_le_one⟩ ht ht.1
    have hg2 := hG2 ⟨le_rfl, zero_le_one⟩ ht ht.1
    dsimp [G₁, G₂] at hg1 hg2; simp only [sub_self, mul_zero] at hg1 hg2
    exact ⟨by linarith only [hg1], by linarith only [hg2]⟩
  have hF_lower : m₂ / 2 ≤ F 1 - F 0 - F' 0 := by
    let H₁ : ℝ → ℝ := fun τ ↦ F τ - F 0 - F' 0 * τ - (m₂ / 2) * τ ^ 2
    have hH1_deriv (τ : ℝ) : HasDerivAt H₁ (F' τ - F' 0 - m₂ * τ) τ := by
      have hq : HasDerivAt (fun x : ℝ ↦ (m₂ / 2) * x ^ 2) (m₂ * τ) τ := by
        simpa using ((hasDerivAt_pow 2 τ).const_mul (m₂ / 2)).congr_deriv (by ring)
      exact ((((hd1 τ).sub_const _).sub
        ((hasDerivAt_id τ).const_mul (F' 0))).sub hq).congr_deriv (by ring)
    have hH1_mono : MonotoneOn H₁ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((((hFc.sub continuous_const).sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_pow 2))).continuousOn)
      (fun τ _ ↦ (hH1_deriv τ).differentiableAt.differentiableWithinAt)
      fun τ hτ ↦ (hH1_deriv τ).deriv ▸ sub_nonneg.mpr (hF'_mono τ (interior_subset hτ)).1
    have hh := hH1_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [H₁] at hh
    simp only [sub_self, mul_zero, zero_pow two_ne_zero, mul_one, one_pow] at hh
    linarith only [hh]
  have hF_eq_F' : F 1 - F 0 = F' α := by
    have h1 : fourPointTarget + (1 : ℝ) • uTilde = vTilde := by
      rw [one_smul]; dsimp [uTilde]; abel
    have h0 : fourPointTarget + (0 : ℝ) • uTilde = fourPointTarget := by simp
    change ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1]
        (fourPointTarget + (1 : ℝ) • uTilde)⟫_ℝ -
      ⟪sTilde, gradEmpiricalArcLoss fourPointFeature ![2] ![1]
        (fourPointTarget + (0 : ℝ) • uTilde)⟫_ℝ = F' α
    rw [h1, h0, ← inner_sub_right, heq, hF'_eq α]
  have hm_le_M : m₂ / 2 ≤ M₂ * α := by linarith only [(hF'_mono α hα).2, hF_lower, hF_eq_F']
  have h1 : (22 / 100 : ℝ) * K ≤ (68 / 100 : ℝ) * K * α := by
    dsimp [m₂, M₂] at hm_le_M; linarith only [hm_le_M]
  have h2 : (22 / 100 : ℝ) ≤ (68 / 100 : ℝ) * α := by
    by_contra hlt
    have hbad := mul_lt_mul_of_pos_right (not_le.mp hlt : (68 / 100 : ℝ) * α < 22 / 100) hK_pos
    linarith only [h1, hbad, show (68 / 100 : ℝ) * α * K = (68 / 100 : ℝ) * K * α by ring]
  linarith only [h2]

private lemma fourPoint_rem_bound {uφ sφ u0 es1 : ℝ} (c1 c2 c3 : ℝ)
    (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (_hc3 : 0 ≤ c3) (hes1 : 0 ≤ es1)
    (huφ : |uφ| ≤ c1 * (-u0)) (hsφ : |sφ| ≤ c2 * es1)
    (hu0_cube : (-u0) ^ 3 ≤ (19 / 200 : ℝ) * u0 ^ 2)
    (hnum : c1 ^ 3 * (19 / 200 : ℝ) * c2 ≤ c3) :
    |uφ| ^ 3 * |sφ| ≤ c3 * (es1 * u0 ^ 2) := by
  have h3 : |uφ| ^ 3 ≤ c1 ^ 3 * ((19 / 200 : ℝ) * u0 ^ 2) := by
    calc |uφ| ^ 3 ≤ (c1 * (-u0)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) huφ 3
      _ = c1 ^ 3 * (-u0) ^ 3 := by ring
      _ ≤ c1 ^ 3 * ((19 / 200 : ℝ) * u0 ^ 2) :=
        mul_le_mul_of_nonneg_left hu0_cube (pow_nonneg hc1 3)
  have hm := mul_le_mul h3 hsφ (abs_nonneg _) (mul_nonneg (pow_nonneg hc1 3)
    (mul_nonneg (by norm_num) (sq_nonneg u0)))
  have hbd : c1 ^ 3 * ((19 / 200 : ℝ) * u0 ^ 2) * (c2 * es1) =
      (c1 ^ 3 * (19 / 200 : ℝ) * c2) * (es1 * u0 ^ 2) := by ring
  linarith only [hm, hbd, mul_le_mul_of_nonneg_right hnum (mul_nonneg hes1 (sq_nonneg u0))]

private lemma fourPoint_hessianDiff_gt {vTilde sTilde : EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ‖vTilde - fourPointTarget‖ = 1 / 10)
    (hu0_gt : -(19 / 200 : ℝ) < (vTilde - fourPointTarget) 0)
    (hu0_lt : (vTilde - fourPointTarget) 0 < -(3 / 50 : ℝ))
    (hu1_gt : (3 / 100 : ℝ) < (vTilde - fourPointTarget) 1)
    (hu1_le : (vTilde - fourPointTarget) 1 ≤ 1 / 10)
    (hs0 : sTilde 0 = (vTilde - fourPointTarget) 0 / (fourPointMu0 + fourPointLam))
    (hs1 : sTilde 1 = (vTilde - fourPointTarget) 1 / (fourPointMu1 + fourPointLam))
    {α : ℝ} (hα : α ∈ Set.Icc (1 / 4 : ℝ) 1) :
    ‖vTilde - fourPointTarget‖ ^ 2 / 2 <
      ⟪sTilde, (hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature
          fourPointTarget -
        hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature
          (fourPointTarget + α • (vTilde - fourPointTarget)))
        (vTilde - fourPointTarget)⟫_ℝ := by
  let uTilde := vTilde - fourPointTarget
  let vBar := fourPointTarget + α • uTilde
  have hu0_gt' : -(19 / 200 : ℝ) < uTilde 0 := hu0_gt
  have hu0_lt' : uTilde 0 < -(3 / 50 : ℝ) := hu0_lt
  have hu1_gt' : (3 / 100 : ℝ) < uTilde 1 := hu1_gt
  have hu1_le' : uTilde 1 ≤ 1 / 10 := hu1_le
  have hnorm_half : ‖uTilde‖ ^ 2 / 2 = 1 / 200 := by
    change ‖vTilde - fourPointTarget‖ ^ 2 / 2 = 1 / 200; rw [hu_norm]; norm_num
  have hexpand :
      ⟪sTilde, (hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature
          fourPointTarget -
        hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature vBar) uTilde⟫_ℝ =
        ∑ x : Fin 4,
          (fourPointPosWeights x *
              (Real.sin ⟪fourPointTarget, fourPointFeature x⟫_ℝ -
                Real.sin ⟪vBar, fourPointFeature x⟫_ℝ) +
            fourPointNegWeights x *
              (Real.cos ⟪fourPointTarget, fourPointFeature x⟫_ℝ -
                Real.cos ⟪vBar, fourPointFeature x⟫_ℝ)) *
            (⟪sTilde, fourPointFeature x⟫_ℝ * ⟪uTilde, fourPointFeature x⟫_ℝ) := by
    rw [sub_apply, inner_sub_right,
      hessianOp_apply_vec .of_finite .of_finite uTilde,
      hessianOp_apply_vec .of_finite .of_finite uTilde,
      integral_fourPointPos, integral_fourPointNeg,
      integral_fourPointPos, integral_fourPointNeg, Fin.sum_univ_four]
    simp only [inner_add_right, inner_smul_right]
    simp_rw [real_inner_comm uTilde (fourPointFeature _)]; ring
  have hx_val (x : Fin 4) : ⟪vBar, fourPointFeature x⟫_ℝ =
      ⟪fourPointTarget, fourPointFeature x⟫_ℝ + α * ⟪uTilde, fourPointFeature x⟫_ℝ := by
    dsimp [vBar]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hpt_taylor (x : Fin 4) :
      let θ := ⟪fourPointTarget, fourPointFeature x⟫_ℝ
      let uφ := ⟪uTilde, fourPointFeature x⟫_ℝ
      let sφ := ⟪sTilde, fourPointFeature x⟫_ℝ
      let L := -fourPointPosWeights x * Real.cos θ + fourPointNegWeights x * Real.sin θ
      (L * α * uφ ^ 2 * sφ) -
        ((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2 * |uφ| ^ 3 * |sφ| ≤
      (fourPointPosWeights x * (Real.sin θ - Real.sin (θ + α * uφ)) +
        fourPointNegWeights x * (Real.cos θ - Real.cos (θ + α * uφ))) * (sφ * uφ) := by
    intro θ uφ sφ L
    have hts := abs_sin_sub_sub_cos_mul_le θ (θ + α * uφ)
    have htc := abs_cos_sub_add_sin_mul_le θ (θ + α * uφ)
    rw [add_sub_cancel_left] at hts htc
    have hd_err : |(fourPointPosWeights x * (Real.sin θ - Real.sin (θ + α * uφ)) +
          fourPointNegWeights x * (Real.cos θ - Real.cos (θ + α * uφ))) - L * (α * uφ)| ≤
        ((fourPointPosWeights x + fourPointNegWeights x) / 2) * (α * uφ) ^ 2 := by
      have hid : (fourPointPosWeights x * (Real.sin θ - Real.sin (θ + α * uφ)) +
            fourPointNegWeights x * (Real.cos θ - Real.cos (θ + α * uφ))) - L * (α * uφ) =
          fourPointPosWeights x * (-(Real.sin (θ + α * uφ) - Real.sin θ - Real.cos θ * (α * uφ))) +
          fourPointNegWeights x *
            (-Real.cos (θ + α * uφ) + Real.cos θ - Real.sin θ * (α * uφ)) := by
        dsimp [L]; ring
      rw [hid]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (fourPointPosWeights_pos x),
        abs_of_pos (fourPointNegWeights_pos x)]
      linarith only [mul_le_mul_of_nonneg_left hts (fourPointPosWeights_pos x).le,
        mul_le_mul_of_nonneg_left htc (fourPointNegWeights_pos x).le]
    have hmul := mul_le_mul_of_nonneg_right hd_err (abs_nonneg (sφ * uφ))
    rw [← abs_mul, sub_mul] at hmul
    have hrhs_eq : ((fourPointPosWeights x + fourPointNegWeights x) / 2) * (α * uφ) ^ 2 *
        |sφ * uφ| =
        ((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2 * |uφ| ^ 3 * |sφ| := by
      rw [abs_mul, mul_pow, ← sq_abs uφ]; ring
    rw [hrhs_eq, show L * (α * uφ) * (sφ * uφ) = L * α * uφ ^ 2 * sφ by ring] at hmul
    linarith only [(abs_le.mp hmul).1]
  obtain ⟨hs0_bounds, heta_s1_ge⟩ := fourPoint_s_bounds hu0_gt hu0_lt hu1_gt hs0 hs1
  let S : ℝ := fourPointEta * sTilde 1 * uTilde 0 ^ 2
  have hu0_sq_bounds : (9 / 2500 : ℝ) ≤ uTilde 0 ^ 2 ∧ uTilde 0 ^ 2 ≤ 1 / 100 := by
    have hlo : (3 / 50 : ℝ) ^ 2 ≤ (-uTilde 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hu0_lt']) 2
    have hhi : (-uTilde 0) ^ 2 ≤ (19 / 200 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hu0_lt']) (by linarith only [hu0_gt']) 2
    rw [show (-uTilde 0) ^ 2 = uTilde 0 ^ 2 by ring] at hlo hhi
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hS_ge : (6 / 10 : ℝ) ≤ S := by
    dsimp [S]
    linarith only [mul_le_mul heta_s1_ge hu0_sq_bounds.1 (by norm_num)
      (by linarith only [heta_s1_ge])]
  have hS_nn : 0 ≤ S := by linarith only [hS_ge]
  let Lvec : Fin 4 → ℝ := fun x ↦
    -fourPointPosWeights x * Real.cos ⟪fourPointTarget, fourPointFeature x⟫_ℝ +
      fourPointNegWeights x * Real.sin ⟪fourPointTarget, fourPointFeature x⟫_ℝ
  have hL0 : Lvec 0 = -2251 / 27248 := by
    dsimp [Lvec]; rw [inner_fourPointTarget_zero, fourPoint_cos_one, fourPoint_sin_one]
    norm_num [fourPointPosWeights, fourPointNegWeights]
  have hL1 : Lvec 1 = 161 / 13624 := by
    dsimp [Lvec]; rw [inner_fourPointTarget_one, fourPoint_cos_two, fourPoint_sin_two]
    norm_num [fourPointPosWeights, fourPointNegWeights]
  have hL2 : Lvec 2 = 14153 / 245232 := by
    dsimp [Lvec]; rw [inner_fourPointTarget_two, fourPoint_cos_three, fourPoint_sin_three]
    norm_num [fourPointPosWeights, fourPointNegWeights]
  have hL3 : Lvec 3 = -2333 / 20436 := by
    dsimp [Lvec]; rw [inner_fourPointTarget_three, fourPoint_cos_one, fourPoint_sin_one]
    norm_num [fourPointPosWeights, fourPointNegWeights]
  have huφ0_eq := fourPoint_inner_0 uTilde; have hsφ0_eq := fourPoint_inner_0 sTilde
  have huφ1_eq := fourPoint_inner_1 uTilde; have hsφ1_eq := fourPoint_inner_1 sTilde
  have huφ2_eq := fourPoint_inner_2 uTilde; have hsφ2_eq := fourPoint_inner_2 sTilde
  have huφ3_eq := fourPoint_inner_3 uTilde; have hsφ3_eq := fourPoint_inner_3 sTilde
  have hS_eq' : uTilde 0 ^ 2 * (fourPointEta * sTilde 1) = S := by dsimp [S]; ring
  have hterm0 : -(372 / 10000 : ℝ) * S ≤
      (-2251 / 27248 : ℝ) * ⟪uTilde, fourPointFeature 0⟫_ℝ ^ 2 *
        ⟪sTilde, fourPointFeature 0⟫_ℝ := by
    have hu_sq : ⟪uTilde, fourPointFeature 0⟫_ℝ ^ 2 ≤ (9 / 100 : ℝ) * uTilde 0 ^ 2 := by
      have hlin : (3 / 10 : ℝ) * uTilde 0 ≤ ⟪uTilde, fourPointFeature 0⟫_ℝ ∧
          ⟪uTilde, fourPointFeature 0⟫_ℝ ≤ 0 := by
        rw [huφ0_eq]; constructor <;> norm_num [fourPointEta] <;>
          linarith only [hu0_lt', hu1_gt', hu1_le']
      have hhi := pow_le_pow_left₀ (by linarith only [hlin.2])
        (by linarith only [hlin.1] : -⟪uTilde, fourPointFeature 0⟫_ℝ ≤ (3 / 10 : ℝ) * (-uTilde 0)) 2
      have hsq : ((3 / 10 : ℝ) * (-uTilde 0)) ^ 2 = (9 / 100 : ℝ) * uTilde 0 ^ 2 := by ring
      linarith only [hhi, hsq, show (-⟪uTilde, fourPointFeature 0⟫_ℝ) ^ 2 =
        ⟪uTilde, fourPointFeature 0⟫_ℝ ^ 2 by ring]
    have hsφ0_le : ⟪sTilde, fourPointFeature 0⟫_ℝ ≤ 5 * (fourPointEta * sTilde 1) := by
      rw [hsφ0_eq]; linarith only [hs0_bounds.2]
    have hsφ0_nn : 0 ≤ ⟪sTilde, fourPointFeature 0⟫_ℝ := by
      rw [hsφ0_eq]; linarith only [hs0_bounds.1, heta_s1_ge]
    have hprod := mul_le_mul hu_sq hsφ0_le hsφ0_nn (by linarith only [hu0_sq_bounds.1])
    have hmul := mul_le_mul_of_nonpos_left hprod (by norm_num : (-2251 / 27248 : ℝ) ≤ 0)
    have hbd : (-2251 / 27248 : ℝ) *
        ((9 / 100 : ℝ) * uTilde 0 ^ 2 * (5 * (fourPointEta * sTilde 1))) =
        -((2251 / 27248 : ℝ) * (9 / 100 : ℝ) * 5) * S := by rw [← hS_eq']; ring
    linarith only [hmul, hbd, mul_le_mul_of_nonneg_right
      (by norm_num : -(372 / 10000 : ℝ) ≤ -((2251 / 27248 : ℝ) * (9 / 100 : ℝ) * 5)) hS_nn]
  have hterm1 : -(384 / 10000 : ℝ) * S ≤
      (161 / 13624 : ℝ) * ⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 *
        ⟪sTilde, fourPointFeature 1⟫_ℝ := by
    have hu_sq : ⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 ≤ (36002 / 100000 : ℝ) * uTilde 0 ^ 2 := by
      have hlin : (600015 / 1000000 : ℝ) * uTilde 0 ≤ ⟪uTilde, fourPointFeature 1⟫_ℝ ∧
          ⟪uTilde, fourPointFeature 1⟫_ℝ ≤ (3 / 5 : ℝ) * uTilde 0 := by
        rw [huφ1_eq]; constructor <;> norm_num [fourPointEta] <;>
          linarith only [hu0_lt', hu1_gt', hu1_le']
      have hhi := pow_le_pow_left₀ (by linarith only [hlin.2, hu0_lt'])
        (by linarith only [hlin.1] :
          -⟪uTilde, fourPointFeature 1⟫_ℝ ≤ (600015 / 1000000 : ℝ) * (-uTilde 0)) 2
      have hsq : ((600015 / 1000000 : ℝ) * (-uTilde 0)) ^ 2 =
          (360018000225 / 1000000000000 : ℝ) * uTilde 0 ^ 2 := by ring
      linarith only [hhi, hsq, mul_le_mul_of_nonneg_right (by norm_num :
        (360018000225 / 1000000000000 : ℝ) ≤ 36002 / 100000) (sq_nonneg (uTilde 0)),
        show (-⟪uTilde, fourPointFeature 1⟫_ℝ) ^ 2 = ⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 by ring]
    have hneg_sφ1_le : -⟪sTilde, fourPointFeature 1⟫_ℝ ≤
        (9001 / 1000 : ℝ) * (fourPointEta * sTilde 1) := by
      rw [hsφ1_eq]; linarith only [hs0_bounds.1, heta_s1_ge]
    have hneg_sφ1_nn : 0 ≤ -⟪sTilde, fourPointFeature 1⟫_ℝ := by
      rw [hsφ1_eq]; linarith only [hs0_bounds.2, heta_s1_ge]
    have hprod := mul_le_mul hu_sq hneg_sφ1_le hneg_sφ1_nn (by linarith only [hu0_sq_bounds.1])
    have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 161 / 13624)
    have hbd : (161 / 13624 : ℝ) * ((36002 / 100000 : ℝ) * uTilde 0 ^ 2 *
        ((9001 / 1000 : ℝ) * (fourPointEta * sTilde 1))) =
        ((161 / 13624 : ℝ) * (36002 / 100000 : ℝ) * (9001 / 1000 : ℝ)) * S := by
      rw [← hS_eq']; ring
    linarith only [hmul, hbd, mul_le_mul_of_nonneg_right
      (by norm_num : (161 / 13624 : ℝ) * (36002 / 100000 : ℝ) * (9001 / 1000 : ℝ) ≤
        384 / 10000) hS_nn,
      show (161 / 13624 : ℝ) * ⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 *
        ⟪sTilde, fourPointFeature 1⟫_ℝ = -((161 / 13624 : ℝ) * (⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 *
        (-⟪sTilde, fourPointFeature 1⟫_ℝ))) by ring]
  have hterm2 : (420 / 1000 : ℝ) * S ≤
      (14153 / 245232 : ℝ) * ⟪uTilde, fourPointFeature 2⟫_ℝ ^ 2 *
        ⟪sTilde, fourPointFeature 2⟫_ℝ := by
    have hu_sq : (80997 / 100000 : ℝ) * uTilde 0 ^ 2 ≤ ⟪uTilde, fourPointFeature 2⟫_ℝ ^ 2 := by
      have hlin : (9 / 10 : ℝ) * uTilde 0 ≤ ⟪uTilde, fourPointFeature 2⟫_ℝ ∧
          ⟪uTilde, fourPointFeature 2⟫_ℝ ≤ (899985 / 1000000 : ℝ) * uTilde 0 := by
        rw [huφ2_eq]; constructor <;> norm_num [fourPointEta] <;>
          linarith only [hu0_lt', hu1_gt', hu1_le']
      have hlo := pow_le_pow_left₀ (by linarith only [hu0_lt'])
        (by linarith only [hlin.2] :
          (899985 / 1000000 : ℝ) * (-uTilde 0) ≤ -⟪uTilde, fourPointFeature 2⟫_ℝ) 2
      have hsq : ((899985 / 1000000 : ℝ) * (-uTilde 0)) ^ 2 =
          (809973000225 / 1000000000000 : ℝ) * uTilde 0 ^ 2 := by ring
      linarith only [hlo, hsq, mul_le_mul_of_nonneg_right (by norm_num :
        (80997 / 100000 : ℝ) ≤ 809973000225 / 1000000000000) (sq_nonneg (uTilde 0)),
        show (-⟪uTilde, fourPointFeature 2⟫_ℝ) ^ 2 = ⟪uTilde, fourPointFeature 2⟫_ℝ ^ 2 by ring]
    have hsφ2_ge : (89986 / 10000 : ℝ) * (fourPointEta * sTilde 1) ≤
        ⟪sTilde, fourPointFeature 2⟫_ℝ := by
      rw [hsφ2_eq]; linarith only [hs0_bounds.1, heta_s1_ge]
    have hsφ2_lhs_nn : 0 ≤ (89986 / 10000 : ℝ) * (fourPointEta * sTilde 1) := by
      linarith only [heta_s1_ge]
    have hprod := mul_le_mul hu_sq hsφ2_ge hsφ2_lhs_nn (sq_nonneg ⟪uTilde, fourPointFeature 2⟫_ℝ)
    have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 14153 / 245232)
    have hbd : (14153 / 245232 : ℝ) * ((80997 / 100000 : ℝ) * uTilde 0 ^ 2 *
        ((89986 / 10000 : ℝ) * (fourPointEta * sTilde 1))) =
        ((14153 / 245232 : ℝ) * (80997 / 100000 : ℝ) * (89986 / 10000 : ℝ)) * S := by
      rw [← hS_eq']; ring
    linarith only [hmul, hbd, mul_le_mul_of_nonneg_right
      (by norm_num : (420 / 1000 : ℝ) ≤
        (14153 / 245232 : ℝ) * (80997 / 100000 : ℝ) * (89986 / 10000 : ℝ)) hS_nn]
  have hterm3 : 0 ≤ (-2333 / 20436 : ℝ) * ⟪uTilde, fourPointFeature 3⟫_ℝ ^ 2 *
      ⟪sTilde, fourPointFeature 3⟫_ℝ := by
    rw [huφ3_eq, hsφ3_eq]
    have hpos1 : 0 ≤ (-2333 / 20436 : ℝ) * ((3 / 10 : ℝ) * sTilde 0) :=
      mul_nonneg_of_nonpos_of_nonpos (by norm_num) (by linarith only [hs0_bounds.2])
    linarith only [mul_nonneg hpos1 (sq_nonneg ((3 / 10 : ℝ) * uTilde 0))]
  have hlin_sum : (34 / 100 : ℝ) * α * S ≤
      ∑ x : Fin 4, Lvec x * α * ⟪uTilde, fourPointFeature x⟫_ℝ ^ 2 *
        ⟪sTilde, fourPointFeature x⟫_ℝ := by
    rw [Fin.sum_univ_four, hL0, hL1, hL2, hL3]
    have hno_α : (34 / 100 : ℝ) * S ≤
        (-2251 / 27248 : ℝ) * ⟪uTilde, fourPointFeature 0⟫_ℝ ^ 2 *
          ⟪sTilde, fourPointFeature 0⟫_ℝ +
        (161 / 13624 : ℝ) * ⟪uTilde, fourPointFeature 1⟫_ℝ ^ 2 *
          ⟪sTilde, fourPointFeature 1⟫_ℝ +
        (14153 / 245232 : ℝ) * ⟪uTilde, fourPointFeature 2⟫_ℝ ^ 2 *
          ⟪sTilde, fourPointFeature 2⟫_ℝ +
        (-2333 / 20436 : ℝ) * ⟪uTilde, fourPointFeature 3⟫_ℝ ^ 2 *
          ⟪sTilde, fourPointFeature 3⟫_ℝ :=
      by linarith only [hterm0, hterm1, hterm2, hterm3, hS_nn]
    linarith only [mul_le_mul_of_nonneg_left hno_α (by linarith only [hα.1] : 0 ≤ α)]
  let cRem : Fin 4 → ℝ := ![14 / 1000, 21 / 100, 68 / 100, 3 / 1000]
  have hu0_cube : (-uTilde 0) ^ 3 ≤ (19 / 200 : ℝ) * uTilde 0 ^ 2 := by
    calc (-uTilde 0) ^ 3 = (-uTilde 0) * uTilde 0 ^ 2 := by ring
      _ ≤ (19 / 200 : ℝ) * uTilde 0 ^ 2 := mul_le_mul_of_nonneg_right
          (by linarith only [hu0_gt']) (sq_nonneg _)
  have hes1_nn : 0 ≤ fourPointEta * sTilde 1 := by linarith only [heta_s1_ge]
  have hu_ub1 : 5 * fourPointEta * uTilde 1 ≤ (1 / 1000 : ℝ) * (-uTilde 0) := by
    norm_num [fourPointEta]; linarith only [hu0_lt', hu1_le']
  have hu_ub2 : 9 * fourPointEta * uTilde 1 ≤ (1 / 1000 : ℝ) * (-uTilde 0) := by
    norm_num [fourPointEta]; linarith only [hu0_lt', hu1_le']
  have hu_pos1 : 0 ≤ 5 * fourPointEta * uTilde 1 := by
    norm_num [fourPointEta]; linarith only [hu1_gt']
  have hu_pos2 : 0 ≤ 9 * fourPointEta * uTilde 1 := by
    norm_num [fourPointEta]; linarith only [hu1_gt']
  have hs_lo := hs0_bounds.1; have hs_hi := hs0_bounds.2
  have hrem0 : |⟪uTilde, fourPointFeature 0⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature 0⟫_ℝ| ≤
      (14 / 1000 : ℝ) * S :=
    fourPoint_rem_bound (301 / 1000) 5 (14 / 1000) (by norm_num) (by norm_num) (by norm_num)
      hes1_nn (by rw [huφ0_eq, abs_le]; constructor <;> linarith only [hu0_lt', hu_ub1, hu_pos1])
      (by rw [hsφ0_eq, abs_le]; constructor <;> linarith only [hs_lo, hs_hi, heta_s1_ge])
      hu0_cube (by norm_num)
  have hrem1 : |⟪uTilde, fourPointFeature 1⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature 1⟫_ℝ| ≤
      (21 / 100 : ℝ) * S :=
    fourPoint_rem_bound (601 / 1000) (9001 / 1000) (21 / 100) (by norm_num) (by norm_num)
      (by norm_num) hes1_nn
      (by rw [huφ1_eq, abs_le]; constructor <;> linarith only [hu0_lt', hu_ub2, hu_pos2])
      (by rw [hsφ1_eq, abs_le]; constructor <;> linarith only [hs_lo, hs_hi, heta_s1_ge])
      hu0_cube (by norm_num)
  have hrem2 : |⟪uTilde, fourPointFeature 2⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature 2⟫_ℝ| ≤
      (68 / 100 : ℝ) * S :=
    fourPoint_rem_bound (901 / 1000) (9001 / 1000) (68 / 100) (by norm_num) (by norm_num)
      (by norm_num) hes1_nn
      (by rw [huφ2_eq, abs_le]; constructor <;> linarith only [hu0_lt', hu_ub2, hu_pos2])
      (by rw [hsφ2_eq, abs_le]; constructor <;> linarith only [hs_lo, hs_hi, heta_s1_ge])
      hu0_cube (by norm_num)
  have hrem3 : |⟪uTilde, fourPointFeature 3⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature 3⟫_ℝ| ≤
      (3 / 1000 : ℝ) * S :=
    fourPoint_rem_bound (3 / 10) (1 / 10) (3 / 1000) (by norm_num) (by norm_num) (by norm_num)
      hes1_nn (by rw [huφ3_eq, abs_le]; constructor <;> linarith only [hu0_lt'])
      (by rw [hsφ3_eq, abs_le]; constructor <;> linarith only [hs_lo, hs_hi, heta_s1_ge])
      hu0_cube (by norm_num)
  have hrem_pt (x : Fin 4) :
      |⟪uTilde, fourPointFeature x⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature x⟫_ℝ| ≤ cRem x * S := by
    fin_cases x <;> dsimp [cRem] <;> assumption
  have hrem_sum : ∑ x : Fin 4,
      ((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2 *
        |⟪uTilde, fourPointFeature x⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature x⟫_ℝ| ≤
      (22 / 100 : ℝ) * α ^ 2 * S := by
    have hle : ∑ x : Fin 4,
        ((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2 *
          |⟪uTilde, fourPointFeature x⟫_ℝ| ^ 3 * |⟪sTilde, fourPointFeature x⟫_ℝ| ≤
        ∑ x : Fin 4, ((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2 *
          (cRem x * S) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [mul_assoc (((fourPointPosWeights x + fourPointNegWeights x) / 2) * α ^ 2)]
      exact mul_le_mul_of_nonneg_left (hrem_pt x)
        (mul_nonneg (div_nonneg (add_nonneg (fourPointPosWeights_pos x).le
          (fourPointNegWeights_pos x).le) zero_le_two) (sq_nonneg α))
    refine hle.trans ?_
    rw [Fin.sum_univ_four]; dsimp [fourPointPosWeights, fourPointNegWeights, cRem]
    have hfactor :
        ((185411 / 708448 + 732047 / 1771120) / 2 * α ^ 2 * (14 / 1000 * S) +
          (196375 / 531336 + 1526861 / 3985020) / 2 * α ^ 2 * (21 / 100 * S) +
          (1429445 / 6376032 + 2447209 / 15940080) / 2 * α ^ 2 * (68 / 100 * S) +
          (1363 / 9432 + 1 / 20) / 2 * α ^ 2 * (3 / 1000 * S)) =
        ((185411 / 708448 + 732047 / 1771120) / 2 * (14 / 1000) +
          (196375 / 531336 + 1526861 / 3985020) / 2 * (21 / 100) +
          (1429445 / 6376032 + 2447209 / 15940080) / 2 * (68 / 100) +
          (1363 / 9432 + 1 / 20) / 2 * (3 / 1000 : ℝ)) * (α ^ 2 * S) := by ring
    rw [hfactor]
    calc _ ≤ (22 / 100 : ℝ) * (α ^ 2 * S) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg α) hS_nn)
      _ = (22 / 100 : ℝ) * α ^ 2 * S := by ring
  have hsum_taylor := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt_taylor x
  rw [Finset.sum_sub_distrib] at hsum_taylor
  have hα_quad : (12 / 100 : ℝ) * α * S ≤
      (34 / 100 : ℝ) * α * S - (22 / 100 : ℝ) * α ^ 2 * S := by
    have h1 : α ^ 2 ≤ α := by nlinarith only [hα.1, hα.2]
    have h2 : (22 / 100 : ℝ) * α ^ 2 * S ≤ (22 / 100 : ℝ) * α * S := by
      rw [mul_assoc, mul_assoc (22 / 100 : ℝ) α S]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hS_nn) (by norm_num)
    linarith only [h2]
  have htotal : (1 / 200 : ℝ) < ∑ x : Fin 4,
      (fourPointPosWeights x *
          (Real.sin ⟪fourPointTarget, fourPointFeature x⟫_ℝ -
            Real.sin (⟪fourPointTarget, fourPointFeature x⟫_ℝ +
              α * ⟪uTilde, fourPointFeature x⟫_ℝ)) +
        fourPointNegWeights x *
          (Real.cos ⟪fourPointTarget, fourPointFeature x⟫_ℝ -
            Real.cos (⟪fourPointTarget, fourPointFeature x⟫_ℝ +
              α * ⟪uTilde, fourPointFeature x⟫_ℝ))) *
        (⟪sTilde, fourPointFeature x⟫_ℝ * ⟪uTilde, fourPointFeature x⟫_ℝ) := by
    have hlb : (18 / 1000 : ℝ) ≤ (12 / 100 : ℝ) * α * S := by
      have h1 := mul_le_mul hα.1 hS_ge (by norm_num) (by linarith only [hα.1])
      linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 12 / 100)]
    linarith only [hsum_taylor, hlin_sum, hrem_sum, hα_quad, hlb]
  rw [hnorm_half, hexpand]
  simpa only [hx_val] using htotal

end FourPointHelpers

section FourPointCounterexample

/-- **Counterexample to Appendix E (`\label{sec:proof.them.1}`, lines 1263–1288)**:
on `(fourPointPosMeasure, fourPointNegMeasure, fourPointFeature, fourPointTarget)` with
`lam = 10⁻¹⁰`, `δ = 1 / 10`, and empirical samples `xPos = ![2]`, `xNeg = ![1]`:
- `(fourPointPosMeasure, fourPointNegMeasure, fourPointFeature, fourPointTarget)` satisfies
  **all** standing assumptions of Theorem 1 and Appendix E: Assumption 1
  (`IsStationaryScoreTarget`), Assumption 2 (`HasLocalInteriorRegion` with
  `δ_seq n = (1 / 10) * (n + 1)⁻¹`), Assumption 3 (`InHessianRangePow ... 1`),
  `‖fourPointFeature x‖ ≤ 1`, and
  `Metric.closedBall fourPointTarget δ ⊆ arcFeasibleSet fourPointFeature xPos xNeg`;
- the resolvent vectors `bPos, bNeg` satisfy `δ ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹` (line 1284);
- `regArcObj` admits a unique minimizer `ṽ` on `Metric.closedBall fourPointTarget δ`, and
  setting `ũ := ṽ - fourPointTarget` and solving `(hessianOp v* + lam • I) s̃ = ũ`:
  (a) at the midpoint `v̄ = (1 / 2) • fourPointTarget + (1 / 2) • ṽ`,
      `‖ũ‖ ^ 2 / 2 < ⟪s̃, (hessianOp v* - hessianOp v̄) ũ⟫_ℝ`;
  (b) for EVERY `α ∈ [0, 1]` satisfying the Appendix E mean-value equation
      `⟪s̃, gradEmpiricalArcLoss ṽ - gradEmpiricalArcLoss v*⟫_ℝ =`
      `⟪s̃, empHessianOp (v* + α • ũ) ũ⟫_ℝ` (and such `α ∈ (0, 1)` exists),
      `‖ũ‖ ^ 2 / 2 < ⟪s̃, (hessianOp v* - hessianOp (v* + α • ũ)) ũ⟫_ℝ`. -/
theorem exists_appE_hessianDiff_gt_half_normSq :
    let lam : ℝ := (10 : ℝ)⁻¹ ^ 10
    let δ : ℝ := 1 / 10
    let xPos : Fin 1 → Fin 4 := ![2]
    let xNeg : Fin 1 → Fin 4 := ![1]
    let Sigma := hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature
    let H := Sigma fourPointTarget +
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    (∀ x, ‖fourPointFeature x‖ ≤ 1) ∧
    IsStationaryScoreTarget fourPointPosMeasure fourPointNegMeasure
      fourPointFeature fourPointTarget ∧
    HasLocalInteriorRegion fourPointPosMeasure fourPointNegMeasure fourPointFeature
      fourPointTarget (fun n : ℕ ↦ (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹) ∧
    InHessianRangePow fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget 1 ∧
    Metric.closedBall fourPointTarget δ ⊆ arcFeasibleSet fourPointFeature xPos xNeg ∧
    (∃ bPos bNeg : EuclideanSpace ℝ (Fin 2),
      H bPos = (∫ x, fourPointFeature x ∂fourPointPosMeasure) ∧
      H bNeg = (∫ x, fourPointFeature x ∂fourPointNegMeasure) ∧
      δ ≤ (4 * max ‖bPos‖ ‖bNeg‖)⁻¹) ∧
    ∃! vTilde : EuclideanSpace ℝ (Fin 2),
      vTilde ∈ Metric.closedBall fourPointTarget δ ∧
      IsMinOn (regArcObj fourPointFeature xPos xNeg lam)
        (Metric.closedBall fourPointTarget δ) vTilde ∧
      ∃ sTilde : EuclideanSpace ℝ (Fin 2),
        H sTilde = (vTilde - fourPointTarget) ∧
        ‖vTilde - fourPointTarget‖ ^ 2 / 2 <
          ⟪sTilde, (Sigma fourPointTarget -
            Sigma ((1 / 2 : ℝ) • fourPointTarget + (1 / 2 : ℝ) • vTilde))
            (vTilde - fourPointTarget)⟫_ℝ ∧
        (∃ α ∈ Set.Ioo (0 : ℝ) 1,
          ⟪sTilde, gradEmpiricalArcLoss fourPointFeature xPos xNeg vTilde -
              gradEmpiricalArcLoss fourPointFeature xPos xNeg fourPointTarget⟫_ℝ =
            ⟪sTilde, empHessianOp fourPointFeature xPos xNeg
              (fourPointTarget + α • (vTilde - fourPointTarget))
              (vTilde - fourPointTarget)⟫_ℝ) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          ⟪sTilde, gradEmpiricalArcLoss fourPointFeature xPos xNeg vTilde -
              gradEmpiricalArcLoss fourPointFeature xPos xNeg fourPointTarget⟫_ℝ =
            ⟪sTilde, empHessianOp fourPointFeature xPos xNeg
              (fourPointTarget + α • (vTilde - fourPointTarget))
              (vTilde - fourPointTarget)⟫_ℝ →
          ‖vTilde - fourPointTarget‖ ^ 2 / 2 <
            ⟪sTilde, (Sigma fourPointTarget -
              Sigma (fourPointTarget + α • (vTilde - fourPointTarget)))
              (vTilde - fourPointTarget)⟫_ℝ) := by
  intro lam δ xPos xNeg Sigma H
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hsub_feas : Metric.closedBall fourPointTarget δ ⊆
      arcFeasibleSet fourPointFeature xPos xNeg := fourPoint_closedBall_subset_arcFeasibleSet
  have hmin_exists : ∃! vTilde : EuclideanSpace ℝ (Fin 2),
      vTilde ∈ Metric.closedBall fourPointTarget δ ∧
      IsMinOn (regArcObj fourPointFeature xPos xNeg lam)
        (Metric.closedBall fourPointTarget δ) vTilde := by
    have hcomp : IsCompact (Metric.closedBall fourPointTarget δ) :=
      isCompact_closedBall fourPointTarget δ
    have hcont : ContinuousOn (regArcObj fourPointFeature xPos xNeg lam)
        (Metric.closedBall fourPointTarget δ) := by
      apply Continuous.continuousOn
      simp only [regArcObj_def, empiricalArcLoss_def]
      fun_prop
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      hcomp.exists_isMinOn ⟨fourPointTarget, Metric.mem_closedBall_self hδ_pos.le⟩ hcont
    have hsc : StrictConvexOn ℝ (Metric.closedBall fourPointTarget δ)
        (regArcObj fourPointFeature xPos xNeg lam) :=
      (strictConvexOn_regArcObj_arcFeasibleSet fourPointFeature xPos xNeg hlam_pos).subset
        hsub_feas (convex_closedBall fourPointTarget δ)
    exact ⟨v₀, ⟨hv₀_mem, hv₀_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦
      hsc.eq_of_isMinOn hy_min hv₀_min hy_mem hv₀_mem⟩
  obtain ⟨vTilde, ⟨hvT_mem, hvT_min⟩, hvT_uniq⟩ := hmin_exists
  obtain ⟨hu_norm, hu0_gt, hu0_lt, hu1_gt, hu1_le⟩ :=
    fourPoint_kkt_bounds hvT_mem hvT_min
  let uTilde : EuclideanSpace ℝ (Fin 2) := vTilde - fourPointTarget
  let sTilde : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![uTilde 0 / (fourPointMu0 + fourPointLam),
      uTilde 1 / (fourPointMu1 + fourPointLam)]
  have hs0 : sTilde 0 = uTilde 0 / (fourPointMu0 + fourPointLam) := by simp [sTilde]
  have hs1 : sTilde 1 = uTilde 1 / (fourPointMu1 + fourPointLam) := by simp [sTilde]
  have hsTilde_eq : H sTilde = uTilde := by
    change (hessianOp fourPointPosMeasure fourPointNegMeasure fourPointFeature fourPointTarget +
      fourPointLam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) sTilde = uTilde
    rw [fourPoint_H_apply]
    have hmu0 : 0 < fourPointMu0 + fourPointLam := by norm_num [fourPointMu0, fourPointLam]
    have hmu1 : 0 < fourPointMu1 + fourPointLam :=
      by norm_num [fourPointMu1, fourPointLam, fourPointEta]
    ext i; fin_cases i
    · simp only [sTilde, Matrix.cons_val_zero]; exact mul_div_cancel₀ _ hmu0.ne'
    · simp only [sTilde, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_div_cancel₀ _ hmu1.ne'
  have hmid_eq : (1 / 2 : ℝ) • fourPointTarget + (1 / 2 : ℝ) • vTilde =
      fourPointTarget + (1 / 2 : ℝ) • uTilde := by
    dsimp [uTilde]; module
  have ha_mid := fourPoint_hessianDiff_gt hu_norm hu0_gt hu0_lt hu1_gt hu1_le hs0 hs1
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) 1)
  rw [← hmid_eq] at ha_mid
  refine ⟨norm_fourPointFeature_le_one, isStationaryScoreTarget_fourPoint,
    hasLocalInteriorRegion_fourPoint, inHessianRangePow_fourPoint, hsub_feas,
    fourPoint_resolvent_bound, vTilde, ⟨hvT_mem, hvT_min, sTilde, hsTilde_eq, ha_mid,
      fourPoint_mvt_exists vTilde sTilde, fun α hα heq ↦ ?_⟩,
    fun y ⟨hy_mem, hy_min, _⟩ ↦ hvT_uniq y ⟨hy_mem, hy_min⟩⟩
  have hα_ge : 1 / 4 ≤ α := by
    have := fourPoint_mvt_alpha_lower hu0_gt hu0_lt hu1_gt hu1_le hs0 hs1 hα heq
    linarith
  exact fourPoint_hessianDiff_gt hu_norm hu0_gt hu0_lt hu1_gt hu1_le hs0 hs1 ⟨hα_ge, hα.2⟩

end FourPointCounterexample

end Papers.arxiv_2110_09651
