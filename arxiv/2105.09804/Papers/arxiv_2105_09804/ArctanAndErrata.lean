module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Non-existence of
   measurable solutions of certain functional equations via probabilistic approaches",
   arXiv:2105.09804, https://arxiv.org/abs/2105.09804, DOI:
   https://doi.org/10.1007/s00010-021-00811-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2105_09804.CauchyEquations

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# The Arctangent Functional Equation and Source Counterexamples

Formalization of Corollary 4.1 (``), its Lebesgue null-measurable extension,
a joint non-vacuity witness, and six counterexamples witnessing intermediate proof-step and remark
discrepancies in Kazuki Okamura, *"Non-existence of measurable solutions of certain functional
equations via probabilistic approaches"* (`arXiv:2105.09804v1`). All proofs use standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_09804.arctan_eq_zero_of_nullMeasurable`,
  `Papers.arxiv_2105_09804.arctan_eq_zero_of_measurable`: every null-measurable or Borel
  measurable solution of `f x + f y = f ((x + y) / (1 - x * y))` (`x * y ≠ 1`) vanishes on `ℝ`.
- `Papers.arxiv_2105_09804.joint_nonvacuity_arctan`: joint satisfiability witness.
- `Papers.arxiv_2105_09804.erratum_cauchy_tan_conjugacy_disproof`,
  `Papers.arxiv_2105_09804.erratum_dirac_additive_charfun_disproof`,
  `Papers.arxiv_2105_09804.erratum_cauchy_den_missing_h_disproof`,
  `Papers.arxiv_2105_09804.erratum_cauchy_domain_and_image_disproof`,
  `Papers.arxiv_2105_09804.erratum_arctan_deriv_disproof`,
  `Papers.arxiv_2105_09804.erratum_arctan_blackbox_deduction_gap`: proof-step counterexamples.

## Source correspondence

- `compare-fe-submit-v2.tex` (`arXiv:2105.09804v1`): Section 4 (``,
  lines 278–334) and intermediate proof steps/remarks (lines 121–123, 165–167, 236, 241–244,
  294–296, 306, 317).
-/

public section

namespace Papers.arxiv_2105_09804

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open TauCeti.Probability

section ArctanEquation

private theorem exists_ae_zero_of_arctan_eq {f : ℝ → ℝ} (hf : NullMeasurable f volume)
    (heq : ∀ x y : ℝ, x * y ≠ 1 → f x + f y = f ((x + y) / (1 - x * y))) :
    volume {y : ℝ | f y ≠ 0} = 0 := by
  have hh_mp : @MeasurePreserving (NullMeasurableSpace ℝ (cauchyMeasure 0 1))
      (NullMeasurableSpace ℝ (cauchyMeasure 0 1)) _ _ (@id ℝ)
      (cauchyMeasure 0 1).completion (cauchyMeasure 0 1).completion :=
    measurePreserving_completion_of_nullMeasurable (α := ℝ) (μ := cauchyMeasure 0 1) (f := id)
      (nullMeasurable_cauchyMeasure_iff.mpr measurable_id.nullMeasurable) fun _ _ ↦ rfl
  obtain ⟨C, hC_null⟩ := exists_ae_const_of_cauchy_add_div hh_mp hf hf hf heq
  have hx₀ : (Ioo (0 : ℝ) 1 \ {y : ℝ | f y ≠ C}).Nonempty := by
    by_contra hemp
    have h0 := measure_mono_null (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)) hC_null
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h0; exact one_ne_zero h0
  obtain ⟨x₀, ⟨hx₀_pos, hx₀_lt1⟩, hx₀_C⟩ := hx₀
  have hx₀_eq : f x₀ = C := not_not.mp hx₀_C
  let F₀ : ℝ → ℝ := fun y ↦ (x₀ + y) / (1 - x₀ * y)
  have hIcc_ne : (-x₀ / 2 : ℝ) ≤ x₀ / 2 := by linarith
  have hF₀_den : ∀ y ∈ Icc (-x₀ / 2) (x₀ / 2), 1 / 2 ≤ 1 - x₀ * y := fun y hy ↦ by
    have hmul : x₀ * y ≤ x₀ * (x₀ / 2) := mul_le_mul_of_nonneg_left hy.2 hx₀_pos.le
    nlinarith
  have hF₀_cont : ContinuousOn F₀ (Icc (-x₀ / 2) (x₀ / 2)) :=
    ContinuousOn.div (continuous_const.add continuous_id).continuousOn
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun y hy ↦ by linarith [hF₀_den y hy]
  have hF₀_lt : F₀ (-x₀ / 2) < F₀ (x₀ / 2) := by
    have hd1 : 0 < 1 - x₀ * (-x₀ / 2) := by
      linarith [hF₀_den (-x₀ / 2) (left_mem_Icc.mpr hIcc_ne)]
    have hd2 : 0 < 1 - x₀ * (x₀ / 2) := by
      linarith [hF₀_den (x₀ / 2) (right_mem_Icc.mpr hIcc_ne)]
    rw [div_lt_div_iff₀ hd1 hd2]; nlinarith [sq_pos_of_pos hx₀_pos]
  have hF₀_Lip : LipschitzOnWith ⟨(1 + x₀ ^ 2) / (1 / 2 : ℝ) ^ 2, by positivity⟩
      F₀ (Icc (-x₀ / 2) (x₀ / 2)) :=
    lipschitzOnWith_add_div_one_sub_mul_of_le_abs (by norm_num) fun y hy ↦
      (hF₀_den y hy).trans (le_abs_self _)
  have hImg_null : volume (F₀ '' ({y : ℝ | f y ≠ C} ∩ Icc (-x₀ / 2) (x₀ / 2))) = 0 :=
    (hF₀_Lip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hC_null)
  have hJ_pos : 0 < volume (Icc (F₀ (-x₀ / 2)) (F₀ (x₀ / 2))) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]; exact sub_pos.mpr hF₀_lt
  have hgood : (Icc (F₀ (-x₀ / 2)) (F₀ (x₀ / 2)) \
      ({y : ℝ | f y ≠ C} ∪ F₀ '' ({y : ℝ | f y ≠ C} ∩ Icc (-x₀ / 2) (x₀ / 2)))).Nonempty := by
    by_contra hemp
    have hsub := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)
    exact hJ_pos.ne' (measure_mono_null hsub (measure_union_null hC_null hImg_null))
  obtain ⟨z, hzJ, hz_bad⟩ := hgood
  obtain ⟨y₀, hy₀_Icc, hy₀_eq⟩ := intermediate_value_Icc hIcc_ne hF₀_cont hzJ
  have hy₀_C : f y₀ = C := not_not.mp fun hne ↦ hz_bad (Or.inr ⟨y₀, ⟨hne, hy₀_Icc⟩, hy₀_eq⟩)
  have hz_C : f z = C := not_not.mp fun hne ↦ hz_bad (Or.inl hne)
  have hsum := heq x₀ y₀ (by linarith [hF₀_den y₀ hy₀_Icc])
  rw [hx₀_eq, hy₀_C, show (x₀ + y₀) / (1 - x₀ * y₀) = F₀ y₀ from rfl, hy₀_eq, hz_C] at hsum
  rwa [← (by linarith : C = 0)]

/-- Null-measurable generalization of the arctangent functional equation characterization: every
Lebesgue-measurable (null-measurable) solution `f : ℝ → ℝ` of
`f x + f y = f ((x + y) / (1 - x * y))` for `x * y ≠ 1` vanishes identically on `ℝ`. -/
theorem arctan_eq_zero_of_nullMeasurable {f : ℝ → ℝ} (hf : NullMeasurable f volume)
    (heq : ∀ x y : ℝ, x * y ≠ 1 → f x + f y = f ((x + y) / (1 - x * y))) :
    ∀ x : ℝ, f x = 0 := by
  have hE : volume {y : ℝ | f y ≠ 0} = 0 := exists_ae_zero_of_arctan_eq hf heq
  intro x
  let ε : ℝ := 1 / (2 * (|x| + 1))
  have hε : 0 < ε := by positivity
  let F : ℝ → ℝ := fun y ↦ (x + y) / (1 - x * y)
  let G : ℝ → ℝ := fun z ↦ (-x + z) / (1 - (-x) * z)
  have hF_den : ∀ y ∈ Icc (-ε) ε, 1 / 2 ≤ 1 - x * y ∧ 1 - x * y ≤ 3 / 2 := fun y hy ↦ by
    have hxy_abs : |x * y| < 1 / 2 := by
      rw [abs_mul]
      calc |x| * |y| ≤ |x| * ε := mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg x)
        _ = |x| / (2 * (|x| + 1)) := by dsimp [ε]; ring
        _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact ⟨by linarith [(abs_lt.mp hxy_abs).1, (abs_lt.mp hxy_abs).2],
      by linarith [(abs_lt.mp hxy_abs).1, (abs_lt.mp hxy_abs).2]⟩
  have hGF_id : ∀ y ∈ Icc (-ε) ε, G (F y) = y := fun y hy ↦ by
    have h1 : 1 - x * y ≠ 0 := by linarith [(hF_den y hy).1]
    have hcalc : -x + F y = (y * (1 + x ^ 2)) / (1 - x * y) := by dsimp [F]; field_simp [h1]; ring
    have hid : 1 - (-x) * F y = (1 + x ^ 2) / (1 - x * y) := by dsimp [F]; field_simp [h1]; ring
    dsimp [G]
    rw [hcalc, hid, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ (by positivity)]
  have hG_den : ∀ z ∈ F '' Icc (-ε) ε, 2 / 3 ≤ |1 - (-x) * z| := by
    rintro _ ⟨y, hy, rfl⟩
    have hlo : 1 / 2 ≤ 1 - x * y := (hF_den y hy).1
    have hhi : 1 - x * y ≤ 3 / 2 := (hF_den y hy).2
    have hid : 1 - (-x) * F y = (1 + x ^ 2) / (1 - x * y) := by
      dsimp [F]; field_simp [show 1 - x * y ≠ 0 by linarith]; ring
    rw [abs_of_pos (by rw [hid]; exact div_pos (by positivity) (by linarith)), hid]
    calc (2 / 3 : ℝ) = 1 / (3 / 2) := by norm_num
      _ ≤ (1 + x ^ 2) / (1 - x * y) :=
        div_le_div₀ (by positivity) (by linarith [sq_nonneg x]) (by linarith) hhi
  have hG_Lip : LipschitzOnWith ⟨(1 + (-x) ^ 2) / (2 / 3 : ℝ) ^ 2, by positivity⟩
      G (F '' Icc (-ε) ε) :=
    lipschitzOnWith_add_div_one_sub_mul_of_le_abs (by norm_num) hG_den
  have hGImg_null : volume (G '' ({z : ℝ | f z ≠ 0} ∩ F '' Icc (-ε) ε)) = 0 :=
    (hG_Lip.mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
      (measure_mono_null inter_subset_left hE)
  have hIcc_pos : 0 < volume (Icc (-ε) ε) := by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  have hgood : (Icc (-ε) ε \
      ({y : ℝ | f y ≠ 0} ∪ G '' ({z : ℝ | f z ≠ 0} ∩ F '' Icc (-ε) ε))).Nonempty := by
    by_contra hemp
    have hsub := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)
    exact hIcc_pos.ne' (measure_mono_null hsub (measure_union_null hE hGImg_null))
  obtain ⟨y, hy_Icc, hy_good⟩ := hgood
  have hfy : f y = 0 := not_not.mp fun hne ↦ hy_good (Or.inl hne)
  have hfFy : f (F y) = 0 :=
    not_not.mp fun hne ↦ hy_good (Or.inr ⟨F y, ⟨hne, ⟨y, hy_Icc, rfl⟩⟩, hGF_id y hy_Icc⟩)
  have hsum := heq x y (by linarith [(hF_den y hy_Icc).1])
  rwa [hfy, add_zero, show (x + y) / (1 - x * y) = F y from rfl, hfFy] at hsum

/-- Every Borel measurable function `f : ℝ → ℝ` satisfying `f x + f y = f ((x + y) / (1 - x * y))`
for all `x, y : ℝ` with `x * y ≠ 1` vanishes identically (`f x = 0` for all `x : ℝ`). -/
theorem arctan_eq_zero_of_measurable {f : ℝ → ℝ} (hf : Measurable f)
    (heq : ∀ x y : ℝ, x * y ≠ 1 → f x + f y = f ((x + y) / (1 - x * y))) :
    ∀ x : ℝ, f x = 0 :=
  arctan_eq_zero_of_nullMeasurable hf.nullMeasurable heq

/-- Joint satisfiability and non-vacuity check for the arctangent equation: `fun _ ↦ 0` is Borel
measurable and satisfies `f x + f y = f ((x + y) / (1 - x * y))` on `x * y ≠ 1`, every measurable
solution vanishes identically, and `fun _ : ℝ ↦ (1 : ℝ)` fails the equation. -/
theorem joint_nonvacuity_arctan :
    ∃ f₀ : ℝ → ℝ,
      Measurable f₀ ∧
      (∀ x y : ℝ, x * y ≠ 1 → f₀ x + f₀ y = f₀ ((x + y) / (1 - x * y))) ∧
      (∀ f : ℝ → ℝ, Measurable f →
        (∀ x y : ℝ, x * y ≠ 1 → f x + f y = f ((x + y) / (1 - x * y))) →
        ∀ x : ℝ, f x = 0) ∧
      ¬ (∀ x y : ℝ, x * y ≠ 1 →
        (fun _ : ℝ ↦ (1 : ℝ)) x + (fun _ : ℝ ↦ (1 : ℝ)) y =
          (fun _ : ℝ ↦ (1 : ℝ)) ((x + y) / (1 - x * y))) := by
  refine ⟨fun _ ↦ 0, measurable_const, fun _ _ _ ↦ add_zero 0,
    fun _ hf heq ↦ arctan_eq_zero_of_measurable hf heq, fun h ↦ ?_⟩
  have h0 := h 0 0 (by norm_num)
  norm_num at h0

end ArctanEquation

section SourceCounterexamples

/-- Counterexample showing `z ↦ f (Real.tan z)` preserving `uniformMeasure (-(π / 2)) (π / 2)`
does not imply that `f` preserves `cauchyMeasure 0 1`: `f = Real.arctan` satisfies the first
condition while `(cauchyMeasure 0 1).map Real.arctan ≠ cauchyMeasure 0 1`. -/
theorem erratum_cauchy_tan_conjugacy_disproof :
    ∃ f : ℝ → ℝ, Measurable f ∧
      (uniformMeasure (-(π / 2)) (π / 2)).map (fun z ↦ f (Real.tan z)) =
        uniformMeasure (-(π / 2)) (π / 2) ∧
      (cauchyMeasure 0 1).map f ≠ cauchyMeasure 0 1 := by
  have := isProbabilityMeasure_uniformMeasure (neg_lt_self pi_div_two_pos)
  refine ⟨Real.arctan, Real.continuous_arctan.measurable, ?_, ?_⟩
  · have h_ae : (fun z : ℝ ↦ Real.arctan (Real.tan z)) =ᵐ[uniformMeasure (-(π / 2)) (π / 2)]
        id := by
      rw [uniformMeasure_eq_smul, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact Real.arctan_tan hz.1 hz.2
    rw [Measure.map_congr h_ae, Measure.map_id]
  · intro heq
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ (Iic (π / 2))) heq
    rw [map_arctan_cauchyMeasure, ← ofReal_cdf (uniformMeasure (-(π / 2)) (π / 2)) (π / 2),
      ← ofReal_cdf (cauchyMeasure 0 1) (π / 2)] at hmap
    have hpi : -(π / 2) < π / 2 := neg_lt_self pi_div_two_pos
    rw [cdf_uniformMeasure hpi (π / 2), cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (π / 2)]
      at hmap
    have hr := congrArg ENNReal.toReal hmap
    have hnot : ¬ (π / 2 ≤ -(π / 2)) := not_le_of_gt hpi
    simp only [hnot, le_refl, ↓reduceIte, sub_zero, NNReal.coe_one, div_one] at hr
    have hdiv_lt : Real.arctan (π / 2) / π < 1 / 2 :=
      (div_lt_iff₀ pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (π / 2)])
    have hdiv_gt : -(1 / 2) < Real.arctan (π / 2) / π :=
      (lt_div_iff₀ pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan (π / 2)])
    have hc_pos : 0 ≤ 1 / 2 + Real.arctan (π / 2) / π := by linarith
    rw [ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hc_pos] at hr; linarith

/-- Counterexample showing that characteristic functions do not turn local multiplicativity into
additivity: on the constant variable `Y = 0` (`cauchyMeasure 0 0 = Measure.dirac 0`), the
characteristic function `φY t = 1` satisfies `φY 1 ≠ 2 * φY (1 / 2)` and
`φY (1 + 1) ≠ φY 1 + φY 1`. -/
theorem erratum_dirac_additive_charfun_disproof :
    let φY : ℝ → ℂ := charFun (cauchyMeasure 0 0)
    φY (1 : ℝ) ≠ (2 : ℂ) * φY ((1 : ℝ) / 2) ∧ φY ((1 : ℝ) + 1) ≠ φY 1 + φY 1 := by
  intro φY
  have hval : ∀ t : ℝ, φY t = 1 := fun t ↦ by dsimp [φY]; rw [charFun_cauchyMeasure]; simp
  rw [hval 1, hval (1 / 2), hval (1 + 1)]; constructor <;> norm_num

private theorem cauchyMeasure_Ioc_eq {a b : ℝ} (hab : a ≤ b) :
    cauchyMeasure 0 1 (Ioc a b) =
      ENNReal.ofReal ((Real.arctan b - Real.arctan a) / π) := by
  let γ : Measure ℝ := cauchyMeasure 0 1
  have hcdf : cdf γ b - cdf γ a = (γ (Ioc a b)).toReal := by
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
    have hs : Iic a ⊆ Iic b := Iic_subset_Iic.mpr hab
    rw [← ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top γ _),
      ← measure_sdiff hs measurableSet_Iic.nullMeasurableSet (measure_ne_top γ _), Iic_sdiff_Iic]
  change γ (Ioc a b) = ENNReal.ofReal ((Real.arctan b - Real.arctan a) / π)
  rw [← ENNReal.ofReal_toReal (measure_ne_top γ (Ioc a b)), ← hcdf,
    cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero b,
    cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero a]
  congr 1; simp only [sub_zero, NNReal.coe_one, div_one]; ring

private theorem cauchy_neg_add_div_mem {x y : ℝ} (hx : x ∉ Ioo (1 / 2 : ℝ) 2)
    (hy : y ∈ Icc (99 / 100 : ℝ) (101 / 100)) :
    (-x + y) / (1 - x * y) ∈ Ioo (1 / 2 : ℝ) (3 / 2) := by
  have hden : 1 - x * y ≠ 0 := by
    rcases le_or_gt x (1 / 2) with hx1 | hx1
    · nlinarith [hy.1, hy.2]
    · have hx2 : 2 ≤ x := not_lt.mp fun h ↦ hx ⟨hx1, h⟩; nlinarith [hy.1, hy.2]
  have herr : |(-x + y) / (1 - x * y) - 1| = |y - 1| * |1 + x| / |1 - x * y| := by
    have hcalc : (-x + y) / (1 - x * y) - 1 = ((y - 1) * (1 + x)) / (1 - x * y) := by
      field_simp [hden]; ring
    rw [hcalc, abs_div, abs_mul]
  have hy1 : |y - 1| ≤ 1 / 100 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbound : |1 + x| / |1 - x * y| ≤ 4 := by
    rcases le_or_gt x (1 / 2) with hx1 | hx1
    · rcases le_or_gt x 0 with hx0 | hx0
      · have hpos : 0 < 1 - x * y := by nlinarith [hy.1]
        rw [abs_of_pos hpos, div_le_iff₀ hpos]
        rcases le_or_gt (-1) x with hx1' | hx1'
        · rw [abs_of_nonneg (by linarith)]; nlinarith [hy.1]
        · rw [abs_of_neg (by linarith)]; nlinarith [hy.1]
      · have hpos : 0 < 1 - x * y := by nlinarith [hy.2]
        rw [abs_of_pos hpos, abs_of_pos (by linarith), div_le_iff₀ hpos]; nlinarith [hy.2]
    · have hx2 : 2 ≤ x := not_lt.mp fun h ↦ hx ⟨hx1, h⟩
      have hneg : 1 - x * y < 0 := by nlinarith [hy.1]
      rw [abs_of_neg hneg, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; nlinarith [hy.1]
  have hdist : |(-x + y) / (1 - x * y) - 1| ≤ 1 / 25 := by
    have hden_pos : 0 < |1 - x * y| := abs_pos.mpr hden
    calc |(-x + y) / (1 - x * y) - 1| = |y - 1| * (|1 + x| / |1 - x * y|) := by rw [herr]; ring
      _ ≤ (1 / 100) * 4 := mul_le_mul hy1 hbound (by positivity) (by norm_num)
      _ = 1 / 25 := by norm_num
  rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩

/-- Counterexample showing that replacing `1 - h X * Y` by `1 - X * Y` breaks independence:
with `h = cauchyNeg` (`x ↦ -x`), which preserves `cauchyMeasure 0 1`, `(h X + Y) / (1 - X * Y)`
and `Y` are not independent for independent standard Cauchy variables `X, Y`. -/
theorem erratum_cauchy_den_missing_h_disproof :
    MeasurePreserving cauchyNeg (cauchyMeasure 0 1) (cauchyMeasure 0 1) ∧
      ¬ IndepFun (fun p : ℝ × ℝ ↦ (cauchyNeg p.1 + p.2) / (1 - p.1 * p.2)) Prod.snd
        ((cauchyMeasure 0 1).prod (cauchyMeasure 0 1)) := by
  refine ⟨measurePreserving_cauchyNeg, fun hind ↦ ?_⟩
  let γ : Measure ℝ := cauchyMeasure 0 1
  let P : Measure (ℝ × ℝ) := γ.prod γ
  let Z : ℝ × ℝ → ℝ := fun p ↦ (cauchyNeg p.1 + p.2) / (1 - p.1 * p.2)
  let s : Set ℝ := Ioo (1 / 2) (3 / 2)
  let t₁ : Set ℝ := Icc (99 / 100) (101 / 100)
  let t₂ : Set ℝ := Icc (-(101 / 100)) (-(99 / 100))
  have h_pos_t : ∀ {a b : ℝ}, a < b → 0 < γ (Icc a b) := fun {a b} hab ↦ by
    have hlt2 : 0 < γ (Ioc a b) := by
      rw [cauchyMeasure_Ioc_eq hab.le, ENNReal.ofReal_pos]
      exact div_pos (sub_pos.mpr (Real.arctan_strictMono hab)) pi_pos
    exact lt_of_lt_of_le hlt2 (measure_mono Ioc_subset_Icc_self)
  have ht₁_pos : 0 < γ t₁ := h_pos_t (by norm_num)
  have ht₂_pos : 0 < γ t₂ := h_pos_t (by norm_num)
  have hgood2 : ∀ x ∉ Ioo (-2 : ℝ) (-(1 / 2)), ∀ y ∈ t₂, Z (x, y) ∉ s := by
    intro x hx y hy hmem
    have hy' : -y ∈ t₁ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hx' : -x ∉ Ioo (1 / 2 : ℝ) 2 := fun ⟨h1, h2⟩ ↦ hx ⟨by linarith, by linarith⟩
    have hz' := cauchy_neg_add_div_mem hx' hy'
    have hZeq : (-(-x) + (-y)) / (1 - (-x) * (-y)) = -Z (x, y) := by
      simp only [Z, cauchyNeg_apply]; ring
    rw [hZeq] at hz'; linarith [hz'.1, hmem.1]
  have hrect1 : (Ioo (1 / 2 : ℝ) 2)ᶜ ×ˢ t₁ ⊆ Z ⁻¹' s ∩ Prod.snd ⁻¹' t₁ := fun p ⟨hx, hy⟩ ↦
    ⟨show Z p ∈ s by simpa only [Z, cauchyNeg_apply] using cauchy_neg_add_div_mem hx hy, hy⟩
  have hrect2 : Z ⁻¹' s ∩ Prod.snd ⁻¹' t₂ ⊆ (Ioo (-2 : ℝ) (-(1 / 2))) ×ˢ t₂ := fun p ⟨hz, hy⟩ ↦
    ⟨not_not.mp fun hx ↦ hgood2 p.1 hx p.2 hy hz, hy⟩
  have h1 := hind.measure_inter_preimage_eq_mul measurableSet_Ioo measurableSet_Icc (s := s)
    (t := t₁)
  have h2 := hind.measure_inter_preimage_eq_mul measurableSet_Ioo measurableSet_Icc (s := s)
    (t := t₂)
  rw [(measurePreserving_snd (μ := γ) (ν := γ)).measure_preimage
    measurableSet_Icc.nullMeasurableSet] at h1 h2
  change P (Z ⁻¹' s ∩ Prod.snd ⁻¹' t₁) = P (Z ⁻¹' s) * γ t₁ at h1
  change P (Z ⁻¹' s ∩ Prod.snd ⁻¹' t₂) = P (Z ⁻¹' s) * γ t₂ at h2
  have h_le1 : γ (Ioo (1 / 2 : ℝ) 2)ᶜ ≤ P (Z ⁻¹' s) :=
    (ENNReal.mul_le_mul_iff_left ht₁_pos.ne' (measure_ne_top γ _)).mp <| by
      rw [← h1, ← Measure.prod_prod (μ := γ) (ν := γ)]; exact measure_mono hrect1
  have h_le2 : P (Z ⁻¹' s) ≤ γ (Ioo (-2 : ℝ) (-(1 / 2))) :=
    (ENNReal.mul_le_mul_iff_left ht₂_pos.ne' (measure_ne_top γ _)).mp <| by
      rw [← h2, ← Measure.prod_prod (μ := γ) (ν := γ)]; exact measure_mono hrect2
  have h_chain : γ (Ioo (1 / 2 : ℝ) 2)ᶜ ≤ γ (Ioo (-2 : ℝ) (-(1 / 2))) := h_le1.trans h_le2
  have hsymm : γ (Ioo (-2 : ℝ) (-(1 / 2))) = γ (Ioo (1 / 2 : ℝ) 2) := by
    have himg : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (-2 : ℝ) (-(1 / 2)) = Ioo (1 / 2 : ℝ) 2 := by
      ext x; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    have hneg_γ : γ.map (Neg.neg : ℝ → ℝ) = γ := by
      simpa only [show cauchyNeg = Neg.neg from funext cauchyNeg_apply] using
        measurePreserving_cauchyNeg.map_eq
    conv_lhs => rw [← hneg_γ, Measure.map_apply measurable_neg measurableSet_Ioo, himg]
  rw [hsymm] at h_chain
  have hhalf_le : (1 : ℝ≥0∞) ≤ 2 * γ (Ioo (1 / 2 : ℝ) 2) := by
    have hadd : γ (Ioo (1 / 2 : ℝ) 2) + γ (Ioo (1 / 2 : ℝ) 2)ᶜ = 1 := by
      rw [measure_add_measure_compl measurableSet_Ioo, measure_univ]
    rw [← hadd, two_mul]; exact add_le_add_right h_chain _
  have hIoo_lt : 2 * γ (Ioo (1 / 2 : ℝ) 2) < 1 := by
    have h_arc_gt : π / 8 < Real.arctan (1 / 2) := by
      have h1 : Real.arctan (3⁻¹ : ℝ) < Real.arctan (2⁻¹ : ℝ) :=
        Real.arctan_strictMono (by norm_num)
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; linarith [Real.arctan_inv_2_add_arctan_inv_3]
    have h_tan_add : Real.arctan 2 + Real.arctan (1 / 2) = π / 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.arctan_inv_of_pos (by norm_num)]; ring
    have hdiff_lt : (Real.arctan 2 - Real.arctan (1 / 2)) / π < 1 / 4 :=
      (div_lt_iff₀ pi_pos).mpr (by linarith)
    have hle_Ioc : γ (Ioo (1 / 2 : ℝ) 2) ≤
        ENNReal.ofReal ((Real.arctan 2 - Real.arctan (1 / 2)) / π) :=
      (measure_mono Ioo_subset_Ioc_self).trans_eq (cauchyMeasure_Ioc_eq (by norm_num))
    have h_two_mul : (2 : ℝ≥0∞) * γ (Ioo (1 / 2 : ℝ) 2) ≤ ENNReal.ofReal (1 / 2) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      refine (mul_le_mul_right hle_Ioc _).trans ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine lt_of_le_of_lt h_two_mul ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; norm_num
  exact (not_le_of_gt hIoo_lt) hhalf_le

/-- Counterexample witnessing why `y ↦ (a + y) / (1 - a * y)` requires excluding `1 / a` rather
than `a`: at `a = 2 ≠ 0`, `y = 1 / 2 ∈ ℝ \ {2}` satisfies `1 - 2 * y = 0`, and
`z = -4 / 3 ∈ ℝ \ {-1 / 2}` lies outside
`(fun y ↦ (2 + y) / (1 - 2 * y)) '' {y | y ≠ 2 ∧ 1 - 2 * y ≠ 0}`. -/
theorem erratum_cauchy_domain_and_image_disproof :
    let a : ℝ := 2
    a ≠ 0 ∧ (1 / a ∈ ({a}ᶜ : Set ℝ) ∧ 1 - a * (1 / a) = 0) ∧
      (-(4 / 3 : ℝ) ∈ ({-(1 / a)}ᶜ : Set ℝ) ∧
        -(4 / 3 : ℝ) ∉ (fun y : ℝ ↦ (a + y) / (1 - a * y)) ''
          {y : ℝ | y ≠ a ∧ 1 - a * y ≠ 0}) := by
  intro a
  refine ⟨by norm_num, ⟨by dsimp [a]; norm_num, by dsimp [a]; norm_num⟩,
    ⟨by dsimp [a]; norm_num, ?_⟩⟩
  rintro ⟨y, ⟨hy_ne, hden⟩, hy_eq⟩
  rw [div_eq_iff hden] at hy_eq
  exact hy_ne (by dsimp [a] at hy_eq; linarith)

/-- Counterexample for miscomputed quotient-rule numerators of `y ↦ (a + y) / (1 - a * y)`:
1. At `a = 1 / 2` and `y = 0`, the derivative `(1 + a ^ 2) / (1 - a * y) ^ 2 = 5 / 4` is strictly
   less than `4 * a * (1 + a) * (1 - a / 2) = 9 / 4`.
2. At `a = 2` and `y = 0`, the derivative `5` differs from
   `(a + a ^ 2 - a ^ 2 * y + a * y) / (1 - a * y) ^ 2 = 6`. -/
theorem erratum_arctan_deriv_disproof :
    (HasDerivAt (fun y : ℝ ↦ ((1 / 2 : ℝ) + y) / (1 - (1 / 2 : ℝ) * y)) (5 / 4) 0 ∧
      (5 / 4 : ℝ) < 4 * (1 / 2) * (1 + 1 / 2) * (1 - (1 / 2) / 2)) ∧
    (HasDerivAt (fun y : ℝ ↦ ((2 : ℝ) + y) / (1 - (2 : ℝ) * y)) 5 0 ∧
      ((2 : ℝ) + 2 ^ 2 - 2 ^ 2 * 0 + 2 * 0) / (1 - 2 * 0) ^ 2 ≠ 5) := by
  have hderiv : ∀ a : ℝ,
      HasDerivAt (fun y : ℝ ↦ (a + y) / (1 - a * y)) (1 + a ^ 2) 0 := fun a ↦ by
    have hnum : HasDerivAt (fun y : ℝ ↦ a + y) 1 0 := (hasDerivAt_id' 0).const_add a
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - a * y) (-a) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_sub 1
    convert hnum.fun_div hden (by norm_num) using 1; ring
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · convert hderiv (1 / 2) using 1; norm_num
  · convert hderiv 2 using 1; norm_num

/-- Counterexample showing that violating the `< 1` level-set bound in the Cauchy
addition-division theorem does not by itself force almost-everywhere constancy: the Borel function
`f = Set.indicator (Icc (0 : ℝ) 1) (fun _ ↦ 1)` satisfies `volume {x | f x = 1} = 1`, yet fails to
be almost everywhere equal to any constant `C : ℝ`. -/
theorem erratum_arctan_blackbox_deduction_gap :
    let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    Measurable f ∧ ¬ (∀ c : ℝ, volume {x : ℝ | f x = c} < 1) ∧
      ∀ C : ℝ, volume {x : ℝ | f x ≠ C} ≠ 0 := by
  classical
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  refine ⟨measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · intro hlt
    have hset : {x : ℝ | f x = 1} = Icc (0 : ℝ) 1 := by ext x; simp [f]
    have h1 := hlt 1; rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h1
    exact lt_irrefl 1 h1
  · intro C hnull
    by_cases hC : C = 1
    · subst hC
      have hsub : Ioo (1 : ℝ) 2 ⊆ {x : ℝ | f x ≠ 1} := fun x hx ↦ by
        have hnot : x ∉ Icc (0 : ℝ) 1 := fun hmem ↦ not_le_of_gt hx.1 hmem.2
        dsimp [f]; rw [indicator_of_notMem hnot]; exact zero_ne_one
      have h0 := measure_mono_null hsub hnull
      rw [Real.volume_Ioo, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one] at h0
      exact one_ne_zero h0
    · have hsub : Icc (0 : ℝ) 1 ⊆ {x : ℝ | f x ≠ C} := fun x hx ↦ by
        dsimp [f]; rw [indicator_of_mem hx]; exact Ne.symm hC
      have h0 := measure_mono_null hsub hnull
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h0; exact one_ne_zero h0

end SourceCounterexamples

end Papers.arxiv_2105_09804
