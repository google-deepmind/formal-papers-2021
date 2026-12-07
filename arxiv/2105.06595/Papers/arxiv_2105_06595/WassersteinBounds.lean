module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Chen, Thomas Trogdon, Shashanka
   Ubaru, "Analysis of stochastic Lanczos quadrature for spectrum approximation",
   arXiv:2105.06595 (v2), https://arxiv.org/abs/2105.06595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_06595.Defs
public import Papers.arxiv_2105_06595.GaussQuadDefs
public import Papers.arxiv_2105_06595.KarlinShapleyAndInterlacing
public import Papers.arxiv_2105_06595.LanczosDefs
public import Papers.arxiv_2105_06595.WeightedCesmConcentration
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.Approximation.Jackson.Algebraic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wasserstein Distance Bounds and Added-Point Guarantees

Formalization of the Wasserstein distance bounds and added-point concentration/interlacing
guarantees for `arXiv:2105.06595v2` under standard Lean axioms:

1. **Moment-Matching Wasserstein Bound**: `wassersteinDist_le_of_momentsEqualUpTo`,
   `wassersteinDist_lt_of_momentsEqualUpTo`, and boundary counterexamples
   (`not_wassersteinDist_lt_of_eq`, `not_wassersteinDist_le_of_s_zero`).
2. **Uniform CDF and SLQ Wasserstein Lower Bound**: `uniformUnitCdf`,
   `constantOffIcc_uniformUnitCdf`, `isCdf_uniformUnitCdf`,
   `one_div_four_mul_le_wassersteinDist_uniform_stepCdf`, and `slq_wasserstein_lower_bound`.
3. **A Priori SLQ Guarantee and Added-Point Bounds**: `slq_wasserstein_apriori` and
   `added_points_interlace_and_full_bound`.

## Source correspondence

- `lanczos_spec_body.tex` lines 296–305, 329–338, 368–374, 698–802.
- `lanczos_spec_appendix.tex` lines 205–237, 361–422.

## Formalization Notes

- Moment-matching Wasserstein strict inequality requires `1 ≤ s` and `a < b`.
- Added-point concentration exponent writes `t^{-2}` instead of `t^2` and leaves `\bar{v}_i`
  unnormalized.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2105_06595

/-! ### 1. Moment-Matching Wasserstein Bound -/

section MomentWasserstein

private lemma integrable_kernel_prod_measureOfCdf {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ t, |g t| ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then g p.1 else 0)
      ((volume.restrict (Set.Icc a b)).prod (measureOfCdf μ hμ)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then g p.1 else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (hg_meas.comp measurable_fst) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · exact hg_bd p.1
  · simp

private lemma intervalIntegrable_of_abs_le_one {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ t, |g t| ≤ 1) (u v : ℝ) : IntervalIntegrable g volume u v := by
  have hbound : ∀ x y : ℝ, IntegrableOn g (Set.Ioc x y) volume := fun x y ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc x y)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
  exact ⟨hbound u v, hbound v u⟩

private lemma integral_Icc_mul_cdf_eq {μ : ℝ → ℝ} (hμ : IsCdf μ) {a b : ℝ}
    (hμ_supp : ConstantOffIcc μ a b) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ t, |g t| ≤ 1) :
    ∫ t in Set.Icc a b, g t * μ t =
      (∫ t in a..b, g t) + ∫ y, (- ∫ t in a..y, g t) ∂(measureOfCdf μ hμ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then g p.1 else 0
  have hK : Integrable K ((volume.restrict (Set.Icc a b)).prod (measureOfCdf μ hμ)) :=
    integrable_kernel_prod_measureOfCdf hμ hg_meas hg_bd
  have hFub := (MeasureTheory.integral_prod K hK).symm.trans (MeasureTheory.integral_prod_symm K hK)
  have hL : ∫ t in Set.Icc a b, ∫ y, K (t, y) ∂(measureOfCdf μ hμ) =
      ∫ t in Set.Icc a b, g t * μ t := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    have hind : (fun y ↦ K (t, y)) = (Set.Iic t).indicator (fun _ ↦ g t) := by
      ext y; simp [K, Set.indicator_apply]
    rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      Measure.real_def, measureOfCdf_Iic μ hμ t, ENNReal.toReal_ofReal (hμ.nonneg t), mul_comm]
  have hf_lip : ∀ x y : ℝ, |(- ∫ t in a..x, g t) - (- ∫ t in a..y, g t)| ≤ |x - y| := by
    intro x y
    have hsub : (- ∫ t in a..x, g t) - (- ∫ t in a..y, g t) = ∫ t in x..y, g t := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd a x)
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd x y)
      linarith
    rw [hsub]
    calc |∫ t in x..y, g t|
      _ ≤ 1 * |y - x| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := 1)
            (f := g) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
      _ = |x - y| := by rw [one_mul, abs_sub_comm]
  have hf_cont : Continuous (fun y : ℝ ↦ - ∫ t in a..y, g t) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact hf_lip x y).continuous
  have hf_int : Integrable (fun y : ℝ ↦ - ∫ t in a..y, g t) (measureOfCdf μ hμ) :=
    integrable_of_continuous_of_constantOffIcc hμ hμ_supp hf_cont
  have hR : ∫ y, (∫ t in Set.Icc a b, K (t, y)) ∂(measureOfCdf μ hμ) =
      (∫ t in a..b, g t) + ∫ y, (- ∫ t in a..y, g t) ∂(measureOfCdf μ hμ) := by
    have hae : ∀ᵐ y ∂(measureOfCdf μ hμ),
        ∫ t in Set.Icc a b, K (t, y) = (∫ t in a..b, g t) + (- ∫ t in a..y, g t) := by
      filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with y hy
      have hind : (fun t ↦ K (t, y)) = (Set.Ici y).indicator g := by
        ext t; simp [K, Set.indicator_apply]
      rw [hind, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Icc a b ∩ Set.Ici y = Set.Icc y b := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun ⟨⟨_, htb⟩, hyt⟩ ↦ ⟨hyt, htb⟩, fun ⟨hyt, htb⟩ ↦ ⟨⟨hy.1.trans hyt, htb⟩, hyt⟩⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hy.2]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd a y)
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd y b)
      linarith
    rw [integral_congr_ae hae, integral_add (integrable_const _) hf_int, integral_const,
      probReal_univ, one_smul]
  rw [← hL, hFub, hR]

/-- Moment-matching Wasserstein distance bound: if two CDFs `μ` and `ν` are constant off `[a, b]`
and share all moments up to degree `s ≥ 1`, then
`d_W(μ, ν) ≤ 2 * (b - a) * (1 + π^2 / 2) * s⁻¹`. -/
theorem wassersteinDist_le_of_momentsEqualUpTo {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b)
    {s : ℕ} (hs : 1 ≤ s) (hmom : MomentsEqualUpTo μ ν s) :
    wassersteinDist μ ν ≤ 2 * (b - a) * (1 + Real.pi ^ 2 / 2) * (s : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
  have : IsProbabilityMeasure (measureOfCdf ν hν) := isProbabilityMeasure_measureOfCdf ν hν
  have hab : a ≤ b := le_of_constantOffIcc hμ_supp
  have hμs := (constantOffIcc_def μ a b).mp hμ_supp
  have hνs := (constantOffIcc_def ν a b).mp hν_supp
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ μ t - ν t then 1 else -1
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const
      (hμ.monotone.measurable.sub hν.monotone.measurable)) measurable_const measurable_const
  have hg_bd : ∀ t, |g t| ≤ 1 := fun t ↦ by simp only [g]; split_ifs <;> norm_num
  let f : ℝ → ℝ := fun x ↦ - ∫ t in a..x, g t
  have hf_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ 1 * |x - y| := by
    intro x _ y _
    have hsub : f x - f y = ∫ t in x..y, g t := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd a x)
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd x y)
      simp only [f]; linarith
    rw [hsub]
    calc |∫ t in x..y, g t|
      _ ≤ 1 * |y - x| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := 1)
            (f := g) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
      _ = 1 * |x - y| := by rw [abs_sub_comm]
  have hf_cont : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    have hsub : f x - f y = ∫ t in x..y, g t := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd a x)
        (intervalIntegrable_of_abs_le_one hg_meas hg_bd x y)
      simp only [f]; linarith
    rw [Real.dist_eq, Real.dist_eq, hsub, NNReal.coe_one, one_mul]
    calc |∫ t in x..y, g t|
      _ ≤ 1 * |y - x| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := 1)
            (f := g) (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hg_bd t)
      _ = |x - y| := by rw [one_mul, abs_sub_comm]
  have hW_eq : wassersteinDist μ ν =
      (∫ y, f y ∂(measureOfCdf μ hμ)) - ∫ y, f y ∂(measureOfCdf ν hν) := by
    rw [wassersteinDist_def]
    have hind : (fun t : ℝ ↦ |μ t - ν t|) =
        (Set.Icc a b).indicator (fun t ↦ g t * μ t - g t * ν t) := by
      ext t
      by_cases ht : t ∈ Set.Icc a b
      · rw [Set.indicator_of_mem ht]
        simp only [g]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      · rw [Set.indicator_of_notMem ht]
        rcases not_and_or.mp ht with hlt | hgt
        · rw [hμs.1 t (lt_of_not_ge hlt), hνs.1 t (lt_of_not_ge hlt), sub_self, abs_zero]
        · rw [hμs.2 t (le_of_not_ge hgt), hνs.2 t (le_of_not_ge hgt), sub_self, abs_zero]
    have hIcc_int : ∀ {ρ : ℝ → ℝ}, IsCdf ρ → IntegrableOn (fun t ↦ g t * ρ t) (Set.Icc a b) := by
      intro ρ hρ
      have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      refine Integrable.of_bound (hg_meas.mul hρ.monotone.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg t)]
      exact (mul_le_mul_of_nonneg_right (hg_bd t) (hρ.nonneg t)).trans (by linarith [hρ.le_one t])
    rw [hind, integral_indicator measurableSet_Icc,
      integral_sub (hIcc_int hμ) (hIcc_int hν),
      integral_Icc_mul_cdf_eq hμ hμ_supp hg_meas hg_bd,
      integral_Icc_mul_cdf_eq hν hν_supp hg_meas hg_bd]
    ring
  obtain ⟨p, hp_deg, hp_approx⟩ :=
    Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOn hab zero_le_one hf_lip hs
  set B : ℝ := (b - a) * (1 + Real.pi ^ 2 / 2) * 1 / (s : ℝ)
  have hmom_p : ∫ y, p.eval y ∂(measureOfCdf μ hμ) = ∫ y, p.eval y ∂(measureOfCdf ν hν) :=
    ((momentsEqualUpTo_iff_of_constantOffIcc hμ hν hμ_supp hν_supp s).mp hmom) p hp_deg
  have hf_int_μ : Integrable f (measureOfCdf μ hμ) :=
    integrable_of_continuous_of_constantOffIcc hμ hμ_supp hf_cont
  have hf_int_ν : Integrable f (measureOfCdf ν hν) :=
    integrable_of_continuous_of_constantOffIcc hν hν_supp hf_cont
  have hp_int_μ : Integrable (fun y ↦ p.eval y) (measureOfCdf μ hμ) :=
    integrable_of_continuous_of_constantOffIcc hμ hμ_supp p.continuous
  have hp_int_ν : Integrable (fun y ↦ p.eval y) (measureOfCdf ν hν) :=
    integrable_of_continuous_of_constantOffIcc hν hν_supp p.continuous
  have hsub_eq : wassersteinDist μ ν =
      (∫ y, (f y - p.eval y) ∂(measureOfCdf μ hμ)) -
        ∫ y, (f y - p.eval y) ∂(measureOfCdf ν hν) := by
    rw [hW_eq, integral_sub hf_int_μ hp_int_μ, integral_sub hf_int_ν hp_int_ν, hmom_p]; ring
  have hbd_μ : |∫ y, (f y - p.eval y) ∂(measureOfCdf μ hμ)| ≤ B := by
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := measureOfCdf μ hμ)
      (f := fun y ↦ f y - p.eval y) (C := B) (by
        filter_upwards [ae_mem_Icc_measureOfCdf hμ hμ_supp] with y hy
        rw [Real.norm_eq_abs]; exact hp_approx y hy)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
  have hbd_ν : |∫ y, (f y - p.eval y) ∂(measureOfCdf ν hν)| ≤ B := by
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := measureOfCdf ν hν)
      (f := fun y ↦ f y - p.eval y) (C := B) (by
        filter_upwards [ae_mem_Icc_measureOfCdf hν hν_supp] with y hy
        rw [Real.norm_eq_abs]; exact hp_approx y hy)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm
  have hle2B : wassersteinDist μ ν ≤ 2 * B := by
    rw [hsub_eq]
    have h1 := le_abs_self (∫ y, (f y - p.eval y) ∂(measureOfCdf μ hμ))
    have h2 := neg_le_abs (∫ y, (f y - p.eval y) ∂(measureOfCdf ν hν))
    linarith
  refine hle2B.trans_eq ?_
  simp only [B, mul_one, div_eq_mul_inv]
  ring

/-- Strict moment-matching Wasserstein distance bound: for a nondegenerate support interval
`a < b` and `1 ≤ s`, `d_W(μ, ν) < 12 * (b - a) * s⁻¹`. -/
theorem wassersteinDist_lt_of_momentsEqualUpTo {μ ν : ℝ → ℝ} (hμ : IsCdf μ) (hν : IsCdf ν)
    {a b : ℝ} (hab : a < b) (hμ_supp : ConstantOffIcc μ a b) (hν_supp : ConstantOffIcc ν a b)
    {s : ℕ} (hs : 1 ≤ s) (hmom : MomentsEqualUpTo μ ν s) :
    wassersteinDist μ ν < 12 * (b - a) * (s : ℝ)⁻¹ := by
  have hle := wassersteinDist_le_of_momentsEqualUpTo hμ hν hμ_supp hν_supp hs hmom
  refine hle.trans_lt ?_
  have hpi : 1 + Real.pi ^ 2 / 2 < 6 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hs_inv : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hs)
  have hmul : 2 * (b - a) * (1 + Real.pi ^ 2 / 2) < 12 * (b - a) := by nlinarith
  exact mul_lt_mul_of_pos_right hmul hs_inv

/-- Necessity of `a < b` for the strict moment-matching Wasserstein inequality: when `a = b`, the
right-hand side is `0`, so the strict bound fails even for identical CDFs. -/
theorem not_wassersteinDist_lt_of_eq :
    ∃ (μ : ℝ → ℝ) (a : ℝ), IsCdf μ ∧ ConstantOffIcc μ a a ∧ MomentsEqualUpTo μ μ 1 ∧
      ¬ (wassersteinDist μ μ < 12 * (a - a) * (1 : ℝ)⁻¹) := by
  let μ : ℝ → ℝ := stepCdf ![0] ![1]
  have hμ : IsCdf μ := isCdf_stepCdf ![0] (fun i ↦ by fin_cases i; norm_num) (by simp)
  have hsupp : ConstantOffIcc μ 0 0 := (constantOffIcc_def μ 0 0).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp [μ, stepCdf_apply, not_le_of_gt hx]
    · simp [μ, stepCdf_apply, hx]
  refine ⟨μ, 0, hμ, hsupp, ?_, by simp⟩
  exact (momentsEqualUpTo_iff_of_constantOffIcc hμ hμ hsupp hsupp 1).mpr fun _ _ ↦ rfl

/-- Necessity of `1 ≤ s` for the moment-matching Wasserstein bound: at `s = 0`, two Dirac CDFs on
`[0, 1]` share degree-`0` moments yet have Wasserstein distance `1`. -/
theorem not_wassersteinDist_le_of_s_zero :
    ∃ (μ ν : ℝ → ℝ), IsCdf μ ∧ IsCdf ν ∧ ConstantOffIcc μ 0 1 ∧ ConstantOffIcc ν 0 1 ∧
      MomentsEqualUpTo μ ν 0 ∧ wassersteinDist μ ν = 1 ∧
      ¬ (wassersteinDist μ ν ≤ 2 * (1 - 0) * (1 + Real.pi ^ 2 / 2) * (0 : ℝ)⁻¹) := by
  let μ : ℝ → ℝ := stepCdf ![0] ![1]
  let ν : ℝ → ℝ := stepCdf ![1] ![1]
  have hμ : IsCdf μ := isCdf_stepCdf ![0] (fun i ↦ by fin_cases i; norm_num) (by simp)
  have hν : IsCdf ν := isCdf_stepCdf ![1] (fun i ↦ by fin_cases i; norm_num) (by simp)
  have hμ_supp : ConstantOffIcc μ 0 1 := (constantOffIcc_def μ 0 1).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp [μ, stepCdf_apply, not_le_of_gt hx]
    · simp [μ, stepCdf_apply, show (0 : ℝ) ≤ x by linarith]
  have hν_supp : ConstantOffIcc ν 0 1 := (constantOffIcc_def ν 0 1).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp [ν, stepCdf_apply, not_le_of_gt (lt_trans hx zero_lt_one)]
    · simp [ν, stepCdf_apply, hx]
  have hmom : MomentsEqualUpTo μ ν 0 := by
    refine (momentsEqualUpTo_iff_of_constantOffIcc hμ hν hμ_supp hν_supp 0).mpr fun p hp ↦ ?_
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
    have : IsProbabilityMeasure (measureOfCdf μ hμ) := isProbabilityMeasure_measureOfCdf μ hμ
    have : IsProbabilityMeasure (measureOfCdf ν hν) := isProbabilityMeasure_measureOfCdf ν hν
    rw [hpC]; simp
  have hW : wassersteinDist μ ν = 1 := by
    rw [wassersteinDist_def]
    have hind : (fun x : ℝ ↦ |μ x - ν x|) = (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        simp [μ, ν, stepCdf_apply, hx.1, not_le_of_gt hx.2]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_Ico, not_and, not_lt] at hx
        by_cases h0 : (0 : ℝ) ≤ x
        · simp [μ, ν, stepCdf_apply, h0, hx h0]
        · have h1 : ¬ (1 : ℝ) ≤ x := by linarith
          simp [μ, ν, stepCdf_apply, h0, h1]
    rw [hind, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le zero_le_one]
    norm_num
  exact ⟨μ, ν, hμ, hν, hμ_supp, hν_supp, hmom, hW, by rw [hW]; simp⟩

end MomentWasserstein

/-! ### 2. Uniform CDF and SLQ Wasserstein Lower Bound -/

section WassersteinLowerBound

/-- Uniform cumulative distribution function $\Upsilon(x) = \min(1, \max(0, x))$ on $[0, 1]$. -/
noncomputable def uniformUnitCdf (x : ℝ) : ℝ :=
  min 1 (max 0 x)

/-- Definitional unfolding of `uniformUnitCdf`. -/
theorem uniformUnitCdf_def : uniformUnitCdf = fun x ↦ min 1 (max 0 x) := by rfl

/-- Pointwise evaluation of `uniformUnitCdf`. -/
@[simp, grind =]
theorem uniformUnitCdf_apply (x : ℝ) : uniformUnitCdf x = min 1 (max 0 x) := by rfl

/-- `uniformUnitCdf` is constant off `[0, 1]`. -/
theorem constantOffIcc_uniformUnitCdf : ConstantOffIcc uniformUnitCdf 0 1 :=
  (constantOffIcc_def uniformUnitCdf 0 1).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [uniformUnitCdf_apply, max_eq_left hx.le, min_eq_right zero_le_one]
    · rw [uniformUnitCdf_apply, max_eq_right (zero_le_one.trans hx), min_eq_left hx]

/-- `uniformUnitCdf` is a probability distribution function (`IsCdf`). -/
theorem isCdf_uniformUnitCdf : IsCdf uniformUnitCdf where
  monotone := fun _ _ hxy ↦ min_le_min le_rfl (max_le_max le_rfl hxy)
  continuousWithinAt_Ici := fun x ↦
    (continuous_const.min (continuous_const.max continuous_id)).continuousAt.continuousWithinAt
  tendsto_atBot := tendsto_const_nhds.congr' <| by
    have h0 := ((constantOffIcc_def uniformUnitCdf 0 1).mp constantOffIcc_uniformUnitCdf).1
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (h0 x hx).symm
  tendsto_atTop := tendsto_const_nhds.congr' <| by
    have h1 := ((constantOffIcc_def uniformUnitCdf 0 1).mp constantOffIcc_uniformUnitCdf).2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (h1 x hx).symm

private lemma constantOffIcc_mono {μ : ℝ → ℝ} {a b a' b' : ℝ} (h : ConstantOffIcc μ a b)
    (ha : a' ≤ a) (hb : b ≤ b') : ConstantOffIcc μ a' b' := by
  have hs := (constantOffIcc_def μ a b).mp h
  exact (constantOffIcc_def μ a' b').mpr
    ⟨fun x hx ↦ hs.1 x (hx.trans_le ha), fun x hx ↦ hs.2 x (hb.trans hx)⟩

private lemma constantOffIcc_stepCdf_of_bounds {k : ℕ} {θ d : Fin k → ℝ} (hsum : ∑ j, d j = 1)
    {a b : ℝ} (hθ : ∀ j, θ j ∈ Set.Icc a b) : ConstantOffIcc (stepCdf θ d) a b :=
  (constantOffIcc_def (stepCdf θ d) a b).mpr <| by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [stepCdf_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [not_le_of_gt (hx.trans_le (hθ j).1)]
    · rw [stepCdf_apply]
      calc ∑ j : Fin k, d j * (if θ j ≤ x then 1 else 0)
        _ = ∑ j : Fin k, d j := Finset.sum_congr rfl fun j _ ↦ by
          simp [(hθ j).2.trans hx]
        _ = 1 := hsum

private lemma intervalIntegral_abs_sub_eq_of_mem_Icc {u v c : ℝ} (huc : u ≤ c) (hcv : c ≤ v) :
    ∫ y in u..v, |c - y| = ((c - u) ^ 2 + (v - c) ^ 2) / 2 := by
  have hid : Continuous (fun y : ℝ ↦ y) := continuous_id
  have h1 : ∫ y in u..c, |c - y| = (c - u) ^ 2 / 2 := by
    have hcongr : EqOn (fun y ↦ |c - y|) (fun y ↦ c - y) (Set.uIcc u c) := fun y hy ↦ by
      rw [Set.uIcc_of_le huc] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      intervalIntegrable_const (hid.intervalIntegrable u c),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have h2 : ∫ y in c..v, |c - y| = (v - c) ^ 2 / 2 := by
    have hcongr : EqOn (fun y ↦ |c - y|) (fun y ↦ y - c) (Set.uIcc c v) := fun y hy ↦ by
      rw [Set.uIcc_of_le hcv] at hy
      change |c - y| = y - c
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hy.1)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      (hid.intervalIntegrable c v) intervalIntegrable_const,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hcont : Continuous (fun y : ℝ ↦ |c - y|) :=
    continuous_abs.comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable u c) (hcont.intervalIntegrable c v), h1, h2]
  ring

private lemma quarter_sq_le_intervalIntegral_abs_sub {u v : ℝ} (huv : u ≤ v) (c : ℝ) :
    (v - u) ^ 2 / 4 ≤ ∫ y in u..v, |c - y| := by
  have hid : Continuous (fun y : ℝ ↦ y) := continuous_id
  rcases le_or_gt c u with hcu | huc
  · have hcongr : EqOn (fun y ↦ |c - y|) (fun y ↦ y - c) (Set.uIcc u v) := fun y hy ↦ by
      rw [Set.uIcc_of_le huv] at hy
      change |c - y| = y - c
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hy.1])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
      (hid.intervalIntegrable u v) intervalIntegrable_const,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    nlinarith
  · rcases le_or_gt c v with hcv | hvc
    · rw [intervalIntegral_abs_sub_eq_of_mem_Icc huc.le hcv]
      nlinarith [sq_nonneg (2 * c - u - v)]
    · have hcongr : EqOn (fun y ↦ |c - y|) (fun y ↦ c - y) (Set.uIcc u v) := fun y hy ↦ by
        rw [Set.uIcc_of_le huv] at hy; exact abs_of_nonneg (by linarith [hy.2])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub
        intervalIntegrable_const (hid.intervalIntegrable u v),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      nlinarith

private lemma wassersteinDist_uniformUnitCdf_stepCdf_eq_sum {K : ℕ} {θ d : Fin K → ℝ}
    (hθ_mono : Monotone θ) (hθ_mem : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) :
    let D : Fin (K + 1) → ℝ := fun r ↦ ∑ i : Fin K, if (i : ℕ) < r then d i else 0
    wassersteinDist uniformUnitCdf (stepCdf θ d) =
      ∑ j : Fin K, ∫ y in D j.castSucc..D j.succ, |θ j - y| := by
  intro D
  have hcdf : IsCdf (stepCdf θ d) := isCdf_stepCdf θ hd hsum
  have hsupp := (constantOffIcc_def (stepCdf θ d) 0 1).mp
    (constantOffIcc_stepCdf_of_bounds hsum hθ_mem)
  have hunif := (constantOffIcc_def uniformUnitCdf 0 1).mp constantOffIcc_uniformUnitCdf
  let φ : ℝ → ℝ := stepCdf θ d
  have hφ_mem : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨hcdf.nonneg x, hcdf.le_one x⟩
  let H : ℝ × ℝ → ℝ := fun p ↦
    if (φ p.1 ≤ p.2 ∧ p.2 < p.1) ∨ (p.1 ≤ p.2 ∧ p.2 < φ p.1) then 1 else 0
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hH_meas : Measurable H := by
    have hφ1 : Measurable (fun p : ℝ × ℝ ↦ φ p.1) := hcdf.monotone.measurable.comp measurable_fst
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((measurableSet_le hφ1 measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)).union
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd hφ1))
  have hH_int : Integrable H
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      simp only [H, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hW_eq : wassersteinDist uniformUnitCdf φ =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1, H (x, y) := by
    rw [wassersteinDist_def]
    have hind : (fun x : ℝ ↦ |uniformUnitCdf x - φ x|) =
        (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ |x - φ x|) := by
      ext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, uniformUnitCdf_apply, max_eq_right hx.1, min_eq_right hx.2]
      · rw [Set.indicator_of_notMem hx]
        dsimp only [φ]
        rcases not_and_or.mp hx with hlt | hgt
        · rw [hunif.1 x (lt_of_not_ge hlt), hsupp.1 x (lt_of_not_ge hlt), sub_self, abs_zero]
        · rw [hunif.2 x (le_of_not_ge hgt), hsupp.2 x (le_of_not_ge hgt), sub_self, abs_zero]
    rw [hind, integral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rcases le_or_gt (φ x) x with hle | hlt
    · have hset : (fun y ↦ H (x, y)) = (Set.Ico (φ x) x).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp only [H, Set.indicator_apply, Set.mem_Ico]
        exact if_congr ⟨fun h ↦ h.elim id fun h2 ↦ by linarith, Or.inl⟩ rfl rfl
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ico (φ x) x = Set.Ico (φ x) x :=
        Set.inter_eq_right.mpr fun y hy ↦ ⟨(hφ_mem x).1.trans hy.1, hy.2.le.trans hx.2⟩
      rw [hset, setIntegral_indicator measurableSet_Ico, hinter,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hle,
        abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hset : (fun y ↦ H (x, y)) = (Set.Ico x (φ x)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; simp only [H, Set.indicator_apply, Set.mem_Ico]
        exact if_congr ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) id, Or.inr⟩ rfl rfl
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ico x (φ x) = Set.Ico x (φ x) :=
        Set.inter_eq_right.mpr fun y hy ↦ ⟨hx.1.trans hy.1, hy.2.le.trans (hφ_mem x).2⟩
      rw [hset, setIntegral_indicator measurableSet_Ico, hinter,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hlt.le,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  rw [hW_eq, ← MeasureTheory.integral_prod H hH_int, MeasureTheory.integral_prod_symm H hH_int]
  have hD_mono : Monotone D := fun r s hrs ↦
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (lt_of_lt_of_le h1 hrs) h2
      · exact hd i
      · exact le_rfl
  have hD_zero : D 0 = 0 := by simp [D]
  have hD_last : D (Fin.last K) = 1 := by
    simp only [D, Fin.val_last]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]).trans hsum
  have hinner : ∀ (j : Fin K), ∀ y ∈ Set.Ioo (D j.castSucc) (D j.succ),
      ∫ x in Set.Icc (0 : ℝ) 1, H (x, y) = |θ j - y| := by
    intro j y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hD_zero ▸ (hD_mono (Fin.zero_le j.castSucc)).trans hy.1.le,
       hD_last ▸ hy.2.le.trans (hD_mono (Fin.le_last j.succ))⟩
    have hlt_imp : ∀ x < θ j, φ x < y := fun x hx ↦ by
      refine lt_of_le_of_lt ?_ hy.1
      dsimp only [φ, D]; rw [stepCdf_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2
      · rw [mul_one]
      · exfalso
        have hji : (j : ℕ) ≤ (i : ℕ) := not_lt.mp h2
        have hθji : θ j ≤ θ i := hθ_mono hji
        linarith
      · rw [mul_zero]; exact hd i
      · rw [mul_zero]
    have hge_imp : ∀ x ≥ θ j, y < φ x := fun x hx ↦ by
      refine lt_of_lt_of_le hy.2 ?_
      dsimp only [φ, D]; rw [stepCdf_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h1 h2
      · rw [mul_one]
      · exfalso
        have hij : (i : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp h1
        exact h2 ((hθ_mono hij).trans hx)
      · exact mul_nonneg (hd i) zero_le_one
      · rw [mul_zero]
    rcases lt_or_ge y (θ j) with hyθ | hθy
    · have hset : (fun x ↦ H (x, y)) = (Set.Ioo y (θ j)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp only [H, Set.indicator_apply, Set.mem_Ioo]
        refine if_congr ⟨?_, fun h ↦ Or.inl ⟨(hlt_imp x h.2).le, h.1⟩⟩ rfl rfl
        rintro (h1 | h1)
        · exact ⟨h1.2, by by_contra hge; linarith [hge_imp x (not_lt.mp hge)]⟩
        · linarith [hlt_imp x (lt_of_le_of_lt h1.1 hyθ)]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ioo y (θ j) = Set.Ioo y (θ j) :=
        Set.inter_eq_right.mpr fun x hx ↦ ⟨hy01.1.trans hx.1.le, hx.2.le.trans (hθ_mem j).2⟩
      rw [hset, setIntegral_indicator measurableSet_Ioo, hinter,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hyθ.le,
        abs_of_nonneg (sub_nonneg.mpr hyθ.le)]
    · have hset : (fun x ↦ H (x, y)) = (Set.Icc (θ j) y).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; simp only [H, Set.indicator_apply, Set.mem_Icc]
        refine if_congr ⟨?_, fun h ↦ Or.inr ⟨h.2, hge_imp x h.1⟩⟩ rfl rfl
        rintro (h1 | h1)
        · exfalso
          by_cases hxθ : x < θ j
          · linarith
          · linarith [hge_imp x (not_lt.mp hxθ)]
        · exact ⟨by by_contra hlt; linarith [hlt_imp x (not_le.mp hlt)], h1.1⟩
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (θ j) y = Set.Icc (θ j) y :=
        Set.inter_eq_right.mpr fun x hx ↦ ⟨(hθ_mem j).1.trans hx.1, hx.2.trans hy01.2⟩
      rw [hset, setIntegral_indicator measurableSet_Icc, hinter,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hθy,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθy)]
  let G : ℝ → ℝ := fun y ↦ ∫ x in Set.Icc (0 : ℝ) 1, H (x, y)
  have hG_int : IntegrableOn G (Set.Icc (0 : ℝ) 1) := hH_int.integral_prod_right
  have hsplit : ∀ m : ℕ, (hm : m ≤ K) →
      ∫ y in Set.Icc (0 : ℝ) (D ⟨m, Nat.lt_succ_of_le hm⟩), G y =
        ∑ j : Fin m, ∫ y in D ⟨j, by omega⟩..D ⟨j + 1, by omega⟩, |θ ⟨j, by omega⟩ - y| := by
    intro m
    induction m with
    | zero =>
      intro _
      change ∫ y in Set.Icc (0 : ℝ) (D 0), G y = _
      rw [hD_zero, Set.Icc_self]
      simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hsum_eq :
          (∑ i : Fin m, ∫ y in D ⟨(i.castSucc : ℕ), by omega⟩..D ⟨(i.castSucc : ℕ) + 1, by omega⟩,
            |θ ⟨(i.castSucc : ℕ), by omega⟩ - y|) =
          ∫ y in Set.Icc (0 : ℝ) (D ⟨m, by omega⟩), G y := (ih (Nat.le_of_succ_le hm)).symm
      rw [hsum_eq]
      have hD_le₁ : (0 : ℝ) ≤ D ⟨m, by omega⟩ := hD_zero ▸ hD_mono (Fin.zero_le _)
      have hD_le₂ : D ⟨m, by omega⟩ ≤ D ⟨m + 1, by omega⟩ :=
        hD_mono (show (⟨m, by omega⟩ : Fin (K + 1)) ≤ ⟨m + 1, by omega⟩ from Nat.le_succ m)
      have hD_le₃ : D ⟨m + 1, by omega⟩ ≤ 1 := hD_last ▸ hD_mono (Fin.le_last _)
      have hG_sub : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → IntegrableOn G (Set.Ioc u v) := fun u v hu hv ↦
        hG_int.mono_set (fun y hy ↦ ⟨hu.trans hy.1.le, hy.2.trans hv⟩)
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hD_le₁.trans hD_le₂),
        ← intervalIntegral.integral_of_le hD_le₁,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hD_le₁).mpr (hG_sub _ _ le_rfl
            (hD_le₂.trans hD_le₃)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hD_le₂).mpr (hG_sub _ _ hD_le₁ hD_le₃))]
      congr 1
      simp only [Fin.val_last]
      rw [intervalIntegral.integral_of_le hD_le₂, intervalIntegral.integral_of_le hD_le₂,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      exact hinner ⟨m, hm⟩ y hy
  have hK_eq := hsplit K le_rfl
  change ∫ y in Set.Icc (0 : ℝ) 1, G y = _
  rw [← hD_last]
  exact hK_eq

private lemma sq_sum_le_card_mul_sum_sq_fin {K : ℕ} (f : Fin K → ℝ) :
    (∑ j : Fin K, f j) ^ 2 ≤ (K : ℝ) * ∑ j : Fin K, f j ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin K, ∑ j : Fin K, (f i - f j) ^ 2 =
      2 * (K : ℝ) * (∑ i : Fin K, f i ^ 2) - 2 * (∑ i : Fin K, f i) ^ 2 := by
    have h1 : ∀ i : Fin K, ∑ j : Fin K, (f i - f j) ^ 2 =
        (K : ℝ) * f i ^ 2 - (2 * ∑ j : Fin K, f j) * f i + ∑ j : Fin K, f j ^ 2 := fun i ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- General step-CDF lower bound against the uniform CDF on `[0, 1]`: for any `1 ≤ K`, nodes
`θ : Fin K → ℝ`, and nonnegative weights `d : Fin K → ℝ` summing to `1`,
`1 / (4 * K) ≤ d_W(Υ, stepCdf θ d)`. -/
theorem one_div_four_mul_le_wassersteinDist_uniform_stepCdf {K : ℕ} (hK : 1 ≤ K)
    (θ d : Fin K → ℝ) (hd : ∀ j, 0 ≤ d j) (hsum : ∑ j, d j = 1) :
    1 / (4 * (K : ℝ)) ≤ wassersteinDist uniformUnitCdf (stepCdf θ d) := by
  let θ' : Fin K → ℝ := fun j ↦ min 1 (max 0 (θ j))
  have hθ'_mem : ∀ j, θ' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨le_min zero_le_one (le_max_left 0 (θ j)), min_le_left 1 _⟩
  have hclamp_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, stepCdf θ' d x = stepCdf θ d x := by
    intro x hx
    rw [stepCdf_apply, stepCdf_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : θ' j ≤ x ↔ θ j ≤ x := by
      simp only [θ', min_le_iff, max_le_iff]
      constructor
      · rintro (h1 | ⟨_, h2⟩)
        · linarith [hx.2]
        · exact h2
      · intro h
        exact Or.inr ⟨hx.1.le, h⟩
    simp [hiff]
  have hclamp_le : wassersteinDist uniformUnitCdf (stepCdf θ' d) ≤
      wassersteinDist uniformUnitCdf (stepCdf θ d) := by
    have hsupp' := (constantOffIcc_def (stepCdf θ' d) 0 1).mp
      (constantOffIcc_stepCdf_of_bounds hsum hθ'_mem)
    have hunif := (constantOffIcc_def uniformUnitCdf 0 1).mp constantOffIcc_uniformUnitCdf
    have ha : ∃ a b : ℝ, a ≤ 0 ∧ 1 ≤ b ∧ ∀ j, θ j ∈ Set.Icc a b := by
      let a := min 0 (Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ θ)
      let b := max 1 (Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ θ)
      exact ⟨a, b, min_le_left _ _, le_max_left _ _, fun j ↦
        ⟨(min_le_right _ _).trans (Finset.inf'_le θ (Finset.mem_univ j)),
         (Finset.le_sup' θ (Finset.mem_univ j)).trans (le_max_right _ _)⟩⟩
    rcases ha with ⟨a, b, ha0, hb1, hθab⟩
    have hint : Integrable (fun x : ℝ ↦ |uniformUnitCdf x - stepCdf θ d x|) :=
      integrable_abs_sub_of_constantOffIcc isCdf_uniformUnitCdf (isCdf_stepCdf θ hd hsum)
        (constantOffIcc_mono constantOffIcc_uniformUnitCdf ha0 hb1)
        (constantOffIcc_stepCdf_of_bounds hsum hθab)
    rw [wassersteinDist_def, wassersteinDist_def]
    have hL : ∫ x : ℝ, |uniformUnitCdf x - stepCdf θ' d x| =
        ∫ x in Set.Ioo (0 : ℝ) 1, |uniformUnitCdf x - stepCdf θ' d x| := by
      have hind : (fun x : ℝ ↦ |uniformUnitCdf x - stepCdf θ' d x|) =
          (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ |uniformUnitCdf x - stepCdf θ' d x|) := by
        ext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          rcases not_and_or.mp hx with hlt | hgt
          · rw [hunif.1 x (lt_of_not_ge hlt), hsupp'.1 x (lt_of_not_ge hlt), sub_self, abs_zero]
          · rw [hunif.2 x (le_of_not_ge hgt), hsupp'.2 x (le_of_not_ge hgt), sub_self, abs_zero]
      nth_rw 1 [hind]
      rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact (MeasureTheory.setIntegral_congr_set
        (f := fun x : ℝ ↦ |uniformUnitCdf x - stepCdf θ' d x|)
        (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))).symm
    rw [hL, setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hclamp_eq x hx]]
    exact setIntegral_le_integral hint (ae_of_all _ fun x ↦ abs_nonneg _)
  let σ : Equiv.Perm (Fin K) := Tuple.sort θ'
  let θs : Fin K → ℝ := θ' ∘ σ
  let ds : Fin K → ℝ := d ∘ σ
  have hθs_mono : Monotone θs := Tuple.monotone_sort θ'
  have hθs_mem : ∀ j, θs j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hθ'_mem (σ j)
  have hds : ∀ j, 0 ≤ ds j := fun j ↦ hd (σ j)
  have hds_sum : ∑ j, ds j = 1 :=
    (Fintype.sum_equiv σ ds d fun _ ↦ rfl).trans hsum
  have hstep_eq : stepCdf θ' d = stepCdf θs ds := by
    ext x; rw [stepCdf_apply, stepCdf_apply]
    exact (Fintype.sum_equiv σ (fun j ↦ ds j * if θs j ≤ x then 1 else 0)
      (fun j ↦ d j * if θ' j ≤ x then 1 else 0) fun _ ↦ rfl).symm
  let D : Fin (K + 1) → ℝ := fun r ↦ ∑ i : Fin K, if (i : ℕ) < r then ds i else 0
  have hD_step : ∀ j : Fin K, D j.succ - D j.castSucc = ds j := fun j ↦ by
    simp only [D, Fin.val_succ, Fin.val_castSucc, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hiff : (i : ℕ) < (j : ℕ) + 1 ↔ (i : ℕ) < (j : ℕ) := by omega
      simp [hiff]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hW_eq : wassersteinDist uniformUnitCdf (stepCdf θ' d) =
      ∑ j : Fin K, ∫ y in D j.castSucc..D j.succ, |θs j - y| := by
    rw [hstep_eq]
    exact wassersteinDist_uniformUnitCdf_stepCdf_eq_sum hθs_mono hθs_mem hds hds_sum
  have hsum_lb : (∑ j : Fin K, ds j ^ 2) / 4 ≤ wassersteinDist uniformUnitCdf (stepCdf θ' d) := by
    rw [hW_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : D j.castSucc ≤ D j.succ := by linarith [hD_step j, hds j]
    simpa only [hD_step j] using quarter_sq_le_intervalIntegral_abs_sub hle (θs j)
  have hcs : (1 : ℝ) ≤ (K : ℝ) * ∑ j : Fin K, ds j ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_fin ds
    simpa only [hds_sum, one_pow] using h
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h14K : 1 / (4 * (K : ℝ)) ≤ (∑ j : Fin K, ds j ^ 2) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact (h14K.trans hsum_lb).trans hclamp_le

private lemma sum_eval_eigenvalues_diagonal {n : ℕ} (lam : Fin n → ℝ)
    (hA : (Matrix.diagonal lam).IsHermitian) (φ : ℝ → ℝ) :
    ∑ i : Fin n, φ (hA.eigenvalues i) = ∑ i : Fin n, φ (lam i) := by
  have hcp : (∏ i : Fin n, (X - C (hA.eigenvalues i) : ℝ[X])) =
      ∏ i : Fin n, (X - C (lam i) : ℝ[X]) := by
    have h1 := hA.charpoly_eq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1, Matrix.charpoly_diagonal]
  have hroots_fn : ∀ f : Fin n → ℝ,
      (∏ i : Fin n, (X - C (f i) : ℝ[X])).roots = Multiset.map f Finset.univ.val := fun f ↦ by
    have hprod : (∏ i : Fin n, (X - C (f i) : ℝ[X])) =
        ((Finset.univ.val.map f).map fun a : ℝ ↦ (X - C a : ℝ[X])).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hroots : Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map lam Finset.univ.val := by
    rw [← hroots_fn hA.eigenvalues, ← hroots_fn lam, hcp]
  have hmap := congrArg (fun m : Multiset ℝ ↦ (m.map φ).sum) hroots
  simpa only [Multiset.map_map, Function.comp_apply, Finset.sum_eq_multiset_sum] using hmap

/-- SLQ Wasserstein distance lower bound: for any `t ∈ (0, 1)`, there exists a symmetric matrix `A`
of dimension `n = ⌈(4 * t)⁻¹⌉` such that for any `1 ≤ nv`, `1 ≤ k` with `nv * k < (8 * t)⁻¹` and
any starting vectors `v`, the SLQ estimate satisfies `d_W(Φ[A], ⟨[Ψ_i]_k^{gq}⟩) > t * I[A]`. -/
theorem slq_wasserstein_lower_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let n : ℕ := Nat.ceil ((4 * t)⁻¹)
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      ∀ {nv k : ℕ}, 1 ≤ nv → 1 ≤ k → ((nv * k : ℕ) : ℝ) < (8 * t)⁻¹ →
        ∀ v : Fin nv → EuclideanSpace ℝ (Fin n),
          t * spectralDiameter hA < wassersteinDist (cesm hA) (slqEstimate hA v k) := by
  intro n
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ge : (4 * t)⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  let lam : Fin n → ℝ := fun j ↦ (2 * (n : ℝ))⁻¹ + (j : ℝ) * (n : ℝ)⁻¹
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hA : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]; intro i; exact star_trivial (lam i)
  refine ⟨A, hA, fun {nv k} hnv hk hnk v ↦ ?_⟩
  have hlam_mono : Monotone lam := fun i j hij ↦ by
    simp only [lam]
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hinv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_right hij' hinv]
  have hlam_mem : ∀ j : Fin n, lam j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have hjlt : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have h0 : 0 ≤ lam j := by simp only [lam]; positivity
    have h1 : lam j ≤ 1 := by
      simp only [lam]
      have hmul : ((2 * (n : ℝ))⁻¹ + (j : ℝ) * (n : ℝ)⁻¹) * (2 * (n : ℝ)) ≤
          1 * (2 * (n : ℝ)) := by
        have hcalc : ((2 * (n : ℝ))⁻¹ + (j : ℝ) * (n : ℝ)⁻¹) * (2 * (n : ℝ)) =
            1 + 2 * (j : ℝ) := by field_simp
        rw [hcalc]; linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    exact ⟨h0, h1⟩
  have hcesm_eq : cesm hA = stepCdf lam (fun _ ↦ (n : ℝ)⁻¹) := by
    ext x
    rw [cesm_apply, stepCdf_apply, Finset.mul_sum]
    exact sum_eval_eigenvalues_diagonal lam hA (fun r ↦ (n : ℝ)⁻¹ * if r ≤ x then 1 else 0)
  have hW_cesm : wassersteinDist uniformUnitCdf (cesm hA) = 1 / (4 * (n : ℝ)) := by
    rw [hcesm_eq]
    have hd_sum : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ hn_real.ne']
    rw [wassersteinDist_uniformUnitCdf_stepCdf_eq_sum hlam_mono hlam_mem
      (fun _ ↦ by positivity) hd_sum]
    have hD_eq : ∀ r : Fin (n + 1),
        (∑ i : Fin n, if (i : ℕ) < r then (n : ℝ)⁻¹ else 0) = (r : ℝ) * (n : ℝ)⁻¹ := by
      intro r
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r).card = r := by
        have hbij : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) =
            (Finset.range r).attach.map ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2)
              (Nat.le_of_lt_succ r.isLt)⟩, fun x y h ↦ Subtype.ext (by simpa using h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists]
          exact ⟨fun hi ↦ ⟨i, Finset.mem_range.mpr hi, Fin.ext rfl⟩,
            fun ⟨m, hm, hmi⟩ ↦ by rw [← hmi]; exact Finset.mem_range.mp hm⟩
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [hcard]
    have hterm : ∀ j : Fin n,
        ∫ y in (∑ i : Fin n, if (i : ℕ) < j.castSucc then (n : ℝ)⁻¹ else 0)..
          (∑ i : Fin n, if (i : ℕ) < j.succ then (n : ℝ)⁻¹ else 0), |lam j - y| =
          1 / (4 * (n : ℝ) ^ 2) := by
      intro j
      rw [hD_eq j.castSucc, hD_eq j.succ]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (j : ℝ) * (n : ℝ)⁻¹ ≤ lam j := by
        simp only [lam]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      have h2 : lam j ≤ ((j : ℝ) + 1) * (n : ℝ)⁻¹ := by
        simp only [lam]
        have hinv : (2 * (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_real (by linarith)
        linarith
      rw [intervalIntegral_abs_sub_eq_of_mem_Icc h1 h2]
      simp only [lam]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  have hW_cesm_le : wassersteinDist uniformUnitCdf (cesm hA) ≤ t := by
    rw [hW_cesm, one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 : 1 ≤ 4 * t * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_ge (by positivity : (0 : ℝ) ≤ 4 * t)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    linarith
  let e : Fin nv × Fin k ≃ Fin (nv * k) := finProdFinEquiv
  let Θ : Fin (nv * k) → ℝ := fun r ↦
    ritzValues (isHermitian_lanczosMatrix hA (v (e.symm r).1) k) (e.symm r).2
  let D_w : Fin (nv * k) → ℝ := fun r ↦
    (nv : ℝ)⁻¹ * ritzWeights (isHermitian_lanczosMatrix hA (v (e.symm r).1) k) (e.symm r).2
  have hDw_nonneg : ∀ r, 0 ≤ D_w r := fun r ↦
    mul_nonneg (by positivity) (ritzWeights_nonneg _ _)
  have hDw_sum : ∑ r : Fin (nv * k), D_w r = 1 := by
    rw [← Fintype.sum_equiv e (fun p ↦ (nv : ℝ)⁻¹ *
      ritzWeights (isHermitian_lanczosMatrix hA (v p.1) k) p.2) D_w
      (fun p ↦ by simp only [D_w, Equiv.symm_apply_apply]),
      Fintype.sum_prod_type]
    have hinner : ∀ i : Fin nv, ∑ j : Fin k, (nv : ℝ)⁻¹ *
        ritzWeights (isHermitian_lanczosMatrix hA (v i) k) j = (nv : ℝ)⁻¹ := fun i ↦ by
      rw [← Finset.mul_sum, sum_ritzWeights hk, mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hnv))]
  have hslq_eq : slqEstimate hA v k = stepCdf Θ D_w := by
    ext x
    rw [slqEstimate_apply, sampleAvg_def, stepCdf_apply,
      ← Fintype.sum_equiv e (fun p ↦ ((nv : ℝ)⁻¹ *
        ritzWeights (isHermitian_lanczosMatrix hA (v p.1) k) p.2) *
        if ritzValues (isHermitian_lanczosMatrix hA (v p.1) k) p.2 ≤ x then 1 else 0)
        (fun r ↦ D_w r * if Θ r ≤ x then 1 else 0)
        (fun p ↦ by simp only [Θ, D_w, Equiv.symm_apply_apply]),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← stepCdf_ritzValues_ritzWeights, stepCdf_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hK_ge : 1 ≤ nv * k := Nat.mul_pos hnv hk
  have hW_slq_lb : 2 * t < wassersteinDist uniformUnitCdf (slqEstimate hA v k) := by
    rw [hslq_eq]
    have h1 := one_div_four_mul_le_wassersteinDist_uniform_stepCdf hK_ge Θ D_w hDw_nonneg hDw_sum
    refine lt_of_lt_of_le ?_ h1
    have hnk_pos : (0 : ℝ) < ((nv * k : ℕ) : ℝ) := Nat.cast_pos.mpr hK_ge
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hnk (by positivity : (0 : ℝ) < 8 * t)
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    linarith
  have hbounds : ∃ a b : ℝ, a ≤ 0 ∧ 1 ≤ b ∧ ∀ r, Θ r ∈ Set.Icc a b := by
    let a := min 0 (Finset.univ.inf' ⟨⟨0, hK_ge⟩, Finset.mem_univ _⟩ Θ)
    let b := max 1 (Finset.univ.sup' ⟨⟨0, hK_ge⟩, Finset.mem_univ _⟩ Θ)
    exact ⟨a, b, min_le_left _ _, le_max_left _ _, fun r ↦
      ⟨(min_le_right _ _).trans (Finset.inf'_le Θ (Finset.mem_univ r)),
       (Finset.le_sup' Θ (Finset.mem_univ r)).trans (le_max_right _ _)⟩⟩
  rcases hbounds with ⟨a, b, ha0, hb1, hΘab⟩
  have hsum_inv_n : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_real.ne']
  have htri := wassersteinDist_triangle_of_constantOffIcc isCdf_uniformUnitCdf
    (isCdf_cesm hA hn_pos) (isCdf_slqEstimate hnv hk hA v)
    (constantOffIcc_mono constantOffIcc_uniformUnitCdf ha0 hb1)
    (constantOffIcc_mono (hcesm_eq ▸ constantOffIcc_stepCdf_of_bounds hsum_inv_n hlam_mem) ha0 hb1)
    (hslq_eq ▸ constantOffIcc_stepCdf_of_bounds hDw_sum hΘab)
  have hdiam : spectralDiameter hA ≤ 1 := by
    rw [spectralDiameter_eq_sub hA hn_pos]
    have heig_mem : ∀ i : Fin n, hA.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hroot : Polynomial.IsRoot (A.charpoly) (hA.eigenvalues i) := by
        have h1 := hA.charpoly_eq
        simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
        rw [h1, Polynomial.IsRoot.def, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hroot
      rcases hroot with ⟨j, _, hj⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      exact hj ▸ hlam_mem j
    have hmax : maxEig hA ≤ 1 := (maxEig_le_iff hA hn_pos).mpr fun i ↦ (heig_mem i).2
    have hmin : 0 ≤ minEig hA := (le_minEig_iff hA hn_pos).mpr fun i ↦ (heig_mem i).1
    linarith
  have htI : t * spectralDiameter hA ≤ t := mul_le_of_le_one_right ht0.le hdiam
  linarith

end WassersteinLowerBound

/-! ### 3. A Priori SLQ Guarantee and Added-Point Bounds -/

section AprioriAndAddedPoints

/-- A priori $1$-Wasserstein convergence guarantee for stochastic Lanczos quadrature:
for $0 < \eta < 1$, $t > 0$, $n > 0$,
$n_{\mathrm{v}} > 4 (n + 2)^{-1} t^{-2} \ln(2 n \eta^{-1})$, and $k > 12 t^{-1} + \frac{1}{2}$,
the SLQ estimate satisfies
$\mathbb{P}[d_{\mathrm{W}}(\Phi[\mathbf{A}], \langle [\Psi_i]_k^{\mathrm{gq}} \rangle) >
t I[\mathbf{A}]] < \eta$. -/
theorem slq_wasserstein_apriori {n nv k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n)
    {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ht : 0 < t)
    (hnv_bd : 4 * ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) < (nv : ℝ))
    (hk_bd : 12 * t⁻¹ + 1 / 2 < (k : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P) :
    P.real {ω | t * spectralDiameter hA <
      wassersteinDist (cesm hA)
        (slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k)} < η := by
  have _ : IsProbabilityMeasure P := hv_indep.isProbabilityMeasure
  have hk : 1 ≤ k := by
    have htinv : (0 : ℝ) < 12 * t⁻¹ := by positivity
    have hk_half : (1 / 2 : ℝ) < (k : ℝ) := lt_trans (by linarith) hk_bd
    have h1 : (0 : ℝ) < (k : ℝ) := lt_trans (by norm_num) hk_half
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h1)
  have hnv : 0 < nv := by
    have hlog : 0 < Real.log (2 * (n : ℝ) * η⁻¹) := by
      apply Real.log_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hηinv : (1 : ℝ) < η⁻¹ := (one_lt_inv₀ hη0).mpr hη1
      nlinarith
    have hpos : 0 < 4 * ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) := by
      positivity
    exact Nat.cast_pos.mp (hpos.trans hnv_bd)
  rcases eq_or_lt_of_le (spectralDiameter_nonneg hA) with hdiam0 | hdiam_pos
  · have hmin_max : minEig hA = maxEig hA := by
      rw [spectralDiameter_eq_sub hA hn] at hdiam0
      linarith
    let lam0 : ℝ := maxEig hA
    have hcesm_supp : ConstantOffIcc (cesm hA) lam0 lam0 :=
      constantOffIcc_cesm_of_bounds hA hn hmin_max.ge le_rfl
    have hW0 : ∀ ω, wassersteinDist (cesm hA)
        (slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k) = 0 := by
      intro ω
      have hslq_supp : ConstantOffIcc
          (slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k) lam0 lam0 := by
        rw [slqEstimate_def]
        refine constantOffIcc_sampleAvg hnv fun i ↦ ?_
        have hvi : ‖(v i ω : EuclideanSpace ℝ (Fin n))‖ = 1 :=
          mem_sphere_zero_iff_norm.mp (v i ω).2
        have hΨi_supp := constantOffIcc_weightedCesm_of_bounds hA hvi hmin_max.ge le_rfl
        exact constantOffIcc_of_isGaussQuadRuleWith (isCdf_weightedCesm hA hvi) hΨi_supp
          (isGaussQuadRuleWith_lanczos hk hA hvi)
      have heq_cdf : cesm hA = slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k := by
        ext x
        rcases lt_or_ge x lam0 with hx | hx
        · rw [((constantOffIcc_def _ lam0 lam0).mp hcesm_supp).1 x hx,
            ((constantOffIcc_def _ lam0 lam0).mp hslq_supp).1 x hx]
        · rw [((constantOffIcc_def _ lam0 lam0).mp hcesm_supp).2 x hx,
            ((constantOffIcc_def _ lam0 lam0).mp hslq_supp).2 x hx]
      rw [← heq_cdf, wassersteinDist_self]
    have hempty : {ω | t * spectralDiameter hA <
        wassersteinDist (cesm hA)
          (slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k)} = ∅ := by
      ext ω
      simp [← hdiam0, hW0 ω]
    rw [hempty, measureReal_empty]
    exact hη0
  · have hmin_lt : minEig hA < maxEig hA := by
      rw [spectralDiameter_eq_sub hA hn] at hdiam_pos
      linarith
    have hk_step : 12 * spectralDiameter hA * ((2 * k - 1 : ℕ) : ℝ)⁻¹ <
        t / 2 * spectralDiameter hA := by
      have hk_real : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * k := by omega
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [hk_real]
      have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
        linarith
      have hgt : 24 * t⁻¹ < 2 * (k : ℝ) - 1 := by linarith
      have hdiv : 12 / (2 * (k : ℝ) - 1) < t / 2 := by
        rw [div_lt_div_iff₀ h2k1_pos (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_lt_mul_of_pos_right hgt ht
        rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one] at hmul
        linarith
      calc 12 * spectralDiameter hA * (2 * (k : ℝ) - 1)⁻¹
        _ = (12 / (2 * (k : ℝ) - 1)) * spectralDiameter hA := by ring
        _ < (t / 2) * spectralDiameter hA := mul_lt_mul_of_pos_right hdiv hdiam_pos
    have hsubset : {ω | t * spectralDiameter hA <
        wassersteinDist (cesm hA)
          (slqEstimate hA (fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))) k)} ⊆
        {ω | t / 2 < ksDist (cesm hA)
          (fun x ↦ sampleAvg fun i ↦
            weightedCesm hA (v i ω : EuclideanSpace ℝ (Fin n)) x)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      let u : Fin nv → EuclideanSpace ℝ (Fin n) := fun i ↦ (v i ω : EuclideanSpace ℝ (Fin n))
      have hu : ∀ i, ‖u i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (v i ω).2
      let avgΨ : ℝ → ℝ := fun x ↦ sampleAvg fun i ↦ weightedCesm hA (u i) x
      have hΨ_cdf : ∀ i, IsCdf (weightedCesm hA (u i)) := fun i ↦ isCdf_weightedCesm hA (hu i)
      have hΨ_supp : ∀ i, ConstantOffIcc (weightedCesm hA (u i)) (minEig hA) (maxEig hA) :=
        fun i ↦ constantOffIcc_weightedCesm hA (hu i)
      have havg_cdf : IsCdf avgΨ := isCdf_sampleAvg hnv hΨ_cdf
      have havg_supp : ConstantOffIcc avgΨ (minEig hA) (maxEig hA) :=
        constantOffIcc_sampleAvg hnv hΨ_supp
      have hΦ_supp : ConstantOffIcc (cesm hA) (minEig hA) (maxEig hA) :=
        constantOffIcc_cesm hA hn
      have hslq_supp : ConstantOffIcc (slqEstimate hA u k) (minEig hA) (maxEig hA) := by
        rw [slqEstimate_def]
        exact constantOffIcc_sampleAvg hnv fun i ↦
          constantOffIcc_of_isGaussQuadRuleWith (hΨ_cdf i) (hΨ_supp i)
            (isGaussQuadRuleWith_lanczos hk hA (hu i))
      have htri := wassersteinDist_triangle_of_constantOffIcc
        (isCdf_cesm hA hn) havg_cdf (isCdf_slqEstimate hnv hk hA u)
        hΦ_supp havg_supp hslq_supp
      have hW_gq : ∀ i, wassersteinDist (weightedCesm hA (u i))
          (weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (eHat k)) <
          t / 2 * spectralDiameter hA := by
        intro i
        have hgqw := isGaussQuadRuleWith_lanczos hk hA (hu i)
        obtain ⟨_, _, _, _, hmom⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp hgqw
        have hGi_cdf := isCdf_weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (norm_eHat hk)
        have hGi_supp := constantOffIcc_of_isGaussQuadRuleWith (hΨ_cdf i) (hΨ_supp i) hgqw
        have hlt := wassersteinDist_lt_of_momentsEqualUpTo (hΨ_cdf i) hGi_cdf hmin_lt
          (hΨ_supp i) hGi_supp (by omega : 1 ≤ 2 * k - 1) hmom
        rw [← spectralDiameter_eq_sub hA hn] at hlt
        exact hlt.trans hk_step
      have hW_avg_gq : wassersteinDist avgΨ (slqEstimate hA u k) <
          t / 2 * spectralDiameter hA := by
        have hGi_cdf : ∀ i, IsCdf (weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (eHat k)) :=
          fun i ↦ isCdf_weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (norm_eHat hk)
        have hGi_supp : ∀ i, ConstantOffIcc
            (weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (eHat k))
            (minEig hA) (maxEig hA) := fun i ↦
          constantOffIcc_of_isGaussQuadRuleWith (hΨ_cdf i) (hΨ_supp i)
            (isGaussQuadRuleWith_lanczos hk hA (hu i))
        have hle := wassersteinDist_sampleAvg_le
          (fun i ↦ integrable_abs_sub_of_constantOffIcc (hΨ_cdf i) (hGi_cdf i)
            (hΨ_supp i) (hGi_supp i))
          (integrable_abs_sub_of_constantOffIcc havg_cdf (isCdf_sampleAvg hnv hGi_cdf)
            havg_supp (constantOffIcc_sampleAvg hnv hGi_supp))
        rw [slqEstimate_def]
        refine hle.trans_lt ?_
        rw [sampleAvg_def]
        have hsum_lt : ∑ i : Fin nv, wassersteinDist (weightedCesm hA (u i))
            (weightedCesm (isHermitian_lanczosMatrix hA (u i) k) (eHat k)) <
            ∑ _i : Fin nv, (t / 2 * spectralDiameter hA) :=
          Finset.sum_lt_sum (fun i _ ↦ (hW_gq i).le)
            ⟨⟨0, hnv⟩, Finset.mem_univ _, hW_gq ⟨0, hnv⟩⟩
        have hmul_lt := mul_lt_mul_of_pos_left hsum_lt
          (inv_pos.mpr (Nat.cast_pos.mpr hnv))
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hnv.ne')] at hmul_lt
        exact hmul_lt
      have hW_ks := wassersteinDist_le_mul_ksDist (isCdf_cesm hA hn) havg_cdf
        hmin_lt.le hΦ_supp havg_supp
      rw [← spectralDiameter_eq_sub hA hn] at hW_ks
      have hks_mul : t / 2 * spectralDiameter hA < spectralDiameter hA * ksDist (cesm hA) avgΨ := by
        linarith
      rw [mul_comm (spectralDiameter hA)] at hks_mul
      exact lt_of_mul_lt_mul_right hks_mul hdiam_pos.le
    refine (measureReal_mono hsubset (measure_ne_top _ _)).trans_lt ?_
    have hsample' : ((n : ℝ) + 2)⁻¹ * (t / 2)⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) < (nv : ℝ) := by
      have heq : ((n : ℝ) + 2)⁻¹ * (t / 2)⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) =
          4 * ((n : ℝ) + 2)⁻¹ * t⁻¹ ^ 2 * Real.log (2 * (n : ℝ) * η⁻¹) := by
        ring
      rwa [heq]
    exact cesm_sampleAvg_weightedCesm_ksDist_prob_lt hA hn hnv hv_indep hv_law
      (half_pos ht) hη0 hsample'

/-- Added-point interlacing and concentration bounds: for `0 < n`, `0 < nv`, `1 ≤ k`, scalar shift
`y` and weight parameter `z`, the $(1 + z^2)$-rescaled normalized augmented sample average is
sandwiched deterministically between the $(1 + z^2)$-rescaled lower and upper $k$-point Gaussian
quadrature envelopes, and with failure probability at most $2 \exp(-n_{\mathrm{v}} (n + 2) t^2)$
these shifted envelopes sandwich `cesm hA x`. -/
theorem added_points_interlace_and_full_bound {n nv k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n) (hnv : 0 < nv) (hk : 1 ≤ k)
    (y z x : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin nv → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    {t : ℝ} (ht : 0 ≤ t) :
    let hAb := isHermitian_augmentedMatrix hA y
    let vNorm : Fin nv → Ω → EuclideanSpace ℝ (Fin (n + 1)) := fun i ω ↦
      (Real.sqrt (1 + z ^ 2))⁻¹ • augmentedVec (v i ω : EuclideanSpace ℝ (Fin n)) z
    let θ_ : Fin nv → Ω → Fin k → ℝ := fun i ω ↦
      ritzValues (isHermitian_lanczosMatrix hAb (vNorm i ω) k)
    let d_ : Fin nv → Ω → Fin k → ℝ := fun i ω ↦
      ritzWeights (isHermitian_lanczosMatrix hAb (vNorm i ω) k)
    (∀ ω,
      (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadLowerRules (θ_ i ω) (d_ i ω) x) ≤
        (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm hAb (vNorm i ω) x) ∧
      (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm hAb (vNorm i ω) x) ≤
        (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadUpperRules hk (θ_ i ω) (d_ i ω) x)) ∧
    P.real {ω | ¬ (
      (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadLowerRules (θ_ i ω) (d_ i ω) x) -
          z ^ 2 * (if y ≤ x then 1 else 0) - t ≤ cesm hA x ∧
        cesm hA x ≤
          (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadUpperRules hk (θ_ i ω) (d_ i ω) x) -
            z ^ 2 * (if y ≤ x then 1 else 0) + t)} ≤
      2 * Real.exp (-(nv : ℝ) * ((n : ℝ) + 2) * t ^ 2) := by
  intro hAb vNorm θ_ d_
  have _ : IsProbabilityMeasure P := hv_indep.isProbabilityMeasure
  have hz2_pos : 0 < 1 + z ^ 2 := by positivity
  have hdet : ∀ ω,
      (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadLowerRules (θ_ i ω) (d_ i ω) x) ≤
        (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm hAb (vNorm i ω) x) ∧
      (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm hAb (vNorm i ω) x) ≤
        (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadUpperRules hk (θ_ i ω) (d_ i ω) x) := by
    intro ω
    have hpt : ∀ i : Fin nv,
        gaussQuadLowerRules (θ_ i ω) (d_ i ω) x ≤ weightedCesm hAb (vNorm i ω) x ∧
        weightedCesm hAb (vNorm i ω) x ≤ gaussQuadUpperRules hk (θ_ i ω) (d_ i ω) x := by
      intro i
      have hvi : ‖(v i ω : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp (v i ω).2
      have hvn : ‖vNorm i ω‖ = 1 := norm_inv_sqrt_smul_augmentedVec hvi z
      have hcdf := isCdf_weightedCesm hAb hvn
      have hsupp := constantOffIcc_weightedCesm hAb hvn
      have hgqw := isGaussQuadRuleWith_lanczos hk hAb hvn
      rcases le_or_gt (minEig hAb) x with hmin | hmin
      · rcases le_or_gt x (maxEig hAb) with hmax | hmax
        · exact gaussQuad_interlace hcdf hsupp hgqw x ⟨hmin, hmax⟩
        · obtain ⟨_, hθ_mono, hd_nn, hν_eq, _⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp hgqw
          have hν_supp := constantOffIcc_of_isGaussQuadRuleWith hcdf hsupp hgqw
          have hΨ1 := ((constantOffIcc_def _ _ _).mp hsupp).2 x hmax.le
          have hν1 := ((constantOffIcc_def _ _ _).mp hν_supp).2 x hmax.le
          have hlow := gaussQuadLowerRules_le_stepCdf hθ_mono hd_nn x
          have hupp := stepCdf_le_gaussQuadUpperRules hk hθ_mono hd_nn x
          rw [← hν_eq x, hν1] at hlow hupp
          rw [hΨ1]
          exact ⟨hlow, hupp⟩
      · obtain ⟨_, hθ_mono, hd_nn, hν_eq, _⟩ := (isGaussQuadRuleWith_def _ _ _ _ _).mp hgqw
        have hν_supp := constantOffIcc_of_isGaussQuadRuleWith hcdf hsupp hgqw
        have hΨ0 := ((constantOffIcc_def _ _ _).mp hsupp).1 x hmin
        have hν0 := ((constantOffIcc_def _ _ _).mp hν_supp).1 x hmin
        have hlow := gaussQuadLowerRules_le_stepCdf hθ_mono hd_nn x
        have hupp := stepCdf_le_gaussQuadUpperRules hk hθ_mono hd_nn x
        rw [← hν_eq x, hν0] at hlow hupp
        rw [hΨ0]
        exact ⟨hlow, hupp⟩
    exact ⟨mul_le_mul_of_nonneg_left (sampleAvg_le_sampleAvg fun i ↦ (hpt i).1) hz2_pos.le,
      mul_le_mul_of_nonneg_left (sampleAvg_le_sampleAvg fun i ↦ (hpt i).2) hz2_pos.le⟩
  refine ⟨hdet, ?_⟩
  have hsub : {ω | ¬ (
      (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadLowerRules (θ_ i ω) (d_ i ω) x) -
          z ^ 2 * (if y ≤ x then 1 else 0) - t ≤ cesm hA x ∧
        cesm hA x ≤
          (1 + z ^ 2) * sampleAvg (fun i ↦ gaussQuadUpperRules hk (θ_ i ω) (d_ i ω) x) -
            z ^ 2 * (if y ≤ x then 1 else 0) + t)} ⊆
      {ω | t < |(cesm hA x + z ^ 2 * if y ≤ x then 1 else 0) -
        (1 + z ^ 2) * sampleAvg (fun i ↦ weightedCesm hAb (vNorm i ω) x)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hle
    rw [not_lt, abs_sub_le_iff] at hle
    apply hω
    obtain ⟨h1, h2⟩ := hdet ω
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact augmented_weightedCesm_normalized_concentration hA hn hnv hv_indep hv_law y z x ht

end AprioriAndAddedPoints

end Papers.arxiv_2105_06595
