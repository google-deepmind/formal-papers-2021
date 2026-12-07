module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.NatureReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Performance Rates for Small and Large Sale Probabilities

This module formalizes Section 5.2 and Appendix E (`lem:qzerbounds`, `lem:qonebounds`,
`apx:qzerbounds`) of Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a
Single Point* (`arXiv:2103.05611v2`), using standard Lean axioms only.

## Main results

* `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_le_one`,
  `Papers.arxiv_2103_05611.maximinRatio_alphaRegularDistSet_mono_alpha`: global upper bound `1`
  and monotonicity of the maximin competitive ratio in `α`.
* `Papers.arxiv_2103_05611.maximinRatio_alphaRegular_zero_lower_small_q`,
  `Papers.arxiv_2103_05611.maximinRatio_regular_upper_small_q`,
  `Papers.arxiv_2103_05611.regular_small_q_bounds_uniform`,
  `Papers.arxiv_2103_05611.maximinRatio_alphaRegular_upper_small_q`,
  `Papers.arxiv_2103_05611.alphaRegular_small_q_bounds_uniform`: uniform `Θ_α(1 / log(q⁻¹))`
  rate for all `α ∈ [0, 1)` (`q ∈ (0, 2/5)`), and uniform `Ω(1 / log(q⁻¹))` lower bound across
  all `α ∈ [0, 1]`.
* `Papers.arxiv_2103_05611.maximinRatio_mhr_lower_small_q`,
  `Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log`: lower bound
  `≥ (1 / 2) / log(1 + log(q⁻¹))` for `α = 1` (`q ∈ (0, exp(-1))`), refuting a uniform
  `O(1 / log(q⁻¹))` upper bound when `α = 1`.
* `Papers.arxiv_2103_05611.maximinRatio_small_q_bounds`: literal `lem:qzerbounds` statement.
* `Papers.arxiv_2103_05611.maximinRatio_regular_lower_large_q`,
  `Papers.arxiv_2103_05611.maximinRatio_mhr_upper_large_q`,
  `Papers.arxiv_2103_05611.maximinRatio_large_q_bounds_uniform`,
  `Papers.arxiv_2103_05611.maximinRatio_large_q_bounds`: uniform `Θ(1 / log(1 / (1 - q)))`
  bounds for all `α ∈ [0, 1]` and `q ∈ (1/2, 1)` (`lem:qonebounds`).

## Formalization notes

* In Section 5.2 (`Main_MS_paper_R1.tex:2007-2017`) and Appendix E (`Main_MS_paper_R1.tex:3755`),
  the prose asserts uniform `Θ(1 / log(q⁻¹))` scaling for both regular and MHR distributions,
  while Step 2 of the proof analyzes only `α = 0`. Here we prove uniform `Θ_α(1 / log(q⁻¹))`
  bounds for all `α ∈ [0, 1)` (`alphaRegular_small_q_bounds_uniform`), whereas for `α = 1` (MHR)
  we prove `≥ (1 / 2) / log(1 + log(q⁻¹))` and refute any uniform `O(1 / log(q⁻¹))` upper bound
  (`not_exists_mhr_small_q_upper_inv_log`).
* In `apx:qzerbounds` (`lem:qonebounds`, Step 1, `Main_MS_paper_R1.tex:4099-4102`), `v1` had a
  `9 / 4` typo (yielding `(9 / 6) / log((1 - q)⁻¹)`); `v2` fixes this to `9 / 16` and `9 / 32`
  on `[3/4, 1)`, and here we also prove the uniform `(1/4) * log 2` constant on `(1/2, 1)`.
* In `apx:qzerbounds` (`lem:qonebounds`, Step 2, `Main_MS_paper_R1.tex:4112`), the upper-bound
  mixture uses `α = 0` laws (`F_0`), which lower-bound `F_α` for `α > 0`; here we prove the upper
  bound directly for `α = 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_05611

private lemma alphaRegularDistSet_nonempty {α w q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) : (alphaRegularDistSet α w {q}).Nonempty := by
  obtain ⟨μ, hμ⟩ := reducedDistSet_nonempty (α := α) hw hq0 hq1
  exact ⟨μ, reducedDistSet_subset_alphaRegularDistSet hα1 hw hq0 hq1 hμ⟩

/-- Global upper bound `1` on the maximin competitive ratio against `alphaRegularDistSet`. -/
theorem maximinRatio_alphaRegularDistSet_le_one {α w q : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ 1 := by
  obtain ⟨μ₀, hμ₀⟩ := alphaRegularDistSet_nonempty hα1 hw hq0 hq1
  obtain ⟨hm₀, hint₀, hmean₀⟩ := alphaRegularDistSet_valid hμ₀
  rw [maximinRatio_def]
  refine csSup_le (nonempty_mechSet.image _) ?_
  rintro _ ⟨Ψ, hΨ, rfl⟩
  exact (worstCaseRatio_le hΨ hμ₀).trans (competitiveRatio_le_one hΨ hm₀ hint₀ hmean₀)

/-- Monotonicity of the maximin competitive ratio with respect to the regularity parameter `α`. -/
theorem maximinRatio_alphaRegularDistSet_mono_alpha {α₁ α₂ w q : ℝ} (hα : α₁ ≤ α₂)
    (hα2 : α₂ ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio mechSet (alphaRegularDistSet α₁ w {q}) ≤
      maximinRatio mechSet (alphaRegularDistSet α₂ w {q}) :=
  maximinRatio_antitone_right nonempty_mechSet subset_rfl
    (alphaRegularDistSet_nonempty hα2 hw hq0 hq1) (fun _ h ↦ alphaRegularDistSet_valid h)
    (alphaRegularDistSet_antitone hα w {q})

private lemma le_maximinRatio_of_le_worstCaseRatio_reduced {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1)
    (hc : c ≤ worstCaseRatio Ψ (reducedDistSet α w q)) :
    c ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) := by
  rw [← worstCaseRatio_alphaRegularDistSet_eq_reduced hΨ hα0 hα1 hw hq0 hq1] at hc
  exact hc.trans (worstCaseRatio_le_maximinRatio subset_rfl
    (alphaRegularDistSet_nonempty hα1 hw hq0 hq1) (fun _ h ↦ alphaRegularDistSet_valid h) hΨ)

private lemma rLower_zero_eq {q : ℝ} (hq0 : 0 < q) : rLower 0 1 q = q := by
  rw [rLower_def, gammaAlphaInv_zero_alpha]; field_simp [hq0.ne']; ring

private lemma log_inv_pos_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < Real.log a⁻¹ :=
  Real.log_pos ((one_lt_inv₀ ha0).2 ha1)

private lemma integral_inv_one_add_mul_sub {a b c κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (ha : 0 < 1 + κ * (a - c)) :
    ∫ u in a..b, (1 + κ * (u - c))⁻¹ =
      (Real.log (1 + κ * (b - c)) - Real.log (1 + κ * (a - c))) / κ := by
  have hpos : ∀ u ∈ Set.Icc a b, 0 < 1 + κ * (u - c) := fun u hu ↦ by
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hu.1 c) hκ.le]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 + κ * (u - c))⁻¹) (Set.Icc a b) := fun u hu ↦
    ((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousWithinAt).inv₀ (hpos u hu).ne'
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.log (1 + κ * (t - c)) / κ) (1 + κ * (u - c))⁻¹ u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hlin : HasDerivAt (fun t ↦ 1 + κ * (t - c)) κ u := by
      simpa using (((hasDerivAt_id u).sub_const c).const_mul κ).const_add 1
    refine ((hlin.log (hpos u hu).ne').div_const κ).congr_deriv ?_
    field_simp [hκ.ne', (hpos u hu).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable, sub_div]

/-! ### Log-uniform mechanism $\Psi_a$ on $[a, 1]$ -/

private def invScaleDens (a u : ℝ) : ℝ := 1 / (u * Real.log a⁻¹)

private lemma invScaleDens_def (a u : ℝ) : invScaleDens a u = 1 / (u * Real.log a⁻¹) := rfl

private def invScaleMeasure (a : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc a 1)).withDensity (fun u ↦ ENNReal.ofReal (invScaleDens a u))

private lemma invScaleMeasure_def (a : ℝ) : invScaleMeasure a =
    (volume.restrict (Set.Icc a 1)).withDensity (fun u ↦ ENNReal.ofReal (invScaleDens a u)) := rfl

private lemma measurable_invScaleDens (a : ℝ) : Measurable (invScaleDens a) := by
  rw [show invScaleDens a = fun u ↦ 1 / (u * Real.log a⁻¹) from funext (invScaleDens_def a)]
  exact measurable_const.div (measurable_id.mul_const _)

private lemma invScaleMeasure_mem_mechSet {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    invScaleMeasure a ∈ mechSet := by
  have hL : 0 < Real.log a⁻¹ := log_inv_pos_of_mem_Ioo ha0 ha1
  have hcont : ContinuousOn (invScaleDens a) (Set.Icc a 1) := by
    rw [show invScaleDens a = fun u ↦ 1 / (u * Real.log a⁻¹) from funext (invScaleDens_def a)]
    exact fun u hu ↦ continuousWithinAt_const.div
      (continuousWithinAt_id.mul continuousWithinAt_const)
      (mul_ne_zero (ha0.trans_le hu.1).ne' hL.ne')
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc a 1)] invScaleDens a :=
    ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ by
      rw [invScaleDens_def]
      exact div_nonneg zero_le_one (mul_nonneg (ha0.trans_le hu.1).le hL.le)
  have hint_eq : ∫ u in Set.Icc a 1, invScaleDens a u ∂volume = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1.le]
    have hftc : ∫ u in a..1, invScaleDens a u =
        (Real.log 1 / Real.log a⁻¹) - (Real.log a / Real.log a⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ Real.log u / Real.log a⁻¹) (fun u hu ↦ ?_)
        (hcont.mono (by rw [Set.uIcc_of_le ha1.le])).intervalIntegrable
      have hu0 : 0 < u := ha0.trans_le (Set.uIcc_of_le ha1.le ▸ hu).1
      simpa [invScaleDens_def, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_log hu0.ne').div_const (Real.log a⁻¹)
    rw [hftc, Real.log_one, zero_div, zero_sub, ← neg_div, ← Real.log_inv, div_self hL.ne']
  have hprob : IsProbabilityMeasure (invScaleMeasure a) := ⟨by
    rw [invScaleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn, hint_eq,
      ENNReal.ofReal_one]⟩
  have hIio : invScaleMeasure a (Set.Iio 0) = 0 := by
    have hdisj : Set.Iio (0 : ℝ) ∩ Set.Icc a 1 = ∅ :=
      (Set.disjoint_left.2 fun _ h1 h2 ↦
        (Set.mem_Iio.1 h1).not_ge (ha0.le.trans (Set.mem_Icc.1 h2).1)).inter_eq
    rw [invScaleMeasure_def, withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hdisj, Measure.restrict_empty,
      lintegral_zero_measure]
  exact ⟨hprob, hIio⟩

private lemma setIntegral_invScaleMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {s : Set ℝ} (hs : MeasurableSet s) (g : ℝ → ℝ) :
    ∫ u in s, g u ∂(invScaleMeasure a) =
      ∫ u in s ∩ Set.Icc a 1, invScaleDens a u * g u ∂volume := by
  have hL := log_inv_pos_of_mem_Ioo ha0 ha1
  rw [invScaleMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (f := fun u ↦ ENNReal.ofReal (invScaleDens a u))
    (ENNReal.measurable_ofReal.comp (measurable_invScaleDens a))
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g hs, Measure.restrict_restrict hs]
  refine setIntegral_congr_fun (hs.inter measurableSet_Icc) fun u hu ↦ ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by
    rw [invScaleDens_def]
    exact div_nonneg zero_le_one (mul_nonneg (ha0.trans_le hu.2.1).le hL.le))]

private lemma setIntegral_invScaleMeasure_Ico_id {a r : ℝ} (ha0 : 0 < a) (har : a ≤ r)
    (hr1 : r ≤ 1) (ha1 : a < 1) :
    ∫ u in Set.Ico 0 r, u ∂(invScaleMeasure a) = (r - a) / Real.log a⁻¹ := by
  have hL := log_inv_pos_of_mem_Ioo ha0 ha1
  rw [setIntegral_invScaleMeasure ha0 ha1 measurableSet_Ico,
    show Set.Ico 0 r ∩ Set.Icc a 1 = Set.Ico a r by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨ha0.le.trans h1, h2⟩, ⟨h1, h2.le.trans hr1⟩⟩⟩]
  have hcongr : ∫ u in Set.Ico a r, invScaleDens a u * u ∂volume =
      ∫ _ in Set.Ico a r, (1 / Real.log a⁻¹) ∂volume :=
    setIntegral_congr_fun measurableSet_Ico fun u hu ↦ by
      rw [invScaleDens_def]; field_simp [(ha0.trans_le hu.1).ne', hL.ne']
  rw [hcongr, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le har,
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma setIntegral_invScaleMeasure_mul_interval {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a ≤ b) (hb1 : b ≤ 1) {s : Set ℝ} (hs : MeasurableSet s)
    (hinter : s ∩ Set.Icc a 1 = Set.Icc b 1) (g : ℝ → ℝ) :
    ∫ u in s, u * g u ∂(invScaleMeasure a) = (1 / Real.log a⁻¹) * ∫ u in b..1, g u := by
  have hL := log_inv_pos_of_mem_Ioo ha0 ha1
  rw [setIntegral_invScaleMeasure ha0 ha1 hs, hinter]
  have hcongr : ∫ u in Set.Icc b 1, invScaleDens a u * (u * g u) ∂volume =
      ∫ u in Set.Icc b 1, (1 / Real.log a⁻¹) * g u ∂volume :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      rw [invScaleDens_def]; field_simp [(ha0.trans_le (hab.trans hu.1)).ne', hL.ne']
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb1,
    intervalIntegral.integral_const_mul]

private lemma setIntegral_invScaleMeasure_Icc_mul {a r : ℝ} (ha0 : 0 < a) (har : a ≤ r)
    (hr1 : r ≤ 1) (ha1 : a < 1) (g : ℝ → ℝ) :
    ∫ u in Set.Icc r 1, u * g u ∂(invScaleMeasure a) = (1 / Real.log a⁻¹) * ∫ u in r..1, g u :=
  setIntegral_invScaleMeasure_mul_interval ha0 ha1 har hr1 measurableSet_Icc (by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_left_iff_imp]
    exact fun h ↦ ⟨har.trans h.1, h.2⟩) g

private lemma setIntegral_invScaleMeasure_Icc_zero_of_ge_one {a r : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hr1 : 1 ≤ r) (g : ℝ → ℝ) :
    ∫ u in Set.Icc 0 r, u * g u ∂(invScaleMeasure a) = (1 / Real.log a⁻¹) * ∫ u in a..1, g u :=
  setIntegral_invScaleMeasure_mul_interval ha0 ha1 le_rfl ha1.le measurableSet_Icc (by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, and_iff_right_iff_imp]
    exact fun h ↦ ⟨ha0.le.trans h.1, h.2.trans hr1⟩) g

/-! ### Small-$q$ asymptotic bounds (`lem:qzerbounds`) -/

private lemma condSurvivalH_zero_eq {u r q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr1 : r < 1) (hru : r ≤ u) :
    condSurvivalH 0 u r 1 1 q = (1 + (q⁻¹ - 1) * ((u - r) / (1 - r)))⁻¹ := by
  have hnn : 0 ≤ (q⁻¹ - 1) * ((u - r) / (1 - r)) :=
    mul_nonneg (sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)).le
      (div_nonneg (sub_nonneg.2 hru) (sub_pos.2 hr1).le)
  rcases eq_or_lt_of_le hru with rfl | hlt
  · simp
  · rw [condSurvivalH_of_gt hlt hq0, one_mul, div_one, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by linarith)]

private lemma condSurvivalH_zero_one_zero_eq {u q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 ≤ u) :
    condSurvivalH 0 u 0 1 1 q = (1 + (q⁻¹ - 1) * u)⁻¹ := by
  rw [condSurvivalH_zero_one_eq hq0 hu0, div_one, gammaAlphaInv_zero_alpha,
    gammaAlpha_zero_alpha (neg_one_lt_zero.trans_le
      (mul_nonneg (sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)).le hu0))]

private lemma regular_small_q_lower_unit {q : ℝ} (hq : q ∈ Set.Ioo 0 (2 / 5 : ℝ)) :
    Real.log (25 / 16) / Real.log q⁻¹ ≤
      maximinRatio mechSet (alphaRegularDistSet 0 1 {q}) := by
  have hq0 : 0 < q := hq.1; have hq25 : q < 2 / 5 := hq.2; have hq1 : q < 1 := by linarith
  set L : ℝ := Real.log q⁻¹
  have hL : 0 < L := log_inv_pos_of_mem_Ioo hq0 hq1
  have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hlog25_le : Real.log (25 / 16 : ℝ) ≤ 1 - q := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 16)]
  have hlog25_q2 : Real.log (25 / 16 : ℝ) ≤ Real.log (1 / (q * (2 - q))) := by
    refine Real.log_le_log (by norm_num) ((le_div_iff₀ (mul_pos hq0 (by linarith))).2 ?_)
    have hsq : (1 - q) ^ 2 > 9 / 25 := by nlinarith
    nlinarith [show q * (2 - q) = 1 - (1 - q) ^ 2 by ring]
  have hΨ : invScaleMeasure q ∈ mechSet := invScaleMeasure_mem_mechSet hq0 hq1
  refine le_maximinRatio_of_le_worstCaseRatio_reduced hΨ le_rfl zero_le_one zero_lt_one hq0 hq1 ?_
  rw [le_worstCaseRatio_reducedDistSet_iff hΨ le_rfl zero_le_one zero_lt_one hq0 hq1]
  constructor
  · intro r hrl hr1
    rw [rLower_zero_eq hq0] at hrl
    have hr0 : 0 < r := hq0.trans_le hrl
    rw [setIntegral_invScaleMeasure_Ico_id hq0 hrl hr1.le hq1,
      setIntegral_invScaleMeasure_Icc_mul hq0 hrl hr1.le hq1]
    set κ : ℝ := (q⁻¹ - 1) / (1 - r)
    have hκ : 0 < κ := div_pos hqinv (sub_pos.2 hr1)
    have hcongr : ∫ u in r..1, condSurvivalH 0 u r 1 1 q = ∫ u in r..1, (1 + κ * (u - r))⁻¹ :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hr1.le] at hu
        rw [condSurvivalH_zero_eq hq0 hq1 hr1 hu.1]; dsimp [κ]; ring
    have hftc : ∫ u in r..1, (1 + κ * (u - r))⁻¹ = L / κ := by
      rw [integral_inv_one_add_mul_sub hr1.le hκ (by linarith [sub_self r]),
        show 1 + κ * (1 - r) = q⁻¹ by dsimp [κ]; field_simp [(sub_pos.2 hr1).ne']; ring,
        sub_self, mul_zero, add_zero, Real.log_one, sub_zero]
    have h2nd : (1 / L) * (L / κ) = q * (1 - r) / (1 - q) := by
      rw [one_div, div_eq_mul_inv, inv_mul_cancel_left₀ hL.ne', ← one_div]
      dsimp [κ]; field_simp [hq0.ne', h1q.ne', (sub_pos.2 hr1).ne']
    rw [hcongr, hftc]
    change (1 / L) * (L / κ) = _ at h2nd
    change Real.log (25 / 16) / L ≤ (1 / r) * ((r - q) / L + (1 / L) * (L / κ))
    rw [h2nd]
    refine (div_le_div_of_nonneg_right hlog25_le hL.le).trans ((div_le_iff₀ hL).2 ?_)
    have hlog_ge : 1 - q ≤ L := by
      have := Real.log_le_sub_one_of_pos hq0; dsimp [L]; rw [Real.log_inv]; linarith
    have hid : (r - q) * (1 - q) + q * (1 - r) * L - r * (1 - q) ^ 2 =
        q * (1 - r) * (L - (1 - q)) := by ring
    have hnum : r * (1 - q) ^ 2 ≤ (r - q) * (1 - q) + q * (1 - r) * L := by
      linarith [mul_nonneg (mul_nonneg hq0.le (sub_pos.2 hr1).le) (sub_nonneg.2 hlog_ge)]
    rw [show (1 / r) * ((r - q) / L + q * (1 - r) / (1 - q)) * L =
        ((r - q) * (1 - q) + q * (1 - r) * L) / (r * (1 - q)) by
      field_simp [hr0.ne', hL.ne', h1q.ne'], le_div_iff₀ (mul_pos hr0 h1q)]
    linarith [show (1 - q) * (r * (1 - q)) = r * (1 - q) ^ 2 by ring]
  · intro r hr1 _
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    rw [setIntegral_invScaleMeasure_Icc_zero_of_ge_one hq0 hq1 hr1]
    have hcongr : ∫ u in q..1, condSurvivalH 0 u 0 1 1 q =
        ∫ u in q..1, (1 + (q⁻¹ - 1) * (u - 0))⁻¹ :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hq1.le] at hu
        rw [sub_zero, condSurvivalH_zero_one_zero_eq hq0 hq1 (hq0.le.trans hu.1)]
    have hftc : ∫ u in q..1, (1 + (q⁻¹ - 1) * (u - 0))⁻¹ =
        (q / (1 - q)) * Real.log (1 / (q * (2 - q))) := by
      rw [integral_inv_one_add_mul_sub hq1.le hqinv
        (by have := mul_nonneg hqinv.le hq0.le; linarith),
        show 1 + (q⁻¹ - 1) * (1 - 0) = q⁻¹ by ring,
        show 1 + (q⁻¹ - 1) * (q - 0) = 2 - q by field_simp [hq0.ne']; ring,
        ← Real.log_div (inv_ne_zero hq0.ne') (by linarith),
        show q⁻¹ / (2 - q) = 1 / (q * (2 - q)) by field_simp [hq0.ne'],
        div_eq_inv_mul, show (q⁻¹ - 1)⁻¹ = q / (1 - q) by field_simp [hq0.ne', h1q.ne']]
    have hrev_pos : 0 < r * condSurvivalH 0 r 0 1 1 q :=
      mul_pos hr0 (condSurvivalH_pos zero_le_one zero_lt_one zero_lt_one hq0 hq1.le)
    have hrev_le : r * condSurvivalH 0 r 0 1 1 q ≤ q / (1 - q) := by
      rw [condSurvivalH_zero_one_zero_eq hq0 hq1 hr0.le, ← div_eq_mul_inv, div_le_div_iff₀
        (by linarith [mul_nonneg hqinv.le hr0.le]) h1q,
        show q * (1 + (q⁻¹ - 1) * r) = q + (1 - q) * r by field_simp [hq0.ne']]
      nlinarith
    rw [hcongr, hftc]
    have hprod_nn : 0 ≤ (1 / L) * ((q / (1 - q)) * Real.log (1 / (q * (2 - q)))) :=
      mul_nonneg (div_nonneg zero_le_one hL.le)
        (mul_nonneg (div_nonneg hq0.le h1q.le) ((Real.log_pos (by norm_num)).le.trans hlog25_q2))
    calc Real.log (25 / 16) / L ≤ Real.log (1 / (q * (2 - q))) / L :=
          div_le_div_of_nonneg_right hlog25_q2 hL.le
      _ = (1 / (q / (1 - q))) * ((1 / L) * ((q / (1 - q)) * Real.log (1 / (q * (2 - q))))) := by
          field_simp [hq0.ne', h1q.ne', hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hrev_pos hrev_le) hprod_nn

/-- Uniform lower bound `Real.log (25 / 16) / Real.log q⁻¹` on the maximin competitive ratio for
all `α ∈ [0, 1]`, `w > 0`, and `q ∈ (0, 2/5)`. -/
theorem maximinRatio_alphaRegular_zero_lower_small_q {α w q : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hw : 0 < w) (hq : q ∈ Set.Ioo 0 (2 / 5 : ℝ)) :
    Real.log (25 / 16) / Real.log q⁻¹ ≤
      maximinRatio mechSet (alphaRegularDistSet α w {q}) := by
  rw [maximinRatio_scale_mechSet hw {q}]
  exact (regular_small_q_lower_unit hq).trans
    (maximinRatio_alphaRegularDistSet_mono_alpha hα.1 hα.2 zero_lt_one hq.1 (by linarith [hq.2]))

private lemma condSurvivalH_alpha_lt_one_eq {α u r q : ℝ} (hα1 : α < 1) (hq0 : 0 < q)
    (hr1 : r < 1) (hru : r ≤ u) :
    condSurvivalH α u r 1 1 q =
      (1 + ((q ^ (1 - α))⁻¹ - 1) * ((u - r) / (1 - r))) ^ (-(1 / (1 - α))) := by
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  rcases eq_or_lt_of_le hru with rfl | hlt
  · simp
  · rw [condSurvivalH_of_gt hlt hq0, one_mul, div_one, gammaAlpha_of_lt_one hα1,
      gammaAlphaInv_of_lt_one hα1, Real.rpow_neg hq0.le]
    congr 1
    field_simp [h1a.ne']

private lemma rLower_unit_le_rpow {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    rLower α 1 q ≤ q ^ (1 - α) := by
  set qtilde : ℝ := q ^ (1 - α)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  have hqt0 : 0 < qtilde := Real.rpow_pos_of_pos hq0 _
  have hqt1 : qtilde < 1 := Real.rpow_lt_one hq0.le hq1 h1a
  have hinv_gt : 1 < qtilde⁻¹ := (one_lt_inv₀ hqt0).2 hqt1
  have hden : 0 < qtilde⁻¹ - α := by linarith
  have hden' : (qtilde⁻¹ - 1) / (1 - α) + 1 = (qtilde⁻¹ - α) / (1 - α) := by
    field_simp [h1a.ne']; ring
  rw [rLower_def, gammaAlphaInv_of_lt_one hα1, Real.rpow_neg hq0.le, hden', one_div_div]
  rw [div_le_iff₀ hden, show qtilde * (qtilde⁻¹ - α) = 1 - α * qtilde by field_simp [hqt0.ne']]
  linarith [mul_le_of_le_one_right hα0 hqt1.le]

private lemma rpow_nonpos_convex_step_ordered {s x y t : ℝ} (hs : s ≤ 0) (hx : 0 < x)
    (hxy : x < y) (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * x + t * y) ^ s ≤ (1 - t) * x ^ s + t * y ^ s := by
  let z : ℝ := (1 - t) * x + t * y
  have hxz : x < z := by dsimp [z]; nlinarith
  have hzy : z < y := by dsimp [z]; nlinarith
  have hz0 : 0 < z := hx.trans hxz
  have hcont : ∀ a b : ℝ, 0 < a → a < b → ContinuousOn (fun u : ℝ ↦ u ^ s) (Set.Icc a b) :=
    fun a _ ha _ u hu ↦ ((hasDerivAt_id u).rpow_const (p := s)
      (Or.inl (ha.trans_le hu.1).ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ a b : ℝ, 0 < a → a < b →
      ∀ u ∈ Set.Ioo a b, HasDerivAt (fun v : ℝ ↦ v ^ s) (s * u ^ (s - 1)) u :=
    fun a _ ha _ u hu ↦ by
      simpa using (hasDerivAt_id u).rpow_const (p := s) (Or.inl (ha.trans hu.1).ne')
  obtain ⟨c₁, hc₁, hslope₁⟩ :=
    exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ s) (fun u ↦ s * u ^ (s - 1)) hxz
      (hcont x z hx hxz) (hderiv x z hx hxz)
  obtain ⟨c₂, hc₂, hslope₂⟩ :=
    exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ s) (fun u ↦ s * u ^ (s - 1)) hzy
      (hcont z y hz0 hzy) (hderiv z y hz0 hzy)
  have hc₁_pos : 0 < c₁ := hx.trans hc₁.1
  have hc₁₂ : c₁ ≤ c₂ := hc₁.2.le.trans hc₂.1.le
  have hpow : c₂ ^ (s - 1) ≤ c₁ ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos hc₁_pos hc₁₂ (by linarith)
  have hslope_le : (z ^ s - x ^ s) / (z - x) ≤ (y ^ s - z ^ s) / (y - z) := by
    rw [← hslope₁, ← hslope₂]
    exact mul_le_mul_of_nonpos_left hpow hs
  have hdiff : (1 - t) * x ^ s + t * y ^ s - z ^ s =
      (1 - t) * t * (y - x) * ((y ^ s - z ^ s) / (y - z) - (z ^ s - x ^ s) / (z - x)) := by
    have hzx : z - x = t * (y - x) := by dsimp [z]; ring
    have hyz : y - z = (1 - t) * (y - x) := by dsimp [z]; ring
    rw [hzx, hyz]
    field_simp [(sub_pos.2 ht1).ne', ht0.ne', (sub_pos.2 hxy).ne']
    ring
  linarith [hdiff, mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.2 ht1).le ht0.le)
    (sub_pos.2 hxy).le) (sub_nonneg.2 hslope_le)]

private lemma rpow_nonpos_convex_step {s x y t : ℝ} (hs : s ≤ 0) (hx : 0 < x) (hy : 0 < y)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * x + t * y) ^ s ≤ (1 - t) * x ^ s + t * y ^ s := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simp
    · rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact rpow_nonpos_convex_step_ordered hs hx hxy ht0' ht1'
      · simp [← add_mul]
      · have hord := rpow_nonpos_convex_step_ordered hs hy hyx (sub_pos.2 ht1') (by linarith)
        rw [show (1 - (1 - t)) * y + (1 - t) * x = (1 - t) * x + t * y by ring,
          show (1 - (1 - t)) * y ^ s + (1 - t) * x ^ s = (1 - t) * x ^ s + t * y ^ s by ring]
          at hord
        exact hord

private lemma alphaRegular_small_q_upper_piece_jensen {α q a p x y t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) (haq : q ^ (1 - α) ≤ a) (ha1 : a < 1)
    (hax : a ≤ x) (hxy : x ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : p = (1 - t) * x + t * y) :
    p * (1 + ((q ^ (1 - α))⁻¹ - 1) * ((p - a) / (1 - a))) ^ (-(1 / (1 - α))) ≤
      (1 - t) *
          (x * (1 + ((q ^ (1 - α))⁻¹ - 1) * ((x - a) / (1 - a))) ^ (-(1 / (1 - α)))) +
        t * (y * (1 + ((q ^ (1 - α))⁻¹ - 1) * ((y - a) / (1 - a))) ^ (-(1 / (1 - α)))) := by
  set qtilde : ℝ := q ^ (1 - α)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  have hqt0 : 0 < qtilde := Real.rpow_pos_of_pos hq0 _
  have hqt1 : qtilde < 1 := Real.rpow_lt_one hq0.le hq1 h1a
  set κ : ℝ := (qtilde⁻¹ - 1) / (1 - a)
  have hκ : 0 < κ := div_pos (sub_pos.2 ((one_lt_inv₀ hqt0).2 hqt1)) (sub_pos.2 ha1)
  set r : ℝ := 1 / (1 - α)
  have hr_ge : 1 ≤ r := (one_le_div h1a).2 (by linarith)
  have L_eq (z : ℝ) : 1 + (qtilde⁻¹ - 1) * ((z - a) / (1 - a)) = 1 + κ * (z - a) := by
    dsimp [κ]; ring
  have L_pos (z : ℝ) (haz : a ≤ z) : 0 < 1 + κ * (z - a) := by
    linarith [mul_nonneg hκ.le (sub_nonneg.2 haz)]
  have hp_ge : a ≤ p := by
    rw [hp]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hax),
      mul_nonneg ht0 (sub_nonneg.2 (hax.trans hxy))]
  have hpL : 1 + κ * (p - a) = (1 - t) * (1 + κ * (x - a)) + t * (1 + κ * (y - a)) := by
    rw [hp]; ring
  have hrew (z : ℝ) (hz : 0 < 1 + κ * (z - a)) :
      z * (1 + (qtilde⁻¹ - 1) * ((z - a) / (1 - a))) ^ (-r) =
        (1 / κ) * (1 + κ * (z - a)) ^ (1 - r) +
          ((κ * a - 1) / κ) * (1 + κ * (z - a)) ^ (-r) := by
    rw [L_eq z]
    have hzpow : (1 + κ * (z - a)) ^ (1 - r) =
        (1 + κ * (z - a)) * (1 + κ * (z - a)) ^ (-r) := by
      rw [show (1 : ℝ) - r = 1 + (-r) by ring, Real.rpow_add hz, Real.rpow_one]
    rw [hzpow, show (1 / κ) * ((1 + κ * (z - a)) * (1 + κ * (z - a)) ^ (-r)) +
        ((κ * a - 1) / κ) * (1 + κ * (z - a)) ^ (-r) =
        ((1 + κ * (z - a) + (κ * a - 1)) / κ) * (1 + κ * (z - a)) ^ (-r) by ring]
    congr 1; field_simp [hκ.ne']; ring
  have hcoeff : 0 ≤ (κ * a - 1) / κ := by
    refine div_nonneg ?_ hκ.le
    have hdiv : 1 - a ≤ a * (qtilde⁻¹ - 1) := by
      have := div_le_div_of_nonneg_right (by nlinarith : (1 - a) * qtilde ≤ a * (1 - qtilde))
        hqt0.le
      field_simp [hqt0.ne'] at this ⊢; linarith
    rw [show κ * a - 1 = (a * (qtilde⁻¹ - 1) - (1 - a)) / (1 - a) by
      dsimp [κ]; field_simp [(sub_pos.2 ha1).ne']]
    exact div_nonneg (sub_nonneg.2 hdiv) (sub_pos.2 ha1).le
  have hj1 := rpow_nonpos_convex_step (by linarith : 1 - r ≤ 0) (L_pos x hax)
    (L_pos y (hax.trans hxy)) ht0 ht1
  have hj2 := rpow_nonpos_convex_step (by linarith : -r ≤ 0) (L_pos x hax)
    (L_pos y (hax.trans hxy)) ht0 ht1
  rw [hrew p (L_pos p hp_ge), hrew x (L_pos x hax), hrew y (L_pos y (hax.trans hxy)), hpL]
  have hc1 : 0 ≤ 1 / κ := div_nonneg zero_le_one hκ.le
  nlinarith

private lemma alphaRegular_small_q_upper_unit_ge {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hqe : q ^ (1 - α) ≤ Real.exp (-1)) :
    maximinRatio mechSet (alphaRegularDistSet α 1 {q}) ≤
      (2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2)) /
        ((1 - α) * Real.log q⁻¹) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  set qtilde : ℝ := q ^ (1 - α)
  have hqt0 : 0 < qtilde := Real.rpow_pos_of_pos hq0 _
  have hqt1 : qtilde < 1 := hqe.trans_lt he1
  have hL_eq : Real.log qtilde⁻¹ = (1 - α) * Real.log q⁻¹ := by
    rw [Real.log_inv, Real.log_inv, Real.log_rpow hq0]; ring
  have hL_ge : 1 ≤ Real.log qtilde⁻¹ := by
    rw [Real.log_inv, le_neg, ← Real.exp_le_exp, Real.exp_log hqt0]; exact hqe
  have hL_pos : 0 < Real.log qtilde⁻¹ := zero_lt_one.trans_le hL_ge
  let K : ℕ := Nat.floor (Real.log qtilde⁻¹)
  have hK_ge1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hL_ge)
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_ge1
  have hKR_le : (K : ℝ) ≤ Real.log qtilde⁻¹ := Nat.floor_le hL_pos.le
  have hL_lt_2K : Real.log qtilde⁻¹ ≤ 2 * (K : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
    linarith [Nat.lt_floor_add_one (Real.log qtilde⁻¹)]
  let ε : ℝ := qtilde ^ ((K : ℝ)⁻¹)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hqt0 _
  have hε_le_exp : ε ≤ Real.exp (-1) := by
    rw [← Real.log_le_log_iff hε_pos (Real.exp_pos _), Real.log_rpow hqt0, Real.log_exp,
      inv_mul_le_iff₀ hKR_pos]
    rw [Real.log_inv] at hKR_le; linarith
  have hε_lt1 : ε < 1 := hε_le_exp.trans_lt he1
  have h1ε : 0 < 1 - ε := sub_pos.2 hε_lt1
  have hε_pow_K : ε ^ K = qtilde := by
    dsimp [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqt0.le, inv_mul_cancel₀ hKR_pos.ne', Real.rpow_one]
  let a : ℕ → ℝ := fun i ↦ ε ^ (i + 1)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ pow_pos hε_pos _
  have ha_lt1 : ∀ i, a i < 1 := fun i ↦ pow_lt_one₀ hε_pos.le hε_lt1 (Nat.succ_ne_zero i)
  have ha_anti : Antitone a := fun _ _ hij ↦
    pow_le_pow_of_le_one hε_pos.le hε_lt1.le (Nat.add_le_add_right hij 1)
  have ha_mem : ∀ i : Fin K, a i ∈ reducedParamSet α 1 q := fun i ↦ by
    rw [mem_reducedParamSet_iff]
    refine ⟨(rLower_unit_le_rpow hα0 hα1 hq0 hq1).trans ?_, Or.inl (ha_lt1 i)⟩
    change qtilde ≤ a i
    rw [← hε_pow_K]
    exact pow_le_pow_of_le_one hε_pos.le hε_lt1.le i.isLt
  let μ : Fin K → Measure ℝ := fun i ↦ worstCaseDistF α (a i) 1 q
  have hμ_mem : ∀ i ∈ (Finset.univ : Finset (Fin K)), μ i ∈ alphaRegularDistSet α 1 {q} :=
    fun i _ ↦ worstCaseDistF_mem_alphaRegularDistSet hα1.le zero_lt_one hq0 hq1 (ha_mem i)
  have hμ_opt : ∀ i : Fin K, oracleOpt (μ i) = a i := fun i ↦ by
    rw [oracleOpt_worstCaseDistF hα0 hα1.le zero_lt_one hq0 hq1 (ha_mem i)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (ha_lt1 i) h
  have hsum_node : ∀ k : Fin K,
      ∑ i : Fin K, competitiveRatio (Measure.dirac (a k)) (μ i) ≤
        1 / (1 - ε) + 1 / (1 - ε) ^ 2 := by
    intro k
    have hsplit : ∑ i : Fin K, competitiveRatio (Measure.dirac (a k)) (μ i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val),
          competitiveRatio (Measure.dirac (a k)) (μ i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val),
          competitiveRatio (Measure.dirac (a k)) (μ i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K ↦ i.val ≤ k.val)]
      congr 2; ext i; simp
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val),
        competitiveRatio (Measure.dirac (a k)) (μ i) ≤ 1 / (1 - ε) := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val),
          competitiveRatio (Measure.dirac (a k)) (μ i) = ε ^ (k.val - i.val) := fun i hi ↦ by
        have hik : i.val ≤ k.val := (Finset.mem_filter.1 hi).2
        rw [competitiveRatio_dirac (ha_pos k).le, hμ_opt i,
          survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i) hq0 hq1.le
            (ha_anti hik), mul_one]
        dsimp [a]; rw [show k.val + 1 = (i.val + 1) + (k.val - i.val) by omega, pow_add,
          mul_div_cancel_left₀ _ (pow_ne_zero _ hε_pos.ne')]
      have himg : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val), ε ^ (k.val - i.val) =
          ∑ j ∈ (Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val)).image
            (fun i : Fin K ↦ k.val - i.val), ε ^ j :=
        (Finset.sum_image fun _ hi₁ _ hi₂ heq ↦ by
          have := (Finset.mem_filter.1 hi₁).2; have := (Finset.mem_filter.1 hi₂).2
          ext; omega).symm
      have hsub : (Finset.univ.filter (fun i : Fin K ↦ i.val ≤ k.val)).image
          (fun i : Fin K ↦ k.val - i.val) ⊆ Finset.range (k.val + 1) := by
        intro j hj; rcases Finset.mem_image.1 hj with ⟨i, hi, rfl⟩
        exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 hi).2; omega)
      rw [Finset.sum_congr rfl hterm, himg]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        pow_nonneg hε_pos.le _).trans ?_
      rw [geom_sum_eq hε_lt1.ne,
        show (ε ^ (k.val + 1) - 1) / (ε - 1) = (1 - ε ^ (k.val + 1)) / (1 - ε) by
          field_simp [sub_ne_zero.2 hε_lt1.ne, h1ε.ne']; ring]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hε_pos.le _)) h1ε.le
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val),
        competitiveRatio (Measure.dirac (a k)) (μ i) ≤ 1 / (1 - ε) ^ 2 := by
      set D : ℝ := (a k)⁻¹ - 1 + qtilde⁻¹ * (1 - ε)
      have hD_ge : qtilde⁻¹ * (1 - ε) ≤ D := by
        linarith [sub_pos.2 ((one_lt_inv₀ (ha_pos k)).2 (ha_lt1 k))]
      have hD_pos : 0 < D := (mul_pos (inv_pos.2 hqt0) h1ε).trans_le hD_ge
      have hexp_le : -(1 / (1 - α)) ≤ (-1 : ℝ) := by
        have := (one_le_div h1a).2 (by linarith : 1 - α ≤ 1)
        linarith
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val),
          competitiveRatio (Measure.dirac (a k)) (μ i) ≤ (a i)⁻¹ / D := fun i hi ↦ by
        have hki : k.val < i.val := (Finset.mem_filter.1 hi).2
        have ha_lt : a i < a k := pow_lt_pow_right_of_lt_one₀ hε_pos hε_lt1 (Nat.succ_lt_succ hki)
        rw [competitiveRatio_dirac (ha_pos k).le, hμ_opt i,
          survival_worstCaseDistF_of_lt_mid hα1.le (ha_pos i).le (ha_lt1 i) hq0 hq1.le
            ha_lt (ha_lt1 k).le, condSurvivalH_alpha_lt_one_eq hα1 hq0 (ha_lt1 i) ha_lt.le]
        have hden_ge1 : 1 ≤ 1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i)) := by
          linarith [mul_nonneg (sub_nonneg.2 ((one_lt_inv₀ hqt0).2 hqt1).le)
            (div_nonneg (sub_pos.2 ha_lt).le (sub_pos.2 (ha_lt1 i)).le)]
        have hden_pos : 0 < 1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i)) :=
          zero_lt_one.trans_le hden_ge1
        have hrpow_le : (1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i))) ^ (-(1 / (1 - α))) ≤
            (1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i)))⁻¹ := by
          simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hden_ge1 hexp_le
        have hcr_le : a k * (1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i))) ^ (-(1 / (1 - α))) /
              a i ≤
            a k * (1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i)))⁻¹ / a i := by gcongr
        refine hcr_le.trans ?_
        rw [show a k * (1 + (qtilde⁻¹ - 1) * ((a k - a i) / (1 - a i)))⁻¹ / a i =
            ((a i)⁻¹ - 1) / ((a k)⁻¹ - 1 + qtilde⁻¹ * (1 - a i / a k)) by
          field_simp [(ha_pos i).ne', (ha_pos k).ne', (sub_pos.2 (ha_lt1 i)).ne',
            hqt0.ne', hden_pos.ne']; ring]
        have hratio_le : a i / a k ≤ ε := by
          dsimp [a]; rw [show i.val + 1 = (k.val + 1) + (i.val - k.val) by omega, pow_add,
            mul_div_cancel_left₀ _ (pow_ne_zero _ hε_pos.ne')]
          exact pow_le_of_le_one hε_pos.le hε_lt1.le (by omega)
        have hden_ge : D ≤ (a k)⁻¹ - 1 + qtilde⁻¹ * (1 - a i / a k) := by
          dsimp [D]
          linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hratio_le 1) (inv_nonneg.2 hqt0.le)]
        exact (div_le_div_of_nonneg_left
          (sub_nonneg.2 ((one_lt_inv₀ (ha_pos i)).2 (ha_lt1 i)).le) hD_pos hden_ge).trans
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hD_pos.le)
      have hgeom : (1 - ε) * ∑ i ∈ Finset.range K, (ε⁻¹) ^ (i + 1) = qtilde⁻¹ - 1 := by
        rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ ↦ show (1 - ε) * (ε⁻¹) ^ (i + 1) =
            (ε⁻¹) ^ (i + 1) - (ε⁻¹) ^ i by
          rw [sub_mul, one_mul, sub_right_inj, pow_succ', ← mul_assoc,
            mul_inv_cancel₀ hε_pos.ne', one_mul]),
          Finset.sum_range_sub (fun i ↦ (ε⁻¹) ^ i), pow_zero, inv_pow, hε_pow_K]
      have htot : ∑ i : Fin K, (a i)⁻¹ = ∑ i ∈ Finset.range K, (ε⁻¹) ^ (i + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (a j)⁻¹) K]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; rw [inv_pow]
      have hsum_inv : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val), (a i)⁻¹ ≤
          qtilde⁻¹ / (1 - ε) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ)
          fun i _ _ ↦ (inv_pos.2 (ha_pos i.val)).le).trans ?_
        rw [htot, le_div_iff₀ h1ε, mul_comm, hgeom]; linarith
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val),
              competitiveRatio (Measure.dirac (a k)) (μ i)
          ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ k.val < i.val), (a i)⁻¹) / D := by
              rw [Finset.sum_div]; exact Finset.sum_le_sum hterm
        _ ≤ (qtilde⁻¹ / (1 - ε)) / (qtilde⁻¹ * (1 - ε)) :=
            div_le_div₀ (div_nonneg (inv_nonneg.2 hqt0.le) h1ε.le) hsum_inv
              (mul_pos (inv_pos.2 hqt0) h1ε) hD_ge
        _ = 1 / (1 - ε) ^ 2 := by field_simp [hqt0.ne', h1ε.ne']
    linarith [hsplit, hpart1, hpart2]
  let B : ℝ := (1 / (1 - ε) + 1 / (1 - ε) ^ 2) / (K : ℝ)
  have hB : ∀ p ≥ 0, (∑ i : Fin K, competitiveRatio (Measure.dirac p) (μ i)) / (K : ℝ) ≤ B := by
    intro p hp0
    refine div_le_div_of_nonneg_right ?_ hKR_pos.le
    have hμg (i : Fin K) := (hμ_mem i (Finset.mem_univ i)).1
    rcases lt_or_ge 1 p with hp1 | hp1
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [competitiveRatio_dirac hp0, survival_worstCaseDistF_of_lt_gt hα1.le
          (ha_pos i).le (ha_lt1 i) hq0 hq1.le hp1, mul_zero, zero_div]]; positivity
    · rcases le_or_gt (a 0) p with ha0p | hpa0
      · let k0 : Fin K := ⟨0, hK_ge1⟩
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum_node k0)
        rw [competitiveRatio_dirac hp0, competitiveRatio_dirac (ha_pos k0).le]
        exact div_le_div_of_nonneg_right (antitoneOn_mul_survival_of_isOptimalReserve hα0
          (hμ_mem i (Finset.mem_univ i)).2
          (isOptimalReserve_worstCaseDistF hα0 hα1.le zero_lt_one hq0 hq1 (ha_mem i))
          (oracleOpt_pos_of_mem_generalDistSet (hμg i))
          (ha_anti (Nat.zero_le i.val)) ((ha_anti (Nat.zero_le i.val)).trans ha0p) ha0p)
          (oracleOpt_pos_of_mem_generalDistSet (hμg i)).le
      · let kK : Fin K := ⟨K - 1, Nat.sub_lt hK_ge1 zero_lt_one⟩
        rcases le_or_gt p (a kK) with hpk | hkK_lt
        · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (hsum_node kK)
          have hle_i : a kK ≤ a i := ha_anti (Nat.le_sub_one_of_lt i.isLt)
          rw [competitiveRatio_dirac hp0, competitiveRatio_dirac (ha_pos kK).le,
            survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i) hq0
              hq1.le (hpk.trans hle_i),
            survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i) hq0
              hq1.le hle_i, mul_one, mul_one]
          exact div_le_div_of_nonneg_right hpk (oracleOpt_pos_of_mem_generalDistSet (hμg i)).le
        · have hseg : ∀ m : ℕ, m < K → a m ≤ p → ∃ k : Fin K,
              ∑ i : Fin K, competitiveRatio (Measure.dirac p) (μ i) ≤
                ∑ i : Fin K, competitiveRatio (Measure.dirac (a k)) (μ i) := by
            intro m hm
            induction m with
            | zero => intro ham; exact absurd (ham.trans_lt hpa0) (lt_irrefl _)
            | succ m ih =>
              intro hamp
              rcases le_or_gt (a m) p with ham | hpam
              · exact ih (Nat.lt_of_succ_lt hm) ham
              · let k₁ : Fin K := ⟨m + 1, hm⟩; let k₂ : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
                have hk12 : a k₁ < a k₂ :=
                  pow_lt_pow_right_of_lt_one₀ hε_pos hε_lt1 (Nat.lt_succ_self (m + 1))
                let t : ℝ := (p - a k₁) / (a k₂ - a k₁)
                have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hamp) (sub_pos.2 hk12).le
                have ht1 : t ≤ 1 := (div_le_one (sub_pos.2 hk12)).2 (sub_le_sub_right hpam.le _)
                have hp_eq : p = (1 - t) * a k₁ + t * a k₂ := by
                  dsimp [t]; field_simp [(sub_pos.2 hk12).ne']; ring
                have hconv : ∑ i : Fin K, competitiveRatio (Measure.dirac p) (μ i) ≤
                    (1 - t) * (∑ i : Fin K, competitiveRatio (Measure.dirac (a k₁)) (μ i)) +
                    t * (∑ i : Fin K, competitiveRatio (Measure.dirac (a k₂)) (μ i)) := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rcases le_or_gt i.val m with him | hmi
                  · have h2i : a k₂ ≤ a i := ha_anti him
                    rw [competitiveRatio_dirac hp0, competitiveRatio_dirac (ha_pos k₁).le,
                      competitiveRatio_dirac (ha_pos k₂).le,
                      survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i)
                        hq0 hq1.le (hpam.le.trans h2i),
                      survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i)
                        hq0 hq1.le (hk12.le.trans h2i),
                      survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le (ha_lt1 i)
                        hq0 hq1.le h2i, mul_one, mul_one, mul_one, hp_eq]; ring_nf; exact le_rfl
                  · have hi1 : a i ≤ a k₁ := ha_anti hmi
                    have hq_i : qtilde ≤ a i :=
                      hε_pow_K ▸ pow_le_pow_of_le_one hε_pos.le hε_lt1.le i.isLt
                    have hsurv (z : ℝ) (hz : a i ≤ z) (hz1 : z ≤ 1) :
                        survival (μ i) z =
                          (1 + (qtilde⁻¹ - 1) * ((z - a i) / (1 - a i))) ^ (-(1 / (1 - α))) := by
                      rcases eq_or_lt_of_le hz with rfl | hlt
                      · rw [survival_worstCaseDistF_of_lt_le_left hα1.le (ha_pos i).le
                          (ha_lt1 i) hq0 hq1.le le_rfl]; simp
                      · rw [survival_worstCaseDistF_of_lt_mid hα1.le (ha_pos i).le (ha_lt1 i)
                          hq0 hq1.le hlt hz1,
                          condSurvivalH_alpha_lt_one_eq hα1 hq0 (ha_lt1 i) hlt.le]
                    rw [competitiveRatio_dirac hp0, competitiveRatio_dirac (ha_pos k₁).le,
                      competitiveRatio_dirac (ha_pos k₂).le, hμ_opt i,
                      hsurv p (hi1.trans hamp) hp1, hsurv (a k₁) hi1 (ha_lt1 k₁).le,
                      hsurv (a k₂) (hi1.trans hk12.le) (ha_lt1 k₂).le]
                    exact (div_le_div_of_nonneg_right
                      (alphaRegular_small_q_upper_piece_jensen hα0 hα1 hq0 hq1 hq_i (ha_lt1 i)
                        hi1 hk12.le ht0 ht1 hp_eq) (ha_pos i).le).trans_eq (by ring)
                rcases le_total (∑ i : Fin K, competitiveRatio (Measure.dirac (a k₁)) (μ i))
                    (∑ i : Fin K, competitiveRatio (Measure.dirac (a k₂)) (μ i)) with _ | _
                · exact ⟨k₂, hconv.trans (by nlinarith)⟩
                · exact ⟨k₁, hconv.trans (by nlinarith)⟩
          obtain ⟨k, hk⟩ := hseg (K - 1) (Nat.sub_lt hK_ge1 zero_lt_one) hkK_lt.le
          exact hk.trans (hsum_node k)
  have hmax_le : maximinRatio mechSet (alphaRegularDistSet α 1 {q}) ≤ B :=
    maximinRatio_le_finset_avg nonempty_mechSet subset_rfl Finset.univ ⟨⟨0, hK_ge1⟩,
      Finset.mem_univ _⟩ μ hμ_mem (fun i hi ↦ alphaRegularDistSet_valid (hμ_mem i hi))
      fun p hp ↦ by simpa [Finset.card_fin] using hB p hp
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.2 he1
  have h1ε_ge : 1 - Real.exp (-1) ≤ 1 - ε := sub_le_sub_left hε_le_exp 1
  have hterm_le : 1 / (1 - ε) + 1 / (1 - ε) ^ 2 ≤
      1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2 := by gcongr
  have hK_inv : (K : ℝ)⁻¹ ≤ 2 / Real.log qtilde⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hKR_pos hL_pos]; linarith
  calc maximinRatio mechSet (alphaRegularDistSet α 1 {q})
      ≤ (1 / (1 - ε) + 1 / (1 - ε) ^ 2) * (K : ℝ)⁻¹ := hmax_le.trans_eq (div_eq_mul_inv _ _)
    _ ≤ (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2) * (2 / Real.log qtilde⁻¹) :=
        mul_le_mul hterm_le hK_inv (inv_nonneg.2 hKR_pos.le) (by positivity)
    _ = (2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2)) /
          ((1 - α) * Real.log q⁻¹) := by rw [← hL_eq]; ring

/-- Uniform upper bound on the maximin competitive ratio for `α`-strongly regular distributions
for every `α ∈ [0, 1)` and `q ∈ (0, 1)`. -/
theorem maximinRatio_alphaRegular_upper_small_q {α w q : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hw : 0 < w) (hq : q ∈ Set.Ioo 0 1) :
    maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤
      (2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2)) /
        ((1 - α) * Real.log q⁻¹) := by
  have hq0 : 0 < q := hq.1
  have hq1 : q < 1 := hq.2
  have h1a : 0 < 1 - α := sub_pos.2 hα.2
  rw [maximinRatio_scale_mechSet hw {q}]
  rcases le_or_gt (q ^ (1 - α)) (Real.exp (-1)) with hqe | heq
  · exact alphaRegular_small_q_upper_unit_ge hα.1 hα.2 hq0 hq1 hqe
  · have hqt0 : 0 < q ^ (1 - α) := Real.rpow_pos_of_pos hq0 _
    have hqt1 : q ^ (1 - α) < 1 := Real.rpow_lt_one hq0.le hq1 h1a
    have hL_pos : 0 < (1 - α) * Real.log q⁻¹ := mul_pos h1a (log_inv_pos_of_mem_Ioo hq0 hq1)
    have hL_lt1 : (1 - α) * Real.log q⁻¹ < 1 := by
      have hlog_eq : Real.log (q ^ (1 - α))⁻¹ = (1 - α) * Real.log q⁻¹ := by
        rw [Real.log_inv, Real.log_inv, Real.log_rpow hq0]; ring
      rw [← hlog_eq, Real.log_inv, neg_lt, ← Real.exp_lt_exp, Real.exp_log hqt0]; exact heq
    have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
    have hconst : 1 ≤ 2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2) := by
      have h1 : 1 ≤ 1 / (1 - Real.exp (-1)) :=
        (one_le_div h1e_pos).2 (by linarith [Real.exp_pos (-1)])
      nlinarith [div_nonneg zero_le_one (sq_nonneg (1 - Real.exp (-1)))]
    exact (maximinRatio_alphaRegularDistSet_le_one hα.2.le zero_lt_one hq0 hq1).trans
      (((one_le_div hL_pos).2 hL_lt1.le).trans (div_le_div_of_nonneg_right hconst hL_pos.le))

/-- Uniform `Θ_α(1 / log(q⁻¹))` bounds for `α`-strongly regular distributions for every fixed
`α ∈ [0, 1)` across all `w > 0` and `q ∈ (0, 2/5)`. -/
theorem alphaRegular_small_q_bounds_uniform {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w > 0, ∀ q ∈ Set.Ioo 0 (2 / 5 : ℝ),
      c₁ / Real.log q⁻¹ ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) ∧
        maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ c₂ / Real.log q⁻¹ := by
  have h1a : 0 < 1 - α := sub_pos.2 hα.2
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  refine ⟨Real.log (25 / 16), Real.log_pos (by norm_num),
    (2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2)) / (1 - α), by positivity,
    fun w hw q hq ↦ ?_⟩
  refine ⟨maximinRatio_alphaRegular_zero_lower_small_q ⟨hα.1, hα.2.le⟩ hw hq, ?_⟩
  simpa [div_div] using maximinRatio_alphaRegular_upper_small_q hα hw ⟨hq.1, by linarith [hq.2]⟩

/-- Uniform upper bound on the maximin competitive ratio for regular distributions (`α = 0`)
when `q ∈ (0, 2/5)`. -/
theorem maximinRatio_regular_upper_small_q {w q : ℝ} (hw : 0 < w)
    (hq : q ∈ Set.Ioo 0 (2 / 5 : ℝ)) :
    maximinRatio mechSet (alphaRegularDistSet 0 w {q}) ≤
      (2 * (1 / (1 - Real.exp (-1)) + 1 / (1 - Real.exp (-1)) ^ 2)) / Real.log q⁻¹ := by
  simpa using maximinRatio_alphaRegular_upper_small_q ⟨le_rfl, zero_lt_one⟩ hw
    ⟨hq.1, by linarith [hq.2]⟩

/-- Uniform `Θ(1 / log(q⁻¹))` bounds for regular distributions (`α = 0`, `q ∈ (0, 2/5)`). -/
theorem regular_small_q_bounds_uniform :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w > 0, ∀ q ∈ Set.Ioo 0 (2 / 5 : ℝ),
      c₁ / Real.log q⁻¹ ≤ maximinRatio mechSet (alphaRegularDistSet 0 w {q}) ∧
        maximinRatio mechSet (alphaRegularDistSet 0 w {q}) ≤ c₂ / Real.log q⁻¹ := by
  simpa using alphaRegular_small_q_bounds_uniform ⟨le_rfl, zero_lt_one⟩

/-- Stronger small-`q` lower bound `(1 / 2) / log(1 + log(q⁻¹))` for MHR distributions (`α = 1`,
`q ∈ (0, exp(-1))`), showing a strictly slower convergence rate than `1 / log(q⁻¹)`. -/
theorem maximinRatio_mhr_lower_small_q {q w : ℝ} (hq : q ∈ Set.Ioo 0 (Real.exp (-1)))
    (hw : 0 < w) :
    (1 / 2 : ℝ) / Real.log (1 + Real.log q⁻¹) ≤
      maximinRatio mechSet (alphaRegularDistSet 1 w {q}) := by
  have hq0 := hq.1; have hqe := hq.2
  have hq1 : q < 1 := hqe.trans (Real.exp_lt_one_iff.2 (by norm_num))
  set L : ℝ := Real.log q⁻¹
  have hL_gt1 : 1 < L := by
    dsimp [L]; rw [Real.log_inv, lt_neg, ← Real.exp_lt_exp, Real.exp_log hq0]; exact hqe
  have hL0 : 0 < L := zero_lt_one.trans hL_gt1
  set a : ℝ := (1 + L)⁻¹
  have ha0 : 0 < a := inv_pos.2 (by linarith)
  have ha1 : a < 1 := (inv_lt_one₀ (by linarith)).2 (by linarith)
  have hlog_pos : 0 < Real.log (1 + L) := Real.log_pos (by linarith)
  rw [maximinRatio_scale_mechSet hw {q}]
  have hΨ : invScaleMeasure a ∈ mechSet := invScaleMeasure_mem_mechSet ha0 ha1
  refine le_maximinRatio_of_le_worstCaseRatio_reduced hΨ zero_le_one le_rfl zero_lt_one hq0 hq1 ?_
  rw [le_worstCaseRatio_reducedDistSet_iff hΨ zero_le_one le_rfl zero_lt_one hq0 hq1]
  constructor
  · intro r hrl hr1
    have har : a ≤ r := by
      dsimp [a, L]
      rwa [rLower_def, gammaAlphaInv_one_eq, ← Real.log_inv, one_div, add_comm] at hrl
    have hr0 : 0 < r := ha0.trans_le har
    rw [setIntegral_invScaleMeasure_Ico_id ha0 har hr1.le ha1,
      setIntegral_invScaleMeasure_Icc_mul ha0 har hr1.le ha1, inv_inv]
    set β : ℝ := L / (1 - r)
    have hβ : 0 < β := div_pos hL0 (sub_pos.2 hr1)
    have hcongr : ∫ u in r..1, condSurvivalH 1 u r 1 1 q =
        ∫ u in r..1, Real.exp (-β * (u - r)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hr1.le] at hu
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · simp
        · rw [condSurvivalH_of_gt hlt hq0, one_mul, div_one, gammaAlphaInv_one_eq,
            gammaAlpha_one, ← Real.log_inv]; congr 1; dsimp [β, L]; ring
    have hftc : ∫ u in r..1, Real.exp (-β * (u - r)) = (1 - r) * (1 - q) / L := by
      have hderiv : ∀ u ∈ Set.uIcc r 1,
          HasDerivAt (fun t ↦ -(Real.exp (-β * (t - r)) / β)) (Real.exp (-β * (u - r))) u := by
        intro u _
        have hlin : HasDerivAt (fun t ↦ -β * (t - r)) (-β) u := by
          simpa using ((hasDerivAt_id u).sub_const r).const_mul (-β)
        refine ((hlin.exp.div_const β).neg).congr_deriv ?_; field_simp [hβ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) r 1),
        show -β * (1 - r) = -L by dsimp [β]; field_simp [(sub_pos.2 hr1).ne'],
        show Real.exp (-L) = q by dsimp [L]; rw [Real.log_inv, neg_neg, Real.exp_log hq0],
        sub_self, mul_zero, Real.exp_zero, sub_neg_eq_add, neg_add_eq_sub, ← sub_div,
        div_eq_mul_inv, show β⁻¹ = (1 - r) / L by dsimp [β]; rw [inv_div]]; ring
    rw [hcongr, hftc]
    have hqL_le : q * (1 + L) ≤ 1 := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hq0)
      calc q * (1 + L) ≤ q * q⁻¹ := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) hq0.le
      _ = 1 := mul_inv_cancel₀ hq0.ne'
    have hid : (r - a) + (1 - r) * (1 - q) / L - r * (L / (1 + L)) =
        (1 - r) * (1 - q * (1 + L)) / (L * (1 + L)) := by
      dsimp [a]; field_simp [hL0.ne', (show (0 : ℝ) < 1 + L by linarith).ne']; ring
    have hnum_ge : r * (L / (1 + L)) ≤ (r - a) + (1 - r) * (1 - q) / L := by
      linarith [div_nonneg (mul_nonneg (sub_pos.2 hr1).le (sub_nonneg.2 hqL_le))
        (by positivity : (0 : ℝ) ≤ L * (1 + L))]
    calc (1 / 2 : ℝ) / Real.log (1 + L) ≤ (L / (1 + L)) / Real.log (1 + L) :=
          div_le_div_of_nonneg_right ((div_le_div_iff₀ zero_lt_two (by linarith)).2 (by linarith))
            hlog_pos.le
      _ = (1 / r) * (r * (L / (1 + L)) / Real.log (1 + L)) := by
          field_simp [hr0.ne', hlog_pos.ne']
      _ ≤ (1 / r) * (((r - a) + (1 - r) * (1 - q) / L) / Real.log (1 + L)) := by gcongr
      _ = (1 / r) * ((r - a) / Real.log (1 + L) +
            (1 / Real.log (1 + L)) * ((1 - r) * (1 - q) / L)) := by ring
  · intro r hr1 hru
    rw [rUpper_of_pos zero_lt_one, one_mul, gammaAlphaInv_one_eq, ← Real.log_inv,
      WithTop.coe_le_coe] at hru
    change r ≤ 1 / L at hru
    linarith [(div_lt_one hL0).2 hL_gt1]

/-- Refutation of a uniform `O(1 / log(q⁻¹))` upper bound across `q ∈ (0, 2/5)` for MHR
distributions (`α = 1`). -/
theorem not_exists_mhr_small_q_upper_inv_log :
    ¬ ∃ c₂ > 0, ∀ w > 0, ∀ q ∈ Set.Ioo 0 (2 / 5 : ℝ),
      maximinRatio mechSet (alphaRegularDistSet 1 w {q}) ≤ c₂ / Real.log q⁻¹ := by
  rintro ⟨c₂, hc₂, hbound⟩
  set s : ℝ := 4 * c₂ + 2
  have hexp_ge : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg (by positivity) 3
  set t : ℝ := Real.exp s - 1
  have ht_gt_2cs : 2 * c₂ * s < t := by
    have : 2 * c₂ * s < s ^ 2 / 2 := by nlinarith
    linarith
  set q : ℝ := Real.exp (-t)
  have hqe : q < Real.exp (-1) := Real.exp_lt_exp.2 (by nlinarith)
  have he25 : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have hlow := maximinRatio_mhr_lower_small_q ⟨Real.exp_pos _, hqe⟩ zero_lt_one
  have hupp := hbound 1 zero_lt_one q ⟨Real.exp_pos _, hqe.trans he25⟩
  have hlogq : Real.log q⁻¹ = t := by dsimp [q]; rw [← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog1t : Real.log (1 + t) = s := by dsimp [t]; rw [add_sub_cancel, Real.log_exp]
  rw [hlogq, hlog1t] at hlow; rw [hlogq] at hupp
  have hle : (1 / 2 : ℝ) / s ≤ c₂ / t := hlow.trans hupp
  rw [div_le_div_iff₀ (by linarith) (by nlinarith)] at hle; linarith

/-- Asymptotic small-`q` bounds: for any `q ∈ (0, 2/5)`, `α ∈ [0, 1]`, and `w > 0`, there exist
`c₁, c₂ > 0` with `c₁ / log(q⁻¹) ≤ R(P, F_α(w, {q})) ≤ c₂ / log(q⁻¹)`. -/
theorem maximinRatio_small_q_bounds :
    ∀ q ∈ Set.Ioo 0 (2 / 5 : ℝ), ∀ α ∈ Set.Icc 0 1, ∀ w > 0,
      ∃ c₁ > 0, ∃ c₂ > 0,
        c₁ / Real.log q⁻¹ ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) ∧
          maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ c₂ / Real.log q⁻¹ := by
  intro q hq α hα w hw
  rcases lt_or_eq_of_le hα.2 with hα1 | rfl
  · obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := alphaRegular_small_q_bounds_uniform ⟨hα.1, hα1⟩
    exact ⟨c₁, hc₁, c₂, hc₂, h w hw q hq⟩
  · have hq1 : q < 1 := by linarith [hq.2]
    have hL : 0 < Real.log q⁻¹ := log_inv_pos_of_mem_Ioo hq.1 hq1
    refine ⟨Real.log (25 / 16), Real.log_pos (by norm_num), Real.log q⁻¹, hL,
      maximinRatio_alphaRegular_zero_lower_small_q hα hw hq, ?_⟩
    rw [div_self hL.ne']
    exact maximinRatio_alphaRegularDistSet_le_one le_rfl hw hq.1 hq1

/-! ### Large-$q$ asymptotic bounds (`lem:qonebounds`) -/

private def largeQLowerDens (q b u : ℝ) : ℝ := b / (u * (1 + (q⁻¹ - 1) * u))

private lemma largeQLowerDens_def (q b u : ℝ) :
    largeQLowerDens q b u = b / (u * (1 + (q⁻¹ - 1) * u)) := rfl

private def largeQLowerTail (q b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 1)).withDensity (fun u ↦ ENNReal.ofReal (largeQLowerDens q b u))

private lemma largeQLowerTail_def (q b : ℝ) : largeQLowerTail q b =
    (volume.restrict (Set.Ioi 1)).withDensity
      (fun u ↦ ENNReal.ofReal (largeQLowerDens q b u)) := rfl

private def largeQLowerMeasure (q a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac 1 + largeQLowerTail q b

private lemma largeQLowerMeasure_def (q a b : ℝ) :
    largeQLowerMeasure q a b = ENNReal.ofReal a • Measure.dirac 1 + largeQLowerTail q b := rfl

private lemma largeQLowerTail_integral_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun u : ℝ ↦ (u * (1 + (q⁻¹ - 1) * u))⁻¹) (Set.Ioi 1) volume ∧
      ∫ u in Set.Ioi 1, (u * (1 + (q⁻¹ - 1) * u))⁻¹ ∂volume = Real.log (1 / (1 - q)) := by
  have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  let g : ℝ → ℝ := fun u ↦ Real.log (u / (1 + (q⁻¹ - 1) * u))
  have hg_cont : ContinuousWithinAt g (Set.Ici 1) 1 := ((Real.continuousAt_log
    (div_pos zero_lt_one (by linarith)).ne').comp (f := fun u : ℝ ↦ u / (1 + (q⁻¹ - 1) * u))
    (continuousAt_id.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by linarith))).continuousWithinAt
  have hg_deriv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivAt g ((u * (1 + (q⁻¹ - 1) * u))⁻¹) u := by
    intro u hu
    have hu0 := zero_lt_one.trans hu
    have hden0 : 0 < 1 + (q⁻¹ - 1) * u := by linarith [mul_nonneg hqinv.le hu0.le]
    have hev : g =ᶠ[nhds u] fun t ↦ Real.log t - Real.log (1 + (q⁻¹ - 1) * t) :=
      eventually_nhds_iff.2 ⟨Set.Ioi 1, fun t ht ↦ Real.log_div (zero_lt_one.trans ht).ne'
        (by linarith [mul_nonneg hqinv.le (zero_lt_one.trans ht).le]), isOpen_Ioi, hu⟩
    have hlin : HasDerivAt (fun t ↦ 1 + (q⁻¹ - 1) * t) (q⁻¹ - 1) u := by
      simpa using ((hasDerivAt_id u).const_mul (q⁻¹ - 1)).const_add 1
    refine (((Real.hasDerivAt_log hu0.ne').sub (hlin.log hden0.ne')).congr_deriv (by
      field_simp [hu0.ne', hden0.ne']; ring)).congr_of_eventuallyEq hev
  have hg_nn : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ (u * (1 + (q⁻¹ - 1) * u))⁻¹ := fun u hu ↦
    inv_nonneg.2 (mul_nonneg (zero_lt_one.trans hu).le
      (by linarith [mul_nonneg hqinv.le (zero_lt_one.trans hu).le]))
  have hg_lim : Tendsto g atTop (nhds (Real.log (q / (1 - q)))) := by
    have hinv_lim : Tendsto (fun u : ℝ ↦ (u⁻¹ + (q⁻¹ - 1))⁻¹) atTop (nhds (q⁻¹ - 1)⁻¹) :=
      (continuousAt_inv₀ hqinv.ne').tendsto.comp
        (by simpa using tendsto_inv_atTop_zero.add_const (q⁻¹ - 1))
    refine (Real.continuousAt_log (div_pos hq0 h1q).ne').tendsto.comp ?_
    rw [← show (q⁻¹ - 1)⁻¹ = q / (1 - q) by field_simp [hq0.ne', h1q.ne']]
    exact hinv_lim.congr' (eventually_atTop.2 ⟨1, fun u hu ↦ by
      field_simp [(zero_lt_one.trans_le hu).ne']⟩)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv hg_nn hg_lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv hg_nn hg_lim,
    show g 1 = Real.log q by
      dsimp [g]; rw [show (1 : ℝ) / (1 + (q⁻¹ - 1) * 1) = q by field_simp [hq0.ne']; ring],
    ← Real.log_div (div_pos hq0 h1q).ne' hq0.ne']
  congr 1; field_simp [hq0.ne', h1q.ne']

private lemma largeQLowerMeasure_mem_mechSet {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b * Real.log (1 / (1 - q)) = 1) :
    largeQLowerMeasure q a b ∈ mechSet := by
  have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  obtain ⟨hint_inv, heq_inv⟩ := largeQLowerTail_integral_inv hq0 hq1
  have hdens_eq : largeQLowerDens q b = fun u ↦ b * (u * (1 + (q⁻¹ - 1) * u))⁻¹ := by
    ext u; rw [largeQLowerDens_def, div_eq_mul_inv]
  have hnn_b : 0 ≤ᵐ[volume.restrict (Set.Ioi 1)] largeQLowerDens q b :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
      rw [largeQLowerDens_def]; exact div_nonneg hb0 (mul_nonneg (zero_lt_one.trans hu).le
        (by linarith [mul_nonneg hqinv.le (zero_lt_one.trans hu).le]))
  have htail_univ :
      largeQLowerTail q b Set.univ = ENNReal.ofReal (b * Real.log (1 / (1 - q))) := by
    rw [largeQLowerTail_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (by rw [hdens_eq]; exact hint_inv.const_mul b) hnn_b,
      hdens_eq, integral_const_mul, heq_inv]
  have hprob : IsProbabilityMeasure (largeQLowerMeasure q a b) := ⟨by
    rw [largeQLowerMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      htail_univ, ← ENNReal.ofReal_add ha0 (mul_nonneg hb0 (Real.log_pos
        ((one_lt_div (sub_pos.2 hq1)).2 (by linarith))).le), hab, ENNReal.ofReal_one]⟩
  have hIio : largeQLowerMeasure q a b (Set.Iio 0) = 0 := by
    have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioi 1 = ∅ :=
      (Set.disjoint_left.2 fun _ h1 h2 ↦
        (Set.mem_Iio.1 h1).not_gt (zero_lt_one.trans (Set.mem_Ioi.1 h2))).inter_eq
    rw [largeQLowerMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by simp), mul_zero,
      zero_add, largeQLowerTail_def, withDensity_apply _ measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hdisj, Measure.restrict_empty,
      lintegral_zero_measure]
  exact ⟨hprob, hIio⟩

private lemma regular_large_q_lower_mid {q : ℝ} (hq : q ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ)) :
    (1 / 4 * Real.log 2) / Real.log (1 / (1 - q)) ≤
      maximinRatio mechSet (alphaRegularDistSet 0 1 {q}) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hq1 : q < 1 := by linarith [hq.2]
  have hlog2 : Real.log 2 < Real.log (1 / (1 - q)) :=
    Real.log_lt_log zero_lt_two ((lt_div_iff₀ (sub_pos.2 hq1)).2 (by linarith [hq.1]))
  have hΨ : Measure.dirac (1 : ℝ) ∈ mechSet := dirac_mem_mechSet zero_le_one
  have h14 : (1 / 4 : ℝ) ≤ maximinRatio mechSet (alphaRegularDistSet 0 1 {q}) := by
    refine le_maximinRatio_of_le_worstCaseRatio_reduced
      hΨ le_rfl zero_le_one zero_lt_one hq0 hq1 ?_
    rw [le_worstCaseRatio_reducedDistSet_iff hΨ le_rfl zero_le_one zero_lt_one hq0 hq1]
    constructor
    · intro r hrl hr1
      rw [rLower_zero_eq hq0] at hrl
      have hr0 := hq0.trans_le hrl
      have h1 : ∫ u in Set.Ico 0 r, u ∂Measure.dirac 1 = 0 := setIntegral_measure_zero _ (by
        rw [Measure.dirac_apply' _ measurableSet_Ico,
          Set.indicator_of_notMem (show (1 : ℝ) ∉ Set.Ico 0 r from fun h ↦ hr1.not_gt h.2)])
      have h2 : ∫ u in Set.Icc r 1, u * condSurvivalH 0 u r 1 1 q ∂Measure.dirac 1 = q := by
        rw [← integral_indicator measurableSet_Icc, integral_dirac,
          Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc r 1 from ⟨hr1.le, le_rfl⟩), one_mul,
          condSurvivalH_right hr1 zero_lt_one hq0]
      have hqr_ge : 1 / 2 ≤ (1 / r) * q := by
        rw [one_div_mul_eq_div, le_div_iff₀ hr0]; linarith [hq.1]
      rw [h1, h2, zero_add]; linarith
    · intro r hr1 _
      have hr0 := zero_lt_one.trans_le hr1
      have h1 : ∫ u in Set.Icc 0 r, u * condSurvivalH 0 u 0 1 1 q ∂Measure.dirac 1 = q := by
        rw [← integral_indicator measurableSet_Icc, integral_dirac,
          Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc 0 r from ⟨zero_le_one, hr1⟩), one_mul,
          condSurvivalH_right zero_lt_one zero_lt_one hq0]
      have hden : 0 < 1 + (q⁻¹ - 1) * r := by
        linarith [mul_nonneg (sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)).le hr0.le]
      rw [h1, condSurvivalH_zero_one_zero_eq hq0 hq1 hr0.le,
        show (1 / (r * (1 + (q⁻¹ - 1) * r)⁻¹)) * q = q / r + (1 - q) by
          field_simp [hr0.ne', hden.ne', hq0.ne']]
      linarith [div_nonneg hq0.le hr0.le, hq.2]
  calc (1 / 4 * Real.log 2) / Real.log (1 / (1 - q)) ≤ (1 / 4 * Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
          (Real.log_pos one_lt_two) hlog2.le
    _ = 1 / 4 := by field_simp [(Real.log_pos one_lt_two).ne']
    _ ≤ maximinRatio mechSet (alphaRegularDistSet 0 1 {q}) := h14

private lemma regular_large_q_lower_high {q : ℝ} (hq : q ∈ Set.Ico (3 / 4 : ℝ) 1) :
    (9 / 32 : ℝ) / Real.log (1 / (1 - q)) ≤
      maximinRatio mechSet (alphaRegularDistSet 0 1 {q}) := by
  have hq34 := hq.1; have hq1 := hq.2; have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hqinv : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  set L : ℝ := Real.log (1 / (1 - q))
  have hL_gt1 : 1 < L := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      ((lt_div_iff₀ h1q).2 (by nlinarith [Real.exp_one_lt_d9]))
  have hL0 : 0 < L := zero_lt_one.trans hL_gt1
  set D : ℝ := 2 * (q - 1 / 2) * L + q
  have h2qL : 0 < 2 * (q - 1 / 2) * L := mul_pos (by linarith) hL0
  have hD_pos : 0 < D := by dsimp [D]; linarith
  set a : ℝ := q / D; set b : ℝ := (1 - a) / L
  have ha0 : 0 ≤ a := div_nonneg hq0.le hD_pos.le
  have ha_le1 : a ≤ 1 := (div_le_one hD_pos).2 (by dsimp [D]; linarith)
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.2 ha_le1) hL0.le
  have hab : a + b * L = 1 := by dsimp [b]; field_simp [hL0.ne']; ring
  have hab_diff : 0 < a - b := by
    rw [show a - b = (1 - q) / D by
      dsimp [a, b]; field_simp [hD_pos.ne', hL0.ne']; dsimp [D]; ring]
    exact div_pos h1q hD_pos
  have haq_id : (a - b) * (1 - q) + b = a * q := by
    dsimp [a, b]; field_simp [hD_pos.ne', hL0.ne']; dsimp [D]; ring
  have h932 : 9 / 32 / L ≤ a * q := calc
    (9 / 32 : ℝ) / L = (9 / 16) / (2 * L) := by ring
    _ ≤ q ^ 2 / D := div_le_div₀ (sq_nonneg q) (by nlinarith) hD_pos (by dsimp [D]; nlinarith)
    _ = a * q := by dsimp [a]; ring
  have hΨ : largeQLowerMeasure q a b ∈ mechSet :=
    largeQLowerMeasure_mem_mechSet hq0 hq1 ha0 hb0 hab
  have htail_null : ∀ s : Set ℝ, Disjoint s (Set.Ioi 1) → (largeQLowerTail q b) s = 0 := by
    intro s hdisj; rw [largeQLowerTail_def]
    refine measure_mono_null hdisj.subset_compl_right ?_
    rw [withDensity_apply _ measurableSet_Ioi.compl, Measure.restrict_restrict
      measurableSet_Ioi.compl, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  refine le_maximinRatio_of_le_worstCaseRatio_reduced hΨ le_rfl zero_le_one zero_lt_one hq0 hq1 ?_
  rw [le_worstCaseRatio_reducedDistSet_iff hΨ le_rfl zero_le_one zero_lt_one hq0 hq1]
  constructor
  · intro r hrl hr1
    rw [rLower_zero_eq hq0] at hrl
    have hr0 : 0 < r := hq0.trans_le hrl
    have hIco_zero : largeQLowerMeasure q a b (Set.Ico 0 r) = 0 := by
      rw [largeQLowerMeasure_def, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Ico,
        Set.indicator_of_notMem (show (1 : ℝ) ∉ Set.Ico 0 r from fun h ↦ hr1.not_gt h.2),
        mul_zero, zero_add]
      exact htail_null _ (Set.disjoint_left.2 fun u hu1 hu2 ↦ (hu1.2.trans hr1).not_gt hu2)
    have hres_eq : (largeQLowerMeasure q a b).restrict (Set.Icc r 1) =
        (ENNReal.ofReal a • Measure.dirac 1).restrict (Set.Icc r 1) := by
      have ht := htail_null (Set.Icc r 1) (Set.disjoint_left.2 fun u hu1 hu2 ↦ hu1.2.not_gt hu2)
      rw [largeQLowerMeasure_def, Measure.restrict_add, Measure.restrict_eq_zero.2 ht, add_zero]
    have hIcc_int : ∫ u in Set.Icc r 1,
        u * condSurvivalH 0 u r 1 1 q ∂(largeQLowerMeasure q a b) = a * q := by
      rw [hres_eq, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha0]
      change a * ∫ u in Set.Icc r 1, u * condSurvivalH 0 u r 1 1 q ∂(Measure.dirac 1) = a * q
      rw [← integral_indicator measurableSet_Icc, integral_dirac,
        Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc r 1 from ⟨hr1.le, le_rfl⟩),
        one_mul, condSurvivalH_right hr1 zero_lt_one hq0]
    have hdiv_ge : a * q ≤ (1 / r) * (a * q) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hr0]
      exact mul_le_of_le_one_right (mul_nonneg ha0 hq0.le) hr1.le
    rw [setIntegral_measure_zero _ hIco_zero, hIcc_int, zero_add]; exact h932.trans hdiv_ge
  · intro r hr1 _
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hmeas_dens : Measurable (fun u ↦ ENNReal.ofReal (largeQLowerDens q b u)) := by
      simp only [largeQLowerDens_def]
      exact ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.mul
        (measurable_const.add (measurable_const.mul measurable_id))))
    let φ : ℝ → ℝ := fun u ↦ u * condSurvivalH 0 u 0 1 1 q
    have hφ_eq : ∀ u ≥ 0, φ u = u / (1 + (q⁻¹ - 1) * u) := fun u hu ↦ by
      dsimp [φ]; rw [condSurvivalH_zero_one_zero_eq hq0 hq1 hu, div_eq_mul_inv]
    have hφ_meas : Measurable φ := measurable_id.mul (by
      rw [show (fun u ↦ condSurvivalH 0 u 0 1 1 q) =
          fun u ↦ if u ≤ 0 then 1 else (1 + (q⁻¹ - 1) * u)⁻¹ from funext fun u ↦ by
        by_cases hu : u ≤ 0; · simp [hu]
        · exact (condSurvivalH_zero_one_zero_eq hq0 hq1 (not_le.1 hu).le).trans (by simp [hu])]
      exact Measurable.ite measurableSet_Iic measurable_const
        (measurable_const.add (measurable_const.mul measurable_id)).inv)
    have hφ_bound : ∀ u ≥ 0, 0 ≤ φ u ∧ φ u ≤ q / (1 - q) := fun u hu ↦ by
      rw [hφ_eq u hu]
      have hden : 0 < 1 + (q⁻¹ - 1) * u := by linarith [mul_nonneg hqinv.le hu]
      refine ⟨div_nonneg hu hden.le, (div_le_div_iff₀ hden h1q).2 ?_⟩
      rw [show q * (1 + (q⁻¹ - 1) * u) = q + (1 - q) * u by field_simp [hq0.ne']]; nlinarith
    have hprob_tail : IsFiniteMeasure (largeQLowerTail q b) := ⟨by
      have := hΨ.1
      exact (show largeQLowerTail q b Set.univ ≤ largeQLowerMeasure q a b Set.univ by
        rw [largeQLowerMeasure_def, add_apply]; exact le_add_self).trans_lt (by simp)⟩
    have hint_sum : ∫ u in Set.Icc 0 r, φ u ∂(largeQLowerMeasure q a b) =
        (∫ u in Set.Icc 0 r, φ u ∂(ENNReal.ofReal a • Measure.dirac 1)) +
        (∫ u in Set.Icc 0 r, φ u ∂(largeQLowerTail q b)) := by
      rw [largeQLowerMeasure_def, Measure.restrict_add]
      exact integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).integrableOn
        (Integrable.of_bound hφ_meas.aestronglyMeasurable (q / (1 - q))
          (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦
            (Real.norm_of_nonneg (hφ_bound u hu.1).1).trans_le (hφ_bound u hu.1).2))
    have hI1 : ∫ u in Set.Icc 0 r, φ u ∂(ENNReal.ofReal a • Measure.dirac 1) = a * q := by
      rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha0]
      change a * ∫ u in Set.Icc 0 r, φ u ∂(Measure.dirac 1) = a * q
      rw [← integral_indicator measurableSet_Icc, integral_dirac,
        Set.indicator_of_mem (show (1 : ℝ) ∈ Set.Icc 0 r from ⟨zero_le_one, hr1⟩)]
      dsimp [φ]; rw [one_mul, condSurvivalH_right zero_lt_one zero_lt_one hq0]
    have hI2 : ∫ u in Set.Icc 0 r, φ u ∂(largeQLowerTail q b) =
        b * (r * condSurvivalH 0 r 0 1 1 q - q) := by
      rw [largeQLowerTail_def, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_dens
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) φ measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, show Set.Icc 0 r ∩ Set.Ioi 1 = Set.Ioc 1 r by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨zero_le_one.trans h1.le, h2⟩, h1⟩⟩]
      have hcongr :
          ∫ u in Set.Ioc 1 r, (ENNReal.ofReal (largeQLowerDens q b u)).toReal • φ u ∂volume =
          ∫ u in Set.Ioc 1 r, b / (1 + (q⁻¹ - 1) * u) ^ 2 ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          have hu0 := zero_lt_one.trans hu.1
          have hden0 : 0 < 1 + (q⁻¹ - 1) * u := by linarith [mul_nonneg hqinv.le hu0.le]
          rw [smul_eq_mul, ENNReal.toReal_ofReal (by
            rw [largeQLowerDens_def]; exact div_nonneg hb0 (mul_nonneg hu0.le hden0.le)),
            largeQLowerDens_def, hφ_eq u hu0.le]; field_simp [hu0.ne', hden0.ne']
      have hcont : ContinuousOn (fun u : ℝ ↦ b / (1 + (q⁻¹ - 1) * u) ^ 2) (Set.Icc 1 r) :=
        fun u hu ↦ continuousWithinAt_const.div (((continuous_const.add
          (continuous_const.mul continuous_id)).pow 2).continuousWithinAt)
          (pow_ne_zero 2 (by linarith [mul_nonneg hqinv.le (zero_le_one.trans hu.1)]))
      have hftc : ∫ u in (1 : ℝ)..r, b / (1 + (q⁻¹ - 1) * u) ^ 2 =
          b * (r / (1 + (q⁻¹ - 1) * r)) - b * ((1 : ℝ) / (1 + (q⁻¹ - 1) * 1)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t ↦ b * (t / (1 + (q⁻¹ - 1) * t))) (fun u hu ↦ ?_)
          (hcont.mono (by rw [Set.uIcc_of_le hr1])).intervalIntegrable
        rw [Set.uIcc_of_le hr1] at hu
        have hden0 : 0 < 1 + (q⁻¹ - 1) * u := by
          linarith [mul_nonneg hqinv.le (zero_le_one.trans hu.1)]
        have hlin : HasDerivAt (fun t ↦ 1 + (q⁻¹ - 1) * t) (q⁻¹ - 1) u := by
          simpa using ((hasDerivAt_id u).const_mul (q⁻¹ - 1)).const_add 1
        refine (((hasDerivAt_id u : HasDerivAt (fun t : ℝ ↦ t) 1 u).div hlin
          hden0.ne').const_mul b).congr_deriv (by field_simp [hden0.ne']; simp)
      rw [hcongr, ← intervalIntegral.integral_of_le hr1, hftc, ← hφ_eq r hr0.le,
        show (1 : ℝ) / (1 + (q⁻¹ - 1) * 1) = q by field_simp [hq0.ne']; ring]; dsimp [φ]; ring
    change (9 / 32 : ℝ) / L ≤ (1 / (r * condSurvivalH 0 r 0 1 1 q)) *
      ∫ u in Set.Icc 0 r, φ u ∂(largeQLowerMeasure q a b)
    rw [hint_sum, hI1, hI2]
    have hrev_pos : 0 < r * condSurvivalH 0 r 0 1 1 q :=
      mul_pos hr0 (condSurvivalH_pos zero_le_one zero_lt_one zero_lt_one hq0 hq1.le)
    have hinv_ge : (1 - q) / q ≤ 1 / (r * condSurvivalH 0 r 0 1 1 q) := by
      rw [show (1 - q) / q = 1 / (q / (1 - q)) by field_simp [hq0.ne', h1q.ne']]
      exact one_div_le_one_div_of_le hrev_pos (hφ_bound r hr0.le).2
    have hterm1 : (a - b) * (1 - q) ≤ (1 / (r * condSurvivalH 0 r 0 1 1 q)) * (q * (a - b)) :=
      (by field_simp [hq0.ne'] : (a - b) * (1 - q) = ((1 - q) / q) * (q * (a - b))).trans_le
        (mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg hq0.le hab_diff.le))
    have hterm2 : (1 / (r * condSurvivalH 0 r 0 1 1 q)) *
        (b * (r * condSurvivalH 0 r 0 1 1 q)) = b := by
      rw [mul_left_comm, one_div_mul_cancel hrev_pos.ne', mul_one]
    rw [show a * q + b * (r * condSurvivalH 0 r 0 1 1 q - q) =
      q * (a - b) + b * (r * condSurvivalH 0 r 0 1 1 q) by ring, mul_add]
    linarith

/-- Uniform large-`q` lower bound `((1 / 4) * Real.log 2) / Real.log (1 / (1 - q))` for regular
distributions (`α = 0`) and `q ∈ (1/2, 1)`. -/
theorem maximinRatio_regular_lower_large_q {w q : ℝ} (hw : 0 < w)
    (hq : q ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (1 / 4 * Real.log 2) / Real.log (1 / (1 - q)) ≤
      maximinRatio mechSet (alphaRegularDistSet 0 w {q}) := by
  have hL : 0 < Real.log (1 / (1 - q)) :=
    Real.log_pos ((one_lt_div (sub_pos.2 hq.2)).2 (by linarith [hq.1]))
  rw [maximinRatio_scale_mechSet hw {q}]
  rcases le_or_gt q (3 / 4 : ℝ) with hq34 | h34q
  · exact regular_large_q_lower_mid ⟨hq.1, hq34⟩
  · have hlog2_lt1 : Real.log 2 < 1 := by
      rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]; linarith [Real.exp_one_gt_d9]
    exact (div_le_div_of_nonneg_right (by linarith : 1 / 4 * Real.log 2 ≤ 9 / 32) hL.le).trans
      (regular_large_q_lower_high ⟨h34q.le, hq.2⟩)

private def largeQUpperDens (L Z r : ℝ) : ℝ := (1 / Z) * (1 / r - L)

private lemma largeQUpperDens_def (L Z r : ℝ) :
    largeQUpperDens L Z r = (1 / Z) * (1 / r - L) := rfl

private def largeQUpperMeasure (L Z : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 1 L⁻¹)).withDensity (fun r ↦ ENNReal.ofReal (largeQUpperDens L Z r))

private lemma largeQUpperMeasure_def (L Z : ℝ) : largeQUpperMeasure L Z =
    (volume.restrict (Set.Ioo 1 L⁻¹)).withDensity
      (fun r ↦ ENNReal.ofReal (largeQUpperDens L Z r)) := rfl

private lemma mhr_large_q_upper_high {q : ℝ} (hq : q ∈ Set.Ico (7 / 8 : ℝ) 1) :
    maximinRatio mechSet (alphaRegularDistSet 1 1 {q}) ≤ 2 / Real.log (1 / (1 - q)) := by
  have hq78 := hq.1; have hq1 := hq.2; have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  set L : ℝ := -Real.log q
  have hL_pos : 0 < L := neg_pos.2 (Real.log_neg hq0 hq1)
  have hqL_le : q * L ≤ 1 - q := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hq0); rw [Real.log_inv] at hlog
    exact (mul_le_mul_of_nonneg_left hlog hq0.le).trans_eq (by field_simp [hq0.ne'])
  have hL_le_17 : L ≤ 1 / 7 := by nlinarith
  have hL_inv_gt1 : 1 < L⁻¹ := (one_lt_inv₀ hL_pos).2 (by linarith)
  have heqL_lt1 : Real.exp 1 * q * L < 1 := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : q * L ≤ 1 / 8) (Real.exp_pos 1).le,
      Real.exp_one_lt_d9]
  have heqL_pos : 0 < Real.exp 1 * q * L := by positivity
  set Z : ℝ := Real.log (1 / (Real.exp 1 * q * L))
  have hZ_pos : 0 < Z := Real.log_pos ((one_lt_div heqL_pos).2 heqL_lt1)
  have hlog_ge2 : 2 ≤ Real.log (1 / (1 - q)) := by
    have hexp2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2)
      (hexp2.le.trans ((le_div_iff₀ h1q).2 (by linarith))))
  have hZ_half : 1 / 2 * Real.log (1 / (1 - q)) ≤ Z := by
    have h1 := Real.log_le_log (div_pos zero_lt_one (mul_pos (Real.exp_pos 1) h1q))
      (div_le_div_of_nonneg_left zero_le_one heqL_pos
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqL_le (Real.exp_pos 1).le))
    rw [show Real.log (1 / (Real.exp 1 * (1 - q))) = Real.log (1 / (1 - q)) - 1 by
      rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' h1q.ne', Real.log_exp,
        one_div, Real.log_inv]; ring] at h1
    linarith
  have hZ_inv_le : 1 / Z ≤ 2 / Real.log (1 / (1 - q)) := by
    rw [div_le_div_iff₀ hZ_pos (by linarith)]; linarith
  let Λ : Measure ℝ := largeQUpperMeasure L Z
  have hcont_dens : ContinuousOn (largeQUpperDens L Z) (Set.Icc 1 L⁻¹) := by
    rw [show largeQUpperDens L Z = fun r ↦ (1 / Z) * (1 / r - L) from
      funext (largeQUpperDens_def L Z)]
    exact fun r hr ↦ continuousWithinAt_const.mul ((continuousWithinAt_const.div
      continuousWithinAt_id (zero_lt_one.trans_le hr.1).ne').sub continuousWithinAt_const)
  have hnn_dens : 0 ≤ᵐ[volume.restrict (Set.Ioo 1 L⁻¹)] largeQUpperDens L Z :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ mul_nonneg
      (div_nonneg zero_le_one hZ_pos.le) (sub_nonneg.2 (by
        rw [one_div]; exact (le_inv_comm₀ (zero_lt_one.trans hr.1) hL_pos).1 hr.2.le))
  have hint_eq : ∫ r in Set.Ioo 1 L⁻¹, largeQUpperDens L Z r ∂volume = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL_inv_gt1.le]
    have hftc : ∫ r in (1 : ℝ)..L⁻¹, largeQUpperDens L Z r =
        (1 / Z) * (Real.log L⁻¹ - L * L⁻¹) - (1 / Z) * (Real.log 1 - L * 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ (1 / Z) * (Real.log r - L * r)) (fun r hr ↦ ?_)
        (hcont_dens.mono (by rw [Set.uIcc_of_le hL_inv_gt1.le])).intervalIntegrable
      rw [Set.uIcc_of_le hL_inv_gt1.le] at hr
      refine (((Real.hasDerivAt_log (zero_lt_one.trans_le hr.1).ne').sub
        ((hasDerivAt_id r).const_mul L)).const_mul (1 / Z)).congr_deriv
        (by rw [largeQUpperDens_def]; simp [one_div])
    have hZ_eq : Z = -Real.log L - 1 + L := by
      dsimp [Z]; rw [one_div, Real.log_inv, Real.log_mul (mul_pos (Real.exp_pos 1) hq0).ne'
        hL_pos.ne', Real.log_mul (Real.exp_pos 1).ne' hq0.ne', Real.log_exp]; dsimp [L]; ring
    rw [hftc, Real.log_inv, Real.log_one, mul_inv_cancel₀ hL_pos.ne', mul_one, zero_sub,
      ← mul_sub, show -Real.log L - 1 - -L = -Real.log L - 1 + L by ring, ← hZ_eq,
      one_div_mul_cancel hZ_pos.ne']
  have hprob_Λ : IsProbabilityMeasure Λ := ⟨by
    dsimp [Λ]; rw [largeQUpperMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
        (hcont_dens.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) hnn_dens, hint_eq,
      ENNReal.ofReal_one]⟩
  let r' : ℝ → ℝ := fun r ↦ if r ∈ Set.Ioo 1 L⁻¹ then r else 1
  have hr'_of_mem : ∀ {r}, r ∈ Set.Ioo 1 L⁻¹ → r' r = r := fun _ ↦ by dsimp [r']; split_ifs; rfl
  have hr'_ge1 : ∀ r, 1 ≤ r' r := fun r ↦ by
    dsimp [r']; split_ifs with h; exacts [h.1.le, le_rfl]
  have hr'_mem : ∀ r, r' r ∈ reducedParamSet 1 1 q := fun r ↦ by
    rw [mem_reducedParamSet_iff]
    refine ⟨(rLower_lt_w zero_lt_one hq0 hq1).le.trans (hr'_ge1 r), Or.inr ?_⟩
    rw [rUpper_of_pos zero_lt_one, one_mul, gammaAlphaInv_one_eq, WithTop.coe_le_coe]
    change r' r ≤ 1 / L; rw [one_div]; dsimp [r']
    split_ifs with h; exacts [h.2.le, hL_inv_gt1.le]
  let μ : ℝ → Measure ℝ := fun r ↦ worstCaseDistF 1 (r' r) 1 q
  have hμF : ∀ᵐ r ∂Λ, μ r ∈ alphaRegularDistSet 1 1 {q} := Eventually.of_forall fun r ↦
    worstCaseDistF_mem_alphaRegularDistSet le_rfl zero_lt_one hq0 hq1 (hr'_mem r)
  have hopt_eq : ∀ r, oracleOpt (μ r) = r' r * Real.exp (-L * r' r) := fun r ↦ by
    dsimp [μ]
    rw [oracleOpt_worstCaseDistF zero_le_one le_rfl zero_lt_one hq0 hq1 (hr'_mem r),
      ite_eq_right_iff.mpr fun h ↦ absurd (hr'_ge1 r) (not_le.2 h), condSurvivalH_zero_one_eq hq0
        (zero_le_one.trans (hr'_ge1 r)), div_one, gammaAlphaInv_one_eq, gammaAlpha_one]
    congr 2; dsimp [L]; ring
  have hsurv_eq : ∀ r p, survival (μ r) p =
      if p ≤ r' r then (if p ≤ 0 then 1 else Real.exp (-L * p)) else 0 := fun r p ↦ by
    dsimp [μ]; by_cases hp : p ≤ r' r
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
        survival_worstCaseDistF_of_ge_le le_rfl zero_lt_one (hr'_ge1 r) hq0 hq1.le hp]
      split_ifs with hp0
      · exact condSurvivalH_le hp0
      · rw [condSurvivalH_zero_one_eq hq0 (not_le.1 hp0).le, div_one, gammaAlphaInv_one_eq,
          gammaAlpha_one]; congr 2; dsimp [L]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
        survival_worstCaseDistF_of_ge_gt le_rfl zero_lt_one (hr'_ge1 r) hq0 hq1.le (not_le.1 hp)]
  have hmeas : Measurable (fun z : ℝ × ℝ ↦ z.2 * survival (μ z.1) z.2 / oracleOpt (μ z.1)) := by
    simp_rw [hsurv_eq, hopt_eq]
    have hr'_meas : Measurable r' :=
      Measurable.ite measurableSet_Ioo measurable_id measurable_const
    exact (measurable_snd.mul (Measurable.ite
      (measurableSet_le measurable_snd (hr'_meas.comp measurable_fst))
      (Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
        (Real.measurable_exp.comp (measurable_const.mul measurable_snd)))
      measurable_const)).div ((hr'_meas.comp measurable_fst).mul
        (Real.measurable_exp.comp (measurable_const.mul (hr'_meas.comp measurable_fst))))
  have hmeas_dens : Measurable (fun r ↦ ENNReal.ofReal (largeQUpperDens L Z r)) := by
    simp only [largeQUpperDens_def]
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((measurable_const.div measurable_id).sub measurable_const))
  have hB : ∀ p ≥ 0, (∫ r, p * survival (μ r) p / oracleOpt (μ r) ∂Λ) ≤ 1 / Z := by
    intro p hp0
    let F : ℝ → ℝ := fun r ↦ largeQUpperDens L Z r * (p * survival (μ r) p / oracleOpt (μ r))
    let G : ℝ → ℝ := fun r ↦
      (1 / Z) * (p * Real.exp (-L * p)) * ((1 / r - L) / (r * Real.exp (-L * r)))
    have hΛ_Ioo : ∫ r, p * survival (μ r) p / oracleOpt (μ r) ∂Λ =
        ∫ r in Set.Ioo 1 L⁻¹, F r ∂volume := by
      dsimp [Λ]; rw [largeQUpperMeasure_def, integral_withDensity_eq_integral_toReal_smul
        hmeas_dens (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [hnn_dens] with r hr; rw [smul_eq_mul, ENNReal.toReal_ofReal hr]
    have hG_cont : ∀ a₀, 1 ≤ a₀ → a₀ ≤ L⁻¹ → ContinuousOn G (Set.Icc a₀ L⁻¹) :=
      fun a₀ ha₀ _ r hr ↦ continuousWithinAt_const.mul (((continuousWithinAt_const.div
        continuousWithinAt_id (zero_lt_one.trans_le (ha₀.trans hr.1)).ne').sub
          continuousWithinAt_const).div (continuousWithinAt_id.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousWithinAt)
        (mul_ne_zero (zero_lt_one.trans_le (ha₀.trans hr.1)).ne' (Real.exp_pos _).ne'))
    have hint_tail : ∀ a₀, 1 ≤ a₀ → a₀ ≤ L⁻¹ →
        p * Real.exp (-L * p) ≤ a₀ * Real.exp (-L * a₀) → ∫ r in a₀..L⁻¹, G r ≤ 1 / Z := by
      intro a₀ ha₀ ha₀L hp_le
      have ha₀_pos := zero_lt_one.trans_le ha₀
      have hderiv : ∀ r ∈ Set.uIcc a₀ L⁻¹, HasDerivAt (fun t ↦ -(t * Real.exp (-L * t))⁻¹)
          ((1 / r - L) / (r * Real.exp (-L * r))) r := fun r hr ↦ by
        rw [Set.uIcc_of_le ha₀L] at hr
        have hr0 := ha₀_pos.trans_le hr.1
        have hexp_d : HasDerivAt (fun t ↦ Real.exp (-L * t)) (-L * Real.exp (-L * r)) r :=
          (((hasDerivAt_id r).const_mul (-L)).exp).congr_deriv (by simp only [id_eq]; ring)
        have hmul_d : HasDerivAt (fun t ↦ t * Real.exp (-L * t))
            ((1 - L * r) * Real.exp (-L * r)) r :=
          ((hasDerivAt_id r : HasDerivAt (fun t : ℝ ↦ t) 1 r).mul hexp_d).congr_deriv
            (by simp; ring)
        refine (hmul_d.inv (mul_ne_zero hr0.ne' (Real.exp_pos _).ne')).neg.congr_deriv
          (by field_simp [hr0.ne', (Real.exp_pos (-L * r)).ne'])
      have hftc : ∫ r in a₀..L⁻¹, G r = (1 / Z) * (p * Real.exp (-L * p)) *
          ((a₀ * Real.exp (-L * a₀))⁻¹ - (L⁻¹ * Real.exp (-L * L⁻¹))⁻¹) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ (hderiv r hr).const_mul _)
          ((hG_cont a₀ ha₀ ha₀L).mono (by rw [Set.uIcc_of_le ha₀L])).intervalIntegrable]; ring
      have hdrop : (a₀ * Real.exp (-L * a₀))⁻¹ - (L⁻¹ * Real.exp (-L * L⁻¹))⁻¹ ≤
          (a₀ * Real.exp (-L * a₀))⁻¹ :=
        sub_le_self _ (inv_pos.2 (mul_pos (inv_pos.2 hL_pos) (Real.exp_pos _))).le
      have h1 : (p * Real.exp (-L * p)) * (a₀ * Real.exp (-L * a₀))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]; exact (div_le_one (mul_pos ha₀_pos (Real.exp_pos _))).2 hp_le
      rw [hftc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hdrop
        (mul_nonneg hp0 (Real.exp_pos _).le)).trans h1)
        (div_nonneg zero_le_one hZ_pos.le)).trans_eq (mul_one _)
    have hF_eq_G : ∀ r ∈ Set.Ioo 1 L⁻¹, p ≤ r → F r = G r := fun r hr hpr ↦ by
      have hp_pos_or : (if p ≤ 0 then (1 : ℝ) else Real.exp (-L * p)) = Real.exp (-L * p) := by
        split_ifs with hp_le0; · simp [le_antisymm hp_le0 hp0]
        · rfl
      dsimp [F, G]; rw [largeQUpperDens_def, hsurv_eq r p, hopt_eq r, hr'_of_mem hr,
        ite_eq_left_iff.mpr (fun h ↦ absurd hpr h), hp_pos_or]; ring
    rw [hΛ_Ioo]
    rcases le_or_gt L⁻¹ p with hLp | hpL
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        dsimp [F]; rw [hsurv_eq r p, ite_eq_right_iff.mpr
          (fun h ↦ absurd h ((hr'_of_mem hr).trans_lt (hr.2.trans_le hLp)).not_ge),
          mul_zero, zero_div, mul_zero]]; exact div_nonneg zero_le_one hZ_pos.le
    · rcases le_or_gt 1 p with hp1 | hp1
      · have hIoo_eq : Set.Ioo 1 L⁻¹ = Set.Ioc 1 p ∪ Set.Ioo p L⁻¹ := by
          ext r; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt r p).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
            fun h ↦ h.elim (fun ⟨h1, h⟩ ↦ ⟨h1, h.trans_lt hpL⟩)
              (fun ⟨h, h2⟩ ↦ ⟨hp1.trans_lt h, h2⟩)⟩
        have hF_zero : ∀ r ∈ Set.Ioo 1 p, F r = 0 := fun r hr ↦ by
          dsimp [F]; rw [hsurv_eq r p, ite_eq_right_iff.mpr
            (fun h ↦ absurd h ((hr'_of_mem ⟨hr.1, hr.2.trans hpL⟩).trans_lt hr.2).not_ge),
            mul_zero, zero_div, mul_zero]
        have hInt1 : IntegrableOn F (Set.Ioc 1 p) volume :=
          ((integrableOn_zero (μ := volume)).congr_fun
            (fun r hr ↦ (hF_zero r hr).symm) measurableSet_Ioo).congr_set_ae
            Ioo_ae_eq_Ioc.symm
        have hInt2 : IntegrableOn F (Set.Ioo p L⁻¹) volume :=
          ((hG_cont p hp1 hpL.le).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
            (fun r hr ↦ (hF_eq_G r ⟨hp1.trans_lt hr.1, hr.2⟩ hr.1.le).symm) measurableSet_Ioo
        rw [hIoo_eq, setIntegral_union (show Disjoint (Set.Ioc 1 p) (Set.Ioo p L⁻¹) from
            Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioo hInt1 hInt2,
          show ∫ r in Set.Ioc 1 p, F r ∂volume = 0 by
            rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
            exact setIntegral_eq_zero_of_forall_eq_zero hF_zero,
          show ∫ r in Set.Ioo p L⁻¹, F r ∂volume = ∫ r in p..L⁻¹, G r by
            rw [setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
              hF_eq_G r ⟨hp1.trans_lt hr.1, hr.2⟩ hr.1.le,
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpL.le], zero_add]
        exact hint_tail p hp1 hpL.le le_rfl
      · have hcongr : ∫ r in Set.Ioo 1 L⁻¹, F r ∂volume = ∫ r in Set.Ioo 1 L⁻¹, G r ∂volume :=
          setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hF_eq_G r hr (hp1.le.trans hr.1.le)
        rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hL_inv_gt1.le]
        have hle_1 := monotoneOn_mul_gammaAlpha_sub (α := 1) (β := L) (w := 0) (v₀ := 0) (r := 1)
          zero_le_one le_rfl hL_pos (fun h ↦ absurd h (lt_irrefl 1)) (by linarith)
          ⟨hp0, hp1.le⟩ ⟨zero_le_one, le_rfl⟩ hp1.le
        exact hint_tail 1 le_rfl hL_inv_gt1.le
          (by simpa only [sub_zero, gammaAlpha_one, neg_mul] using hle_1)
  exact (maximinRatio_le_integral nonempty_mechSet subset_rfl Λ μ hμF
    (fun _ h ↦ alphaRegularDistSet_valid h) hmeas hB).trans hZ_inv_le

/-- Uniform large-`q` upper bound `3 / Real.log (1 / (1 - q))` for MHR distributions (`α = 1`)
and `q ∈ (1/2, 1)`. -/
theorem maximinRatio_mhr_upper_large_q {w q : ℝ} (hw : 0 < w)
    (hq : q ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    maximinRatio mechSet (alphaRegularDistSet 1 w {q}) ≤ 3 / Real.log (1 / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hL : 0 < Real.log (1 / (1 - q)) := Real.log_pos ((one_lt_div h1q).2 (by linarith [hq.1]))
  rw [maximinRatio_scale_mechSet hw {q}]
  rcases le_or_gt (7 / 8 : ℝ) q with h78 | h78
  · exact (mhr_large_q_upper_high ⟨h78, hq.2⟩).trans
      (div_le_div_of_nonneg_right (by norm_num) hL.le)
  · have hlog2 : Real.log 2 < 1 := by
      rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]; linarith [Real.exp_one_gt_d9]
    have hL_lt3 : Real.log (1 / (1 - q)) < 3 :=
      (Real.log_lt_log (div_pos zero_lt_one h1q) ((div_lt_iff₀ h1q).2 (by linarith :
        1 < (2 : ℝ) ^ 3 * (1 - q)))).trans (by rw [Real.log_pow]; norm_num; linarith)
    exact (maximinRatio_alphaRegularDistSet_le_one le_rfl zero_lt_one (by linarith [hq.1])
      hq.2).trans ((one_le_div hL).2 hL_lt3.le)

/-- Uniform `Θ(1 / log(1 / (1 - q)))` bounds for all `α ∈ [0, 1]`, `w > 0`, and
`q ∈ (1/2, 1)`. -/
theorem maximinRatio_large_q_bounds_uniform :
    ∃ c₃ > 0, ∃ c₄ > 0, ∀ α ∈ Set.Icc 0 1, ∀ w > 0, ∀ q ∈ Set.Ioo (1 / 2 : ℝ) 1,
      c₃ / Real.log (1 / (1 - q)) ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) ∧
        maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ c₄ / Real.log (1 / (1 - q)) :=
  ⟨1 / 4 * Real.log 2, mul_pos (by norm_num) (Real.log_pos one_lt_two), 3, by norm_num,
    fun α hα w hw q hq ↦ ⟨(maximinRatio_regular_lower_large_q hw hq).trans
      (maximinRatio_alphaRegularDistSet_mono_alpha hα.1 hα.2 hw (by linarith [hq.1]) hq.2),
      (maximinRatio_alphaRegularDistSet_mono_alpha hα.2 le_rfl hw (by linarith [hq.1]) hq.2).trans
        (maximinRatio_mhr_upper_large_q hw hq)⟩⟩

/-- Asymptotic large-`q` bounds: for any `q ∈ (1/2, 1)`, `α ∈ [0, 1]`, and `w > 0`, there exist
`c₃, c₄ > 0` with `c₃ / log(1 / (1 - q)) ≤ R(P, F_α(w, {q})) ≤ c₄ / log(1 / (1 - q))`. -/
theorem maximinRatio_large_q_bounds :
    ∀ q ∈ Set.Ioo (1 / 2 : ℝ) 1, ∀ α ∈ Set.Icc 0 1, ∀ w > 0,
      ∃ c₃ > 0, ∃ c₄ > 0,
        c₃ / Real.log (1 / (1 - q)) ≤ maximinRatio mechSet (alphaRegularDistSet α w {q}) ∧
          maximinRatio mechSet (alphaRegularDistSet α w {q}) ≤ c₄ / Real.log (1 / (1 - q)) := by
  obtain ⟨c₃, hc₃, c₄, hc₄, h⟩ := maximinRatio_large_q_bounds_uniform
  exact fun q hq α hα w hw ↦ ⟨c₃, hc₃, c₄, hc₄, h α hα w hw q hq⟩

end Papers.arxiv_2103_05611
