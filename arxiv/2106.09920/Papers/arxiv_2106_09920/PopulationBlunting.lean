module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Richard Nock, Lalitha
   Sankar, "Being Properly Improper", arXiv:2106.09920 (v2), https://arxiv.org/abs/2106.09920.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.AlphaLoss
public import PaperLib.Statistics.Sequential.InformationBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2106_09920.CPELosses

/-!
# Population Cross-Entropy, Binary KL Divergence, and Bayes Blunting

Defines population cross-entropy, averaged binary entropy, and population KL divergence for
Sypherd, Nock, and Sankar, *Being Properly Improper* (`arXiv:2106.09920v2`), establishes
uniform derivative and slope bounds under Bayes blunting twists, and proves Theorem 9, its
interior and SLN corollaries, and the `p = 1 / 2` SLN
counterexample, under standard Lean axioms.

## Main declarations

* `pointwiseCE`, `popCrossEntropy`, `popBinEntropy`, `popKLDiv`: pointwise/population cross-entropy,
  averaged binary entropy, and population KL divergence (`integrable_binEntropy`,
  `popKLDiv_eq_integral_binaryKLDiv`, `popKLDiv_sub_popKLDiv_eq_integral_pointwiseCE_diff`).
* `hasDerivAt_pointwiseCE_diff`, `pointwiseCE_le_of_isBayesBlunting`,
  `abs_sub_alphaTiltedProb_mul_logit_le`, `abs_pointwiseCE_diff_div_le`: uniform bounds on `[1, 2]`.
* `αStarPointwise`, `one_lt_αStarPointwise`, `pointwiseCE_αStarPointwise_le`,
  `exists_fixed_and_map_popKLDiv_lt`, `exists_fixed_and_map_popKLDiv_lt_of_interior`,
  `exists_fixed_and_map_popKLDiv_lt_sln`, `counterexample_thmALPHABLUNTING_sln_half`:
  pointwise `α⋆ > 1`, Theorem 9, and counterexample.

## Source correspondence

* Section 4 (Equations (7)–(9), `main.tex:513–532`):
  `pointwiseCE`, `popCrossEntropy`, `popBinEntropy`, `popKLDiv`.
* Section 4 & Appendix A.5 (Theorem 9, `main.tex:551–562, 1254–1413`):
  `exists_fixed_and_map_popKLDiv_lt` and corollaries.
-/

public section

namespace Papers.arxiv_2106_09920

open Filter MeasureTheory Set
open scoped Topology

/-! ### Pointwise and population cross-entropy, binary entropy, and KL divergence -/

/-- Pointwise cross-entropy `c * (-log u_α) + (1 - c) * (-log (1 - u_α))` between `c` and
`u_α = alphaTiltedProb α t`. -/
noncomputable def pointwiseCE (c t α : ℝ) : ℝ :=
  c * (-Real.log (alphaTiltedProb α t)) + (1 - c) * (-Real.log (1 - alphaTiltedProb α t))

lemma pointwiseCE_def (c t α : ℝ) :
    pointwiseCE c t α =
      c * (-Real.log (alphaTiltedProb α t)) + (1 - c) * (-Real.log (1 - alphaTiltedProb α t)) :=
  by rfl

@[simp]
lemma pointwiseCE_one (c t : ℝ) :
    pointwiseCE c t 1 = -(c * Real.log t) + -((1 - c) * Real.log (1 - t)) := by
  simp [pointwiseCE]

lemma pointwiseCE_half (c α : ℝ) : pointwiseCE c (1 / 2) α = Real.log 2 := by
  rw [pointwiseCE, alphaTiltedProb_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show -Real.log (1 / 2 : ℝ) = Real.log 2 by rw [one_div, Real.log_inv, neg_neg]]
  ring

lemma pointwiseCE_one_sub {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    pointwiseCE (1 - c) (1 - t) α = pointwiseCE c t α := by
  rw [pointwiseCE, pointwiseCE, alphaTiltedProb_one_sub ht α, sub_sub_cancel, sub_sub_cancel]; ring

private lemma pointwiseCE_zero_zero {α : ℝ} (hα : α ≠ 0) : pointwiseCE 0 0 α = 0 := by
  rw [pointwiseCE, alphaTiltedProb_def, Real.zero_rpow hα]; simp

private lemma pointwiseCE_one_one {α : ℝ} (hα : α ≠ 0) : pointwiseCE 1 1 α = 0 := by
  rw [pointwiseCE, alphaTiltedProb_def, sub_self, Real.zero_rpow hα, Real.one_rpow]; simp

lemma pointwiseCE_nonneg {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (α : ℝ) :
    0 ≤ pointwiseCE c t α := by
  have ha := Real.rpow_nonneg ht.1 α
  have hb := Real.rpow_nonneg (sub_nonneg.mpr ht.2) α
  have hu0 : 0 ≤ alphaTiltedProb α t := by rw [alphaTiltedProb_def]; positivity
  have hu1 : alphaTiltedProb α t ≤ 1 := by
    rw [alphaTiltedProb_def]; exact div_le_one_of_le₀ (le_add_of_nonneg_right hb) (by positivity)
  rw [pointwiseCE]
  exact add_nonneg (mul_nonneg hc.1 (neg_nonneg.mpr (Real.log_nonpos hu0 hu1)))
    (mul_nonneg (sub_nonneg.mpr hc.2)
      (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hu1) (sub_le_self 1 hu0))))

lemma pointwiseCE_sub_binEntropy_eq_binaryKLDiv {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (α : ℝ) :
    pointwiseCE c t α - Real.binEntropy c =
      InformationTheory.binaryKLDiv c (alphaTiltedProb α t) := by
  set u := alphaTiltedProb α t
  have hu := alphaTiltedProb_mem_Ioo ht α
  have h1 : c * Real.log (c / u) = c * Real.log c - c * Real.log u :=
    if hc0 : c = 0 then by simp [hc0] else by rw [Real.log_div hc0 hu.1.ne']; ring
  have h2 : (1 - c) * Real.log ((1 - c) / (1 - u)) =
      (1 - c) * Real.log (1 - c) - (1 - c) * Real.log (1 - u) :=
    if hc1 : 1 - c = 0 then by simp [hc1]
    else by rw [Real.log_div hc1 (sub_pos.mpr hu.2).ne']; ring
  rw [pointwiseCE, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
    InformationTheory.binaryKLDiv_def]
  dsimp only; rw [h1, h2]; ring

lemma measurable_pointwiseCE {X : Type*} [MeasurableSpace X] {ηc ηt α : X → ℝ}
    (hc : Measurable ηc) (ht : Measurable ηt) (hα : Measurable α) :
    Measurable (fun x ↦ pointwiseCE (ηc x) (ηt x) (α x)) := by
  have hu : Measurable (fun x ↦ alphaTiltedProb (α x) (ηt x)) := by
    simp only [alphaTiltedProb_def]
    exact (ht.pow hα).div ((ht.pow hα).add ((measurable_const.sub ht).pow hα))
  simp only [pointwiseCE]
  exact (hc.mul (Real.measurable_log.comp hu).neg).add
    ((measurable_const.sub hc).mul (Real.measurable_log.comp (measurable_const.sub hu)).neg)

/-- Population cross-entropy `CE(η_t, η_c; α) = ∫ pointwiseCE (η_c x) (η_t x) (α x) ∂M`. -/
noncomputable def popCrossEntropy {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt ηc α : X → ℝ) : ℝ :=
  ∫ x, pointwiseCE (ηc x) (ηt x) (α x) ∂M

lemma popCrossEntropy_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt ηc α : X → ℝ) :
    popCrossEntropy M ηt ηc α = ∫ x, pointwiseCE (ηc x) (ηt x) (α x) ∂M := by rfl

/-- Averaged binary entropy `H(η_c) = ∫ binEntropy (η_c x) ∂M`. -/
noncomputable def popBinEntropy {X : Type*} [MeasurableSpace X] (M : Measure X) (ηc : X → ℝ) : ℝ :=
  ∫ x, Real.binEntropy (ηc x) ∂M

lemma popBinEntropy_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηc : X → ℝ) :
    popBinEntropy M ηc = ∫ x, Real.binEntropy (ηc x) ∂M := by rfl

/-- Population KL divergence `D_KL(η_t, η_c; α) = CE(η_t, η_c; α) - H(η_c)`. -/
noncomputable def popKLDiv {X : Type*} [MeasurableSpace X] (M : Measure X)
    (ηt ηc α : X → ℝ) : ℝ :=
  popCrossEntropy M ηt ηc α - popBinEntropy M ηc

lemma popKLDiv_def {X : Type*} [MeasurableSpace X] (M : Measure X) (ηt ηc α : X → ℝ) :
    popKLDiv M ηt ηc α = popCrossEntropy M ηt ηc α - popBinEntropy M ηc := by rfl

theorem integrable_binEntropy {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsFiniteMeasure M] {ηc : X → ℝ} (hηc_meas : AEStronglyMeasurable ηc M)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ Real.binEntropy (ηc x)) M :=
  Integrable.of_bound (Real.binEntropy_continuous.comp_aestronglyMeasurable hηc_meas) (Real.log 2)
    (hηc.mono fun _ hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.binEntropy_nonneg hx.1 hx.2)]
      exact Real.binEntropy_le_log_two)

theorem popKLDiv_eq_integral_binaryKLDiv {X : Type*} [MeasurableSpace X] (M : Measure X)
    {ηt ηc α : X → ℝ} (hce : Integrable (fun x ↦ pointwiseCE (ηc x) (ηt x) (α x)) M)
    (hH : Integrable (fun x ↦ Real.binEntropy (ηc x)) M)
    (hηt : ∀ᵐ x ∂M, ηt x ∈ Ioo (0 : ℝ) 1) :
    popKLDiv M ηt ηc α =
      ∫ x, InformationTheory.binaryKLDiv (ηc x) (alphaTiltedProb (α x) (ηt x)) ∂M := by
  rw [popKLDiv, popCrossEntropy, popBinEntropy, ← integral_sub hce hH]
  exact integral_congr_ae (hηt.mono fun x hx ↦ pointwiseCE_sub_binEntropy_eq_binaryKLDiv hx (α x))

theorem popKLDiv_sub_popKLDiv_eq_integral_pointwiseCE_diff {X : Type*} [MeasurableSpace X]
    (M : Measure X) {ηt ηc α₁ α₂ : X → ℝ}
    (h₁ : Integrable (fun x ↦ pointwiseCE (ηc x) (ηt x) (α₁ x)) M)
    (h₂ : Integrable (fun x ↦ pointwiseCE (ηc x) (ηt x) (α₂ x)) M) :
    popKLDiv M ηt ηc α₁ - popKLDiv M ηt ηc α₂ =
      ∫ x, (pointwiseCE (ηc x) (ηt x) (α₁ x) - pointwiseCE (ηc x) (ηt x) (α₂ x)) ∂M := by
  rw [popKLDiv, popKLDiv, sub_sub_sub_cancel_right, popCrossEntropy, popCrossEntropy,
    ← integral_sub h₁ h₂]

/-! ### Uniform bounds, derivative identity, and pointwise untwisting parameter -/

lemma neg_mul_log_le_exp_neg_one {y : ℝ} (hy : 0 ≤ y) : -y * Real.log y ≤ Real.exp (-1) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp [Real.exp_nonneg]
  · have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (Real.exp 1 * y)⁻¹)
    rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hy_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hy
    rw [mul_sub, mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul,
      ← Real.exp_neg] at hmul
    linarith

lemma hasDerivAt_pointwiseCE_diff {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (a : ℝ) :
    HasDerivAt (fun x ↦ pointwiseCE c t 1 - pointwiseCE c t x)
      ((c - alphaTiltedProb a t) * logit t) a := by
  set L := logit t
  have heq : (fun x ↦ pointwiseCE c t x) =
      fun x ↦ c * Real.log (1 + Real.exp (-(x * L))) +
        (1 - c) * Real.log (1 + Real.exp (x * L)) := by
    ext x
    rw [pointwiseCE, show 1 - alphaTiltedProb x t = (1 + Real.exp (x * L))⁻¹ by
        rw [alphaTiltedProb_eq_sigmoid_mul_logit ht, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg],
      show alphaTiltedProb x t = (1 + Real.exp (-(x * L)))⁻¹ by
        rw [alphaTiltedProb_eq_sigmoid_mul_logit ht, Real.sigmoid_def],
      Real.log_inv, neg_neg, Real.log_inv, neg_neg]
  have hd_pos : HasDerivAt (fun x ↦ x * L) L a := by simpa using (hasDerivAt_id a).mul_const L
  have hd_ce : HasDerivAt (fun x ↦ pointwiseCE c t x)
      (c * (Real.exp (-(a * L)) * (-L) / (1 + Real.exp (-(a * L)))) +
        (1 - c) * (Real.exp (a * L) * L / (1 + Real.exp (a * L)))) a := by
    rw [heq]
    exact (((hd_pos.neg.exp).const_add 1).log (by positivity)).const_mul c |>.add
      ((((hd_pos.exp).const_add 1).log (by positivity)).const_mul (1 - c))
  have hu : alphaTiltedProb a t = Real.exp (a * L) / (1 + Real.exp (a * L)) := by
    rw [alphaTiltedProb_eq_sigmoid_mul_logit ht, Real.sigmoid_def, Real.exp_neg]
    have hexp := Real.exp_pos (a * L); dsimp only [L]; field_simp; ring
  have h1u : 1 - alphaTiltedProb a t = Real.exp (-(a * L)) / (1 + Real.exp (-(a * L))) := by
    rw [alphaTiltedProb_eq_sigmoid_mul_logit ht, Real.sigmoid_def]; dsimp only [L]; field_simp; ring
  refine ((hasDerivAt_const a (pointwiseCE c t 1)).sub hd_ce).congr_deriv ?_
  have hrew : (c - alphaTiltedProb a t) * logit t =
      c * (1 - alphaTiltedProb a t) * L - (1 - c) * alphaTiltedProb a t * L := by
    dsimp only [L]; ring
  rw [hrew, h1u, hu]; ring

private lemma mem_Ioo_of_strict_or_half {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (h : IsStrictlyBayesBlunting c t ∨ t = 1 / 2) : t ∈ Ioo (0 : ℝ) 1 := by
  rcases h with hsb | rfl
  · rcases (isStrictlyBayesBlunting_iff c t).mp hsb with ⟨hct, ht⟩ | ⟨ht, htc⟩ <;>
      constructor <;> linarith [hc.1, hc.2]
  · exact ⟨by norm_num, by norm_num⟩

private lemma pointwiseCE_le_of_le_half {c t α : ℝ} (hα : α ∈ Icc (1 : ℝ) 2)
    (hc0 : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ 1 / 2) :
    pointwiseCE c t α ≤ 2 * Real.exp (-1) + Real.log 2 := by
  rcases eq_or_lt_of_le (hc0.trans hct) with rfl | ht0
  · rw [le_antisymm hct hc0, pointwiseCE_zero_zero (by linarith [hα.1])]; positivity
  · have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.trans_lt (by norm_num)⟩
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_oo.2
    have htp : t ^ α ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht_oo.2.le hα.1
    have h1tp : (1 - t) ^ α ≤ 1 - t := by
      simpa using Real.rpow_le_rpow_of_exponent_ge h1t_pos (by linarith) hα.1
    have ht_pow_pos := Real.rpow_pos_of_pos ht0 α
    have hu_ge : t ^ α ≤ alphaTiltedProb α t := by
      rw [alphaTiltedProb_def, le_div_iff₀ (add_pos ht_pow_pos (Real.rpow_pos_of_pos h1t_pos α))]
      exact mul_le_of_le_one_right ht_pow_pos.le (by linarith)
    have hlog_u : -Real.log (alphaTiltedProb α t) ≤ 2 * (-Real.log t) := by
      have h1 := neg_le_neg (Real.log_le_log ht_pow_pos hu_ge)
      rw [Real.log_rpow ht0] at h1
      nlinarith [hα.2, Real.log_nonpos ht0.le ht_oo.2.le]
    have hu_oo := alphaTiltedProb_mem_Ioo ht_oo α
    have hterm1 : c * (-Real.log (alphaTiltedProb α t)) ≤ 2 * Real.exp (-1) :=
      (mul_le_mul hct hlog_u (neg_nonneg.mpr (Real.log_nonpos hu_oo.1.le hu_oo.2.le)) ht0.le).trans
        (by linarith [neg_mul_log_le_exp_neg_one ht0.le])
    have hu_le_half : alphaTiltedProb α t ≤ 1 / 2 := by
      rw [alphaTiltedProb_eq_sigmoid_mul_logit ht_oo, one_div, ← Real.sigmoid_zero]
      have hlog_le : logit t ≤ 0 := by
        rw [← logit_half]
        exact strictMonoOn_logit.monotoneOn ht_oo ⟨by norm_num, by norm_num⟩ ht
      exact Real.sigmoid_le (mul_nonpos_of_nonneg_of_nonpos (by linarith [hα.1]) hlog_le)
    have hlog_1u : -Real.log (1 - alphaTiltedProb α t) ≤ Real.log 2 := by
      have h1 := neg_le_neg
        (Real.log_le_log (by norm_num) (by linarith : 1 / 2 ≤ 1 - alphaTiltedProb α t))
      rwa [one_div, Real.log_inv, neg_neg] at h1
    have hterm2 : (1 - c) * (-Real.log (1 - alphaTiltedProb α t)) ≤ Real.log 2 :=
      (mul_le_of_le_one_left (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hu_oo.2).le
        (sub_le_self 1 hu_oo.1.le))) (by linarith)).trans hlog_1u
    rw [pointwiseCE]; linarith

lemma pointwiseCE_le_of_isBayesBlunting {c t α : ℝ} (hα : α ∈ Icc (1 : ℝ) 2)
    (hc : c ∈ Icc (0 : ℝ) 1) (hblunt : IsBayesBlunting c t) :
    pointwiseCE c t α ≤ 2 * Real.exp (-1) + Real.log 2 := by
  rcases (isBayesBlunting_iff c t).mp hblunt with ⟨hct, ht⟩ | ⟨ht, htc⟩
  · exact pointwiseCE_le_of_le_half hα hc.1 hct ht
  · rcases eq_or_lt_of_le (htc.trans hc.2) with rfl | ht1
    · rw [le_antisymm hc.2 htc, pointwiseCE_one_one (by linarith [hα.1])]; positivity
    · have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le ht, ht1⟩
      rw [← pointwiseCE_one_sub ht_oo α]
      exact pointwiseCE_le_of_le_half hα (sub_nonneg.mpr hc.2) (sub_le_sub_left htc 1) (by linarith)

private lemma abs_sub_alphaTiltedProb_mul_logit_le_of_le_half {c t α : ℝ}
    (hα : α ∈ Icc (1 : ℝ) 2) (hc0 : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ 1 / 2) :
    |(c - alphaTiltedProb α t) * logit t| ≤ 4 * Real.exp (-1) := by
  rcases eq_or_lt_of_le (hc0.trans hct) with rfl | ht0
  · have h0 : (0 - alphaTiltedProb α 0) * logit 0 = 0 := by
      rw [alphaTiltedProb_def, Real.zero_rpow (by linarith [hα.1])]; simp
    rw [le_antisymm hct hc0, h0, abs_zero]; positivity
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · rw [logit_half, mul_zero, abs_zero]; positivity
  · have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht_lt.trans (by norm_num)⟩
    have h1t_ge : (1 / 4 : ℝ) ≤ (1 - t) ^ α :=
      (calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 - t) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hα.2)
    have htp : t ^ α ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht_oo.2.le hα.1
    have hu_le : alphaTiltedProb α t ≤ 4 * t := by
      rw [alphaTiltedProb_def, div_le_iff₀ (by linarith [Real.rpow_nonneg ht0.le α])]
      exact (by linarith : t ^ α ≤ 4 * t * (1 / 4)).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg ht0.le α]) (by linarith))
    have hu0 := (alphaTiltedProb_mem_Ioo ht_oo α).1.le
    have habs_diff : |c - alphaTiltedProb α t| ≤ 4 * t := by rw [abs_le]; constructor <;> linarith
    have habs_logit : |logit t| ≤ -Real.log t := by
      rw [abs_of_neg (logit_neg_of_lt_half ht0 ht_lt), logit_def,
        Real.log_div ht0.ne' (sub_pos.mpr ht_oo.2).ne']
      linarith [Real.log_nonpos (sub_pos.mpr ht_oo.2).le (by linarith : 1 - t ≤ 1)]
    rw [abs_mul]
    exact (mul_le_mul habs_diff habs_logit (abs_nonneg _) (by linarith)).trans
      (by linarith [neg_mul_log_le_exp_neg_one ht0.le])

lemma abs_sub_alphaTiltedProb_mul_logit_le {c t α : ℝ} (hα : α ∈ Icc (1 : ℝ) 2)
    (hc : c ∈ Icc (0 : ℝ) 1) (hblunt : IsBayesBlunting c t) :
    |(c - alphaTiltedProb α t) * logit t| ≤ 4 * Real.exp (-1) := by
  rcases (isBayesBlunting_iff c t).mp hblunt with ⟨hct, ht⟩ | ⟨ht, htc⟩
  · exact abs_sub_alphaTiltedProb_mul_logit_le_of_le_half hα hc.1 hct ht
  · rcases eq_or_lt_of_le (htc.trans hc.2) with rfl | ht1
    · have h1 : (1 - alphaTiltedProb α 1) * logit 1 = 0 := by
        rw [alphaTiltedProb_def, sub_self, Real.zero_rpow (by linarith [hα.1]), Real.one_rpow]; simp
      rw [le_antisymm hc.2 htc, h1, abs_zero]; positivity
    · have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le ht, ht1⟩
      rw [show (c - alphaTiltedProb α t) * logit t =
          ((1 - c) - alphaTiltedProb α (1 - t)) * logit (1 - t) by
        rw [alphaTiltedProb_one_sub ht_oo α, logit_one_sub ht_oo]; ring]
      exact abs_sub_alphaTiltedProb_mul_logit_le_of_le_half hα (sub_nonneg.mpr hc.2)
        (sub_le_sub_left htc 1) (by linarith)

lemma abs_pointwiseCE_diff_div_le {c t α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2)
    (hc : c ∈ Icc (0 : ℝ) 1) (hblunt : IsBayesBlunting c t) :
    |(pointwiseCE c t 1 - pointwiseCE c t α) / (α - 1)| ≤ 4 * Real.exp (-1) := by
  have hblunt' := (isBayesBlunting_iff c t).mp hblunt
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := by
    rcases hblunt' with ⟨hct, ht⟩ | ⟨ht, htc⟩ <;> constructor <;> linarith [hc.1, hc.2]
  rcases ht_cc.1.eq_or_lt with rfl | ht0
  · have hc0 : c = 0 := by rcases hblunt' with ⟨hct, _⟩ | ⟨ht, _⟩ <;> linarith [hc.1]
    rw [hc0, pointwiseCE_zero_zero one_ne_zero, pointwiseCE_zero_zero (by linarith [hα.1]),
      sub_self, zero_div, abs_zero]; positivity
  rcases ht_cc.2.eq_or_lt with rfl | ht1
  · have hc1 : c = 1 := by rcases hblunt' with ⟨_, ht⟩ | ⟨_, htc⟩ <;> linarith [hc.2]
    rw [hc1, pointwiseCE_one_one one_ne_zero, pointwiseCE_one_one (by linarith [hα.1]),
      sub_self, zero_div, abs_zero]; positivity
  let g : ℝ → ℝ := fun x ↦ pointwiseCE c t 1 - pointwiseCE c t x
  have hdiff := fun x ↦ hasDerivAt_pointwiseCE_diff (c := c) ⟨ht0, ht1⟩ x
  have hcont : ContinuousOn g (Icc 1 α) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hdiff x).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hα.1 hcont (fun x _ ↦ hdiff x)
  change |g α / (α - 1)| ≤ 4 * Real.exp (-1)
  rw [show g α = g α - g 1 by simp [g], ← hslope]
  exact abs_sub_alphaTiltedProb_mul_logit_le ⟨hξ.1.le, hξ.2.le.trans hα.2⟩ hc hblunt

/-- Pointwise untwisting parameter `α⋆(c, t) > 1` choosing `ι(c) / ι(t)` when
`c, t ∈ (0, 1)`, `t ≠ 1 / 2`, and `1 < ι(c) / ι(t)`, defaulting to `α₀ + 1` elsewhere. -/
noncomputable def αStarPointwise (α₀ c t : ℝ) : ℝ :=
  if c ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ 1 / 2 ∧ 1 < logit c / logit t then
    logit c / logit t
  else α₀ + 1

lemma αStarPointwise_def (α₀ c t : ℝ) :
    αStarPointwise α₀ c t =
      if c ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ 1 / 2 ∧ 1 < logit c / logit t then
        logit c / logit t
      else α₀ + 1 := by rfl

lemma one_lt_αStarPointwise {α₀ : ℝ} (hα₀ : 1 < α₀) (c t : ℝ) :
    1 < αStarPointwise α₀ c t := by
  rw [αStarPointwise]; split_ifs with h <;> [exact h.2.2.2; linarith]

lemma pointwiseCE_αStarPointwise_le {α₀ c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hblunt : IsStrictlyBayesBlunting c t ∨ t = 1 / 2) :
    pointwiseCE c t (αStarPointwise α₀ c t) ≤ pointwiseCE c t α₀ := by
  by_cases ht_half : t = 1 / 2
  · rw [ht_half, pointwiseCE_half, pointwiseCE_half]
  have hsb : IsStrictlyBayesBlunting c t := hblunt.resolve_right ht_half
  have ht_oo := mem_Ioo_of_strict_or_half hc hblunt
  by_cases hc_oo : c ∈ Ioo (0 : ℝ) 1
  · have hint : IsInteriorStrictlyBayesBlunting c t := by
      rw [isInteriorStrictlyBayesBlunting_iff]
      rcases (isStrictlyBayesBlunting_iff c t).mp hsb with ⟨hct, ht⟩ | ⟨ht, htc⟩ <;>
        [exact Or.inl ⟨hct, lt_of_le_of_ne ht ht_half⟩;
         exact Or.inr ⟨lt_of_le_of_ne ht (Ne.symm ht_half), htc⟩]
    rw [αStarPointwise, ite_eq_left_iff.mpr fun h ↦ (h ⟨hc_oo, ht_oo, ht_half,
        one_lt_div_logit_of_isInteriorStrictlyBayesBlunting hc_oo ht_oo hint⟩).elim,
      ← sub_nonneg, ← sub_sub_sub_cancel_right _ _ (Real.binEntropy c),
      pointwiseCE_sub_binEntropy_eq_binaryKLDiv ht_oo,
      pointwiseCE_sub_binEntropy_eq_binaryKLDiv ht_oo,
      alphaTiltedProb_div_logit hc_oo ht_oo ht_half, InformationTheory.binaryKLDiv_self, sub_zero]
    exact InformationTheory.binaryKLDiv_nonneg hc (alphaTiltedProb_mem_Ioo ht_oo α₀)
  · rw [αStarPointwise, ite_eq_right_iff.mpr (fun h ↦ (hc_oo h.1).elim)]
    have hc_bd : c = 0 ∨ c = 1 := hc.1.eq_or_lt.imp Eq.symm fun h0 ↦
      hc.2.eq_or_lt.elim id fun h1 ↦ (hc_oo ⟨h0, h1⟩).elim
    rcases hc_bd with rfl | rfl
    · have ht_lt : t < 1 / 2 := by
        rcases (isStrictlyBayesBlunting_iff 0 t).mp hsb with ⟨_, ht⟩ | ⟨_, htc⟩ <;>
          [exact lt_of_le_of_ne ht ht_half; linarith]
      have hsig : alphaTiltedProb (α₀ + 1) t < alphaTiltedProb α₀ t := by
        rw [alphaTiltedProb_eq_sigmoid_mul_logit ht_oo, alphaTiltedProb_eq_sigmoid_mul_logit ht_oo]
        exact Real.sigmoid_lt (by nlinarith [logit_neg_of_lt_half ht_oo.1 ht_lt])
      simp only [pointwiseCE, zero_mul, sub_zero, one_mul, zero_add, neg_le_neg_iff]
      exact Real.log_le_log (sub_pos.mpr (alphaTiltedProb_mem_Ioo ht_oo α₀).2) (by linarith)
    · have ht_gt : 1 / 2 < t := by
        rcases (isStrictlyBayesBlunting_iff 1 t).mp hsb with ⟨_, _⟩ | ⟨ht, _⟩ <;>
          [linarith; exact lt_of_le_of_ne ht (Ne.symm ht_half)]
      have hsig : alphaTiltedProb α₀ t < alphaTiltedProb (α₀ + 1) t := by
        rw [alphaTiltedProb_eq_sigmoid_mul_logit ht_oo, alphaTiltedProb_eq_sigmoid_mul_logit ht_oo]
        exact Real.sigmoid_lt (by nlinarith [logit_pos_of_gt_half ht_gt ht_oo.2])
      simp only [pointwiseCE, one_mul, sub_self, zero_mul, add_zero, neg_le_neg_iff]
      exact Real.log_le_log (alphaTiltedProb_mem_Ioo ht_oo α₀).1 hsig.le

private lemma measurable_logit : Measurable logit := by
  rw [show logit = fun u : ℝ ↦ Real.log (u / (1 - u)) from funext logit_def]
  exact Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

lemma measurable_αStarPointwise {X : Type*} [MeasurableSpace X] (α₀ : ℝ) {ηc ηt : X → ℝ}
    (hc : Measurable ηc) (ht : Measurable ηt) :
    Measurable (fun x ↦ αStarPointwise α₀ (ηc x) (ηt x)) := by
  have hdiv : Measurable (fun x ↦ logit (ηc x) / logit (ηt x)) :=
    (measurable_logit.comp hc).div (measurable_logit.comp ht)
  have hs : MeasurableSet {x | ηc x ∈ Ioo (0 : ℝ) 1 ∧ ηt x ∈ Ioo (0 : ℝ) 1 ∧
      ηt x ≠ 1 / 2 ∧ 1 < logit (ηc x) / logit (ηt x)} :=
    (measurableSet_Ioo.preimage hc).inter ((measurableSet_Ioo.preimage ht).inter
      ((measurableSet_eq_fun ht measurable_const).compl.inter
        (measurableSet_lt measurable_const hdiv)))
  simpa only [αStarPointwise_def] using Measurable.ite hs hdiv measurable_const

/-! ### Theorem 11 (`thmALPHABLUNTING`), corollaries, and `p = 1 / 2` counterexample -/

private lemma integrable_pointwiseCE_of_isBayesBlunting {X : Type*} [MeasurableSpace X]
    (M : Measure X) [IsFiniteMeasure M] {ηc ηt : X → ℝ}
    (hc_meas : Measurable ηc) (ht_meas : Measurable ηt)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) (hblunt : ∀ᵐ x ∂M, IsBayesBlunting (ηc x) (ηt x))
    {α : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) :
    Integrable (fun x ↦ pointwiseCE (ηc x) (ηt x) α) M :=
  Integrable.of_bound
    (measurable_pointwiseCE hc_meas ht_meas measurable_const).aestronglyMeasurable
    (2 * Real.exp (-1) + Real.log 2)
    ((hηc.and hblunt).mono fun x ⟨hxc, hxb⟩ ↦ by
      have ht_cc : ηt x ∈ Icc (0 : ℝ) 1 := by
        rcases (isBayesBlunting_iff _ _).mp hxb with ⟨_, _⟩ | ⟨_, _⟩ <;>
          constructor <;> linarith [hxc.1, hxc.2]
      rw [Real.norm_eq_abs, abs_of_nonneg (pointwiseCE_nonneg hxc ht_cc α)]
      exact pointwiseCE_le_of_isBayesBlunting hα hxc hxb)

private lemma exists_fixed_and_map_popKLDiv_lt_of_blunt_or_half {X : Type*} [MeasurableSpace X]
    (M : Measure X) [IsProbabilityMeasure M] {ηc ηt : X → ℝ}
    (hηc_meas : Measurable ηc) (hηt_meas : Measurable ηt)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1)
    (hblunt : ∀ᵐ x ∂M, IsStrictlyBayesBlunting (ηc x) (ηt x) ∨ ηt x = 1 / 2)
    (hne_half : ¬ ∀ᵐ x ∂M, ηt x = 1 / 2) :
    ∃ α₀ : ℝ, 1 < α₀ ∧
      ∃ αStar : X → ℝ, Measurable αStar ∧ (∀ x, 1 < αStar x) ∧
        popKLDiv M ηt ηc αStar ≤ popKLDiv M ηt ηc (fun _ ↦ α₀) ∧
        popKLDiv M ηt ηc (fun _ ↦ α₀) < popKLDiv M ηt ηc (fun _ ↦ 1) := by
  have hblunt_weak : ∀ᵐ x ∂M, IsBayesBlunting (ηc x) (ηt x) := hblunt.mono fun x h ↦ by
    rcases h with hsb | hhalf
    · exact hsb.isBayesBlunting
    · rw [hhalf, isBayesBlunting_iff]
      exact (le_total (ηc x) (1 / 2)).imp (fun hc ↦ ⟨hc, le_rfl⟩) (fun hc ↦ ⟨le_rfl, hc⟩)
  let f : X → ℝ := fun x ↦ (ηc x - ηt x) * logit (ηt x)
  have hf_meas : Measurable f := (hηc_meas.sub hηt_meas).mul (measurable_logit.comp hηt_meas)
  have hf_bd : ∀ᵐ x ∂M, 0 ≤ f x ∧ |f x| ≤ 4 * Real.exp (-1) := by
    filter_upwards [hηc, hblunt, hblunt_weak] with x hxc hx_or hxb
    refine ⟨?_, by
      simpa [f] using abs_sub_alphaTiltedProb_mul_logit_le ⟨le_rfl, by norm_num⟩ hxc hxb⟩
    rcases hx_or with hsb | hhalf
    · have ht_oo := mem_Ioo_of_strict_or_half hxc (Or.inl hsb)
      have hmono := strictMonoOn_logit.monotoneOn
      rcases (isStrictlyBayesBlunting_iff _ _).mp hsb with ⟨hct, ht⟩ | ⟨ht, htc⟩
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hct.le)
          (by rw [← logit_half]; exact hmono ht_oo ⟨by norm_num, by norm_num⟩ ht)
      · exact mul_nonneg (sub_nonneg.mpr htc.le)
          (by rw [← logit_half]; exact hmono ⟨by norm_num, by norm_num⟩ ht_oo ht)
    · simp [f, hhalf]
  have hf_int : Integrable f M := Integrable.of_bound hf_meas.aestronglyMeasurable
    (4 * Real.exp (-1)) (hf_bd.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx.2)
  have hsupp_pos : 0 < M (Function.support f) := by
    by_contra h0
    have hf0 : ∀ᵐ x ∂M, f x = 0 :=
      ae_iff.mpr (by simpa [Function.support] using nonpos_iff_eq_zero.mp (not_lt.mp h0))
    apply hne_half
    filter_upwards [hηc, hblunt, hf0] with x hxc hx_or hfx
    by_contra hne
    have ht_oo := mem_Ioo_of_strict_or_half hxc (Or.inl (hx_or.resolve_right hne))
    rcases (isStrictlyBayesBlunting_iff _ _).mp (hx_or.resolve_right hne) with ⟨hct, ht⟩ | ⟨ht, htc⟩
    · exact (mul_pos_of_neg_of_neg (sub_neg.mpr hct)
        (logit_neg_of_lt_half ht_oo.1 (lt_of_le_of_ne ht hne))).ne' hfx
    · exact (mul_pos (sub_pos.mpr htc)
        (logit_pos_of_gt_half (lt_of_le_of_ne ht (Ne.symm hne)) ht_oo.2)).ne' hfx
  have hf_int_pos : 0 < ∫ x, f x ∂M :=
    (integral_pos_iff_support_of_nonneg_ae (hf_bd.mono fun _ h ↦ h.1) hf_int).mpr hsupp_pos
  let F : ℝ → X → ℝ := fun a x ↦
    (pointwiseCE (ηc x) (ηt x) 1 - pointwiseCE (ηc x) (ηt x) a) / (a - 1)
  have hF_meas : ∀ᶠ a in 𝓝[>] (1 : ℝ), AEStronglyMeasurable (F a) M := Eventually.of_forall fun _ ↦
    (((measurable_pointwiseCE hηc_meas hηt_meas measurable_const).sub
      (measurable_pointwiseCE hηc_meas hηt_meas measurable_const)).div_const
        _).aestronglyMeasurable
  have hF_bound : ∃ C, ∀ᶠ a in 𝓝[>] (1 : ℝ), ∀ᵐ x ∂M, ‖F a x‖ ≤ C := by
    refine ⟨4 * Real.exp (-1), ?_⟩
    filter_upwards [Ioc_mem_nhdsGT one_lt_two] with a ha
    filter_upwards [hηc, hblunt_weak] with x hxc hxb
    simpa only [Real.norm_eq_abs, F] using abs_pointwiseCE_diff_div_le ha hxc hxb
  have hF_lim : ∀ᵐ x ∂M, Tendsto (fun a ↦ F a x) (𝓝[>] (1 : ℝ)) (𝓝 (f x)) := by
    filter_upwards [hηc, hblunt] with x hxc hx_or
    have hd := hasDerivAt_pointwiseCE_diff (c := ηc x) (mem_Ioo_of_strict_or_half hxc hx_or) 1
    rw [alphaTiltedProb_one] at hd
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono (1 : ℝ) fun _ hy ↦ ne_of_gt hy)).congr fun a ↦ by simp [slope_def_field, F]
  have htend := tendsto_integral_filter_of_norm_le_const hF_meas hF_bound hF_lim
  have hev : ∀ᶠ a in 𝓝[>] (1 : ℝ), a ∈ Ioc (1 : ℝ) 2 ∧ 0 < ∫ x, F a x ∂M :=
    Filter.inter_mem (Ioc_mem_nhdsGT one_lt_two) (htend.eventually (lt_mem_nhds hf_int_pos))
  obtain ⟨α₀, hα₀_Ioc, hα₀_pos⟩ := hev.exists
  have hα₀_gt : 1 < α₀ := hα₀_Ioc.1
  have hα₀_Icc : α₀ ∈ Icc (1 : ℝ) 2 := Ioc_subset_Icc_self hα₀_Ioc
  let hint (a : ℝ) (ha : a ∈ Icc (1 : ℝ) 2) :=
    integrable_pointwiseCE_of_isBayesBlunting M hηc_meas hηt_meas hηc hblunt_weak ha
  have hdiff_pos : 0 < popKLDiv M ηt ηc (fun _ ↦ 1) - popKLDiv M ηt ηc (fun _ ↦ α₀) := by
    rw [popKLDiv_sub_popKLDiv_eq_integral_pointwiseCE_diff M
      (hint 1 ⟨le_rfl, by norm_num⟩) (hint α₀ hα₀_Icc)]
    have heq : (fun x ↦ pointwiseCE (ηc x) (ηt x) 1 - pointwiseCE (ηc x) (ηt x) α₀) =
        fun x ↦ (α₀ - 1) * F α₀ x := by
      ext x; dsimp only [F]; have : α₀ - 1 ≠ 0 := sub_ne_zero.mpr hα₀_gt.ne'; field_simp
    rw [heq, integral_const_mul]
    exact mul_pos (sub_pos.mpr hα₀_gt) hα₀_pos
  let αStar : X → ℝ := fun x ↦ αStarPointwise α₀ (ηc x) (ηt x)
  have hαStar_meas := measurable_αStarPointwise α₀ hηc_meas hηt_meas
  have hint_αStar : Integrable (fun x ↦ pointwiseCE (ηc x) (ηt x) (αStar x)) M :=
    Integrable.of_bound
      (measurable_pointwiseCE hηc_meas hηt_meas hαStar_meas).aestronglyMeasurable
      (2 * Real.exp (-1) + Real.log 2)
      ((hηc.and (hblunt.and hblunt_weak)).mono fun x ⟨hxc, hx_or, hxb⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pointwiseCE_nonneg hxc
          (Ioo_subset_Icc_self (mem_Ioo_of_strict_or_half hxc hx_or)) (αStar x))]
        exact (pointwiseCE_αStarPointwise_le hxc hx_or).trans
          (pointwiseCE_le_of_isBayesBlunting hα₀_Icc hxc hxb))
  have hstar_le : popKLDiv M ηt ηc αStar ≤ popKLDiv M ηt ηc (fun _ ↦ α₀) := by
    rw [← sub_nonneg,
      popKLDiv_sub_popKLDiv_eq_integral_pointwiseCE_diff M (hint α₀ hα₀_Icc) hint_αStar]
    exact integral_nonneg_of_ae ((hηc.and hblunt).mono fun _ ⟨hxc, hx_or⟩ ↦
      sub_nonneg.mpr (pointwiseCE_αStarPointwise_le hxc hx_or))
  exact ⟨α₀, hα₀_gt, αStar, hαStar_meas, fun x ↦ one_lt_αStarPointwise hα₀_gt (ηc x) (ηt x),
    hstar_le, sub_pos.mp hdiff_pos⟩

/-- For any probability measure `M` and strictly Bayes blunting twist `(η_c, η_t)` not `M`-a.e.
equal to `1 / 2`, there exist `α₀ > 1` and measurable `α⋆ : X → ℝ` with `α⋆(x) > 1` everywhere
such that `D_KL(η_t, η_c; α⋆) ≤ D_KL(η_t, η_c; α₀) < D_KL(η_t, η_c; 1)`. -/
theorem exists_fixed_and_map_popKLDiv_lt {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηc ηt : X → ℝ}
    (hηc_meas : Measurable ηc) (hηt_meas : Measurable ηt)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1)
    (hblunt : ∀ᵐ x ∂M, IsStrictlyBayesBlunting (ηc x) (ηt x))
    (hne_half : ¬ ∀ᵐ x ∂M, ηt x = 1 / 2) :
    ∃ α₀ : ℝ, 1 < α₀ ∧
      ∃ αStar : X → ℝ, Measurable αStar ∧ (∀ x, 1 < αStar x) ∧
        popKLDiv M ηt ηc αStar ≤ popKLDiv M ηt ηc (fun _ ↦ α₀) ∧
        popKLDiv M ηt ηc (fun _ ↦ α₀) < popKLDiv M ηt ηc (fun _ ↦ 1) :=
  exists_fixed_and_map_popKLDiv_lt_of_blunt_or_half M hηc_meas hηt_meas hηc
    (hblunt.mono fun _ h ↦ Or.inl h) hne_half

/-- Fixed-`α₀` and pointwise `α⋆` KL-divergence ordering under `IsInteriorStrictlyBayesBlunting`
`M`-a.e. -/
theorem exists_fixed_and_map_popKLDiv_lt_of_interior {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηc ηt : X → ℝ}
    (hηc_meas : Measurable ηc) (hηt_meas : Measurable ηt)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1)
    (hblunt : ∀ᵐ x ∂M, IsInteriorStrictlyBayesBlunting (ηc x) (ηt x)) :
    ∃ α₀ : ℝ, 1 < α₀ ∧
      ∃ αStar : X → ℝ, Measurable αStar ∧ (∀ x, 1 < αStar x) ∧
        popKLDiv M ηt ηc αStar ≤ popKLDiv M ηt ηc (fun _ ↦ α₀) ∧
        popKLDiv M ηt ηc (fun _ ↦ α₀) < popKLDiv M ηt ηc (fun _ ↦ 1) := by
  have hne_half : ¬ ∀ᵐ x ∂M, ηt x = 1 / 2 := fun hhalf ↦
    ((hblunt.and hhalf).mono fun x ⟨h1, h2⟩ ↦ by
      rw [h2, isInteriorStrictlyBayesBlunting_iff] at h1
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact lt_irrefl (1 / 2 : ℝ) h).exists.choose_spec
  exact exists_fixed_and_map_popKLDiv_lt M hηc_meas hηt_meas hηc
    (hblunt.mono fun _ h ↦ h.isStrictlyBayesBlunting) hne_half

/-- Symmetric label noise (SLN) fixed-`α₀` and pointwise `α⋆` KL-divergence ordering for
`p ∈ (0, 1 / 2)` and `¬ ∀ᵐ x ∂M, η_c x = 1 / 2`. -/
theorem exists_fixed_and_map_popKLDiv_lt_sln {X : Type*} [MeasurableSpace X] (M : Measure X)
    [IsProbabilityMeasure M] {ηc : X → ℝ} (hηc_meas : Measurable ηc)
    (hηc : ∀ᵐ x ∂M, ηc x ∈ Icc (0 : ℝ) 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hne_half : ¬ ∀ᵐ x ∂M, ηc x = 1 / 2) :
    ∃ α₀ : ℝ, 1 < α₀ ∧
      ∃ αStar : X → ℝ, Measurable αStar ∧ (∀ x, 1 < αStar x) ∧
        popKLDiv M (fun x ↦ slnPosterior p (ηc x)) ηc αStar ≤
          popKLDiv M (fun x ↦ slnPosterior p (ηc x)) ηc (fun _ ↦ α₀) ∧
        popKLDiv M (fun x ↦ slnPosterior p (ηc x)) ηc (fun _ ↦ α₀) <
          popKLDiv M (fun x ↦ slnPosterior p (ηc x)) ηc (fun _ ↦ 1) := by
  let ηt : X → ℝ := fun x ↦ slnPosterior p (ηc x)
  have hηt_meas : Measurable ηt := by
    simp only [ηt, slnPosterior_def]
    exact (hηc_meas.mul_const (1 - p)).add ((measurable_const.sub hηc_meas).mul_const p)
  have hblunt : ∀ᵐ x ∂M, IsStrictlyBayesBlunting (ηc x) (ηt x) ∨ ηt x = 1 / 2 :=
    Eventually.of_forall fun x ↦ if hc : ηc x = 1 / 2
      then Or.inr (by dsimp only [ηt]; rw [hc, slnPosterior_def]; ring)
      else Or.inl (isStrictlyBayesBlunting_slnPosterior hp.1 hp.2.le hc)
  have hne_t : ¬ ∀ᵐ x ∂M, ηt x = 1 / 2 := fun ht_half ↦ hne_half <| ht_half.mono fun x hx ↦ by
    dsimp only [ηt] at hx; rw [slnPosterior_def] at hx
    have hdiff : (1 - 2 * p) * (ηc x - 1 / 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_left (by linarith [hp.2] : 1 - 2 * p ≠ 0)]
  exact exists_fixed_and_map_popKLDiv_lt_of_blunt_or_half M hηc_meas hηt_meas hηc hblunt hne_t

/-- Boundary counterexample at `p = 1 / 2` for strict Bayes blunting without excluding
`η_t = 1 / 2`: on `Unit` with `Measure.dirac ()` and `η_c ≡ 3 / 4`, `IsStrictlyBayesBlunting`
holds pointwise yet `D_KL(η_t, η_c; α₀) = D_KL(η_t, η_c; 1)` for every `α₀ : ℝ`. -/
theorem counterexample_thmALPHABLUNTING_sln_half :
    (∀ _x : Unit, (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1) ∧
    (∀ _x : Unit, IsStrictlyBayesBlunting (3 / 4) (slnPosterior (1 / 2) (3 / 4))) ∧
    (∀ α₀ : ℝ,
      popKLDiv (Measure.dirac ()) (fun _ : Unit ↦ slnPosterior (1 / 2) (3 / 4))
        (fun _ : Unit ↦ (3 / 4 : ℝ)) (fun _ ↦ α₀) =
      popKLDiv (Measure.dirac ()) (fun _ : Unit ↦ slnPosterior (1 / 2) (3 / 4))
        (fun _ : Unit ↦ (3 / 4 : ℝ)) (fun _ ↦ 1)) := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ?_, fun α₀ ↦ ?_⟩
  · exact isStrictlyBayesBlunting_slnPosterior (by norm_num) le_rfl (by norm_num)
  · simp only [popKLDiv, popCrossEntropy, slnPosterior_half, pointwiseCE_half]

end Papers.arxiv_2106_09920
