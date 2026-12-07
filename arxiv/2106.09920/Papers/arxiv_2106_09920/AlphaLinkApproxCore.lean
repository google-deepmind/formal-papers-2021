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

public import Papers.arxiv_2106_09920.Defs
public import Papers.arxiv_2106_09920.CPELosses
public import Papers.arxiv_2106_09920.AlphaLoss
public import Papers.arxiv_2106_09920.PseudoInverseLink

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Link `-L̲^α'`, Its Inverse, and Local Curvature Bounds

Formalizes the canonical link `-L̲^α'`, its clamped inverse `(-L̲^α')⁻¹`, and the exact derivative
and band-local second-derivative bound of the `α`-loss surrogate from Sypherd, Nock, and Sankar,
*Being Properly Improper* (`arXiv:2106.09920v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_09920

open Filter Set
open scoped Topology

/-! ### Section 1: Canonical link `-L̲^α'` and its inverse `(-L̲^α')⁻¹` -/

/-- Canonical link `-L̲^α'(v) = αᶜ (t_{ℓ^α}(v)^{1/αᶜ} - (1 - t_{ℓ^α}(v))^{1/αᶜ})`. -/
noncomputable def alphaNegBayesRiskDeriv (α v : ℝ) : ℝ :=
  holderConj α *
    ((alphaTiltedProb α v) ^ (holderConj α)⁻¹ -
      (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹)

lemma alphaNegBayesRiskDeriv_def (α v : ℝ) :
    alphaNegBayesRiskDeriv α v =
      holderConj α *
        ((alphaTiltedProb α v) ^ (holderConj α)⁻¹ -
          (1 - alphaTiltedProb α v) ^ (holderConj α)⁻¹) := by rfl

/-- On `(0, 1)` for `1 < α`, the Bayes risk of `alphaLoss α` has derivative
`-alphaNegBayesRiskDeriv α v`. -/
theorem hasDerivAt_bayesRisk_alphaLoss_neg {α v : ℝ} (hα : 1 < α) (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (alphaLoss (α : EReal)).bayesRisk (-alphaNegBayesRiskDeriv α v) v := by
  simpa [alphaNegBayesRiskDeriv, neg_mul] using hasDerivAt_bayesRisk_alphaLoss hα hv

@[simp]
theorem alphaNegBayesRiskDeriv_zero (α : ℝ) : alphaNegBayesRiskDeriv α 0 = -holderConj α := by
  rw [alphaNegBayesRiskDeriv_def]
  by_cases h0 : α = 0
  · subst h0; rw [holderConj_def]; simp
  by_cases h1 : α = 1
  · subst h1; rw [holderConj_def]; simp
  have hr : (holderConj α)⁻¹ ≠ 0 := by
    rw [holderConj_def, inv_div]; exact div_ne_zero (sub_ne_zero.mpr h1) h0
  have hp : alphaTiltedProb α 0 = 0 := by
    rw [alphaTiltedProb_def, Real.zero_rpow h0, sub_zero, Real.one_rpow, zero_add, div_one]
  rw [hp, Real.zero_rpow hr, sub_zero, Real.one_rpow]; ring

theorem alphaNegBayesRiskDeriv_half (α : ℝ) : alphaNegBayesRiskDeriv α (1 / 2) = 0 := by
  rw [alphaNegBayesRiskDeriv_def, alphaTiltedProb_half,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

@[simp]
theorem alphaNegBayesRiskDeriv_one (α : ℝ) : alphaNegBayesRiskDeriv α 1 = holderConj α := by
  rw [alphaNegBayesRiskDeriv_def]
  by_cases h0 : α = 0
  · subst h0; rw [holderConj_def]; simp
  by_cases h1 : α = 1
  · subst h1; rw [holderConj_def]; simp
  have hr : (holderConj α)⁻¹ ≠ 0 := by
    rw [holderConj_def, inv_div]; exact div_ne_zero (sub_ne_zero.mpr h1) h0
  have hp : alphaTiltedProb α 1 = 1 := by
    rw [alphaTiltedProb_def, Real.one_rpow, sub_self, Real.zero_rpow h0, add_zero, div_one]
  rw [hp, Real.one_rpow, sub_self, Real.zero_rpow hr]; ring

theorem alphaNegBayesRiskDeriv_one_sub {α v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    alphaNegBayesRiskDeriv α (1 - v) = -alphaNegBayesRiskDeriv α v := by
  rcases hv.1.eq_or_lt with rfl | hv0; · simp
  rcases hv.2.eq_or_lt with rfl | hv1; · simp
  rw [alphaNegBayesRiskDeriv_def, alphaNegBayesRiskDeriv_def,
    alphaTiltedProb_one_sub ⟨hv0, hv1⟩ α, sub_sub_cancel]; ring

private lemma holderConj_pos_of_one_lt {α : ℝ} (hα : 1 < α) : 0 < holderConj α := by
  rw [holderConj_def]; exact div_pos (by linarith) (by linarith)

/-- Continuity of `alphaNegBayesRiskDeriv α` on `[0, 1]` for `1 < α`. -/
theorem continuousOn_alphaNegBayesRiskDeriv {α : ℝ} (hα : 1 < α) :
    ContinuousOn (alphaNegBayesRiskDeriv α) (Icc 0 1) := by
  have hα0 : 0 < α := by linarith
  have hr : 0 ≤ (holderConj α)⁻¹ := (inv_pos.mpr (holderConj_pos_of_one_lt hα)).le
  have hp : ContinuousOn (alphaTiltedProb α) (Icc 0 1) := by
    have hn : Continuous (fun v : ℝ ↦ v ^ α) := continuous_id.rpow_const fun _ ↦ Or.inr hα0.le
    have hd : Continuous (fun v : ℝ ↦ v ^ α + (1 - v) ^ α) :=
      hn.add ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hα0.le)
    refine (hn.continuousOn.div hd.continuousOn fun v hv ↦ ?_).congr
      (fun v _ ↦ by simp [alphaTiltedProb_def])
    rcases hv.1.eq_or_lt with rfl | hv0
    · simp [Real.zero_rpow hα0.ne']
    exact (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hv0 α)
      (Real.rpow_nonneg (sub_nonneg.mpr hv.2) α)).ne'
  have hrp : Continuous (fun p : ℝ ↦ p ^ (holderConj α)⁻¹) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hr
  exact (continuousOn_const.mul ((hrp.continuousOn.comp hp (fun _ _ ↦ mem_univ _)).sub
    (hrp.continuousOn.comp (continuousOn_const.sub hp) (fun _ _ ↦ mem_univ _)))).congr
    fun _ _ ↦ (alphaNegBayesRiskDeriv_def _ _).symm

/-- Strict monotonicity of `alphaNegBayesRiskDeriv α` on `[0, 1]` for `1 < α`. -/
theorem strictMonoOn_alphaNegBayesRiskDeriv {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (alphaNegBayesRiskDeriv α) (Icc 0 1) := by
  have hα0 : 0 < α := by linarith
  have hc := holderConj_pos_of_one_lt hα
  have hr : 0 < (holderConj α)⁻¹ := inv_pos.mpr hc
  intro v₁ hv₁ v₂ hv₂ hlt
  have hv₁1 : 0 < 1 - v₁ := by linarith [hv₂.2]
  have hd1 : 0 < v₁ ^ α + (1 - v₁) ^ α :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hv₁.1 α) (Real.rpow_pos_of_pos hv₁1 α)
  have hd2 : 0 < v₂ ^ α + (1 - v₂) ^ α :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hv₁.1.trans_lt hlt) α)
      (Real.rpow_nonneg (sub_nonneg.mpr hv₂.2) α)
  have h2le : (1 - v₂) ^ α ≤ (1 - v₁) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hv₂.2) (by linarith) hα0.le
  have h1lt : v₁ ^ α < v₂ ^ α := Real.rpow_lt_rpow hv₁.1 hlt hα0
  have hp : alphaTiltedProb α v₁ < alphaTiltedProb α v₂ := by
    rw [alphaTiltedProb_def, alphaTiltedProb_def, div_lt_div_iff₀ hd1 hd2]
    linarith [mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg hv₁.1 α),
      mul_lt_mul_of_pos_right h1lt (Real.rpow_pos_of_pos hv₁1 α)]
  have hp_mem : ∀ v ∈ Icc (0 : ℝ) 1, alphaTiltedProb α v ∈ Icc (0 : ℝ) 1 := fun v hv ↦ by
    rcases hv.1.eq_or_lt with rfl | h0
    · rw [alphaTiltedProb_def, Real.zero_rpow hα0.ne']; norm_num
    rcases hv.2.eq_or_lt with rfl | h1
    · rw [alphaTiltedProb_def, sub_self, Real.zero_rpow hα0.ne', Real.one_rpow]; norm_num
    exact Ioo_subset_Icc_self (alphaTiltedProb_mem_Ioo ⟨h0, h1⟩ α)
  have h1 : (alphaTiltedProb α v₁) ^ (holderConj α)⁻¹ <
      (alphaTiltedProb α v₂) ^ (holderConj α)⁻¹ := Real.rpow_lt_rpow (hp_mem v₁ hv₁).1 hp hr
  have h2 : (1 - alphaTiltedProb α v₂) ^ (holderConj α)⁻¹ <
      (1 - alphaTiltedProb α v₁) ^ (holderConj α)⁻¹ :=
    Real.rpow_lt_rpow (sub_nonneg.mpr (hp_mem v₂ hv₂).2) (by linarith) hr
  rw [alphaNegBayesRiskDeriv_def, alphaNegBayesRiskDeriv_def]
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- Clamped inverse `(-L̲^α')⁻¹` of the canonical link `alphaNegBayesRiskDeriv α`. -/
noncomputable def alphaInvNegBayesRiskDeriv (α z : ℝ) : ℝ :=
  if z ≤ -holderConj α then 0
  else if holderConj α ≤ z then 1
  else Function.invFunOn (alphaNegBayesRiskDeriv α) (Icc 0 1) z

lemma alphaInvNegBayesRiskDeriv_def (α z : ℝ) :
    alphaInvNegBayesRiskDeriv α z =
      if z ≤ -holderConj α then 0
      else if holderConj α ≤ z then 1
      else Function.invFunOn (alphaNegBayesRiskDeriv α) (Icc 0 1) z := by rfl

private lemma alphaNegBayesRiskDeriv_surjOn {α : ℝ} (hα : 1 < α) :
    Icc (-holderConj α) (holderConj α) ⊆ alphaNegBayesRiskDeriv α '' Icc 0 1 := by
  have himg := intermediate_value_Icc zero_le_one (continuousOn_alphaNegBayesRiskDeriv hα)
  rw [alphaNegBayesRiskDeriv_zero, alphaNegBayesRiskDeriv_one] at himg
  exact himg

private lemma alphaInv_le {α z : ℝ} (h : z ≤ -holderConj α) :
    alphaInvNegBayesRiskDeriv α z = 0 :=
  alphaInvNegBayesRiskDeriv_def α z ▸ ite_eq_left_iff.mpr (absurd h)

private lemma alphaInv_ge {α z : ℝ} (hα : 1 < α) (h : holderConj α ≤ z) :
    alphaInvNegBayesRiskDeriv α z = 1 := by
  have hc := holderConj_pos_of_one_lt hα
  rw [alphaInvNegBayesRiskDeriv_def]
  split_ifs
  · linarith
  · rfl

/-- For `1 < α`, `alphaInvNegBayesRiskDeriv α z` takes values in `[0, 1]` for all `z : ℝ`. -/
theorem alphaInvNegBayesRiskDeriv_mem_Icc {α : ℝ} (hα : 1 < α) (z : ℝ) :
    alphaInvNegBayesRiskDeriv α z ∈ Icc (0 : ℝ) 1 := by
  rw [alphaInvNegBayesRiskDeriv_def]
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact Function.invFunOn_mem
      (alphaNegBayesRiskDeriv_surjOn hα ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩)

/-- Right inverse: `alphaNegBayesRiskDeriv α (alphaInvNegBayesRiskDeriv α z) = z` on
`[-αᶜ, αᶜ]`. -/
theorem alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv {α z : ℝ} (hα : 1 < α)
    (hz : z ∈ Icc (-holderConj α) (holderConj α)) :
    alphaNegBayesRiskDeriv α (alphaInvNegBayesRiskDeriv α z) = z := by
  rw [alphaInvNegBayesRiskDeriv_def]
  split_ifs with h1 h2
  · rw [alphaNegBayesRiskDeriv_zero]; linarith [hz.1]
  · rw [alphaNegBayesRiskDeriv_one]; linarith [hz.2]
  · exact Function.invFunOn_eq (alphaNegBayesRiskDeriv_surjOn hα hz)

/-- Left inverse: `alphaInvNegBayesRiskDeriv α (alphaNegBayesRiskDeriv α v) = v` on `[0, 1]`. -/
theorem alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv {α v : ℝ} (hα : 1 < α)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    alphaInvNegBayesRiskDeriv α (alphaNegBayesRiskDeriv α v) = v := by
  have hsm := strictMonoOn_alphaNegBayesRiskDeriv hα
  rcases hv.1.eq_or_lt with rfl | hv0; · rw [alphaNegBayesRiskDeriv_zero, alphaInv_le le_rfl]
  rcases hv.2.eq_or_lt with rfl | hv1; · rw [alphaNegBayesRiskDeriv_one, alphaInv_ge hα le_rfl]
  have h1 : -holderConj α < alphaNegBayesRiskDeriv α v :=
    alphaNegBayesRiskDeriv_zero α ▸ hsm ⟨le_rfl, zero_le_one⟩ hv hv0
  have h2 : alphaNegBayesRiskDeriv α v < holderConj α :=
    alphaNegBayesRiskDeriv_one α ▸ hsm hv ⟨zero_le_one, le_rfl⟩ hv1
  rw [alphaInvNegBayesRiskDeriv_def]
  split_ifs
  · linarith
  · linarith
  · exact hsm.injOn.leftInvOn_invFunOn hv

@[simp]
theorem alphaInvNegBayesRiskDeriv_zero {α : ℝ} (hα : 1 < α) :
    alphaInvNegBayesRiskDeriv α 0 = 1 / 2 := by
  rw [← alphaNegBayesRiskDeriv_half α]
  exact alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα ⟨by norm_num, by norm_num⟩

theorem alphaInvNegBayesRiskDeriv_neg {α : ℝ} (hα : 1 < α) (z : ℝ) :
    alphaInvNegBayesRiskDeriv α (-z) = 1 - alphaInvNegBayesRiskDeriv α z := by
  have hc := holderConj_pos_of_one_lt hα
  by_cases h1 : z ≤ -holderConj α
  · rw [alphaInv_le h1, alphaInv_ge hα (by linarith), sub_zero]
  by_cases h2 : holderConj α ≤ z
  · rw [alphaInv_ge hα h2, alphaInv_le (by linarith), sub_self]
  have hz : z ∈ Icc (-holderConj α) (holderConj α) := ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
  have hv := alphaInvNegBayesRiskDeriv_mem_Icc hα z
  have hv1 : 1 - alphaInvNegBayesRiskDeriv α z ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  nth_rw 1 [← alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα hz]
  rw [← alphaNegBayesRiskDeriv_one_sub hv]
  exact alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα hv1

theorem strictMonoOn_alphaInvNegBayesRiskDeriv {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (alphaInvNegBayesRiskDeriv α) (Icc (-holderConj α) (holderConj α)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  by_contra hle
  have hm := (strictMonoOn_alphaNegBayesRiskDeriv hα).monotoneOn
    (alphaInvNegBayesRiskDeriv_mem_Icc hα z₂) (alphaInvNegBayesRiskDeriv_mem_Icc hα z₁)
    (not_lt.mp hle)
  rw [alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα hz₂,
    alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα hz₁] at hm
  linarith

theorem monotone_alphaInvNegBayesRiskDeriv {α : ℝ} (hα : 1 < α) :
    Monotone (alphaInvNegBayesRiskDeriv α) := by
  have hc := holderConj_pos_of_one_lt hα
  intro a b hab
  by_cases ha : a ≤ -holderConj α
  · rw [alphaInv_le ha]; exact (alphaInvNegBayesRiskDeriv_mem_Icc hα b).1
  by_cases hb : holderConj α ≤ b
  · rw [alphaInv_ge hα hb]; exact (alphaInvNegBayesRiskDeriv_mem_Icc hα a).2
  exact (strictMonoOn_alphaInvNegBayesRiskDeriv hα).monotoneOn
    ⟨(not_le.mp ha).le, hab.trans (not_le.mp hb).le⟩
    ⟨(not_le.mp ha).le.trans hab, (not_le.mp hb).le⟩ hab

theorem continuous_alphaInvNegBayesRiskDeriv {α : ℝ} (hα : 1 < α) :
    Continuous (alphaInvNegBayesRiskDeriv α) := by
  have hc := holderConj_pos_of_one_lt hα; set c := holderConj α
  have hc_mid : ContinuousOn (alphaInvNegBayesRiskDeriv α) (Icc (-c) c) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    refine ⟨alphaNegBayesRiskDeriv α '' (Icc 0 1 ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        ((continuousOn_alphaNegBayesRiskDeriv hα).mono inter_subset_left)).isClosed, ?_⟩
    ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hzC, hz⟩
      exact ⟨⟨_, ⟨alphaInvNegBayesRiskDeriv_mem_Icc hα z, hzC⟩,
        alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα hz⟩, hz⟩
    · rintro ⟨⟨v, ⟨hv, hvC⟩, rfl⟩, hz⟩
      rw [alphaInvNegBayesRiskDeriv_alphaNegBayesRiskDeriv hα hv]
      exact ⟨hvC, hz⟩
  have hc_lo : ContinuousOn (alphaInvNegBayesRiskDeriv α) (Iic (-c)) :=
    continuousOn_const.congr fun _ (hz : _ ≤ -c) ↦ alphaInv_le hz
  have hc_hi : ContinuousOn (alphaInvNegBayesRiskDeriv α) (Ici c) :=
    continuousOn_const.congr fun _ (hz : c ≤ _) ↦ alphaInv_ge hα hz
  refine continuousOn_univ.mp ?_; rw [← Iic_union_Ici (a := -c)]
  refine hc_lo.union_of_isClosed ?_ isClosed_Iic isClosed_Ici
  rw [← Icc_union_Ici_eq_Ici (by linarith : -c ≤ c)]
  exact hc_mid.union_of_isClosed hc_hi isClosed_Icc isClosed_Ici

/-! ### Section 2: Exact surrogate derivative and local second-derivative bound -/

private lemma bayesRisk_alphaLoss_le_endpoint {α v : ℝ} (hα : 1 < α) (hv : v ∈ Icc (0 : ℝ) 1) :
    (alphaLoss (α : EReal)).bayesRisk v ≤ holderConj α * v ∧
      (alphaLoss (α : EReal)).bayesRisk v ≤ holderConj α * (1 - v) := by
  have hα0 : 0 < α := by linarith
  have hc := (holderConj_pos_of_one_lt hα).le
  rw [bayesRisk_alphaLoss_of_one_lt hα hv]
  have h1 : 1 - v ≤ (v ^ α + (1 - v) ^ α) ^ α⁻¹ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hv.2) α)
      (le_add_of_nonneg_left (Real.rpow_nonneg hv.1 α)) (inv_pos.mpr hα0).le
    rw [← Real.rpow_mul (sub_nonneg.mpr hv.2), mul_inv_cancel₀ hα0.ne', Real.rpow_one] at h; exact h
  have h2 : v ≤ (v ^ α + (1 - v) ^ α) ^ α⁻¹ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hv.1 α)
      (le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.mpr hv.2) α)) (inv_pos.mpr hα0).le
    rw [← Real.rpow_mul hv.1, mul_inv_cancel₀ hα0.ne', Real.rpow_one] at h; exact h
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hc, mul_le_mul_of_nonneg_left (by linarith) hc⟩

private lemma surrogateLoss_alphaLoss_eq {α : ℝ} (hα : 1 < α) (z : ℝ) :
    (alphaLoss (α : EReal)).surrogateLoss z =
      -z * alphaInvNegBayesRiskDeriv α (-z) +
        (alphaLoss (α : EReal)).bayesRisk (alphaInvNegBayesRiskDeriv α (-z)) := by
  have hα_ne : ((α : ℝ) : EReal) ≠ 0 := by exact_mod_cast (by linarith : α ≠ 0)
  have hwb := isWellBehaved_alphaLoss hα_ne
  set vStar := alphaInvNegBayesRiskDeriv α (-z)
  have hvStar_mem := alphaInvNegBayesRiskDeriv_mem_Icc hα (-z)
  rw [CPELoss.surrogateLoss_def]; refine IsGreatest.csSup_eq ⟨⟨vStar, hvStar_mem, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩; dsimp only
  by_cases h1 : holderConj α ≤ z
  · have hL0 : (alphaLoss (α : EReal)).bayesRisk 0 = 0 := by
      simp [bayesRisk_alphaLoss_of_one_lt hα, (by linarith : α ≠ 0)]
    rw [show vStar = 0 from alphaInv_le (by linarith), hL0, mul_zero, add_zero]
    linarith [(bayesRisk_alphaLoss_le_endpoint hα hv).1, mul_le_mul_of_nonneg_right h1 hv.1]
  by_cases h2 : z ≤ -holderConj α
  · have hL1 : (alphaLoss (α : EReal)).bayesRisk 1 = 0 := by
      simp [bayesRisk_alphaLoss_of_one_lt hα, (by linarith : α ≠ 0)]
    rw [show vStar = 1 from alphaInv_ge hα (by linarith), hL1, mul_one, add_zero]
    linarith [(bayesRisk_alphaLoss_le_endpoint hα hv).2,
      mul_le_mul_of_nonneg_right (by linarith : holderConj α ≤ -z) (sub_nonneg.mpr hv.2)]
  have hc := holderConj_pos_of_one_lt hα
  have hzm : -z ∈ Ioo (-holderConj α) (holderConj α) := ⟨by linarith, by linarith⟩
  have hsm := strictMonoOn_alphaInvNegBayesRiskDeriv hα
  have hv_pos : 0 < vStar :=
    alphaInv_le le_rfl ▸ hsm ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hzm) hzm.1
  have hv_lt : vStar < 1 :=
    alphaInv_ge hα le_rfl ▸ hsm (Ioo_subset_Icc_self hzm) ⟨by linarith, le_rfl⟩ hzm.2
  have hd : HasDerivAt (alphaLoss (α : EReal)).bayesRisk z vStar := by
    have h := hasDerivAt_bayesRisk_alphaLoss_neg hα ⟨hv_pos, hv_lt⟩
    rw [alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα (Ioo_subset_Icc_self hzm),
      neg_neg] at h; exact h
  have hconc := CPELoss.concaveOn_bayesRisk hwb
  rcases lt_trichotomy v vStar with hlt | rfl | hgt
  · have hs := hconc.le_slope_of_hasDerivAt hv hvStar_mem hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith
  · exact le_rfl
  · have hs := hconc.slope_le_of_hasDerivAt hvStar_mem hv hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hs; linarith

/-- Exact derivative of the `α`-loss surrogate loss on all of `ℝ` for `1 < α`. -/
theorem hasDerivAt_surrogateLoss_alphaLoss {α : ℝ} (hα : 1 < α) (z : ℝ) :
    HasDerivAt (alphaLoss (α : EReal)).surrogateLoss (-alphaInvNegBayesRiskDeriv α (-z)) z := by
  have hα_ne : ((α : ℝ) : EReal) ≠ 0 := by exact_mod_cast (by linarith : α ≠ 0)
  have hwb := isWellBehaved_alphaLoss hα_ne
  set F := (alphaLoss (α : EReal)).surrogateLoss; set g := alphaInvNegBayesRiskDeriv α
  have hdiff : ∀ a b : ℝ, -g (-a) * (b - a) ≤ F b - F a := fun a b ↦ by
    have hFa := surrogateLoss_alphaLoss_eq hα a
    have hFb : -b * g (-a) + (alphaLoss (α : EReal)).bayesRisk (g (-a)) ≤ F b := by
      dsimp [F]; rw [CPELoss.surrogateLoss_def]
      exact le_csSup ((isCompact_Icc.image_of_continuousOn
        ((continuousOn_const.mul continuousOn_id).add
          (CPELoss.continuousOn_bayesRisk hwb))).bddAbove)
        ⟨g (-a), alphaInvNegBayesRiskDeriv_mem_Icc hα (-a), rfl⟩
    linarith
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hcont : ContinuousAt (fun w : ℝ ↦ |g (-w) - g (-z)|) z :=
    (((continuous_alphaInvNegBayesRiskDeriv hα).comp continuous_neg).sub
      continuous_const).abs.continuousAt
  have hzero : Tendsto (fun w : ℝ ↦ |g (-w) - g (-z)|) (𝓝[≠] z) (𝓝 0) := by
    have hz0 : |g (-z) - g (-z)| = 0 := by simp
    simpa [ContinuousAt, hz0] using hcont.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ z)
  rw [Real.norm_eq_abs, slope_def_field]
  have hlo := hdiff z w; have hhi := hdiff w z
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have h1 : (F w - F z) / (w - z) ≤ -g (-z) :=
    (div_le_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith)
    have h2 : -g (-w) ≤ (F w - F z) / (w - z) :=
      (le_div_iff_of_neg (sub_neg.mpr hlt)).mpr (by linarith)
    rw [abs_le]
    exact ⟨by linarith [le_abs_self (g (-w) - g (-z))], by linarith [abs_nonneg (g (-w) - g (-z))]⟩
  · have h1 : -g (-z) ≤ (F w - F z) / (w - z) := (le_div_iff₀ (sub_pos.mpr hgt)).mpr (by linarith)
    have h2 : (F w - F z) / (w - z) ≤ -g (-w) := (div_le_iff₀ (sub_pos.mpr hgt)).mpr (by linarith)
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg (g (-w) - g (-z))], by linarith [neg_abs_le (g (-w) - g (-z))]⟩

/-- Interior derivative of `alphaNegBayesRiskDeriv α` on `(0, 1)` for `1 < α`. -/
theorem hasDerivWithinAt_alphaNegBayesRiskDeriv_Ioo {α v : ℝ} (hα : 1 < α)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (alphaNegBayesRiskDeriv α)
      (α * (v * (1 - v)) ^ (α - 2) * (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2)) v := by
  have hα0 : 0 < α := by linarith
  have hv0 : 0 < v := hv.1; have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hc := holderConj_pos_of_one_lt hα
  set S : ℝ := v ^ α + (1 - v) ^ α
  have hS : 0 < S := add_pos (Real.rpow_pos_of_pos hv0 α) (Real.rpow_pos_of_pos hv1 α)
  set p := alphaTiltedProb α v; have hp_mem := alphaTiltedProb_mem_Ioo hv α
  have hdv := (hasDerivAt_id v).rpow_const (p := α) (Or.inl hv0.ne')
  have hd1v := ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)).rpow_const
    (p := α) (Or.inl hv1.ne')
  have hdp : HasDerivAt (alphaTiltedProb α) (α * (v * (1 - v)) ^ (α - 1) / S ^ 2) v := by
    refine ((hdv.fun_div (hdv.fun_add hd1v) hS.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ alphaTiltedProb_def α w)).congr_deriv ?_
    have hmul : v ^ (α - 1) * (1 - v) ^ (α - 1) = (v * (1 - v)) ^ (α - 1) :=
      (Real.mul_rpow hv0.le hv1.le).symm
    have hpowv : v ^ α = v * v ^ (α - 1) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hv0, Real.rpow_one]
      ring
    have hpow1v : (1 - v) ^ α = (1 - v) * (1 - v) ^ (α - 1) := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hv1, Real.rpow_one]
      ring
    calc ((1 * α * v ^ (α - 1)) * S - v ^ α * (1 * α * v ^ (α - 1) +
          (0 - 1) * α * (1 - v) ^ (α - 1))) / S ^ 2
      _ = α * ((v ^ (α - 1) * (1 - v) ^ (α - 1)) * ((1 - v) + v)) / S ^ 2 := by
        dsimp [S]; rw [hpowv, hpow1v]; ring
      _ = α * (v * (1 - v)) ^ (α - 1) / S ^ 2 := by rw [hmul]; ring
  set r := (holderConj α)⁻¹
  have hd1 := hdp.rpow_const (p := r) (Or.inl hp_mem.1.ne')
  have hd2 := ((hasDerivAt_const v (1 : ℝ)).fun_sub hdp).rpow_const (p := r)
    (Or.inl (sub_pos.mpr hp_mem.2).ne')
  refine ((hd1.fun_sub hd2).const_mul (holderConj α)).congr_deriv ?_
  have hr_sub : r - 1 = -α⁻¹ := by
    dsimp [r]; rw [holderConj_def, inv_div]; field_simp [hα0.ne']; ring
  have h1p : 1 - p = (1 - v) ^ α / S := by
    dsimp [p]; rw [alphaTiltedProb_def]; dsimp [S]; field_simp [hS.ne']; ring
  have hp_pow : p ^ (-α⁻¹) = S ^ α⁻¹ * v⁻¹ := by
    dsimp [p]; rw [alphaTiltedProb_def]; dsimp [S] at hS ⊢
    rw [Real.rpow_neg (div_nonneg (Real.rpow_nonneg hv0.le α) hS.le),
      Real.div_rpow (Real.rpow_nonneg hv0.le α) hS.le, inv_div, ← Real.rpow_mul hv0.le,
      mul_inv_cancel₀ hα0.ne', Real.rpow_one, div_eq_mul_inv]
  have h1p_pow : (1 - p) ^ (-α⁻¹) = S ^ α⁻¹ * (1 - v)⁻¹ := by
    rw [h1p, Real.rpow_neg (div_nonneg (Real.rpow_nonneg hv1.le α) hS.le),
      Real.div_rpow (Real.rpow_nonneg hv1.le α) hS.le, inv_div, ← Real.rpow_mul hv1.le,
      mul_inv_cancel₀ hα0.ne', Real.rpow_one, div_eq_mul_inv]
  have hvv : (v * (1 - v)) ^ (α - 1) * (v * (1 - v))⁻¹ = (v * (1 - v)) ^ (α - 2) := by
    rw [← Real.rpow_neg_one (v * (1 - v)), ← Real.rpow_add (mul_pos hv0 hv1)]; congr 1; ring
  have hSS : S ^ α⁻¹ / S ^ 2 = S ^ (α⁻¹ - 2) := by rw [← Real.rpow_two S, Real.rpow_sub hS]
  have hcr : holderConj α * r = 1 := mul_inv_cancel₀ hc.ne'
  dsimp only [p] at hp_pow h1p_pow; rw [hr_sub, hp_pow, h1p_pow]
  calc holderConj α * ((α * (v * (1 - v)) ^ (α - 1) / S ^ 2) * r * (S ^ α⁻¹ * v⁻¹) -
        (0 - α * (v * (1 - v)) ^ (α - 1) / S ^ 2) * r * (S ^ α⁻¹ * (1 - v)⁻¹))
    _ = (holderConj α * r) * (α * ((v * (1 - v)) ^ (α - 1) * (v⁻¹ + (1 - v)⁻¹)) *
          (S ^ α⁻¹ / S ^ 2)) := by ring
    _ = α * ((v * (1 - v)) ^ (α - 1) * (v * (1 - v))⁻¹) * (S ^ α⁻¹ / S ^ 2) := by
      rw [hcr, one_mul, show v⁻¹ + (1 - v)⁻¹ = (v * (1 - v))⁻¹ by
        field_simp [hv0.ne', hv1.ne']; ring]
    _ = α * (v * (1 - v)) ^ (α - 2) * S ^ (α⁻¹ - 2) := by rw [hvv, hSS]

/-- On every compact interior margin band `[-(αᶜ - δ), αᶜ - δ]`, the second derivative of the
`α`-loss surrogate is uniformly bounded above by a positive constant. -/
theorem secondDeriv_surrogateLoss_alphaLoss_le {α δ : ℝ} (hα : 1 < α)
    (hδ : δ ∈ Ioo (0 : ℝ) (holderConj α)) :
    ∃ C > 0, ∀ z ∈ Ioo (-(holderConj α - δ)) (holderConj α - δ),
      deriv^[2] (alphaLoss (α : EReal)).surrogateLoss z ≤ C := by
  have hα0 : 0 < α := by linarith
  have hc := holderConj_pos_of_one_lt hα
  set g := alphaInvNegBayesRiskDeriv α; set a := g (-(holderConj α - δ)); set b :=
    g (holderConj α - δ)
  have hsm := strictMonoOn_alphaInvNegBayesRiskDeriv hα
  have ha_pos : 0 < a := alphaInv_le le_rfl ▸ hsm ⟨le_rfl, by linarith⟩
    ⟨by linarith [hδ.1], by linarith [hδ.1, hδ.2]⟩ (by linarith [hδ.1])
  have hb_lt : b < 1 := alphaInv_ge hα le_rfl ▸ hsm ⟨by linarith [hδ.1, hδ.2], by linarith [hδ.1]⟩
    ⟨by linarith, le_rfl⟩ (by linarith [hδ.1])
  let φ : ℝ → ℝ := fun v ↦ (α * (v * (1 - v)) ^ (α - 2) * (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2))⁻¹
  have hφ_cont : ContinuousOn φ (Icc a b) := by
    have h1 : ContinuousOn (fun v : ℝ ↦ (v * (1 - v)) ^ (α - 2)) (Icc a b) :=
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const fun v hv ↦
        Or.inl (mul_pos (ha_pos.trans_le hv.1) (sub_pos.mpr (hv.2.trans_lt hb_lt))).ne'
    have h1a : ContinuousOn (fun v : ℝ ↦ v ^ α) (Icc a b) :=
      continuousOn_id.rpow_const fun v (hv : v ∈ Icc a b) ↦ Or.inl (ha_pos.trans_le hv.1).ne'
    have h1b : ContinuousOn (fun v : ℝ ↦ (1 - v) ^ α) (Icc a b) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun v (hv : v ∈ Icc a b) ↦
        Or.inl (sub_pos.mpr (hv.2.trans_lt hb_lt)).ne'
    have h2 : ContinuousOn (fun v : ℝ ↦ (v ^ α + (1 - v) ^ α) ^ (α⁻¹ - 2)) (Icc a b) :=
      (h1a.add h1b).rpow_const fun v (hv : v ∈ Icc a b) ↦ Or.inl (add_pos
        (Real.rpow_pos_of_pos (ha_pos.trans_le hv.1) α)
        (Real.rpow_pos_of_pos (sub_pos.mpr (hv.2.trans_lt hb_lt)) α)).ne'
    refine ((continuousOn_const.mul h1).mul h2).inv₀ fun v hv ↦ ?_
    exact mul_ne_zero (mul_ne_zero hα0.ne'
      (Real.rpow_pos_of_pos (mul_pos (ha_pos.trans_le hv.1)
        (sub_pos.mpr (hv.2.trans_lt hb_lt))) _).ne')
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (ha_pos.trans_le hv.1) α)
        (Real.rpow_pos_of_pos (sub_pos.mpr (hv.2.trans_lt hb_lt)) α)) _).ne'
  obtain ⟨vmax, hvmax, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, le_rfl, monotone_alphaInvNegBayesRiskDeriv hα (by linarith [hδ.2])⟩ hφ_cont
  have hφ_pos : 0 < φ vmax := inv_pos.mpr <| mul_pos (mul_pos hα0
    (Real.rpow_pos_of_pos (mul_pos (ha_pos.trans_le hvmax.1)
      (sub_pos.mpr (hvmax.2.trans_lt hb_lt))) _))
    (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos (ha_pos.trans_le hvmax.1) α)
      (Real.rpow_pos_of_pos (sub_pos.mpr (hvmax.2.trans_lt hb_lt)) α)) _)
  refine ⟨φ vmax, hφ_pos, fun z hz ↦ ?_⟩
  have hderiv_eq : deriv (alphaLoss (α : EReal)).surrogateLoss = fun w ↦ g w - 1 := by
    ext w; rw [(hasDerivAt_surrogateLoss_alphaLoss hα w).deriv,
      alphaInvNegBayesRiskDeriv_neg hα]; ring
  have hgv_mem : g z ∈ Icc a b :=
    ⟨monotone_alphaInvNegBayesRiskDeriv hα hz.1.le, monotone_alphaInvNegBayesRiskDeriv hα hz.2.le⟩
  have hgv_oo : g z ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos.trans_le hgv_mem.1, hgv_mem.2.trans_lt hb_lt⟩
  have hne0 : α * (g z * (1 - g z)) ^ (α - 2) * (g z ^ α + (1 - g z) ^ α) ^ (α⁻¹ - 2) ≠ 0 :=
    (mul_pos (mul_pos hα0 (Real.rpow_pos_of_pos (mul_pos hgv_oo.1 (sub_pos.mpr hgv_oo.2)) _))
      (Real.rpow_pos_of_pos (add_pos (Real.rpow_pos_of_pos hgv_oo.1 α)
        (Real.rpow_pos_of_pos (sub_pos.mpr hgv_oo.2) α)) _)).ne'
  have hinv_deriv : HasDerivAt g (φ (g z)) z := by
    refine (hasDerivWithinAt_alphaNegBayesRiskDeriv_Ioo hα hgv_oo).of_local_left_inverse
      (continuous_alphaInvNegBayesRiskDeriv hα).continuousAt hne0 ?_
    filter_upwards [Ioo_mem_nhds (by linarith [hz.1, hδ.1] : -holderConj α < z)
      (by linarith [hz.2, hδ.1] : z < holderConj α)] with y hy
    exact alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα (Ioo_subset_Icc_self hy)
  change deriv (deriv (alphaLoss (α : EReal)).surrogateLoss) z ≤ φ vmax
  rw [hderiv_eq, (hinv_deriv.sub_const 1).deriv]; exact hmax hgv_mem

end Papers.arxiv_2106_09920
