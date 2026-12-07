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
public import Papers.arxiv_2106_09920.AlphaLinkApproxCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Canonical Link Approximation `edgeALPHA` and Edge-Discrepancy Chain `(chainINEQ)`

Formalizes the non-asymptotic horizontal approximation bound `edgeALPHA` and the edge-discrepancy
chain `chainINEQ` from Sypherd, Nock, and Sankar, *Being Properly Improper* (`arXiv:2106.09920v2`),
under standard Lean axioms, building on `AlphaLinkApproxCore`.
-/

public section

namespace Papers.arxiv_2106_09920

open Filter Set
open scoped Topology

private lemma holderConj_pos_of_one_lt {α : ℝ} (hα : 1 < α) : 0 < holderConj α := by
  rw [holderConj_def]; exact div_pos (by linarith) (by linarith)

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

/-! ### Section 3: Forbidden interval and non-asymptotic `edgeALPHA` approximation -/

/-- Forbidden boundary interval `I_α = ±αᶜ · [1 - 1 / α⁴, 1]` (`main.tex:1749`). -/
noncomputable def forbiddenInterval (α : ℝ) : Set ℝ :=
  (fun x ↦ -(holderConj α) * x) '' Icc (1 - 1 / α ^ 4) 1 ∪
    (fun x ↦ holderConj α * x) '' Icc (1 - 1 / α ^ 4) 1

lemma mem_forbiddenInterval_iff (α z : ℝ) :
    z ∈ forbiddenInterval α ↔
      (∃ x ∈ Icc (1 - 1 / α ^ 4) 1, -(holderConj α) * x = z) ∨
        (∃ x ∈ Icc (1 - 1 / α ^ 4) 1, holderConj α * x = z) := by rfl

private lemma log_one_add_le_pade {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (6 + x) / (6 + 4 * x) := by
  let φ : ℝ → ℝ := fun t ↦ t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt φ (4 * t ^ 3 / ((6 + 4 * t) ^ 2 * (1 + t))) t := by
    intro t ht
    have hd1 : 6 + 4 * t ≠ 0 := by linarith [ht.out]
    have hd2 : 1 + t ≠ 0 := by linarith [ht.out]
    have h1 := (hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (6 : ℝ)).fun_add (hasDerivAt_id' t))
    have h2 : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s) 4 t := by
      simpa using (hasDerivAt_const t (6 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul (4 : ℝ))
    have hl := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log hd2
    refine ((h1.fun_div h2 hd1).fun_sub hl).congr_deriv ?_
    rw [div_sub_div _ _ (pow_ne_zero 2 hd1) hd2,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd1) hd2) (mul_ne_zero (pow_ne_zero 2 hd1) hd2)]
    ring
  have hmono : MonotoneOn φ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : t ∈ Ici (0 : ℝ) := interior_subset ht; rw [(hd t ht0).deriv]
        exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht0.out 3))
          (mul_nonneg (sq_nonneg _) (by linarith [ht0.out]))
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [φ, zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at h0; linarith

private lemma exp_neg_ge_pade {x : ℝ} (hx : 0 ≤ x) :
    (2 - x) / (2 + x) ≤ Real.exp (-x) := by
  let ψ : ℝ → ℝ := fun t ↦ (2 + t) * Real.exp (-t) - (2 - t)
  have hd : ∀ t : ℝ, HasDerivAt ψ (1 - (1 + t) * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    exact ((h1.fun_mul h2).fun_sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn ψ (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hd t).deriv]
        have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hexp; linarith
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  simp only [ψ, add_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at h0
  rw [div_le_iff₀ (by linarith)]; linarith

private lemma pade_poly_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let c0 : ℝ := 14 / 25
    let y : ℝ := (1 + t) * (1 - c0 * t) / (1 + c0 * t)
    t * (y * (6 + y) / (6 + 4 * y)) / (1 + t) ^ 2 ≤ 7 / 50 := by
  intro c0 y
  have h1ct : 1 + c0 * t ≠ 0 := by dsimp [c0]; positivity
  have h6 : 6 + y = (6 * (1 + c0 * t) + (1 + t) * (1 - c0 * t)) / (1 + c0 * t) := by
    dsimp [y]; rw [eq_div_iff h1ct, add_mul, div_mul_cancel₀ _ h1ct]
  have h64 : 6 + 4 * y = (6 * (1 + c0 * t) + 4 * (1 + t) * (1 - c0 * t)) / (1 + c0 * t) := by
    dsimp [y]; rw [eq_div_iff h1ct, add_mul, mul_div_assoc', div_mul_cancel₀ _ h1ct]; ring
  have hrew : t * (y * (6 + y) / (6 + 4 * y)) / (1 + t) ^ 2 =
      t * (1 - c0 * t) * (6 * (1 + c0 * t) + (1 + t) * (1 - c0 * t)) /
        ((1 + c0 * t) * (1 + t) * (6 * (1 + c0 * t) + 4 * (1 + t) * (1 - c0 * t))) := by
    rw [h6, h64]; dsimp [y]
    have h64_ne : 6 * (1 + c0 * t) + 4 * (1 + t) * (1 - c0 * t) ≠ 0 := by dsimp [c0]; nlinarith
    field_simp [h1ct, (by linarith : 1 + t ≠ 0), h64_ne]
  have hden : 0 < (1 + c0 * t) * (1 + t) * (6 * (1 + c0 * t) + 4 * (1 + t) * (1 - c0 * t)) :=
    mul_pos (mul_pos (by dsimp [c0]; positivity) (by linarith)) (by dsimp [c0]; nlinarith)
  rw [hrew, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 50)]
  have hid : 625 * (7 * ((1 + c0 * t) * (1 + t) * (6 * (1 + c0 * t) +
      4 * (1 + t) * (1 - c0 * t))) -
      t * (1 - c0 * t) * (6 * (1 + c0 * t) + (1 + t) * (1 - c0 * t)) * 50) =
      (209 - 355 * t) ^ 2 + t * (142 - 256 * t) ^ 2 +
        69 + 126 * t + 73 * t ^ 2 + 432 * t ^ 3 + 15288 * t ^ 3 * (1 - t) := by
    dsimp [c0]; ring
  have hrhs : 0 ≤ (209 - 355 * t) ^ 2 + t * (142 - 256 * t) ^ 2 +
      69 + 126 * t + 73 * t ^ 2 + 432 * t ^ 3 + 15288 * t ^ 3 * (1 - t) := by
    have h1 : 0 ≤ t * (142 - 256 * t) ^ 2 := mul_nonneg ht0.le (sq_nonneg _)
    have h2 : 0 ≤ 15288 * t ^ 3 * (1 - t) := by nlinarith [pow_nonneg ht0.le 3]
    nlinarith [sq_nonneg (209 - 355 * t), sq_nonneg t, pow_nonneg ht0.le 3]
  linarith

private lemma va_le_ua_of_rpow_eq {r va ua : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hva : 0 ≤ va)
    (hua0 : 0 < ua) (hua_half : ua < 1 / 2) (h2va_r : (2 * va) ^ r = 1 - (1 - ua) ^ r + ua ^ r) :
    va ≤ ua := by
  let h : ℝ → ℝ := fun x ↦ (1 - x) ^ r + (2 ^ r - 1) * x ^ r
  have hconc_r := (Real.strictConcaveOn_rpow hr.1 hr.2).concaveOn
  have hconc1 : ConcaveOn ℝ (Icc 0 1) (fun x : ℝ ↦ (1 - x) ^ r) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [smul_eq_mul, show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by
      calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
        _ = 1 - (a * x + b * y) := by rw [hab]] using
      hconc_r.2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) ha hb hab
  have hconc := hconc1.add ((hconc_r.subset Icc_subset_Ici_self (convex_Icc 0 1)).smul
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hr.1.le)))
  have hcomb := hconc.2 ⟨le_rfl, zero_le_one⟩
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by linarith : 0 ≤ 1 - 2 * ua) (by linarith : 0 ≤ 2 * ua) (by ring)
  have h0_val : h 0 = 1 := by simp [h, Real.zero_rpow hr.1.ne']
  have hhalf_val : h (1 / 2) = 1 := by
    dsimp [h]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ^ r + (2 ^ r - 1) * (1 / 2) ^ r = (2 * (1 / 2)) ^ r by
        rw [Real.mul_rpow two_pos.le (by norm_num)]; ring]
    norm_num
  simp only [smul_eq_mul, mul_zero, zero_add, show 2 * ua * (1 / 2) = ua by ring] at hcomb
  change (1 - 2 * ua) * h 0 + 2 * ua * h (1 / 2) ≤ h ua at hcomb
  rw [h0_val, hhalf_val, mul_one, mul_one] at hcomb
  have hle_pow : (2 * va) ^ r ≤ (2 * ua) ^ r := by
    rw [Real.mul_rpow two_pos.le hua0.le]; dsimp [h] at hcomb; linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) r) hle_pow (inv_pos.mpr hr.1).le
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ hr.1.ne', Real.rpow_one, Real.rpow_one] at hpow; linarith

private lemma two_mul_va_ge_of_rpow_eq {α va ua : ℝ} (hα : 1 < α) (hva : 0 ≤ va)
    (hua0 : 0 < ua) (hua1 : ua < 1)
    (h2va_r : (2 * va) ^ ((α - 1) / α) = 1 - (1 - ua) ^ ((α - 1) / α) + ua ^ ((α - 1) / α)) :
    ua * (1 + ua ^ α⁻¹) ≤ 2 * va := by
  have hα0 : 0 < α := by linarith
  set r := (α - 1) / α
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hα0, (div_lt_one hα0).mpr (by linarith)⟩
  set q := ua ^ α⁻¹
  have hq0 : 0 < q := Real.rpow_pos_of_pos hua0 α⁻¹
  have hq_alpha : q ^ α = ua := by
    dsimp [q]; rw [← Real.rpow_mul hua0.le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hq_sub : q ^ (α - 1) = ua ^ r := by
    dsimp [q, r]; rw [← Real.rpow_mul hua0.le, inv_mul_eq_div]
  have h1ua_lb : (1 - ua) ^ r ≤ 1 - r * ua := by
    simpa only [sub_eq_add_neg, mul_neg] using
      rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -ua) hr.1.le hr.2.le
  have hmul : q ^ (α - 1) * q = ua := by
    rw [← hq_alpha, ← Real.rpow_add_one hq0.ne', sub_add_cancel]
  have hmid : q ^ (α - 1) * (1 + r * q) ≤ (2 * va) ^ r := by
    calc q ^ (α - 1) * (1 + r * q) = q ^ (α - 1) + r * (q ^ (α - 1) * q) := by ring
      _ = ua ^ r + r * ua := by rw [← hq_sub, hmul]
      _ ≤ 1 - (1 - ua) ^ r + ua ^ r := by linarith
      _ = (2 * va) ^ r := h2va_r.symm
  have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hq0.le _) (by positivity))
    hmid (inv_pos.mpr hr.1).le
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * va), mul_inv_cancel₀ hr.1.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hq0.le _) (by positivity), ← Real.rpow_mul hq0.le] at hpow
  have hexp_eq : (α - 1) * r⁻¹ = α := by dsimp [r]; field_simp [(by linarith : α - 1 ≠ 0)]
  have hc1 : 1 ≤ r⁻¹ := by
    dsimp [r]; rw [inv_div]; exact (one_lt_div (by linarith)).mpr (by linarith) |>.le
  have h1q := one_add_mul_self_le_rpow_one_add (by nlinarith [hr.1, hq0] : -1 ≤ r * q) hc1
  rw [← mul_assoc, inv_mul_cancel₀ hr.1.ne', one_mul] at h1q
  rw [hexp_eq, hq_alpha] at hpow
  exact (mul_le_mul_of_nonneg_left h1q hua0.le).trans hpow

private lemma alphaCIL_Ioo_endpoint_bounds {α z : ℝ} (hα : 1 < α)
    (hz : z ∈ Ioo (0 : ℝ) (holderConj α)) :
    (1 / 2 < alphaCIL α z ∧ alphaCIL α z < 1) ∧
      (1 / 2 < alphaInvNegBayesRiskDeriv α z ∧ alphaInvNegBayesRiskDeriv α z < 1) := by
  have hc := holderConj_pos_of_one_lt hα
  set c := holderConj α
  have hz_cc : z ∈ Icc (-c) c := ⟨by linarith [hz.1, hc], hz.2.le⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact alphaCIL_zero hα ▸ strictMonoOn_alphaCIL hα ⟨by linarith, hc.le⟩ hz_cc hz.1
  · exact (alphaCIL_mem_Ioo hα ⟨by linarith [hz.1, hc], hz.2⟩).2
  · exact alphaInvNegBayesRiskDeriv_zero hα ▸
      strictMonoOn_alphaInvNegBayesRiskDeriv hα ⟨by linarith, hc.le⟩ hz_cc hz.1
  · exact alphaInv_ge hα le_rfl ▸
      strictMonoOn_alphaInvNegBayesRiskDeriv hα hz_cc ⟨by linarith, le_rfl⟩ hz.2

private lemma alphaCIL_Ioo_va_le_ua {α z : ℝ} (hα : 1 < α)
    (hz : z ∈ Ioo (0 : ℝ) (holderConj α)) :
    let w := alphaCIL α z
    let u := alphaInvNegBayesRiskDeriv α z
    let va := (1 - w) ^ α / (w ^ α + (1 - w) ^ α)
    let ua := (1 - u) ^ α / (u ^ α + (1 - u) ^ α)
    va ≤ ua ∧
      (2 * va) ^ ((α - 1) / α) = 1 - (1 - ua) ^ ((α - 1) / α) + ua ^ ((α - 1) / α) := by
  intro w u va ua
  have hα0 : 0 < α := by linarith
  have hc := holderConj_pos_of_one_lt hα
  set c := holderConj α; set r := (α - 1) / α
  have hr_eq : c⁻¹ = r := by dsimp [c, r]; rw [holderConj_def, inv_div]
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hα0, (div_lt_one hα0).mpr (by linarith)⟩
  obtain ⟨⟨hw0, hw1⟩, ⟨hu0, hu1⟩⟩ := alphaCIL_Ioo_endpoint_bounds hα hz
  have hSw : 0 < w ^ α + (1 - w) ^ α :=
    add_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos (sub_pos.mpr hw1) α)
  have hSu : 0 < u ^ α + (1 - u) ^ α :=
    add_pos (Real.rpow_pos_of_pos (by linarith) α) (Real.rpow_pos_of_pos (sub_pos.mpr hu1) α)
  have hva0 : 0 < va := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hw1) α) hSw
  have hua0 : 0 < ua := div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu1) α) hSu
  have hua_half : ua < 1 / 2 := by
    dsimp [ua]; rw [div_lt_div_iff₀ hSu two_pos]
    linarith [Real.rpow_lt_rpow (sub_pos.mpr hu1).le (by linarith : 1 - u < u) hα0]
  have hz_cc : z ∈ Icc (-c) c := ⟨by linarith [hz.1, hc], hz.2.le⟩
  have hlink_eq : 1 - (2 * va) ^ r = z / c := by
    have h := alphaClippedLink_alphaCIL hα hz_cc
    rw [alphaClippedLink_def, ite_eq_right_iff.mpr (fun hm ↦ absurd hw0 hm.not_gt)] at h
    have hva2 : 2 * (1 - w) ^ α / (w ^ α + (1 - w) ^ α) = 2 * va := by dsimp [va]; ring
    rw [hva2] at h; dsimp [c]; rw [← h, hr_eq, mul_div_cancel_left₀ _ hc.ne']
  have hderiv_eq : (1 - ua) ^ r - ua ^ r = z / c := by
    have h := alphaNegBayesRiskDeriv_alphaInvNegBayesRiskDeriv hα hz_cc
    rw [alphaNegBayesRiskDeriv_def] at h
    have hua1 : 1 - alphaTiltedProb α u = ua := by
      rw [alphaTiltedProb_def]; dsimp [ua]; field_simp [hSu.ne']; ring
    have hua2 : alphaTiltedProb α u = 1 - ua := by linarith
    change holderConj α * ((alphaTiltedProb α u) ^ (holderConj α)⁻¹ -
      (1 - alphaTiltedProb α u) ^ (holderConj α)⁻¹) = z at h
    rw [hua1, hua2] at h; dsimp [c]; rw [← h, hr_eq, mul_div_cancel_left₀ _ hc.ne']
  have h2va_r : (2 * va) ^ r = 1 - (1 - ua) ^ r + ua ^ r := by linarith
  exact ⟨va_le_ua_of_rpow_eq hr hva0.le hua0 hua_half h2va_r, h2va_r⟩

private lemma alphaCIL_Ioo_ratio_lb {α va ua s t : ℝ} (hα : (6 / 5 : ℝ) ≤ α)
    (hva0 : 0 < va) (hua0 : 0 < ua) (hua_half : ua < 1 / 2) (hva_le_ua : va ≤ ua)
    (hs0 : 0 < s) (ht0 : 0 < t) (ht1 : t < 1)
    (hs_pow : s ^ α = va / (1 - va)) (ht_pow : t ^ α = ua / (1 - ua))
    (h2va_r : (2 * va) ^ ((α - 1) / α) = 1 - (1 - ua) ^ ((α - 1) / α) + ua ^ ((α - 1) / α)) :
    t * ((1 + (14 / 25 : ℝ) * t) / (2 + t * (1 - (14 / 25 : ℝ) * t))) ^ α⁻¹ ≤ s := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  set q := ua ^ α⁻¹
  have h2va_lb : ua * (1 + q) ≤ 2 * va :=
    two_mul_va_ge_of_rpow_eq hα1 hva0.le hua0 (by linarith) h2va_r
  have hua_t : ua = t ^ α / (1 + t ^ α) := by
    rw [ht_pow]; field_simp [(by linarith : 1 - ua ≠ 0)]; ring
  have hq1 : q < 1 := Real.rpow_lt_one hua0.le (by linarith) (inv_pos.mpr hα0)
  have hva_div_lb : t ^ α * (1 + q) / (2 + t ^ α * (1 - q)) ≤ va / (1 - va) := by
    have hden1 : 1 + t ^ α ≠ 0 := by positivity
    have hden2 : 2 + t ^ α * (1 - q) ≠ 0 := by nlinarith [Real.rpow_pos_of_pos ht0 α]
    have hden3 : 2 - t ^ α / (1 + t ^ α) * (1 + q) ≠ 0 := by
      have hfrac : t ^ α / (1 + t ^ α) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith
    have haux : ua * (1 + q) / (2 - ua * (1 + q)) =
        t ^ α * (1 + q) / (2 + t ^ α * (1 - q)) := by
      rw [hua_t, div_eq_div_iff hden3 hden2]; field_simp [hden1]; ring
    rw [← haux, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
  have hq_lb : (14 / 25 : ℝ) * t ≤ q := by
    have hqt : q = t / (1 + t ^ α) ^ α⁻¹ := by
      dsimp [q]; rw [hua_t, Real.div_rpow (Real.rpow_nonneg ht0.le α) (by positivity),
        ← Real.rpow_mul ht0.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
    have hpow2 : (1 + t ^ α) ^ α⁻¹ ≤ (2 : ℝ) ^ (5 / 6 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_lt_one ht0.le ht1 hα0])
        (inv_pos.mpr hα0).le).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [inv_le_iff_one_le_mul₀ hα0]; linarith))
    have h256 : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ 25 / 14 := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg two_pos.le _) (by norm_num) (by decide : 6 ≠ 0),
        ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
    rw [hqt, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    calc (14 / 25 : ℝ) * t * (1 + t ^ α) ^ α⁻¹ ≤ (14 / 25 : ℝ) * t * (25 / 14) :=
          mul_le_mul_of_nonneg_left (hpow2.trans h256) (by positivity)
      _ = t := by ring
  set c0 : ℝ := 14 / 25; set R : ℝ := (1 + c0 * t) / (2 + t * (1 - c0 * t))
  have hR_pos : 0 < R := div_pos (by positivity) (by nlinarith)
  have htα_le_t : t ^ α ≤ t :=
    (Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le hα1.le).trans_eq (Real.rpow_one t)
  have hR_le : R ≤ (1 + q) / (2 + t ^ α * (1 - q)) := by
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith [Real.rpow_pos_of_pos ht0 α])]
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 - q ≤ 1 - c0 * t)
      (Real.rpow_nonneg ht0.le α)
    have h2 := mul_le_mul_of_nonneg_right htα_le_t (by nlinarith : 0 ≤ 1 - c0 * t)
    exact mul_le_mul (by linarith) (by linarith) (by nlinarith [Real.rpow_pos_of_pos ht0 α])
      (by positivity)
  have h1 : t ^ α * R ≤ s ^ α := by
    rw [hs_pow]
    calc t ^ α * R ≤ t ^ α * ((1 + q) / (2 + t ^ α * (1 - q))) :=
          mul_le_mul_of_nonneg_left hR_le (Real.rpow_nonneg ht0.le α)
      _ = t ^ α * (1 + q) / (2 + t ^ α * (1 - q)) := by ring
      _ ≤ va / (1 - va) := hva_div_lb
  have h2 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht0.le α) hR_pos.le) h1
    (inv_pos.mpr hα0).le
  rwa [← Real.rpow_mul hs0.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg ht0.le α) hR_pos.le, ← Real.rpow_mul ht0.le,
    mul_inv_cancel₀ hα0.ne', Real.rpow_one] at h2

private lemma alphaCIL_Ioo_pade_step {α s t : ℝ} (hα : 1 < α) (ht0 : 0 < t) (ht1 : t < 1)
    (hs_lb_R : t * ((1 + (14 / 25 : ℝ) * t) / (2 + t * (1 - (14 / 25 : ℝ) * t))) ^ α⁻¹ ≤ s) :
    1 / (1 + s) - 1 / (1 + t) ≤ (7 / 50 : ℝ) / α := by
  have hα0 : 0 < α := by linarith
  set c0 : ℝ := 14 / 25
  set R : ℝ := (1 + c0 * t) / (2 + t * (1 - c0 * t))
  set y : ℝ := (1 + t) * (1 - c0 * t) / (1 + c0 * t)
  have hy0 : 0 ≤ y :=
    div_nonneg (mul_nonneg (by linarith) (by dsimp [c0]; nlinarith)) (by positivity)
  have hy1 : y ≤ 1 := by rw [div_le_one (by positivity)]; dsimp [c0]; nlinarith [sq_nonneg t]
  have hRy : R = (1 + y)⁻¹ := by
    dsimp [R, y]; field_simp [(by positivity : 1 + c0 * t ≠ 0)]; ring
  set L : ℝ := y * (6 + y) / (6 + 4 * y)
  have hL0 : 0 ≤ L := div_nonneg (mul_nonneg hy0 (by linarith)) (by linarith)
  have hL1 : L ≤ 1 := (div_le_of_le_mul₀ (by linarith) (by linarith) (by nlinarith)).trans hy1
  have hR_exp : (2 * α - L) / (2 * α + L) ≤ R ^ α⁻¹ := by
    have hlog := log_one_add_le_pade hy0
    have hexp_arg : -(L / α) ≤ -α⁻¹ * Real.log (1 + y) := by
      have := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_pos.mpr hα0).le)
      linarith [show -α⁻¹ * L = -(L / α) by ring]
    have hpade := exp_neg_ge_pade (div_nonneg hL0 hα0.le)
    rw [show (2 - L / α) / (2 + L / α) = (2 * α - L) / (2 * α + L) by field_simp [hα0.ne']] at hpade
    refine hpade.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq ?_)
    rw [hRy, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith),
      Real.rpow_def_of_pos (by linarith), mul_comm]
  set s₀ : ℝ := t * (2 * α - L) / (2 * α + L)
  have hs₀_pos : 0 < s₀ := div_pos (mul_pos ht0 (by linarith)) (by linarith)
  have hs₀_le_s : s₀ ≤ s := by
    calc s₀ = t * ((2 * α - L) / (2 * α + L)) := by dsimp [s₀]; ring
      _ ≤ t * R ^ α⁻¹ := mul_le_mul_of_nonneg_left hR_exp ht0.le
      _ ≤ s := hs_lb_R
  have hwu_step : 1 / (1 + s) - 1 / (1 + t) ≤ (1 / α) * (t * L / (1 + t) ^ 2) := by
    have h1 : 1 / (1 + s) - 1 / (1 + t) ≤ 1 / (1 + s₀) - 1 / (1 + t) := by
      linarith [one_div_le_one_div_of_le (by linarith : 0 < 1 + s₀) (by linarith : 1 + s₀ ≤ 1 + s)]
    have hden_s0 : 2 * α + L ≠ 0 := by linarith
    have hden_t : 1 + t ≠ 0 := by linarith
    have hden_big : 2 * α * (1 + t) + L * (1 - t) ≠ 0 := by nlinarith
    have h2 : 1 / (1 + s₀) - 1 / (1 + t) =
        2 * t * L / ((2 * α * (1 + t) + L * (1 - t)) * (1 + t)) := by
      dsimp [s₀]
      rw [show 1 + t * (2 * α - L) / (2 * α + L) =
        (2 * α * (1 + t) + L * (1 - t)) / (2 * α + L) by field_simp [hden_s0]; ring]
      field_simp [hden_s0, hden_t, hden_big]; ring
    have h4 : 2 * t * L / ((2 * α * (1 + t) + L * (1 - t)) * (1 + t)) ≤
        2 * t * L / (2 * α * (1 + t) * (1 + t)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
    have h5 : 2 * t * L / (2 * α * (1 + t) * (1 + t)) = (1 / α) * (t * L / (1 + t) ^ 2) := by
      field_simp [hα0.ne']
    linarith
  calc 1 / (1 + s) - 1 / (1 + t) ≤ (1 / α) * (t * L / (1 + t) ^ 2) := hwu_step
    _ ≤ (1 / α) * (7 / 50) := mul_le_mul_of_nonneg_left (pade_poly_bound ht0 ht1) (by positivity)
    _ = (7 / 50 : ℝ) / α := by ring

private lemma alphaCIL_sub_alphaInv_Ioo_bound {α z : ℝ} (hα : (6 / 5 : ℝ) ≤ α)
    (hz : z ∈ Ioo (0 : ℝ) (holderConj α)) :
    |alphaCIL α z - alphaInvNegBayesRiskDeriv α z| ≤ (7 / 50 : ℝ) / α := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  obtain ⟨⟨hw0, hw1⟩, ⟨hu0, hu1⟩⟩ := alphaCIL_Ioo_endpoint_bounds hα1 hz
  obtain ⟨hva_le_ua, h2va_r⟩ := alphaCIL_Ioo_va_le_ua hα1 hz
  set w := alphaCIL α z; set u := alphaInvNegBayesRiskDeriv α z
  have hw_pos : 0 < w := by linarith
  have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hSw : 0 < w ^ α + (1 - w) ^ α :=
    add_pos (Real.rpow_pos_of_pos hw_pos α) (Real.rpow_pos_of_pos hw1_pos α)
  have hSu : 0 < u ^ α + (1 - u) ^ α :=
    add_pos (Real.rpow_pos_of_pos hu_pos α) (Real.rpow_pos_of_pos hu1_pos α)
  set va := (1 - w) ^ α / (w ^ α + (1 - w) ^ α); set ua := (1 - u) ^ α / (u ^ α + (1 - u) ^ α)
  have hva0 : 0 < va := div_pos (Real.rpow_pos_of_pos hw1_pos α) hSw
  have hua0 : 0 < ua := div_pos (Real.rpow_pos_of_pos hu1_pos α) hSu
  have hua_half : ua < 1 / 2 := by
    dsimp [ua]; rw [div_lt_div_iff₀ hSu two_pos]
    linarith [Real.rpow_lt_rpow hu1_pos.le (by linarith : 1 - u < u) hα0]
  set s := (1 - w) / w; set t := (1 - u) / u
  have hs0 : 0 < s := div_pos hw1_pos hw_pos; have ht0 : 0 < t := div_pos hu1_pos hu_pos
  have ht1 : t < 1 := (div_lt_one hu_pos).mpr (by linarith)
  have hs_pow : s ^ α = va / (1 - va) := by
    have h1va : 1 - va = w ^ α / (w ^ α + (1 - w) ^ α) := by dsimp [va]; field_simp [hSw.ne']; ring
    rw [h1va]; dsimp [s, va]; rw [Real.div_rpow hw1_pos.le hw_pos.le]; field_simp [hSw.ne']
  have ht_pow : t ^ α = ua / (1 - ua) := by
    have h1ua : 1 - ua = u ^ α / (u ^ α + (1 - u) ^ α) := by dsimp [ua]; field_simp [hSu.ne']; ring
    rw [h1ua]; dsimp [t, ua]; rw [Real.div_rpow hu1_pos.le hu_pos.le]; field_simp [hSu.ne']
  have hw_eq : w = 1 / (1 + s) := by dsimp [s]; field_simp [hw_pos.ne']; ring
  have hu_eq : u = 1 / (1 + t) := by dsimp [t]; field_simp [hu_pos.ne']; ring
  have hs_le_t : s ≤ t := by
    have h1 : va / (1 - va) ≤ ua / (1 - ua) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    rw [← hs_pow, ← ht_pow] at h1
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hs0.le α) h1 (inv_pos.mpr hα0).le
    rwa [← Real.rpow_mul hs0.le, ← Real.rpow_mul ht0.le, mul_inv_cancel₀ hα0.ne',
      Real.rpow_one, Real.rpow_one] at h2
  have hwu_nonneg : 0 ≤ w - u := by
    rw [hw_eq, hu_eq, div_sub_div _ _ (by positivity) (by positivity)]
    exact div_nonneg (by linarith) (by positivity)
  rw [abs_of_nonneg hwu_nonneg, hw_eq, hu_eq]
  exact alphaCIL_Ioo_pade_step hα1 ht0 ht1
    (alphaCIL_Ioo_ratio_lb hα hva0 hua0 hua_half hva_le_ua hs0 ht0 ht1 hs_pow ht_pow h2va_r)

/-- Global non-asymptotic link approximation bound: for all `1.2 ≤ α` and all `z : ℝ`,
`|alphaCIL α z - alphaInvNegBayesRiskDeriv α z| ≤ 0.14 / α`. -/
theorem abs_alphaCIL_sub_alphaInvNegBayesRiskDeriv_le {α : ℝ} (hα : (6 / 5 : ℝ) ≤ α) (z : ℝ) :
    |alphaCIL α z - alphaInvNegBayesRiskDeriv α z| ≤ (7 / 50 : ℝ) / α := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  set c := holderConj α; have hc : 0 < c := holderConj_pos_of_one_lt hα1
  by_cases hle : z ≤ -c
  · have h1 : alphaCIL α z = 0 := alphaCIL_def α z ▸ ite_eq_left_iff.mpr (absurd hle)
    rw [h1, alphaInv_le hle, sub_self, abs_zero]; positivity
  by_cases hge : c ≤ z
  · have h1 : alphaCIL α z = 1 := by
      rw [← neg_neg z, alphaCIL_neg hα1, alphaCIL_def,
        ite_eq_left_iff.mpr (absurd (by linarith : -z ≤ -c)), sub_zero]
    rw [h1, alphaInv_ge hα1 hge, sub_self, abs_zero]; positivity
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have hsym : |alphaCIL α z - alphaInvNegBayesRiskDeriv α z| =
        |alphaCIL α (-z) - alphaInvNegBayesRiskDeriv α (-z)| := by
      rw [← neg_neg z, alphaCIL_neg hα1, alphaInvNegBayesRiskDeriv_neg hα1, neg_neg,
        show 1 - alphaCIL α (-z) - (1 - alphaInvNegBayesRiskDeriv α (-z)) =
          -(alphaCIL α (-z) - alphaInvNegBayesRiskDeriv α (-z)) by ring, abs_neg]
    rw [hsym]
    exact alphaCIL_sub_alphaInv_Ioo_bound hα ⟨neg_pos.mpr hneg, neg_lt.mpr (not_le.mp hle)⟩
  · rw [alphaCIL_zero hα1, alphaInvNegBayesRiskDeriv_zero hα1, sub_self, abs_zero]; positivity
  · exact alphaCIL_sub_alphaInv_Ioo_bound hα ⟨hpos, not_le.mp hge⟩

/-- Lemma `edgeALPHA` (`main.tex:1750–1756`): there exists a uniform constant `K ≥ 0.133` such that
for all `1.2 ≤ α` and all `z` outside the forbidden interval `I_α`,
`|alphaCIL α z - (-L̲^α')⁻¹(z)| ≤ K / α`. -/
theorem edgeALPHA :
    ∃ K : ℝ, (133 / 1000 : ℝ) ≤ K ∧
      ∀ α : ℝ, (6 / 5 : ℝ) ≤ α → ∀ z ∉ forbiddenInterval α,
        |alphaCIL α z - alphaInvNegBayesRiskDeriv α z| ≤ K / α :=
  ⟨7 / 50, by norm_num, fun _ hα z _ ↦ abs_alphaCIL_sub_alphaInvNegBayesRiskDeriv_le hα z⟩

/-! ### Section 4: Edge discrepancy bound and `(chainINEQ)` (`main.tex:1763–1768`) -/

/-- Edge discrepancy bound between the exact surrogate derivative weights and `alphaCIL α`. -/
theorem alphaCIL_edgeDiscrepancy_le {X : Type*} {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → X) (y : Fin m → Bool) (H : X → ℝ) (h : Fin m → ℝ) {M α : ℝ}
    (hM : 0 < M) (hh : ∀ i, |h i| ≤ M) (hα : (6 / 5 : ℝ) ≤ α)
    (_h_not_forb : ∀ i, -labelSign (y i) * H (x i) ∉ forbiddenInterval α) :
    |(1 / (m : ℝ)) * ∑ i,
        labelSign (y i) * h i *
          (-deriv (alphaLoss (α : EReal)).surrogateLoss (labelSign (y i) * H (x i))) -
      (1 / (m : ℝ)) * ∑ i,
        alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i| ≤
      M * ((7 / 50 : ℝ) / α) := by
  have hα1 : 1 < α := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff_eq : (1 / (m : ℝ)) * ∑ i,
        labelSign (y i) * h i *
          (-deriv (alphaLoss (α : EReal)).surrogateLoss (labelSign (y i) * H (x i))) -
      (1 / (m : ℝ)) * ∑ i,
        alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i =
      (1 / (m : ℝ)) * ∑ i,
        (alphaInvNegBayesRiskDeriv α (-labelSign (y i) * H (x i)) -
          alphaCIL α (-labelSign (y i) * H (x i))) * labelSign (y i) * h i := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hasDerivAt_surrogateLoss_alphaLoss hα1 (labelSign (y i) * H (x i))).deriv, neg_neg,
      show -(labelSign (y i) * H (x i)) = -labelSign (y i) * H (x i) by ring]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  have hsum_le : |∑ i : Fin m,
      (alphaInvNegBayesRiskDeriv α (-labelSign (y i) * H (x i)) -
        alphaCIL α (-labelSign (y i) * H (x i))) * labelSign (y i) * h i| ≤
      (m : ℝ) * (M * ((7 / 50 : ℝ) / α)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin m,
          |(alphaInvNegBayesRiskDeriv α (-labelSign (y i) * H (x i)) -
            alphaCIL α (-labelSign (y i) * H (x i))) * labelSign (y i) * h i|
      _ ≤ ∑ _i : Fin m, M * ((7 / 50 : ℝ) / α) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_mul, abs_labelSign, mul_one, abs_sub_comm]
        have hbd := abs_alphaCIL_sub_alphaInvNegBayesRiskDeriv_le hα (-labelSign (y i) * H (x i))
        exact (mul_le_mul hbd (hh i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = (m : ℝ) * (M * ((7 / 50 : ℝ) / α)) := by simp [Finset.card_univ]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [hm_pos.ne'])

/-- Chain of inequalities `(chainINEQ)` (`main.tex:1763–1768`): under `(WLA)` with `γ ≥ 0.14`,
average weight `w̄_j ≥ 0.4`, `α ≥ 2.7`, and margins outside `I_α`, the edge discrepancy satisfies
`(O1)` with `ζ = 2.5 / 2.7 = 25 / 27 < 1`. -/
theorem chainINEQ {X : Type*} {m : ℕ} (hm : 1 ≤ m)
    (x : Fin m → X) (y : Fin m → Bool) (H : X → ℝ) (h : Fin m → ℝ) {M γ α : ℝ}
    (hM : 0 < M) (hh : ∀ i, |h i| ≤ M) (hα : (27 / 10 : ℝ) ≤ α)
    (h_not_forb : ∀ i, -labelSign (y i) * H (x i) ∉ forbiddenInterval α)
    (hγ : (7 / 50 : ℝ) ≤ γ)
    (hw_ge : (2 / 5 : ℝ) ≤ (1 / (m : ℝ)) * ∑ i, alphaCIL α (-labelSign (y i) * H (x i)))
    (hWLA : γ * M ≤
      |(1 / (m : ℝ)) * ∑ i,
          alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i| /
        ((1 / (m : ℝ)) * ∑ i, alphaCIL α (-labelSign (y i) * H (x i)))) :
    |(1 / (m : ℝ)) * ∑ i,
        labelSign (y i) * h i *
          (-deriv (alphaLoss (α : EReal)).surrogateLoss (labelSign (y i) * H (x i))) -
      (1 / (m : ℝ)) * ∑ i,
        alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i| ≤
      (25 / 27 : ℝ) *
        |(1 / (m : ℝ)) * ∑ i,
          alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i| := by
  have hα0 : 0 < α := by linarith
  have hdisc := alphaCIL_edgeDiscrepancy_le hm x y H h hM hh (by linarith : (6 / 5 : ℝ) ≤ α)
    h_not_forb
  set wBar := (1 / (m : ℝ)) * ∑ i, alphaCIL α (-labelSign (y i) * H (x i))
  set edge := (1 / (m : ℝ)) * ∑ i,
    alphaCIL α (-labelSign (y i) * H (x i)) * labelSign (y i) * h i
  have h1 : M * ((7 / 50 : ℝ) / α) ≤ γ * M / α := by
    rw [show M * ((7 / 50 : ℝ) / α) = (7 / 50 : ℝ) * M / α by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hM.le) hα0.le
  have h2 : γ * M / α ≤ (|edge| / wBar) / α := div_le_div_of_nonneg_right hWLA hα0.le
  have h3 : (|edge| / wBar) / α = |edge| / (α * wBar) := by ring
  have hprod : (27 / 25 : ℝ) ≤ α * wBar :=
    (by norm_num : (27 / 25 : ℝ) = (27 / 10 : ℝ) * (2 / 5 : ℝ)).symm ▸
      mul_le_mul hα hw_ge (by norm_num) hα0.le
  have h4 : |edge| / (α * wBar) ≤ (25 / 27 : ℝ) * |edge| := by
    rw [show (25 / 27 : ℝ) * |edge| = |edge| / (27 / 25 : ℝ) by ring]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hprod
  exact hdisc.trans (h1.trans (h2.trans (h3 ▸ h4)))

end Papers.arxiv_2106_09920
