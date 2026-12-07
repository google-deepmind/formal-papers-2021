module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky, "Random
   and quasi-random designs in group testing", arXiv:2101.06130,
   https://arxiv.org/abs/2101.06130. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_06130.AsymptoticBinary

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denominator Asymptotics and Sparse-Regime Binary Exact Group Testing

This module completes Section 5.3 (`\label{sec:bin_exact}`) of `arXiv:2101.06130v2`, proving
under standard Lean axioms the monotonicity and $O(1/d^2)$ expansions of $G(d)$ and $H(d)$,
and the sparse-regime expansions ($d(n) = \lfloor n^\beta \rfloor$, $\beta > 0$) of
`\eqref{eq:Nas01}` and `\eqref{eq:Nas05}`.

## Main declarations

- `Papers.«arxiv-2101.06130».strictAntiOn_binaryDenomG`,
  `Papers.«arxiv-2101.06130».strictAntiOn_binaryDenomH`,
  `Papers.«arxiv-2101.06130».binaryDenomH_lt_binaryDenomG`,
  `Papers.«arxiv-2101.06130».isBigO_binaryDenomG_sub`,
  `Papers.«arxiv-2101.06130».tendsto_binaryDenomG_atTop`,
  `Papers.«arxiv-2101.06130».isBigO_binaryDenomH_sub`,
  `Papers.«arxiv-2101.06130».tendsto_binaryDenomG_div_binaryDenomH`:
  strict monotonicity, ordering $H(d) < G(d)$, $O(1/d^2)$ asymptotics, and factor-$2$ ratio.
- `Papers.«arxiv-2101.06130».isBigO_binaryExactCardApprox_sparse_stirling`,
  `Papers.«arxiv-2101.06130».isBigO_binaryExactLeApprox_sparse_stirling`,
  `Papers.«arxiv-2101.06130».isBigO_binaryExactCardApprox_sparse_repaired`,
  `Papers.«arxiv-2101.06130».isBigO_binaryExactLeApprox_sparse_repaired`,
  `Papers.«arxiv-2101.06130».isBigO_binaryExactCardApprox_sparse_leading`,
  `Papers.«arxiv-2101.06130».isBigO_binaryExactLeApprox_sparse_leading`,
  `Papers.«arxiv-2101.06130».tendsto_binaryExactLeApprox_div_binaryExactCardApprox_sparse`:
  Stirling, polynomial-denominator repaired, and leading sparse expansions `\eqref{eq:Nas01a}`
  and `\eqref{eq:Nas05a}`, plus the asymptotic ratio $2$ on $\mathcal{P}_n^{\le d}$ vs
  $\mathcal{P}_n^d$.

## Source correspondence

Corresponds to `arXiv:2101.06130v2` (`Group-testing-revision-submission-second.tex`),
Section 5.3 (`\label{sec:bin_exact}`, `\eqref{eq:Nas01a}`, `\eqref{eq:Nas05a}`).
-/

public section

namespace Papers.arxiv_2101_06130

open Filter Topology Asymptotics

/-! ### Elementary $O$-calculus and binary denominator helpers -/

private lemma isBigO_of_abs_le {α : Type*} {l : Filter α} {f g : α → ℝ} (C : ℝ)
    (h : ∀ᶠ x in l, |f x| ≤ C * g x ∧ 0 ≤ g x) : f =O[l] g :=
  IsBigO.of_bound C (h.mono fun _ ⟨h1, h2⟩ ↦ by
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2])

private lemma neg_logb2_one_sub_lt {u v : ℝ} (_hv0 : 0 < v) (hvu : v < u) (hu1 : u < 1) :
    - Real.logb 2 (1 - v) < - Real.logb 2 (1 - u) := by
  simp only [Real.logb, neg_div']
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (by linarith) (by linarith)))
    (Real.log_pos (by norm_num))

private lemma binaryLimRatio_opt_card_pred_eq {d : ℕ} (hd : 1 ≤ d) :
    binaryLimRatio (1 / (d + 1 : ℝ)) d d (d - 1) =
      1 - 2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1)) := by
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  rw [binaryLimRatio_diag_sizes, show 1 - 1 / (d + 1 : ℝ) = (d : ℝ) / (d + 1 : ℝ) by
      field_simp [hd1_pos.ne']; ring,
    show 2 * d - (d - 1) = d + 1 by omega, div_pow, div_pow,
    pow_succ (d : ℝ) d, pow_succ (d + 1 : ℝ) d]
  field_simp [hd1_pos.ne']; ring

private noncomputable def binaryRatioU (d : ℕ) : ℝ :=
  2 * (d : ℝ) ^ d / ((d + 1 : ℝ) ^ (d + 1))

private noncomputable def binaryRatioV (d : ℕ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d : ℝ) ^ d)

private lemma binaryRatioU_mem_Ioo {d : ℕ} (hd : 1 ≤ d) :
    0 < binaryRatioU d ∧ binaryRatioU d < 1 := by
  have hlam1 : 1 / (d + 1 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
  have hr := binaryLimRatio_pos (by positivity) hlam1 (l := d) (m := d) (p := d - 1) (by omega)
  rw [binaryLimRatio_opt_card_pred_eq hd] at hr
  exact ⟨by dsimp only [binaryRatioU]; positivity, by dsimp only [binaryRatioU]; linarith⟩

private lemma binaryRatioV_eq_half {k : ℕ} (hk : 1 ≤ k) :
    binaryRatioV k = binaryRatioU (k - 1) / 2 := by
  obtain (_ | k) := k; · omega
  dsimp only [binaryRatioV, binaryRatioU]
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma binaryRatioU_succ_eq {d : ℕ} (hd : 1 ≤ d) :
    binaryRatioU (d + 1) = binaryRatioU d *
      ((((d + 1 : ℝ) ^ 2) / ((d : ℝ) * (d + 2 : ℝ))) ^ d *
        (((d + 1 : ℝ) / (d + 2 : ℝ)) ^ 2)) := by
  dsimp only [binaryRatioU]
  rw [show d + 1 + 1 = d + 2 by omega]; push_cast
  rw [div_pow, mul_pow, ← pow_mul, div_pow]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have heq : (d : ℝ) + 1 + 1 = (d : ℝ) + 2 := by ring
  rw [heq]
  field_simp [(show ((d : ℝ) + 1) ^ (d + 1) ≠ 0 by positivity),
    (show ((d : ℝ) + 2) ^ d ≠ 0 by positivity), (show ((d : ℝ) + 2) ^ 2 ≠ 0 by positivity),
    (show ((d : ℝ) + 2) ^ (d + 2) ≠ 0 by positivity), (show (d : ℝ) ^ d ≠ 0 by positivity)]
  rw [show ((d : ℝ) + 1) ^ (2 * d) = ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) ^ d by
      rw [← pow_add, two_mul],
    show ((d : ℝ) + 2) ^ (d + 2) = ((d : ℝ) + 2) ^ d * ((d : ℝ) + 2) ^ 2 by rw [pow_add],
    show ((d : ℝ) + 1) ^ (d + 1) = ((d : ℝ) + 1) ^ d * ((d : ℝ) + 1) by rw [pow_succ]]
  ring

private lemma binaryRatioU_strictAntiOn : StrictAntiOn binaryRatioU (Set.Ici 1) := by
  have hstep : ∀ d : ℕ, 1 ≤ d → binaryRatioU (d + 1) < binaryRatioU d := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd2_pos : (0 : ℝ) < (d + 2 : ℝ) := by positivity
    let a : ℝ := ((d + 1 : ℝ) ^ 2) / ((d : ℝ) * (d + 2 : ℝ))
    let b : ℝ := (d + 1 : ℝ) / (d + 2 : ℝ)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have ha_log : (d : ℝ) * Real.log a ≤ 1 / (d + 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha_pos) hd_pos.le).trans_eq
        (by dsimp only [a]; field_simp [hd_pos.ne', hd2_pos.ne']; ring)
    have hb_log : 2 * Real.log b ≤ - (2 * (1 / (d + 2 : ℝ))) := by
      linarith [Real.log_le_sub_one_of_pos hb_pos,
        show b - 1 = - (1 / (d + 2 : ℝ)) by dsimp only [b]; field_simp [hd2_pos.ne']; ring]
    have hlt_exp : a ^ d * b ^ 2 < 1 := by
      have h := Real.exp_lt_exp.mpr (show (d : ℝ) * Real.log a + (2 : ℕ) * Real.log b < 0 by
        rw [Nat.cast_two]; linarith [div_pos zero_lt_one hd2_pos])
      rwa [Real.exp_zero, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log ha_pos, Real.exp_log hb_pos] at h
    rw [binaryRatioU_succ_eq hd]
    exact mul_lt_of_lt_one_right (binaryRatioU_mem_Ioo hd).1 hlt_exp
  intro a ha b _ hab
  have hk : ∀ k : ℕ, 1 ≤ k → binaryRatioU (a + k) < binaryRatioU a := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact hstep a ha
    | succ k _ ih => exact lt_trans (hstep (a + k) (by omega)) ih
  simpa [Nat.add_sub_of_le hab.le] using hk (b - a) (by omega)

/-! ### Monotonicity, $H(d) < G(d)$, and $O(1/d^2)$ expansions of $G(d)$ and $H(d)$ -/

/-- Strict antotonicity of $G(d) = \mathrm{binaryDenomG}(d)$ for $d \ge 1$
(Section 5.3, line 2575). -/
theorem strictAntiOn_binaryDenomG : StrictAntiOn binaryDenomG (Set.Ici 1) := fun a ha b hb hab ↦ by
  simp only [binaryDenomG_def]
  exact neg_logb2_one_sub_lt (binaryRatioU_mem_Ioo hb).1
    (binaryRatioU_strictAntiOn ha hb hab) (binaryRatioU_mem_Ioo ha).2

/-- Strict antotonicity of $H(d) = \mathrm{binaryDenomH}(d)$ for $d \ge 2$. -/
theorem strictAntiOn_binaryDenomH : StrictAntiOn binaryDenomH (Set.Ici 2) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have ha1 : 1 ≤ a - 1 := by omega
  have hb1 : 1 ≤ b - 1 := by omega
  simp only [binaryDenomH_def]
  change - Real.logb 2 (1 - binaryRatioV b) < - Real.logb 2 (1 - binaryRatioV a)
  exact neg_logb2_one_sub_lt
    (by rw [binaryRatioV_eq_half (by omega)]; linarith [(binaryRatioU_mem_Ioo hb1).1])
    (by rw [binaryRatioV_eq_half (by omega), binaryRatioV_eq_half (by omega)]
        linarith [binaryRatioU_strictAntiOn ha1 hb1 (by omega : a - 1 < b - 1)])
    (by rw [binaryRatioV_eq_half (by omega)]; linarith [(binaryRatioU_mem_Ioo ha1).2])

/-- Strict inequality $H(d) < G(d)$ for all $d \ge 2$ (Section 5.3, lines 2602–2603). -/
theorem binaryDenomH_lt_binaryDenomG {d : ℕ} (hd : 2 ≤ d) :
    binaryDenomH d < binaryDenomG d := by
  let m : ℕ := d - 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hdm : d = m + 1 := by dsimp only [m]; omega
  have hv_lt_u : binaryRatioV d < binaryRatioU d := by
    rw [binaryRatioV_eq_half (by omega), show d - 1 = m from rfl, hdm, binaryRatioU_succ_eq hm1]
    have hum_pos := (binaryRatioU_mem_Ioo hm1).1
    rcases eq_or_lt_of_le hm1 with h1 | hm2
    · rw [← h1] at hum_pos ⊢; norm_num at hum_pos ⊢; linarith
    · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have ha_ge1 : 1 ≤ (((m + 1 : ℝ) ^ 2) / ((m : ℝ) * (m + 2 : ℝ))) ^ m :=
        one_le_pow₀ ((one_le_div (by positivity)).mpr (by nlinarith))
      have hb_gt : (1 / 2 : ℝ) < ((m + 1 : ℝ) / (m + 2 : ℝ)) ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ zero_lt_two (by positivity)]; nlinarith
      have hprod : 1 * (1 / 2 : ℝ) < (((m + 1 : ℝ) ^ 2) / ((m : ℝ) * (m + 2 : ℝ))) ^ m *
          (((m + 1 : ℝ) / (m + 2 : ℝ)) ^ 2) :=
        mul_lt_mul' ha_ge1 hb_gt (by norm_num) (by positivity)
      nlinarith
  rw [binaryDenomH_def, binaryDenomG_def]
  exact neg_logb2_one_sub_lt
    (by change 0 < binaryRatioV d; rw [binaryRatioV_eq_half (by omega)]
        linarith [(binaryRatioU_mem_Ioo hm1).1])
    hv_lt_u (binaryRatioU_mem_Ioo (by omega)).2

private lemma abs_neg_log_one_sub_sub_le {x : ℝ} (hx1 : x ≤ 1 / 2) :
    |(- Real.log (1 - x)) - x| ≤ 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hlo : 0 ≤ (- Real.log (1 - x)) - x := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hinv : - Real.log (1 - x) ≤ x / (1 - x) := by
    have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1x)
    rw [Real.log_div one_ne_zero h1x.ne', Real.log_one, zero_sub] at h
    exact h.trans_eq (by field_simp [h1x.ne']; ring)
  have hdiff : x / (1 - x) - x ≤ 2 * x ^ 2 := by
    rw [show x / (1 - x) - x = x ^ 2 / (1 - x) by field_simp [h1x.ne']; ring, div_le_iff₀ h1x]
    nlinarith [sq_nonneg x]
  rw [abs_of_nonneg hlo]; linarith

private lemma isBigO_neg_logb2_one_sub {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf_eq : ∀ᶠ d in atTop, f d = c / (d : ℝ) ∨ f d = c / ((d : ℝ) - 1))
    (hu0 : ∀ᶠ d in atTop, 0 ≤ u d)
    (hu_sub : (fun d : ℕ ↦ u d - f d) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2)) :
    (fun d : ℕ ↦ - Real.logb 2 (1 - u d) - f d / Real.log 2) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have hf_O : f =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ)) := isBigO_of_abs_le (2 * c) (by
    filter_upwards [hf_eq, eventually_ge_atTop 2] with d hfd hd2
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    refine ⟨?_, by positivity⟩
    rcases hfd with h1 | h2
    · rw [h1, abs_of_pos (div_pos hc (by linarith)), mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    · rw [h2, abs_of_pos (div_pos hc (by linarith)),
        show 2 * c * (1 / (d : ℝ)) = c / ((d : ℝ) / 2) by ring]
      exact div_le_div_of_nonneg_left hc.le (by linarith) (by linarith))
  have hd_sq_le : (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ)) :=
    isBigO_of_abs_le 1 (by
      filter_upwards [eventually_ge_atTop 1] with d hd1
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact ⟨by rw [one_mul, abs_of_pos (by positivity)]
                exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith),
        by positivity⟩)
  have hu_O : u =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ)) := by
    simpa using (hu_sub.trans hd_sq_le).add hf_O
  have hu_sq : (fun d : ℕ ↦ (u d) ^ 2) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
    simpa [sq, one_div_mul_one_div] using hu_O.mul hu_O
  obtain ⟨B, hB⟩ := hu_O.bound
  have hinv_tend : Tendsto (fun d : ℕ ↦ |B| * (1 / (d : ℝ))) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_mul |B|
  have hlog_sub : (fun d : ℕ ↦ (- Real.log (1 - u d)) - u d) =O[atTop]
      (fun d : ℕ ↦ (u d) ^ 2) := isBigO_of_abs_le 2 (by
    filter_upwards [hu0, hB, hinv_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with d hud0 hBd hlt _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hud0, abs_of_pos (by positivity)] at hBd
    exact ⟨abs_neg_log_one_sub_sub_le (le_trans hBd (le_trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) hlt.le)), sq_nonneg _⟩)
  refine (((hlog_sub.trans hu_sq).add hu_sub).const_mul_left (1 / Real.log 2)).congr'
    (Eventually.of_forall fun d ↦ by simp only [Real.logb]; ring) (Eventually.of_forall fun _ ↦ rfl)

private lemma isBigO_binaryRatioU_sub :
    (fun d : ℕ ↦ binaryRatioU d - 2 / ((d : ℝ) * Real.exp 1)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have hinv1 : (fun d : ℕ ↦ 1 / (d + 1 : ℝ)) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ)) :=
    isBigO_of_abs_le 1 (by
      filter_upwards [eventually_ge_atTop 1] with d hd1
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact ⟨by rw [one_mul, abs_of_pos (by positivity)]
                exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith),
        by positivity⟩)
  have hp1 : (fun d : ℕ ↦ (((d : ℝ) / (d + 1 : ℝ)) ^ d - Real.exp (-1)) * (1 / (d + 1 : ℝ)))
      =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
    simpa [sq, one_div_mul_one_div] using isBigO_div_succ_pow_sub_exp_neg_one.mul hinv1
  have hp2 : (fun d : ℕ ↦ 1 / (d + 1 : ℝ) - 1 / (d : ℝ)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := isBigO_of_abs_le 1 (by
    filter_upwards [eventually_ge_atTop 1] with d _
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    refine ⟨?_, by positivity⟩
    rw [one_mul, show 1 / (d + 1 : ℝ) - 1 / (d : ℝ) = - 1 / ((d : ℝ) * (d + 1 : ℝ)) by
      field_simp [hd_pos.ne', (show (0 : ℝ) < d + 1 by positivity).ne']; ring,
      abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  refine ((hp1.const_mul_left 2).add (hp2.const_mul_left (2 * Real.exp (-1)))).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with d _
  dsimp only [binaryRatioU]
  rw [div_pow, Real.exp_neg, pow_succ ((d : ℝ) + 1) d]
  field_simp [(Real.exp_pos 1).ne']; ring

/-- Large-$d$ expansion $G(d) = \frac{2}{d e \log 2} + O(d^{-2})$
(Section 5.3, lines 2577–2579). -/
theorem isBigO_binaryDenomG_sub :
    (fun d : ℕ ↦ binaryDenomG d - 2 / ((d : ℝ) * Real.exp 1 * Real.log 2)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have h := isBigO_neg_logb2_one_sub (div_pos zero_lt_two (Real.exp_pos 1))
    (f := fun d ↦ 2 / ((d : ℝ) * Real.exp 1)) (Eventually.of_forall fun _ ↦ Or.inl (by ring))
    (by filter_upwards [eventually_ge_atTop 1] with d hd; exact (binaryRatioU_mem_Ioo hd).1.le)
    isBigO_binaryRatioU_sub
  exact h.congr (fun d ↦ by rw [binaryDenomG_def]; dsimp only [binaryRatioU]; ring)
    (fun _ ↦ rfl)

/-- Limit $\lim_{d \to \infty} G(d) = 0$ (Section 5.3, line 2576). -/
theorem tendsto_binaryDenomG_atTop : Tendsto binaryDenomG atTop (nhds 0) := by
  have hsq0 : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h0 := (isLittleO_const_iff (one_ne_zero (α := ℝ))).mp
    (isBigO_binaryDenomG_sub.trans_isLittleO
      ((isLittleO_const_iff (one_ne_zero (α := ℝ))).mpr hsq0))
  have hlead0 : Tendsto (fun d : ℕ ↦ 2 / ((d : ℝ) * Real.exp 1 * Real.log 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (2 / (Real.exp 1 * Real.log 2)) * (1 / (d : ℝ)))
        atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).const_mul (2 / (Real.exp 1 * Real.log 2))
    exact h1.congr fun d ↦ by ring
  simpa using h0.add hlead0

/-- Large-$d$ expansion $H(d) = \frac{1}{(d - 1) e \log 2} + O(d^{-2})$
(Section 5.3, lines 2604–2606). -/
theorem isBigO_binaryDenomH_sub :
    (fun d : ℕ ↦ binaryDenomH d - 1 / (((d : ℝ) - 1) * Real.exp 1 * Real.log 2)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have hshift : Tendsto (fun d : ℕ ↦ d - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun d _ ↦ by omega⟩
  have hsq_shift : (fun d : ℕ ↦ 1 / (((d - 1 : ℕ) : ℝ) ^ 2)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := isBigO_of_abs_le 4 (by
    filter_upwards [eventually_ge_atTop 2] with d hd2
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    refine ⟨?_, by positivity⟩
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, abs_of_pos (by positivity),
      show 4 * (1 / (d : ℝ) ^ 2) = 1 / ((d : ℝ) / 2) ^ 2 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
  have hv_sub : (fun d : ℕ ↦ binaryRatioV d - (1 / Real.exp 1) / ((d : ℝ) - 1)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
    refine (((isBigO_binaryRatioU_sub.comp_tendsto hshift).trans hsq_shift).const_mul_left
      (1 / 2 : ℝ)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 2] with d hd2
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp only [Function.comp_def, binaryRatioV, binaryRatioU]
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    field_simp [(Real.exp_pos 1).ne', (show (0 : ℝ) < (d : ℝ) - 1 by linarith).ne']
  have h := isBigO_neg_logb2_one_sub (div_pos zero_lt_one (Real.exp_pos 1))
    (f := fun d ↦ (1 / Real.exp 1) / ((d : ℝ) - 1)) (Eventually.of_forall fun _ ↦ Or.inr rfl)
    (by filter_upwards [eventually_ge_atTop 2] with d _; dsimp only [binaryRatioV]; positivity)
    hv_sub
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 2] with d hd2
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  rw [binaryDenomH_def]; dsimp only [binaryRatioV]
  field_simp [(Real.exp_pos 1).ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    (show (0 : ℝ) < (d : ℝ) - 1 by linarith).ne']

private lemma isBigO_inv_sub_of_isBigO_sq {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : (fun d : ℕ ↦ g d - c / (d : ℝ)) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2)) :
    (fun d : ℕ ↦ 1 / g d) =O[atTop] (fun d : ℕ ↦ (d : ℝ)) ∧
      (fun d : ℕ ↦ 1 / g d - (d : ℝ) / c) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨B, hB⟩ := hg.bound
  have hev : ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧ c / (2 * (d : ℝ)) ≤ g d ∧
      |g d - c / (d : ℝ)| ≤ |B| / (d : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1, hB,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |B| / c + 1)] with d hd1 hBd hhi
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (pow_pos hd_pos 2))]
      at hBd
    have h1 : |g d - c / (d : ℝ)| ≤ |B| / (d : ℝ) ^ 2 := le_trans hBd
      (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self B) (by positivity))
    have h2 : |B| / (d : ℝ) ^ 2 ≤ c / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hhi hc.le
      rw [show c * (2 * |B| / c + 1) = 2 * |B| + c by field_simp [hc.ne']] at hmul
      nlinarith
    exact ⟨hd1, by linarith [neg_abs_le (g d - c / (d : ℝ)),
      show c / (d : ℝ) = 2 * (c / (2 * (d : ℝ))) by ring], h1⟩
  refine ⟨isBigO_of_abs_le (2 / c) ?_, isBigO_of_abs_le (2 * |B| / c ^ 2) ?_⟩
  · filter_upwards [hev] with d ⟨_, hg_lo, _⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hg_pos : 0 < g d := lt_of_lt_of_le (by positivity) hg_lo
    exact ⟨by rw [abs_of_pos (div_pos zero_lt_one hg_pos), div_le_iff₀ hg_pos]
              exact le_trans (by field_simp [hc.ne', hd_pos.ne']; ring_nf; rfl)
                (mul_le_mul_of_nonneg_left hg_lo (by positivity)), hd_pos.le⟩
  · filter_upwards [hev] with d ⟨_, hg_lo, hg_bd⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hg_pos : 0 < g d := lt_of_lt_of_le (by positivity) hg_lo
    have hcgd_pos : 0 < (d : ℝ) / (c * g d) := div_pos hd_pos (mul_pos hc hg_pos)
    refine ⟨?_, zero_le_one⟩
    rw [mul_one, show 1 / g d - (d : ℝ) / c = - ((g d - c / (d : ℝ)) * ((d : ℝ) / (c * g d))) by
        field_simp [hg_pos.ne', hc.ne', hd_pos.ne']; ring,
      abs_neg, abs_mul, abs_of_pos hcgd_pos]
    have hfac : (d : ℝ) / (c * g d) ≤ 2 * (d : ℝ) ^ 2 / c ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hc hg_pos) (by positivity)]
      have := mul_le_mul_of_nonneg_left hg_lo (show 0 ≤ 2 * (d : ℝ) ^ 2 * c by positivity)
      linarith [show 2 * (d : ℝ) ^ 2 * c * (c / (2 * (d : ℝ))) = (d : ℝ) * c ^ 2 by
        field_simp [hd_pos.ne']]
    exact (mul_le_mul hg_bd hfac hcgd_pos.le (by positivity)).trans_eq (by field_simp [hd_pos.ne'])

private lemma isBigO_binaryDenomH_sub_inv_d :
    (fun d : ℕ ↦ binaryDenomH d - 1 / ((d : ℝ) * Real.exp 1 * Real.log 2)) =O[atTop]
      (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) := by
  have hdiff : (fun d : ℕ ↦ 1 / (((d : ℝ) - 1) * Real.exp 1 * Real.log 2) -
      1 / ((d : ℝ) * Real.exp 1 * Real.log 2)) =O[atTop] (fun d : ℕ ↦ 1 / (d : ℝ) ^ 2) :=
    isBigO_of_abs_le (2 / (Real.exp 1 * Real.log 2)) (by
      filter_upwards [eventually_ge_atTop 2] with d hd2
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have he2 : 0 < Real.exp 1 * Real.log 2 :=
        mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
      have hden_pos : 0 < (((d : ℝ) - 1) * (d : ℝ)) * (Real.exp 1 * Real.log 2) :=
        mul_pos (mul_pos (by linarith) (by linarith)) he2
      refine ⟨?_, by positivity⟩
      rw [show 1 / (((d : ℝ) - 1) * Real.exp 1 * Real.log 2) -
          1 / ((d : ℝ) * Real.exp 1 * Real.log 2) =
          1 / ((((d : ℝ) - 1) * (d : ℝ)) * (Real.exp 1 * Real.log 2)) by
            field_simp [(show (0 : ℝ) < (d : ℝ) - 1 by linarith).ne',
              (show (0 : ℝ) < (d : ℝ) by linarith).ne', he2.ne']; ring,
        abs_of_pos (div_pos zero_lt_one hden_pos),
        show 2 / (Real.exp 1 * Real.log 2) * (1 / (d : ℝ) ^ 2) =
          1 / (((d : ℝ) ^ 2 / 2) * (Real.exp 1 * Real.log 2)) by field_simp [he2.ne']]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by positivity) he2)
        (mul_le_mul_of_nonneg_right (by nlinarith) he2.le))
  simpa using isBigO_binaryDenomH_sub.add hdiff

private lemma tendsto_div_of_isBigO_scale {f₁ f₂ L w : ℕ → ℝ} {a₁ a₂ : ℝ} (ha₂ : a₂ ≠ 0)
    (hL : ∀ᶠ n in atTop, 0 < L n) (hw0 : Tendsto (fun n ↦ w n / L n) atTop (nhds 0))
    (hf₁ : (fun n ↦ f₁ n - a₁ * L n) =O[atTop] w)
    (hf₂ : (fun n ↦ f₂ n - a₂ * L n) =O[atTop] w) :
    Tendsto (fun n ↦ f₁ n / f₂ n) atTop (nhds (a₁ / a₂)) := by
  have hnorm : ∀ {f : ℕ → ℝ} {a : ℝ}, (fun n ↦ f n - a * L n) =O[atTop] w →
      Tendsto (fun n ↦ f n / L n) atTop (nhds a) := fun {f a} hf ↦ by
    obtain ⟨B, hB⟩ := hf.bound
    have hbd0 : Tendsto (fun n ↦ |B| * ‖w n / L n‖) atTop (nhds 0) := by
      have := hw0.norm.const_mul |B|
      rwa [norm_zero, mul_zero] at this
    have h0 : Tendsto (fun n ↦ f n / L n - a) atTop (nhds 0) :=
      squeeze_zero_norm' (by
        filter_upwards [hB, hL] with n hBn hLn
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hBn
        have hdiv_eq : f n / L n - a = (f n - a * L n) / L n := by field_simp [hLn.ne']
        rw [Real.norm_eq_abs, hdiv_eq, abs_div, abs_of_pos hLn]
        calc |f n - a * L n| / L n ≤ (|B| * |w n|) / L n :=
              div_le_div_of_nonneg_right
                (hBn.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _))) hLn.le
          _ = |B| * ‖w n / L n‖ := by rw [Real.norm_eq_abs, abs_div, abs_of_pos hLn]; ring) hbd0
    simpa using h0.add_const a
  have h₁ := hnorm hf₁; have h₂ := hnorm hf₂
  refine (h₁.div h₂ ha₂).congr' ?_
  filter_upwards [hL, h₂.eventually_ne ha₂] with n hLn h₂_ne
  change (f₁ n / L n) / (f₂ n / L n) = f₁ n / f₂ n
  have hf₂_ne : f₂ n ≠ 0 := fun h0 ↦ h₂_ne (by simp [h0])
  field_simp [hLn.ne', hf₂_ne]

/-- Asymptotic ratio $\lim_{d \to \infty} G(d) / H(d) = 2$ (Section 5.3, lines 2578, 2605). -/
theorem tendsto_binaryDenomG_div_binaryDenomH :
    Tendsto (fun d : ℕ ↦ binaryDenomG d / binaryDenomH d) atTop (nhds 2) := by
  have he2 : 0 < Real.exp 1 * Real.log 2 := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
  have h := tendsto_div_of_isBigO_scale (a₁ := 2) (a₂ := 1) one_ne_zero
    (L := fun d : ℕ ↦ 1 / ((d : ℝ) * Real.exp 1 * Real.log 2))
    (w := fun d : ℕ ↦ 1 / (d : ℝ) ^ 2)
    (by filter_upwards [eventually_ge_atTop 1] with d _; positivity)
    (by
      have h0 : Tendsto (fun d : ℕ ↦ (Real.exp 1 * Real.log 2) * (1 / (d : ℝ)))
          atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop).const_mul (Real.exp 1 * Real.log 2)
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d _
      field_simp [(show (d : ℝ) ≠ 0 by positivity), he2.ne'])
    (isBigO_binaryDenomG_sub.congr (fun _ ↦ by ring) (fun _ ↦ rfl))
    (isBigO_binaryDenomH_sub_inv_d.congr (fun _ ↦ by ring) (fun _ ↦ rfl))
  rwa [div_one] at h

/-! ### Sparse-regime expansions (`d(n) = ⌊n ^ β⌋`) of `\eqref{eq:Nas01}` and `\eqref{eq:Nas05}` -/

private lemma sparseFloor_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)) atTop atTop := by
  have hrp := (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hrp b).exists_forall_of_atTop
    exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

/-- Genuine $O(1)$ Stirling sparse-regime expansion of `\eqref{eq:Nas01}` for
$d(n) = \lfloor n^\beta \rfloor$ ($\beta > 0$), retaining `binaryDenomG (d n)` and the Stirling
$d \log_2 e$ term. -/
theorem isBigO_binaryExactCardApprox_sparse_stirling {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactCardApprox n (d n) -
      (((d n + 1 : ℝ) * Real.logb 2 (n : ℝ) -
        ((d n : ℝ) * Real.logb 2 ((d n : ℝ) / Real.exp 1) +
          (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (d n : ℝ))) - 1) /
        binaryDenomG (d n))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro d
  have hd_tend := sparseFloor_tendsto hβ
  have hcG : 0 < 2 / (Real.exp 1 * Real.log 2) :=
    div_pos zero_lt_two (mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num)))
  have hG_inv := (isBigO_inv_sub_of_isBigO_sq hcG (isBigO_binaryDenomG_sub.congr
    (fun _ ↦ by ring) (fun _ ↦ rfl))).1.comp_tendsto hd_tend
  refine ((isBigO_logb2_pred_factorial_sub.comp_tendsto hd_tend).mul hG_inv).neg_left.congr' ?_ ?_
  · filter_upwards [hd_tend.eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_def, d]
    rw [binaryExactCardApprox_def]; ring
  · filter_upwards [hd_tend.eventually_ge_atTop 1] with n hdn1
    dsimp only [Function.comp_def]
    have hd_ne : ((Nat.floor ((n : ℝ) ^ β) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdn1)
    field_simp [hd_ne]

/-- Genuine $O(1)$ Stirling sparse-regime expansion of `\eqref{eq:Nas05}` for
$d(n) = \lfloor n^\beta \rfloor$ ($\beta > 0$), retaining `binaryDenomH (d n)` and the Stirling
$d \log_2 e$ term. -/
theorem isBigO_binaryExactLeApprox_sparse_stirling {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactLeApprox n (d n) -
      (((d n : ℝ) * Real.logb 2 (n : ℝ) -
        ((d n : ℝ) * Real.logb 2 ((d n : ℝ) / Real.exp 1) +
          (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi / (d n : ℝ)))) /
        binaryDenomH (d n))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro d
  have hd_tend := sparseFloor_tendsto hβ
  have hcH : 0 < 1 / (Real.exp 1 * Real.log 2) :=
    div_pos zero_lt_one (mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num)))
  have hH_inv := (isBigO_inv_sub_of_isBigO_sq hcH (isBigO_binaryDenomH_sub_inv_d.congr
    (fun _ ↦ by ring) (fun _ ↦ rfl))).1.comp_tendsto hd_tend
  refine ((isBigO_logb2_pred_factorial_sub.comp_tendsto hd_tend).mul hH_inv).neg_left.congr' ?_ ?_
  · filter_upwards [hd_tend.eventually_ge_atTop 2] with n _
    dsimp only [Function.comp_def, d]
    rw [binaryExactLeApprox_def]; ring
  · filter_upwards [hd_tend.eventually_ge_atTop 2] with n hdn2
    dsimp only [Function.comp_def]
    have hd_ne : ((Nat.floor ((n : ℝ) ^ β) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd_ne]

private lemma isBigO_sparse_core {β : ℝ} (hβ : 0 < β) (a₁ : ℝ)
    {g : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hg : (fun k : ℕ ↦ g k - 1 / ((k : ℝ) * κ * Real.exp 1 * Real.log 2)) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    let numRep : ℕ → ℝ := fun n ↦
      (((1 - β) * (d n : ℝ) + a₁ + β / 2) * Real.logb 2 (n : ℝ)) +
        (d n : ℝ) * Real.logb 2 (Real.exp 1)
    (fun n : ℕ ↦ (((d n : ℝ) + a₁) * Real.logb 2 (n : ℝ) -
        Real.logb 2 ((d n - 1).factorial : ℝ) - a₁) / g (d n) -
      numRep n * ((d n : ℝ) * (κ * Real.exp 1 * Real.log 2))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) ∧
    (fun n : ℕ ↦ (((d n : ℝ) + a₁) * Real.logb 2 (n : ℝ) -
        Real.logb 2 ((d n - 1).factorial : ℝ) - a₁) / g (d n) -
      κ * (1 - β) * Real.exp 1 * (n : ℝ) ^ (2 * β) * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := by
  intro d numRep
  have hd_tend := sparseFloor_tendsto hβ
  have hrp_tend := (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hg_inv_O, hg_inv_sub⟩ := isBigO_inv_sub_of_isBigO_sq
    (show 0 < 1 / (κ * Real.exp 1 * Real.log 2) by positivity)
    (hg.congr (fun _ ↦ by ring) (fun _ ↦ rfl))
  have hstirl : (fun n : ℕ ↦ Real.logb 2 ((d n - 1).factorial : ℝ) -
      (((d n : ℝ) - 1 / 2) * Real.logb 2 (d n : ℝ) -
        (d n : ℝ) * Real.logb 2 (Real.exp 1) + (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi)))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h1 := (isBigO_logb2_pred_factorial_sub.comp_tendsto hd_tend).trans
      (isBigO_of_abs_le 1 (by
        filter_upwards [hd_tend.eventually_ge_atTop 1] with n hdn1
        dsimp only [Function.comp_def]
        have hge : (1 : ℝ) ≤ ((Nat.floor ((n : ℝ) ^ β) : ℕ) : ℝ) := by exact_mod_cast hdn1
        exact ⟨by rw [one_mul, abs_of_pos (by positivity)]
                  exact div_le_one_of_le₀ hge (by positivity), zero_le_one⟩))
    refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hd_tend.eventually_ge_atTop 1] with n hdn1
    dsimp only [Function.comp_def, d]
    have hd_pos : (0 : ℝ) < ((Nat.floor ((n : ℝ) ^ β) : ℕ) : ℝ) := by exact_mod_cast hdn1
    rw [Real.logb_div hd_pos.ne' (Real.exp_pos 1).ne',
      Real.logb_div (by positivity) hd_pos.ne']; ring
  have hlog_d_sub : (fun n : ℕ ↦ ((d n : ℝ) - 1 / 2) *
      (Real.logb 2 (d n : ℝ) - β * Real.logb 2 (n : ℝ))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    isBigO_of_abs_le (2 / Real.log 2) (by
      filter_upwards [hrp_tend.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hxn2 _
      dsimp only [Function.comp_def] at hxn2
      have hfl_le : (d n : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
      have hfl_gt : (n : ℝ) ^ β - 1 < (d n : ℝ) := Nat.sub_one_lt_floor _
      let δ : ℝ := ((n : ℝ) ^ β - (d n : ℝ)) / (n : ℝ) ^ β
      have hδ0 : 0 ≤ δ := div_nonneg (by linarith) (by linarith)
      have hδ1 : δ ≤ 1 / (n : ℝ) ^ β := div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hδ_half : δ ≤ 1 / 2 :=
        hδ1.trans ((div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith))
      have hlog_eq : Real.logb 2 (d n : ℝ) - β * Real.logb 2 (n : ℝ) =
          Real.log (1 - δ) / Real.log 2 := by
        have hd_eq : (d n : ℝ) = (n : ℝ) ^ β * (1 - δ) := by
          dsimp only [δ]; field_simp [(show (0 : ℝ) < (n : ℝ) ^ β by linarith).ne']; ring
        rw [Real.logb, Real.logb, hd_eq, Real.log_mul (by linarith) (by linarith),
          Real.log_rpow (by positivity)]; ring
      have hlog_bd : |Real.log (1 - δ)| ≤ 2 * δ := by
        have := (abs_sub_abs_le_abs_sub (- Real.log (1 - δ)) δ).trans
          (abs_neg_log_one_sub_sub_le hδ_half)
        rw [abs_neg, abs_of_nonneg hδ0] at this; nlinarith
      refine ⟨?_, zero_le_one⟩
      rw [mul_one, hlog_eq, abs_mul, abs_div, abs_of_pos hlog2_pos,
        abs_of_pos (by linarith : 0 < (d n : ℝ) - 1 / 2)]
      have hprod_le : ((d n : ℝ) - 1 / 2) * (2 * δ) ≤ 2 :=
        (mul_le_mul (by linarith : (d n : ℝ) - 1 / 2 ≤ (n : ℝ) ^ β)
          (by linarith : 2 * δ ≤ 2 * (1 / (n : ℝ) ^ β)) (by positivity)
          (by linarith)).trans_eq (by field_simp [(show (0 : ℝ) < (n : ℝ) ^ β by linarith).ne'])
      calc ((d n : ℝ) - 1 / 2) * (|Real.log (1 - δ)| / Real.log 2)
          ≤ ((d n : ℝ) - 1 / 2) * ((2 * δ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hlog_bd hlog2_pos.le) (by linarith)
        _ = (((d n : ℝ) - 1 / 2) * (2 * δ)) / Real.log 2 := by ring
        _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right hprod_le hlog2_pos.le)
  have hnum_err : (fun n : ℕ ↦ (((d n : ℝ) + a₁) * Real.logb 2 (n : ℝ) -
      Real.logb 2 ((d n - 1).factorial : ℝ) - a₁) - numRep n) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
    (((hstirl.neg_left.sub hlog_d_sub).add
      (isBigO_const_const (- (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi) - a₁) one_ne_zero atTop)
      ).congr (fun _ ↦ by dsimp only [numRep]; ring) (fun _ ↦ rfl))
  have hd_le_rpow : (fun n : ℕ ↦ (d n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) :=
    isBigO_of_abs_le 1 (by
      filter_upwards [eventually_ge_atTop 1] with n _
      exact ⟨by rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.floor_le (by positivity),
        by positivity⟩)
  have hlog_rpow : (fun n : ℕ ↦ Real.log (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) :=
    ((isLittleO_log_rpow_atTop hβ).comp_tendsto tendsto_natCast_atTop_atTop).isBigO
  have h1_rpow : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) :=
    isBigO_of_abs_le 1 (by
      filter_upwards [hrp_tend.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hxn1 _
      dsimp only [Function.comp_def] at hxn1
      exact ⟨by rw [one_mul, abs_one]; exact hxn1, by positivity⟩)
  have hrpow_mul : ∀ {f₁ f₂ : ℕ → ℝ}, f₁ =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) →
      f₂ =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) →
      (fun n : ℕ ↦ f₁ n * f₂ n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := fun h₁ h₂ ↦
    (h₁.mul h₂).congr' (Eventually.of_forall fun _ ↦ rfl) (by
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n), two_mul])
  have hlogb_O : (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ β) :=
    (hlog_rpow.const_mul_left (1 / Real.log 2)).congr
      (fun _ ↦ by simp only [Real.logb]; ring) (fun _ ↦ rfl)
  have hnumRep_O : numRep =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) :=
    (hrpow_mul (((hd_le_rpow.const_mul_left (1 - β)).add
      (h1_rpow.const_mul_left (a₁ + β / 2))).congr (fun _ ↦ by ring) (fun _ ↦ rfl)) hlogb_O).add
      ((hrpow_mul hd_le_rpow (h1_rpow.const_mul_left (Real.logb 2 (Real.exp 1)))).congr
        (fun _ ↦ by ring) (fun _ ↦ rfl))
  have hpA := hrpow_mul (hnum_err.trans h1_rpow)
    ((hg_inv_O.comp_tendsto hd_tend).trans hd_le_rpow)
  have hpB : (fun n : ℕ ↦ numRep n *
      (1 / g (d n) - (d n : ℝ) * (κ * Real.exp 1 * Real.log 2))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) :=
    (hnumRep_O.mul (hg_inv_sub.comp_tendsto hd_tend)).congr
      (fun n ↦ by dsimp only [Function.comp_def, d]
                  field_simp [hκ.ne', (Real.exp_pos 1).ne', hlog2_pos.ne'])
      (fun _ ↦ by dsimp only [Function.comp_def]; ring)
  have hrep : (fun n : ℕ ↦ (((d n : ℝ) + a₁) * Real.logb 2 (n : ℝ) -
      Real.logb 2 ((d n - 1).factorial : ℝ) - a₁) / g (d n) -
      numRep n * ((d n : ℝ) * (κ * Real.exp 1 * Real.log 2))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) :=
    (hpA.add hpB).congr (fun _ ↦ by dsimp only [Function.comp_def, d]; ring) (fun _ ↦ rfl)
  have hd_sq_diff : (fun n : ℕ ↦ (d n : ℝ) ^ 2 - (n : ℝ) ^ (2 * β)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ β) := isBigO_of_abs_le 2 (by
    filter_upwards [hrp_tend.eventually_ge_atTop 2, eventually_ge_atTop 1] with n hxn2 _
    dsimp only [Function.comp_def] at hxn2
    have hfl_le : (d n : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
    have hfl_gt : (n : ℝ) ^ β - 1 < (d n : ℝ) := Nat.sub_one_lt_floor _
    refine ⟨?_, by positivity⟩
    rw [show (n : ℝ) ^ (2 * β) = ((n : ℝ) ^ β) ^ 2 by
      rw [two_mul, Real.rpow_add (by positivity), sq], abs_le]
    constructor <;> nlinarith)
  have hpC : (fun n : ℕ ↦ numRep n * ((d n : ℝ) * (κ * Real.exp 1 * Real.log 2)) -
      κ * (1 - β) * Real.exp 1 * (n : ℝ) ^ (2 * β) * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) :=
    ((((hrpow_mul hd_sq_diff hlog_rpow).const_mul_left (κ * (1 - β) * Real.exp 1)).add
      ((hrpow_mul hd_le_rpow hlog_rpow).const_mul_left (κ * (a₁ + β / 2) * Real.exp 1))).add
      ((hrpow_mul hd_le_rpow hd_le_rpow).const_mul_left (κ * Real.exp 1))).congr
      (fun _ ↦ by dsimp only [numRep]; rw [Real.logb, Real.logb, Real.log_exp]
                  field_simp [hlog2_pos.ne']; ring) (fun _ ↦ rfl)
  exact ⟨hrep, (hrep.add hpC).congr (fun _ ↦ by ring) (fun _ ↦ rfl)⟩

/-- Polynomial-denominator repaired sparse-regime expansion of `\eqref{eq:Nas01}` for
$d(n) = \lfloor n^\beta \rfloor$ ($\beta > 0$), retaining the exact Stirling
$d \log_2 e$ correction with $O(n^{2\beta})$ remainder. -/
theorem isBigO_binaryExactCardApprox_sparse_repaired {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactCardApprox n (d n) -
      ((((1 - β) * (d n : ℝ) + 1 + β / 2) * Real.logb 2 (n : ℝ) +
          (d n : ℝ) * Real.logb 2 (Real.exp 1)) *
        ((d n : ℝ) * (1 / 2 * Real.exp 1 * Real.log 2)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := by
  have h := (isBigO_sparse_core hβ 1 (κ := 1 / 2) (by norm_num)
    (isBigO_binaryDenomG_sub.congr (fun k ↦ by
      rw [show 2 / ((k : ℝ) * Real.exp 1 * Real.log 2) =
        1 / ((k : ℝ) * (1 / 2 : ℝ) * Real.exp 1 * Real.log 2) by ring]) (fun _ ↦ rfl))).1
  exact h.congr (fun n ↦ by rw [binaryExactCardApprox_def]) (fun _ ↦ rfl)

/-- Polynomial-denominator repaired sparse-regime expansion of `\eqref{eq:Nas05}` for
$d(n) = \lfloor n^\beta \rfloor$ ($\beta > 0$), retaining the exact Stirling
$d \log_2 e$ correction with $O(n^{2\beta})$ remainder. -/
theorem isBigO_binaryExactLeApprox_sparse_repaired {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactLeApprox n (d n) -
      ((((1 - β) * (d n : ℝ) + β / 2) * Real.logb 2 (n : ℝ) +
          (d n : ℝ) * Real.logb 2 (Real.exp 1)) *
        ((d n : ℝ) * (Real.exp 1 * Real.log 2)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := by
  have h := (isBigO_sparse_core hβ 0 (κ := 1) zero_lt_one
    (isBigO_binaryDenomH_sub_inv_d.congr (fun _ ↦ by ring) (fun _ ↦ rfl))).1
  exact h.congr (fun n ↦ by rw [binaryExactLeApprox_def]; ring) (fun _ ↦ rfl)

/-- Leading sparse-regime expansion of `\eqref{eq:Nas01}` for $d(n) = \lfloor n^\beta \rfloor$
($\beta > 0$, in particular $0 < \beta < 1/2$, Section 5.3 `\eqref{eq:Nas01a}`):
$M_0(n) = \frac{1 - \beta}{2} e n^{2\beta} \log n + O(n^{2\beta})$. -/
theorem isBigO_binaryExactCardApprox_sparse_leading {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactCardApprox n (d n) -
      ((1 - β) / 2) * Real.exp 1 * (n : ℝ) ^ (2 * β) * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := by
  have h := (isBigO_sparse_core hβ 1 (κ := 1 / 2) (by norm_num)
    (isBigO_binaryDenomG_sub.congr (fun k ↦ by
      rw [show 2 / ((k : ℝ) * Real.exp 1 * Real.log 2) =
        1 / ((k : ℝ) * (1 / 2 : ℝ) * Real.exp 1 * Real.log 2) by ring]) (fun _ ↦ rfl))).2
  exact h.congr (fun n ↦ by rw [binaryExactCardApprox_def]; ring) (fun _ ↦ rfl)

/-- Leading sparse-regime expansion of `\eqref{eq:Nas05}` for $d(n) = \lfloor n^\beta \rfloor$
($\beta > 0$, in particular $0 < \beta < 1/2$, Section 5.3 `\eqref{eq:Nas05a}`):
$M_0(n) = (1 - \beta) e n^{2\beta} \log n + O(n^{2\beta})$. -/
theorem isBigO_binaryExactLeApprox_sparse_leading {β : ℝ} (hβ : 0 < β) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    (fun n : ℕ ↦ binaryExactLeApprox n (d n) -
      (1 - β) * Real.exp 1 * (n : ℝ) ^ (2 * β) * Real.log (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 * β)) := by
  have h := (isBigO_sparse_core hβ 0 (κ := 1) zero_lt_one
    (isBigO_binaryDenomH_sub_inv_d.congr (fun _ ↦ by ring) (fun _ ↦ rfl))).2
  exact h.congr (fun n ↦ by rw [binaryExactLeApprox_def]; ring) (fun _ ↦ rfl)

/-- In the sparse regime $d(n) = \lfloor n^\beta \rfloor$ with $0 < \beta < 1$ (in particular
$0 < \beta < 1/2$), the exact-recovery threshold approximation on $\mathcal{P}_n^{\le d}$ is
asymptotically twice that on $\mathcal{P}_n^d$ (Section 5.3, lines 2617–2618). -/
theorem tendsto_binaryExactLeApprox_div_binaryExactCardApprox_sparse {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    let d := fun n : ℕ ↦ Nat.floor ((n : ℝ) ^ β)
    Tendsto (fun n : ℕ ↦ binaryExactLeApprox n (d n) / binaryExactCardApprox n (d n))
      atTop (nhds 2) := by
  intro d
  let L : ℕ → ℝ := fun n ↦ ((1 - β) / 2) * Real.exp 1 * (n : ℝ) ^ (2 * β) * Real.log (n : ℝ)
  have hc_pos : 0 < ((1 - β) / 2) * Real.exp 1 := mul_pos (by linarith) (Real.exp_pos 1)
  have h := tendsto_div_of_isBigO_scale (a₁ := 2) (a₂ := 1) one_ne_zero (L := L)
    (w := fun n : ℕ ↦ (n : ℝ) ^ (2 * β))
    (by filter_upwards [eventually_ge_atTop 2] with n hn2
        exact mul_pos (mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _))
          (Real.log_pos (by exact_mod_cast hn2)))
    (by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / (((1 - β) / 2) * Real.exp 1)) *
          (1 / Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul
          (1 / (((1 - β) / 2) * Real.exp 1))
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      dsimp only [L]
      field_simp [hc_pos.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _).ne',
        (Real.log_pos (by exact_mod_cast hn2 : (1 : ℝ) < n)).ne'])
    ((isBigO_binaryExactLeApprox_sparse_leading hβ0).congr
      (fun _ ↦ by dsimp only [L, d]; ring) (fun _ ↦ rfl))
    ((isBigO_binaryExactCardApprox_sparse_leading hβ0).congr
      (fun _ ↦ by dsimp only [L, d]; ring) (fun _ ↦ rfl))
  rwa [div_one] at h

end Papers.arxiv_2101_06130
