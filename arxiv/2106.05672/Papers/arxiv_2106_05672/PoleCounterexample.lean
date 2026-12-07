module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.DirichletContinuation
public import Papers.arxiv_2106_05672.ShiftedPoleBounds

import Mathlib.Analysis.Analytic.Binomial
import Papers.arxiv_2106_05672.DirichletSeries
import Papers.arxiv_2106_05672.IntervalBounds
import Papers.arxiv_2106_05672.ZeckendorfDelta

/-!
# Section 4 Errata Counterexamples

This module establishes concrete compiling counterexamples to the unshifted functional-equation
corollaries (Eqs. (3)–(5)) and the unshifted global pole-location claim of Theorem 1 in Section 4
of `arXiv:2106.05672v2`:

1. **Equations (3)–(5) (`g0_5_.tex`, lines 297, 305, 312)**: at `s = 2`, the omitted `β^{-s}` /
   `δ(1)^{-s}` / `(1 - β^{-2s})` factors cause the literal equations to fail (`eq3_false_at_two`,
   `eq4_false_at_two`, `eq5_false_at_two`).
2. **Global pole-location claim in Theorem 1 (`g0_5_.tex`, lines 80, 331–332)**: at
   `shiftedPolePoint := -2 + (π / log β) * i`, the characteristic denominator `denomF` does not
   vanish (`denomF_shiftedPolePoint_ne_zero`), yet `meroF` fails to be analytic
   (`not_analyticAt_meroF_shiftedPolePoint`), reflecting the negative-integer shift in
   `pole_meroF_dichotomy`.

## Main declarations

* `Papers.arxiv_2106_05672.eq3_false_at_two`,
  `Papers.arxiv_2106_05672.eq4_false_at_two`,
  `Papers.arxiv_2106_05672.eq5_false_at_two`: failure of the literal Eqs. (3)–(5) at `s = 2`.
* `Papers.arxiv_2106_05672.denomF_shiftedPolePoint_ne_zero`: `denomF s₀ ≠ 0`.
* `Papers.arxiv_2106_05672.not_analyticAt_meroF_shiftedPolePoint`,
  `Papers.arxiv_2106_05672.meromorphicOrderAt_meroF_shiftedPolePoint_lt_zero`: `meroF` is
  non-analytic and has negative meromorphic order (a pole) at `s₀ = -2 + (π / log β) * i`.
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Counterexamples at `s = 2` to literal Eqs. (3), (4), and (5) -/

/-- Counterexample at `s = 2` showing that `dirichletF s` does not equal
`β^{-s} dirichletF s + dirichletG s + 1 / δ(1)^s` when the extraneous `+ 1 / δ(1)^s` term is
included. -/
theorem eq3_false_at_two :
    dirichletF 2 ≠
      (beta : ℂ) ^ (-(2 : ℂ)) * dirichletF 2 + dirichletG 2 + 1 / (delta 1 : ℂ) ^ (2 : ℂ) := by
  intro h
  have ht := dirichletF_eq_beta_cpow_neg_mul_add_dirichletG (s := 2) (by norm_num)
  have hd0 : (delta 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'
  have hne : 1 / (delta 1 : ℂ) ^ (2 : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hd0))
  exact hne (add_eq_left.mp (h.symm.trans ht))

/-- Counterexample at `s = 2` showing that `dirichletG s` does not equal
`dirichletH s - (β^{-2s} / (1 - β^{-2s})) dirichletG s` when the `+ 1 / δ(1)^s` term is
omitted. -/
theorem eq4_false_at_two :
    dirichletG 2 ≠
      dirichletH 2 -
        ((beta : ℂ) ^ (-2 * (2 : ℂ)) / (1 - (beta : ℂ) ^ (-2 * (2 : ℂ)))) * dirichletG 2 := by
  intro h
  have hH := dirichletH_eq_dirichletJ_add_dirichletG_sub (s := 2) (by norm_num)
  have hJ := dirichletJ_eq_mul_dirichletG (s := 2) (by norm_num)
  have hd0 : (delta 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'
  have hne : (delta 1 : ℂ) ^ (-(2 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hd0)
  rw [hH, hJ] at h
  exact hne (by linear_combination h)

/-- Counterexample at `s = 2` showing that `(1 - β^{-s}) dirichletF s` does not equal
`(1 - β^{-2s}) dirichletH s + 1 / δ(1)^s` when the factor `(1 - β^{-2s})` multiplying
`1 / δ(1)^s` is omitted. -/
theorem eq5_false_at_two :
    (1 - (beta : ℂ) ^ (-(2 : ℂ))) * dirichletF 2 ≠
      (1 - (beta : ℂ) ^ (-2 * (2 : ℂ))) * dirichletH 2 + 1 / (delta 1 : ℂ) ^ (2 : ℂ) := by
  intro h
  have ht := one_sub_beta_cpow_neg_mul_dirichletF_eq_dirichletH (s := 2) (by norm_num)
  have hd0 : (delta 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have h1 : 1 / (delta 1 : ℂ) ^ (2 : ℂ) = (delta 1 : ℂ) ^ (-(2 : ℂ)) := by
    rw [one_div, ← Complex.cpow_neg]
  rw [h1] at h
  have hmul : (beta : ℂ) ^ (-2 * (2 : ℂ)) * (delta 1 : ℂ) ^ (-(2 : ℂ)) = 0 := by
    linear_combination ht - h
  simp only [mul_eq_zero, Complex.cpow_eq_zero_iff, hb0, hd0, false_and, or_self] at hmul

/-! ### 2. Exact evaluations along the shifted root tower `s₀ = -2 + i π / ln β` -/

private lemma log_beta_ne_zero : Real.log beta ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one beta_pos one_lt_beta.ne'

private lemma beta_cpow_neg_thetaPole : (beta : ℂ) ^ (-thetaPole) = -1 := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hlog : Complex.log (beta : ℂ) = (Real.log beta : ℂ) :=
    (Complex.ofReal_log beta_pos.le).symm
  rw [Complex.cpow_def_of_ne_zero hb0, hlog]
  have harg : (Real.log beta : ℂ) * (-thetaPole) = -((Real.pi : ℂ) * Complex.I) := by
    rw [thetaPole_def]
    have hmul : (Real.log beta : ℂ) * ((Real.pi / Real.log beta : ℝ) : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ log_beta_ne_zero]
    linear_combination -Complex.I * hmul
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma denomF_thetaPole : denomF thetaPole = 2 := by
  have h3 : (beta : ℂ) ^ (-3 * thetaPole) = -1 := by
    have h1 : (beta : ℂ) ^ (-3 * thetaPole) = ((beta : ℂ) ^ (-thetaPole)) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [h1, beta_cpow_neg_thetaPole]; norm_num
  rw [denomF_def, beta_cpow_neg_thetaPole, h3]; norm_num

private lemma analyticAt_meroF_thetaPole : AnalyticAt ℂ meroF thetaPole := by
  by_contra h
  have hre : (-2 : ℝ) < thetaPole.re := by
    rw [thetaPole_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    norm_num
  have hd := denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re hre h
  rw [denomF_thetaPole] at hd
  norm_num at hd

private lemma thetaPole_add_one_ne_one : thetaPole + 1 ≠ 1 := by
  intro h
  have him : (thetaPole + 1).im = (1 : ℂ).im := congrArg Complex.im h
  simp only [thetaPole_def, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.one_im] at him
  exact div_ne_zero Real.pi_ne_zero log_beta_ne_zero him

private lemma meroF_thetaPole_eq_zero : meroF thetaPole = 0 := by
  have hre1 : 0 < (thetaPole + 1).re := by
    simp only [thetaPole_def, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re]
    norm_num
  have hre_neg1 : (-((1 : ℕ) : ℝ)) < thetaPole.re := by
    simp only [thetaPole_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    norm_num
  have h1 : AnalyticAt ℂ meroF (thetaPole + 1) :=
    analyticOnNhd_meroF_pos_re (thetaPole + 1) ⟨hre1, thetaPole_add_one_ne_one⟩
  have hfe := denomF_mul_meroF_eq_of_analyticAt 1 (z := thetaPole)
    hre_neg1 analyticAt_meroF_thetaPole
    (fun m hm ↦ by
      have hm0 : m = 0 := by have := Finset.mem_range.mp hm; omega
      subst hm0
      simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using h1)
  have h2 : (beta : ℂ) ^ (-2 * thetaPole) = 1 := by
    have hpow : (beta : ℂ) ^ (-2 * thetaPole) = ((beta : ℂ) ^ (-thetaPole)) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_thetaPole]; norm_num
  have h3 : (beta : ℂ) ^ (-3 * thetaPole) = -1 := by
    have hpow : (beta : ℂ) ^ (-3 * thetaPole) = ((beta : ℂ) ^ (-thetaPole)) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_thetaPole]; norm_num
  rw [denomF_thetaPole, funcEqRhsF_apply, beta_cpow_neg_thetaPole, h2, h3] at hfe
  simp only [sub_self, zero_mul, zero_add] at hfe
  exact (mul_eq_zero.mp hfe).resolve_left (by norm_num)

private lemma beta_cpow_neg_s1 : (beta : ℂ) ^ (-(-1 + thetaPole)) = -(beta : ℂ) := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hsplit : -(-1 + thetaPole) = (1 : ℂ) + (-thetaPole) := by ring
  rw [hsplit, Complex.cpow_add _ _ hb0, Complex.cpow_one, beta_cpow_neg_thetaPole]
  ring

private lemma beta_cpow_neg_s0 : (beta : ℂ) ^ (-shiftedPolePoint) = -((beta : ℂ) ^ 2) := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hsplit : -shiftedPolePoint = (2 : ℂ) + (-thetaPole) := by
    rw [shiftedPolePoint_def]; ring
  rw [hsplit, Complex.cpow_add _ _ hb0, Complex.cpow_two, beta_cpow_neg_thetaPole]
  ring

private lemma denomF_s1 : denomF (-1 + thetaPole) = 0 := by
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have h3 : (beta : ℂ) ^ (-3 * (-1 + thetaPole)) = (-(beta : ℂ)) ^ 3 := by
    have hpow : (beta : ℂ) ^ (-3 * (-1 + thetaPole)) =
        ((beta : ℂ) ^ (-(-1 + thetaPole))) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_s1]
  rw [denomF_def, beta_cpow_neg_s1, h3]
  linear_combination -((beta : ℂ) + 1) * hbsq

private lemma denomF_one_add_thetaPole : denomF (1 + thetaPole) = 2 := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have h1 : (beta : ℂ) ^ (-(1 + thetaPole)) = -(beta : ℂ)⁻¹ := by
    have hsplit : -(1 + thetaPole) = (-1 : ℂ) + (-thetaPole) := by ring
    rw [hsplit, Complex.cpow_add _ _ hb0, Complex.cpow_neg_one, beta_cpow_neg_thetaPole]
    ring
  have h3 : (beta : ℂ) ^ (-3 * (1 + thetaPole)) = (-(beta : ℂ)⁻¹) ^ 3 := by
    have hpow : (beta : ℂ) ^ (-3 * (1 + thetaPole)) = ((beta : ℂ) ^ (-(1 + thetaPole))) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, h1]
  rw [denomF_def, h1, h3]
  field_simp [hb0]
  linear_combination (1 - (beta : ℂ)) * hbsq

/-- `denomF` does not vanish at `shiftedPolePoint = -2 + (π / log β) * i`. -/
theorem denomF_shiftedPolePoint_ne_zero : denomF shiftedPolePoint ≠ 0 := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have h3 : (beta : ℂ) ^ (-3 * shiftedPolePoint) = (-((beta : ℂ) ^ 2)) ^ 3 := by
    have hpow : (beta : ℂ) ^ (-3 * shiftedPolePoint) = ((beta : ℂ) ^ (-shiftedPolePoint)) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_s0]
  rw [denomF_def, beta_cpow_neg_s0, h3]
  have heq : 1 - 2 * -((beta : ℂ) ^ 2) + (-((beta : ℂ) ^ 2)) ^ 3 =
      ((-6 * beta - 2 : ℝ) : ℂ) := by
    rw [show ((-6 * beta - 2 : ℝ) : ℂ) = -6 * (beta : ℂ) - 2 by push_cast; ring]
    linear_combination (-((beta : ℂ) ^ 4 + (beta : ℂ) ^ 3 + 2 * (beta : ℂ) ^ 2 +
      3 * (beta : ℂ) + 3)) * hbsq
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr (by linarith [one_lt_beta])

/-! ### 3. Tail estimates and non-analyticity at `shiftedPolePoint` -/

private lemma delta_succ_ge_linear (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (beta / √5) ≤ delta (n + 1) := by
  induction n with
  | zero =>
    rw [delta_one, Nat.cast_one, one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith [one_lt_beta]) (Real.sqrt_nonneg 5)
  | succ n ih =>
    have hstep : beta / √5 ≤ delta (n + 2) - delta (n + 1) := by
      rcases lastZeckBit_eq_zero_or_one (n + 1) with h0 | h1
      · rw [delta_succ_sub_delta_of_lastZeckBit_eq_zero h0]
        exact div_le_div_of_nonneg_right (by nlinarith [one_lt_beta]) (Real.sqrt_nonneg 5)
      · rw [delta_succ_sub_delta_of_lastZeckBit_eq_one h1]
    push_cast at ih ⊢; linarith

private lemma summable_one_div_succ_mul_succ :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) * (n + 2))) := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h0
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) (1 : ℝ)).mpr ?_ |>.summable
  refine hlim.congr fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    have : (N : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma tsum_one_div_succ_mul_succ :
    (∑' n : ℕ, 1 / ((n + 1 : ℝ) * (n + 2))) = 1 := by
  have hlim : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) (1 : ℝ)).mpr ?_ |>.tsum_eq
  refine hlim.congr fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    have : (N : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma dirichletF_k_theta_bounds {k : ℕ} (hk : 2 ≤ k) :
    ‖dirichletF ((k : ℂ) + thetaPole)‖ ≤ 4 ∧
      (fFullBall k).mem (dirichletF ((k : ℂ) + thetaPole)) := by
  have hk_re : ((k : ℂ) + thetaPole).re = (k : ℝ) := by
    simp only [thetaPole_def, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre1 : 1 < ((k : ℂ) + thetaPole).re := by rw [hk_re]; exact_mod_cast (by omega : 1 < k)
  have hrb2 : (√5 / beta) ^ 2 ≤ 2 := by
    obtain ⟨hb1, _⟩ := beta_bounds
    obtain ⟨_, hs2⟩ := sqrt_five_bounds
    have h1 : √5 / beta ≤ 1382 / 1000 := by
      rw [div_le_iff₀ beta_pos]; push_cast at hb1 hs2; nlinarith
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
  have hsum_maj : Summable (fun n : ℕ ↦ 2 * (√5 / beta) ^ 2 * (1 / ((n + 1 : ℝ) * (n + 2)))) :=
    summable_one_div_succ_mul_succ.mul_left _
  have hbound : ∀ n : ℕ, ‖1 / (delta (n + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖ ≤
      2 * (√5 / beta) ^ 2 * (1 / ((n + 1 : ℝ) * (n + 2))) := fun n ↦ by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos n),
      hk_re, Real.rpow_natCast, one_div]
    have hdk : delta (n + 1) ^ 2 ≤ delta (n + 1) ^ k :=
      pow_le_pow_right₀ (one_lt_delta_succ n).le hk
    have hinv_k : (delta (n + 1) ^ k)⁻¹ ≤ (delta (n + 1) ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos (delta_succ_pos n) _) (pow_pos (delta_succ_pos n) _)).mpr hdk
    have hpow : (((n + 1 : ℕ) : ℝ) * (beta / √5)) ^ 2 ≤ delta (n + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (delta_succ_ge_linear n) 2
    have hinv : (delta (n + 1) ^ 2)⁻¹ ≤ ((((n + 1 : ℕ) : ℝ) * (beta / √5)) ^ 2)⁻¹ :=
      (inv_le_inv₀ (pow_pos (delta_succ_pos n) _) (by positivity)).mpr hpow
    have hrew : ((((n + 1 : ℕ) : ℝ) * (beta / √5)) ^ 2)⁻¹ =
        (√5 / beta) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow, inv_div, mul_comm]
    rw [hrew] at hinv
    have hquad : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 * (1 / ((n + 1 : ℝ) * (n + 2))) := by
      rw [one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn0 ⊢
      nlinarith
    calc (delta (n + 1) ^ k)⁻¹ ≤ (delta (n + 1) ^ 2)⁻¹ := hinv_k
      _ ≤ (√5 / beta) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hinv
      _ ≤ (√5 / beta) ^ 2 * (2 * (1 / ((n + 1 : ℝ) * (n + 2)))) :=
          mul_le_mul_of_nonneg_left hquad (by positivity)
      _ = 2 * (√5 / beta) ^ 2 * (1 / ((n + 1 : ℝ) * (n + 2))) := by ring
  have hnorm_le : ‖dirichletF ((k : ℂ) + thetaPole)‖ ≤ 4 := by
    rw [dirichletF_def]
    calc ‖∑' n : ℕ, 1 / (delta (n + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖
        ≤ ∑' n : ℕ, ‖1 / (delta (n + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_dirichletF hre1)
      _ ≤ ∑' n : ℕ, 2 * (√5 / beta) ^ 2 * (1 / ((n + 1 : ℝ) * (n + 2))) :=
          (summable_norm_dirichletF hre1).tsum_le_tsum hbound hsum_maj
      _ = 2 * (√5 / beta) ^ 2 * 1 := by rw [tsum_mul_left, tsum_one_div_succ_mul_succ]
      _ ≤ 4 := by linarith
  refine ⟨hnorm_le, ?_⟩
  have hsplit := (summable_dirichletF hre1).sum_add_tsum_nat_add 20
  rw [← dirichletF_def] at hsplit
  rw [← hsplit]
  obtain ⟨B20, hB20_eq, htrunc⟩ : ∃ B20 : CBall,
      B20 = sumCBallRound (fun n ↦ deltaCpowBall n k) 20 ∧
      B20.mem (∑ n ∈ Finset.range 20, 1 / (delta (n + 1) : ℂ) ^ ((k : ℂ) + thetaPole)) :=
    ⟨_, rfl, sumCBallRound_spec (fun n ↦ deltaCpowBall n k)
      (fun n ↦ 1 / (delta (n + 1) : ℂ) ^ ((k : ℂ) + thetaPole)) 20
      (fun n hn ↦ by
        rw [one_div, ← Complex.cpow_neg]
        exact deltaCpowBall_spec hn k)⟩
  have hbr : (5 / 7 : ℝ) ≤ beta / √5 := by
    obtain ⟨hb1, _⟩ := beta_bounds
    obtain ⟨_, hs2⟩ := sqrt_five_bounds
    rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    push_cast at hb1 hs2; nlinarith
  have htail_norm : ‖∑' n : ℕ, 1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖ ≤
      ((42 / (15 ^ k : ℚ) : ℚ) : ℝ) := by
    have hsum_quad : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) * (n + 2))) :=
      summable_one_div_succ_mul_succ
    have hts20 := hsum_quad.sum_add_tsum_nat_add 20
    have hpart20 : (∑ n ∈ Finset.range 20, 1 / ((n + 1 : ℝ) * (n + 2))) = 20 / 21 := by
      have htel : ∀ m : ℕ, (∑ n ∈ Finset.range m, 1 / ((n + 1 : ℝ) * (n + 2))) =
          (m : ℝ) / ((m : ℝ) + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          have : (m : ℝ) + 1 ≠ 0 := by positivity
          have : (m : ℝ) + 2 ≠ 0 := by positivity
          field_simp; ring
      rw [htel 20]; norm_num
    have htail_quad : (∑' n : ℕ, 1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2))) = 1 / 21 := by
      rw [tsum_one_div_succ_mul_succ, hpart20] at hts20
      push_cast at hts20; linarith
    have hinj20 : Function.Injective (fun n : ℕ ↦ n + 20) := fun a b h ↦ by dsimp at h; omega
    have hsum_t : Summable (fun n : ℕ ↦
        ‖1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖) :=
      (summable_norm_dirichletF hre1).comp_injective hinj20
    have hsum_maj20 : Summable (fun n : ℕ ↦
        (882 / (15 : ℝ) ^ k) * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2)))) := by
      refine ((hsum_quad.comp_injective hinj20).mul_left (882 / (15 : ℝ) ^ k)).congr fun n ↦ ?_
      dsimp only [Function.comp_def]; push_cast; ring
    have h15_split : (15 : ℝ) ^ k / 441 = (5 / 7 : ℝ) ^ k * (21 : ℝ) ^ (k - 2) := by
      have h15 : (15 : ℝ) ^ k = (5 / 7 : ℝ) ^ k * (21 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have h21 : (21 : ℝ) ^ k = (21 : ℝ) ^ (k - 2) * (21 : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [h15, h21]; ring
    have hbound20 : ∀ n : ℕ, ‖1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖ ≤
        (882 / (15 : ℝ) ^ k) * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2))) := fun n ↦ by
      rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos (n + 20)),
        hk_re, Real.rpow_natCast, one_div]
      have hlin := delta_succ_ge_linear (n + 20)
      have hpow : (((n + 20 + 1 : ℕ) : ℝ) * (beta / √5)) ^ k ≤ delta (n + 20 + 1) ^ k :=
        pow_le_pow_left₀ (by positivity) hlin k
      have hn21 : (21 : ℝ) ≤ ((n + 20 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 21 ≤ n + 20 + 1)
      have hnk : (21 : ℝ) ^ (k - 2) * ((n + 20 + 1 : ℕ) : ℝ) ^ 2 ≤
          ((n + 20 + 1 : ℕ) : ℝ) ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn21 _) (by positivity)
      have hbrk : (5 / 7 : ℝ) ^ k ≤ (beta / √5) ^ k :=
        pow_le_pow_left₀ (by norm_num) hbr k
      have hlow : ((15 : ℝ) ^ k / 441) * ((n + 20 + 1 : ℕ) : ℝ) ^ 2 ≤ delta (n + 20 + 1) ^ k := by
        rw [h15_split, mul_assoc]
        exact (mul_le_mul hbrk hnk (by positivity) (by positivity)).trans
          (by rw [← mul_pow, mul_comm]; exact hpow)
      have hinv : (delta (n + 20 + 1) ^ k)⁻¹ ≤
          (441 / (15 : ℝ) ^ k) * (((n + 20 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h1 := (inv_le_inv₀ (pow_pos (delta_succ_pos _) k) (by positivity)).mpr hlow
        have h2 : (((15 : ℝ) ^ k / 441) * ((n + 20 + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
            (441 / (15 : ℝ) ^ k) * (((n + 20 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [mul_inv, inv_div]
        rwa [h2] at h1
      have hquad : (((n + 20 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          2 * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2))) := by
        rw [one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hn0 ⊢
        nlinarith
      calc (delta (n + 20 + 1) ^ k)⁻¹
          ≤ (441 / (15 : ℝ) ^ k) * (((n + 20 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hinv
        _ ≤ (441 / (15 : ℝ) ^ k) * (2 * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2)))) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = (882 / (15 : ℝ) ^ k) * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2))) := by ring
    calc ‖∑' n : ℕ, 1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖
        ≤ ∑' n : ℕ, ‖1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole)‖ :=
          norm_tsum_le_tsum_norm hsum_t
      _ ≤ ∑' n : ℕ, (882 / (15 : ℝ) ^ k) * (1 / ((n + 20 + 1 : ℝ) * (n + 20 + 2))) :=
          hsum_t.tsum_le_tsum hbound20 hsum_maj20
      _ = (882 / (15 : ℝ) ^ k) * (1 / 21) := by rw [tsum_mul_left, htail_quad]
      _ = ((42 / (15 ^ k : ℚ) : ℚ) : ℝ) := by push_cast; ring
  have hball : fFullBall k = B20.add ⟨0, 0, 42 / (15 ^ k : ℚ)⟩ := by
    rw [hB20_eq]; exact fFullBall_def k
  rw [hball]
  exact CBall.mem_ball_add (a := B20)
    (w := ∑' n : ℕ, 1 / (delta (n + 20 + 1) : ℂ) ^ ((k : ℂ) + thetaPole))
    (r := 42 / (15 ^ k : ℚ)) htrunc htail_norm

private lemma beta_div_sqrt_five_lt : beta / √5 < 724 / 1000 := by
  obtain ⟨_, hb2⟩ := beta_bounds
  obtain ⟨hs1, _⟩ := sqrt_five_bounds
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  push_cast at hb2 hs1; nlinarith

private lemma choose_weighted_le {z : ℂ} (hre : |z.re| ≤ 1) (him : |z.im| ≤ 653 / 100)
    {m : ℕ} (hm21 : 21 ≤ m) :
    (beta / √5) ^ m * ‖Ring.choose z m‖ ≤ 1400 * (19 / 25 : ℝ) ^ (m - 21) := by
  have hprod : ∀ k : ℕ, ‖Ring.choose z k‖ ≤
      ∏ j ∈ Finset.range k, (8 + (j : ℝ)) / ((j + 1 : ℕ) : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [choose_succ, Finset.prod_range_succ, mul_div_assoc, norm_mul, norm_div,
        show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ‖z - (k : ℂ)‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_sub_le _ _
        _ ≤ |z.re| + |z.im| + (k : ℝ) := by
          rw [Complex.norm_natCast]; linarith [Complex.norm_le_abs_re_add_abs_im z]
        _ ≤ 8 + (k : ℝ) := by linarith
  have h21_prod : ∏ j ∈ Finset.range 21, (8 + (j : ℝ)) / ((j + 1 : ℕ) : ℝ) ≤ 1200000 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  have hbase : (beta / √5) ^ 21 * ‖Ring.choose z 21‖ ≤ 1400 := by
    have hr21 : (beta / √5) ^ 21 ≤ (724 / 1000 : ℝ) ^ 21 :=
      pow_le_pow_left₀ beta_div_sqrt_five_pos.le beta_div_sqrt_five_lt.le 21
    calc (beta / √5) ^ 21 * ‖Ring.choose z 21‖
        ≤ (724 / 1000 : ℝ) ^ 21 * 1200000 :=
          mul_le_mul hr21 ((hprod 21).trans h21_prod) (norm_nonneg _) (by positivity)
      _ ≤ 1400 := by norm_num
  have hr_lt : (beta / √5) * (23 / 22) < 19 / 25 := by
    have h1 := beta_div_sqrt_five_lt
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm21
  clear hm21
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    rw [show 21 + (d + 1) = (21 + d) + 1 by omega, pow_succ, choose_succ, mul_div_assoc,
      norm_mul, norm_div, show ((21 + d : ℕ) : ℂ) + 1 = (((21 + d) + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast, pow_succ]
    have hre_le : |z.re - ((21 + d : ℕ) : ℝ)| ≤ ((21 + d : ℕ) : ℝ) + 1 := by
      rw [abs_le]; rcases abs_le.mp hre with ⟨h1, h2⟩; constructor <;> linarith
    have hnsq : ‖z - ((21 + d : ℕ) : ℂ)‖ ^ 2 ≤ (((21 + d : ℕ) : ℝ) + 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero]
      have hx21 : (21 : ℝ) ≤ ((21 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ 21 + d)
      have h1 : (z.re - ((21 + d : ℕ) : ℝ)) ^ 2 ≤ (((21 + d : ℕ) : ℝ) + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have h2 : z.im ^ 2 ≤ (653 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      ring_nf at h1 ⊢
      nlinarith
    have hnorm_le : ‖z - ((21 + d : ℕ) : ℂ)‖ ≤ ((21 + d : ℕ) : ℝ) + 2 := by
      nlinarith [norm_nonneg (z - ((21 + d : ℕ) : ℂ))]
    have hstep : (beta / √5) * (‖z - ((21 + d : ℕ) : ℂ)‖ / (((21 + d) + 1 : ℕ) : ℝ)) ≤ 19 / 25 := by
      have hdiv : ‖z - ((21 + d : ℕ) : ℂ)‖ / (((21 + d) + 1 : ℕ) : ℝ) ≤ 23 / 22 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast at hnorm_le ⊢
        linarith
      calc (beta / √5) * (‖z - ((21 + d : ℕ) : ℂ)‖ / (((21 + d) + 1 : ℕ) : ℝ))
          ≤ (beta / √5) * (23 / 22) :=
            mul_le_mul_of_nonneg_left hdiv beta_div_sqrt_five_pos.le
        _ ≤ 19 / 25 := hr_lt.le
    calc (beta / √5) ^ (21 + d) * (beta / √5) *
          (‖Ring.choose z (21 + d)‖ * (‖z - ((21 + d : ℕ) : ℂ)‖ / (((21 + d) + 1 : ℕ) : ℝ)))
        = ((beta / √5) ^ (21 + d) * ‖Ring.choose z (21 + d)‖) *
          ((beta / √5) * (‖z - ((21 + d : ℕ) : ℂ)‖ / (((21 + d) + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (1400 * (19 / 25 : ℝ) ^ d) * (19 / 25) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = 1400 * ((19 / 25 : ℝ) ^ d * (19 / 25)) := by ring

private lemma tailShiftF_theta_norm_le {a : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) {N : ℕ} (hN : 21 ≤ N) :
    ‖tailShiftF N ((a : ℂ) + thetaPole)‖ ≤ 24000 * (19 / 25 : ℝ) ^ (N - 20) := by
  rcases ha with ⟨ha_lo, ha_hi⟩
  obtain ⟨_, hth⟩ := theta_im_bounds
  have hth_pos : 0 < Real.pi / Real.log beta := div_pos Real.pi_pos (Real.log_pos one_lt_beta)
  have hre_b : |(-((a : ℂ) + thetaPole)).re| ≤ 1 := by
    simp only [thetaPole_def, Complex.neg_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, abs_neg]
    rw [abs_le]
    have ha1 : (-1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
    have ha2 : (a : ℝ) ≤ 1 := by exact_mod_cast ha_hi
    constructor <;> linarith
  have him_b : |(-((a : ℂ) + thetaPole)).im| ≤ 653 / 100 := by
    simp only [thetaPole_def, Complex.neg_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add, abs_neg]
    rw [abs_of_pos hth_pos]
    push_cast at hth; linarith
  simp only [tailShiftF_apply]
  have hsum_maj : Summable (fun k : ℕ ↦ (5600 : ℝ) * (19 / 25 : ℝ) ^ (N - 20 + k)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (19 / 25 : ℝ) < 1)).comp_injective
      (fun x y h ↦ by dsimp at h; omega : Function.Injective (fun k ↦ N - 20 + k))).mul_left _
  have hbound : ∀ k : ℕ, ‖((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) *
      Ring.choose (-((a : ℂ) + thetaPole)) (N + k + 1) *
      dirichletF ((a : ℂ) + thetaPole + (N + k + 1 : ℕ))‖ ≤
      (5600 : ℝ) * (19 / 25 : ℝ) ^ (N - 20 + k) := fun k ↦ by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos beta_div_sqrt_five_pos]
    have hnn : 0 ≤ a + ((N + k + 1 : ℕ) : ℤ) := by
      have hpos1 : (1 : ℤ) ≤ ((N + k + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ N + k + 1)
      omega
    have hk2 : 2 ≤ (a + ((N + k + 1 : ℕ) : ℤ)).toNat := by
      have hpos3 : (3 : ℤ) ≤ ((N + k + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 3 ≤ N + k + 1)
      push_cast at hpos3
      omega
    have hcast : (((a + ((N + k + 1 : ℕ) : ℤ)).toNat : ℕ) : ℂ) =
        (a : ℂ) + ((N + k + 1 : ℕ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hshift : (a : ℂ) + thetaPole + ((N + k + 1 : ℕ) : ℂ) =
        (((a + ((N + k + 1 : ℕ) : ℤ)).toNat : ℕ) : ℂ) + thetaPole := by
      rw [hcast]; ring
    rw [hshift]
    have hF := (dirichletF_k_theta_bounds hk2).1
    have hc := choose_weighted_le hre_b him_b (by omega : 21 ≤ N + k + 1)
    rw [show N + k + 1 - 21 = N - 20 + k by omega] at hc
    calc (beta / √5) ^ (N + k + 1) * ‖Ring.choose (-((a : ℂ) + thetaPole)) (N + k + 1)‖ *
          ‖dirichletF ((((a + ((N + k + 1 : ℕ) : ℤ)).toNat : ℕ) : ℂ) + thetaPole)‖
        ≤ (1400 * (19 / 25 : ℝ) ^ (N - 20 + k)) * 4 := by gcongr
      _ = 5600 * (19 / 25 : ℝ) ^ (N - 20 + k) := by ring
  have hsum_lhs : Summable (fun k : ℕ ↦ ‖((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) *
      Ring.choose (-((a : ℂ) + thetaPole)) (N + k + 1) *
      dirichletF ((a : ℂ) + thetaPole + (N + k + 1 : ℕ))‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_maj
  have hgeom : (∑' k : ℕ, (5600 : ℝ) * (19 / 25 : ℝ) ^ (N - 20 + k)) ≤
      24000 * (19 / 25 : ℝ) ^ (N - 20) := by
    have h1 : ∀ k : ℕ, (5600 : ℝ) * (19 / 25 : ℝ) ^ (N - 20 + k) =
        (5600 * (19 / 25 : ℝ) ^ (N - 20)) * (19 / 25 : ℝ) ^ k := fun k ↦ by
      rw [pow_add]; ring
    simp_rw [h1, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (19 / 25 : ℝ) < 1)]
    rw [mul_right_comm]
    gcongr
    norm_num
  calc ‖∑' k : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) *
          Ring.choose (-((a : ℂ) + thetaPole)) (N + k + 1) *
          dirichletF ((a : ℂ) + thetaPole + (N + k + 1 : ℕ))‖
      ≤ ∑' k : ℕ, ‖((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) *
          Ring.choose (-((a : ℂ) + thetaPole)) (N + k + 1) *
          dirichletF ((a : ℂ) + thetaPole + (N + k + 1 : ℕ))‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' k : ℕ, (5600 : ℝ) * (19 / 25 : ℝ) ^ (N - 20 + k) :=
        hsum_lhs.tsum_le_tsum hbound hsum_maj
    _ ≤ 24000 * (19 / 25 : ℝ) ^ (N - 20) := hgeom

private lemma analyticAt_meroF_one_add_thetaPole : AnalyticAt ℂ meroF (1 + thetaPole) := by
  refine analyticOnNhd_meroF_pos_re (1 + thetaPole) ⟨?_, fun h ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, thetaPole_def, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  · exact thetaPole_add_one_ne_one (by ring_nf at h ⊢; exact h)

private lemma hasSum_one_div_add99_mul_add100 :
    HasSum (fun n : ℕ ↦ 1 / (((n + 99 : ℕ) : ℝ) * ((n + 100 : ℕ) : ℝ))) (1 / 99) := by
  have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 99)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 98)).congr
      (fun N ↦ by simp only [Function.comp_apply, Nat.cast_add]; ring_nf)
  have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / 99 - 1 / ((N : ℝ) + 99)) atTop (𝓝 (1 / 99)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 99)).sub h0
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) (1 / 99 : ℝ)).mpr ?_
  refine hlim.congr fun N ↦ ?_
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : (N : ℝ) + 99 ≠ 0 := by positivity
    have : (N : ℝ) + 100 ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma tsum_one_div_add99_mul_add100 :
    (∑' n : ℕ, 1 / (((n + 99 : ℕ) : ℝ) * ((n + 100 : ℕ) : ℝ))) = 1 / 99 :=
  hasSum_one_div_add99_mul_add100.tsum_eq

private lemma hasSum_one_div_sq_sub_succ :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) *
      (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2))
      ((1 / 2 : ℝ) * (1 / 99 ^ 2)) := by
  have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 99)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 98)).congr
      (fun N ↦ by simp only [Function.comp_apply, Nat.cast_add]; ring_nf)
  have hsq : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 99) ^ 2) atTop (𝓝 0) := by
    simpa [div_pow, one_pow] using h0.pow 2
  have hlim : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * (1 / 99 ^ 2 - 1 / ((N : ℝ) + 99) ^ 2)) atTop
      (𝓝 ((1 / 2 : ℝ) * (1 / 99 ^ 2))) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((tendsto_const_nhds (x := ((99 : ℝ) ^ 2)⁻¹)).sub hsq)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr ?_
  · refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
  · refine hlim.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have : (N : ℝ) + 99 ≠ 0 := by positivity
      have : (N : ℝ) + 100 ≠ 0 := by positivity
      push_cast; field_simp; ring

private lemma fTwoFullBall_spec : fTwoFullBall.mem (dirichletF ((2 : ℂ) + thetaPole)) := by
  have hre : ((2 : ℂ) + thetaPole).re = 2 := by
    simp only [thetaPole_def, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hre1 : 1 < ((2 : ℂ) + thetaPole).re := by rw [hre]; norm_num
  have hsplit := (summable_dirichletF hre1).sum_add_tsum_nat_add 100
  rw [← dirichletF_def, show (100 : ℕ) = 20 + 80 by rfl, Finset.sum_range_add] at hsplit
  rw [← hsplit, fTwoFullBall_eq]
  refine CBall.mem_ball_add (r := 1 / 99) (CBall.mem_add
    (sumCBallRound_spec _ _ 20 (fun n hn ↦ by
      rw [one_div, ← Complex.cpow_neg]; exact deltaCpowBall_spec hn 2))
    (sumCBallRound_spec _ _ 80 (fun j hj ↦ by
      rw [one_div, ← Complex.cpow_neg, show 20 + j = j + 20 by omega]
      exact extraTermBall_spec (by omega) (by omega) 2))) ?_
  have hinj : Function.Injective (fun n : ℕ ↦ n + 100) := fun a b h ↦ by dsimp at h; omega
  have hsum_t : Summable (fun n : ℕ ↦
      ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((2 : ℂ) + thetaPole)‖) :=
    (summable_norm_dirichletF hre1).comp_injective hinj
  have hsum_maj : Summable (fun n : ℕ ↦ 1 / (((n + 99 : ℕ) : ℝ) * ((n + 100 : ℕ) : ℝ))) :=
    hasSum_one_div_add99_mul_add100.summable
  have hbound : ∀ n : ℕ, ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((2 : ℂ) + thetaPole)‖ ≤
      1 / (((n + 99 : ℕ) : ℝ) * ((n + 100 : ℕ) : ℝ)) := fun n ↦ by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos _), hre,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hb := (sub_one_lt_delta_and_lt_add_one (by omega : 1 ≤ n + 100 + 1)).1
    have hd_ge : ((n + 100 : ℕ) : ℝ) ≤ delta (n + 100 + 1) := by push_cast at hb ⊢; linarith
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at hd_ge ⊢; nlinarith
  calc ‖∑' n : ℕ, 1 / (delta (n + 100 + 1) : ℂ) ^ ((2 : ℂ) + thetaPole)‖
      ≤ ∑' n : ℕ, ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((2 : ℂ) + thetaPole)‖ :=
        norm_tsum_le_tsum_norm hsum_t
    _ ≤ ∑' n : ℕ, 1 / (((n + 99 : ℕ) : ℝ) * ((n + 100 : ℕ) : ℝ)) :=
        hsum_t.tsum_le_tsum hbound hsum_maj
    _ = ((1 / 99 : ℚ) : ℝ) := by rw [tsum_one_div_add99_mul_add100]; norm_num

private lemma fThreeFullBall_spec : fThreeFullBall.mem (dirichletF ((3 : ℂ) + thetaPole)) := by
  have hre : ((3 : ℂ) + thetaPole).re = 3 := by
    simp only [thetaPole_def, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hre1 : 1 < ((3 : ℂ) + thetaPole).re := by rw [hre]; norm_num
  have hsplit := (summable_dirichletF hre1).sum_add_tsum_nat_add 100
  rw [← dirichletF_def, show (100 : ℕ) = 20 + 80 by rfl, Finset.sum_range_add] at hsplit
  rw [← hsplit, fThreeFullBall_eq]
  refine CBall.mem_ball_add (r := 1 / 10000) (CBall.mem_add
    (sumCBallRound_spec _ _ 20 (fun n hn ↦ by
      rw [one_div, ← Complex.cpow_neg]; exact deltaCpowBall_spec hn 3))
    (sumCBallRound_spec _ _ 80 (fun j hj ↦ by
      rw [one_div, ← Complex.cpow_neg, show 20 + j = j + 20 by omega]
      exact extraTermBall_spec (by omega) (by omega) 3))) ?_
  have hinj : Function.Injective (fun n : ℕ ↦ n + 100) := fun a b h ↦ by dsimp at h; omega
  have hsum_t : Summable (fun n : ℕ ↦
      ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((3 : ℂ) + thetaPole)‖) :=
    (summable_norm_dirichletF hre1).comp_injective hinj
  have hsum_maj : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) *
      (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2)) :=
    hasSum_one_div_sq_sub_succ.summable
  have hbound : ∀ n : ℕ, ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((3 : ℂ) + thetaPole)‖ ≤
      (1 / 2 : ℝ) * (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2) := fun n ↦ by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos _), hre,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hb := (sub_one_lt_delta_and_lt_add_one (by omega : 1 ≤ n + 100 + 1)).1
    have hd_ge : ((n + 100 : ℕ) : ℝ) ≤ delta (n + 100 + 1) := by push_cast at hb ⊢; linarith
    have h1 : 1 / delta (n + 100 + 1) ^ 3 ≤ 1 / ((n + 100 : ℕ) : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hd_ge 3)
    have h2 : 1 / ((n + 100 : ℕ) : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) * (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2) := by
      rw [← sub_nonneg]
      have hpos1 : ((n + 99 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpos2 : ((n + 100 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiff : (1 / 2 : ℝ) * (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2) -
          1 / ((n + 100 : ℕ) : ℝ) ^ 3 =
          (3 * (n : ℝ) + 298) / (2 * ((n + 99 : ℕ) : ℝ) ^ 2 * ((n + 100 : ℕ) : ℝ) ^ 3) := by
        push_cast at hpos1 hpos2 ⊢; field_simp; ring
      rw [hdiff]; positivity
    exact h1.trans h2
  calc ‖∑' n : ℕ, 1 / (delta (n + 100 + 1) : ℂ) ^ ((3 : ℂ) + thetaPole)‖
      ≤ ∑' n : ℕ, ‖1 / (delta (n + 100 + 1) : ℂ) ^ ((3 : ℂ) + thetaPole)‖ :=
        norm_tsum_le_tsum_norm hsum_t
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) *
          (1 / ((n + 99 : ℕ) : ℝ) ^ 2 - 1 / ((n + 100 : ℕ) : ℝ) ^ 2) :=
        hsum_t.tsum_le_tsum hbound hsum_maj
    _ = (1 / 2 : ℝ) * (1 / 99 ^ 2) := hasSum_one_div_sq_sub_succ.tsum_eq
    _ ≤ ((1 / 10000 : ℚ) : ℝ) := by norm_num

private lemma meroF_one_add_theta_ball : fOneFullBall.mem (meroF (1 + thetaPole)) := by
  have han1 := analyticAt_meroF_one_add_thetaPole
  have hfe := denomF_mul_meroF_eq_of_analyticAt 90 (z := 1 + thetaPole)
    (by
      simp only [thetaPole_def, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num)
    han1 (fun m _ ↦ by
      refine analyticOnNhd_meroF_pos_re _ ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, thetaPole_def, Complex.add_re, Complex.one_re,
          Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      · intro h
        have him := congrArg Complex.im h
        simp only [thetaPole_def, Complex.add_im, Complex.one_im, Complex.natCast_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, zero_add] at him
        exact div_ne_zero Real.pi_ne_zero log_beta_ne_zero him)
  rw [denomF_one_add_thetaPole] at hfe
  have hmero : meroF (1 + thetaPole) = ((1 / 2 : ℚ) : ℂ) * funcEqRhsF 90 (1 + thetaPole) := by
    push_cast; linear_combination (1 / 2 : ℂ) * hfe
  rw [hmero]
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have h1 : (beta : ℂ) ^ (-(1 + thetaPole)) = -(beta : ℂ)⁻¹ := by
    have hsplit : -(1 + thetaPole) = (-1 : ℂ) + (-thetaPole) := by ring
    rw [hsplit, Complex.cpow_add _ _ hb0, Complex.cpow_neg_one, beta_cpow_neg_thetaPole]; ring
  have h3 : (beta : ℂ) ^ (-3 * (1 + thetaPole)) = (-(beta : ℂ)⁻¹) ^ 3 := by
    have hpow : (beta : ℂ) ^ (-3 * (1 + thetaPole)) = ((beta : ℂ) ^ (-(1 + thetaPole))) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, h1]
  have h2 : (beta : ℂ) ^ (-2 * (1 + thetaPole)) = (-(beta : ℂ)⁻¹) ^ 2 := by
    have hpow : (beta : ℂ) ^ (-2 * (1 + thetaPole)) = ((beta : ℂ) ^ (-(1 + thetaPole))) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, h1]
  have hbinv : (beta : ℂ)⁻¹ = (beta : ℂ) - 1 := by field_simp [hb0]; linear_combination -hbsq
  have hbinv3 : (-(beta : ℂ)⁻¹) ^ 3 = 3 - 2 * (beta : ℂ) := by
    rw [hbinv]; linear_combination -((beta : ℂ) - 2) * hbsq
  have hbinv2 : 1 - (-(beta : ℂ)⁻¹) ^ 2 = (beta : ℂ) - 1 := by
    rw [hbinv]; linear_combination -hbsq
  obtain ⟨hb1, hb2⟩ := beta_bounds
  have hpref_eq : (beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole)) =
      ((beta - 2 : ℝ) : ℂ) := by
    rw [h1, h3, hbinv3, hbinv]; push_cast; ring
  have hpref_ball :
      (realIntervalBall (16180335 / 10000000 - 2) (1618034 / 1000000 - 2)).mem
        ((beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole))) := by
    rw [hpref_eq]
    refine realIntervalBall_spec ?_ ?_
    · push_cast at hb1 hb2 ⊢; linarith
    · push_cast at hb1 hb2 ⊢; linarith
  have hc_ball :
      ((realIntervalBall (16180335 / 10000000 - 1) (1618034 / 1000000 - 1)).mul
        (deltaCpowBall 0 1)).mem
        ((1 - (beta : ℂ) ^ (-2 * (1 + thetaPole))) * (delta 1 : ℂ) ^ (-(1 + thetaPole))) := by
    rw [h2, hbinv2, show (beta : ℂ) - 1 = ((beta - 1 : ℝ) : ℂ) by push_cast; ring,
      show -(1 + thetaPole) = -((1 : ℂ) + thetaPole) by ring]
    refine CBall.mem_mul (realIntervalBall_spec ?_ ?_)
      (by simpa only [zero_add, Nat.cast_one] using deltaCpowBall_spec (n := 0) (by omega) 1)
    · push_cast at hb1 hb2 ⊢; linarith
    · push_cast at hb1 hb2 ⊢; linarith
  have hz1 : ((⟨-1, 0, 0⟩ : CBall).sub thetaBall).mem (-(1 + thetaPole)) := by
    rw [show -(1 + thetaPole) = (-1 : ℂ) - thetaPole by ring]
    exact CBall.mem_sub (by rw [CBall.mem_def, CBall.center_def]; simp) thetaBall_spec
  let fn1 := fun m ↦ if m = 0 then fTwoFullBall else if m = 1 then fThreeFullBall else
    fFullBall (m + 2)
  let S90 : CBall :=
    (iterStepBallFrom 0 ((⟨-1, 0, 0⟩ : CBall).sub thetaBall) fn1 45).1.add
      (iterStepBallFrom 45 ((⟨-1, 0, 0⟩ : CBall).sub thetaBall) fn1 45).1
  have hsum_ball :
      S90.mem (∑ m ∈ Finset.range 90, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
        Ring.choose (-(1 + thetaPole)) (m + 1) * meroF (1 + thetaPole + (m + 1 : ℕ))) := by
    rw [show (90 : ℕ) = 45 + 45 by rfl]
    refine sumCBallRound_split_mem _ _ _ 45 45 (fun m _ ↦ ?_)
    have hre2 : 1 < (1 + thetaPole + (m + 1 : ℕ)).re := by
      simp only [thetaPole_def, Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hshift : 1 + thetaPole + (m + 1 : ℕ) = ((m + 2 : ℕ) : ℂ) + thetaPole := by
      push_cast; ring
    rw [meroF_eq_dirichletF hre2, hshift]
    have hterm : (fn1 m).mem (dirichletF (((m + 2 : ℕ) : ℂ) + thetaPole)) := by
      dsimp only [fn1]
      split_ifs with h0 h1
      · subst h0; exact fTwoFullBall_spec
      · subst h1; exact fThreeFullBall_spec
      · exact (dirichletF_k_theta_bounds (by omega)).2
    have hmul1 := CBall.mem_mul (rPowBall_spec (m + 1)) (chooseBall_spec hz1 (m + 1))
    exact CBall.mem_mul hmul1 hterm
  have hsplit_rhs : ((1 / 2 : ℚ) : ℂ) * funcEqRhsF 90 (1 + thetaPole) =
      ((1 / 2 : ℚ) : ℂ) * (((beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole))) *
        (∑ m ∈ Finset.range 90, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-(1 + thetaPole)) (m + 1) * meroF (1 + thetaPole + (m + 1 : ℕ))) +
        (1 - (beta : ℂ) ^ (-2 * (1 + thetaPole))) * (delta 1 : ℂ) ^ (-(1 + thetaPole))) +
      ((1 / 2 : ℚ) : ℂ) * (((beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole))) *
        tailShiftF 90 (1 + thetaPole)) := by
    simp only [funcEqRhsF_apply]; ring
  rw [hsplit_rhs, fOneFullBall_eq]
  refine CBall.mem_ball_add (r := 1 / 500)
    (CBall.mem_smulRat (CBall.mem_add (CBall.mem_mul hpref_ball hsum_ball) hc_ball)) ?_
  have htail := tailShiftF_theta_norm_le (a := 1) (by omega) (N := 90) (by omega)
  rw [Int.cast_one] at htail
  have hpref_norm :
      ‖(beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole))‖ ≤ 2 := by
    rw [hpref_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    push_cast at hb1 hb2; constructor <;> linarith
  rw [norm_mul, norm_mul, Complex.norm_ratCast]
  calc |((1 / 2 : ℚ) : ℝ)| *
        (‖(beta : ℂ) ^ (-(1 + thetaPole)) - (beta : ℂ) ^ (-3 * (1 + thetaPole))‖ *
          ‖tailShiftF 90 (1 + thetaPole)‖)
      ≤ (1 / 2) * (2 * (24000 * (19 / 25 : ℝ) ^ (90 - 20))) := by
        gcongr; norm_num
    _ ≤ ((1 / 500 : ℚ) : ℝ) := by push_cast; norm_num

private lemma funcEqRhsF_s1_ball : rhsS1FullBall.mem (funcEqRhsF 80 (-1 + thetaPole)) := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hd0 : (delta 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have h3 : (beta : ℂ) ^ (-3 * (-1 + thetaPole)) = (-(beta : ℂ)) ^ 3 := by
    have hpow : (beta : ℂ) ^ (-3 * (-1 + thetaPole)) =
        ((beta : ℂ) ^ (-(-1 + thetaPole))) ^ 3 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_s1]
  have h2 : (beta : ℂ) ^ (-2 * (-1 + thetaPole)) = (-(beta : ℂ)) ^ 2 := by
    have hpow : (beta : ℂ) ^ (-2 * (-1 + thetaPole)) =
        ((beta : ℂ) ^ (-(-1 + thetaPole))) ^ 2 := by
      rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
    rw [hpow, beta_cpow_neg_s1]
  have hpref_eq : (beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole)) =
      ((beta + 1 : ℝ) : ℂ) := by
    rw [beta_cpow_neg_s1, h3, Complex.ofReal_add, Complex.ofReal_one]
    linear_combination ((beta : ℂ) + 1) * hbsq
  have hc_eq : (1 - (beta : ℂ) ^ (-2 * (-1 + thetaPole))) * (delta 1 : ℂ) ^ (-(-1 + thetaPole)) =
      (((-beta : ℝ) : ℂ) * ((delta 1 : ℝ) : ℂ)) * (delta 1 : ℂ) ^ (-((0 : ℕ) + thetaPole)) := by
    have hpowd : (delta 1 : ℂ) ^ (-(-1 + thetaPole)) =
        (delta 1 : ℂ) * (delta 1 : ℂ) ^ (-((0 : ℕ) + thetaPole)) := by
      have hsplit : -(-1 + thetaPole) = (1 : ℂ) + (-((0 : ℕ) + thetaPole)) := by
        simp only [Nat.cast_zero, zero_add]; ring
      rw [hsplit, Complex.cpow_add _ _ hd0, Complex.cpow_one]
    rw [h2, hpowd, Complex.ofReal_neg]
    linear_combination (-((delta 1 : ℂ) * (delta 1 : ℂ) ^ (-((0 : ℕ) + thetaPole)))) * hbsq
  obtain ⟨hb1, hb2⟩ := beta_bounds
  obtain ⟨hd1_lo, hd1_hi⟩ := delta_bounds_lt_twenty 0 (by decide)
  rw [deltaRat_zero_eq] at hd1_lo hd1_hi
  have hpref_ball :
      (realIntervalBall (16180335 / 10000000 + 1) (1618034 / 1000000 + 1)).mem
        ((beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole))) := by
    rw [hpref_eq]
    refine realIntervalBall_spec ?_ ?_
    · push_cast at hb1 hb2 ⊢; linarith
    · push_cast at hb1 hb2 ⊢; linarith
  have hc_ball :
      (((realIntervalBall (-(1618034 / 1000000)) (-(16180335 / 10000000))).mul
        (realIntervalBall (1170820 / 1000000) (1170821 / 1000000))).mul (deltaCpowBall 0 0)).mem
        ((1 - (beta : ℂ) ^ (-2 * (-1 + thetaPole))) * (delta 1 : ℂ) ^ (-(-1 + thetaPole))) := by
    rw [hc_eq]
    refine CBall.mem_mul (CBall.mem_mul (realIntervalBall_spec ?_ ?_) (realIntervalBall_spec ?_ ?_))
      (deltaCpowBall_spec (n := 0) (by omega) 0)
    · push_cast at hb1 hb2 ⊢; linarith
    · push_cast at hb1 hb2 ⊢; linarith
    · push_cast at hd1_lo ⊢; linarith
    · push_cast at hd1_hi ⊢; linarith
  have hz0 : ((⟨1, 0, 0⟩ : CBall).sub thetaBall).mem (-(-1 + thetaPole)) := by
    rw [show -(-1 + thetaPole) = (1 : ℂ) - thetaPole by ring]
    exact CBall.mem_sub (by rw [CBall.mem_def, CBall.center_def]; simp) thetaBall_spec
  have hsum80 : (∑ m ∈ Finset.range 80, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
      Ring.choose (-(-1 + thetaPole)) (m + 1) * meroF (-1 + thetaPole + (m + 1 : ℕ))) =
      ∑ j ∈ Finset.range 79, ((beta / √5 : ℝ) : ℂ) ^ (j + 1 + 1) *
        Ring.choose (-(-1 + thetaPole)) (j + 1 + 1) * meroF (-1 + thetaPole + (j + 1 + 1 : ℕ)) := by
    rw [Finset.sum_range_succ']
    have hm0 : meroF (-1 + thetaPole + ((0 : ℕ) + 1 : ℕ)) = 0 := by
      have heq : -1 + thetaPole + ((0 : ℕ) + 1 : ℕ) = thetaPole := by push_cast; ring
      rw [heq, meroF_thetaPole_eq_zero]
    rw [hm0, mul_zero, add_zero]
  let fn := fun m ↦ if m = 1 then fOneFullBall else if m = 2 then fTwoFullBall else
    if m = 3 then fThreeFullBall else fFullBall m
  let S79 : CBall :=
    (iterStepBallFrom 1 ((⟨1, 0, 0⟩ : CBall).sub thetaBall) fn 40).1.add
      (iterStepBallFrom 41 ((⟨1, 0, 0⟩ : CBall).sub thetaBall) fn 39).1
  have hsum_ball :
      S79.mem (∑ j ∈ Finset.range 79, ((beta / √5 : ℝ) : ℂ) ^ (j + 1 + 1) *
        Ring.choose (-(-1 + thetaPole)) (j + 1 + 1) *
          meroF (-1 + thetaPole + (j + 1 + 1 : ℕ))) := by
    rw [show (79 : ℕ) = 40 + 39 by rfl]
    refine sumCBallRound_split_mem_one _ _ _ 40 39 (fun j _ ↦ ?_)
    have hterm : (fn (j + 1)).mem (meroF (-1 + thetaPole + (j + 1 + 1 : ℕ))) := by
      dsimp only [fn]
      split_ifs with h1 h2 h3
      · have hj0 : j = 0 := by omega
        subst hj0
        have heq : -1 + thetaPole + (0 + 1 + 1 : ℕ) = 1 + thetaPole := by push_cast; ring
        rw [heq]; exact meroF_one_add_theta_ball
      · have hj1 : j = 1 := by omega
        subst hj1
        have hre2 : 1 < (-1 + thetaPole + (1 + 1 + 1 : ℕ)).re := by
          simp only [thetaPole_def, Complex.add_re, Complex.neg_re, Complex.one_re,
            Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; norm_num
        have heq : -1 + thetaPole + (1 + 1 + 1 : ℕ) = ((2 : ℂ) + thetaPole) := by push_cast; ring
        rw [meroF_eq_dirichletF hre2, heq]; exact fTwoFullBall_spec
      · have hj2 : j = 2 := by omega
        subst hj2
        have hre3 : 1 < (-1 + thetaPole + (2 + 1 + 1 : ℕ)).re := by
          simp only [thetaPole_def, Complex.add_re, Complex.neg_re, Complex.one_re,
            Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; norm_num
        have heq : -1 + thetaPole + (2 + 1 + 1 : ℕ) = ((3 : ℂ) + thetaPole) := by push_cast; ring
        rw [meroF_eq_dirichletF hre3, heq]; exact fThreeFullBall_spec
      · have hre2 : 1 < (-1 + thetaPole + (j + 1 + 1 : ℕ)).re := by
          simp only [thetaPole_def, Complex.add_re, Complex.neg_re, Complex.one_re,
            Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          push_cast
          linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast (by omega : 1 ≤ j)]
        have heq : -1 + thetaPole + (j + 1 + 1 : ℕ) = ((j + 1 : ℕ) : ℂ) + thetaPole := by
          push_cast; ring
        rw [meroF_eq_dirichletF hre2, heq]
        exact (dirichletF_k_theta_bounds (by omega : 2 ≤ j + 1)).2
    have hmul1 := CBall.mem_mul (rPowBall_spec (j + 1 + 1)) (chooseBall_spec hz0 (j + 1 + 1))
    exact CBall.mem_mul hmul1 hterm
  have hsplit_rhs : funcEqRhsF 80 (-1 + thetaPole) =
      (((beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole))) *
        (∑ j ∈ Finset.range 79, ((beta / √5 : ℝ) : ℂ) ^ (j + 1 + 1) *
          Ring.choose (-(-1 + thetaPole)) (j + 1 + 1) * meroF (-1 + thetaPole + (j + 1 + 1 : ℕ))) +
        (1 - (beta : ℂ) ^ (-2 * (-1 + thetaPole))) * (delta 1 : ℂ) ^ (-(-1 + thetaPole))) +
      (((beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole))) *
        tailShiftF 80 (-1 + thetaPole)) := by
    simp only [funcEqRhsF_apply]; rw [hsum80]; ring
  rw [hsplit_rhs, rhsS1FullBall_eq]
  refine CBall.mem_ball_add (r := 1 / 10)
    (CBall.mem_add (CBall.mem_mul hpref_ball hsum_ball) hc_ball) ?_
  have htail := tailShiftF_theta_norm_le (a := -1) (by omega) (N := 80) (by omega)
  rw [Int.cast_neg, Int.cast_one] at htail
  have hpref_norm :
      ‖(beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole))‖ ≤ 3 := by
    rw [hpref_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    push_cast at hb1 hb2; constructor <;> linarith
  rw [norm_mul]
  calc ‖(beta : ℂ) ^ (-(-1 + thetaPole)) - (beta : ℂ) ^ (-3 * (-1 + thetaPole))‖ *
        ‖tailShiftF 80 (-1 + thetaPole)‖
      ≤ 3 * (24000 * (19 / 25 : ℝ) ^ (80 - 20)) := by
        gcongr
    _ ≤ ((1 / 10 : ℚ) : ℝ) := by push_cast; norm_num

private lemma funcEqRhsF_s1_ne_zero : funcEqRhsF 80 (-1 + thetaPole) ≠ 0 := by
  have hpos : (0 : ℝ) < (rhsS1FullBall.im : ℝ) - (rhsS1FullBall.rad : ℝ) := by
    exact_mod_cast rhsS1FullBall_im_sub_rad_pos
  have hmem : ‖funcEqRhsF 80 (-1 + thetaPole) - rhsS1FullBall.center‖ ≤ (rhsS1FullBall.rad : ℝ) :=
    funcEqRhsF_s1_ball
  intro h0
  rw [h0, zero_sub, norm_neg] at hmem
  have him : |(rhsS1FullBall.center).im| ≤ ‖rhsS1FullBall.center‖ :=
    Complex.abs_im_le_norm _
  have hcim : (rhsS1FullBall.center).im = (rhsS1FullBall.im : ℝ) := by
    rw [CBall.center_def]
    simp
  rw [hcim] at him
  linarith [abs_le.mp him]

private lemma not_analyticAt_meroF_s1 : ¬ AnalyticAt ℂ meroF (-1 + thetaPole) := by
  intro hA1
  have hAs2 : AnalyticAt ℂ meroF (-1 + thetaPole + ((0 : ℕ) + 1 : ℕ)) := by
    have heq : -1 + thetaPole + ((0 : ℕ) + 1 : ℕ) = thetaPole := by push_cast; ring
    rw [heq]; exact analyticAt_meroF_thetaPole
  have hre_neg80 : (-80 : ℝ) < (-1 + thetaPole).re := by
    simp only [thetaPole_def, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  have hfe := denomF_mul_meroF_eq_of_analyticAt 80 (z := -1 + thetaPole)
    hre_neg80 hA1 (fun m _ ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact hAs2
      · refine analyticOnNhd_meroF_pos_re _ ⟨?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, thetaPole_def, Complex.add_re, Complex.neg_re,
            Complex.one_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          push_cast
          linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hmpos]
        · intro h
          have him := congrArg Complex.im h
          simp only [thetaPole_def, Complex.add_im, Complex.neg_im, Complex.one_im,
            Complex.natCast_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, neg_zero, zero_add] at him
          exact div_ne_zero Real.pi_ne_zero log_beta_ne_zero him)
  rw [denomF_s1, zero_mul] at hfe
  exact funcEqRhsF_s1_ne_zero hfe.symm

/-- `meroF` fails to be analytic at `shiftedPolePoint = -2 + (π / log β) * i`, demonstrating a
singularity at a negative-integer shift of a root of `1 - 2 β^{-s} + β^{-3s} = 0` where `denomF`
itself is nonzero. -/
theorem not_analyticAt_meroF_shiftedPolePoint : ¬ AnalyticAt ℂ meroF shiftedPolePoint := by
  intro hA0
  have hnf := meromorphicNFOn_meroF
  have hre_neg3 : (-3 : ℝ) < shiftedPolePoint.re := by
    simp only [shiftedPolePoint_def, thetaPole_def, Complex.add_re, Complex.neg_re,
      Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    norm_num
  have hev := denomF_mul_meroF_funcEq_nhdsNE 3 (z := shiftedPolePoint) hre_neg3
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  let C : ℂ → ℂ := fun w ↦
    ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) * (((beta / √5 : ℝ) : ℂ) * (-w))
  let R : ℂ → ℂ := fun w ↦
    ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
      (((beta / √5 : ℝ) : ℂ) ^ 2 * Ring.choose (-w) 2 * meroF (w + 2) +
       ((beta / √5 : ℝ) : ℂ) ^ 3 * Ring.choose (-w) 3 * meroF (w + 3) +
       tailShiftF 3 w) +
    (1 - (beta : ℂ) ^ (-2 * w)) * (delta 1 : ℂ) ^ (-w)
  have hc_ne : C shiftedPolePoint ≠ 0 := by
    dsimp [C]
    have h3 : (beta : ℂ) ^ (-3 * shiftedPolePoint) = (-((beta : ℂ) ^ 2)) ^ 3 := by
      have hpow : (beta : ℂ) ^ (-3 * shiftedPolePoint) =
          ((beta : ℂ) ^ (-shiftedPolePoint)) ^ 3 := by
        rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
      rw [hpow, beta_cpow_neg_s0]
    have hp1 : (beta : ℂ) ^ (-shiftedPolePoint) - (beta : ℂ) ^ (-3 * shiftedPolePoint) =
        7 * (beta : ℂ) + 4 := by
      rw [beta_cpow_neg_s0, h3]
      linear_combination ((beta : ℂ) ^ 4 + (beta : ℂ) ^ 3 + 2 * (beta : ℂ) ^ 2 +
        3 * (beta : ℂ) + 4) * hbsq
    rw [hp1]
    refine mul_ne_zero (fun h0 ↦ ?_) (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr beta_div_sqrt_five_pos.ne') (fun h0 ↦ ?_))
    · have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith [beta_pos]
    · have him := congrArg Complex.im h0
      simp only [shiftedPolePoint_def, thetaPole_def, Complex.neg_im, Complex.add_im,
        Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, neg_zero, zero_add, add_zero,
        Complex.zero_im] at him
      exact neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero log_beta_ne_zero) him
  have hd1 : Differentiable ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl hb0)
  have hd2 : Differentiable ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-2 * w)) :=
    (differentiable_id.const_mul (-2)).const_cpow (.inl hb0)
  have hd3 : Differentiable ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-3 * w)) :=
    (differentiable_id.const_mul (-3)).const_cpow (.inl hb0)
  have hdd1 : Differentiable ℂ (fun w : ℂ ↦ (delta 1 : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'))
  have ha_b1 : AnalyticAt ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-w)) shiftedPolePoint :=
    DifferentiableOn.analyticOnNhd hd1.differentiableOn isOpen_univ _ (mem_univ _)
  have ha_b2 : AnalyticAt ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-2 * w)) shiftedPolePoint :=
    DifferentiableOn.analyticOnNhd hd2.differentiableOn isOpen_univ _ (mem_univ _)
  have ha_b3 : AnalyticAt ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-3 * w)) shiftedPolePoint :=
    DifferentiableOn.analyticOnNhd hd3.differentiableOn isOpen_univ _ (mem_univ _)
  have ha_d1 : AnalyticAt ℂ (fun w : ℂ ↦ (delta 1 : ℂ) ^ (-w)) shiftedPolePoint :=
    DifferentiableOn.analyticOnNhd hdd1.differentiableOn isOpen_univ _ (mem_univ _)
  have hc_an : AnalyticAt ℂ C shiftedPolePoint :=
    (ha_b1.sub ha_b3).mul (analyticAt_const.mul analyticAt_id.neg)
  have hm2_an : AnalyticAt ℂ (fun w : ℂ ↦ meroF (w + 2)) shiftedPolePoint := by
    have hs2 : shiftedPolePoint + 2 = thetaPole := by rw [shiftedPolePoint_def]; ring
    exact analyticAt_meroF_thetaPole.comp_of_eq (analyticAt_id.add analyticAt_const) hs2
  have hm3_an : AnalyticAt ℂ (fun w : ℂ ↦ meroF (w + 3)) shiftedPolePoint := by
    have hs3 : shiftedPolePoint + 3 = 1 + thetaPole := by rw [shiftedPolePoint_def]; ring
    exact analyticAt_meroF_one_add_thetaPole.comp_of_eq (analyticAt_id.add analyticAt_const) hs3
  have hr_an : AnalyticAt ℂ R shiftedPolePoint := by
    have ht2 := ((analyticAt_const (v := ((beta / √5 : ℝ) : ℂ) ^ 2)).mul
      (analyticOnNhd_choose_neg 2 shiftedPolePoint (mem_univ _))).mul hm2_an
    have ht3 := ((analyticAt_const (v := ((beta / √5 : ℝ) : ℂ) ^ 3)).mul
      (analyticOnNhd_choose_neg 3 shiftedPolePoint (mem_univ _))).mul hm3_an
    exact AnalyticAt.add
      (AnalyticAt.mul (AnalyticAt.sub ha_b1 ha_b3)
        (AnalyticAt.add (AnalyticAt.add ht2 ht3)
          (analyticOnNhd_tailShiftF 3 shiftedPolePoint hre_neg3)))
      (AnalyticAt.mul (AnalyticAt.sub analyticAt_const ha_b2) ha_d1)
  have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ (denomF w * meroF w - R w) / C w) shiftedPolePoint :=
    (((analyticOnNhd_denomF shiftedPolePoint (mem_univ shiftedPolePoint)).mul hA0).sub hr_an).div
      hc_an hc_ne
  have hev_s1 : (fun w : ℂ ↦ meroF (w + 1)) =ᶠ[𝓝[≠] shiftedPolePoint]
      fun w : ℂ ↦ (denomF w * meroF w - R w) / C w := by
    have hc_nhds : ∀ᶠ w in 𝓝[≠] shiftedPolePoint, C w ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds (hc_an.continuousAt.eventually_ne hc_ne)
    filter_upwards [hev, hc_nhds] with w hw hcw
    have hrhs : funcEqRhsF 3 w = C w * meroF (w + 1) + R w := by
      simp only [funcEqRhsF_apply, C, R]
      have hsum3 : (∑ m ∈ Finset.range 3, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) =
          ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) +
          ((beta / √5 : ℝ) : ℂ) ^ 2 * Ring.choose (-w) 2 * meroF (w + 2) +
          ((beta / √5 : ℝ) : ℂ) ^ 3 * Ring.choose (-w) 3 * meroF (w + 3) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [zero_add, pow_one, Ring.choose_one_right, Nat.cast_one]
        push_cast; ring
      rw [hsum3]; ring
    rw [hrhs] at hw
    field_simp [hcw]
    linear_combination -hw
  have hord_s1 : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ meroF (w + 1)) shiftedPolePoint := by
    rw [meromorphicOrderAt_congr hev_s1]
    exact hg_an.meromorphicOrderAt_nonneg
  have hshift_eq : shiftedPolePoint + (1 : ℂ) = -1 + thetaPole := by
    rw [shiftedPolePoint_def]; ring
  change 0 ≤ meromorphicOrderAt (meroF ∘ fun x ↦ x + 1) shiftedPolePoint at hord_s1
  rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (c := (1 : ℂ)) (f := meroF),
    hshift_eq] at hord_s1
  exact not_analyticAt_meroF_s1
    ((hnf (mem_univ _)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord_s1)

/-- `meroF` has strictly negative meromorphic order (a pole) at
`shiftedPolePoint = -2 + (π / log β) * i`. -/
theorem meromorphicOrderAt_meroF_shiftedPolePoint_lt_zero :
    meromorphicOrderAt meroF shiftedPolePoint < 0 :=
  lt_of_not_ge fun h ↦ not_analyticAt_meroF_shiftedPolePoint
    ((meromorphicNFOn_meroF (mem_univ _)).meromorphicOrderAt_nonneg_iff_analyticAt.mp h)

end Papers.arxiv_2106_05672

end
