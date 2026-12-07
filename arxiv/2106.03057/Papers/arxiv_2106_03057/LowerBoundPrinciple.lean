module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Sharp lower bounds for moments
   of $\zeta'(\rho)$", arXiv:2106.03057, https://arxiv.org/abs/2106.03057. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03057.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Lower Bound Principle for Block Dirichlet Polynomials and Moments of $\zeta'(\rho)$

This module formalizes the Section 3.1 lower-bound principle from Peng Gao's paper
*Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`,
Section 3.1), under standard Lean axioms (plus any upstream imports from `Defs`).

## Main declarations

* `lem_N_bounds_small`, `lem_N_bounds_large`: pointwise block-polynomial upper bounds comparing
  mixed moments of `blockPoly k j T s α` to `‖blockPoly k j T s k‖ ^ 2` plus `auxPolyQ` error
  terms in the regimes `0 < k ≤ 1 / 2` and `1 / 2 < k`.
* `lem_heap_soundararajan_small`, `lem_heap_soundararajan_large`: uniform Heap–Soundararajan
  lower-bound principle estimates over `zetaZerosIoc T` for `0 < k ≤ 1 / 2` and `1 / 2 < k`,
  with constants depending only on `k`.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped BigOperators
open RiemannZeta.DerivativeMoments RiemannZeta.PairCorrelation

/-! ## Section 1: Small-Argument Truncated Exponential Relative Error Bounds -/

private lemma real_exp_fortyone_div_twenty_lt_twenty : Real.exp (41 / 20 : ℝ) < 20 := by
  have h1 : Real.exp (41 / 20 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 < (20 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
    rw [show (5 : ℝ) = 5 • (1 : ℝ) by norm_num, Real.exp_nsmul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
      (by decide : 5 ≠ 0)).trans (by norm_num)
  exact h1.trans_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)

private lemma norm_exp_neg_mul_truncExp_sub_one_le {u : ℝ} (hu : 0 < u) {z : ℂ}
    (hz : ‖z‖ ≤ (⌈u⌉₊ : ℝ) / 20) :
    ‖Complex.exp (-z) * truncExp u z - 1‖ ≤ (1 / 3 : ℝ) * Real.exp (-u) := by
  set K : ℕ := ⌈u⌉₊
  have hK1 : 1 ≤ K := Nat.ceil_pos.mpr hu
  have hu_le : u ≤ (K : ℝ) := Nat.le_ceil u
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hdiv : ‖z‖ / (((K + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    have hK2 : (K : ℝ) ≤ ((K + 1).succ : ℕ) := by exact_mod_cast (by omega : K ≤ (K + 1).succ)
    have h1 := div_le_div₀ (by positivity) hz hK_pos hK2
    rw [div_div, mul_comm (20 : ℝ) (K : ℝ), ← div_div, div_self hK_pos.ne'] at h1
    linarith
  have hbd := Complex.exp_bound' hdiv
  rw [norm_sub_rev, show ∑ m ∈ Finset.range (K + 1), z ^ m / (m.factorial : ℂ) =
    truncExp u z from (truncExp_def u z).symm] at hbd
  have hz_le : ‖z‖ ≤ ((K + 1 : ℕ) : ℝ) / 20 :=
    hz.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ K) (by norm_num))
  have hpow_fac : ((K + 1 : ℕ) : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤
      (Real.exp 1) ^ (K + 1) := by
    have h1 := Real.pow_div_factorial_le_exp (x := ((K + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) (K + 1)
    exact h1.trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  have herr_le : ‖truncExp u z - Complex.exp z‖ ≤ 2 * (Real.exp 1 / 20) ^ (K + 1) := by
    calc ‖truncExp u z - Complex.exp z‖
        ≤ ‖z‖ ^ (K + 1) / ((K + 1).factorial : ℝ) * 2 := hbd
      _ ≤ ((((K + 1 : ℕ) : ℝ) / 20) ^ (K + 1)) / ((K + 1).factorial : ℝ) * 2 := by gcongr
      _ = 2 * (((K + 1 : ℕ) : ℝ) ^ (K + 1) / ((K + 1).factorial : ℝ)) *
            (1 / 20 : ℝ) ^ (K + 1) := by rw [div_pow, one_div, inv_pow]; ring
      _ ≤ 2 * (Real.exp 1) ^ (K + 1) * (1 / 20 : ℝ) ^ (K + 1) := by gcongr
      _ = 2 * (Real.exp 1 / 20) ^ (K + 1) := by rw [mul_assoc, ← mul_pow, mul_one_div]
  have hexp_neg : ‖Complex.exp (-z)‖ ≤ (Real.exp (1 / 20 : ℝ)) ^ K := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr
      (((Complex.re_le_norm (-z)).trans_eq (norm_neg z)).trans (hz.trans_eq (by ring)))
  have hid : Complex.exp (-z) * truncExp u z - 1 =
      Complex.exp (-z) * (truncExp u z - Complex.exp z) := by
    rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hbase_le : Real.exp (21 / 20 : ℝ) / 20 ≤ Real.exp (-1) := by
    have h41 : Real.exp (21 / 20 : ℝ) * Real.exp 1 < 20 := by
      rw [← Real.exp_add, show (21 / 20 : ℝ) + 1 = 41 / 20 by norm_num]
      exact real_exp_fortyone_div_twenty_lt_twenty
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have hc_le : Real.exp 1 / 10 ≤ 1 / 3 := by linarith [Real.exp_one_lt_d9]
  calc ‖Complex.exp (-z) * truncExp u z - 1‖
      = ‖Complex.exp (-z)‖ * ‖truncExp u z - Complex.exp z‖ := by rw [hid, norm_mul]
    _ ≤ (Real.exp (1 / 20 : ℝ)) ^ K * (2 * (Real.exp 1 / 20) ^ (K + 1)) :=
          mul_le_mul hexp_neg herr_le (norm_nonneg _) (by positivity)
    _ = (Real.exp 1 / 10) * (Real.exp (21 / 20 : ℝ) / 20) ^ K := by
          rw [pow_succ, div_pow, div_pow,
            show (Real.exp (21 / 20 : ℝ)) ^ K =
                (Real.exp (1 / 20 : ℝ)) ^ K * (Real.exp 1) ^ K by
              rw [← mul_pow, ← Real.exp_add, show (1 / 20 : ℝ) + 1 = 21 / 20 by norm_num]]
          ring
    _ ≤ (1 / 3 : ℝ) * (Real.exp (-1)) ^ K :=
          mul_le_mul hc_le (pow_le_pow_left₀ (by positivity) hbase_le K) (by positivity)
            (by norm_num)
    _ = (1 / 3 : ℝ) * Real.exp (-(K : ℝ)) := by rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (1 / 3 : ℝ) * Real.exp (-u) := by gcongr

private lemma norm_truncExp_bounds_of_le {u : ℝ} (hu : 0 < u) {z : ℂ}
    (hz : ‖z‖ ≤ (⌈u⌉₊ : ℝ) / 20) :
    Real.exp z.re * (1 - (1 / 3 : ℝ) * Real.exp (-u)) ≤ ‖truncExp u z‖ ∧
      ‖truncExp u z‖ ≤ Real.exp z.re * (1 + (1 / 3 : ℝ) * Real.exp (-u)) := by
  have habs : |‖Complex.exp (-z) * truncExp u z‖ - 1| ≤ (1 / 3 : ℝ) * Real.exp (-u) := by
    have h1 := abs_norm_sub_norm_le (Complex.exp (-z) * truncExp u z) (1 : ℂ)
    rw [norm_one] at h1
    exact h1.trans (norm_exp_neg_mul_truncExp_sub_one_le hu hz)
  have hbd := abs_le.mp habs
  simp only [norm_mul, Complex.norm_exp, Complex.neg_re] at hbd
  rw [Real.exp_neg z.re] at hbd
  have hexp_pos : 0 < Real.exp z.re := Real.exp_pos z.re
  have hlo := mul_le_mul_of_nonneg_left (by linarith [hbd.1] :
    1 - (1 / 3 : ℝ) * Real.exp (-u) ≤ (Real.exp z.re)⁻¹ * ‖truncExp u z‖) hexp_pos.le
  have hhi := mul_le_mul_of_nonneg_left (by linarith [hbd.2] :
    (Real.exp z.re)⁻¹ * ‖truncExp u z‖ ≤ 1 + (1 / 3 : ℝ) * Real.exp (-u)) hexp_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma abs_le_add_one_of_eq_or_sub_one {k α : ℝ} (hk : 0 < k)
    (hα : α = k ∨ α = k - 1) : |α| ≤ k + 1 := by
  rcases hα with rfl | rfl
  · rw [abs_of_pos hk]; linarith
  · rw [abs_le]; constructor <;> linarith

private lemma blockPoly_small_bounds {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : Real.exp 1 < T) (s : ℂ)
    (hP : ‖blockPrimePoly j T s‖ ≤ (blockDeg k j T : ℝ) / (20 * (k + 1)))
    {α : ℝ} (hα : α = k ∨ α = k - 1) :
    let u := Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))
    Real.exp (α * (blockPrimePoly j T s).re) * (1 - (1 / 3 : ℝ) * Real.exp (-u)) ≤
        ‖blockPoly k j T s α‖ ∧
      ‖blockPoly k j T s α‖ ≤
        Real.exp (α * (blockPrimePoly j T s).re) * (1 + (1 / 3 : ℝ) * Real.exp (-u)) := by
  intro u
  have hu_pos : 0 < u := mul_pos (mul_pos (Real.exp_pos 2) hk)
    (Real.rpow_pos_of_pos (kirilaAlpha_pos hj hT) _)
  have hz_le : ‖(α : ℂ) * blockPrimePoly j T s‖ ≤ (⌈u⌉₊ : ℝ) / 20 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |α| * ‖blockPrimePoly j T s‖
        ≤ (k + 1) * ((blockDeg k j T : ℝ) / (20 * (k + 1))) :=
            mul_le_mul (abs_le_add_one_of_eq_or_sub_one hk hα) hP (norm_nonneg _) (by linarith)
      _ = (⌈u⌉₊ : ℝ) / 20 := by
            rw [← blockDeg_def k j T]; field_simp [(by linarith : k + 1 ≠ 0)]
  rw [blockPoly_def]
  simpa only [show ((α : ℂ) * blockPrimePoly j T s).re = α * (blockPrimePoly j T s).re by simp]
    using norm_truncExp_bounds_of_le hu_pos hz_le

private lemma exp_two_mul_le_blockPoly_sq_mul {k : ℝ} (hk0 : 0 < k) {j : ℕ} (hj : 1 ≤ j)
    {T : ℝ} (hT : Real.exp 1 < T) (s : ℂ)
    (hP : ‖blockPrimePoly j T s‖ ≤ (blockDeg k j T : ℝ) / (20 * (k + 1))) :
    let u := Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))
    Real.exp (2 * k * (blockPrimePoly j T s).re) ≤
      ‖blockPoly k j T s k‖ ^ 2 * (1 - Real.exp (-u)) ^ (-2 : ℝ) := by
  intro u
  have hu_pos : 0 < u := mul_pos (mul_pos (Real.exp_pos 2) hk0)
    (Real.rpow_pos_of_pos (kirilaAlpha_pos hj hT) _)
  have h1sub_pos : 0 < 1 - Real.exp (-u) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]
  have hNk := blockPoly_small_bounds hk0 hj hT s hP (Or.inl rfl)
  have hNk_lo : Real.exp (k * (blockPrimePoly j T s).re) * (1 - Real.exp (-u)) ≤
      ‖blockPoly k j T s k‖ :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-u)]) (Real.exp_nonneg _)).trans hNk.1
  have hsq : Real.exp (2 * k * (blockPrimePoly j T s).re) * (1 - Real.exp (-u)) ^ 2 ≤
      ‖blockPoly k j T s k‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) h1sub_pos.le) hNk_lo 2
    rwa [mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (k * (blockPrimePoly j T s).re) = 2 * k * (blockPrimePoly j T s).re by
        ring] at h1
  have hmul_inv := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg h1sub_pos.le (-2 : ℝ))
  have hcancel : (1 - Real.exp (-u)) ^ 2 * (1 - Real.exp (-u)) ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast (1 - Real.exp (-u)) 2, ← Real.rpow_add h1sub_pos]; norm_num
  rwa [mul_assoc, hcancel, mul_one] at hmul_inv

/-! ## Section 2: Large-Argument `blockPoly` and `auxPolyQ` Bounds -/

private lemma norm_blockPoly_le_norm_auxPolyQ {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j)
    {T : ℝ} (hT : Real.exp 1 < T) (s : ℂ)
    (hP : (blockDeg k j T : ℝ) / (20 * (k + 1)) < ‖blockPrimePoly j T s‖)
    {α : ℝ} (hα : α = k ∨ α = k - 1) :
    ‖blockPoly k j T s α‖ ≤ ‖auxPolyQ k j T s‖ ∧ 1 ≤ ‖auxPolyQ k j T s‖ := by
  set P : ℂ := blockPrimePoly j T s
  set K : ℕ := blockDeg k j T
  set X : ℝ := (k + 1) * ‖P‖
  have hK1 : 1 ≤ K := one_le_blockDeg hk hj hT
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hK_lt_X : (K : ℝ) / 20 < X := by
    have hk1_pos : 0 < k + 1 := by linarith
    calc (K : ℝ) / 20 = (k + 1) * ((K : ℝ) / (20 * (k + 1))) := by field_simp [hk1_pos.ne']
      _ < (k + 1) * ‖P‖ := mul_lt_mul_of_pos_left hP hk1_pos
  have hX_pos : 0 < X := lt_trans (div_pos hK_pos (by norm_num)) hK_lt_X
  have hinv_X : 1 / X ≤ 20 / (K : ℝ) := by
    rw [one_div, inv_le_iff_one_le_mul₀ hX_pos]
    calc (1 : ℝ) = (20 / (K : ℝ)) * ((K : ℝ) / 20) := by field_simp [hK_pos.ne']
      _ ≤ (20 / (K : ℝ)) * X := mul_le_mul_of_nonneg_left hK_lt_X.le (by positivity)
  have hz_le : ‖(α : ℂ) * P‖ ≤ X := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le_add_one_of_eq_or_sub_one hk hα) (norm_nonneg _)
  have hsum_le :
      ‖blockPoly k j T s α‖ ≤ ∑ r ∈ Finset.range (K + 1), X ^ r / (r.factorial : ℝ) := by
    rw [blockPoly_def, truncExp_def, ← blockDeg_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz_le r) (Nat.cast_nonneg _)
  have hfactor : ∑ r ∈ Finset.range (K + 1), X ^ r / (r.factorial : ℝ) ≤
      (X * (20 / (K : ℝ)) * Real.exp (1 / 20 : ℝ)) ^ K := by
    have hterm : ∀ r ∈ Finset.range (K + 1), X ^ r / (r.factorial : ℝ) ≤
        X ^ K * (20 / (K : ℝ)) ^ K * (((K : ℝ) / 20) ^ r / (r.factorial : ℝ)) := fun r hr ↦ by
      have hrK : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hX_eq : X ^ r = X ^ K * (1 / X) ^ (K - r) := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hX_pos.ne'),
          ← pow_add, Nat.add_sub_cancel' hrK]
      have h20_eq : (20 / (K : ℝ)) ^ (K - r) = (20 / (K : ℝ)) ^ K * ((K : ℝ) / 20) ^ r := by
        have hne : (20 / (K : ℝ)) ≠ 0 := div_ne_zero (by norm_num) hK_pos.ne'
        rw [show (K : ℝ) / 20 = (20 / (K : ℝ))⁻¹ from (inv_div 20 (K : ℝ)).symm, inv_pow,
          ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hne), ← pow_add, Nat.sub_add_cancel hrK]
      calc X ^ r / (r.factorial : ℝ)
          = X ^ K * ((1 / X) ^ (K - r) / (r.factorial : ℝ)) := by rw [hX_eq]; ring
        _ ≤ X ^ K * ((20 / (K : ℝ)) ^ (K - r) / (r.factorial : ℝ)) := by gcongr
        _ = X ^ K * (20 / (K : ℝ)) ^ K * (((K : ℝ) / 20) ^ r / (r.factorial : ℝ)) := by
              rw [h20_eq]; ring
    have hexp_sum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (K : ℝ) / 20) (K + 1)
    calc ∑ r ∈ Finset.range (K + 1), X ^ r / (r.factorial : ℝ)
        ≤ ∑ r ∈ Finset.range (K + 1),
            X ^ K * (20 / (K : ℝ)) ^ K * (((K : ℝ) / 20) ^ r / (r.factorial : ℝ)) :=
              Finset.sum_le_sum hterm
      _ = X ^ K * (20 / (K : ℝ)) ^ K *
            ∑ r ∈ Finset.range (K + 1), ((K : ℝ) / 20) ^ r / (r.factorial : ℝ) := by
              rw [← Finset.mul_sum]
      _ ≤ X ^ K * (20 / (K : ℝ)) ^ K * Real.exp ((K : ℝ) / 20) := by gcongr
      _ = (X * (20 / (K : ℝ)) * Real.exp (1 / 20 : ℝ)) ^ K := by
            rw [mul_pow (X * (20 / (K : ℝ))) _, mul_pow X (20 / (K : ℝ)),
              ← Real.exp_nat_mul, show (K : ℝ) * (1 / 20 : ℝ) = (K : ℝ) / 20 by ring]
  have hQ_norm :
      ‖auxPolyQ k j T s‖ = (64 * max (2 : ℝ) (k + 3 / 2) * ‖P‖ / (K : ℝ)) ^ K := by
    rw [auxPolyQ_def, norm_pow, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (by positivity)]
  have hexp_small : 20 * Real.exp (1 / 20 : ℝ) ≤ 64 := by
    linarith [Real.exp_le_exp.mpr (by norm_num : (1 / 20 : ℝ) ≤ 1), Real.exp_one_lt_three]
  have hk_max : k + 1 ≤ max (2 : ℝ) (k + 3 / 2) :=
    (by linarith : k + 1 ≤ k + 3 / 2).trans (le_max_right _ _)
  have hbase_le :
      X * (20 / (K : ℝ)) * Real.exp (1 / 20 : ℝ) ≤
        64 * max (2 : ℝ) (k + 3 / 2) * ‖P‖ / (K : ℝ) := by
    calc X * (20 / (K : ℝ)) * Real.exp (1 / 20 : ℝ)
        = (20 * Real.exp (1 / 20 : ℝ)) * (k + 1) * ‖P‖ / (K : ℝ) := by dsimp only [X]; ring
      _ ≤ 64 * max (2 : ℝ) (k + 3 / 2) * ‖P‖ / (K : ℝ) := by gcongr
  have h1_le_base : 1 ≤ 64 * max (2 : ℝ) (k + 3 / 2) * ‖P‖ / (K : ℝ) := by
    calc (1 : ℝ) ≤ 64 / 20 := by norm_num
      _ = 64 * (k + 1) * ((K : ℝ) / (20 * (k + 1))) / (K : ℝ) := by
            field_simp [(by linarith : k + 1 ≠ 0), hK_pos.ne']
      _ ≤ 64 * max (2 : ℝ) (k + 3 / 2) * ‖P‖ / (K : ℝ) := by gcongr
  refine ⟨hsum_le.trans (hfactor.trans ?_), ?_⟩
  · rw [hQ_norm]; exact pow_le_pow_left₀ (by positivity) hbase_le K
  · rw [hQ_norm]; exact one_le_pow₀ h1_le_base

/-! ## Section 3: Lemma 3.2 (Pointwise Block-Polynomial Bounds) -/

private lemma auxPolyQ_rpow_le_rhs {k : ℝ} (hk0 : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : Real.exp 1 < T) (s : ℂ) {x r A : ℝ} (hQ1 : 1 ≤ ‖auxPolyQ k j T s‖)
    (hx : x ≤ ‖auxPolyQ k j T s‖ ^ r) (hr : r ≤ ((2 * auxExpR k : ℕ) : ℝ)) :
    x ≤ ‖blockPoly k j T s k‖ ^ 2 *
        (1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ A *
        (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ) +
      ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) := by
  have hu_pos : 0 < Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)) :=
    mul_pos (mul_pos (Real.exp_pos 2) hk0) (Real.rpow_pos_of_pos (kirilaAlpha_pos hj hT) _)
  have h1sub_nn : 0 ≤ 1 - Real.exp (- (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hle : x ≤ ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) :=
    hx.trans ((Real.rpow_le_rpow_of_exponent_le hQ1 hr).trans_eq (Real.rpow_natCast _ _))
  exact hle.trans (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    (Real.rpow_nonneg h1sub_nn _)))

/-- Pointwise mixed-exponent bound on `blockPoly` for `0 < k ≤ 1 / 2`. -/
theorem lem_N_bounds_small {M j : ℕ} {k T : ℝ} (s : ℂ) (hk0 : 0 < k) (hk1 : k ≤ 1 / 2)
    (hT : Real.exp 1 < T) (hj : 1 ≤ j) (hjJ : j ≤ kirilaJ M T) :
    ‖blockPoly k j T s k‖ ^ (2 / k) * ‖blockPoly k j T s (k - 1)‖ ^ 2 ≤
      ‖blockPoly k j T s k‖ ^ 2 *
        (1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^
          (2 / k + 2) *
        (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ) +
      ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) := by
  have _ := hjJ
  set u : ℝ := Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))
  rcases le_or_gt ‖blockPrimePoly j T s‖ ((blockDeg k j T : ℝ) / (20 * (k + 1))) with
    hsmall | hlarge
  · have hNk := blockPoly_small_bounds hk0 hj hT s hsmall (Or.inl rfl)
    have hNk1 := blockPoly_small_bounds hk0 hj hT s hsmall (Or.inr rfl)
    have h1add_pos : 0 < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    have h13 : 1 + (1 / 3 : ℝ) * Real.exp (-u) ≤ 1 + Real.exp (-u) := by
      linarith [Real.exp_pos (-u)]
    have hNk_up : ‖blockPoly k j T s k‖ ≤
        Real.exp (k * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) :=
      hNk.2.trans (mul_le_mul_of_nonneg_left h13 (Real.exp_nonneg _))
    have hNk1_up : ‖blockPoly k j T s (k - 1)‖ ≤
        Real.exp ((k - 1) * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) :=
      hNk1.2.trans (mul_le_mul_of_nonneg_left h13 (Real.exp_nonneg _))
    have hpow1 : ‖blockPoly k j T s k‖ ^ (2 / k) ≤
        Real.exp (2 * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ (2 / k) :=
      (Real.rpow_le_rpow (norm_nonneg _) hNk_up (by positivity)).trans_eq (by
        rw [Real.mul_rpow (Real.exp_nonneg _) h1add_pos.le, ← Real.exp_mul]
        congr 2; field_simp [hk0.ne'])
    have hpow2 : ‖blockPoly k j T s (k - 1)‖ ^ 2 ≤
        Real.exp (2 * (k - 1) * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hNk1_up 2).trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring)
    have hexp_mul : Real.exp (2 * (blockPrimePoly j T s).re) *
        Real.exp (2 * (k - 1) * (blockPrimePoly j T s).re) =
        Real.exp (2 * k * (blockPrimePoly j T s).re) := by rw [← Real.exp_add]; congr 1; ring
    have hrpow_mul : (1 + Real.exp (-u)) ^ (2 / k) * (1 + Real.exp (-u)) ^ 2 =
        (1 + Real.exp (-u)) ^ (2 / k + 2) := by
      rw [← Real.rpow_natCast (1 + Real.exp (-u)) 2, ← Real.rpow_add h1add_pos]; norm_num
    have hexp_lo := exp_two_mul_le_blockPoly_sq_mul hk0 hj hT s hsmall
    calc ‖blockPoly k j T s k‖ ^ (2 / k) * ‖blockPoly k j T s (k - 1)‖ ^ 2
        ≤ (Real.exp (2 * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ (2 / k)) *
            (Real.exp (2 * (k - 1) * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ 2) :=
              mul_le_mul hpow1 hpow2 (sq_nonneg _) (by positivity)
      _ = Real.exp (2 * k * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ (2 / k + 2) := by
            rw [mul_mul_mul_comm, hexp_mul, hrpow_mul]
      _ ≤ (‖blockPoly k j T s k‖ ^ 2 * (1 - Real.exp (-u)) ^ (-2 : ℝ)) *
            (1 + Real.exp (-u)) ^ (2 / k + 2) :=
              mul_le_mul_of_nonneg_right hexp_lo (Real.rpow_nonneg h1add_pos.le _)
      _ ≤ ‖blockPoly k j T s k‖ ^ 2 * (1 + Real.exp (-u)) ^ (2 / k + 2) *
            (1 - Real.exp (-u)) ^ (-2 : ℝ) + ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) := by
              rw [mul_right_comm]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  · obtain ⟨hQk, hQ1⟩ := norm_blockPoly_le_norm_auxPolyQ hk0 hj hT s hlarge (Or.inl rfl)
    obtain ⟨hQk1, _⟩ := norm_blockPoly_le_norm_auxPolyQ hk0 hj hT s hlarge (Or.inr rfl)
    have hexp_le : 2 / k + 2 ≤ ((2 * auxExpR k : ℕ) : ℝ) := by
      rw [auxExpR_of_le_half hk1, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.le_ceil (1 / k), show 2 / k = 2 * (1 / k) by ring]
    have hprod_le : ‖blockPoly k j T s k‖ ^ (2 / k) * ‖blockPoly k j T s (k - 1)‖ ^ 2 ≤
        ‖auxPolyQ k j T s‖ ^ (2 / k + 2) := by
      calc ‖blockPoly k j T s k‖ ^ (2 / k) * ‖blockPoly k j T s (k - 1)‖ ^ 2
          ≤ ‖auxPolyQ k j T s‖ ^ (2 / k) * ‖auxPolyQ k j T s‖ ^ 2 :=
              mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hQk (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) hQk1 2) (sq_nonneg _) (by positivity)
        _ = ‖auxPolyQ k j T s‖ ^ (2 / k + 2) := by
              rw [← Real.rpow_natCast ‖auxPolyQ k j T s‖ 2,
                ← Real.rpow_add (by linarith : 0 < ‖auxPolyQ k j T s‖)]; norm_num
    exact auxPolyQ_rpow_le_rhs hk0 hj hT s hQ1 hprod_le hexp_le

/-- Pointwise mixed-exponent bound on `blockPoly` for `1 / 2 < k`. -/
theorem lem_N_bounds_large {M j : ℕ} {k T : ℝ} (s : ℂ) (hk : 1 / 2 < k)
    (hT : Real.exp 1 < T) (hj : 1 ≤ j) (hjJ : j ≤ kirilaJ M T) :
    ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ^ (2 * k / (2 * k - 1)) ≤
      ‖blockPoly k j T s k‖ ^ 2 *
        (1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^
          (2 * k / (2 * k - 1)) *
        (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ) +
      ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) := by
  have _ := hjJ
  have hk0 : 0 < k := by linarith
  have hk21 : 0 < 2 * k - 1 := by linarith
  set p : ℝ := 2 * k / (2 * k - 1)
  have hp_pos : 0 < p := div_pos (by linarith) hk21
  set u : ℝ := Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))
  rcases le_or_gt ‖blockPrimePoly j T s‖ ((blockDeg k j T : ℝ) / (20 * (k + 1))) with
    hsmall | hlarge
  · have hNk := blockPoly_small_bounds hk0 hj hT s hsmall (Or.inl rfl)
    have hNk1 := blockPoly_small_bounds hk0 hj hT s hsmall (Or.inr rfl)
    have he_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have he_lt1 : Real.exp (-u) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos (Real.exp_pos 2) hk0)
        (Real.rpow_pos_of_pos (kirilaAlpha_pos hj hT) _)))
    have h1add_pos : 0 < 1 + Real.exp (-u) := by linarith
    have hsq_add : (1 + (1 / 3 : ℝ) * Real.exp (-u)) ^ 2 ≤ 1 + Real.exp (-u) := by
      nlinarith [show (Real.exp (-u)) ^ 2 ≤ Real.exp (-u) by nlinarith]
    have hprod_up : ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ≤
        Real.exp ((2 * k - 1) * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) := by
      rw [norm_mul]
      calc ‖blockPoly k j T s (k - 1)‖ * ‖blockPoly k j T s k‖
          ≤ (Real.exp ((k - 1) * (blockPrimePoly j T s).re) *
              (1 + (1 / 3 : ℝ) * Real.exp (-u))) *
              (Real.exp (k * (blockPrimePoly j T s).re) * (1 + (1 / 3 : ℝ) * Real.exp (-u))) :=
                mul_le_mul hNk1.2 hNk.2 (norm_nonneg _) (by positivity)
        _ = (Real.exp ((k - 1) * (blockPrimePoly j T s).re) *
              Real.exp (k * (blockPrimePoly j T s).re)) *
              (1 + (1 / 3 : ℝ) * Real.exp (-u)) ^ 2 := by ring
        _ ≤ Real.exp ((2 * k - 1) * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) := by
              rw [← Real.exp_add, show (k - 1) * (blockPrimePoly j T s).re +
                k * (blockPrimePoly j T s).re = (2 * k - 1) * (blockPrimePoly j T s).re by ring]
              exact mul_le_mul_of_nonneg_left hsq_add (Real.exp_nonneg _)
    have hpow_up : ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ^ p ≤
        Real.exp (2 * k * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ p :=
      (Real.rpow_le_rpow (norm_nonneg _) hprod_up hp_pos.le).trans_eq (by
        rw [Real.mul_rpow (Real.exp_nonneg _) h1add_pos.le, ← Real.exp_mul]
        congr 2; dsimp only [p]; field_simp [hk21.ne'])
    have hexp_lo := exp_two_mul_le_blockPoly_sq_mul hk0 hj hT s hsmall
    calc ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ^ p
        ≤ Real.exp (2 * k * (blockPrimePoly j T s).re) * (1 + Real.exp (-u)) ^ p := hpow_up
      _ ≤ (‖blockPoly k j T s k‖ ^ 2 * (1 - Real.exp (-u)) ^ (-2 : ℝ)) *
            (1 + Real.exp (-u)) ^ p :=
              mul_le_mul_of_nonneg_right hexp_lo (Real.rpow_nonneg h1add_pos.le _)
      _ ≤ ‖blockPoly k j T s k‖ ^ 2 * (1 + Real.exp (-u)) ^ p * (1 - Real.exp (-u)) ^ (-2 : ℝ) +
            ‖auxPolyQ k j T s‖ ^ (2 * auxExpR k) := by
              rw [mul_right_comm]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  · obtain ⟨hQk, hQ1⟩ := norm_blockPoly_le_norm_auxPolyQ hk0 hj hT s hlarge (Or.inl rfl)
    obtain ⟨hQk1, _⟩ := norm_blockPoly_le_norm_auxPolyQ hk0 hj hT s hlarge (Or.inr rfl)
    have hnorm_le :
        ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ≤ ‖auxPolyQ k j T s‖ ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul hQk1 hQk (norm_nonneg _) (by positivity)
    have hexp_le : 2 * p ≤ ((2 * auxExpR k : ℕ) : ℝ) := by
      rw [auxExpR_of_half_lt hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have hceil : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
      dsimp only [p] at hceil ⊢; linarith
    have hprod_le : ‖blockPoly k j T s (k - 1) * blockPoly k j T s k‖ ^ p ≤
        ‖auxPolyQ k j T s‖ ^ (2 * p) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le).trans_eq (by
        rw [← Real.rpow_natCast ‖auxPolyQ k j T s‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num)
    exact auxPolyQ_rpow_le_rhs hk0 hj hT s hQ1 hprod_le hexp_le

/-! ## Section 4: Lemma 3.3 (Uniform Heap–Soundararajan Lower-Bound Principle) -/

private lemma exp_gt_e_of_exp_exp_10 {M : ℕ} {T : ℝ}
    (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) : Real.exp 1 < T := by
  have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ ((M : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hexp1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact (Real.exp_lt_exp.mpr hexp1).trans_le
    ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h10)).trans hT)

private lemma single_factor_one_le_and_le_exp {u A : ℝ} (hu : 0 < u) (hA : 0 ≤ A) :
    1 ≤ (1 + Real.exp (-u)) ^ A * (1 - Real.exp (-u)) ^ (-2 : ℝ) ∧
      (1 + Real.exp (-u)) ^ A * (1 - Real.exp (-u)) ^ (-2 : ℝ) ≤ Real.exp ((A + 2) / u) := by
  have h1sub_pos : 0 < 1 - Real.exp (-u) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -u < 0)]
  have hge1 : 1 ≤ (1 + Real.exp (-u)) ^ A * (1 - Real.exp (-u)) ^ (-2 : ℝ) := by
    refine one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith [Real.exp_pos (-u)]) hA) ?_
    rw [Real.rpow_neg h1sub_pos.le, ← Real.inv_rpow h1sub_pos.le]
    exact Real.one_le_rpow ((one_le_inv₀ h1sub_pos).mpr (by linarith [Real.exp_pos (-u)]))
      (by norm_num)
  have hu_le : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have he_inv : Real.exp (-u) ≤ 1 / u := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ hu (by linarith)
  have hadd_le : 1 + Real.exp (-u) ≤ Real.exp (1 / u) :=
    (by linarith : 1 + Real.exp (-u) ≤ 1 + 1 / u).trans
      (by simpa [add_comm] using Real.add_one_le_exp (1 / u))
  have hsub_inv_eq : (1 - Real.exp (-u))⁻¹ = 1 + 1 / (Real.exp u - 1) := by
    rw [Real.exp_neg]
    have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hsub_ne : Real.exp u - 1 ≠ 0 := by linarith
    field_simp [hexp_ne, hsub_ne]; ring
  have hsub_inv_le : (1 - Real.exp (-u))⁻¹ ≤ Real.exp (1 / u) := by
    rw [hsub_inv_eq]
    exact (by linarith [one_div_le_one_div_of_le hu hu_le] :
        1 + 1 / (Real.exp u - 1) ≤ 1 + 1 / u).trans
      (by simpa [add_comm] using Real.add_one_le_exp (1 / u))
  have hpowA : (1 + Real.exp (-u)) ^ A ≤ Real.exp (A / u) :=
    (Real.rpow_le_rpow (by linarith [Real.exp_pos (-u)]) hadd_le hA).trans_eq
      (by rw [← Real.exp_mul]; congr 1; ring)
  have hpow2 : (1 - Real.exp (-u)) ^ (-2 : ℝ) ≤ Real.exp (2 / u) := by
    rw [Real.rpow_neg h1sub_pos.le, Real.rpow_two, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr h1sub_pos.le) hsub_inv_le 2).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  refine ⟨hge1, (mul_le_mul hpowA hpow2 (Real.rpow_nonneg h1sub_pos.le _)
    (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)⟩

private lemma prod_block_factor_le_exp {M : ℕ} {k T A : ℝ} (hk : 0 < k) (hA : 0 ≤ A)
    (hM : 1 ≤ M) (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) :
    ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
        ((1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ A *
          (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ)) ≤
      Real.exp (4 * (A + 2) / (Real.exp 2 * k)) := by
  set J := kirilaJ M T
  have hJ2 : 2 ≤ J := two_le_kirilaJ hT
  have hT_gt_e : Real.exp 1 < T := exp_gt_e_of_exp_exp_10 hT
  have hq : (1 / 20 : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 2 :=
    le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((1 / 20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num)
  have hJ_le2 : kirilaAlpha J T ≤ 2 := by
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
    linarith [kirilaAlpha_le_twenty_mul hT (le_refl J)]
  have hterm_alpha : ∀ j ∈ Finset.Icc 1 J,
      kirilaAlpha j T ^ (3 / 4 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (J - j) := fun j hj ↦ by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
    have ha_eq : kirilaAlpha j T = kirilaAlpha J T * (1 / 20 : ℝ) ^ (J - j) := by
      rw [kirilaAlpha_of_pos hj1 T, kirilaAlpha_of_pos (by omega : 1 ≤ J) T,
        show (20 : ℝ) ^ (J - 1) = (20 : ℝ) ^ (j - 1) * (20 : ℝ) ^ (J - j) by
          rw [← pow_add]; congr 1; omega, one_div, inv_pow]
      field_simp [(by positivity : (20 : ℝ) ^ (J - j) ≠ 0)]
    have h2_le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    calc kirilaAlpha j T ^ (3 / 4 : ℝ)
        = kirilaAlpha J T ^ (3 / 4 : ℝ) * ((1 / 20 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - j) := by
            rw [ha_eq, Real.mul_rpow (kirilaAlpha_nonneg J T) (by positivity),
              ← Real.rpow_natCast ((1 / 20 : ℝ)) (J - j), ← Real.rpow_mul (by norm_num),
              mul_comm ((J - j : ℕ) : ℝ) (3 / 4 : ℝ), Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
      _ ≤ 2 ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (J - j) :=
            mul_le_mul (Real.rpow_le_rpow (kirilaAlpha_nonneg J T) hJ_le2 (by norm_num))
              (pow_le_pow_left₀ (by positivity) hq (J - j)) (by positivity) (by positivity)
      _ ≤ 2 * (1 / 2 : ℝ) ^ (J - j) := by gcongr
  have hgeom : ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - j) ≤ 2 := by
    have hbij : ∑ j ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - j) =
        ∑ m ∈ Finset.range J, (1 / 2 : ℝ) ^ m :=
      Finset.sum_bij (fun j _ ↦ J - j)
        (fun j hj ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₂; omega)
        (fun m hm ↦ ⟨J - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩) (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ J by positivity,
      show ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J by ring]
  have halpha_sum : ∑ j ∈ Finset.Icc 1 J, kirilaAlpha j T ^ (3 / 4 : ℝ) ≤ 4 :=
    ((Finset.sum_le_sum hterm_alpha).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (by linarith [hgeom])
  have hu_pos : ∀ j ∈ Finset.Icc 1 J,
      0 < Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)) := fun j hj ↦
    mul_pos (mul_pos (Real.exp_pos 2) hk)
      (Real.rpow_pos_of_pos (kirilaAlpha_pos (Finset.mem_Icc.mp hj).1 hT_gt_e) _)
  have hprod_le := Finset.prod_le_prod₀
    (fun j hj ↦ zero_le_one.trans (single_factor_one_le_and_le_exp (hu_pos j hj) hA).1)
    (fun j hj ↦ (single_factor_one_le_and_le_exp (hu_pos j hj) hA).2)
  have hsum_exp_eq :
      ∑ j ∈ Finset.Icc 1 J, (A + 2) / (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))) =
        ((A + 2) / (Real.exp 2 * k)) * ∑ j ∈ Finset.Icc 1 J, kirilaAlpha j T ^ (3 / 4 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have ha_pos := kirilaAlpha_pos (Finset.mem_Icc.mp hj).1 hT_gt_e
    rw [div_eq_mul_inv, mul_inv, mul_inv, Real.rpow_neg ha_pos.le, inv_inv]; ring
  calc ∏ j ∈ Finset.Icc 1 J,
        ((1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ A *
          (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ))
      ≤ Real.exp (∑ j ∈ Finset.Icc 1 J,
          (A + 2) / (Real.exp 2 * k * kirilaAlpha j T ^ (-(3 / 4 : ℝ)))) :=
            hprod_le.trans_eq (Real.exp_sum _ _).symm
    _ = Real.exp (((A + 2) / (Real.exp 2 * k)) *
          ∑ j ∈ Finset.Icc 1 J, kirilaAlpha j T ^ (3 / 4 : ℝ)) := by rw [hsum_exp_eq]
    _ ≤ Real.exp (4 * (A + 2) / (Real.exp 2 * k)) := by
          rw [show 4 * (A + 2) / (Real.exp 2 * k) = ((A + 2) / (Real.exp 2 * k)) * 4 by ring]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left halpha_sum (by positivity))

private lemma norm_sum_zetaZeros_le (M : ℕ) (k T : ℝ) :
    ‖∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
          shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k‖ ≤
      ∑ ρ ∈ zetaZerosIoc T,
        (zeroMultiplicity ρ : ℝ) * ‖deriv riemannZeta ρ‖ *
          ‖shortPoly M k T ρ (k - 1)‖ * ‖shortPoly M k T ρ k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_shortPoly_conj]

private lemma sum_weighted_prod_le {M : ℕ} {k T A : ℝ} (hk0 : 0 < k) (hA : 0 ≤ A)
    (hM : 1 ≤ M) (hT : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (f : ℂ → ℕ → ℝ)
    (hf_nn : ∀ ρ i, 0 ≤ f ρ i)
    (hf_le : ∀ ρ : ℂ, ∀ i ∈ Finset.Icc 1 (kirilaJ M T),
      f ρ i ≤ ‖blockPoly k i T ρ k‖ ^ 2 *
          (1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha i T ^ (-(3 / 4 : ℝ))))) ^ A *
          (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha i T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ) +
        ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) :
    ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) * ∏ i ∈ Finset.Icc 1 (kirilaJ M T), f ρ i ≤
      Real.exp (4 * (A + 2) / (Real.exp 2 * k)) *
        ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) *
          ∏ i ∈ Finset.Icc 1 (kirilaJ M T),
            (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) := by
  set J := kirilaJ M T
  have hT_gt_e : Real.exp 1 < T := exp_gt_e_of_exp_exp_10 hT
  let c : ℕ → ℝ := fun i ↦
    (1 + Real.exp (-(Real.exp 2 * k * kirilaAlpha i T ^ (-(3 / 4 : ℝ))))) ^ A *
      (1 - Real.exp (-(Real.exp 2 * k * kirilaAlpha i T ^ (-(3 / 4 : ℝ))))) ^ (-2 : ℝ)
  have hc_le_D := prod_block_factor_le_exp hk0 hA hM hT
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  have hc_bd : ∏ i ∈ Finset.Icc 1 J, f ρ i ≤ (∏ i ∈ Finset.Icc 1 J, c i) *
      ∏ i ∈ Finset.Icc 1 J,
        (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ hf_nn ρ i) fun i hi ↦ ?_
    have hu_pos : 0 < Real.exp 2 * k * kirilaAlpha i T ^ (-(3 / 4 : ℝ)) :=
      mul_pos (mul_pos (Real.exp_pos 2) hk0)
        (Real.rpow_pos_of_pos (kirilaAlpha_pos (Finset.mem_Icc.mp hi).1 hT_gt_e) _)
    have hci : 1 ≤ c i := (single_factor_one_le_and_le_exp hu_pos hA).1
    calc f ρ i
        ≤ c i * ‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k) := by
            simpa only [c, mul_comm (‖blockPoly k i T ρ k‖ ^ 2), mul_assoc] using hf_le ρ i hi
      _ ≤ c i * ‖blockPoly k i T ρ k‖ ^ 2 + c i * ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k) := by
            gcongr; exact le_mul_of_one_le_left (by positivity) hci
      _ = c i * (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) := by ring
  have hpt := hc_bd.trans (mul_le_mul_of_nonneg_right hc_le_D
    (Finset.prod_nonneg fun _ _ ↦ by positivity))
  exact (mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Uniform Heap–Soundararajan lower-bound principle for `0 < k ≤ 1 / 2`. -/
theorem lem_heap_soundararajan_small {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1 / 2) :
    ∃ C > 0, ∀ {M : ℕ} {T : ℝ}, 1 ≤ M →
      Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T →
      ‖∑ ρ ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
            shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k‖ ≤
        C * (zetaDerivMomentSum k T) ^ (1 / 2 : ℝ) *
          (∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℝ) *
              ‖deriv riemannZeta ρ‖ ^ 2 * ‖shortPoly M k T ρ (k - 1)‖ ^ 2) ^ ((1 - k) / 2) *
          (∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℝ) *
              ∏ i ∈ Finset.Icc 1 (kirilaJ M T),
                (‖blockPoly k i T ρ k‖ ^ 2 +
                  ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k))) ^ (k / 2) := by
  set D : ℝ := Real.exp (4 * ((2 / k + 2) + 2) / (Real.exp 2 * k))
  refine ⟨D ^ (k / 2), Real.rpow_pos_of_pos (Real.exp_pos _) _, fun {M T} hM hT ↦ ?_⟩
  have hT_gt_e : Real.exp 1 < T := exp_gt_e_of_exp_exp_10 hT
  set S := zetaZerosIoc T; set J := kirilaJ M T
  let w : ℂ → ℝ := fun ρ ↦ (zeroMultiplicity ρ : ℝ)
  let d : ℂ → ℝ := fun ρ ↦ ‖deriv riemannZeta ρ‖
  let a : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ (k - 1)‖
  let b : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ k‖
  have hw_nn : ∀ ρ, 0 ≤ w ρ := fun ρ ↦ Nat.cast_nonneg _
  have hd_nn : ∀ ρ, 0 ≤ d ρ := fun ρ ↦ norm_nonneg _
  have hcs : ∑ ρ ∈ S, w ρ * d ρ * a ρ * b ρ ≤
      (∑ ρ ∈ S, w ρ * d ρ ^ (2 * k)) ^ (1 / 2 : ℝ) *
        (∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg S (by rw [Real.holderConjugate_iff]; norm_num :
        Real.HolderConjugate (2 : ℝ) 2)
      (f := fun ρ ↦ w ρ ^ (1 / 2 : ℝ) * d ρ ^ k)
      (g := fun ρ ↦ w ρ ^ (1 / 2 : ℝ) * d ρ ^ (1 - k) * a ρ * b ρ)
      (fun ρ _ ↦ mul_nonneg (Real.rpow_nonneg (hw_nn ρ) _) (Real.rpow_nonneg (hd_nn ρ) _))
      (fun ρ _ ↦ by positivity)
    rw [show (∑ ρ ∈ S, (w ρ ^ (1 / 2 : ℝ) * d ρ ^ k) *
        (w ρ ^ (1 / 2 : ℝ) * d ρ ^ (1 - k) * a ρ * b ρ)) = ∑ ρ ∈ S, w ρ * d ρ * a ρ * b ρ from
      Finset.sum_congr rfl fun ρ _ ↦ by
        have hw1 : w ρ ^ (1 / 2 : ℝ) * w ρ ^ (1 / 2 : ℝ) = w ρ := by
          rw [← Real.rpow_add' (hw_nn ρ) (by norm_num)]; norm_num
        have hd1 : d ρ ^ k * d ρ ^ (1 - k) = d ρ := by
          rw [← Real.rpow_add' (hd_nn ρ) (by norm_num)]; simp
        calc _ = (w ρ ^ (1 / 2 : ℝ) * w ρ ^ (1 / 2 : ℝ)) * (d ρ ^ k * d ρ ^ (1 - k)) *
            a ρ * b ρ := by ring
          _ = _ := by rw [hw1, hd1],
      show (∑ ρ ∈ S, (w ρ ^ (1 / 2 : ℝ) * d ρ ^ k) ^ (2 : ℝ)) = ∑ ρ ∈ S, w ρ * d ρ ^ (2 * k) from
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (hw_nn ρ) _) (Real.rpow_nonneg (hd_nn ρ) _),
          ← Real.rpow_mul (hw_nn ρ), ← Real.rpow_mul (hd_nn ρ),
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, mul_comm k 2],
      show (∑ ρ ∈ S, (w ρ ^ (1 / 2 : ℝ) * d ρ ^ (1 - k) * a ρ * b ρ) ^ (2 : ℝ)) =
        ∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2 from
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [Real.rpow_two, mul_pow, mul_pow, mul_pow,
          show (w ρ ^ (1 / 2 : ℝ)) ^ 2 = w ρ by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hw_nn ρ)]; norm_num,
          ← Real.rpow_natCast (d ρ ^ (1 - k)) 2, ← Real.rpow_mul (hd_nn ρ)]
        congr 3; ring] at h1
    simpa only [one_div] using h1
  have h1k_pos : 0 < 1 - k := by linarith
  have hhold2 : (∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2) ≤
      (∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2) ^ (1 - k) *
        (∑ ρ ∈ S, w ρ * b ρ ^ (2 / k) * a ρ ^ 2) ^ k := by
    have h2 := Real.inner_le_Lp_mul_Lq_of_nonneg S
      (Real.holderConjugate_one_div h1k_pos hk0 (by ring))
      (f := fun ρ ↦ (w ρ * d ρ ^ 2 * a ρ ^ 2) ^ (1 - k))
      (g := fun ρ ↦ (w ρ * b ρ ^ (2 / k) * a ρ ^ 2) ^ k)
      (fun ρ _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun ρ _ ↦ Real.rpow_nonneg (by positivity) _)
    rw [show (∑ ρ ∈ S, (w ρ * d ρ ^ 2 * a ρ ^ 2) ^ (1 - k) *
        (w ρ * b ρ ^ (2 / k) * a ρ ^ 2) ^ k) =
        ∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2 from
      Finset.sum_congr rfl fun ρ _ ↦ by
        have hwa : (w ρ * a ρ ^ 2) ^ (1 - k) * (w ρ * a ρ ^ 2) ^ k = w ρ * a ρ ^ 2 := by
          rw [← Real.rpow_add' (mul_nonneg (hw_nn ρ) (sq_nonneg _)) (by norm_num)]; simp
        rw [show w ρ * d ρ ^ 2 * a ρ ^ 2 = (w ρ * a ρ ^ 2) * d ρ ^ 2 by ring,
          show w ρ * b ρ ^ (2 / k) * a ρ ^ 2 = (w ρ * a ρ ^ 2) * b ρ ^ (2 / k) by ring,
          Real.mul_rpow (mul_nonneg (hw_nn ρ) (sq_nonneg _)) (sq_nonneg _),
          Real.mul_rpow (mul_nonneg (hw_nn ρ) (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _),
          show (d ρ ^ 2) ^ (1 - k) = d ρ ^ (2 * (1 - k)) by
            rw [← Real.rpow_natCast (d ρ) 2, ← Real.rpow_mul (hd_nn ρ)]; norm_num,
          show (b ρ ^ (2 / k)) ^ k = b ρ ^ 2 by
            rw [← Real.rpow_mul (by positivity : 0 ≤ b ρ),
              show (2 / k) * k = 2 by field_simp [hk0.ne'], Real.rpow_two]]
        calc _ = ((w ρ * a ρ ^ 2) ^ (1 - k) * (w ρ * a ρ ^ 2) ^ k) *
            d ρ ^ (2 * (1 - k)) * b ρ ^ 2 := by ring
          _ = _ := by rw [hwa]; ring,
      show (∑ ρ ∈ S, ((w ρ * d ρ ^ 2 * a ρ ^ 2) ^ (1 - k)) ^ (1 / (1 - k))) =
        ∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h1k_pos.ne', Real.rpow_one],
      show (∑ ρ ∈ S, ((w ρ * b ρ ^ (2 / k) * a ρ ^ 2) ^ k) ^ (1 / k)) =
        ∑ ρ ∈ S, w ρ * b ρ ^ (2 / k) * a ρ ^ 2 from Finset.sum_congr rfl fun ρ _ ↦ by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk0.ne', Real.rpow_one],
      one_div_one_div, one_div_one_div] at h2
    exact h2
  have hsum3 : (∑ ρ ∈ S, w ρ * b ρ ^ (2 / k) * a ρ ^ 2) ≤ D * ∑ ρ ∈ S, w ρ *
      ∏ i ∈ Finset.Icc 1 J,
        (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) := by
    have hsplit : ∀ ρ : ℂ, w ρ * b ρ ^ (2 / k) * a ρ ^ 2 = w ρ * ∏ i ∈ Finset.Icc 1 J,
        (‖blockPoly k i T ρ k‖ ^ (2 / k) * ‖blockPoly k i T ρ (k - 1)‖ ^ 2) := fun ρ ↦ by
      dsimp only [b, a]
      rw [mul_assoc, shortPoly_def, shortPoly_def, norm_prod, norm_prod,
        ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _), ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
    simp_rw [hsplit]
    exact sum_weighted_prod_le hk0 (by positivity) hM hT
      (fun ρ i ↦ ‖blockPoly k i T ρ k‖ ^ (2 / k) * ‖blockPoly k i T ρ (k - 1)‖ ^ 2)
      (fun _ _ ↦ by positivity) (fun ρ i hi ↦ lem_N_bounds_small ρ hk0 hk1 hT_gt_e
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hnn1 : 0 ≤ ∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnn3 : 0 ≤ ∑ ρ ∈ S, w ρ * ∏ i ∈ Finset.Icc 1 J,
      (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hmid :
      (∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2) ^ (1 / 2 : ℝ) ≤
        D ^ (k / 2) * (∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2) ^ ((1 - k) / 2) *
          (∑ ρ ∈ S, w ρ * ∏ i ∈ Finset.Icc 1 J,
            (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k))) ^ (k / 2) := by
    calc (∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2) ^ (1 - k) *
            (D * ∑ ρ ∈ S, w ρ * ∏ i ∈ Finset.Icc 1 J,
              (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k))) ^ k) ^
            (1 / 2 : ℝ) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (hhold2.trans (by gcongr)) (by norm_num)
      _ = D ^ (k / 2) * (∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2) ^ ((1 - k) / 2) *
            (∑ ρ ∈ S, w ρ * ∏ i ∈ Finset.Icc 1 J,
              (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k))) ^ (k / 2) := by
            rw [Real.mul_rpow (Real.exp_nonneg _) hnn3,
              Real.mul_rpow (Real.rpow_nonneg hnn1 _) (by positivity),
              Real.mul_rpow (Real.rpow_nonneg (Real.exp_nonneg _) _) (Real.rpow_nonneg hnn3 _),
              ← Real.rpow_mul hnn1, ← Real.rpow_mul (Real.exp_nonneg _), ← Real.rpow_mul hnn3]
            simp only [mul_one_div]; ring
  calc ‖∑ ρ ∈ S, (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
        shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k‖
      ≤ ∑ ρ ∈ S, w ρ * d ρ * a ρ * b ρ := norm_sum_zetaZeros_le M k T
    _ ≤ (∑ ρ ∈ S, w ρ * d ρ ^ (2 * k)) ^ (1 / 2 : ℝ) *
          (∑ ρ ∈ S, w ρ * d ρ ^ (2 * (1 - k)) * a ρ ^ 2 * b ρ ^ 2) ^ (1 / 2 : ℝ) := hcs
    _ ≤ D ^ (k / 2) * (zetaDerivMomentSum k T) ^ (1 / 2 : ℝ) *
          (∑ ρ ∈ S, w ρ * d ρ ^ 2 * a ρ ^ 2) ^ ((1 - k) / 2) *
          (∑ ρ ∈ S, w ρ * ∏ i ∈ Finset.Icc 1 J,
            (‖blockPoly k i T ρ k‖ ^ 2 + ‖auxPolyQ k i T ρ‖ ^ (2 * auxExpR k))) ^ (k / 2) := by
          rw [show (∑ ρ ∈ S, w ρ * d ρ ^ (2 * k)) = zetaDerivMomentSum k T from
            (zetaDerivMomentSum_def k T).symm]
          exact (mul_le_mul_of_nonneg_left hmid
            (Real.rpow_nonneg (zetaDerivMomentSum_nonneg k T) _)).trans_eq (by ring)

/-- Uniform Heap–Soundararajan lower-bound principle for `1 / 2 < k`. -/
theorem lem_heap_soundararajan_large {k : ℝ} (hk : 1 / 2 < k) :
    ∃ C > 0, ∀ {M : ℕ} {T : ℝ}, 1 ≤ M →
      Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T →
      ‖∑ ρ ∈ zetaZerosIoc T,
          (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
            shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k‖ ≤
        C * (zetaDerivMomentSum k T) ^ (1 / (2 * k)) *
          (∑ ρ ∈ zetaZerosIoc T,
            (zeroMultiplicity ρ : ℝ) *
              ∏ j ∈ Finset.Icc 1 (kirilaJ M T),
                (‖blockPoly k j T ρ k‖ ^ 2 +
                  ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k))) ^ ((2 * k - 1) / (2 * k)) := by
  have hk0 : 0 < k := by linarith
  have hk21 : 0 < 2 * k - 1 := by linarith
  set p : ℝ := 2 * k; set q : ℝ := 2 * k / (2 * k - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := div_pos hp_pos hk21
  set D : ℝ := Real.exp (4 * (q + 2) / (Real.exp 2 * k))
  refine ⟨D ^ ((2 * k - 1) / (2 * k)), Real.rpow_pos_of_pos (Real.exp_pos _) _, ?_⟩
  intro M T hM hT
  have hT_gt_e : Real.exp 1 < T := exp_gt_e_of_exp_exp_10 hT
  set S := zetaZerosIoc T; set J := kirilaJ M T
  let w : ℂ → ℝ := fun ρ ↦ (zeroMultiplicity ρ : ℝ)
  let d : ℂ → ℝ := fun ρ ↦ ‖deriv riemannZeta ρ‖
  let a : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ (k - 1)‖
  let b : ℂ → ℝ := fun ρ ↦ ‖shortPoly M k T ρ k‖
  have hw_nn : ∀ ρ, 0 ≤ w ρ := fun ρ ↦ Nat.cast_nonneg _
  have hd_nn : ∀ ρ, 0 ≤ d ρ := fun ρ ↦ norm_nonneg _
  have hpq1 : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [hp_pos.ne', hk21.ne']; ring
  have hconj : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]; refine ⟨by linarith, by simpa only [one_div] using hpq1⟩
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg S hconj
    (f := fun ρ ↦ w ρ ^ (1 / p) * d ρ) (g := fun ρ ↦ w ρ ^ (1 / q) * (a ρ * b ρ))
    (fun ρ _ ↦ mul_nonneg (Real.rpow_nonneg (hw_nn ρ) _) (hd_nn ρ)) (fun ρ _ ↦ by positivity)
  rw [show (∑ ρ ∈ S, (w ρ ^ (1 / p) * d ρ) * (w ρ ^ (1 / q) * (a ρ * b ρ))) =
      ∑ ρ ∈ S, w ρ * d ρ * a ρ * b ρ from Finset.sum_congr rfl fun ρ _ ↦ by
      have hw1 : w ρ ^ (1 / p) * w ρ ^ (1 / q) = w ρ := by
        rw [← Real.rpow_add' (hw_nn ρ) (by linarith), hpq1, Real.rpow_one]
      calc _ = (w ρ ^ (1 / p) * w ρ ^ (1 / q)) * d ρ * a ρ * b ρ := by ring
        _ = _ := by rw [hw1],
    show (∑ ρ ∈ S, (w ρ ^ (1 / p) * d ρ) ^ p) = zetaDerivMomentSum k T from by
      rw [zetaDerivMomentSum_def]
      exact Finset.sum_congr rfl fun ρ _ ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (hw_nn ρ) _) (hd_nn ρ), ← Real.rpow_mul (hw_nn ρ),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one],
    show (∑ ρ ∈ S, (w ρ ^ (1 / q) * (a ρ * b ρ)) ^ q) =
      ∑ ρ ∈ S, w ρ * ‖shortPoly M k T ρ (k - 1) * shortPoly M k T ρ k‖ ^ q from
      Finset.sum_congr rfl fun ρ _ ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (hw_nn ρ) _) (by positivity),
          ← Real.rpow_mul (hw_nn ρ), one_div_mul_cancel hq_pos.ne', Real.rpow_one, norm_mul]]
    at hhold
  have hsum_bd : (∑ ρ ∈ S, w ρ * ‖shortPoly M k T ρ (k - 1) * shortPoly M k T ρ k‖ ^ q) ≤
      D * ∑ ρ ∈ S, w ρ * ∏ j ∈ Finset.Icc 1 J,
        (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) := by
    have hsplit : ∀ ρ : ℂ, w ρ * ‖shortPoly M k T ρ (k - 1) * shortPoly M k T ρ k‖ ^ q =
        w ρ * ∏ j ∈ Finset.Icc 1 J, ‖blockPoly k j T ρ (k - 1) * blockPoly k j T ρ k‖ ^ q := by
      intro ρ; congr 1
      rw [shortPoly_def, shortPoly_def, norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib,
        ← Real.finsetProd_rpow _ _ (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [norm_mul]
    simp_rw [hsplit]
    exact sum_weighted_prod_le hk0 hq_pos.le hM hT
      (fun ρ j ↦ ‖blockPoly k j T ρ (k - 1) * blockPoly k j T ρ k‖ ^ q) (fun _ _ ↦ by positivity)
      (fun ρ j hj ↦ lem_N_bounds_large ρ hk hT_gt_e (Finset.mem_Icc.mp hj).1
        (Finset.mem_Icc.mp hj).2)
  have h1_div_q : 1 / q = (2 * k - 1) / (2 * k) := by
    dsimp only [q]; field_simp [hk0.ne', hk21.ne']
  have hnn_sum : 0 ≤ ∑ ρ ∈ S, w ρ * ∏ j ∈ Finset.Icc 1 J,
      (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw_nn _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hpow_bd :
      (∑ ρ ∈ S, w ρ * ‖shortPoly M k T ρ (k - 1) * shortPoly M k T ρ k‖ ^ q) ^ (1 / q) ≤
        D ^ ((2 * k - 1) / (2 * k)) * (∑ ρ ∈ S, w ρ * ∏ j ∈ Finset.Icc 1 J,
          (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k))) ^
          ((2 * k - 1) / (2 * k)) :=
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_bd
      (by positivity)).trans_eq (by rw [Real.mul_rpow (Real.exp_nonneg _) hnn_sum, h1_div_q])
  calc ‖∑ ρ ∈ S, (zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
        shortPoly M k T ρ (k - 1) * shortPoly M k T (star ρ) k‖
      ≤ ∑ ρ ∈ S, w ρ * d ρ * a ρ * b ρ := norm_sum_zetaZeros_le M k T
    _ ≤ (zetaDerivMomentSum k T) ^ (1 / p) *
          (∑ ρ ∈ S, w ρ * ‖shortPoly M k T ρ (k - 1) * shortPoly M k T ρ k‖ ^ q) ^ (1 / q) :=
        hhold
    _ ≤ D ^ ((2 * k - 1) / (2 * k)) * (zetaDerivMomentSum k T) ^ (1 / (2 * k)) *
          (∑ ρ ∈ S, w ρ * ∏ j ∈ Finset.Icc 1 J,
            (‖blockPoly k j T ρ k‖ ^ 2 + ‖auxPolyQ k j T ρ‖ ^ (2 * auxExpR k))) ^
            ((2 * k - 1) / (2 * k)) :=
          (mul_le_mul_of_nonneg_left hpow_bd
            (Real.rpow_nonneg (zetaDerivMomentSum_nonneg k T) _)).trans_eq (by ring)

end Papers.arxiv_2106_03057
