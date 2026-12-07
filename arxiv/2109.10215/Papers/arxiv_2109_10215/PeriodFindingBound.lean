module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Average-Case
   Verification of the Quantum Fourier Transform Enables Worst-Case Phase Estimation",
   arXiv:2109.10215, https://arxiv.org/abs/2109.10215, DOI:
   https://doi.org/10.22331/q-2022-12-07-872. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Lower Bound for Period-Finding Fourier Amplitudes

This auxiliary module proves the unconditional `8 / π²` lower bound on the finite Fejér-type sum
arising in Section 4.1 (`PeriodFinding.lean`) when `r` does not divide `2^n`.
-/

public section

namespace Papers.arxiv_2109_10215

open Finset
open scoped Real

/-! ### Elementary power-sum and trigonometric lower bounds -/

private lemma sum_Ico_sq_le (M : ℕ) :
    ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 2 ≤ ((M : ℝ) + 1 / 2) ^ 3 / 3 := by
  induction M with
  | zero => simp only [zero_add, Ico_self, sum_empty, CharP.cast_eq_zero]; norm_num
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]; push_cast
    linarith [ih, show (((m : ℝ) + 1) + 1 / 2) ^ 3 / 3 -
      (((m : ℝ) + 1 / 2) ^ 3 / 3 + ((m : ℝ) + 1) ^ 2) = 1 / 12 by ring]

private lemma le_sum_Ico_pow_four (M : ℕ) :
    ((M : ℝ) ^ 5) / 5 ≤ ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 4 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]; push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hdiff : (m : ℝ) ^ 5 / 5 + ((m : ℝ) + 1) ^ 4 - (((m : ℝ) + 1) ^ 5) / 5 =
        2 * (m : ℝ) ^ 3 + 4 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 4 / 5 := by ring
    nlinarith

private lemma gPoly_mono {x y : ℝ} (hxy : x ≤ y) :
    x - π ^ 2 / 3 * x ^ 3 + π ^ 4 / 20 * x ^ 5 ≤
      y - π ^ 2 / 3 * y ^ 3 + π ^ 4 / 20 * y ^ 5 := by
  set A : ℝ := π ^ 2 * (y ^ 2 + y * x + x ^ 2) / 3
  have hpoly : 0 ≤ 9 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) -
      5 * (y ^ 2 + y * x + x ^ 2) ^ 2 := by
    rw [show 9 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) -
        5 * (y ^ 2 + y * x + x ^ 2) ^ 2 =
      (y - x) ^ 2 * ((2 * y + 7 / 4 * x) ^ 2 + 15 / 16 * x ^ 2) by ring]; positivity
  have hfactor : (y - π ^ 2 / 3 * y ^ 3 + π ^ 4 / 20 * y ^ 5) -
      (x - π ^ 2 / 3 * x ^ 3 + π ^ 4 / 20 * x ^ 5) =
    (y - x) * (1 - π ^ 2 / 3 * (y ^ 2 + y * x + x ^ 2) +
      π ^ 4 / 20 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4)) := by ring
  have hdiff : (1 - π ^ 2 / 3 * (y ^ 2 + y * x + x ^ 2) +
      π ^ 4 / 20 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4)) - (1 - A / 2) ^ 2 =
    π ^ 4 / 180 * (9 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) -
      5 * (y ^ 2 + y * x + x ^ 2) ^ 2) := by dsimp only [A]; ring
  have hnonneg : 0 ≤ 1 - π ^ 2 / 3 * (y ^ 2 + y * x + x ^ 2) +
      π ^ 4 / 20 * (y ^ 4 + y ^ 3 * x + y ^ 2 * x ^ 2 + y * x ^ 3 + x ^ 4) := by
    nlinarith [sq_nonneg (1 - A / 2), mul_nonneg (by positivity : 0 ≤ π ^ 4 / 180) hpoly]
  linarith [mul_nonneg (sub_nonneg.mpr hxy) hnonneg]

private noncomputable def trigSum (N' r' p : ℕ) : ℝ :=
  (p : ℝ) / (N' : ℝ) +
    (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) *
      ∑ a ∈ Finset.Ico 1 r',
        Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
          Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2

private def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

private lemma allLt_eq_true {p : ℕ → Bool} {n : ℕ} :
    allLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allLt]
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hm, hlt⟩ i hi ↦ ?_, fun h ↦ ⟨h m (Nat.lt_succ_self m), fun i hi ↦ h i (by omega)⟩⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | h
    · exact hm
    · exact hlt i h

private lemma nat_floor_div_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self a b

private lemma nat_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hlt : a + b - 1 < (a + b - 1) / b * b + b := Nat.lt_div_mul_add hb
  exact_mod_cast (by omega : a ≤ ((a + b - 1) / b) * b)

/-! ### Case 1: `p = 2` (`2 r' < N' < 3 r'`) -/

private def cosSqNat (a N' : ℕ) : ℕ :=
  let x := (31416 * a + N' - 1) / N'
  let v := (x * x + 19999) / 20000
  if 10000 ≤ v then 0 else ((10000 - v) * (10000 - v)) / 10000

private def sumCosSqNat (N' : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => cosSqNat (k + 1) N' + sumCosSqNat N' (k + 1)

private lemma sumCosSqNat_eq (N' k : ℕ) :
    sumCosSqNat N' k = ∑ a ∈ Finset.Ico 1 k, cosSqNat a N' := by
  induction k with
  | zero => simp [sumCosSqNat]
  | succ m ih =>
    rcases m with _ | m
    · simp [sumCosSqNat]
    · rw [sumCosSqNat, ih, add_comm, ← Finset.sum_Ico_succ_top (Nat.succ_pos m)]

private lemma checkCase1Small_all :
    allLt (fun N' ↦ allLt (fun r' ↦
      if 5 ≤ N' ∧ 2 ≤ r' ∧ 2 * r' < N' ∧ N' - r' < 2 * r' then
        decide (8107 * N' ≤ 20000 + 4 * sumCosSqNat N' r')
      else true) N') 35 = true := by decide

private lemma cosSqNat_le_cos_sq {a N' : ℕ} (hN : 0 < N') :
    (cosSqNat a N' : ℝ) / 10000 ≤ Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hNr : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [cosSqNat]
  set x := (31416 * a + N' - 1) / N'
  set v := (x * x + 19999) / 20000
  have hx_ge : π * (a : ℝ) / (N' : ℝ) ≤ (x : ℝ) / 10000 := by
    have h1 := nat_le_ceil_div (31416 * a) N' hN
    have h2 : (31416 * a + N' - 1) / N' = x := rfl
    rw [h2] at h1; push_cast at h1
    have hdiv := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10000)
    rw [show (31416 : ℝ) * (a : ℝ) / (N' : ℝ) / 10000 = (3.1416 : ℝ) * (a : ℝ) / (N' : ℝ) by ring]
      at hdiv
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpi_hi.le (Nat.cast_nonneg a)) hNr.le) hdiv
  have hv_ge : (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2 ≤ (v : ℝ) / 10000 := by
    have hsq := pow_le_pow_left₀ (by positivity) hx_ge 2
    have h1 := nat_le_ceil_div (x * x) 20000 (by norm_num)
    have h2 : (x * x + 20000 - 1) / 20000 = v := rfl
    rw [h2] at h1; push_cast at h1; nlinarith only [hsq, h1]
  by_cases hv : 10000 ≤ v
  · simp only [hv, ↓reduceIte, Nat.cast_zero, zero_div]; positivity
  · simp only [hv, ↓reduceIte]
    have hfl := nat_floor_div_le ((10000 - v) * (10000 - v)) 10000 (by norm_num)
    push_cast [Nat.cast_sub (by omega : v ≤ 10000)] at hfl
    have h2 : 0 ≤ 1 - (v : ℝ) / 10000 := by
      have : (v : ℝ) ≤ 10000 := by exact_mod_cast (by omega : v ≤ 10000)
      linarith only [this]
    exact le_trans (by linarith only [hfl])
      (le_trans (pow_le_pow_left₀ h2 (by linarith only [hv_ge]) 2)
        (pow_le_pow_left₀ (by linarith only [h2, hv_ge]) Real.one_sub_sq_div_two_le_cos 2))

private lemma p_eq_two_numeric_check {N' : ℕ} (hN35 : 35 ≤ N') :
    let x₀ : ℝ := 1 / 3 - 2 / (3 * (N' : ℝ))
    8 / π ^ 2 ≤
      2 / (N' : ℝ) +
        4 * ((x₀ - π ^ 2 / 3 * x₀ ^ 3 + π ^ 4 / 20 * x₀ ^ 5) -
          π ^ 2 / 3 *
            (1 / (3 * (N' : ℝ)) + 1 / (3 * (N' : ℝ) ^ 2) + 1 / (8 * (N' : ℝ) ^ 3))) := by
  intro x₀
  have hNr : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := (N' : ℝ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hNr
  have ht_le : t ≤ 1 / 35 := by
    dsimp only [t]; rw [one_div, inv_le_inv₀ hNr (by norm_num)]; exact_mod_cast hN35
  have hx0_eq : x₀ = 1 / 3 - 2 / 3 * t := by dsimp only [x₀, t]; ring
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_ge : (9.869 : ℝ) ≤ π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_le : π ^ 2 ≤ (9.87 : ℝ) := by nlinarith only [hpi_hi, hpi_lo]
  have hpi4_ge : (97.39 : ℝ) ≤ π ^ 4 := by nlinarith only [hpi2_ge]
  have hnum_lhs : 8 / π ^ 2 ≤ (0.81062 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi2_ge]
  have hpoly_lb :
      (1 / 3 - 2 / 3 * t) - (9.87 / 3) * (1 / 3 - 2 / 3 * t) ^ 3 +
          (97.39 / 20) * (1 / 3 - 2 / 3 * t) ^ 5 ≤
        x₀ - π ^ 2 / 3 * x₀ ^ 3 + π ^ 4 / 20 * x₀ ^ 5 := by
    rw [hx0_eq]
    have h0 : 0 ≤ 1 / 3 - 2 / 3 * t := by linarith only [ht_le]
    nlinarith only [hpi2_le, hpi4_ge, (by positivity : 0 ≤ (1 / 3 - 2 / 3 * t) ^ 3),
      (by positivity : 0 ≤ (1 / 3 - 2 / 3 * t) ^ 5)]
  have herr_num :
      π ^ 2 / 3 * (1 / (3 * (N' : ℝ)) + 1 / (3 * (N' : ℝ) ^ 2) + 1 / (8 * (N' : ℝ) ^ 3)) ≤
        (9.87 / 3) * (t / 3 + t ^ 2 / 3 + t ^ 3 / 8) := by
    rw [show 1 / (3 * (N' : ℝ)) + 1 / (3 * (N' : ℝ) ^ 2) + 1 / (8 * (N' : ℝ) ^ 3) =
      t / 3 + t ^ 2 / 3 + t ^ 3 / 8 by dsimp only [t]; ring]
    nlinarith only [hpi2_le, (by positivity : 0 ≤ t / 3 + t ^ 2 / 3 + t ^ 3 / 8)]
  have ht2 : t ^ 2 ≤ (1 / 35) * t := by nlinarith only [ht_pos, ht_le]
  have ht3 : t ^ 3 ≤ (1 / 1225) * t := by nlinarith only [ht_pos, ht_le, ht2]
  have h3 : (1 / 3 - 2 / 3 * t) ^ 3 ≤ 1 / 27 - 2 / 9 * t + 4 / 9 * t ^ 2 := by
    have hid3 : (1 / 3 - 2 / 3 * t) ^ 3 - (1 / 27 - 2 / 9 * t + 4 / 9 * t ^ 2) =
        -(8 / 27) * t ^ 3 := by ring
    nlinarith only [(by positivity : 0 ≤ t ^ 3), hid3]
  have h5 : (1 / 243 : ℝ) - 10 / 243 * t ≤ (1 / 3 - 2 / 3 * t) ^ 5 := by
    have hid5 : (1 / 3 - 2 / 3 * t) ^ 5 - ((1 / 243 : ℝ) - 10 / 243 * t) =
        (40 / 243) * t ^ 2 * ((1 - t) ^ 2 + t ^ 2 * (1 - 4 / 5 * t)) := by ring
    have h1 : 0 ≤ (1 - t) ^ 2 + t ^ 2 * (1 - 4 / 5 * t) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith only [ht_le]))
    nlinarith only [hid5, mul_nonneg (by positivity : 0 ≤ (40 / 243 : ℝ) * t ^ 2) h1]
  have ht_poly : (0.81062 : ℝ) ≤ 2 * t + 4 * (((1 / 3 - 2 / 3 * t) - (9.87 / 3) *
      (1 / 3 - 2 / 3 * t) ^ 3 + (97.39 / 20) * (1 / 3 - 2 / 3 * t) ^ 5) -
      (9.87 / 3) * (t / 3 + t ^ 2 / 3 + t ^ 3 / 8)) := by
    linarith only [ht_pos, ht_le, ht2, ht3, h3, h5]
  linarith only [hnum_lhs, hpoly_lb, herr_num, ht_poly,
    (by dsimp only [t]; ring : 2 / (N' : ℝ) = 2 * t)]

private lemma periodFinding_trig_sum_ge_p_eq_two {N' r' : ℕ} (hr : 2 ≤ r') (hN : 2 * r' < N')
    (hlo : N' - r' < 2 * r') :
    8 / π ^ 2 ≤ trigSum N' r' 2 := by
  dsimp only [trigSum]
  push_cast
  have hN5 : 5 ≤ N' := by omega
  have hNr : (N' : ℝ) > 0 := Nat.cast_pos.mpr (by omega)
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hcos_eq :
      ∑ a ∈ Finset.Ico 1 r',
          Real.sin (π * (2 : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
            Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2 =
        ∑ a ∈ Finset.Ico 1 r', 4 * Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg_pos : 0 < π * (a : ℝ) / (N' : ℝ) := by positivity
    have harg_lt : π * (a : ℝ) / (N' : ℝ) < π / 2 := by
      have ha2 : (2 : ℝ) * (a : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 2 * a < N')
      rw [div_lt_div_iff₀ hNr (by positivity)]
      nlinarith only [Real.pi_pos, ha2]
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    rw [show π * (2 : ℝ) * (a : ℝ) / (N' : ℝ) = 2 * (π * (a : ℝ) / (N' : ℝ)) by ring,
      Real.sin_two_mul, mul_pow, mul_pow]
    field_simp [hsin_pos.ne']; ring
  rw [hcos_eq, ← Finset.mul_sum, ← mul_assoc,
    show (2 : ℝ) / ((2 : ℝ) * (N' : ℝ)) * 4 = 4 / (N' : ℝ) by field_simp [hNr.ne']]
  by_cases hN35 : 35 ≤ N'
  · let M : ℕ := min (r' - 1) ((4 * N') / 9)
    have hM_le_r : M ≤ r' - 1 := min_le_left _ _
    have hM_le_N : M ≤ (4 * N') / 9 := min_le_right _ _
    have hsplit : ∑ a ∈ Finset.Ico 1 (M + 1), Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 ≤
        ∑ a ∈ Finset.Ico 1 r', Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by rw [Finset.mem_Ico] at ha ⊢; omega)
        (fun _ _ _ ↦ sq_nonneg _)
    have hterm_ge : ∀ a ∈ Finset.Ico 1 (M + 1),
        (1 - (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2) ^ 2 ≤
          Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 := fun a ha ↦ by
      rw [Finset.mem_Ico] at ha
      have haM : (a : ℝ) ≤ (4 : ℝ) * (N' : ℝ) / 9 := by
        have hfl := nat_floor_div_le (4 * N') 9 (by norm_num); push_cast at hfl
        exact le_trans (by exact_mod_cast le_trans (by omega) hM_le_N) hfl
      have harg_le : π * (a : ℝ) / (N' : ℝ) ≤ 4 * π / 9 := by
        rw [div_le_div_iff₀ hNr (by norm_num)]; nlinarith only [Real.pi_pos, haM, hNr]
      have hlhs_nonneg : 0 ≤ 1 - (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2 := by
        have h1 : π * (a : ℝ) / (N' : ℝ) ≤ 4 * 3.1416 / 9 := by nlinarith only [harg_le, hpi_hi]
        linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ π * (a : ℝ) / (N' : ℝ)) h1 2]
      exact pow_le_pow_left₀ hlhs_nonneg Real.one_sub_sq_div_two_le_cos 2
    have hsum_poly :
        (M : ℝ) - (π / (N' : ℝ)) ^ 2 * (((M : ℝ) + 1 / 2) ^ 3 / 3) +
            (π / (N' : ℝ)) ^ 4 / 4 * ((M : ℝ) ^ 5 / 5) ≤
          ∑ a ∈ Finset.Ico 1 (M + 1), Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
      have hexp :
          ∑ a ∈ Finset.Ico 1 (M + 1), (1 - (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2) ^ 2 =
            (M : ℝ) - (π / (N' : ℝ)) ^ 2 * ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 2 +
              (π / (N' : ℝ)) ^ 4 / 4 * ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 4 := by
        have hterm : ∀ a : ℕ, (1 - (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2) ^ 2 =
            1 - (π / (N' : ℝ)) ^ 2 * (a : ℝ) ^ 2 + (π / (N' : ℝ)) ^ 4 / 4 * (a : ℝ) ^ 4 :=
          fun a ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Nat.card_Ico, add_tsub_cancel_right, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      calc (M : ℝ) - (π / (N' : ℝ)) ^ 2 * (((M : ℝ) + 1 / 2) ^ 3 / 3) +
              (π / (N' : ℝ)) ^ 4 / 4 * ((M : ℝ) ^ 5 / 5)
          ≤ (M : ℝ) - (π / (N' : ℝ)) ^ 2 * ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 2 +
              (π / (N' : ℝ)) ^ 4 / 4 * ∑ a ∈ Finset.Ico 1 (M + 1), (a : ℝ) ^ 4 := by
            nlinarith only [sum_Ico_sq_le M, le_sum_Ico_pow_four M,
              (by positivity : (0 : ℝ) ≤ (π / (N' : ℝ)) ^ 2),
              (by positivity : (0 : ℝ) ≤ (π / (N' : ℝ)) ^ 4 / 4)]
        _ = ∑ a ∈ Finset.Ico 1 (M + 1), (1 - (π * (a : ℝ) / (N' : ℝ)) ^ 2 / 2) ^ 2 := hexp.symm
        _ ≤ ∑ a ∈ Finset.Ico 1 (M + 1), Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm_ge
    let x : ℝ := (M : ℝ) / (N' : ℝ)
    let x₀ : ℝ := 1 / 3 - 2 / (3 * (N' : ℝ))
    have hx_ge : x₀ ≤ x := by
      have hM_nat : N' - 2 ≤ 3 * M := by
        have hrN : N' < 3 * r' := by omega
        rcases le_total (r' - 1) ((4 * N') / 9) with hmin | hmin
        · rw [show M = r' - 1 from min_eq_left hmin]; omega
        · rw [show M = (4 * N') / 9 from min_eq_right hmin]; omega
      have hM_real : (N' : ℝ) - 2 ≤ 3 * (M : ℝ) := by
        have : ((N' - 2 : ℕ) : ℝ) ≤ (3 * M : ℕ) := by exact_mod_cast hM_nat
        rw [Nat.cast_sub (by omega : 2 ≤ N'), Nat.cast_mul] at this; push_cast at this; exact this
      dsimp only [x, x₀]; rw [show 1 / 3 - 2 / (3 * (N' : ℝ)) = ((N' : ℝ) - 2) / (3 * (N' : ℝ)) by
        field_simp [hNr.ne'], div_le_div_iff₀ (by positivity) hNr]; nlinarith only [hM_real]
    have hx_le : x ≤ 4 / 9 := by
      dsimp only [x]; rw [div_le_div_iff₀ hNr (by norm_num)]
      linarith only [(by exact_mod_cast hM_le_N : (M : ℝ) ≤ ((4 * N') / 9 : ℕ)),
        (by exact_mod_cast Nat.div_mul_le_self (4 * N') 9 : (((4 * N') / 9 : ℕ) : ℝ) * 9 ≤ 4 * N')]
    have hx0_nonneg : 0 ≤ x₀ := by
      dsimp only [x₀]; have hN5R : (5 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN5
      rw [sub_nonneg, div_le_div_iff₀ (by linarith only [hN5R]) (by norm_num)]; linarith only [hN5R]
    have hscaled : x - π ^ 2 / 3 * (x + 1 / (2 * (N' : ℝ))) ^ 3 + π ^ 4 / 20 * x ^ 5 ≤
        (1 : ℝ) / (N' : ℝ) * ((M : ℝ) - (π / (N' : ℝ)) ^ 2 * (((M : ℝ) + 1 / 2) ^ 3 / 3) +
          (π / (N' : ℝ)) ^ 4 / 4 * ((M : ℝ) ^ 5 / 5)) := by
      dsimp only [x]; field_simp [hNr.ne']; ring_nf; exact le_rfl
    have herr_le : (x + 1 / (2 * (N' : ℝ))) ^ 3 - x ^ 3 ≤
        1 / (3 * (N' : ℝ)) + 1 / (3 * (N' : ℝ) ^ 2) + 1 / (8 * (N' : ℝ) ^ 3) := by
      rw [show (x + 1 / (2 * (N' : ℝ))) ^ 3 - x ^ 3 =
        3 / 2 * x ^ 2 / (N' : ℝ) + 3 / 4 * x / (N' : ℝ) ^ 2 + 1 / (8 * (N' : ℝ) ^ 3) by
        field_simp [hNr.ne']; ring]
      have hx2 : 3 / 2 * x ^ 2 ≤ 1 / 3 := by nlinarith only [le_trans hx0_nonneg hx_ge, hx_le]
      have hx1 : 3 / 4 * x ≤ 1 / 3 := by linarith only [hx_le]
      have h1 : 3 / 2 * x ^ 2 / (N' : ℝ) ≤ 1 / (3 * (N' : ℝ)) := by
        rw [div_le_div_iff₀ hNr (by positivity)]; nlinarith only [hx2, hNr]
      have h2 : 3 / 4 * x / (N' : ℝ) ^ 2 ≤ 1 / (3 * (N' : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hx1, hNr]
      linarith only [h1, h2]
    have hfinal_num := p_eq_two_numeric_check hN35
    dsimp only at hfinal_num
    have h1' := mul_le_mul_of_nonneg_left hscaled (by norm_num : (0 : ℝ) ≤ 4)
    rw [← mul_assoc, show (4 : ℝ) * (1 / (N' : ℝ)) = 4 / (N' : ℝ) by ring] at h1'
    have h1 := le_trans h1'
      (mul_le_mul_of_nonneg_left hsum_poly (by positivity : (0 : ℝ) ≤ 4 / (N' : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 4 / (N' : ℝ))
    have hpi_err := mul_le_mul_of_nonneg_left herr_le (by positivity : 0 ≤ π ^ 2 / 3)
    have hg_mono := gPoly_mono hx_ge
    dsimp only [x₀] at h1 h2 hpi_err hg_mono hfinal_num
    linarith only [h1, h2, hg_mono, hpi_err, hfinal_num]
  · have hdec : 8107 * N' ≤ 20000 + 4 * sumCosSqNat N' r' := by
      have h1 := (allLt_eq_true.mp checkCase1Small_all) N' (by omega)
      have h2 := (allLt_eq_true.mp h1) r' (by omega)
      simpa [show 5 ≤ N' ∧ 2 ≤ r' ∧ 2 * r' < N' ∧ N' - r' < 2 * r' from ⟨hN5, hr, hN, hlo⟩]
        using h2
    have hdecR : (8107 : ℝ) / 10000 ≤
        2 / (N' : ℝ) + 4 / (N' : ℝ) * ∑ a ∈ Finset.Ico 1 r', (cosSqNat a N' : ℝ) / 10000 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [← Nat.cast_sum, ← sumCosSqNat_eq]
      have h1 : (8107 : ℝ) * (N' : ℝ) ≤ 20000 + 4 * (sumCosSqNat N' r' : ℝ) := by
        exact_mod_cast hdec
      have hfac : (2 / (N' : ℝ) + 4 / (N' : ℝ) * ((sumCosSqNat N' r' : ℝ) / 10000)) *
          (10000 * (N' : ℝ)) = 20000 + 4 * (sumCosSqNat N' r' : ℝ) := by
        field_simp [hNr.ne']; ring
      rw [← hfac] at h1
      have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 10000 * (N' : ℝ))
      rwa [show (8107 : ℝ) * (N' : ℝ) / (10000 * (N' : ℝ)) = 8107 / 10000 by field_simp [hNr.ne'],
        mul_div_cancel_right₀ _ (by positivity)] at hdiv
    have hsum_le : ∑ a ∈ Finset.Ico 1 r', (cosSqNat a N' : ℝ) / 10000 ≤
        ∑ a ∈ Finset.Ico 1 r', Real.cos (π * (a : ℝ) / (N' : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun a _ ↦ cosSqNat_le_cos_sq (by omega)
    have htarget : 8 / π ^ 2 ≤ (8107 : ℝ) / 10000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lo]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 4 / (N' : ℝ))
    linarith only [htarget, hdecR, hmul]

/-! ### Case 2: `3 ≤ p` and `r' = 2` -/

private lemma periodFinding_trig_sum_ge_r_eq_two {N' p : ℕ} (hN : 4 < N') (hp : 3 ≤ p)
    (hlo : N' - 2 < 2 * p) (hhi : 2 * p < N' + 2) :
    8 / π ^ 2 ≤ trigSum N' 2 p := by
  dsimp only [trigSum]
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton]
  simp only [Nat.cast_one, mul_one]
  have hN5 : (5 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (by omega : 5 ≤ N')
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N' : ℝ) := by linarith only [hN5]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hdiff : |(2 : ℝ) * (p : ℝ) - (N' : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1 : (N' : ℝ) - 1 ≤ 2 * (p : ℝ) := by
      have h1' : ((N' - 1 : ℕ) : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N' - 1 ≤ 2 * p)
      rw [Nat.cast_sub (by omega : 1 ≤ N'), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1'
      exact h1'
    have h2 : 2 * (p : ℝ) ≤ (N' : ℝ) + 1 := by exact_mod_cast (by omega : 2 * p ≤ N' + 1)
    constructor <;> linarith only [h1, h2]
  let ε : ℝ := (2 * (p : ℝ) - (N' : ℝ)) / (N' : ℝ)
  have hε_abs : |ε| ≤ 1 / (N' : ℝ) := by
    dsimp only [ε]
    rw [abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right hdiff hN_pos.le
  have hε_le : |ε| ≤ 1 / 5 := le_trans hε_abs (by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    linarith only [hN5])
  have hε_bounds : -(1 / 5 : ℝ) ≤ ε ∧ ε ≤ 1 / 5 := abs_le.mp hε_le
  have hcos_eq :
      Real.sin (π * (p : ℝ) / (N' : ℝ)) = Real.cos (π * ε / 2) := by
    have harg : π * (p : ℝ) / (N' : ℝ) = π * ε / 2 + π / 2 := by
      dsimp only [ε]
      field_simp [hN_pos.ne']
      ring
    rw [harg, Real.sin_add_pi_div_two]
  have hsin_num : (0.95 : ℝ) ≤ Real.sin (π * (p : ℝ) / (N' : ℝ)) := by
    rw [hcos_eq]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π * ε / 2)
    have hsq : (π * ε / 2) ^ 2 ≤ (3.1416 / 10) ^ 2 := by
      have habs : |π * ε / 2| ≤ 3.1416 / 10 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith only [Real.pi_pos, hpi_hi, hε_le]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith only [h1, hsq]
  have hsin_den : Real.sin (π / (N' : ℝ)) ^ 2 ≤ (π / (N' : ℝ)) ^ 2 :=
    Real.sin_sq_le_sq
  have hsin_den_pos : 0 < Real.sin (π / (N' : ℝ)) ^ 2 := by
    have harg_pos : 0 < π / (N' : ℝ) := by positivity
    have harg_lt : π / (N' : ℝ) < π := by
      rw [div_lt_iff₀ hN_pos]
      nlinarith only [Real.pi_pos, hN5]
    exact sq_pos_of_ne_zero (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  have hterm :
      (0.95 : ℝ) ^ 2 / (π / (N' : ℝ)) ^ 2 ≤
        Real.sin (π * (p : ℝ) / (N' : ℝ)) ^ 2 / Real.sin (π / (N' : ℝ)) ^ 2 := by
    refine div_le_div₀ (by positivity) ?_ hsin_den_pos hsin_den
    exact pow_le_pow_left₀ (by norm_num) hsin_num 2
  have hNp_ge : 2 * (1 - ε) ≤ (N' : ℝ) / (p : ℝ) := by
    have hp_eq : (p : ℝ) = (N' : ℝ) * (1 + ε) / 2 := by
      dsimp only [ε]
      field_simp [hN_pos.ne']
      ring
    have h1ε_pos : 0 < 1 + ε := by linarith only [hε_bounds.1]
    rw [hp_eq, div_div_eq_mul_div, mul_div_mul_left _ _ hN_pos.ne', le_div_iff₀ h1ε_pos]
    nlinarith only [sq_nonneg ε]
  have hpN_eq : (p : ℝ) / (N' : ℝ) = 1 / 2 + ε / 2 := by
    dsimp only [ε]
    field_simp [hN_pos.ne']
    ring
  have hsimp :
      (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) * ((0.95 : ℝ) ^ 2 / (π / (N' : ℝ)) ^ 2) =
        2 * (0.95 : ℝ) ^ 2 / π ^ 2 * ((N' : ℝ) / (p : ℝ)) := by
    field_simp [hp_pos.ne', hN_pos.ne', Real.pi_ne_zero]
  have hrhs_ge :
      1 / 2 + ε / 2 + 4 * (0.95 : ℝ) ^ 2 / π ^ 2 * (1 - ε) ≤
        (p : ℝ) / (N' : ℝ) +
          (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) *
            (Real.sin (π * (p : ℝ) / (N' : ℝ)) ^ 2 / Real.sin (π / (N' : ℝ)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hterm
      (by positivity : (0 : ℝ) ≤ 2 / ((p : ℝ) * (N' : ℝ)))
    rw [hsimp] at hmul
    have h2 :
        4 * (0.95 : ℝ) ^ 2 / π ^ 2 * (1 - ε) ≤
          2 * (0.95 : ℝ) ^ 2 / π ^ 2 * ((N' : ℝ) / (p : ℝ)) := by
      have hc : 0 ≤ 2 * (0.95 : ℝ) ^ 2 / π ^ 2 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hNp_ge hc
      linarith only [hmul2, show 2 * (0.95 : ℝ) ^ 2 / π ^ 2 * (2 * (1 - ε)) =
        4 * (0.95 : ℝ) ^ 2 / π ^ 2 * (1 - ε) by ring]
    linarith only [hpN_eq, hmul, h2]
  have hpi_sq_gt : (9.869 : ℝ) ≤ π ^ 2 := by nlinarith only [hpi_lo]
  have hpi_sq_lt : π ^ 2 ≤ (9.87 : ℝ) := by nlinarith only [hpi_hi, hpi_lo]
  have hnum_pi : 8 ≤ (1 / 2 + ε / 2) * π ^ 2 + 4 * (0.95 : ℝ) ^ 2 * (1 - ε) := by
    nlinarith only [hpi_sq_gt, hpi_sq_lt, hε_bounds.1, hε_bounds.2]
  have hnum : 8 / π ^ 2 ≤ 1 / 2 + ε / 2 + 4 * (0.95 : ℝ) ^ 2 / π ^ 2 * (1 - ε) := by
    rw [div_le_iff₀ (pow_pos Real.pi_pos 2)]
    linarith only [hnum_pi, show (1 / 2 + ε / 2 + 4 * (0.95 : ℝ) ^ 2 / π ^ 2 * (1 - ε)) * π ^ 2 =
      (1 / 2 + ε / 2) * π ^ 2 + 4 * (0.95 : ℝ) ^ 2 * (1 - ε) by
      field_simp [Real.pi_ne_zero]]
  exact le_trans hnum hrhs_ge

private lemma trig_sum_den_le {N' r' p : ℕ} (hN : 2 * r' < N') (hp0 : 0 < p) :
    let h : ℝ := (p : ℝ) / (N' : ℝ)
    h + 2 * h * ∑ a ∈ Finset.Ico 1 r',
        (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 ≤
      trigSum N' r' p := by
  intro h
  dsimp only [trigSum]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hN_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_le : ∀ a ∈ Finset.Ico 1 r',
      (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 ≤
        (1 / (p : ℝ) ^ 2) *
          (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
            Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2) := fun a ha ↦ by
    rw [Finset.mem_Ico] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg_pos : 0 < π * (a : ℝ) / (N' : ℝ) := by positivity
    have harg_lt : π * (a : ℝ) / (N' : ℝ) < π / 2 := by
      rw [div_lt_div_iff₀ hN_pos (by positivity)]
      have har : (2 : ℝ) * (a : ℝ) < (N' : ℝ) := by exact_mod_cast (by omega : 2 * a < N')
      nlinarith only [Real.pi_pos, har]
    have hsin_pos : 0 < Real.sin (π * (a : ℝ) / (N' : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    have hrew :
        (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 =
          (1 / (p : ℝ) ^ 2) *
            (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
              (π * (a : ℝ) / (N' : ℝ)) ^ 2) := by
      dsimp only [h]
      field_simp [Real.pi_ne_zero, ha_pos.ne', hp_pos.ne', hN_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hsin_pos) Real.sin_sq_le_sq)
      (by positivity)
  have hsum_den := Finset.sum_le_sum hden_le
  rw [← Finset.mul_sum] at hsum_den
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have h2 : 2 * h * (1 / (p : ℝ) ^ 2) = (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) := by
    dsimp only [h]; field_simp [hp_pos.ne', hN_pos.ne']
  have h1 :
      2 * h * ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 ≤
        2 * h * ((1 / (p : ℝ) ^ 2) *
          ∑ a ∈ Finset.Ico 1 r',
            Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
              Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_den (by positivity)
  rw [← mul_assoc, h2] at h1
  dsimp only [h] at h1 ⊢
  linarith only [h1]

/-! ### Case 3: `3 ≤ p` and `3 ≤ r' ≤ 23` (integer fixed-point interval partition via `decide`) -/

private def phiNat (T : ℕ) : ℕ :=
  if T ≤ 5000 then
    let x := (31416 * T + 9999) / 10000
    let v := (x * x + 59999) / 60000
    if 10000 ≤ v then 0 else ((10000 - v) * (10000 - v)) / 10000
  else if T ≤ 10000 then
    let u := 10000 - T
    let poly := u * (10000 ^ 3 + u * 10000 ^ 2 + u ^ 2 * 10000 + u ^ 3) / 10000 ^ 3
    let q := (20000 * poly) / 31416
    min ((q * q) / 10000) 3465
  else 0

private def sumPhiNat (h1N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 => phiNat ((k + 1) * h1N) + sumPhiNat h1N (k + 1)

private lemma sumPhiNat_eq (h1N k : ℕ) :
    sumPhiNat h1N k = ∑ a ∈ Finset.Ico 1 k, phiNat (a * h1N) := by
  induction k with
  | zero => simp [sumPhiNat]
  | succ m ih =>
    rcases m with _ | m
    · simp [sumPhiNat]
    · rw [sumPhiNat, ih, add_comm, ← Finset.sum_Ico_succ_top (Nat.succ_pos m)]

private def checkSmallR (k : ℕ) : Bool :=
  let den := 4 * k * (2 * k + 1) * 44
  let loNum := 3 * (2 * k + 1) * 44
  let diffNum := 6 * k + 1
  allLt (fun i ↦
    let h0N := ((loNum + i * diffNum) * 10000) / den
    let h1N := ((loNum + (i + 1) * diffNum) * 10000 + den - 1) / den
    decide (8107 * 10000 ≤ h0N * (10000 + 2 * sumPhiNat h1N k))) 44

private lemma checkSmallR_all :
    allLt (fun k ↦ if k < 3 then true else checkSmallR k) 24 = true := by decide

private noncomputable def phiReal (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then
    (1 - (π * t) ^ 2 / 6) ^ 2
  else if t ≤ 1 then
    let u := 1 - t
    let cap := (1 - (π * (1 / 2)) ^ 2 / 6) ^ 2
    min ((2 / π * (u * (1 + u + u ^ 2 + u ^ 3))) ^ 2) cap
  else 0

private lemma phiReal_antitone : AntitoneOn phiReal (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [Set.mem_Ici] at ht₁ ht₂
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hcap_nonneg : 0 ≤ (1 - (π * (1 / 2)) ^ 2 / 6) ^ 2 := sq_nonneg _
  dsimp only [phiReal]
  by_cases h1 : t₁ ≤ 1 / 2
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t₂ ≤ 1 / 2
    · simp only [h2, ↓reduceIte]
      have h2a : 0 ≤ 1 - (π * t₂) ^ 2 / 6 := by
        have := pow_le_pow_left₀ (by positivity) (by nlinarith : π * t₂ ≤ 3.1416 / 2) 2
        nlinarith
      have hsq : (π * t₁) ^ 2 ≤ (π * t₂) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
      exact pow_le_pow_left₀ h2a (by linarith) 2
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t₂ ≤ 1
      · simp only [h3, ↓reduceIte]
        have hsq : (π * t₁) ^ 2 ≤ (π * (1 / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
        have h1c_nonneg : 0 ≤ 1 - (π * (1 / 2)) ^ 2 / 6 := by
          have := pow_le_pow_left₀ (by positivity) (by nlinarith : π * (1 / 2 : ℝ) ≤ 3.1416 / 2) 2
          nlinarith
        exact le_trans (min_le_right _ _) (pow_le_pow_left₀ h1c_nonneg (by linarith) 2)
      · simp only [h3, ↓reduceIte]; exact sq_nonneg _
  · have h2 : ¬ (t₂ ≤ 1 / 2) := fun h ↦ h1 (le_trans hle h)
    simp only [h1, h2, ↓reduceIte]
    by_cases h3 : t₁ ≤ 1
    · simp only [h3, ↓reduceIte]
      by_cases h4 : t₂ ≤ 1
      · simp only [h4, ↓reduceIte]
        refine min_le_min_right _ ?_
        have hu1 : 0 ≤ 1 - t₂ := by linarith
        have hu_le : 1 - t₂ ≤ 1 - t₁ := by linarith
        have hpoly :
            (1 - t₂) * (1 + (1 - t₂) + (1 - t₂) ^ 2 + (1 - t₂) ^ 3) ≤
              (1 - t₁) * (1 + (1 - t₁) + (1 - t₁) ^ 2 + (1 - t₁) ^ 3) := by
          have h2p := pow_le_pow_left₀ hu1 hu_le 2
          have h3p := pow_le_pow_left₀ hu1 hu_le 3
          exact mul_le_mul hu_le (by linarith) (by positivity) (by linarith)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (by positivity)) 2
      · simp only [h4, ↓reduceIte]; exact le_min (sq_nonneg _) hcap_nonneg
    · have h4 : ¬ (t₂ ≤ 1) := fun h ↦ h3 (le_trans hle h)
      simp only [h3, h4, ↓reduceIte, le_refl]

private lemma phiReal_le_sinc_sq {t : ℝ} (ht : 0 < t) :
    phiReal t ≤ (Real.sin (π * t) / (π * t)) ^ 2 := by
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  dsimp only [phiReal]
  split_ifs with h1 h2
  · have hy_pos : 0 < π * t := by positivity
    have hsin_ge := Real.sin_ge_sub_cube hy_pos.le
    have hdiv : 1 - (π * t) ^ 2 / 6 ≤ Real.sin (π * t) / (π * t) := by
      rw [le_div_iff₀ hy_pos]
      linarith [show (1 - (π * t) ^ 2 / 6) * (π * t) = π * t - (π * t) ^ 3 / 6 by ring]
    have hlhs_nonneg : 0 ≤ 1 - (π * t) ^ 2 / 6 := by
      have : (π * t) ^ 2 ≤ (3.1416 / 2) ^ 2 := pow_le_pow_left₀ hy_pos.le (by nlinarith) 2
      nlinarith
    exact pow_le_pow_left₀ hlhs_nonneg hdiv 2
  · have hu_nonneg : 0 ≤ 1 - t := by linarith
    have hjor := Real.mul_le_sin (x := π * (1 - t)) (by positivity) (by nlinarith [Real.pi_pos])
    rw [mul_sub, mul_one, Real.sin_pi_sub] at hjor
    have h2 : 2 * (1 - t) ≤ Real.sin (π * t) := by
      have : 2 / π * (π * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
      linarith
    have hgeom : (1 - t) * (1 + (1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t ≤ 1 - t := by
      have hid : (1 - t) * (1 + (1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t =
          (1 - t) * (1 - (1 - t) ^ 4) := by ring
      rw [hid]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (pow_nonneg hu_nonneg 4)) hu_nonneg
    have hdiv :
        2 / π * ((1 - t) * (1 + (1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3)) ≤
          Real.sin (π * t) / (π * t) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul :
          2 / π * ((1 - t) * (1 + (1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3)) * (π * t) =
            2 * ((1 - t) * (1 + (1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t) := by
        field_simp [Real.pi_ne_zero]
      rw [hmul]; linarith
    exact le_trans (min_le_left _ _) (pow_le_pow_left₀ (by positivity) hdiv 2)
  · exact sq_nonneg _

private lemma phiNat_le_phiReal (T : ℕ) :
    ((phiNat T : ℝ) / 10000) ≤ phiReal ((T : ℝ) / 10000) := by
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  dsimp only [phiNat, phiReal]
  by_cases h5 : T ≤ 5000
  · have hhalf : (T : ℝ) / 10000 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      exact_mod_cast (by omega : T * 2 ≤ 10000)
    simp only [h5, hhalf, ↓reduceIte]
    set x := (31416 * T + 9999) / 10000
    set v := (x * x + 59999) / 60000
    have hx_ge : (3.1416 : ℝ) * ((T : ℝ) / 10000) ≤ (x : ℝ) / 10000 := by
      have h1 := nat_le_ceil_div (31416 * T) 10000 (by norm_num)
      have h2 : (31416 * T + 10000 - 1) / 10000 = x := rfl
      rw [h2] at h1; push_cast at h1; linarith
    have hv_ge : (π * ((T : ℝ) / 10000)) ^ 2 / 6 ≤ (v : ℝ) / 10000 := by
      have hpi_le : π * ((T : ℝ) / 10000) ≤ (x : ℝ) / 10000 :=
        le_trans (mul_le_mul_of_nonneg_right hpi_hi.le (by positivity)) hx_ge
      have hsq := pow_le_pow_left₀ (by positivity) hpi_le 2
      have hv1 := nat_le_ceil_div (x * x) 60000 (by norm_num)
      have hv2 : (x * x + 60000 - 1) / 60000 = v := rfl
      rw [hv2] at hv1; push_cast at hv1; nlinarith
    by_cases hv : 10000 ≤ v
    · simp only [hv, ↓reduceIte, Nat.cast_zero, zero_div]; exact sq_nonneg _
    · simp only [hv, ↓reduceIte]
      have h1 : (((10000 - v) * (10000 - v) / 10000 : ℕ) : ℝ) / 10000 ≤
          ((1 - (v : ℝ) / 10000) ^ 2) := by
        have hfl := nat_floor_div_le ((10000 - v) * (10000 - v)) 10000 (by norm_num)
        push_cast [Nat.cast_sub (by omega : v ≤ 10000)] at hfl ⊢; linarith
      have h2 : 0 ≤ 1 - (v : ℝ) / 10000 := by
        have : (v : ℝ) ≤ 10000 := by exact_mod_cast (by omega : v ≤ 10000)
        linarith
      exact le_trans h1 (pow_le_pow_left₀ h2 (by linarith) 2)
  · have hhalf : ¬ ((T : ℝ) / 10000 ≤ 1 / 2) := by
      rw [not_le, lt_div_iff₀ (by norm_num)]
      have : (5001 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 5001 ≤ T)
      linarith
    simp only [h5, hhalf, ↓reduceIte]
    by_cases h10 : T ≤ 10000
    · have hone : (T : ℝ) / 10000 ≤ 1 := by
        rw [div_le_one (by norm_num)]; exact_mod_cast h10
      simp only [h10, hone, ↓reduceIte]
      set u := 10000 - T
      set poly := u * (10000 ^ 3 + u * 10000 ^ 2 + u ^ 2 * 10000 + u ^ 3) / 10000 ^ 3
      set q := (20000 * poly) / 31416
      have hu_eq : 1 - (T : ℝ) / 10000 = (u : ℝ) / 10000 := by
        rw [Nat.cast_sub h10]; push_cast; ring
      have hpoly_le :
          (poly : ℝ) / 10000 ≤ (1 - (T : ℝ) / 10000) *
            (1 + (1 - (T : ℝ) / 10000) + (1 - (T : ℝ) / 10000) ^ 2 +
              (1 - (T : ℝ) / 10000) ^ 3) := by
        have hfl := nat_floor_div_le
          (u * (10000 ^ 3 + u * 10000 ^ 2 + u ^ 2 * 10000 + u ^ 3)) (10000 ^ 3) (by positivity)
        have hfl' : (poly : ℝ) ≤ (u : ℝ) * (10000 ^ 3 + (u : ℝ) * 10000 ^ 2 +
            (u : ℝ) ^ 2 * 10000 + (u : ℝ) ^ 3) / 10000 ^ 3 := by
          norm_num at hfl ⊢; exact hfl
        rw [hu_eq]
        have heq : (u : ℝ) / 10000 * (1 + (u : ℝ) / 10000 + ((u : ℝ) / 10000) ^ 2 +
            ((u : ℝ) / 10000) ^ 3) =
            ((u : ℝ) * (10000 ^ 3 + (u : ℝ) * 10000 ^ 2 + (u : ℝ) ^ 2 * 10000 +
              (u : ℝ) ^ 3) / 10000 ^ 3) / 10000 := by ring
        rw [heq]; exact div_le_div_of_nonneg_right hfl' (by norm_num)
      have hq_le :
          (q : ℝ) / 10000 ≤ 2 / π * ((1 - (T : ℝ) / 10000) *
            (1 + (1 - (T : ℝ) / 10000) + (1 - (T : ℝ) / 10000) ^ 2 +
              (1 - (T : ℝ) / 10000) ^ 3)) := by
        have hfl := nat_floor_div_le (20000 * poly) 31416 (by norm_num)
        have hpi : 2 / (3.1416 : ℝ) ≤ 2 / π :=
          div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
        have hmul := mul_le_mul hpi hpoly_le (by positivity) (by positivity)
        have hq' : (q : ℝ) / 10000 ≤ 2 / (3.1416 : ℝ) * ((poly : ℝ) / 10000) := by
          push_cast at hfl ⊢; linarith only [hfl]
        exact le_trans hq' hmul
      rw [Nat.cast_min]
      refine le_min ?_ ?_
      · have hmin1 : min (((q * q / 10000 : ℕ) : ℝ)) (3465 : ℝ) / 10000 ≤
            (((q * q / 10000 : ℕ) : ℝ)) / 10000 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hfl := nat_floor_div_le (q * q) 10000 (by norm_num)
        norm_num at hfl
        have hdiv := div_le_div_of_nonneg_right hfl (by norm_num : (0 : ℝ) ≤ 10000)
        rw [show (q : ℝ) * (q : ℝ) / 10000 / 10000 = ((q : ℝ) / 10000) ^ 2 by ring]
          at hdiv
        exact le_trans hmin1 (le_trans hdiv (pow_le_pow_left₀ (by positivity) hq_le 2))
      · have hmin2 : min (((q * q / 10000 : ℕ) : ℝ)) (3465 : ℝ) / 10000 ≤ (3465 : ℝ) / 10000 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        have hsq := pow_le_pow_left₀ (by positivity)
          (by nlinarith only [Real.pi_pos, hpi_hi] : π * (1 / 2 : ℝ) ≤ 3.1416 / 2) 2
        have h2 := pow_le_pow_left₀ (by norm_num)
          (by nlinarith only [hsq] : (0.58875 : ℝ) ≤ 1 - (π * (1 / 2 : ℝ)) ^ 2 / 6) 2
        linarith only [hmin2, h2]
    · have hone : ¬ ((T : ℝ) / 10000 ≤ 1) := by
        rw [not_le, one_lt_div (by norm_num)]; exact_mod_cast (by omega : 10000 < T)
      simp only [h10, hone, ↓reduceIte, Nat.cast_zero, zero_div, le_refl]

private lemma periodFinding_trig_sum_ge_small_r {N' r' p : ℕ} (hr3 : 3 ≤ r') (hr23 : r' ≤ 23)
    (hN : 2 * r' < N') (hp : 3 ≤ p) (hlo : N' - r' < p * r') (hhi : p * r' < N' + r') :
    8 / π ^ 2 ≤ trigSum N' r' p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := (p : ℝ) / (N' : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let den : ℕ := 4 * r' * (2 * r' + 1) * 44
  let loNum : ℕ := 3 * (2 * r' + 1) * 44
  let diffNum : ℕ := 6 * r' + 1
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  have hh_lo : (loNum : ℝ) / (den : ℝ) ≤ h := by
    dsimp only [h, loNum, den]; rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hmul : 3 * N' ≤ 4 * r' * p := by
      by_cases hN4 : N' < 4 * r'
      · nlinarith only [hp, hN4]
      · push Not at hN4
        nlinarith only [(by omega : N' - r' + 1 ≤ p * r'), (by omega : 3 * N' ≤ 4 * (N' - r'))]
    exact_mod_cast (by nlinarith : 3 * (2 * r' + 1) * 44 * N' ≤ p * (4 * r' * (2 * r' + 1) * 44))
  have hh_hi : h ≤ ((loNum + 44 * diffNum : ℕ) : ℝ) / (den : ℝ) := by
    dsimp only [h, loNum, diffNum, den]; rw [div_le_div_iff₀ hN_pos (by positivity)]
    have hid : 3 * (2 * r' + 1) * 44 + 44 * (6 * r' + 1) = 44 * (12 * r' + 4) := by ring
    have h1 : p * (4 * r' * (2 * r' + 1) * 44) ≤ (N' + r') * (4 * (2 * r' + 1) * 44) := by
      have : p * (4 * r' * (2 * r' + 1) * 44) = (p * r') * (4 * (2 * r' + 1) * 44) := by ring
      nlinarith only [this, (by omega : p * r' ≤ N' + r')]
    have h2 : (N' + r') * (4 * (2 * r' + 1) * 44) ≤ N' * (44 * (12 * r' + 4)) := by
      nlinarith only [(by omega : 2 * r' + 1 ≤ N')]
    rw [hid]; exact_mod_cast le_trans h1 (by linarith only [h2])
  have hcheck : checkSmallR r' = true := by
    have h := (allLt_eq_true.mp checkSmallR_all) r' (by omega)
    simpa [show ¬ (r' < 3) by omega] using h
  have hidx_exists : ∃ i < 44,
      ((loNum + i * diffNum : ℕ) : ℝ) / (den : ℝ) ≤ h ∧
        h ≤ ((loNum + (i + 1) * diffNum : ℕ) : ℝ) / (den : ℝ) := by
    have hdiff_pos : (0 : ℝ) < (diffNum : ℝ) := by dsimp only [diffNum]; positivity
    have hdenR_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    let q : ℝ := (h * (den : ℝ) - (loNum : ℝ)) / (diffNum : ℝ)
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hdenR_pos).mp hh_lo)) hdiff_pos.le
    let idx := min 43 ⌊q⌋₊
    refine ⟨idx, by omega, ?_, ?_⟩
    · have hidx_le : (idx : ℝ) ≤ q :=
        le_trans (by exact_mod_cast min_le_right 43 ⌊q⌋₊) (Nat.floor_le hq0)
      rw [div_le_iff₀ hdenR_pos]
      have hdiv := (le_div_iff₀ hdiff_pos).mp hidx_le
      push_cast; linarith only [hdiv]
    · by_cases h43 : ⌊q⌋₊ ≤ 43
      · have hidx_eq : idx = ⌊q⌋₊ := min_eq_right h43
        have hlt : q < ((idx + 1 : ℕ) : ℝ) := by rw [hidx_eq]; exact Nat.lt_succ_floor q
        rw [le_div_iff₀ hdenR_pos]
        have hdiv := (div_lt_iff₀ hdiff_pos).mp hlt
        push_cast at hdiv ⊢; linarith only [hdiv]
      · rw [show idx = 43 from min_eq_left (by omega)]
        simpa [show (43 + 1) * diffNum = 44 * diffNum by ring] using hh_hi
  obtain ⟨i, hi_mem, hi_lo, hi_hi⟩ := hidx_exists
  let h0N : ℕ := ((loNum + i * diffNum) * 10000) / den
  let h1N : ℕ := ((loNum + (i + 1) * diffNum) * 10000 + den - 1) / den
  have hdec : 8107 * 10000 ≤ h0N * (10000 + 2 * ∑ a ∈ Finset.Ico 1 r', phiNat (a * h1N)) := by
    have := (allLt_eq_true.mp hcheck) i hi_mem
    rw [← sumPhiNat_eq]; simpa [checkSmallR, den, loNum, diffNum, h0N, h1N] using this
  have hdecR :
      (8107 : ℝ) / 10000 ≤
        ((h0N : ℝ) / 10000) *
          (1 + 2 * ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000)) := by
    have h1 : (8107 * 10000 : ℝ) ≤
        (h0N : ℝ) * (10000 + 2 * ∑ a ∈ Finset.Ico 1 r', (phiNat (a * h1N) : ℝ)) := by
      exact_mod_cast hdec
    have hfac : ((h0N : ℝ) / 10000) *
        (1 + 2 * ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000)) * (10000 * 10000) =
        (h0N : ℝ) * (10000 + 2 * ∑ a ∈ Finset.Ico 1 r', (phiNat (a * h1N) : ℝ)) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring
    nlinarith only [h1, hfac]
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have htarget_le : 8 / π ^ 2 ≤ (8107 : ℝ) / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpi_lo]
  have hh0_le_h : (h0N : ℝ) / 10000 ≤ h := by
    have hfl := nat_floor_div_le ((loNum + i * diffNum) * 10000) den hden_pos
    have hden_ne : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hfl' : (h0N : ℝ) / 10000 ≤ ((loNum + i * diffNum : ℕ) : ℝ) / (den : ℝ) := by
      dsimp only [h0N]; push_cast at hfl ⊢
      calc ((loNum + i * diffNum) * 10000 / den : ℕ) / (10000 : ℝ)
          ≤ ((loNum + i * diffNum : ℝ) * 10000 / (den : ℝ)) / 10000 :=
            div_le_div_of_nonneg_right hfl (by norm_num)
        _ = (loNum + i * diffNum : ℝ) / (den : ℝ) := by field_simp [hden_ne]
    exact le_trans hfl' hi_lo
  have hh_le_h1 : h ≤ (h1N : ℝ) / 10000 := by
    have hcl := nat_le_ceil_div ((loNum + (i + 1) * diffNum) * 10000) den hden_pos
    have hden_ne : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hcl' : ((loNum + (i + 1) * diffNum : ℕ) : ℝ) / (den : ℝ) ≤ (h1N : ℝ) / 10000 := by
      dsimp only [h1N]; push_cast at hcl ⊢
      calc (loNum + (i + 1) * diffNum : ℝ) / (den : ℝ)
          = ((loNum + (i + 1) * diffNum : ℝ) * 10000 / (den : ℝ)) / 10000 := by
            field_simp [hden_ne]
        _ ≤ (((loNum + (i + 1) * diffNum) * 10000 + den - 1) / den : ℕ) / (10000 : ℝ) :=
            div_le_div_of_nonneg_right hcl (by norm_num)
    exact le_trans hi_hi hcl'
  have hsum_le :
      ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000) ≤
        ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := phiNat_le_phiReal (a * h1N)
    have h2 : phiReal (((a * h1N : ℕ) : ℝ) / 10000) ≤ phiReal ((a : ℝ) * h) := by
      refine phiReal_antitone (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) ?_
      rw [Nat.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hh_le_h1 ha_pos.le
    have h3 := phiReal_le_sinc_sq (mul_pos ha_pos hh_pos)
    have harg1 : π * ((a : ℝ) * h) = π * (p : ℝ) * (a : ℝ) / (N' : ℝ) := by dsimp only [h]; ring
    have harg2 : π * ((a : ℝ) * h) = π * (a : ℝ) * h := by ring
    have hsin_eq : Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h)) =
        Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h) := by
      rw [show Real.sin (π * ((a : ℝ) * h)) = Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) by
        rw [harg1], harg2]
    rw [hsin_eq] at h3
    exact le_trans h1 (le_trans h2 h3)
  have hsin_den_le :
      h + 2 * h * ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 ≤
        trigSum N' r' p :=
    trig_sum_den_le hN (by omega : 0 < p)
  have hsum_nonneg : 0 ≤ 1 + 2 * ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000) := by
    have : 0 ≤ ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith only [this]
  have hmid :
      ((h0N : ℝ) / 10000) *
          (1 + 2 * ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000)) ≤
        h + 2 * h * ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hh0_le_h hsum_nonneg
    have h2 :
        h * (1 + 2 * ∑ a ∈ Finset.Ico 1 r', ((phiNat (a * h1N) : ℝ) / 10000)) ≤
          h * (1 + 2 * ∑ a ∈ Finset.Ico 1 r',
            (Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) / (π * (a : ℝ) * h)) ^ 2) := by gcongr
    linarith only [le_trans h1 h2]
  exact le_trans htarget_le (le_trans hdecR (le_trans hmid hsin_den_le))

/-! ### Case 4: `3 ≤ p` and `24 ≤ r'` (polynomial telescoping) -/

private noncomputable def PPoly (t : ℝ) : ℝ :=
  1 - π ^ 2 / 3 * t ^ 2 + π ^ 4 / 36 * t ^ 4

private noncomputable def FPPoly (t : ℝ) : ℝ :=
  t - π ^ 2 / 9 * t ^ 3 + π ^ 4 / 180 * t ^ 5

private noncomputable def QPoly (u : ℝ) : ℝ :=
  4 / π ^ 2 * (u + u ^ 2 + u ^ 3) ^ 2

private noncomputable def FQPoly (u : ℝ) : ℝ :=
  4 / π ^ 2 * (u ^ 3 / 3 + u ^ 4 / 2 + 3 * u ^ 5 / 5 + u ^ 6 / 3 + u ^ 7 / 7)

private lemma PPoly_eq_sq (t : ℝ) : PPoly t = (1 - (π * t) ^ 2 / 6) ^ 2 := by
  dsimp only [PPoly]
  ring

private lemma PPoly_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    PPoly y ≤ PPoly x := by
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [PPoly_eq_sq, PPoly_eq_sq]
  have hy_nonneg : 0 ≤ 1 - (π * y) ^ 2 / 6 := by
    have : (π * y) ^ 2 ≤ (3.1416 / 2) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith [Real.pi_pos]) (by nlinarith) 2
    nlinarith
  have hsub : 1 - (π * y) ^ 2 / 6 ≤ 1 - (π * x) ^ 2 / 6 := by
    have hsq : (π * x) ^ 2 ≤ (π * y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
    linarith
  exact pow_le_pow_left₀ hy_nonneg hsub 2

private lemma QPoly_monotone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    QPoly x ≤ QPoly y := by
  dsimp only [QPoly]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : x + x ^ 2 + x ^ 3 ≤ y + y ^ 2 + y ^ 3 := by
    have h2 := pow_le_pow_left₀ hx hxy 2
    have h3 := pow_le_pow_left₀ hx hxy 3
    linarith
  exact pow_le_pow_left₀ (by positivity) h1 2

private lemma FPPoly_step_le {x h : ℝ} (_hx : 0 ≤ x) (hh : 0 ≤ h) :
    FPPoly (x + h) - FPPoly x ≤ h / 2 * (PPoly x + PPoly (x + h)) + π ^ 2 * h ^ 3 / 18 := by
  dsimp only [FPPoly, PPoly]
  have hid :
      (h / 2 * ((1 - π ^ 2 / 3 * x ^ 2 + π ^ 4 / 36 * x ^ 4) +
          (1 - π ^ 2 / 3 * (x + h) ^ 2 + π ^ 4 / 36 * (x + h) ^ 4)) + π ^ 2 * h ^ 3 / 18) -
        (((x + h) - π ^ 2 / 9 * (x + h) ^ 3 + π ^ 4 / 180 * (x + h) ^ 5) -
          (x - π ^ 2 / 9 * x ^ 3 + π ^ 4 / 180 * x ^ 5)) =
        π ^ 4 / 360 * h ^ 3 * (10 * (x + h / 2) ^ 2 + h ^ 2 / 2) := by ring
  have hdiff : 0 ≤ π ^ 4 / 360 * h ^ 3 * (10 * (x + h / 2) ^ 2 + h ^ 2 / 2) := by positivity
  linarith

private lemma FQPoly_step_le {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) :
    FQPoly (y + h) - FQPoly y ≤ h / 2 * (QPoly y + QPoly (y + h)) := by
  dsimp only [FQPoly, QPoly]
  have hid :
      h / 2 * (4 / π ^ 2 * (y + y ^ 2 + y ^ 3) ^ 2 +
          4 / π ^ 2 * ((y + h) + (y + h) ^ 2 + (y + h) ^ 3) ^ 2) -
        (4 / π ^ 2 * ((y + h) ^ 3 / 3 + (y + h) ^ 4 / 2 + 3 * (y + h) ^ 5 / 5 +
            (y + h) ^ 6 / 3 + (y + h) ^ 7 / 7) -
          4 / π ^ 2 * (y ^ 3 / 3 + y ^ 4 / 2 + 3 * y ^ 5 / 5 + y ^ 6 / 3 + y ^ 7 / 7)) =
        4 / π ^ 2 * h ^ 3 *
          ((1 / 6 + y + 3 * y ^ 2 + 10 / 3 * y ^ 3 + 5 / 2 * y ^ 4) +
            h * (1 / 2 + 3 * y + 5 * y ^ 2 + 5 * y ^ 3) +
            h ^ 2 * (9 / 10 + 3 * y + 9 / 2 * y ^ 2) +
            h ^ 3 * (2 / 3 + 2 * y) + h ^ 4 * (5 / 14)) := by ring
  have hdiff : 0 ≤ 4 / π ^ 2 * h ^ 3 *
      ((1 / 6 + y + 3 * y ^ 2 + 10 / 3 * y ^ 3 + 5 / 2 * y ^ 4) +
        h * (1 / 2 + 3 * y + 5 * y ^ 2 + 5 * y ^ 3) +
        h ^ 2 * (9 / 10 + 3 * y + 9 / 2 * y ^ 2) +
        h ^ 3 * (2 / 3 + 2 * y) + h ^ 4 * (5 / 14)) := by positivity
  linarith

private lemma FPPoly_sub_ge_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (b - a) * PPoly b ≤ FPPoly b - FPPoly a := by
  dsimp only [FPPoly, PPoly]
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hb0 : 0 ≤ b := le_trans ha hab
  have hid :
      ((b - π ^ 2 / 9 * b ^ 3 + π ^ 4 / 180 * b ^ 5) -
          (a - π ^ 2 / 9 * a ^ 3 + π ^ 4 / 180 * a ^ 5)) -
        (b - a) * (1 - π ^ 2 / 3 * b ^ 2 + π ^ 4 / 36 * b ^ 4) =
      (b - a) ^ 2 * (π ^ 2 / 9 * (2 * b + a) -
        π ^ 4 / 180 * (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3)) := by ring
  have hfac :
      0 ≤ π ^ 2 / 9 * (2 * b + a) -
        π ^ 4 / 180 * (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3) := by
    have hpoly : 4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3 ≤ 5 * b ^ 2 * (2 * b + a) := by
      have hid2 : 5 * b ^ 2 * (2 * b + a) - (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3) =
          (b - a) * (6 * b ^ 2 + 8 * b * a + a ^ 2) + 5 * b * a ^ 2 := by ring
      have hpos1 : 0 ≤ (b - a) * (6 * b ^ 2 + 8 * b * a + a ^ 2) := by
        exact mul_nonneg (sub_nonneg.mpr hab) (by positivity)
      have hpos2 : 0 ≤ 5 * b * a ^ 2 := by positivity
      linarith
    have hpi2_le : π ^ 2 ≤ (9.87 : ℝ) := by nlinarith [Real.pi_pos, hpi_hi]
    have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [hb0, hb]
    have hpi4 : π ^ 4 / 180 * (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3) ≤
        π ^ 2 * (π ^ 2 * b ^ 2 / 36) * (2 * b + a) := by
      have : π ^ 4 / 180 * (5 * b ^ 2 * (2 * b + a)) =
          π ^ 2 * (π ^ 2 * b ^ 2 / 36) * (2 * b + a) := by ring
      rw [← this]; exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    have hcmp : π ^ 2 * b ^ 2 / 36 ≤ 1 / 9 := by nlinarith [hpi2_le, hb2, Real.pi_pos]
    have hmul : π ^ 2 * (π ^ 2 * b ^ 2 / 36) * (2 * b + a) ≤ π ^ 2 / 9 * (2 * b + a) := by
      have : π ^ 2 * (1 / 9) * (2 * b + a) = π ^ 2 / 9 * (2 * b + a) := by ring
      nlinarith [show 0 ≤ π ^ 2 * (2 * b + a) by positivity]
    linarith
  linarith [mul_nonneg (sq_nonneg (b - a)) hfac]

private lemma FQPoly_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    FQPoly a ≤ FQPoly b := by
  dsimp only [FQPoly]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 := pow_le_pow_left₀ ha hab 3
  have h4 := pow_le_pow_left₀ ha hab 4
  have h5 := pow_le_pow_left₀ ha hab 5
  have h6 := pow_le_pow_left₀ ha hab 6
  have h7 := pow_le_pow_left₀ ha hab 7
  linarith

private lemma FQPoly_sub_le_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    FQPoly b - FQPoly a ≤ (b - a) * QPoly b := by
  dsimp only [FQPoly, QPoly]
  have hb : 0 ≤ b := le_trans ha hab
  have h3 : 0 ≤ (b - a) ^ 2 * (2 * b + a) / 3 := by positivity
  have h4 : 0 ≤ (b - a) ^ 2 * (3 * b ^ 2 + 2 * b * a + a ^ 2) / 2 := by positivity
  have h5 : 0 ≤ 3 * (b - a) ^ 2 * (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3) / 5 := by
    positivity
  have h6 : 0 ≤ (b - a) ^ 2 *
      (5 * b ^ 4 + 4 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 2 * b * a ^ 3 + a ^ 4) / 3 := by
    positivity
  have h7 : 0 ≤ (b - a) ^ 2 * (6 * b ^ 5 + 5 * b ^ 4 * a + 4 * b ^ 3 * a ^ 2 +
      3 * b ^ 2 * a ^ 3 + 2 * b * a ^ 4 + a ^ 5) / 7 := by positivity
  have hid :
      (b - a) * (b + b ^ 2 + b ^ 3) ^ 2 -
          ((b ^ 3 / 3 + b ^ 4 / 2 + 3 * b ^ 5 / 5 + b ^ 6 / 3 + b ^ 7 / 7) -
            (a ^ 3 / 3 + a ^ 4 / 2 + 3 * a ^ 5 / 5 + a ^ 6 / 3 + a ^ 7 / 7)) =
        (b - a) ^ 2 * (2 * b + a) / 3 +
          (b - a) ^ 2 * (3 * b ^ 2 + 2 * b * a + a ^ 2) / 2 +
          3 * (b - a) ^ 2 * (4 * b ^ 3 + 3 * b ^ 2 * a + 2 * b * a ^ 2 + a ^ 3) / 5 +
          (b - a) ^ 2 *
            (5 * b ^ 4 + 4 * b ^ 3 * a + 3 * b ^ 2 * a ^ 2 + 2 * b * a ^ 3 + a ^ 4) / 3 +
          (b - a) ^ 2 * (6 * b ^ 5 + 5 * b ^ 4 * a + 4 * b ^ 3 * a ^ 2 +
            3 * b ^ 2 * a ^ 3 + 2 * b * a ^ 4 + a ^ 5) / 7 := by ring
  have h1 :
      (b ^ 3 / 3 + b ^ 4 / 2 + 3 * b ^ 5 / 5 + b ^ 6 / 3 + b ^ 7 / 7) -
          (a ^ 3 / 3 + a ^ 4 / 2 + 3 * a ^ 5 / 5 + a ^ 6 / 3 + a ^ 7 / 7) ≤
        (b - a) * (b + b ^ 2 + b ^ 3) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / π ^ 2)
  linarith [show 4 / π ^ 2 * ((b ^ 3 / 3 + b ^ 4 / 2 + 3 * b ^ 5 / 5 + b ^ 6 / 3 + b ^ 7 / 7) -
      (a ^ 3 / 3 + a ^ 4 / 2 + 3 * a ^ 5 / 5 + a ^ 6 / 3 + a ^ 7 / 7)) =
      4 / π ^ 2 * (b ^ 3 / 3 + b ^ 4 / 2 + 3 * b ^ 5 / 5 + b ^ 6 / 3 + b ^ 7 / 7) -
        4 / π ^ 2 * (a ^ 3 / 3 + a ^ 4 / 2 + 3 * a ^ 5 / 5 + a ^ 6 / 3 + a ^ 7 / 7) by ring,
    show 4 / π ^ 2 * ((b - a) * (b + b ^ 2 + b ^ 3) ^ 2) =
      (b - a) * (4 / π ^ 2 * (b + b ^ 2 + b ^ 3) ^ 2) by ring]

private lemma QPoly_half_le_PPoly_half : QPoly (1 / 2) ≤ PPoly (1 / 2) := by
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hP : (0.3466 : ℝ) ≤ PPoly (1 / 2) := by
    rw [PPoly_eq_sq]
    have hsq : (π * (1 / 2 : ℝ)) ^ 2 ≤ (3.1416 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h1 : (0.58875 : ℝ) ≤ 1 - (π * (1 / 2 : ℝ)) ^ 2 / 6 := by nlinarith
    nlinarith
  have hQ : QPoly (1 / 2) ≤ (0.3104 : ℝ) := by
    dsimp only [QPoly]
    have hpi2 : (9.869 : ℝ) ≤ π ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [show ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 3) ^ 2 = 49 / 64 by norm_num]
  linarith

private lemma large_r_numeric_core {h : ℝ} (hh0 : 0 ≤ h) (hh_ub : h ≤ 1 / 24 + 1 / 49) :
    (0.8368 : ℝ) - 0.3452 * h ≤
      2 * FPPoly (1 / 2 - h) + 2 * FQPoly (1 / 2) + h * PPoly (1 / 2) +
        h * QPoly (1 / 2 - h) - π ^ 2 * h ^ 2 / 18 := by
  have hpi_lo : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) ≤ π ^ 2 := by nlinarith only [hpi_lo]
  have hpi2_hi : π ^ 2 ≤ (9.87 : ℝ) := by nlinarith only [hpi_lo, hpi_hi]
  have hpi4_lo : (97.39 : ℝ) ≤ π ^ 4 := by nlinarith only [hpi2_lo]
  have hh_ub2 : h ≤ (0.0621 : ℝ) := by linarith only [hh_ub]
  have hFP_lb : (0.7596 : ℝ) - 0.898 * h ≤ 2 * FPPoly (1 / 2 - h) := by
    dsimp only [FPPoly]
    have ht_nonneg : 0 ≤ 1 / 2 - h := by linarith only [hh_ub2]
    have ht3 : (1 / 2 - h) ^ 3 ≤ 1 / 8 - 3 / 4 * h + 3 / 2 * h ^ 2 := by
      have : 0 ≤ h ^ 3 := by positivity
      nlinarith only [this,
        show (1 / 2 - h) ^ 3 - (1 / 8 - 3 / 4 * h + 3 / 2 * h ^ 2) = -h ^ 3 by ring]
    have ht5 : (1 / 32 : ℝ) - 5 / 16 * h ≤ (1 / 2 - h) ^ 5 := by
      have hid : (1 / 2 - h) ^ 5 - ((1 / 32 : ℝ) - 5 / 16 * h) =
          5 * h ^ 2 * (1 / 2 - h) ^ 2 + 5 * h ^ 3 * (1 / 2 - h) + h ^ 4 * (5 / 2 - h) := by ring
      have h1 : 0 ≤ 5 * h ^ 2 * (1 / 2 - h) ^ 2 := by positivity
      have h2 : 0 ≤ 5 * h ^ 3 * (1 / 2 - h) := mul_nonneg (by positivity) ht_nonneg
      have h3 : 0 ≤ h ^ 4 * (5 / 2 - h) := mul_nonneg (by positivity) (by linarith only [hh_ub2])
      linarith only [hid, h1, h2, h3]
    have hh2 : h ^ 2 ≤ 0.0621 * h := by nlinarith only [hh0, hh_ub2]
    have hpi2_mul : π ^ 2 * (1 / 2 - h) ^ 3 ≤ 9.87 * (1 / 8 - 3 / 4 * h + 3 / 2 * h ^ 2) :=
      mul_le_mul hpi2_hi ht3 (by positivity) (by norm_num)
    have hpi4_mul : (97.39 : ℝ) * ((1 / 32 : ℝ) - 5 / 16 * h) ≤ π ^ 4 * (1 / 2 - h) ^ 5 := by
      by_cases hsign : (0 : ℝ) ≤ 1 / 32 - 5 / 16 * h
      · exact mul_le_mul hpi4_lo ht5 hsign (by positivity)
      · have : (97.39 : ℝ) * ((1 / 32 : ℝ) - 5 / 16 * h) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hsign)
        exact le_trans this (mul_nonneg (by positivity) (pow_nonneg ht_nonneg 5))
    nlinarith only [hh0, hh_ub2, hpi2_mul, hpi4_mul, hh2]
  have hFQ_half_lb : (0.07942 : ℝ) ≤ 2 * FQPoly (1 / 2) := by
    dsimp only [FQPoly]
    rw [show 2 * (4 / π ^ 2 * ((1 / 2 : ℝ) ^ 3 / 3 + (1 / 2 : ℝ) ^ 4 / 2 +
        3 * (1 / 2 : ℝ) ^ 5 / 5 + (1 / 2 : ℝ) ^ 6 / 3 + (1 / 2 : ℝ) ^ 7 / 7)) =
      (8 * ((1 / 2 : ℝ) ^ 3 / 3 + (1 / 2 : ℝ) ^ 4 / 2 + 3 * (1 / 2 : ℝ) ^ 5 / 5 +
        (1 / 2 : ℝ) ^ 6 / 3 + (1 / 2 : ℝ) ^ 7 / 7)) / π ^ 2 by ring, le_div_iff₀ (by positivity)]
    norm_num; nlinarith only [hpi2_hi]
  have hP_half_lb : (0.3465 : ℝ) ≤ PPoly (1 / 2) := by
    rw [PPoly_eq_sq]
    have hsq := pow_le_pow_left₀ (by positivity)
      (by nlinarith only [Real.pi_pos, hpi_hi] : π * (1 / 2 : ℝ) ≤ 3.1416 / 2) 2
    nlinarith only [hsq]
  have hQ_lb : (0.2063 : ℝ) ≤ QPoly (1 / 2 - h) := by
    dsimp only [QPoly]
    have hu : (0.4379 : ℝ) ≤ 1 / 2 - h := by linarith only [hh_ub2]
    have hsum : (0.7136 : ℝ) ≤ (1 / 2 - h) + (1 / 2 - h) ^ 2 + (1 / 2 - h) ^ 3 := by
      nlinarith only [hu]
    have hsq := pow_le_pow_left₀ (by norm_num) hsum 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hsq, hpi2_hi]
  have herr_ub : π ^ 2 * h ^ 2 / 18 ≤ (0.0022 : ℝ) := by
    have hh2 := pow_le_pow_left₀ hh0 hh_ub2 2
    nlinarith only [hpi2_hi, hh2]
  nlinarith only [hh0, hh_ub2, hFP_lb, hFQ_half_lb, hP_half_lb, hQ_lb, herr_ub]

private lemma large_r_numeric_caseA {h : ℝ} (hh0 : 0 ≤ h) (hh_ub : h ≤ 1 / 24 + 1 / 49) :
    8 / π ^ 2 ≤
      2 * FPPoly (1 / 2 - h) + 2 * FQPoly (1 / 2) + h * PPoly (1 / 2) +
        h * QPoly (1 / 2 - h) - π ^ 2 * h ^ 2 / 18 - 2 * FQPoly (2 * h) := by
  have hcore := large_r_numeric_core hh0 hh_ub
  have hpi2_lo : (9.869 : ℝ) ≤ π ^ 2 := by have := Real.pi_gt_d4; nlinarith only [this]
  have hFQ_ub : 2 * FQPoly (2 * h) ≤ (0.0007 : ℝ) := by
    have hmono := FQPoly_mono (by positivity : 0 ≤ 2 * h)
      (by linarith only [hh_ub] : 2 * h ≤ (0.1242 : ℝ))
    have hnum : 2 * FQPoly (0.1242 : ℝ) ≤ (0.0007 : ℝ) := by
      dsimp only [FQPoly]
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < π ^ 2)]
      field_simp; norm_num; nlinarith only [hpi2_lo]
    linarith only [hmono, hnum]
  have hlhs : 8 / π ^ 2 ≤ (0.81062 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi2_lo]
  have hh_ub2 : h ≤ (0.0621 : ℝ) := by linarith only [hh_ub]
  linarith only [hcore, hFQ_ub, hlhs, hh_ub2]

private lemma large_r_numeric_caseB {h : ℝ} (hh0 : 0 ≤ h) (hh_ub : h ≤ 1 / 24) :
    8 / π ^ 2 ≤
      2 * FPPoly (1 / 2 - h) + 2 * FQPoly (1 / 2) + h * PPoly (1 / 2) +
        h * QPoly (1 / 2 - h) - π ^ 2 * h ^ 2 / 18 - 2 * FQPoly (1 / 4 + h) := by
  have hcore := large_r_numeric_core hh0 (by linarith only [hh_ub] : h ≤ 1 / 24 + 1 / 49)
  have hpi2_lo : (9.869 : ℝ) ≤ π ^ 2 := by have := Real.pi_gt_d4; nlinarith only [this]
  have hFQ_ub : 2 * FQPoly (1 / 4 + h) ≤ (0.0109 : ℝ) := by
    have hmono := FQPoly_mono (by positivity : 0 ≤ 1 / 4 + h)
      (by linarith only [hh_ub] : 1 / 4 + h ≤ (1 / 4 + 1 / 24 : ℝ))
    have hnum : 2 * FQPoly (1 / 4 + 1 / 24 : ℝ) ≤ (0.0109 : ℝ) := by
      dsimp only [FQPoly]
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < π ^ 2)]
      field_simp; norm_num; nlinarith only [hpi2_lo]
    linarith only [hmono, hnum]
  have hlhs : 8 / π ^ 2 ≤ (0.81062 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hpi2_lo]
  linarith only [hcore, hFQ_ub, hlhs, hh_ub]

private lemma periodFinding_trig_sum_ge_large_r {N' r' p : ℕ} (hr : 24 ≤ r') (hN : 2 * r' < N')
    (hp : 3 ≤ p) (hlo : N' - r' < p * r') (hhi : p * r' < N' + r') :
    8 / π ^ 2 ≤ trigSum N' r' p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (by omega)
  let h : ℝ := (p : ℝ) / (N' : ℝ)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le_bound : h ≤ 1 / 24 + 1 / 49 := by
    dsimp only [h]
    have h2 : (24 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr
    have h3 : (49 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (by omega : 49 ≤ N')
    have h4 : (p : ℝ) * (r' : ℝ) ≤ (N' : ℝ) + (r' : ℝ) := by
      exact_mod_cast (by omega : p * r' ≤ N' + r')
    calc (p : ℝ) / (N' : ℝ)
        ≤ ((N' : ℝ) + (r' : ℝ)) / ((r' : ℝ) * (N' : ℝ)) := by
          rw [div_le_div_iff₀ hN_pos (by positivity)]; nlinarith only [h4]
      _ = 1 / (r' : ℝ) + 1 / (N' : ℝ) := by field_simp [hN_pos.ne', (show (r' : ℝ) ≠ 0 by linarith)]
      _ ≤ 1 / 24 + 1 / 49 := by gcongr
  have hrh_gt : 3 / 4 < (r' : ℝ) * h := by
    dsimp only [h]; rw [← mul_div_assoc, lt_div_iff₀ hN_pos]
    have hnat : 3 * N' < 4 * (r' * p) := by
      by_cases hN4 : N' < 4 * r'
      · nlinarith only [hp, hN4]
      · push Not at hN4
        nlinarith only [(by omega : N' - r' + 1 ≤ p * r'), (by omega : 3 * N' < 4 * (N' - r' + 1))]
    have hR : (3 : ℝ) * (N' : ℝ) < 4 * ((r' * p : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith only [hR]
  let m : ℕ := ⌊(1 / 2 : ℝ) / h⌋₊
  let M : ℕ := min (r' - 1) ⌊(1 : ℝ) / h⌋₊
  have hm_le : (m : ℝ) * h ≤ 1 / 2 := (le_div_iff₀ hh_pos).mp (Nat.floor_le (by positivity))
  have hm_gt : 1 / 2 < ((m + 1 : ℕ) : ℝ) * h :=
    (div_lt_iff₀ hh_pos).mp (Nat.lt_succ_floor ((1 / 2 : ℝ) / h))
  have hM_le_r : M ≤ r' - 1 := min_le_left _ _
  have hM_le_1 : (M : ℝ) * h ≤ 1 := by
    have h1 : (M : ℝ) ≤ (⌊(1 : ℝ) / h⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
    exact (le_div_iff₀ hh_pos).mp (le_trans h1 (Nat.floor_le (by positivity)))
  have hM_gt : 3 / 4 - h < (M : ℝ) * h := by
    by_cases hfl : r' - 1 ≤ ⌊(1 : ℝ) / h⌋₊
    · rw [show M = r' - 1 from min_eq_left hfl, Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one]
      linarith only [hrh_gt]
    · push Not at hfl
      rw [show M = ⌊(1 : ℝ) / h⌋₊ from min_eq_right hfl.le]
      have h1' := (div_lt_iff₀ hh_pos).mp (Nat.lt_succ_floor ((1 : ℝ) / h))
      push_cast at h1'; linarith only [h1', hh_le_bound]
  have hm_lt_M : m + 1 ≤ M := by
    have hm1_le : ((m + 1 : ℕ) : ℝ) * h ≤ 1 / 2 + h := by push_cast; linarith only [hm_le]
    have hlt_nat : ((m + 1 : ℕ) : ℝ) < (M : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith only [hm1_le, hM_gt, hh_le_bound]) hh_pos.le
    exact (by exact_mod_cast hlt_nat : m + 1 < M).le
  -- Step 1: reduce the trig sum to `PPoly` on `1..m` and `QPoly` on `m+1..M`.
  have hP_le : ∀ a ∈ Finset.Ico 1 (m + 1),
      PPoly ((a : ℝ) * h) ≤ (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < (a : ℝ) * h := mul_pos ha_pos hh_pos
    have ht_le : (a : ℝ) * h ≤ 1 / 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a ≤ m)) hh_pos.le) hm_le
    rw [PPoly_eq_sq]
    have hsin_ge := Real.sin_ge_sub_cube (mul_pos Real.pi_pos ht_pos).le
    have hdiv : 1 - (π * ((a : ℝ) * h)) ^ 2 / 6 ≤
        Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h)) := by
      rw [le_div_iff₀ (mul_pos Real.pi_pos ht_pos)]
      linarith only [hsin_ge, show (1 - (π * ((a : ℝ) * h)) ^ 2 / 6) * (π * ((a : ℝ) * h)) =
        π * ((a : ℝ) * h) - (π * ((a : ℝ) * h)) ^ 3 / 6 by ring]
    have hpi_hi : π < (3.1416 : ℝ) := Real.pi_lt_d4
    have hnonneg : 0 ≤ 1 - (π * ((a : ℝ) * h)) ^ 2 / 6 := by
      have h1 : π * ((a : ℝ) * h) ≤ 3.1416 / 2 := by
        nlinarith only [ht_pos.le, ht_le, hpi_hi, Real.pi_pos]
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      linarith only [hsq]
    exact pow_le_pow_left₀ hnonneg hdiv 2
  have hQ_le : ∀ a ∈ Finset.Ico (m + 1) (M + 1),
      QPoly (1 - (a : ℝ) * h) ≤ (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_gt : 1 / 2 < (a : ℝ) * h :=
      lt_of_lt_of_le hm_gt (mul_le_mul_of_nonneg_right (by exact_mod_cast ha.1) hh_pos.le)
    have ht_le : (a : ℝ) * h ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a ≤ M)) hh_pos.le) hM_le_1
    let t := (a : ℝ) * h
    have hu_nonneg : 0 ≤ 1 - t := by linarith only [ht_le]
    have hu_le : π * (1 - t) ≤ π / 2 := by nlinarith only [Real.pi_pos, ht_gt]
    have hjor := Real.mul_le_sin (x := π * (1 - t)) (by positivity) hu_le
    rw [mul_sub, mul_one, Real.sin_pi_sub] at hjor
    have h2 : 2 * (1 - t) ≤ Real.sin (π * t) := by
      have : 2 / π * (π * (1 - t)) = 2 * (1 - t) := by field_simp [Real.pi_ne_zero]
      linarith only [hjor, this]
    have hgeom : ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t ≤ 1 - t := by
      have hid : ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t = (1 - t) * (1 - (1 - t) ^ 3) := by ring
      rw [hid]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (sub_le_self 1 (pow_nonneg hu_nonneg 3)) hu_nonneg
    have hdiv : 2 / π * ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) ≤ Real.sin (π * t) / (π * t) := by
      have ht_pos : 0 < t := mul_pos ha_pos hh_pos
      rw [le_div_iff₀ (by positivity)]
      have hmul :
          2 / π * ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * (π * t) =
            2 * (((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) * t) := by
        field_simp [Real.pi_ne_zero]
      rw [hmul]; linarith only [h2, hgeom]
    dsimp only [QPoly]
    rw [show 4 / π ^ 2 * ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3) ^ 2 =
        (2 / π * ((1 - t) + (1 - t) ^ 2 + (1 - t) ^ 3)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  have hsum_split :
      ∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) +
          ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h) ≤
        ∑ a ∈ Finset.Ico 1 r', (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 := by
    have hdisj := Finset.Ico_disjoint_Ico_consecutive 1 (m + 1) (M + 1)
    have hunion : Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) (M + 1) = Finset.Ico 1 (M + 1) :=
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
    have hsub : Finset.Ico 1 (M + 1) ⊆ Finset.Ico 1 r' := fun a ha ↦ by
      rw [Finset.mem_Ico] at ha ⊢; omega
    have hsum12 :
        ∑ a ∈ Finset.Ico 1 (M + 1), (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 ≤
          ∑ a ∈ Finset.Ico 1 r', (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hsum_add := add_le_add (Finset.sum_le_sum hP_le) (Finset.sum_le_sum hQ_le)
    rw [← Finset.sum_union hdisj, hunion] at hsum_add
    exact le_trans hsum_add hsum12
  have hsin_den_le :
      h + 2 * h * ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 ≤
        trigSum N' r' p := by
    refine le_trans (le_of_eq ?_) (trig_sum_den_le hN (by omega : 0 < p))
    refine congrArg (h + 2 * h * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [show π * (p : ℝ) * (a : ℝ) / (N' : ℝ) = π * ((a : ℝ) * h) by dsimp only [h]; ring,
      show π * (a : ℝ) * h = π * ((a : ℝ) * h) by ring]
  -- Step 2: Telescope `FPPoly` on `[0, m*h]` and `FQPoly` on `[1 - M*h, 1 - (m+1)*h]`.
  have htel1 :
      FPPoly ((m : ℝ) * h) ≤
        h / 2 * PPoly 0 + h * ∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) -
          h / 2 * PPoly ((m : ℝ) * h) + (m : ℝ) * (π ^ 2 * h ^ 3 / 18) := by
    have hsum :
        FPPoly ((m : ℝ) * h) - FPPoly 0 ≤
          ∑ a ∈ Finset.range m,
            (h / 2 * (PPoly ((a : ℝ) * h) + PPoly (((a + 1 : ℕ) : ℝ) * h)) +
              π ^ 2 * h ^ 3 / 18) := by
      have htel :
          FPPoly ((m : ℝ) * h) - FPPoly 0 =
            ∑ a ∈ Finset.range m,
              (FPPoly (((a + 1 : ℕ) : ℝ) * h) - FPPoly ((a : ℝ) * h)) := by
        simpa using (Finset.sum_range_sub (fun a ↦ FPPoly ((a : ℝ) * h)) m).symm
      rw [htel]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have := FPPoly_step_le (mul_nonneg (Nat.cast_nonneg a) hh_pos.le) hh_pos.le
      rwa [show (a : ℝ) * h + h = ((a + 1 : ℕ) : ℝ) * h by push_cast; ring] at this
    have hFP0 : FPPoly 0 = 0 := by dsimp only [FPPoly]; ring
    rw [hFP0, sub_zero] at hsum
    have hsplit_sum :
        ∑ a ∈ Finset.range m,
            (h / 2 * (PPoly ((a : ℝ) * h) + PPoly (((a + 1 : ℕ) : ℝ) * h)) +
              π ^ 2 * h ^ 3 / 18) =
          h / 2 * PPoly 0 + h * ∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) -
            h / 2 * PPoly ((m : ℝ) * h) + (m : ℝ) * (π ^ 2 * h ^ 3 / 18) := by
      clear hsum hP_le hQ_le hsum_split hsin_den_le
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (Nat.succ_pos k), ih]
        push_cast; ring
    exact le_trans hsum hsplit_sum.le
  have hP0 : PPoly 0 = 1 := by dsimp only [PPoly]; ring
  have hm_err : 2 * ((m : ℝ) * (π ^ 2 * h ^ 3 / 18)) ≤ π ^ 2 * h ^ 2 / 18 := by
    rw [show 2 * ((m : ℝ) * (π ^ 2 * h ^ 3 / 18)) = ((m : ℝ) * h) * (π ^ 2 * h ^ 2 / 9) by ring]
    have hnonneg : 0 ≤ π ^ 2 * h ^ 2 / 9 := by positivity
    nlinarith only [hm_le, hnonneg]
  have hpart1 :
      2 * FPPoly ((m : ℝ) * h) + h * PPoly ((m : ℝ) * h) - π ^ 2 * h ^ 2 / 18 ≤
        h + 2 * h * ∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) := by
    rw [hP0] at htel1; linarith only [htel1, hm_err]
  have htel2 :
      FQPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - FQPoly (1 - (M : ℝ) * h) ≤
        h * ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h) -
          h / 2 * QPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - h / 2 * QPoly (1 - (M : ℝ) * h) := by
    have hsum :
        FQPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - FQPoly (1 - (M : ℝ) * h) ≤
          ∑ a ∈ Finset.Ico (m + 1) M,
            (h / 2 * (QPoly (1 - ((a + 1 : ℕ) : ℝ) * h) + QPoly (1 - (a : ℝ) * h))) := by
      have htel :
          FQPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - FQPoly (1 - (M : ℝ) * h) =
            ∑ a ∈ Finset.Ico (m + 1) M,
              (FQPoly (1 - (a : ℝ) * h) - FQPoly (1 - ((a + 1 : ℕ) : ℝ) * h)) := by
        have h1 := congrArg Neg.neg (Finset.sum_Ico_sub (fun a ↦ FQPoly (1 - (a : ℝ) * h)) hm_lt_M)
        simpa [Finset.sum_neg_distrib] using h1.symm
      rw [htel]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha
      have haM : ((a + 1 : ℕ) : ℝ) * h ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : a + 1 ≤ M)) hh_pos.le)
          hM_le_1
      have := FQPoly_step_le (by linarith only [haM] : 0 ≤ 1 - ((a + 1 : ℕ) : ℝ) * h) hh_pos.le
      rwa [show 1 - ((a + 1 : ℕ) : ℝ) * h + h = 1 - (a : ℝ) * h by push_cast; ring] at this
    have hsplit_sum :
        ∑ a ∈ Finset.Ico (m + 1) M,
            (h / 2 * (QPoly (1 - ((a + 1 : ℕ) : ℝ) * h) + QPoly (1 - (a : ℝ) * h))) =
          h * ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h) -
            h / 2 * QPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - h / 2 * QPoly (1 - (M : ℝ) * h) := by
      clear hsum hP_le hQ_le hsum_split hsin_den_le htel1 hpart1
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_lt_M
      rw [hk]
      clear hk
      induction k with
      | zero => simp; ring
      | succ d ih =>
        have hle1 : m + 1 ≤ m + 1 + d := by omega
        rw [← add_assoc, Finset.sum_Ico_succ_top hle1, Finset.sum_Ico_succ_top (by omega), ih]
        push_cast; ring
    exact le_trans hsum hsplit_sum.le
  have hQ_nonneg_M : 0 ≤ QPoly (1 - (M : ℝ) * h) := by dsimp only [QPoly]; positivity
  have hpart2 :
      2 * (FQPoly (1 - ((m + 1 : ℕ) : ℝ) * h) - FQPoly (1 - (M : ℝ) * h)) +
          h * QPoly (1 - ((m + 1 : ℕ) : ℝ) * h) ≤
        2 * h * ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h) := by
    have hnonneg : 0 ≤ h * QPoly (1 - (M : ℝ) * h) := mul_nonneg hh_pos.le hQ_nonneg_M
    linarith only [htel2, hnonneg]
  -- Step 3: Couple `x = m*h` and `y = 1 - (m+1)*h`.
  let x : ℝ := (m : ℝ) * h
  let y : ℝ := 1 - ((m + 1 : ℕ) : ℝ) * h
  have hx_nonneg : 0 ≤ x := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
  have hx_le : x ≤ 1 / 2 := hm_le
  have hy_nonneg : 0 ≤ y := by
    dsimp only [y]
    have : ((m + 1 : ℕ) : ℝ) * h ≤ 1 / 2 + h := by push_cast; linarith only [hm_le]
    linarith only [this, hh_le_bound]
  have hy_le : y ≤ 1 / 2 := by dsimp only [y]; linarith only [hm_gt]
  have hx_ge_sub : 1 / 2 - h ≤ x := by
    dsimp only [x]
    have : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    linarith only [this, hm_gt]
  have hxy_sum : x + y = 1 - h := by dsimp only [x, y]; push_cast; ring
  have hcouple_F : FPPoly (1 / 2 - h) + FQPoly (1 / 2) ≤ FPPoly x + FQPoly y := by
    have hFP_diff := FPPoly_sub_ge_mul
      (by linarith only [hh_le_bound] : 0 ≤ 1 / 2 - h) hx_ge_sub hx_le
    have hFQ_diff := FQPoly_sub_le_mul hy_nonneg hy_le
    have hPx : PPoly (1 / 2) ≤ PPoly x := PPoly_antitone hx_nonneg hx_le le_rfl
    have hmul : (1 / 2 - y) * QPoly (1 / 2) ≤ (x - (1 / 2 - h)) * PPoly x := by
      rw [show x - (1 / 2 - h) = 1 / 2 - y by linarith only [hxy_sum]]
      exact mul_le_mul_of_nonneg_left
        (le_trans QPoly_half_le_PPoly_half hPx) (by linarith only [hy_le])
    linarith only [hFP_diff, hFQ_diff, hmul]
  have hPx_ge : PPoly (1 / 2) ≤ PPoly x := PPoly_antitone hx_nonneg hx_le le_rfl
  have hQy_ge : QPoly (1 / 2 - h) ≤ QPoly y :=
    QPoly_monotone (by linarith only [hh_le_bound]) (by linarith only [hxy_sum, hx_le])
  have h1P : h * PPoly (1 / 2) ≤ h * PPoly x := mul_le_mul_of_nonneg_left hPx_ge hh_pos.le
  have h2Q : h * QPoly (1 / 2 - h) ≤ h * QPoly y := mul_le_mul_of_nonneg_left hQy_ge hh_pos.le
  have hmul_split :
      h + 2 * h * (∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) +
          ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h)) ≤
        h + 2 * h * ∑ a ∈ Finset.Ico 1 r',
          (Real.sin (π * ((a : ℝ) * h)) / (π * ((a : ℝ) * h))) ^ 2 := by gcongr
  -- Step 4 & 5: Split on `1 - h ≤ r' * h` vs `r' * h < 1 - h`.
  by_cases hr1 : 1 - h ≤ (r' : ℝ) * h
  · have hFQ_M_le : FQPoly (1 - (M : ℝ) * h) ≤ FQPoly (2 * h) := by
      have hMh_ge : 1 - 2 * h ≤ (M : ℝ) * h := by
        by_cases hfl : r' - 1 ≤ ⌊(1 : ℝ) / h⌋₊
        · rw [show M = r' - 1 from min_eq_left hfl, Nat.cast_sub (by omega : 1 ≤ r'), Nat.cast_one]
          linarith only [hr1]
        · push Not at hfl
          rw [show M = ⌊(1 : ℝ) / h⌋₊ from min_eq_right hfl.le]
          have h1' := (div_lt_iff₀ hh_pos).mp (Nat.lt_succ_floor ((1 : ℝ) / h))
          push_cast at h1'; linarith only [h1', hh_pos]
      exact FQPoly_mono (by linarith only [hM_le_1]) (by linarith only [hMh_ge])
    have hnum_final := large_r_numeric_caseA hh_pos.le hh_le_bound
    have hcomb :
        2 * FPPoly (1 / 2 - h) + 2 * FQPoly (1 / 2) + h * PPoly (1 / 2) +
            h * QPoly (1 / 2 - h) - π ^ 2 * h ^ 2 / 18 - 2 * FQPoly (2 * h) ≤
          h + 2 * h * (∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) +
            ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h)) := by
      linarith only [hpart1, hpart2, hcouple_F, hFQ_M_le, h1P, h2Q]
    exact le_trans hnum_final (le_trans hcomb (le_trans hmul_split hsin_den_le))
  · push Not at hr1
    have hh_le24 : h ≤ 1 / 24 := by
      have hr24 : (24 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr
      nlinarith only [hr1, hr24, hh_pos]
    have hFQ_M_le : FQPoly (1 - (M : ℝ) * h) ≤ FQPoly (1 / 4 + h) :=
      FQPoly_mono (by linarith only [hM_le_1]) (by linarith only [hM_gt])
    have hnum_final := large_r_numeric_caseB hh_pos.le hh_le24
    have hcomb :
        2 * FPPoly (1 / 2 - h) + 2 * FQPoly (1 / 2) + h * PPoly (1 / 2) +
            h * QPoly (1 / 2 - h) - π ^ 2 * h ^ 2 / 18 - 2 * FQPoly (1 / 4 + h) ≤
          h + 2 * h * (∑ a ∈ Finset.Ico 1 (m + 1), PPoly ((a : ℝ) * h) +
            ∑ a ∈ Finset.Ico (m + 1) (M + 1), QPoly (1 - (a : ℝ) * h)) := by
      linarith only [hpart1, hpart2, hcouple_F, hFQ_M_le, h1P, h2Q]
    exact le_trans hnum_final (le_trans hcomb (le_trans hmul_split hsin_den_le))

/-! ### Combined theorem -/

/-- Unconditional `8 / π²` lower bound on the period-finding Fourier sum for all `r' ≥ 2` and
`N' > 2 r'` (`main.tex:445-451`). -/
theorem periodFinding_trig_sum_ge {N' r' p : ℕ} (hr : 2 ≤ r') (hN : 2 * r' < N')
    (hp : 2 ≤ p) (hlo : N' - r' < p * r') (hhi : p * r' < N' + r') :
    8 / π ^ 2 ≤
      (p : ℝ) / (N' : ℝ) +
        (2 : ℝ) / ((p : ℝ) * (N' : ℝ)) *
          ∑ a ∈ Finset.Ico 1 r',
            Real.sin (π * (p : ℝ) * (a : ℝ) / (N' : ℝ)) ^ 2 /
              Real.sin (π * (a : ℝ) / (N' : ℝ)) ^ 2 := by
  change 8 / π ^ 2 ≤ trigSum N' r' p
  rcases eq_or_lt_of_le hp with rfl | hp3
  · exact periodFinding_trig_sum_ge_p_eq_two hr hN hlo
  · rcases eq_or_lt_of_le hr with rfl | hr3
    · exact periodFinding_trig_sum_ge_r_eq_two (by omega) hp3 (by omega) (by omega)
    · by_cases hr23 : r' ≤ 23
      · exact periodFinding_trig_sum_ge_small_r hr3 hr23 hN hp3 hlo hhi
      · exact periodFinding_trig_sum_ge_large_r (by omega) hN hp3 hlo hhi

end Papers.arxiv_2109_10215
