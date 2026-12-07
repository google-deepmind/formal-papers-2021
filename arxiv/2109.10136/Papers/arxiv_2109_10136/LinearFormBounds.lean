module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.LinearFormCoeffs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Asymptotic Remainder Estimates for Iterated Derivatives and Linear Forms

This module formalizes the asymptotic upper bounds for high-order derivatives of the auxiliary
series `S_{n, p}^{[∞]}`, `S_{n, p}^{[0]}`, and `S_{n, p}`, together with the resulting decay
bounds for the denominator-cleared linear forms in odd zeta values and polylogarithms under
standard Lean axioms (`arXiv:2109.10136v3`, Sections 4.1, 4.4, 4.6, and 4.7).

## Main declarations

- `Papers.arxiv_2109_10136.alphaZeroConst`, `Papers.arxiv_2109_10136.alphaNegOneConst`,
  `Papers.arxiv_2109_10136.alphaOneConst`.
- `Papers.arxiv_2109_10136.seriesInfClosed_iteratedDeriv_k_eventually_le`,
  `Papers.arxiv_2109_10136.seriesInfClosed_iteratedDeriv_eventually_le`,
  `Papers.arxiv_2109_10136.seriesZeroClosed_iteratedDeriv_eventually_le`.
- `Papers.arxiv_2109_10136.lemma_six_asymptotic_bound_exp`,
  `Papers.arxiv_2109_10136.lemma_six_asymptotic_bound`,
  `Papers.arxiv_2109_10136.neg_one_linear_form_eventually_le`.
- `Papers.arxiv_2109_10136.polylog_linear_form_eventually_le_exp`,
  `Papers.arxiv_2109_10136.polylog_linear_form_eventually_le`,
  `Papers.arxiv_2109_10136.polylog_linear_form_max_eventually_le`.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Sections 4.1, 4.4 (Lemma 6), 4.6, and 4.7,
  lines 1134–1235, 1353–1448, 1739–1786, and 1802–1843).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

open Filter Set
open scoped Topology

/-! ### Part 4: Asymptotic Remainder Bounds for Iterated Derivatives and Linear Forms -/

section AsymptoticRemainderBounds

private lemma abs_laurentCoeff_trivial_le {a n d : ℕ} (hn : 1 ≤ n) (had : a < d)
    {c : ℕ → ℕ → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ Finset.Icc 1 a, ∀ j ∈ Finset.range (n + 1), |(c i j : ℝ)| ≤ C) :
    |(laurentCoeff a n c d : ℝ)| ≤ (d : ℝ) ^ a * (n : ℝ) ^ d * C := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · suffices |(0 : ℝ)| ≤ (d : ℝ) ^ 0 * (n : ℝ) ^ d * C by simpa [laurentCoeff_def] using this
    rw [abs_zero]; positivity
  rw [laurentCoeff_def]; push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, min_eq_left had.le]
  have hB : ∀ i ∈ Finset.Icc 1 a,
      |∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * ((d - 1).choose (i - 1) : ℝ) * (j : ℝ) ^ (d - i) * (c i j : ℝ)| ≤
        (d : ℝ) ^ (a - 1) * (n : ℝ) ^ d * C := by
    intro i hi; obtain ⟨hi1, hia⟩ := Finset.mem_Icc.mp hi
    rw [Finset.sum_range_eq_add_Ico _ (by omega), Nat.cast_zero,
      zero_pow (by omega : d - i ≠ 0), mul_zero, zero_mul, zero_add]
    have hch : ((d - 1).choose (i - 1) : ℝ) ≤ (d : ℝ) ^ (a - 1) := by
      have h1 : (d - 1).choose (i - 1) ≤ (d - 1) ^ (i - 1) :=
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
          (Nat.descFactorial_eq_factorial_mul_choose _ _ ▸ Nat.descFactorial_le_pow _ _)
      have h2 : (d - 1) ^ (i - 1) ≤ d ^ (a - 1) :=
        (Nat.pow_le_pow_left (Nat.sub_le d 1) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast h1.trans h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (d : ℝ) ^ (a - 1) * (n : ℝ) ^ (d - 1) * C)
        fun j hj ↦ ?_).trans_eq ?_)
    · obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
      have hj_pow : (j : ℝ) ^ (d - i) ≤ (n : ℝ) ^ (d - 1) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast Nat.lt_succ_iff.mp hjn) _).trans
          (pow_le_pow_right₀ (by exact_mod_cast hn) (by omega))
      exact mul_le_mul (mul_le_mul hch hj_pow (by positivity) (by positivity))
        (hc i hi j (Finset.mem_range.mpr hjn)) (abs_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [show (n : ℝ) * ((d : ℝ) ^ (a - 1) * (n : ℝ) ^ (d - 1) * C) =
        (d : ℝ) ^ (a - 1) * ((n : ℝ) * (n : ℝ) ^ (d - 1)) * C by ring,
        ← pow_succ', show d - 1 + 1 = d by omega]
  calc |∑ i ∈ Finset.Icc 1 a, _|
      ≤ ∑ i ∈ Finset.Icc 1 a, ((d : ℝ) ^ (a - 1) * (n : ℝ) ^ d * C) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hB)
    _ ≤ (d : ℝ) * ((d : ℝ) ^ (a - 1) * (n : ℝ) ^ d * C) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast had.le) (by positivity)
    _ = (d : ℝ) ^ a * (n : ℝ) ^ d * C := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega]

private lemma asc_pow_step_le {a p d : ℕ} (ha : 1 ≤ a) (hp : p ≤ a) (hd : 6 * a ≤ d) (m : ℕ) :
    ((d + m).ascFactorial p : ℝ) * ((d + m : ℕ) : ℝ) ^ a ≤
      (d + p : ℝ) ^ (a + p) * (3 / 2 : ℝ) ^ m := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hexp3 : Real.exp 1 ≤ 27 / 8 := by linarith [Real.exp_one_lt_d9]
  have hbase : (1 + 1 / (d : ℝ)) ^ (a + p) ≤ 3 / 2 := by
    have hd6 : (6 * (a : ℝ)) ≤ (d : ℝ) := by exact_mod_cast hd
    have h6a_pos : (0 : ℝ) < 6 * (a : ℝ) := by positivity
    have hle1 : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (6 * (a : ℝ))) := by
      linarith [one_div_le_one_div_of_le h6a_pos hd6, Real.add_one_le_exp (1 / (6 * (a : ℝ)))]
    have hpow1 : (1 + 1 / (d : ℝ)) ^ (2 * a) ≤ Real.exp (1 / 3) :=
      (pow_le_pow_left₀ (by positivity) hle1 (2 * a)).trans_eq
        (by
          rw [← Real.exp_nat_mul]; congr 1; push_cast
          field_simp [show (a : ℝ) ≠ 0 by positivity]; ring)
    have hexp13 : Real.exp (1 / 3) ≤ 3 / 2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num]
      exact hexp3.trans_eq (by norm_num)
    exact (pow_le_pow_right₀ (by linarith [one_div_pos.mpr hd_pos])
      (by omega : a + p ≤ 2 * a)).trans (hpow1.trans hexp13)
  induction m with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one, pow_add, mul_comm ((d + p : ℝ) ^ a)]
    have hasc : d.ascFactorial p ≤ (d + p) ^ p := by
      clear hbase hexp3 hd_pos hd hp ha
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Nat.ascFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (Nat.le_succ _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) p))
    exact mul_le_mul (by exact_mod_cast hasc)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_add_right d p) a)
      (by positivity) (by positivity)
  | succ m ih =>
    have hdm_pos : 0 < (d + m : ℝ) := by positivity
    have hstep1 : ((d + (m + 1)).ascFactorial p : ℝ) ≤
        ((d + m).ascFactorial p : ℝ) * (1 + 1 / (d : ℝ)) ^ p := by
      have hrat : ((d + m + 1).ascFactorial p : ℝ) * (d + m : ℝ) ^ p ≤
          ((d + m).ascFactorial p : ℝ) * (d + m + 1 : ℝ) ^ p := by
        clear ih hbase hexp3 hd_pos hd hp ha hdm_pos
        induction p with
        | zero => simp
        | succ p ihp =>
          rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]; push_cast
          rw [pow_succ _ p, pow_succ _ p]
          have hmul := mul_le_mul_of_nonneg_right ihp
            (by positivity : 0 ≤ ((d + m + 1 + p : ℝ) * (d + m : ℝ)))
          have hlin : (d + m + 1 + p : ℝ) * (d + m : ℝ) ≤
              (d + m + p : ℝ) * (d + m + 1 : ℝ) := by nlinarith
          nlinarith [mul_nonneg (Nat.cast_nonneg ((d + m).ascFactorial p))
            (pow_nonneg (by positivity : 0 ≤ (d + m + 1 : ℝ)) p)]
      have hdiv : (d + m + 1 : ℝ) / (d + m : ℝ) ≤ 1 + 1 / (d : ℝ) := by
        rw [show (d + m + 1 : ℝ) = (d + m : ℝ) + 1 by ring, add_div, div_self hdm_pos.ne']
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [one_div_le_one_div_of_le hd_pos (by linarith : (d : ℝ) ≤ (d : ℝ) + m)]
      calc ((d + (m + 1)).ascFactorial p : ℝ)
          = ((d + m + 1).ascFactorial p : ℝ) * (d + m : ℝ) ^ p / (d + m : ℝ) ^ p := by
            rw [← add_assoc, mul_div_cancel_right₀ _ (pow_ne_zero p hdm_pos.ne')]
        _ ≤ ((d + m).ascFactorial p : ℝ) * ((d + m + 1 : ℝ) / (d + m : ℝ)) ^ p := by
            rw [div_pow, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hrat (by positivity)
        _ ≤ ((d + m).ascFactorial p : ℝ) * (1 + 1 / (d : ℝ)) ^ p :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv p) (by positivity)
    have hstep2 : ((d + (m + 1) : ℕ) : ℝ) ^ a ≤
        ((d + m : ℕ) : ℝ) ^ a * (1 + 1 / (d : ℝ)) ^ a := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ a
      push_cast; rw [mul_add, mul_one, mul_one_div]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1d : 1 ≤ ((d : ℝ) + m) / (d : ℝ) := (one_le_div hd_pos).mpr (by linarith)
      linarith
    calc ((d + (m + 1)).ascFactorial p : ℝ) * ((d + (m + 1) : ℕ) : ℝ) ^ a
        ≤ (((d + m).ascFactorial p : ℝ) * ((d + m : ℕ) : ℝ) ^ a) *
            (1 + 1 / (d : ℝ)) ^ (a + p) := by
          refine (mul_le_mul hstep1 hstep2 (by positivity) (by positivity)).trans_eq ?_
          rw [pow_add]; ring
      _ ≤ ((d + p : ℝ) ^ (a + p) * (3 / 2 : ℝ) ^ m) * (3 / 2) :=
          mul_le_mul ih hbase (by positivity) (by positivity)
      _ = (d + p : ℝ) ^ (a + p) * (3 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma norm_ratFnDeriv_le_of_vanish {a n p ωn Ωn : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hp : p ≤ a) (hω1 : 1 ≤ ωn) (hωΩ : ωn ≤ Ωn) (hΩ6 : 6 * a ≤ Ωn) (had : a < ωn)
    {r C : ℝ} (hr : 2 ≤ r) (hC : 0 ≤ C) {c : ℕ → ℕ → ℤ}
    (h_vanish : ∀ d, 1 ≤ d → d < ωn → laurentCoeff a n c d = 0)
    (hc : ∀ i ∈ Finset.Icc 1 a, ∀ j ∈ Finset.range (n + 1), |(c i j : ℝ)| ≤ C)
    (hA : ∀ d < Ωn, |(laurentCoeff a n c d : ℝ)| ≤
      r ^ ((d : ℤ) - (Ωn : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * C)
    {w : ℂ} (hw : r * (n : ℝ) ≤ ‖w‖) :
    ‖ratFnDeriv a n c p w‖ ≤
      4 * r ^ (-(Ωn : ℤ)) * (Ωn + p : ℝ) ^ (a + p + 1) * C * (r * (n : ℝ) / ‖w‖) ^ ωn := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_pos : 0 < r := by linarith
  have htw : (n : ℝ) < ‖w‖ := by nlinarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw1 : 1 ≤ ‖w‖ := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  let f : ℕ → ℂ := fun d ↦
    (laurentCoeff a n c (d + 1) : ℂ) * (-1 : ℂ) ^ p * ((d + 1).ascFactorial p : ℂ) /
      w ^ (d + 1 + p)
  have hsum := (hasSum_ratFnDeriv_laurent a n p c htw).tsum_eq
  have hnorm_sum : Summable (fun d : ℕ ↦ ‖f d‖) :=
    summable_norm_ratFnDeriv_laurent a n p c htw
  rw [← hsum]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  have hf_zero : ∀ d < ωn - 1, ‖f d‖ = 0 := fun d hd ↦ by
    dsimp only [f]; rw [h_vanish (d + 1) (by omega) (by omega)]; simp
  rw [← hnorm_sum.sum_add_tsum_nat_add (ωn - 1),
    Finset.sum_eq_zero (fun d hd ↦ hf_zero d (Finset.mem_range.mp hd)), zero_add]
  have hshift_s : Summable (fun m : ℕ ↦ ‖f (m + (ωn - 1))‖) :=
    (summable_nat_add_iff (ωn - 1)).mpr hnorm_sum
  rw [← hshift_s.sum_add_tsum_nat_add (Ωn - ωn)]
  let Base : ℝ := r ^ (-(Ωn : ℤ)) * (Ωn + p : ℝ) ^ (a + p) * C * (r * (n : ℝ) / ‖w‖) ^ ωn
  have hBase_nn : 0 ≤ Base := by positivity
  have hfin : ∀ k ∈ Finset.range (Ωn - ωn), ‖f (k + (ωn - 1))‖ ≤ Base := by
    intro k hk; have hklt := Finset.mem_range.mp hk
    set d := ωn + k
    have hd_eq : k + (ωn - 1) + 1 = d := by omega
    dsimp only [f]; rw [hd_eq, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, mul_one, Complex.norm_intCast, Complex.norm_natCast, norm_pow]
    have hdΩ : d < Ωn := by omega
    have hAd := hA d hdΩ
    have hasc : (d.ascFactorial p : ℝ) * (d : ℝ) ^ a ≤ (Ωn + p : ℝ) ^ (a + p) := by
      have h1 := asc_pow_step_le ha hp hΩ6 0
      rw [Nat.add_zero, pow_zero, mul_one] at h1
      have hm : d.ascFactorial p ≤ Ωn.ascFactorial p := by
        clear * - hdΩ
        induction p with
        | zero => simp
        | succ p ih =>
          rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]; exact Nat.mul_le_mul (by omega) ih
      exact (mul_le_mul (by exact_mod_cast hm)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdΩ.le) a)
        (by positivity) (by positivity)).trans h1
    have hwp : ‖w‖ ^ d ≤ ‖w‖ ^ (d + p) := pow_le_pow_right₀ hw1 (Nat.le_add_right d p)
    have hrw : r * (n : ℝ) / ‖w‖ ≤ 1 := (div_le_one hw_pos).mpr hw
    have hpow_rw : (r * (n : ℝ) / ‖w‖) ^ d ≤ (r * (n : ℝ) / ‖w‖) ^ ωn :=
      pow_le_pow_of_le_one (by positivity) hrw (by omega)
    calc |(laurentCoeff a n c d : ℝ)| * (d.ascFactorial p : ℝ) / ‖w‖ ^ (d + p)
        ≤ |(laurentCoeff a n c d : ℝ)| * (d.ascFactorial p : ℝ) / ‖w‖ ^ d :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hwp
      _ ≤ (r ^ ((d : ℤ) - (Ωn : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * C) *
            (d.ascFactorial p : ℝ) / ‖w‖ ^ d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAd (by positivity))
            (by positivity)
      _ = r ^ (-(Ωn : ℤ)) * ((d.ascFactorial p : ℝ) * (d : ℝ) ^ a) * C *
            (r * (n : ℝ) / ‖w‖) ^ d := by
          rw [zpow_sub₀ hr_pos.ne', zpow_natCast, zpow_neg, div_eq_mul_inv, div_pow, mul_pow]
          field_simp [hw_pos.ne', hr_pos.ne']
      _ ≤ Base := by
          dsimp only [Base]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hasc (by positivity)) hC) hpow_rw
            (by positivity) (by positivity)
  have htail_term : ∀ m : ℕ, ‖f (m + (Ωn - ωn) + (ωn - 1))‖ ≤ Base * (3 / 4 : ℝ) ^ m := by
    intro m
    set d := Ωn + m
    have hd_eq : m + (Ωn - ωn) + (ωn - 1) + 1 = d := by omega
    dsimp only [f]; rw [hd_eq, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, mul_one, Complex.norm_intCast, Complex.norm_natCast, norm_pow]
    have hAd := abs_laurentCoeff_trivial_le hn (by omega : a < d) hC hc
    have hasc := asc_pow_step_le ha hp hΩ6 m
    have hwp : ‖w‖ ^ d ≤ ‖w‖ ^ (d + p) := pow_le_pow_right₀ hw1 (Nat.le_add_right d p)
    have hnw : (n : ℝ) / ‖w‖ ≤ 1 / r := by rw [div_le_div_iff₀ hw_pos hr_pos]; linarith
    have h34 : (3 / 2 : ℝ) * ((n : ℝ) / ‖w‖) ≤ 3 / 4 := by
      have : (1 : ℝ) / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
      nlinarith
    calc |(laurentCoeff a n c d : ℝ)| * (d.ascFactorial p : ℝ) / ‖w‖ ^ (d + p)
        ≤ ((d : ℝ) ^ a * (n : ℝ) ^ d * C) * (d.ascFactorial p : ℝ) / ‖w‖ ^ d :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hwp).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAd (by positivity))
              (by positivity))
      _ = (((Ωn + m).ascFactorial p : ℝ) * ((Ωn + m : ℕ) : ℝ) ^ a) * C *
            ((n : ℝ) / ‖w‖) ^ Ωn * ((n : ℝ) / ‖w‖) ^ m := by
          dsimp only [d]; rw [pow_add (n : ℝ) Ωn m, pow_add ‖w‖ Ωn m, div_pow, div_pow]
          field_simp [hw_pos.ne']
      _ ≤ ((Ωn + p : ℝ) ^ (a + p) * (3 / 2 : ℝ) ^ m) * C *
            (r ^ (-(Ωn : ℤ)) * (r * (n : ℝ) / ‖w‖) ^ ωn) * ((n : ℝ) / ‖w‖) ^ m := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right hasc hC) ?_ (by positivity) (by positivity))
            (by positivity)
          rw [zpow_neg, zpow_natCast, show Ωn = ωn + (Ωn - ωn) by omega,
            pow_add ((n : ℝ) / ‖w‖) ωn (Ωn - ωn), pow_add r ωn (Ωn - ωn), mul_inv]
          calc ((n : ℝ) / ‖w‖) ^ ωn * ((n : ℝ) / ‖w‖) ^ (Ωn - ωn)
              = (r⁻¹ ^ ωn * (r * (n : ℝ) / ‖w‖) ^ ωn) * ((n : ℝ) / ‖w‖) ^ (Ωn - ωn) := by
                rw [mul_div_assoc, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne',
                  one_pow, one_mul]
            _ ≤ (r⁻¹ ^ ωn * (r * (n : ℝ) / ‖w‖) ^ ωn) * r⁻¹ ^ (Ωn - ωn) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (hnw.trans_eq (one_div r)) _) (by positivity)
            _ = (r ^ ωn)⁻¹ * (r ^ (Ωn - ωn))⁻¹ * (r * (n : ℝ) / ‖w‖) ^ ωn := by
                rw [inv_pow, inv_pow]; ring
      _ = Base * ((3 / 2 : ℝ) * ((n : ℝ) / ‖w‖)) ^ m := by dsimp only [Base]; rw [mul_pow]; ring
      _ ≤ Base * (3 / 4 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h34 m) hBase_nn
  have htail_sum : (∑' m : ℕ, ‖f (m + (Ωn - ωn) + (ωn - 1))‖) ≤ 4 * Base := by
    refine (Summable.tsum_le_tsum htail_term ((summable_nat_add_iff _).mpr hshift_s)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Base)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  calc (∑ k ∈ Finset.range (Ωn - ωn), ‖f (k + (ωn - 1))‖) + _
      ≤ ((Ωn - ωn : ℕ) : ℝ) * Base + 4 * Base :=
        add_le_add ((Finset.sum_le_sum hfin).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])) htail_sum
    _ ≤ 4 * (Ωn + p : ℝ) * Base := by
        have hsub : ((Ωn - ωn : ℕ) : ℝ) ≤ Ωn := by exact_mod_cast Nat.sub_le Ωn ωn
        have hΩ2 : (2 : ℝ) ≤ Ωn := by exact_mod_cast (by omega : 2 ≤ Ωn)
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
    _ = 4 * r ^ (-(Ωn : ℤ)) * (Ωn + p : ℝ) ^ (a + p + 1) * C * (r * (n : ℝ) / ‖w‖) ^ ωn := by
        dsimp only [Base]; rw [pow_succ]; ring

/-- Decay base $\alpha_0 = \chi r^{-\Omega} (e^4 (2a + 1))^\kappa$. -/
noncomputable def alphaZeroConst (a : ℕ) (χ r Ω κ : ℝ) : ℝ :=
  χ * r ^ (-Ω) * (Real.exp 4 * (2 * (a : ℝ) + 1)) ^ κ

/-- Definitional unfolding of `Papers.arxiv_2109_10136.alphaZeroConst`. -/
theorem alphaZeroConst_def (a : ℕ) (χ r Ω κ : ℝ) :
    alphaZeroConst a χ r Ω κ = χ * r ^ (-Ω) * (Real.exp 4 * (2 * (a : ℝ) + 1)) ^ κ := by rfl

/-- Positivity of `alphaZeroConst` when `0 < χ` and `0 < r`. -/
theorem alphaZeroConst_pos (a : ℕ) {χ r : ℝ} (hχ : 0 < χ) (hr : 0 < r) (Ω κ : ℝ) :
    0 < alphaZeroConst a χ r Ω κ := by rw [alphaZeroConst_def]; positivity

/-- Decay base $\alpha_{-1} = \chi r^{-\Omega} (2 e^4 (2a + 1))^\kappa$ at $z_0 = -1$. -/
noncomputable def alphaNegOneConst (a : ℕ) (χ r Ω κ : ℝ) : ℝ :=
  χ * r ^ (-Ω) * (2 * Real.exp 4 * (2 * (a : ℝ) + 1)) ^ κ

/-- Definitional unfolding of `Papers.arxiv_2109_10136.alphaNegOneConst`. -/
theorem alphaNegOneConst_def (a : ℕ) (χ r Ω κ : ℝ) :
    alphaNegOneConst a χ r Ω κ = χ * r ^ (-Ω) * (2 * Real.exp 4 * (2 * (a : ℝ) + 1)) ^ κ := by
  rfl

/-- Positivity of `alphaNegOneConst` when `0 < χ` and `0 < r`. -/
theorem alphaNegOneConst_pos (a : ℕ) {χ r : ℝ} (hχ : 0 < χ) (hr : 0 < r) (Ω κ : ℝ) :
    0 < alphaNegOneConst a χ r Ω κ := by rw [alphaNegOneConst_def]; positivity

/-- Decay base $\alpha_1 = \chi r^{-\Omega} q^{r + 1} (e^4 (2a + 1) q |z_0 (1 - z_0)|)^\kappa$
for the general polylogarithm linear form. -/
noncomputable def alphaOneConst (a : ℕ) (χ r Ω κ : ℝ) (q : ℕ) (z₀ : ℂ) : ℝ :=
  χ * r ^ (-Ω) * (q : ℝ) ^ (r + 1) *
    (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ κ

/-- Definitional unfolding of `Papers.arxiv_2109_10136.alphaOneConst`. -/
theorem alphaOneConst_def (a : ℕ) (χ r Ω κ : ℝ) (q : ℕ) (z₀ : ℂ) :
    alphaOneConst a χ r Ω κ q z₀ =
      χ * r ^ (-Ω) * (q : ℝ) ^ (r + 1) *
        (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ κ := by rfl

/-- Positivity of `alphaOneConst` when `0 < χ`, `0 < r`, `1 ≤ q`, `z₀ ≠ 0`, and `z₀ ≠ 1`. -/
theorem alphaOneConst_pos (a : ℕ) {χ r : ℝ} (hχ : 0 < χ) (hr : 0 < r) (Ω κ : ℝ)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz1 : z₀ ≠ 1) :
    0 < alphaOneConst a χ r Ω κ q z₀ := by
  rw [alphaOneConst_def]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hz_pos : 0 < ‖z₀ * (1 - z₀)‖ :=
    norm_pos_iff.mpr (mul_ne_zero hz0 (sub_ne_zero.mpr hz1.symm))
  positivity

private lemma choose_le_pow_div_factorial (N m : ℕ) :
    (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := by
  have h1 : N.choose m * m.factorial ≤ N ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N m
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mpr (by exact_mod_cast h1)

private lemma tsum_one_div_sq_shift_le (s₀ : ℕ) :
    (∑' t : ℕ, (1 : ℝ) / ((s₀ + 1 + t : ℕ) : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have hzeta := hasSum_zeta_two
  refine (Summable.tsum_le_tsum (g := fun n : ℕ ↦ (1 : ℝ) / ((n + (s₀ + 1) : ℕ) : ℝ) ^ 2)
    (fun t ↦ by rw [add_comm t])
    (((summable_nat_add_iff (s₀ + 1)).mpr hzeta.summable).congr fun t ↦ by rw [add_comm t])
    ((summable_nat_add_iff (s₀ + 1)).mpr hzeta.summable)).trans ?_
  have hsplit := hzeta.summable.sum_add_tsum_nat_add (s₀ + 1)
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (s₀ + 1), (1 : ℝ) / (i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [hzeta.tsum_eq]

private lemma tsum_choose_div_pow_inf_le {rn k ωn : ℕ} (hrn : 1 ≤ rn) (hk : rn + 2 ≤ k)
    (hkω : k + 1 ≤ ωn) :
    Summable (fun t : ℕ ↦
      ((t + k - 1).choose (k - 1) : ℝ) * ((rn : ℝ) / ((rn + 1 + t : ℕ) : ℝ)) ^ ωn) ∧
    (∑' t : ℕ, ((t + k - 1).choose (k - 1) : ℝ) * ((rn : ℝ) / ((rn + 1 + t : ℕ) : ℝ)) ^ ωn) ≤
      (rn : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6) := by
  have hrn_pos : 0 < (rn : ℝ) := by exact_mod_cast hrn
  let g : ℕ → ℝ := fun t ↦
    (rn : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * ((1 : ℝ) / ((rn + 1 + t : ℕ) : ℝ) ^ 2)
  have hg_sum : Summable g :=
    (((summable_nat_add_iff (rn + 1)).mpr hasSum_zeta_two.summable).congr
      fun t ↦ by rw [add_comm t]).mul_left _
  have hterm : ∀ t : ℕ,
      ((t + k - 1).choose (k - 1) : ℝ) * ((rn : ℝ) / ((rn + 1 + t : ℕ) : ℝ)) ^ ωn ≤ g t := by
    intro t
    set T : ℝ := ((rn + 1 + t : ℕ) : ℝ)
    have hT_pos : 0 < T := by positivity
    have hrt1 : (rn : ℝ) / T ≤ 1 :=
      (div_le_one hT_pos).mpr (by dsimp only [T]; push_cast; linarith)
    have hlin : ((t + k - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrn_pos]
      have h1 : (t + (k - 1)) * rn ≤ (k - 1) * (rn + 1 + t) := by
        have hk2 : rn + 1 ≤ k - 1 := by omega
        nlinarith
      have h2 : (t + k - 1 : ℕ) = t + (k - 1) := by omega
      rw [h2]; dsimp only [T]; exact_mod_cast h1
    have hch : ((t + k - 1).choose (k - 1) : ℝ) ≤
        (((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
      (choose_le_pow_div_factorial _ _).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin _) (by positivity))
    have hexp := Real.pow_div_factorial_le_exp ((k - 1 : ℕ) : ℝ) (Nat.cast_nonneg (k - 1)) (k - 1)
    have hpow_split : ((rn : ℝ) / T) ^ ωn ≤
        ((rn : ℝ) / T) ^ (k - 1) * ((rn : ℝ) / T) ^ 2 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) hrt1 (by omega)
    calc ((t + k - 1).choose (k - 1) : ℝ) * ((rn : ℝ) / T) ^ ωn
        ≤ ((((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (((rn : ℝ) / T) ^ (k - 1) * ((rn : ℝ) / T) ^ 2) :=
          mul_le_mul hch hpow_split (by positivity) (by positivity)
      _ = (((k - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            ((rn : ℝ) ^ 2 * ((1 : ℝ) / T ^ 2)) := by
          rw [mul_pow, div_pow, div_pow, div_pow]
          field_simp [hrn_pos.ne', hT_pos.ne',
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)) : ((k - 1).factorial : ℝ) ≠ 0)]
      _ ≤ Real.exp (k - 1 : ℕ) * ((rn : ℝ) ^ 2 * ((1 : ℝ) / T ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = g t := by dsimp only [g, T]; ring
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hg_sum, ?_⟩
  exact (Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hg_sum) hg_sum).trans
    (by dsimp only [g]; rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_one_div_sq_shift_le rn) (by positivity))

private lemma tsum_choose_div_pow_zero_le {rn k ωn : ℕ} (hrn : 1 ≤ rn) (hk : 2 * rn + 2 ≤ k)
    (hkω : k + 1 ≤ ωn) :
    Summable (fun t : ℕ ↦
      ((k - 1 + t).choose (k - 1) : ℝ) * ((rn : ℝ) / ((k - 1 - rn + t : ℕ) : ℝ)) ^ ωn) ∧
    (∑' t : ℕ,
      ((k - 1 + t).choose (k - 1) : ℝ) * ((rn : ℝ) / ((k - 1 - rn + t : ℕ) : ℝ)) ^ ωn) ≤
      (rn : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6) := by
  have hrn_pos : 0 < (rn : ℝ) := by exact_mod_cast hrn
  let s₀ : ℕ := k - 2 - rn
  have hs₀_eq : ∀ t : ℕ, k - 1 - rn + t = s₀ + 1 + t := fun _ ↦ by omega
  let g : ℕ → ℝ := fun t ↦
    (rn : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * ((1 : ℝ) / ((s₀ + 1 + t : ℕ) : ℝ) ^ 2)
  have hg_sum : Summable g :=
    (((summable_nat_add_iff (s₀ + 1)).mpr hasSum_zeta_two.summable).congr
      fun t ↦ by rw [add_comm t]).mul_left _
  have hterm : ∀ t : ℕ,
      ((k - 1 + t).choose (k - 1) : ℝ) * ((rn : ℝ) / ((k - 1 - rn + t : ℕ) : ℝ)) ^ ωn ≤ g t := by
    intro t
    set T : ℝ := ((k - 1 - rn + t : ℕ) : ℝ)
    have hT_pos : 0 < T := by dsimp only [T]; exact_mod_cast (by omega : 0 < k - 1 - rn + t)
    have hrt1 : (rn : ℝ) / T ≤ 1 :=
      (div_le_one hT_pos).mpr (by dsimp only [T]; exact_mod_cast (by omega : rn ≤ k - 1 - rn + t))
    have hlin : ((k - 1 + t : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrn_pos]
      have h1 : (k - 1 + t) * rn ≤ (k - 1) * (k - 1 - rn + t) := by
        have hsub : k - 1 - rn + rn = k - 1 := by omega
        have hk2 : 2 * rn + 1 ≤ k - 1 := by omega
        zify [show rn ≤ k - 1 by omega] at *; nlinarith
      dsimp only [T]; exact_mod_cast h1
    have hch : ((k - 1 + t).choose (k - 1) : ℝ) ≤
        (((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T) ^ (k - 1) / ((k - 1).factorial : ℝ) :=
      (choose_le_pow_div_factorial _ _).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin _) (by positivity))
    have hexp := Real.pow_div_factorial_le_exp ((k - 1 : ℕ) : ℝ) (Nat.cast_nonneg (k - 1)) (k - 1)
    have hpow_split : ((rn : ℝ) / T) ^ ωn ≤
        ((rn : ℝ) / T) ^ (k - 1) * ((rn : ℝ) / T) ^ 2 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) hrt1 (by omega)
    calc ((k - 1 + t).choose (k - 1) : ℝ) * ((rn : ℝ) / T) ^ ωn
        ≤ ((((k - 1 : ℕ) : ℝ) / (rn : ℝ) * T) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            (((rn : ℝ) / T) ^ (k - 1) * ((rn : ℝ) / T) ^ 2) :=
          mul_le_mul hch hpow_split (by positivity) (by positivity)
      _ = (((k - 1 : ℕ) : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
            ((rn : ℝ) ^ 2 * ((1 : ℝ) / T ^ 2)) := by
          rw [mul_pow, div_pow, div_pow, div_pow]
          field_simp [hrn_pos.ne', hT_pos.ne',
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)) : ((k - 1).factorial : ℝ) ≠ 0)]
      _ ≤ Real.exp (k - 1 : ℕ) * ((rn : ℝ) ^ 2 * ((1 : ℝ) / T ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = g t := by dsimp only [g, T]; rw [hs₀_eq t]; ring
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hg_sum, ?_⟩
  exact (Summable.tsum_le_tsum hterm
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hg_sum) hg_sum).trans
    (by dsimp only [g]; rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_one_div_sq_shift_le s₀) (by positivity))

private lemma exp_mul_rpow_le_rpow_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ε' > 0, ∀ n : ℕ, Real.exp (ε' * (n : ℝ)) * α ^ (n : ℝ) ≤ α ^ ((1 - ε) * (n : ℝ)) := by
  have hlog : Real.log α < 0 := Real.log_neg hα0 hα1
  refine ⟨ε * (-Real.log α), mul_pos hε (neg_pos.mpr hlog), fun n ↦ (?_ : _ = _).le⟩
  rw [Real.rpow_def_of_pos hα0, Real.rpow_def_of_pos hα0, ← Real.exp_add]
  congr 1; ring

/-- `k`-explicit asymptotic upper bound on
`‖(δ_k / (k - 1)!) * iteratedDeriv (k - 1) (seriesInfClosed ...) z₀‖` for `rn n + 2 ≤ k ≤ κ * n`
and `1 ≤ ‖z₀‖, z₀ ≠ 1`. -/
theorem seriesInfClosed_iteratedDeriv_k_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          Real.exp (ε * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
            ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ)) := by
  intro ε hε
  have hχ_pos : 0 < χ := zero_lt_one.trans_le hχ
  have hr_pos : 0 < r := by linarith
  have hω_pos : 0 < ω := by linarith
  have hΩ_pos : 0 < Ω := by linarith
  let ε₁ : ℝ := ε / (2 * (1 + Real.log χ))
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith [Real.log_nonneg hχ])
  have hdel_ev : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom (a + h) (rn n + n) k : ℕ) : ℝ) ≤
        (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (deltaDenom_eventually_le (by omega : 1 ≤ a + h))
    refine eventually_atTop.mpr ⟨N₀, fun n hn k hk ↦ (hN₀ (rn n + n) (by omega) k hk).trans ?_⟩
    refine pow_le_pow_left₀ (by positivity) ?_ _; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : a + h + 1 ≤ 2 * a + 1))
      (Real.exp_pos 3).le
  let Cpoly : ℝ := 4 * ((Ω + a : ℝ) ^ (2 * a + 1)) * r ^ 2 * (Real.pi ^ 2 / 6)
  have hpoly_ev := eventually_pow_mul_le_exp (C := Cpoly) (half_pos hε) (2 * a + 3)
  have hlarge_n : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ (ω - κ) * (n : ℝ) ∧ (6 * (a : ℝ)) ≤ Ω * (n : ℝ) ∧ (a : ℝ) < ω * (n : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / (ω - κ)) (max ((6 * (a : ℝ)) / Ω) ((a : ℝ) / ω)))
    refine eventually_atTop.mpr ⟨max 1 N₁, fun n hn ↦ ⟨le_of_max_le_left hn, ?_, ?_, ?_⟩⟩
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      have hlt : 1 / (ω - κ) < n := (le_max_left _ _).trans_lt (hN₁.trans_le hnN)
      exact ((div_lt_iff₀ (by linarith)).mp hlt).le.trans_eq (mul_comm _ _)
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      have hlt : (6 * (a : ℝ)) / Ω < n :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hN₁.trans_le hnN)
      exact ((div_lt_iff₀ hΩ_pos).mp hlt).le.trans_eq (mul_comm _ _)
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      have hlt : (a : ℝ) / ω < n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hN₁.trans_le hnN)
      exact ((div_lt_iff₀ hω_pos).mp hlt).trans_eq (mul_comm _ _)
  filter_upwards [h_c_bound ε₁ hε₁, h_A_bound ε₁ hε₁,
    (hdel_ev.and (hpoly_ev.and hlarge_n)).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self Nset)]
    with n hc_n hA_n ⟨hdel_n, hpoly_n, hn1, hωκ_n, hΩ6_n, haω_n⟩ hnN p hp k hkrn hkκ
  have hrn_eq := hrn n hnN; have hωn_eq := hωn n hnN; have hΩn_eq := hΩn n hnN
  have hrn_ge : n ≤ rn n := by
    exact_mod_cast ((one_mul (n : ℝ)).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))).trans_eq hrn_eq.symm
  have hrn1 : 1 ≤ rn n := hn1.trans hrn_ge
  have hk1 : 1 ≤ k := by omega
  have hkω : k + 1 ≤ ωn n := by
    exact_mod_cast (by linarith : (k : ℝ) + 1 ≤ (ωn n : ℝ))
  have hωΩ_nat : ωn n ≤ Ωn n := by
    exact_mod_cast (hωn_eq.trans_le
      (mul_le_mul_of_nonneg_right hωΩ (Nat.cast_nonneg n))).trans_eq hΩn_eq.symm
  have hΩ6_nat : 6 * a ≤ Ωn n := by exact_mod_cast (hΩ6_n.trans_eq hΩn_eq.symm)
  have had_nat : a < ωn n := by exact_mod_cast (haω_n.trans_eq hωn_eq.symm)
  rw [iteratedDeriv_seriesInfClosed a n (rn n) p (ωn n) k (c n) hrn_ge (h_vanish n hnN)
    hk1 hkω hz hz1]
  have hfac_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel : ∀ S : ℂ,
      ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) * S) =
      (deltaDenom (a + h) (rn n + n) k : ℂ) * (-1 : ℂ) ^ (k - 1) * S := fun S ↦ by
    field_simp [hfac_ne]
  rw [hcancel]
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
  have hsum_in := summable_iteratedDeriv_seriesInf_terms a n (rn n) p (ωn n) k (c n) hrn_ge
    (h_vanish n hnN) hk1 hkω hz
  let C_n : ℝ := χ ^ ((1 + ε₁) * (n : ℝ))
  have hC_nn : 0 ≤ C_n := Real.rpow_nonneg hχ_pos.le _
  let K_n : ℝ := 4 * r ^ (-(Ωn n : ℤ)) * (Ωn n + p : ℝ) ^ (a + p + 1) * C_n
  obtain ⟨hch_sum, hch_le⟩ := tsum_choose_div_pow_inf_le hrn1 hkrn hkω
  have hterm_le : ∀ t : ℕ,
      ‖ratFnDeriv a n (c n) p ((rn n + 1 + t : ℕ) : ℂ) *
        ((t + k - 1).choose (k - 1) : ℂ) * z₀ ^ (-(t + k : ℤ))‖ ≤
        K_n * (((t + k - 1).choose (k - 1) : ℝ) *
          ((rn n : ℝ) / ((rn n + 1 + t : ℕ) : ℝ)) ^ ωn n) := by
    intro t
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_zpow, zpow_neg]
    have hz_inv : (‖z₀‖ ^ (t + k : ℤ))⁻¹ ≤ 1 := by
      rw [← Nat.cast_add, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
    have hw_norm : ‖((rn n + 1 + t : ℕ) : ℂ)‖ = ((rn n + 1 + t : ℕ) : ℝ) := Complex.norm_natCast _
    have hw_ge : r * (n : ℝ) ≤ ‖((rn n + 1 + t : ℕ) : ℂ)‖ := by
      rw [hw_norm, ← hrn_eq]; exact_mod_cast (by omega : rn n ≤ rn n + 1 + t)
    have hrat := norm_ratFnDeriv_le_of_vanish ha hn1 (hp.trans hh) (by omega) hωΩ_nat hΩ6_nat
      had_nat hr hC_nn (h_vanish n hnN) hc_n hA_n hw_ge
    rw [hw_norm, ← hrn_eq] at hrat
    calc ‖ratFnDeriv a n (c n) p ((rn n + 1 + t : ℕ) : ℂ)‖ *
          ((t + k - 1).choose (k - 1) : ℝ) * (‖z₀‖ ^ (t + k : ℤ))⁻¹
        ≤ ‖ratFnDeriv a n (c n) p ((rn n + 1 + t : ℕ) : ℂ)‖ *
            ((t + k - 1).choose (k - 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hz_inv (by positivity)
      _ ≤ (K_n * ((rn n : ℝ) / ((rn n + 1 + t : ℕ) : ℝ)) ^ ωn n) *
            ((t + k - 1).choose (k - 1) : ℝ) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right
            (by simpa only [K_n, hrn_eq] using hrat) (by positivity)
      _ = _ := by ring
  have htsum_bd : ‖∑' t : ℕ, ratFnDeriv a n (c n) p ((rn n + 1 + t : ℕ) : ℂ) *
      ((t + k - 1).choose (k - 1) : ℂ) * z₀ ^ (-(t + k : ℤ))‖ ≤
      K_n * ((rn n : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6)) :=
    (norm_tsum_le_tsum_norm hsum_in).trans
      ((Summable.tsum_le_tsum hterm_le hsum_in (hch_sum.mul_left K_n)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hch_le (by positivity)))
  have hΩ_pow : (Ωn n + p : ℝ) ^ (a + p + 1) ≤
      (Ω + a : ℝ) ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1) := by
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hp_le : (p : ℝ) ≤ (a : ℝ) * (n : ℝ) :=
      ((by exact_mod_cast (hp.trans hh) : (p : ℝ) ≤ a).trans_eq (mul_one _).symm).trans
        (mul_le_mul_of_nonneg_left hn1R (Nat.cast_nonneg a))
    have hbase_le : (Ωn n + p : ℝ) ≤ (Ω + a : ℝ) * (n : ℝ) := by
      have : (Ω + a : ℝ) * (n : ℝ) = Ω * (n : ℝ) + (a : ℝ) * (n : ℝ) := add_mul _ _ _
      linarith [hΩn_eq]
    have hbase_ge : 1 ≤ (Ω + a : ℝ) * (n : ℝ) := by
      have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact one_le_mul_of_one_le_of_one_le (by linarith) hn1R
    exact ((pow_le_pow_left₀ (by positivity) hbase_le _).trans
      (pow_le_pow_right₀ hbase_ge (by omega : a + p + 1 ≤ 2 * a + 1))).trans_eq (mul_pow _ _ _)
  have hpoly_step : 4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (rn n : ℝ) ^ 2 * (Real.pi ^ 2 / 6) ≤
      Real.exp (ε / 2 * (n : ℝ)) := by
    refine (?_ : _ ≤ Cpoly * (n : ℝ) ^ (2 * a + 3)).trans hpoly_n
    rw [hrn_eq]
    calc 4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (r * (n : ℝ)) ^ 2 * (Real.pi ^ 2 / 6)
        ≤ 4 * ((Ω + a : ℝ) ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1)) *
            (r * (n : ℝ)) ^ 2 * (Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΩ_pow (by positivity)) (by positivity)) (by positivity)
      _ = Cpoly * (n : ℝ) ^ (2 * a + 3) := by dsimp only [Cpoly]; ring
  have hχ_step : C_n * r ^ (-(Ωn n : ℤ)) ≤
      Real.exp (ε / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) := by
    have hε₁_log : ε₁ * Real.log χ ≤ ε / 2 := by
      dsimp only [ε₁]
      have hlog_nn : 0 ≤ Real.log χ := Real.log_nonneg hχ
      rw [div_mul_eq_mul_div, mul_comm ε, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hr_zpow : r ^ (-(Ωn n : ℤ)) = (r ^ (-Ω)) ^ (n : ℝ) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, hΩn_eq, ← Real.rpow_mul hr_pos.le]
      congr 1; ring
    rw [hr_zpow, Real.mul_rpow hχ_pos.le (by positivity)]
    dsimp only [C_n]
    rw [show (1 + ε₁) * (n : ℝ) = (n : ℝ) + ε₁ * (n : ℝ) by ring, Real.rpow_add hχ_pos,
      mul_comm (χ ^ (n : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_def_of_pos hχ_pos, show Real.log χ * (ε₁ * (n : ℝ)) =
      (ε₁ * Real.log χ) * (n : ℝ) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε₁_log (Nat.cast_nonneg n))
  calc (deltaDenom (a + h) (rn n + n) k : ℝ) * ‖∑' t : ℕ, _‖
      ≤ ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k) *
          (K_n * ((rn n : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6))) :=
        mul_le_mul (hdel_n k hk1) htsum_bd (norm_nonneg _) (by positivity)
    _ = (4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (rn n : ℝ) ^ 2 * (Real.pi ^ 2 / 6)) *
          (C_n * r ^ (-(Ωn n : ℤ))) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ)) := by
        dsimp only [K_n]; ring
    _ ≤ Real.exp (ε / 2 * (n : ℝ)) * (Real.exp (ε / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ)) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpoly_step hχ_step (by positivity) (by positivity))
          (by positivity)
    _ = Real.exp (ε * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ)) := by
        rw [← mul_assoc (Real.exp _), ← Real.exp_add,
          show ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) = ε * (n : ℝ) by ring]

/-- Unconditional asymptotic upper bound `≤ exp (ε * n) * alphaZeroConst ^ n` on
`‖(δ_k / (k - 1)!) * iteratedDeriv (k - 1) (seriesInfClosed ...) z₀‖` for `1 ≤ ‖z₀‖, z₀ ≠ 1` and
`rn n + 2 ≤ k ≤ κ * n`. -/
theorem seriesInfClosed_iteratedDeriv_eventually_le_exp {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
  intro ε hε
  filter_upwards [seriesInfClosed_iteratedDeriv_k_eventually_le ha hh hχ hr hκ hκω hωΩ hΩa hz hz1
    hrn hωn hΩn h_vanish h_c_bound h_A_bound ε hε,
    mem_inf_of_right (mem_principal_self Nset)] with n hn hnN p hp k hkrn hkκ
  refine (hn p hp k hkrn hkκ).trans ?_
  have hNr : ((rn n + n : ℕ) : ℝ) = (r + 1) * (n : ℝ) := by rw [Nat.cast_add, hrn n hnN]; ring
  have hmax : ((max (rn n + n) k : ℕ) : ℝ) ≤ κ * (n : ℝ) := by
    rw [Nat.cast_max, hNr]; exact max_le (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n)) hkκ
  have hb1 : 1 ≤ Real.exp 3 * (2 * (a : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have h1 : (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k ≤
      (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb1 hmax
  have h2 : Real.exp (k - 1 : ℕ) ≤ (Real.exp 1) ^ (κ * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    linarith
  calc Real.exp (ε * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
        ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ))
      ≤ Real.exp (ε * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) * (Real.exp 1) ^ (κ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
          (by positivity)
    _ = Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
        rw [alphaZeroConst_def, ← Real.mul_rpow (by positivity) (by positivity),
          show Real.exp 3 * (2 * (a : ℝ) + 1) * Real.exp 1 = Real.exp 4 * (2 * (a : ℝ) + 1) by
            rw [mul_right_comm, ← Real.exp_add]; norm_num,
          Real.rpow_mul (by positivity), mul_assoc,
          ← Real.mul_rpow (by positivity) (by positivity)]

/-- Power-decay bound `≤ alphaZeroConst ^ ((1 - ε) * n)` for `seriesInfClosed` when
`alphaZeroConst a χ r Ω κ < 1`. -/
theorem seriesInfClosed_iteratedDeriv_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hα1 : alphaZeroConst a χ r Ω κ < 1)
    {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          (alphaZeroConst a χ r Ω κ) ^ ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub
    (alphaZeroConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ) hα1 hε
  filter_upwards [seriesInfClosed_iteratedDeriv_eventually_le_exp ha hh hχ hr hκ hκω hωΩ hΩa
    hz hz1 hrn hωn hΩn h_vanish h_c_bound h_A_bound ε' hε'] with n hn p hp k hkrn hkκ
  exact (hn p hp k hkrn hkκ).trans (hconv n)

/-- Unconditional asymptotic upper bound `≤ exp (ε * n) * alphaZeroConst ^ n` on
`‖(δ_k / (k - 1)!) * iteratedDeriv (k - 1) (seriesZeroClosed ...) z₀‖` for `‖z₀‖ ≤ 1, z₀ ≠ 1` and
`2 * rn n + 2 ≤ k ≤ κ * n`. -/
theorem seriesZeroClosed_iteratedDeriv_eventually_le_exp {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, 2 * rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesZeroClosed a n (rn n) p (c n)) z₀‖ ≤
          Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
  intro ε hε
  have hχ_pos : 0 < χ := zero_lt_one.trans_le hχ
  have hr_pos : 0 < r := by linarith
  have hω_pos : 0 < ω := by linarith
  have hΩ_pos : 0 < Ω := by linarith
  let ε₁ : ℝ := ε / (2 * (1 + Real.log χ))
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith [Real.log_nonneg hχ])
  have hdel_ev : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      ((deltaDenom (a + h) (rn n + n) k : ℕ) : ℝ) ≤
        (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k := by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (deltaDenom_eventually_le (by omega : 1 ≤ a + h))
    refine eventually_atTop.mpr ⟨N₀, fun n hn k hk ↦ (hN₀ (rn n + n) (by omega) k hk).trans ?_⟩
    refine pow_le_pow_left₀ (by positivity) ?_ _; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : a + h + 1 ≤ 2 * a + 1))
      (Real.exp_pos 3).le
  let Cpoly : ℝ := 4 * ((Ω + a : ℝ) ^ (2 * a + 1)) * r ^ 2 * (Real.pi ^ 2 / 6)
  have hpoly_ev := eventually_pow_mul_le_exp (C := Cpoly) (half_pos hε) (2 * a + 3)
  have hlarge_n : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 1 ≤ (ω - κ) * (n : ℝ) ∧ (6 * (a : ℝ)) ≤ Ω * (n : ℝ) ∧ (a : ℝ) < ω * (n : ℝ) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (1 / (ω - κ)) (max ((6 * (a : ℝ)) / Ω) ((a : ℝ) / ω)))
    refine eventually_atTop.mpr ⟨max 1 N₁, fun n hn ↦ ⟨le_of_max_le_left hn, ?_, ?_, ?_⟩⟩
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      have hlt : 1 / (ω - κ) < n := (le_max_left _ _).trans_lt (hN₁.trans_le hnN)
      exact ((div_lt_iff₀ (by linarith)).mp hlt).le.trans_eq (mul_comm _ _)
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      exact ((div_lt_iff₀ hΩ_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt
        (hN₁.trans_le hnN))).le.trans_eq (mul_comm _ _)
    · have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      exact ((div_lt_iff₀ hω_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt
        (hN₁.trans_le hnN))).trans_eq (mul_comm _ _)
  filter_upwards [h_c_bound ε₁ hε₁, h_A_bound ε₁ hε₁,
    (hdel_ev.and (hpoly_ev.and hlarge_n)).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self Nset)]
    with n hc_n hA_n ⟨hdel_n, hpoly_n, hn1, hωκ_n, hΩ6_n, haω_n⟩ hnN p hp k hk2rn hkκ
  have hrn_eq := hrn n hnN; have hωn_eq := hωn n hnN; have hΩn_eq := hΩn n hnN
  have hrn_ge : n ≤ rn n := by
    exact_mod_cast ((one_mul (n : ℝ)).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))).trans_eq hrn_eq.symm
  have hrn1 : 1 ≤ rn n := hn1.trans hrn_ge
  have hk1 : 1 ≤ k := by omega
  have hkω : k + 1 ≤ ωn n := by exact_mod_cast (by linarith : (k : ℝ) + 1 ≤ (ωn n : ℝ))
  have hωΩ_nat : ωn n ≤ Ωn n := by
    exact_mod_cast (hωn_eq.trans_le
      (mul_le_mul_of_nonneg_right hωΩ (Nat.cast_nonneg n))).trans_eq hΩn_eq.symm
  have hΩ6_nat : 6 * a ≤ Ωn n := by exact_mod_cast (hΩ6_n.trans_eq hΩn_eq.symm)
  have had_nat : a < ωn n := by exact_mod_cast (haω_n.trans_eq hωn_eq.symm)
  rw [iteratedDeriv_seriesZeroClosed a n (rn n) p (ωn n) k (c n) hrn_ge (h_vanish n hnN)
    hk2rn hkω hz hz1]
  have hfac_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel : ∀ S : ℂ,
      ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
        (((k - 1).factorial : ℂ) * S) =
      (deltaDenom (a + h) (rn n + n) k : ℂ) * S := fun S ↦ by field_simp [hfac_ne]
  rw [hcancel, norm_mul, Complex.norm_natCast]
  have hsum_zero := summable_iteratedDeriv_seriesZero_terms a n (rn n) p (ωn n) k (c n) hrn_ge
    (h_vanish n hnN) hk2rn hkω hz
  let C_n : ℝ := χ ^ ((1 + ε₁) * (n : ℝ))
  have hC_nn : 0 ≤ C_n := Real.rpow_nonneg hχ_pos.le _
  let K_n : ℝ := 4 * r ^ (-(Ωn n : ℤ)) * (Ωn n + p : ℝ) ^ (a + p + 1) * C_n
  obtain ⟨hch_sum, hch_le⟩ := tsum_choose_div_pow_zero_le hrn1 hk2rn hkω
  have hterm_le : ∀ t : ℕ,
      ‖ratFnDeriv a n (c n) p (-((k - 1 - rn n + t : ℕ) : ℂ)) *
        ((k - 1 + t).choose (k - 1) : ℂ) * z₀ ^ t‖ ≤
        K_n * (((k - 1 + t).choose (k - 1) : ℝ) *
          ((rn n : ℝ) / ((k - 1 - rn n + t : ℕ) : ℝ)) ^ ωn n) := by
    intro t
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hzt : ‖z₀‖ ^ t ≤ 1 := pow_le_one₀ (norm_nonneg z₀) hz
    have hw_norm : ‖-((k - 1 - rn n + t : ℕ) : ℂ)‖ = ((k - 1 - rn n + t : ℕ) : ℝ) := by
      rw [norm_neg, Complex.norm_natCast]
    have hw_ge : r * (n : ℝ) ≤ ‖-((k - 1 - rn n + t : ℕ) : ℂ)‖ := by
      rw [hw_norm, ← hrn_eq]; exact_mod_cast (by omega : rn n ≤ k - 1 - rn n + t)
    have hrat := norm_ratFnDeriv_le_of_vanish ha hn1 (hp.trans hh) (by omega) hωΩ_nat hΩ6_nat
      had_nat hr hC_nn (h_vanish n hnN) hc_n hA_n hw_ge
    rw [hw_norm, ← hrn_eq] at hrat
    calc ‖ratFnDeriv a n (c n) p (-((k - 1 - rn n + t : ℕ) : ℂ))‖ *
          ((k - 1 + t).choose (k - 1) : ℝ) * ‖z₀‖ ^ t
        ≤ ‖ratFnDeriv a n (c n) p (-((k - 1 - rn n + t : ℕ) : ℂ))‖ *
            ((k - 1 + t).choose (k - 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hzt (by positivity)
      _ ≤ (K_n * ((rn n : ℝ) / ((k - 1 - rn n + t : ℕ) : ℝ)) ^ ωn n) *
            ((k - 1 + t).choose (k - 1) : ℝ) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right
            (by simpa only [K_n, hrn_eq] using hrat) (by positivity)
      _ = _ := by ring
  have htsum_bd : ‖∑' t : ℕ, ratFnDeriv a n (c n) p (-((k - 1 - rn n + t : ℕ) : ℂ)) *
      ((k - 1 + t).choose (k - 1) : ℂ) * z₀ ^ t‖ ≤
      K_n * ((rn n : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6)) :=
    (norm_tsum_le_tsum_norm hsum_zero).trans
      ((Summable.tsum_le_tsum hterm_le hsum_zero (hch_sum.mul_left K_n)).trans
        (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hch_le (by positivity)))
  have hΩ_pow : (Ωn n + p : ℝ) ^ (a + p + 1) ≤
      (Ω + a : ℝ) ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1) := by
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hp_le : (p : ℝ) ≤ (a : ℝ) * (n : ℝ) :=
      ((by exact_mod_cast (hp.trans hh) : (p : ℝ) ≤ a).trans_eq (mul_one _).symm).trans
        (mul_le_mul_of_nonneg_left hn1R (Nat.cast_nonneg a))
    have hbase_le : (Ωn n + p : ℝ) ≤ (Ω + a : ℝ) * (n : ℝ) := by
      have : (Ω + a : ℝ) * (n : ℝ) = Ω * (n : ℝ) + (a : ℝ) * (n : ℝ) := add_mul _ _ _
      linarith [hΩn_eq]
    have hbase_ge : 1 ≤ (Ω + a : ℝ) * (n : ℝ) := by
      have ha1R : (1 : ℝ) ≤ a := by exact_mod_cast ha
      exact one_le_mul_of_one_le_of_one_le (by linarith) hn1R
    exact ((pow_le_pow_left₀ (by positivity) hbase_le _).trans
      (pow_le_pow_right₀ hbase_ge (by omega : a + p + 1 ≤ 2 * a + 1))).trans_eq (mul_pow _ _ _)
  have hpoly_step : 4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (rn n : ℝ) ^ 2 * (Real.pi ^ 2 / 6) ≤
      Real.exp (ε / 2 * (n : ℝ)) := by
    refine (?_ : _ ≤ Cpoly * (n : ℝ) ^ (2 * a + 3)).trans hpoly_n
    rw [hrn_eq]
    calc 4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (r * (n : ℝ)) ^ 2 * (Real.pi ^ 2 / 6)
        ≤ 4 * ((Ω + a : ℝ) ^ (2 * a + 1) * (n : ℝ) ^ (2 * a + 1)) *
            (r * (n : ℝ)) ^ 2 * (Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΩ_pow (by positivity)) (by positivity)) (by positivity)
      _ = Cpoly * (n : ℝ) ^ (2 * a + 3) := by dsimp only [Cpoly]; ring
  have hχ_step : C_n * r ^ (-(Ωn n : ℤ)) ≤
      Real.exp (ε / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) := by
    have hε₁_log : ε₁ * Real.log χ ≤ ε / 2 := by
      dsimp only [ε₁]
      have hlog_nn : 0 ≤ Real.log χ := Real.log_nonneg hχ
      rw [div_mul_eq_mul_div, mul_comm ε, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hr_zpow : r ^ (-(Ωn n : ℤ)) = (r ^ (-Ω)) ^ (n : ℝ) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, hΩn_eq, ← Real.rpow_mul hr_pos.le]
      congr 1; ring
    rw [hr_zpow, Real.mul_rpow hχ_pos.le (by positivity)]
    dsimp only [C_n]
    rw [show (1 + ε₁) * (n : ℝ) = (n : ℝ) + ε₁ * (n : ℝ) by ring, Real.rpow_add hχ_pos,
      mul_comm (χ ^ (n : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_def_of_pos hχ_pos, show Real.log χ * (ε₁ * (n : ℝ)) =
      (ε₁ * Real.log χ) * (n : ℝ) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε₁_log (Nat.cast_nonneg n))
  have hNr : ((rn n + n : ℕ) : ℝ) = (r + 1) * (n : ℝ) := by rw [Nat.cast_add, hrn_eq]; ring
  have hmax : ((max (rn n + n) k : ℕ) : ℝ) ≤ κ * (n : ℝ) := by
    rw [Nat.cast_max, hNr]; exact max_le (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n)) hkκ
  have hb1 : 1 ≤ Real.exp 3 * (2 * (a : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have h1 : (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k ≤
      (Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb1 hmax
  have h2 : Real.exp (k - 1 : ℕ) ≤ (Real.exp 1) ^ (κ * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    linarith
  calc (deltaDenom (a + h) (rn n + n) k : ℝ) * ‖∑' t : ℕ, _‖
      ≤ ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k) *
          (K_n * ((rn n : ℝ) ^ 2 * Real.exp (k - 1 : ℕ) * (Real.pi ^ 2 / 6))) :=
        mul_le_mul (hdel_n k hk1) htsum_bd (norm_nonneg _) (by positivity)
    _ = (4 * (Ωn n + p : ℝ) ^ (a + p + 1) * (rn n : ℝ) ^ 2 * (Real.pi ^ 2 / 6)) *
          (C_n * r ^ (-(Ωn n : ℤ))) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ max (rn n + n) k * Real.exp (k - 1 : ℕ)) := by
        dsimp only [K_n]; ring
    _ ≤ Real.exp (ε / 2 * (n : ℝ)) * (Real.exp (ε / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ)) *
          ((Real.exp 3 * (2 * (a : ℝ) + 1)) ^ (κ * (n : ℝ)) * (Real.exp 1) ^ (κ * (n : ℝ))) :=
        mul_le_mul (mul_le_mul hpoly_step hχ_step (by positivity) (by positivity))
          (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
        rw [← mul_assoc (Real.exp _), ← Real.exp_add,
          show ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) = ε * (n : ℝ) by ring, alphaZeroConst_def,
          ← Real.mul_rpow (by positivity) (by positivity),
          show Real.exp 3 * (2 * (a : ℝ) + 1) * Real.exp 1 = Real.exp 4 * (2 * (a : ℝ) + 1) by
            rw [mul_right_comm, ← Real.exp_add]; norm_num,
          Real.rpow_mul (by positivity), mul_assoc,
          ← Real.mul_rpow (by positivity) (by positivity)]

/-- Power-decay bound `≤ alphaZeroConst ^ ((1 - ε) * n)` for `seriesZeroClosed` when
`alphaZeroConst a χ r Ω κ < 1`. -/
theorem seriesZeroClosed_iteratedDeriv_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hα1 : alphaZeroConst a χ r Ω κ < 1)
    {z₀ : ℂ} (hz : ‖z₀‖ ≤ 1) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, 2 * rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesZeroClosed a n (rn n) p (c n)) z₀‖ ≤
          (alphaZeroConst a χ r Ω κ) ^ ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub
    (alphaZeroConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ) hα1 hε
  filter_upwards [seriesZeroClosed_iteratedDeriv_eventually_le_exp ha hh hχ hr hκ hκω hωΩ hΩa
    hz hz1 hrn hωn hΩn h_vanish h_c_bound h_A_bound ε' hε'] with n hn p hp k hk2rn hkκ
  exact (hn p hp k hk2rn hkκ).trans (hconv n)

/-- Unconditional asymptotic upper bound `≤ exp (ε * n) * alphaZeroConst ^ n` on
`‖(δ_k / (k - 1)!) * S_{n, p}^{(k - 1)}(z₀)‖` for `‖z₀‖ = 1, z₀ ≠ 1` and
`2 * rn n + 2 ≤ k ≤ κ * n`. -/
theorem lemma_six_asymptotic_bound_exp {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {z₀ : ℂ} (hz : ‖z₀‖ = 1) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, 2 * rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesSymClosed a n (rn n) p (c n)) z₀‖ ≤
          Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
  intro ε hε
  have h2_ev := eventually_pow_mul_le_exp (C := (2 : ℝ)) (half_pos hε) 0
  filter_upwards [seriesInfClosed_iteratedDeriv_eventually_le_exp ha hh hχ hr hκ hκω hωΩ hΩa
    hz.ge hz1 hrn hωn hΩn h_vanish h_c_bound h_A_bound (ε / 2) (half_pos hε),
    seriesZeroClosed_iteratedDeriv_eventually_le_exp ha hh hχ hr hκ hκω hωΩ hΩa
    hz.le hz1 hrn hωn hΩn h_vanish h_c_bound h_A_bound (ε / 2) (half_pos hε),
    h2_ev.filter_mono inf_le_left] with n hinf hzero h2n p hp k hk2rn hkκ
  rw [pow_zero, mul_one] at h2n
  rw [iteratedDeriv_seriesSymClosed a n (rn n) p (k - 1) (c n)
    (norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero))
    (mem_polylogDomain_of_norm_le_one hz.le hz1)
    (inv_mem_polylogDomain_of_one_le_norm hz.ge hz1), mul_sub]
  refine (norm_sub_le _ _).trans ?_
  have hα0 := (alphaZeroConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ).le
  calc ‖_‖ + ‖_‖
      ≤ 2 * (Real.exp (ε / 2 * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ)) := by
        linarith [hinf p hp k (by omega) hkκ, hzero p hp k hk2rn hkκ]
    _ ≤ Real.exp (ε / 2 * (n : ℝ)) *
          (Real.exp (ε / 2 * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h2n (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hα0 _))
    _ = Real.exp (ε * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add, show ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) = ε * (n : ℝ) by
          ring]

/-- Power-decay bound `≤ alphaZeroConst ^ ((1 - ε) * n)` on
`‖(δ_k / (k - 1)!) * S_{n, p}^{(k - 1)}(z₀)‖` when `alphaZeroConst a χ r Ω κ < 1`. -/
theorem lemma_six_asymptotic_bound {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hα1 : alphaZeroConst a χ r Ω κ < 1)
    {z₀ : ℂ} (hz : ‖z₀‖ = 1) (hz1 : z₀ ≠ 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, 2 * rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesSymClosed a n (rn n) p (c n)) z₀‖ ≤
          (alphaZeroConst a χ r Ω κ) ^ ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub
    (alphaZeroConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ) hα1 hε
  filter_upwards [lemma_six_asymptotic_bound_exp ha hh hχ hr hκ hκω hωΩ hΩa
    hz hz1 hrn hωn hΩn h_vanish h_c_bound h_A_bound ε' hε'] with n hn p hp k hk2rn hkκ
  exact (hn p hp k hk2rn hkκ).trans (hconv n)

/-- Asymptotic upper bound on the linear form at `z₀ = -1`:
`‖(-2)^(k-1) * (δ_k / (k - 1)!) * S_{n, p}^{(k - 1)}(-1)‖ ≤ alphaNegOneConst ^ ((1 - ε) * n)`
when `alphaNegOneConst a χ r Ω κ < 1`. -/
theorem neg_one_linear_form_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a) (hα1 : alphaNegOneConst a χ r Ω κ < 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, 2 * rn n + 2 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖(-2 : ℂ) ^ (k - 1) * ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesSymClosed a n (rn n) p (c n)) (-1)‖ ≤
          (alphaNegOneConst a χ r Ω κ) ^ ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  have hα_pos := alphaNegOneConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub hα_pos hα1 hε
  filter_upwards [lemma_six_asymptotic_bound_exp ha hh hχ hr hκ hκω hωΩ hΩa
    (by norm_num : ‖(-1 : ℂ)‖ = 1) (by norm_num : (-1 : ℂ) ≠ 1)
    hrn hωn hΩn h_vanish h_c_bound h_A_bound ε' hε'] with n hn p hp k hk2rn hkκ
  rw [mul_assoc, norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
  have h2pow : (2 : ℝ) ^ (k - 1) ≤ (2 ^ κ) ^ (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    linarith
  have hα_eq : (alphaZeroConst a χ r Ω κ) ^ (n : ℝ) * (2 ^ κ) ^ (n : ℝ) =
      (alphaNegOneConst a χ r Ω κ) ^ (n : ℝ) := by
    rw [← Real.mul_rpow
      (alphaZeroConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ).le
      (by positivity), alphaZeroConst_def, alphaNegOneConst_def, mul_assoc _ _ ((2 : ℝ) ^ κ),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 3; ring
  exact ((mul_le_mul h2pow (hn p hp k hk2rn hkκ) (norm_nonneg _) (by positivity)).trans_eq
    (show (2 ^ κ) ^ (n : ℝ) * (Real.exp (ε' * (n : ℝ)) * (alphaZeroConst a χ r Ω κ) ^ (n : ℝ)) =
      Real.exp (ε' * (n : ℝ)) * (alphaNegOneConst a χ r Ω κ) ^ (n : ℝ) by
      rw [← hα_eq]; ring)).trans (hconv n)

/-- Asymptotic upper bound `≤ exp (ε * n) * alphaOneConst ^ n` on the denominator-cleared
polylogarithm linear form when `1 ≤ e^4 * (2a + 1) * q * ‖z₀ * (1 - z₀)‖`. -/
theorem polylog_linear_form_eventually_le_exp {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    (hbase1 : 1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + n + 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖(q : ℂ) ^ (rn n + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
            ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          Real.exp (ε * (n : ℝ)) * (alphaOneConst a χ r Ω κ q z₀) ^ (n : ℝ) := by
  intro ε hε
  let D : ℝ := Real.exp 3 * (2 * (a : ℝ) + 1)
  have hD_pos : 0 < D := by positivity
  have hD_ev := eventually_pow_mul_le_exp (C := D) (half_pos hε) 0
  filter_upwards [seriesInfClosed_iteratedDeriv_k_eventually_le ha hh hχ hr hκ hκω hωΩ hΩa hz hz1
    hrn hωn hΩn h_vanish h_c_bound h_A_bound (ε / 2) (half_pos hε),
    (hD_ev.and (eventually_ge_atTop 1)).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self Nset)] with n hn ⟨hDn, hn1⟩ hnN p hp k hkN hkκ
  rw [pow_zero, mul_one] at hDn
  have hk1 : 1 ≤ k := by omega
  have hkrn : rn n + 2 ≤ k := by omega
  have hNr : ((rn n + n : ℕ) : ℝ) = (r + 1) * (n : ℝ) := by rw [Nat.cast_add, hrn n hnN]; ring
  have hmax_eq : max (rn n + n) k = k := max_eq_right (by omega)
  have hpref : ‖(q : ℂ) ^ (rn n + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1)‖ =
      (q : ℝ) ^ (rn n + n) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
      show rn n + n + k - 1 = (rn n + n) + (k - 1) by omega, pow_add (q : ℝ),
      mul_pow, norm_mul, mul_pow]
    ring
  rw [mul_assoc (_ * _ * _), norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left (hn p hp k hkrn hkκ) (by positivity)).trans ?_
  rw [hmax_eq]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqr : (q : ℝ) ^ (rn n + n) = ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) := by
    rw [← Real.rpow_natCast, hNr, Real.rpow_mul hq0.le]
  let B : ℝ := Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hbase1
  have hB_pow : ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) *
      (D ^ k * Real.exp (k - 1 : ℕ)) ≤ D * (B ^ κ) ^ (n : ℝ) := by
    have hsplit : D ^ k = D * D ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hDe : D * Real.exp 1 = Real.exp 4 * (2 * (a : ℝ) + 1) := by
      dsimp only [D]; rw [mul_right_comm, ← Real.exp_add]; norm_num
    have hexp_pow : Real.exp (k - 1 : ℕ) = (Real.exp 1) ^ (k - 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hBk : B ^ (k - 1) ≤ (B ^ κ) ^ (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hbase1 ?_
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      linarith
    have hB_eq : (q : ℝ) * ‖z₀ * (1 - z₀)‖ * D * Real.exp 1 = B := by
      rw [mul_assoc ((q : ℝ) * _), hDe]; dsimp only [B]; ring
    calc ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * (D ^ k * Real.exp (k - 1 : ℕ))
        = D * (((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * D ^ (k - 1) * (Real.exp 1) ^ (k - 1)) := by
          rw [hsplit, hexp_pow]; ring
      _ = D * ((q : ℝ) * ‖z₀ * (1 - z₀)‖ * D * Real.exp 1) ^ (k - 1) := by
          rw [← mul_pow, ← mul_pow]
      _ = D * B ^ (k - 1) := by rw [hB_eq]
      _ ≤ D * (B ^ κ) ^ (n : ℝ) := mul_le_mul_of_nonneg_left hBk hD_pos.le
  have hα_eq : (χ * r ^ (-Ω)) ^ (n : ℝ) * ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * (B ^ κ) ^ (n : ℝ) =
      (alphaOneConst a χ r Ω κ q z₀) ^ (n : ℝ) := by
    have hχ0 : 0 < χ := zero_lt_one.trans_le hχ
    have hr0 : 0 < r := by linarith
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), alphaOneConst_def]
  calc (q : ℝ) ^ (rn n + n) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) *
        (Real.exp (ε / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
          (D ^ k * Real.exp (k - 1 : ℕ)))
      = ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * Real.exp (ε / 2 * (n : ℝ)) *
          (χ * r ^ (-Ω)) ^ (n : ℝ) *
          (((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * (D ^ k * Real.exp (k - 1 : ℕ))) := by
        rw [hqr]; ring
    _ ≤ ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * Real.exp (ε / 2 * (n : ℝ)) *
          (χ * r ^ (-Ω)) ^ (n : ℝ) * (D * (B ^ κ) ^ (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hB_pow (by positivity)
    _ ≤ ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * Real.exp (ε / 2 * (n : ℝ)) *
          (χ * r ^ (-Ω)) ^ (n : ℝ) * (Real.exp (ε / 2 * (n : ℝ)) * (B ^ κ) ^ (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDn (by positivity)) (by positivity)
    _ = (Real.exp (ε / 2 * (n : ℝ)) * Real.exp (ε / 2 * (n : ℝ))) *
          ((χ * r ^ (-Ω)) ^ (n : ℝ) * ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * (B ^ κ) ^ (n : ℝ)) := by
        ring
    _ = Real.exp (ε * (n : ℝ)) * (alphaOneConst a χ r Ω κ q z₀) ^ (n : ℝ) := by
        rw [← Real.exp_add, show ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) = ε * (n : ℝ) by ring, hα_eq]

/-- Power-decay bound `≤ alphaOneConst ^ ((1 - ε) * n)` on the denominator-cleared polylogarithm
linear form when `1 ≤ e^4 * (2a + 1) * q * ‖z₀ * (1 - z₀)‖` and `alphaOneConst < 1`. -/
theorem polylog_linear_form_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    (hbase1 : 1 ≤ Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)
    (hα1 : alphaOneConst a χ r Ω κ q z₀ < 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + n + 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖(q : ℂ) ^ (rn n + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
            ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          (alphaOneConst a χ r Ω κ q z₀) ^ ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  have hz0 : z₀ ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hz).ne'
  have hα_pos :=
    alphaOneConst_pos a (r := r) (zero_lt_one.trans_le hχ) (by linarith) Ω κ hq hz0 hz1
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub hα_pos hα1 hε
  filter_upwards [polylog_linear_form_eventually_le_exp ha hh hχ hr hκ hκω hωΩ hΩa hq hz hz1
    hbase1 hrn hωn hΩn h_vanish h_c_bound h_A_bound ε' hε'] with n hn p hp k hkN hkκ
  exact (hn p hp k hkN hkκ).trans (hconv n)

/-- Unconditional polylogarithm linear-form decay bound valid for every `z₀` (`1 ≤ ‖z₀‖, z₀ ≠ 1`)
with base `χ * r ^ (-Ω) * q ^ (r + 1) * (max 1 (e^4 * (2a + 1) * q * ‖z₀ * (1 - z₀)‖)) ^ κ`. -/
theorem polylog_linear_form_max_eventually_le {a h : ℕ} (ha : 1 ≤ a) (hh : h ≤ a)
    {χ r κ ω Ω : ℝ} (hχ : 1 ≤ χ) (hr : 2 ≤ r) (hκ : r + 1 ≤ κ) (hκω : κ < ω)
    (hωΩ : ω ≤ Ω) (hΩa : Ω < a)
    {q : ℕ} (hq : 1 ≤ q) {z₀ : ℂ} (hz : 1 ≤ ‖z₀‖) (hz1 : z₀ ≠ 1)
    (hα1 : χ * r ^ (-Ω) * (q : ℝ) ^ (r + 1) *
      (max 1 (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)) ^ κ < 1)
    {Nset : Set ℕ} {rn ωn Ωn : ℕ → ℕ}
    (hrn : ∀ n ∈ Nset, (rn n : ℝ) = r * (n : ℝ))
    (hωn : ∀ n ∈ Nset, (ωn n : ℝ) = ω * (n : ℝ))
    (hΩn : ∀ n ∈ Nset, (Ωn n : ℝ) = Ω * (n : ℝ))
    {c : ℕ → ℕ → ℕ → ℤ}
    (h_vanish : ∀ n ∈ Nset, ∀ d, 1 ≤ d → d < ωn n → laurentCoeff a n (c n) d = 0)
    (h_c_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ i₀ ∈ Finset.Icc 1 a, ∀ j₀ ∈ Finset.range (n + 1),
        |(c n i₀ j₀ : ℝ)| ≤ χ ^ ((1 + ε') * (n : ℝ)))
    (h_A_bound : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ d < Ωn n, |(laurentCoeff a n (c n) d : ℝ)| ≤
        r ^ ((d : ℤ) - (Ωn n : ℤ)) * (n : ℝ) ^ d * (d : ℝ) ^ a * χ ^ ((1 + ε') * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop ⊓ Filter.principal Nset,
      ∀ p ≤ h, ∀ k : ℕ, rn n + n + 1 ≤ k → (k : ℝ) ≤ κ * (n : ℝ) →
        ‖(q : ℂ) ^ (rn n + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1) *
            ((deltaDenom (a + h) (rn n + n) k : ℂ) / ((k - 1).factorial : ℂ)) *
            iteratedDeriv (k - 1) (seriesInfClosed a n (rn n) p (c n)) z₀‖ ≤
          (χ * r ^ (-Ω) * (q : ℝ) ^ (r + 1) *
            (max 1 (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)) ^ κ) ^
              ((1 - ε) * (n : ℝ)) := by
  intro ε hε
  let Bmax : ℝ := max 1 (Real.exp 4 * (2 * (a : ℝ) + 1) * (q : ℝ) * ‖z₀ * (1 - z₀)‖)
  let αm : ℝ := χ * r ^ (-Ω) * (q : ℝ) ^ (r + 1) * Bmax ^ κ
  have hχ0 : 0 < χ := zero_lt_one.trans_le hχ
  have hr0 : 0 < r := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hB1 : 1 ≤ Bmax := le_max_left _ _
  have hα_pos : 0 < αm := by
    dsimp only [αm]; have : 0 < Bmax := zero_lt_one.trans_le hB1; positivity
  obtain ⟨ε', hε', hconv⟩ := exp_mul_rpow_le_rpow_one_sub hα_pos hα1 hε
  let D : ℝ := Real.exp 3 * (2 * (a : ℝ) + 1)
  have hD_ev := eventually_pow_mul_le_exp (C := D) (half_pos hε') 0
  filter_upwards [seriesInfClosed_iteratedDeriv_k_eventually_le ha hh hχ hr hκ hκω hωΩ hΩa hz hz1
    hrn hωn hΩn h_vanish h_c_bound h_A_bound (ε' / 2) (half_pos hε'),
    (hD_ev.and (eventually_ge_atTop 1)).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self Nset)] with n hn ⟨hDn, hn1⟩ hnN p hp k hkN hkκ
  rw [pow_zero, mul_one] at hDn
  have hkrn : rn n + 2 ≤ k := by omega
  have hNr : ((rn n + n : ℕ) : ℝ) = (r + 1) * (n : ℝ) := by rw [Nat.cast_add, hrn n hnN]; ring
  have hpref : ‖(q : ℂ) ^ (rn n + n + k - 1) * z₀ ^ (k - 1) * (1 - z₀) ^ (k - 1)‖ =
      (q : ℝ) ^ (rn n + n) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
      show rn n + n + k - 1 = (rn n + n) + (k - 1) by omega, pow_add (q : ℝ),
      mul_pow, norm_mul, mul_pow]
    ring
  rw [mul_assoc (_ * _ * _), norm_mul, hpref]
  refine ((mul_le_mul_of_nonneg_left (hn p hp k hkrn hkκ) (by positivity)).trans ?_).trans
    (hconv n)
  rw [max_eq_right (by omega : rn n + n ≤ k)]
  have hqr : (q : ℝ) ^ (rn n + n) = ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) := by
    rw [← Real.rpow_natCast, hNr, Real.rpow_mul hq0.le]
  have hB_pow : ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) *
      (D ^ k * Real.exp (k - 1 : ℕ)) ≤ D * (Bmax ^ κ) ^ (n : ℝ) := by
    have hsplit : D ^ k = D * D ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hDe : D * Real.exp 1 = Real.exp 4 * (2 * (a : ℝ) + 1) := by
      dsimp only [D]; rw [mul_right_comm, ← Real.exp_add]; norm_num
    have hexp_pow : Real.exp (k - 1 : ℕ) = (Real.exp 1) ^ (k - 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    have hle_Bmax : (q : ℝ) * ‖z₀ * (1 - z₀)‖ * D * Real.exp 1 ≤ Bmax := by
      rw [mul_assoc ((q : ℝ) * _), hDe]
      exact (le_of_eq (by ring)).trans (le_max_right _ _)
    have hBk : Bmax ^ (k - 1) ≤ (Bmax ^ κ) ^ (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans_le hB1).le]
      refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      linarith
    calc ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * (D ^ k * Real.exp (k - 1 : ℕ))
        = D * (((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * D ^ (k - 1) * (Real.exp 1) ^ (k - 1)) := by
          rw [hsplit, hexp_pow]; ring
      _ = D * ((q : ℝ) * ‖z₀ * (1 - z₀)‖ * D * Real.exp 1) ^ (k - 1) := by
          rw [← mul_pow, ← mul_pow]
      _ ≤ D * Bmax ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_Bmax _) (by positivity)
      _ ≤ D * (Bmax ^ κ) ^ (n : ℝ) := mul_le_mul_of_nonneg_left hBk (by positivity)
  have hα_eq : (χ * r ^ (-Ω)) ^ (n : ℝ) * ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * (Bmax ^ κ) ^ (n : ℝ) =
      αm ^ (n : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
  calc (q : ℝ) ^ (rn n + n) * ((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) *
        (Real.exp (ε' / 2 * (n : ℝ)) * (χ * r ^ (-Ω)) ^ (n : ℝ) *
          (D ^ k * Real.exp (k - 1 : ℕ)))
      = ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * Real.exp (ε' / 2 * (n : ℝ)) *
          (χ * r ^ (-Ω)) ^ (n : ℝ) *
          (((q : ℝ) * ‖z₀ * (1 - z₀)‖) ^ (k - 1) * (D ^ k * Real.exp (k - 1 : ℕ))) := by
        rw [hqr]; ring
    _ ≤ ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * Real.exp (ε' / 2 * (n : ℝ)) *
          (χ * r ^ (-Ω)) ^ (n : ℝ) * (Real.exp (ε' / 2 * (n : ℝ)) * (Bmax ^ κ) ^ (n : ℝ)) :=
        (mul_le_mul_of_nonneg_left hB_pow (by positivity)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDn (by positivity))
            (by positivity))
    _ = (Real.exp (ε' / 2 * (n : ℝ)) * Real.exp (ε' / 2 * (n : ℝ))) *
          ((χ * r ^ (-Ω)) ^ (n : ℝ) * ((q : ℝ) ^ (r + 1)) ^ (n : ℝ) * (Bmax ^ κ) ^ (n : ℝ)) := by
        ring
    _ = Real.exp (ε' * (n : ℝ)) * αm ^ (n : ℝ) := by
        rw [← Real.exp_add, show ε' / 2 * (n : ℝ) + ε' / 2 * (n : ℝ) = ε' * (n : ℝ) by ring,
          hα_eq]

end AsymptoticRemainderBounds

end Papers.arxiv_2109_10136
