/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Weitz, "Hausdorff's forgotten proof
   that almost all numbers are normal", arXiv:2102.00493v5, https://arxiv.org/abs/2102.00493v5,
   DOI: https://doi.org/10.1007/s00591-021-00303-w. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00493.NormalNumbers
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3 Numerical Benchmark Examples

Formalization of all numerical and structural benchmark examples in Section 3 ("Normal numbers") of
Edmund Weitz, *Hausdorff's forgotten proof that almost all numbers are normal*
(`main.tex`, lines 144–237, `arXiv:2102.00493v5`).

## Main declarations

* `Papers.«arxiv-2102.00493».radixDigitAt_ten_pi_zero`,
  `Papers.«arxiv-2102.00493».paperDigit_ten_pi_one`,
  `Papers.«arxiv-2102.00493».paperDigit_ten_pi_two`,
  `Papers.«arxiv-2102.00493».radixDigitAt_hundred_pi_zero`,
  `Papers.«arxiv-2102.00493».paperDigit_hundred_pi_one`,
  `Papers.«arxiv-2102.00493».paperDigit_hundred_pi_two`,
  `Papers.«arxiv-2102.00493».paperDigit_hundred_pi_three`,
  `Papers.«arxiv-2102.00493».paperDigitCount_ten_pi_three_twenty`: leading base-`10` and
  base-`100` digits of $\pi$ and certified 20-digit base-`10` count of digit `3` in $\pi$.
* `Papers.«arxiv-2102.00493».paperDigit_two_half_one`,
  `Papers.«arxiv-2102.00493».paperDigit_two_half_of_one_lt`,
  `Papers.«arxiv-2102.00493».half_improper_binary_eq`: proper vs. improper binary expansions of
  $1 / 2$.
* `Papers.«arxiv-2102.00493».paperDigit_four_one_third`,
  `Papers.«arxiv-2102.00493».tendsto_paperDigitCount_four_one_third`,
  `Papers.«arxiv-2102.00493».isSimplyNormal_two_one_third`,
  `Papers.«arxiv-2102.00493».not_isSimplyNormal_ten_one_third`,
  `Papers.«arxiv-2102.00493».not_isSimplyNormal_four_one_third`,
  `Papers.«arxiv-2102.00493».not_isNormalInBase_two_one_third`: base-`2`, base-`4`, and base-`10`
  digit and normality behavior of $1 / 3$.
* `Papers.«arxiv-2102.00493».shiftExampleRat`,
  `Papers.«arxiv-2102.00493».digits_shiftExampleRat_seven_eq_one_shift`,
  `Papers.«arxiv-2102.00493».not_isSimplyNormal_shiftExampleRat`: the shift-effect rational
  example $\alpha = 0.123\overline{345042}_{10}$ for $r = 10$, $n = 3$, $m = 7$, $c = 1$.
* `Papers.«arxiv-2102.00493».paperWordCount_word101_binary`,
  `Papers.«arxiv-2102.00493».paperWordCount_word101_decimal`: overlapping occurrences of `101` in
  $0.11010111011$ ($p_{101, 11, \alpha} = 3$) in both base `2` and base `10`.

## Source correspondence

* `main.tex`, Section 3 (lines 144–237):
  - lines 144–145: `radixDigitAt_ten_pi_zero`, `paperDigit_ten_pi_one`, `paperDigit_ten_pi_two`.
  - lines 145–149: `paperDigit_two_half_one`, `paperDigit_two_half_of_one_lt`,
    `half_improper_binary_eq`.
  - lines 153–155: `radixDigitAt_hundred_pi_zero`, `paperDigit_hundred_pi_one`,
    `paperDigit_hundred_pi_two`, `paperDigit_hundred_pi_three`.
  - lines 168–170: `paperDigitCount_ten_pi_three_twenty` (20-digit certificate from Mathlib's
    `Real.pi_gt_d20` and `Real.pi_lt_d20`).
  - lines 179–189: `isSimplyNormal_two_one_third`, `not_isSimplyNormal_ten_one_third`,
    `paperDigit_four_one_third`, `tendsto_paperDigitCount_four_one_third`,
    `not_isSimplyNormal_four_one_third`, `not_isNormalInBase_two_one_third`.
  - lines 209–221: `shiftExampleRat`, `digits_shiftExampleRat_seven_eq_one_shift`,
    `not_isSimplyNormal_shiftExampleRat`.
  - lines 235–237: `paperWordCount_word101_binary`, `paperWordCount_word101_decimal`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00493

open Real

section PiBenchmarks

private lemma floor_nat_pi_eq_three : ⌊π⌋₊ = 3 := by
  have h : (⌊π⌋₊ : ℤ) = 3 := by
    rw [Int.natCast_floor_eq_floor pi_nonneg, floor_pi_eq_three]
  exact Nat.cast_injective h

private lemma fract_pi_eq_sub_three : Int.fract π = π - 3 := by
  rw [Int.fract, floor_pi_eq_three, Int.cast_ofNat]

private lemma floor_fract_pi_mul_ten_pow (j : ℕ) (hj20 : j ≤ 20) :
    ⌊Int.fract π * (10 : ℝ) ^ j⌋₊ = 14159265358979323846 / 10 ^ (20 - j) := by
  let D : ℕ := 14159265358979323846
  let p : ℕ := 10 ^ (20 - j)
  let q : ℕ := D / p
  have hp_pos : 0 < p := by positivity
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hjR_pos : (0 : ℝ) < (10 : ℝ) ^ j := by positivity
  have hpow20 : (10 : ℝ) ^ 20 = (10 : ℝ) ^ j * (p : ℝ) := by
    dsimp only [p]
    norm_cast
    rw [← pow_add, Nat.add_sub_of_le hj20]
  have hlo20 : 3 + (D : ℝ) / (10 : ℝ) ^ 20 < π := by
    have h := pi_gt_d20
    norm_num [D] at h ⊢
    exact h
  have hhi20 : π < 3 + ((D + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 20 := by
    have h := pi_lt_d20
    norm_num [D] at h ⊢
    exact h
  have hfract_lo : (D : ℝ) / (10 : ℝ) ^ 20 < Int.fract π := by
    rw [fract_pi_eq_sub_three]
    linarith
  have hfract_hi : Int.fract π < ((D + 1 : ℕ) : ℝ) / (10 : ℝ) ^ 20 := by
    rw [fract_pi_eq_sub_three]
    linarith
  have hmul_lo : (D : ℝ) / (p : ℝ) < Int.fract π * (10 : ℝ) ^ j := by
    have h1 := mul_lt_mul_of_pos_right hfract_lo hjR_pos
    rw [hpow20, mul_comm ((10 : ℝ) ^ j) (p : ℝ), div_mul_eq_div_div,
      div_mul_cancel₀ _ hjR_pos.ne'] at h1
    exact h1
  have hmul_hi : Int.fract π * (10 : ℝ) ^ j < ((D + 1 : ℕ) : ℝ) / (p : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hfract_hi hjR_pos
    rw [hpow20, mul_comm ((10 : ℝ) ^ j) (p : ℝ), div_mul_eq_div_div,
      div_mul_cancel₀ _ hjR_pos.ne'] at h1
    exact h1
  have hq_le : (q : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hpR_pos]
    exact_mod_cast Nat.div_mul_le_self D p
  have hq_lt : ((D + 1 : ℕ) : ℝ) / (p : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hpR_pos]
    have hnat : D + 1 ≤ (q + 1) * p := by
      have hlt := Nat.lt_mul_div_succ D hp_pos
      dsimp only [q]
      linarith [mul_comm p (D / p + 1)]
    exact_mod_cast hnat
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
  · exact le_trans hq_le hmul_lo.le
  · exact lt_of_lt_of_le hmul_hi hq_lt

/-- The integer-part digit of $\pi$ in base `10` at index `0` is `3`. -/
theorem radixDigitAt_ten_pi_zero : radixDigitAt 10 Real.pi 0 = 3 := by
  simp [radixDigitAt_of_nonpos, floor_nat_pi_eq_three]

/-- The first post-radix base-`10` digit of $\pi$ is `1`. -/
theorem paperDigit_ten_pi_one : paperDigit 10 Real.pi 1 = 1 := by
  rw [paperDigit_def]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_ofNat,
    floor_fract_pi_mul_ten_pow 1 (by decide)]
  decide

/-- The second post-radix base-`10` digit of $\pi$ is `4`. -/
theorem paperDigit_ten_pi_two : paperDigit 10 Real.pi 2 = 4 := by
  rw [paperDigit_def]
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat,
    floor_fract_pi_mul_ten_pow 2 (by decide)]
  decide

/-- The integer-part digit of $\pi$ in base `100` at index `0` is `3`. -/
theorem radixDigitAt_hundred_pi_zero : radixDigitAt 100 Real.pi 0 = 3 := by
  simp [radixDigitAt_of_nonpos, floor_nat_pi_eq_three]

/-- The first post-radix base-`100` digit of $\pi$ is `[14]`. -/
theorem paperDigit_hundred_pi_one : paperDigit 100 Real.pi 1 = 14 := by
  rw [paperDigit_def]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.cast_ofNat]
  have hpow : (100 : ℝ) ^ (1 : ℕ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hpow, floor_fract_pi_mul_ten_pow 2 (by decide)]
  decide

/-- The second post-radix base-`100` digit of $\pi$ is `[15]`. -/
theorem paperDigit_hundred_pi_two : paperDigit 100 Real.pi 2 = 15 := by
  rw [paperDigit_def]
  simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
  have hpow : (100 : ℝ) ^ (2 : ℕ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [hpow, floor_fract_pi_mul_ten_pow 4 (by decide)]
  decide

/-- The third post-radix base-`100` digit of $\pi$ is `[92]`. -/
theorem paperDigit_hundred_pi_three : paperDigit 100 Real.pi 3 = 92 := by
  rw [paperDigit_def]
  simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
  have hpow : (100 : ℝ) ^ (3 : ℕ) = (10 : ℝ) ^ (6 : ℕ) := by norm_num
  rw [hpow, floor_fract_pi_mul_ten_pow 6 (by decide)]
  decide

/-- Digit `3` occurs exactly `3` times among the first `20` decimal digits of $\pi$, certified
from Mathlib's 20-digit bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
theorem paperDigitCount_ten_pi_three_twenty : paperDigitCount 10 Real.pi 3 20 = 3 := by
  rw [paperDigitCount_def]
  have hcard :
      ((Finset.Icc 1 20).filter fun j ↦
        ⌊Int.fract Real.pi * ((10 : ℕ) : ℝ) ^ j⌋₊ % 10 = 3).card =
      ((Finset.Icc 1 20).filter fun j ↦
        (14159265358979323846 / 10 ^ (20 - j)) % 10 = 3).card := by
    refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    simp only [Nat.cast_ofNat, floor_fract_pi_mul_ten_pow j hj.2]
  rw [hcard]
  decide

end PiBenchmarks

section BinaryHalfBenchmarks

private lemma digits_fract_half_two : digits (Int.fract (1 / 2 : ℝ)) 2 = halfProperDigits := by
  have hfract : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfract, ← ofDigits_halfProperDigits]
  exact digits_ofDigits_of_isProperDigits (by decide) isProperDigits_halfProperDigits

/-- The first post-radix binary digit of `1 / 2` is `1`. -/
theorem paperDigit_two_half_one : paperDigit 2 (1 / 2 : ℝ) 1 = 1 := by
  rw [paperDigit_eq_digits (1 / 2 : ℝ) le_rfl, digits_fract_half_two]
  rfl

/-- Every post-radix binary digit of `1 / 2` at index `j > 1` is `0`. -/
theorem paperDigit_two_half_of_one_lt {j : ℕ} (hj : 1 < j) : paperDigit 2 (1 / 2 : ℝ) j = 0 := by
  rw [paperDigit_eq_digits (1 / 2 : ℝ) (le_of_lt hj), digits_fract_half_two,
    halfProperDigits_apply]
  have hne : j - 1 ≠ 0 := by omega
  simp [hne]

/-- The improper binary sequence `0.0111...` (`Real.halfImproperDigits`) sums to `1 / 2` but is
excluded by the no-trailing-`1` uniqueness requirement (`¬ Real.IsProperDigits`). -/
theorem half_improper_binary_eq :
    Real.ofDigits Real.halfImproperDigits = (1 / 2 : ℝ) ∧
      ¬ Real.IsProperDigits Real.halfImproperDigits :=
  ⟨ofDigits_halfImproperDigits, not_isProperDigits_halfImproperDigits⟩

end BinaryHalfBenchmarks

section OneThirdBenchmarks

/-- Every post-radix base-`4` digit of `1 / 3` (`j ≥ 1`) equals `1`. -/
theorem paperDigit_four_one_third {j : ℕ} (hj : 1 ≤ j) : paperDigit 4 (1 / 3 : ℝ) j = 1 := by
  have hfract : Int.fract (1 / 3 : ℝ) = 1 / 3 :=
    Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [paperDigit_eq_digits (1 / 3 : ℝ) hj, hfract, digits_one_third_four]
  rfl

/-- In base `4`, digit `1` occurs `n` times in the first `n` fractional digits of `1 / 3`. -/
theorem paperDigitCount_four_one_third_one (n : ℕ) : paperDigitCount 4 (1 / 3 : ℝ) 1 n = n := by
  rw [paperDigitCount_def]
  have hfil :
      ((Finset.Icc 1 n).filter fun j ↦
        ⌊Int.fract (1 / 3 : ℝ) * ((4 : ℕ) : ℝ) ^ j⌋₊ % 4 = 1) = Finset.Icc 1 n := by
    refine Finset.filter_true_of_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hd := paperDigit_four_one_third hj.1
    simp only [paperDigit_def, show j ≠ 0 by omega, ↓reduceIte] at hd
    exact hd
  rw [hfil, Nat.card_Icc]
  omega

/-- In base `4`, any digit `b ≠ 1` occurs `0` times in the first `n` fractional digits of
`1 / 3`. -/
theorem paperDigitCount_four_one_third_of_ne {b : ℕ} (hb : b ≠ 1) (n : ℕ) :
    paperDigitCount 4 (1 / 3 : ℝ) b n = 0 := by
  rw [paperDigitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hd := paperDigit_four_one_third hj.1
  simp only [paperDigit_def, show j ≠ 0 by omega, ↓reduceIte] at hd
  omega

/-- Asymptotic base-`4` digit frequencies of `1 / 3`: the relative frequency of digit `b < 4`
converges to `1` for `b = 1` and to `0` for `b ∈ {0, 2, 3}`. -/
theorem tendsto_paperDigitCount_four_one_third {b : ℕ} (hb : b < 4) :
    Filter.Tendsto (fun n : ℕ ↦ (paperDigitCount 4 (1 / 3 : ℝ) b n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (if b = 1 then 1 else 0)) := by
  by_cases hb1 : b = 1
  · subst hb1
    simp only [↓reduceIte, paperDigitCount_four_one_third_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact (div_self hn0).symm
  · simp only [hb1, ↓reduceIte, paperDigitCount_four_one_third_of_ne hb1, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds

/-- `1 / 3` is simply normal in base `2`. -/
theorem isSimplyNormal_two_one_third : IsSimplyNormal 2 (1 / 3 : ℝ) :=
  Real.isSimplyNormal_two_one_third

/-- `1 / 3` is not simply normal in base `10`. -/
theorem not_isSimplyNormal_ten_one_third : ¬ IsSimplyNormal 10 (1 / 3 : ℝ) :=
  Real.not_isSimplyNormal_ten_one_third

/-- `1 / 3` is not simply normal in base `4`. -/
theorem not_isSimplyNormal_four_one_third : ¬ IsSimplyNormal 4 (1 / 3 : ℝ) :=
  Real.not_isSimplyNormal_four_one_third

/-- `1 / 3` is not normal in base `2` (since `2 ^ 2 * (1 / 3)` is not simply normal in base `4`). -/
theorem not_isNormalInBase_two_one_third : ¬ IsNormalInBase 2 (1 / 3 : ℝ) :=
  Real.not_isNormalInBase_two_one_third

end OneThirdBenchmarks

section ShiftEffectExample

/-- The rational number $\alpha = 0.[123]\overline{[345][042]}_{1000} = 0.123\overline{345042}_{10}$
used in Section 3 to illustrate the shift effect for $r = 10$, $n = 3$, $m = 7 = 2n + 1$, and
$c = 1$. -/
def shiftExampleRat : ℚ :=
  123 / 1000 + 345042 / 999999000

private def shiftExampleSevenDigits (j : ℕ) : Fin 1000 :=
  if j % 2 = 0 then ⟨423, by decide⟩ else ⟨450, by decide⟩

private lemma periodic_shiftExampleSevenDigits :
    Function.Periodic shiftExampleSevenDigits 2 := by
  intro j
  simp [shiftExampleSevenDigits]

private lemma isProperDigits_shiftExampleSevenDigits :
    IsProperDigits shiftExampleSevenDigits := by
  intro N
  refine ⟨N, le_rfl, ?_⟩
  by_cases h : N % 2 = 0 <;> simp [shiftExampleSevenDigits, h]

private lemma ofDigits_shiftExampleSevenDigits :
    ofDigits shiftExampleSevenDigits = 423450 / 999999 := by
  rw [ofDigits_eq_div_of_periodic (by decide) (by decide) periodic_shiftExampleSevenDigits]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, shiftExampleSevenDigits]
  norm_num

private def shiftExampleOneDigits : ℕ → Fin 1000
  | 0 => ⟨233, by decide⟩
  | 1 => ⟨450, by decide⟩
  | n + 2 => shiftExampleSevenDigits n

private lemma isProperDigits_shiftExampleOneDigits :
    IsProperDigits shiftExampleOneDigits := by
  intro N
  obtain ⟨n, hn, hlt⟩ := isProperDigits_shiftExampleSevenDigits N
  refine ⟨n + 2, by omega, ?_⟩
  simpa [shiftExampleOneDigits] using hlt

private lemma ofDigits_shiftExampleOneDigits :
    ofDigits shiftExampleOneDigits = 23345019 / 99999900 := by
  have hmul := mul_pow_ofDigits_eq (b := 1000) shiftExampleOneDigits 2
  have hshift : (fun i : ℕ ↦ shiftExampleOneDigits (i + 2)) = shiftExampleSevenDigits := rfl
  rw [hshift, ofDigits_shiftExampleSevenDigits] at hmul
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    shiftExampleOneDigits] at hmul
  linarith

private lemma fract_ten_pow_seven_shiftExampleRat :
    Int.fract ((10 : ℝ) ^ 7 * (shiftExampleRat : ℝ)) = 423450 / 999999 := by
  have heq : (10 : ℝ) ^ 7 * (shiftExampleRat : ℝ) = (1233450 : ℤ) + (423450 / 999999 : ℝ) := by
    norm_num [shiftExampleRat]
  rw [heq, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

private lemma fract_ten_pow_one_shiftExampleRat :
    Int.fract ((10 : ℝ) ^ 1 * (shiftExampleRat : ℝ)) = 23345019 / 99999900 := by
  have heq : (10 : ℝ) ^ 1 * (shiftExampleRat : ℝ) = (1 : ℤ) + (23345019 / 99999900 : ℝ) := by
    norm_num [shiftExampleRat]
  rw [heq, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

private lemma digits_fract_ten_pow_seven_shiftExampleRat :
    digits (Int.fract ((10 : ℝ) ^ 7 * (shiftExampleRat : ℝ))) 1000 = shiftExampleSevenDigits := by
  rw [fract_ten_pow_seven_shiftExampleRat, ← ofDigits_shiftExampleSevenDigits]
  exact digits_ofDigits_of_isProperDigits (by decide) isProperDigits_shiftExampleSevenDigits

private lemma digits_fract_ten_pow_one_shiftExampleRat :
    digits (Int.fract ((10 : ℝ) ^ 1 * (shiftExampleRat : ℝ))) 1000 = shiftExampleOneDigits := by
  rw [fract_ten_pow_one_shiftExampleRat, ← ofDigits_shiftExampleOneDigits]
  exact digits_ofDigits_of_isProperDigits (by decide) isProperDigits_shiftExampleOneDigits

/-- Shift-effect agreement in base `1000`: the post-radix base-`1000` digits of
$10^7 \alpha = [1][233][450].\overline{[423][450]}_{1000}$ agree with those of
$10^1 \alpha = [1].[233]\overline{[450][423]}_{1000}$ shifted by `k = 2` positions. -/
theorem digits_shiftExampleRat_seven_eq_one_shift (j : ℕ) :
    digits (Int.fract ((10 : ℝ) ^ 7 * (shiftExampleRat : ℝ))) 1000 j =
      digits (Int.fract ((10 : ℝ) ^ 1 * (shiftExampleRat : ℝ))) 1000 (j + 2) := by
  rw [digits_fract_ten_pow_seven_shiftExampleRat, digits_fract_ten_pow_one_shiftExampleRat]
  rfl

/-- 1-based version of `digits_shiftExampleRat_seven_eq_one_shift` for `j ≥ 1`. -/
theorem paperDigit_shiftExampleRat_seven_eq_one_shift {j : ℕ} (hj : 1 ≤ j) :
    paperDigit 1000 ((10 : ℝ) ^ 7 * (shiftExampleRat : ℝ)) j =
      paperDigit 1000 ((10 : ℝ) ^ 1 * (shiftExampleRat : ℝ)) (j + 2) := by
  have hj2 : 1 ≤ j + 2 := by omega
  rw [paperDigit_eq_digits _ hj, paperDigit_eq_digits _ hj2]
  have hsub : j + 2 - 1 = j - 1 + 2 := by omega
  rw [hsub, digits_shiftExampleRat_seven_eq_one_shift]

private def shiftExamplePeriodTen (i : ℕ) : Fin 10 :=
  match i % 6 with
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 4
  | _ => 2

private lemma periodic_shiftExamplePeriodTen : Function.Periodic shiftExamplePeriodTen 6 := by
  intro i
  simp [shiftExamplePeriodTen]

private lemma isProperDigits_shiftExamplePeriodTen : IsProperDigits shiftExamplePeriodTen := by
  intro N
  refine ⟨N, le_rfl, ?_⟩
  have hm : N % 6 < 6 := Nat.mod_lt N (by decide)
  interval_cases h : N % 6 <;> simp [shiftExamplePeriodTen, h]

private lemma ofDigits_shiftExamplePeriodTen :
    ofDigits shiftExamplePeriodTen = 345042 / 999999 := by
  rw [ofDigits_eq_div_of_periodic (by decide) (by decide) periodic_shiftExamplePeriodTen]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, shiftExamplePeriodTen]
  norm_num

private def shiftExampleTenDigits : ℕ → Fin 10
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => shiftExamplePeriodTen n

private lemma isProperDigits_shiftExampleTenDigits : IsProperDigits shiftExampleTenDigits := by
  intro N
  obtain ⟨n, hn, hlt⟩ := isProperDigits_shiftExamplePeriodTen N
  refine ⟨n + 3, by omega, ?_⟩
  simpa [shiftExampleTenDigits] using hlt

private lemma ofDigits_shiftExampleTenDigits :
    ofDigits shiftExampleTenDigits = (shiftExampleRat : ℝ) := by
  have hmul := mul_pow_ofDigits_eq (b := 10) shiftExampleTenDigits 3
  have hshift : (fun i : ℕ ↦ shiftExampleTenDigits (i + 3)) = shiftExamplePeriodTen := rfl
  rw [hshift, ofDigits_shiftExamplePeriodTen] at hmul
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    shiftExampleTenDigits] at hmul
  norm_num [shiftExampleRat] at hmul ⊢
  linarith

private def shiftExampleThousandDigits : ℕ → Fin 1000
  | 0 => ⟨123, by decide⟩
  | n + 1 => if n % 2 = 0 then ⟨345, by decide⟩ else ⟨42, by decide⟩

private lemma periodic_shiftExampleThousandTail :
    Function.Periodic (fun n : ℕ ↦ shiftExampleThousandDigits (n + 1)) 2 := by
  intro n
  simp [shiftExampleThousandDigits]

private lemma isProperDigits_shiftExampleThousandDigits :
    IsProperDigits shiftExampleThousandDigits := by
  intro N
  refine ⟨N + 1, by omega, ?_⟩
  by_cases h : N % 2 = 0 <;> simp [shiftExampleThousandDigits, h]

private lemma ofDigits_shiftExampleThousandDigits :
    ofDigits shiftExampleThousandDigits = (shiftExampleRat : ℝ) := by
  have hmul := mul_pow_ofDigits_eq (b := 1000) shiftExampleThousandDigits 1
  have htail :
      ofDigits (fun i : ℕ ↦ shiftExampleThousandDigits (i + 1)) = 345042 / 999999 := by
    rw [ofDigits_eq_div_of_periodic (by decide) (by decide) periodic_shiftExampleThousandTail]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      shiftExampleThousandDigits]
    norm_num
  rw [htail] at hmul
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    shiftExampleThousandDigits] at hmul
  norm_num [shiftExampleRat] at hmul ⊢
  linarith

private lemma fract_shiftExampleRat :
    Int.fract (shiftExampleRat : ℝ) = (shiftExampleRat : ℝ) :=
  Int.fract_eq_self.mpr ⟨by norm_num [shiftExampleRat], by norm_num [shiftExampleRat]⟩

private lemma not_isSimplyNormal_ten_shiftExampleRat :
    ¬ IsSimplyNormal 10 (shiftExampleRat : ℝ) := by
  have hdig : digits (Int.fract (shiftExampleRat : ℝ)) 10 = shiftExampleTenDigits := by
    rw [fract_shiftExampleRat, ← ofDigits_shiftExampleTenDigits]
    exact digits_ofDigits_of_isProperDigits (by decide) isProperDigits_shiftExampleTenDigits
  have hno9 : ∀ i : ℕ, (digits (Int.fract (shiftExampleRat : ℝ)) 10 i : ℕ) ≠ 9 := by
    intro i
    rw [hdig]
    rcases i with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have hm : n % 6 < 6 := Nat.mod_lt n (by decide)
      interval_cases h : n % 6 <;> simp [shiftExampleTenDigits, shiftExamplePeriodTen, h]
  intro hsn
  have ht := hsn.tendsto_digitCount_div (by decide : 9 < 10)
  have hzero :
      (fun N : ℕ ↦ (digitCount 10 (shiftExampleRat : ℝ) 9 N : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
    ext N
    have hc : digitCount 10 (shiftExampleRat : ℝ) 9 N = 0 := by
      rw [digitCount_eq_card_digits_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact hno9 i
    simp [hc]
  rw [hzero] at ht
  have hlim := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at hlim

private lemma not_isSimplyNormal_thousand_shiftExampleRat :
    ¬ IsSimplyNormal 1000 (shiftExampleRat : ℝ) := by
  have hdig : digits (Int.fract (shiftExampleRat : ℝ)) 1000 = shiftExampleThousandDigits := by
    rw [fract_shiftExampleRat, ← ofDigits_shiftExampleThousandDigits]
    exact digits_ofDigits_of_isProperDigits (by decide) isProperDigits_shiftExampleThousandDigits
  have hno999 : ∀ i : ℕ, (digits (Int.fract (shiftExampleRat : ℝ)) 1000 i : ℕ) ≠ 999 := by
    intro i
    rw [hdig]
    rcases i with _ | n
    · decide
    · by_cases h : n % 2 = 0 <;> simp [shiftExampleThousandDigits, h]
  intro hsn
  have ht := hsn.tendsto_digitCount_div (by decide : 999 < 1000)
  have hzero :
      (fun N : ℕ ↦ (digitCount 1000 (shiftExampleRat : ℝ) 999 N : ℝ) / (N : ℝ)) = fun _ ↦ 0 := by
    ext N
    have hc : digitCount 1000 (shiftExampleRat : ℝ) 999 N = 0 := by
      rw [digitCount_eq_card_digits_val, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact hno999 i
    simp [hc]
  rw [hzero] at ht
  have hlim := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at hlim

/-- `shiftExampleRat` is neither simply normal in base `10` nor simply normal in base `1000`. -/
theorem not_isSimplyNormal_shiftExampleRat :
    ¬ IsSimplyNormal 10 (shiftExampleRat : ℝ) ∧ ¬ IsSimplyNormal 1000 (shiftExampleRat : ℝ) :=
  ⟨not_isSimplyNormal_ten_shiftExampleRat, not_isSimplyNormal_thousand_shiftExampleRat⟩

end ShiftEffectExample

section OverlappingWordExample

private lemma floor_nat_div_nat {u v : ℕ} (hv : 0 < v) :
    ⌊(u : ℝ) / (v : ℝ)⌋₊ = u / v := by
  have hvR : (0 : ℝ) < (v : ℝ) := by positivity
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
  · rw [le_div_iff₀ hvR]
    exact_mod_cast Nat.div_mul_le_self u v
  · rw [div_lt_iff₀ hvR]
    have hlt := Nat.lt_mul_div_succ u hv
    have hmul : u < (u / v + 1) * v := by linarith [mul_comm v (u / v + 1)]
    exact_mod_cast hmul

private lemma floor_mul_pow_nat_div {a b m : ℕ} (ha : a < b) (hb : 0 < b) :
    ⌊Int.fract ((a : ℝ) / (b : ℝ)) * ((10 : ℕ) : ℝ) ^ m⌋₊ = (a * 10 ^ m) / b := by
  have hfract : Int.fract ((a : ℝ) / (b : ℝ)) = (a : ℝ) / (b : ℝ) :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩
  rw [hfract]
  have hcast : ((a : ℝ) / (b : ℝ)) * ((10 : ℕ) : ℝ) ^ m = ((a * 10 ^ m : ℕ) : ℝ) / (b : ℝ) := by
    push_cast
    ring
  rw [hcast]
  exact floor_nat_div_nat hb

private lemma floor_mul_two_pow_nat_div {a b m : ℕ} (ha : a < b) (hb : 0 < b) :
    ⌊Int.fract ((a : ℝ) / (b : ℝ)) * ((2 : ℕ) : ℝ) ^ m⌋₊ = (a * 2 ^ m) / b := by
  have hfract : Int.fract ((a : ℝ) / (b : ℝ)) = (a : ℝ) / (b : ℝ) :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast ha)⟩
  rw [hfract]
  have hcast : ((a : ℝ) / (b : ℝ)) * ((2 : ℕ) : ℝ) ^ m = ((a * 2 ^ m : ℕ) : ℝ) / (b : ℝ) := by
    push_cast
    ring
  rw [hcast]
  exact floor_nat_div_nat hb

/-- Overlapping word-count benchmark in base `2`: in $\alpha = 0.11010111011_2 = 1723 / 2048$,
the binary word `101` occurs `3` times among the first `11` digits (`p_{101, 11, \alpha} = 3`,
with overlapping occurrences starting at positions `2` and `4`, plus position `8`). -/
theorem paperWordCount_word101_binary :
    paperWordCount 2 (1723 / 2048 : ℝ) (![1, 0, 1] : Fin 3 → Fin 2) 11 = 3 := by
  rw [paperWordCount_def]
  have hcard :
      ((Finset.Icc 1 11).filter fun j ↦
        j + 3 - 1 ≤ 11 ∧
          ∀ t : Fin 3,
            ⌊Int.fract (1723 / 2048 : ℝ) * ((2 : ℕ) : ℝ) ^ (j + (t : ℕ))⌋₊ % 2 =
              ((![1, 0, 1] : Fin 3 → Fin 2) t : ℕ)).card =
      ((Finset.Icc 1 11).filter fun j ↦
        j + 3 - 1 ≤ 11 ∧
          ∀ t : Fin 3,
            ((1723 * 2 ^ (j + (t : ℕ))) / 2048) % 2 =
              ((![1, 0, 1] : Fin 3 → Fin 2) t : ℕ)).card := by
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun _ ↦ ?_)
    refine forall_congr' fun t ↦ ?_
    have hnum : (1723 / 2048 : ℝ) = ((1723 : ℕ) : ℝ) / ((2048 : ℕ) : ℝ) := by norm_num
    rw [hnum, floor_mul_two_pow_nat_div (by decide) (by decide)]
  rw [hcard]
  decide

/-- Overlapping word-count benchmark in base `10`: in
$\alpha = 0.11010111011_{10} = 11010111011 / 10^{11}$, the decimal word `101` occurs `3` times
among the first `11` digits (`p_{101, 11, \alpha} = 3`). -/
theorem paperWordCount_word101_decimal :
    paperWordCount 10 (11010111011 / 10 ^ 11 : ℝ) (![1, 0, 1] : Fin 3 → Fin 10) 11 = 3 := by
  rw [paperWordCount_def]
  have hcard :
      ((Finset.Icc 1 11).filter fun j ↦
        j + 3 - 1 ≤ 11 ∧
          ∀ t : Fin 3,
            ⌊Int.fract (11010111011 / 10 ^ 11 : ℝ) * ((10 : ℕ) : ℝ) ^ (j + (t : ℕ))⌋₊ % 10 =
              ((![1, 0, 1] : Fin 3 → Fin 10) t : ℕ)).card =
      ((Finset.Icc 1 11).filter fun j ↦
        j + 3 - 1 ≤ 11 ∧
          ∀ t : Fin 3,
            ((11010111011 * 10 ^ (j + (t : ℕ))) / 10 ^ 11) % 10 =
              ((![1, 0, 1] : Fin 3 → Fin 10) t : ℕ)).card := by
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun _ ↦ ?_)
    refine forall_congr' fun t ↦ ?_
    have hnum :
        (11010111011 / 10 ^ 11 : ℝ) = ((11010111011 : ℕ) : ℝ) / ((10 ^ 11 : ℕ) : ℝ) := by
      norm_num
    rw [hnum, floor_mul_pow_nat_div (by decide) (by decide)]
  rw [hcard]
  decide

end OverlappingWordExample

end Papers.arxiv_2102_00493
