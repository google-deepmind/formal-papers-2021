module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Dalaklis, Kiko Kawamura, Tobey
   Mathis, Michalis Paizanis, "The partial derivative of Okamoto's functions with respect to the
   parameter", arXiv:2110.11555, https://arxiv.org/abs/2110.11555. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.RadixExpansion
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2110_11555.OkamotoFamily

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Canonical Ternary Expansions, Kobayashi's Representation, and Parameter Differentiation

This module formalizes the first part of Section 2 of Dalaklis, Kawamura, Mathis, and Paizanis
(`arXiv:2110.11555v2`):

1. **Canonical ternary digits and occurrence counts**: 1-indexed canonical ternary digits
   `ternaryDigit x k ∈ {0, 1, 2}` for `x ∈ [0, 1]` (choosing the expansion ending in all `0`'s for
   ternary rationals in `[0, 1)` and all `2`'s at `x = 1`), interval digit counts
   `ternaryDigitCount d a b x` / `ternaryOneCount a b x`, and shift identities under `x ↦ 3x - d`.
2. **Kobayashi's series representation**: `kobayashiFun a x` and proof of equality
   `kobayashiFun a x = okamotoFun a x` for all `a ∈ (0, 1)` and `x ∈ [0, 1]` via the self-affine
   functional equation.
3. **Real-analyticity and partial derivative with respect to `a`**: holomorphic extension to
   `{z : ℂ | ‖z‖ < 1 ∧ ‖1 - 2 * z‖ < 1}`, real-analyticity `analyticAt_okamotoFun_param`,
   exact term-by-term derivative `hasDerivAt_okamotoFun_param`, specialization at `a = 1 / 3`
   (`hasDerivAt_okamotoFun_one_third_series`), and the counterexample at `x = 1 / 9, a = 1 / 3`
   to the unlabelled display equation on line 270 of the preprint.

## Main declarations

* `ternaryDigit`, `ternaryDigitCount`, `ternaryOneCount`, `tsum_ternaryDigit_eq`,
  `three_mul_digitWeight_eq`.
* `kobayashiP`, `kobayashiQ`, `kobayashiS`, `kobayashiTerm`, `kobayashiFun`,
  `kobayashiFun_eq_okamotoFun`.
* `analyticAt_okamotoFun_param`, `kobayashiDerivTerm`, `hasDerivAt_okamotoFun_param`,
  `hasDerivAt_okamotoFun_one_third_series`, `not_line270_formula_at_one_ninth`.

## Source correspondence

* `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`):
  * `` — `ternaryDigit`, `kobayashiP`, `kobayashiQ`, `kobayashiFun`,
    `kobayashiFun_eq_okamotoFun`, `analyticAt_okamotoFun_param`
  * `` — `kobayashiS`, `kobayashiDerivTerm`, `hasDerivAt_okamotoFun_param`,
    `hasDerivAt_okamotoFun_one_third_series`

## Formalization Notes

* Line 270 of `Draft-Okamoto-partial_derivative.tex` (`arXiv:2110.11555v2`) omits the product-rule
  derivative of $a^{n - I_1(1, n)}(1 - 2a)^{I_1(1, n)}$ in the $n \ge 1$ summands of its
  unlabelled formula for $\partial_a F_a(x)$; `not_line270_formula_at_one_ninth` records an
  explicit counterexample at $x = 1/9, a = 1/3$, whereas `` (line 275) uses
  the exact product-rule derivative formalized in `hasDerivAt_okamotoFun_one_third_series`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2110_11555

/-! ### 1. Canonical Ternary Digits and Digit-Count Functions -/

section TernaryDigits

/-- Canonical 1-indexed ternary digit `ε_k(x) ∈ {0, 1, 2}` for `x ∈ [0, 1]` and `k ≥ 1`:
for `x ∈ [0, 1)`, uses the greedy ternary expansion ending in all `0`'s for ternary rationals;
for `x = 1`, takes all `2`'s (`0.222..._3`). Returns `0` at `k = 0`. -/
noncomputable def ternaryDigit (x : ℝ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if x = 1 then 2
  else (Real.digits x 3 (k - 1) : ℕ)

/-- Definitional expansion of `ternaryDigit`. -/
theorem ternaryDigit_def (x : ℝ) (k : ℕ) :
    ternaryDigit x k =
      if k = 0 then 0
      else if x = 1 then 2
      else (Real.digits x 3 (k - 1) : ℕ) :=
  rfl

@[simp, grind =]
theorem ternaryDigit_zero (x : ℝ) : ternaryDigit x 0 = 0 := by
  simp [ternaryDigit_def]

@[simp]
theorem ternaryDigit_one_of_pos {k : ℕ} (hk : 1 ≤ k) : ternaryDigit 1 k = 2 := by
  simp [ternaryDigit_def, show k ≠ 0 by omega]

theorem ternaryDigit_of_ne_one {x : ℝ} (hx : x ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    ternaryDigit x k = (Real.digits x 3 (k - 1) : ℕ) := by
  simp [ternaryDigit_def, show k ≠ 0 by omega, hx]

theorem ternaryDigit_lt_three (x : ℝ) (k : ℕ) : ternaryDigit x k < 3 := by
  rw [ternaryDigit_def]
  split_ifs
  · norm_num
  · norm_num
  · exact (Real.digits x 3 (k - 1)).isLt

@[simp]
theorem ternaryDigit_eval_zero (k : ℕ) : ternaryDigit 0 k = 0 := by
  rw [ternaryDigit_def]
  split_ifs with h0 h1
  · rfl
  · norm_num at h1
  · dsimp [Real.digits]; simp

/-- Every `x ∈ [0, 1]` equals `∑' n : ℕ, (ternaryDigit x (n + 1) : ℝ) / 3 ^ (n + 1)`. -/
theorem tsum_ternaryDigit_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑' n : ℕ, (ternaryDigit x (n + 1) : ℝ) / (3 : ℝ) ^ (n + 1) = x := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · have hterm : ∀ n : ℕ, (ternaryDigit 1 (n + 1) : ℝ) / (3 : ℝ) ^ (n + 1) =
        Real.ofDigitsTerm (fun _ : ℕ ↦ (2 : Fin 3)) n := fun n ↦ by
      simp [Real.ofDigitsTerm, div_eq_mul_inv]
    simp_rw [hterm]
    exact Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)
  · have hterm : ∀ n : ℕ, (ternaryDigit x (n + 1) : ℝ) / (3 : ℝ) ^ (n + 1) =
        Real.ofDigitsTerm (Real.digits x 3) n := fun n ↦ by
      rw [ternaryDigit_of_ne_one hlt.ne (by omega)]
      simp [Real.ofDigitsTerm, div_eq_mul_inv]
    simp_rw [hterm]
    exact Real.ofDigits_digits (b := 3) (by norm_num) ⟨hx0, hlt⟩

/-- Number of occurrences `I_d(a, b; x)` of ternary digit `d ∈ {0, 1, 2}` at 1-indexed positions
`j ∈ [a, b]` (`1 ≤ j`). -/
noncomputable def ternaryDigitCount (d a b : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc a b).filter fun j ↦ 1 ≤ j ∧ ternaryDigit x j = d).card

/-- Number of `1`'s `I_1(a, b; x)` at 1-indexed ternary positions `j ∈ [a, b]`. -/
noncomputable abbrev ternaryOneCount (a b : ℕ) (x : ℝ) : ℕ :=
  ternaryDigitCount 1 a b x

/-- Definitional expansion of `ternaryOneCount`. -/
theorem ternaryOneCount_def (a b : ℕ) (x : ℝ) :
    ternaryOneCount a b x = ternaryDigitCount 1 a b x :=
  rfl

theorem ternaryDigitCount_def (d a b : ℕ) (x : ℝ) :
    ternaryDigitCount d a b x =
      ((Finset.Icc a b).filter fun j ↦ 1 ≤ j ∧ ternaryDigit x j = d).card :=
  rfl

@[simp, grind =]
theorem ternaryDigitCount_zero_top (d : ℕ) (x : ℝ) : ternaryDigitCount d 1 0 x = 0 := by
  simp [ternaryDigitCount_def]

theorem ternaryOneCount_le (n : ℕ) (x : ℝ) : ternaryOneCount 1 n x ≤ n := by
  rw [ternaryOneCount, ternaryDigitCount_def]
  calc ((Finset.Icc 1 n).filter fun j ↦ 1 ≤ j ∧ ternaryDigit x j = 1).card
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Partition of `Finset.Icc 1 n` into digits `0`, `1`, `2`:
`I_0(1, n; x) + I_1(1, n; x) + I_2(1, n; x) = n`. -/
theorem ternaryDigitCount_zero_add_one_add_two (n : ℕ) (x : ℝ) :
    ternaryDigitCount 0 1 n x + ternaryDigitCount 1 1 n x + ternaryDigitCount 2 1 n x = n := by
  have hpart : ∀ j ∈ Finset.Icc 1 n,
      (if ternaryDigit x j = 0 then 1 else 0) +
      (if ternaryDigit x j = 1 then 1 else 0) +
      (if ternaryDigit x j = 2 then 1 else 0) = 1 := fun j _ ↦ by
    have hj := ternaryDigit_lt_three x j
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl hpart
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Nat.card_Icc,
    add_tsub_cancel_right, smul_eq_mul, mul_one] at hsum
  have hcard : ∀ d : ℕ, ((Finset.Icc 1 n).filter fun j ↦ ternaryDigit x j = d).card =
      ternaryDigitCount d 1 n x := fun d ↦ by
    rw [ternaryDigitCount_def]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hcard 0, hcard 1, hcard 2] at hsum
  exact hsum

/-- Linear combination identity:
`3 I_0(1, n; x) - 6 I_1(1, n; x) + 3 I_2(1, n; x) = 3 (n - 3 I_1(1, n; x))`. -/
theorem three_mul_digitWeight_eq (n : ℕ) (x : ℝ) :
    3 * (ternaryDigitCount 0 1 n x : ℤ) - 6 * (ternaryDigitCount 1 1 n x : ℤ) +
      3 * (ternaryDigitCount 2 1 n x : ℤ) =
        3 * ((n : ℤ) - 3 * (ternaryOneCount 1 n x : ℤ)) := by
  have hsum : (ternaryDigitCount 0 1 n x : ℤ) + (ternaryDigitCount 1 1 n x : ℤ) +
      (ternaryDigitCount 2 1 n x : ℤ) = (n : ℤ) := by
    exact_mod_cast ternaryDigitCount_zero_add_one_add_two n x
  linarith

/-- Digit shift identities on `[0, 1]`: scaling and shifting `x` shifts canonical ternary digits. -/
theorem ternaryDigit_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 3) (k : ℕ) :
    ternaryDigit x 1 = 0 ∧ ternaryDigit (3 * x) (k + 1) = ternaryDigit x (k + 2) := by
  have hx_lt1 : x < 1 := hx1.trans (by norm_num)
  have h3x_lt1 : 3 * x < 1 := by linarith
  have hdig0 : Real.digits x 3 0 = 0 := by
    have hfl : ⌊x * 3⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [Real.digits, hfl]
  refine ⟨by rw [ternaryDigit_of_ne_one hx_lt1.ne le_rfl]; simp [hdig0], ?_⟩
  rw [ternaryDigit_of_ne_one h3x_lt1.ne (by omega), ternaryDigit_of_ne_one hx_lt1.ne (by omega)]
  simp only [Nat.add_sub_cancel]
  have hfract : Int.fract (((3 : ℕ) : ℝ) ^ 1 * x) = 3 * x := by
    push_cast; rw [pow_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, h3x_lt1⟩
  have hshift := Real.digits_add (b := 3) (by norm_num) ⟨hx0, hx_lt1⟩ k 1
  rw [hfract, add_comm k 1] at hshift
  rw [show k + 2 - 1 = 1 + k by omega]
  exact congrArg Fin.val hshift.symm

theorem ternaryDigit_three_mul_sub_one {x : ℝ} (hx0 : 1 / 3 ≤ x) (hx1 : x < 2 / 3) (k : ℕ) :
    ternaryDigit x 1 = 1 ∧ ternaryDigit (3 * x - 1) (k + 1) = ternaryDigit x (k + 2) := by
  have hx_lt1 : x < 1 := hx1.trans (by norm_num)
  have h3x_lt1 : 3 * x - 1 < 1 := by linarith
  have hdig0 : Real.digits x 3 0 = 1 := by
    have hfl : ⌊x * 3⌋₊ = 1 :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    apply Fin.ext; simp [Real.digits, hfl]
  refine ⟨by rw [ternaryDigit_of_ne_one hx_lt1.ne le_rfl]; simp [hdig0], ?_⟩
  rw [ternaryDigit_of_ne_one h3x_lt1.ne (by omega), ternaryDigit_of_ne_one hx_lt1.ne (by omega)]
  simp only [Nat.add_sub_cancel]
  have hfract : Int.fract (((3 : ℕ) : ℝ) ^ 1 * x) = 3 * x - 1 := by
    push_cast; rw [pow_one, Int.fract]
    have hfl : ⌊3 * x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfl]; push_cast; ring
  have hshift := Real.digits_add (b := 3) (by norm_num) ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hx0,
    hx_lt1⟩ k 1
  rw [hfract, add_comm k 1] at hshift
  rw [show k + 2 - 1 = 1 + k by omega]
  exact congrArg Fin.val hshift.symm

theorem ternaryDigit_three_mul_sub_two {x : ℝ} (hx0 : 2 / 3 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    ternaryDigit x 1 = 2 ∧ ternaryDigit (3 * x - 2) (k + 1) = ternaryDigit x (k + 2) := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · norm_num
  · have h3x_lt1 : 3 * x - 2 < 1 := by linarith
    have hdig0 : Real.digits x 3 0 = 2 := by
      have hfl : ⌊x * 3⌋₊ = 2 :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      apply Fin.ext; simp [Real.digits, hfl]
    refine ⟨by rw [ternaryDigit_of_ne_one hlt.ne le_rfl]; simp [hdig0], ?_⟩
    rw [ternaryDigit_of_ne_one h3x_lt1.ne (by omega), ternaryDigit_of_ne_one hlt.ne (by omega)]
    simp only [Nat.add_sub_cancel]
    have hfract : Int.fract (((3 : ℕ) : ℝ) ^ 1 * x) = 3 * x - 2 := by
      push_cast; rw [pow_one, Int.fract]
      have hfl : ⌊3 * x⌋ = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl]; push_cast; ring
    have hshift := Real.digits_add (b := 3) (by norm_num)
      ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx0, hlt⟩ k 1
    rw [hfract, add_comm k 1] at hshift
    rw [show k + 2 - 1 = 1 + k by omega]
    exact congrArg Fin.val hshift.symm

end TernaryDigits

/-! ### 2. Kobayashi's Series Representation and Analyticity in `a` -/

section KobayashiRepresentation

/-- Kobayashi's multiplicative factor `p(d)` (`p(0) = a`, `p(1) = 1 - 2a`, `p(2) = a`). -/
def kobayashiP (a : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then 1 - 2 * a else a

/-- Kobayashi's additive factor `q(d)` (`q(0) = 0`, `q(1) = a`, `q(2) = 1 - a`). -/
def kobayashiQ (a : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else if d = 1 then a else 1 - a

/-- Derivative `s(d) = q'(d)` (`s(0) = 0`, `s(1) = 1`, `s(2) = -1`). -/
def kobayashiS (d : ℕ) : ℝ :=
  if d = 0 then 0 else if d = 1 then 1 else -1

/-- Definitional expansion of `kobayashiS`. -/
theorem kobayashiS_def (d : ℕ) :
    kobayashiS d = if d = 0 then 0 else if d = 1 then 1 else -1 :=
  rfl

@[simp] theorem kobayashiP_zero (a : ℝ) : kobayashiP a 0 = a := by simp [kobayashiP]
@[simp] theorem kobayashiP_one (a : ℝ) : kobayashiP a 1 = 1 - 2 * a := by simp [kobayashiP]
@[simp] theorem kobayashiP_two (a : ℝ) : kobayashiP a 2 = a := by simp [kobayashiP]

@[simp] theorem kobayashiQ_zero (a : ℝ) : kobayashiQ a 0 = 0 := by simp [kobayashiQ]
@[simp] theorem kobayashiQ_one (a : ℝ) : kobayashiQ a 1 = a := by simp [kobayashiQ]
@[simp] theorem kobayashiQ_two (a : ℝ) : kobayashiQ a 2 = 1 - a := by simp [kobayashiQ]

@[simp] theorem kobayashiS_zero : kobayashiS 0 = 0 := by simp [kobayashiS]
@[simp] theorem kobayashiS_one : kobayashiS 1 = 1 := by simp [kobayashiS]
@[simp] theorem kobayashiS_two : kobayashiS 2 = -1 := by simp [kobayashiS]

/-- At `a = 1 / 3`, `kobayashiQ (1 / 3) d = d / 3` for every `d < 3`. -/
theorem kobayashiQ_one_third {d : ℕ} (hd : d < 3) : kobayashiQ (1 / 3) d = (d : ℝ) / 3 := by
  interval_cases d <;> norm_num

/-- Closed-form product:
`∏_{l=1}^n p(ε_l(x)) = a ^ (n - I_1(1, n; x)) * (1 - 2a) ^ I_1(1, n; x)`. -/
theorem prod_kobayashiP_eq_pow (a x : ℝ) (n : ℕ) :
    (∏ l ∈ Finset.range n, kobayashiP a (ternaryDigit x (l + 1))) =
      a ^ (n - ternaryOneCount 1 n x) * (1 - 2 * a) ^ ternaryOneCount 1 n x := by
  have hbij : ternaryOneCount 1 n x =
      ((Finset.range n).filter fun l ↦ ternaryDigit x (l + 1) = 1).card := by
    rw [ternaryOneCount, ternaryDigitCount_def]
    refine Finset.card_bij (fun j _ ↦ j - 1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢
      exact ⟨by omega, by rw [Nat.sub_add_cancel hj.2.1]; exact hj.2.2⟩
    · intro j₁ hj₁ j₂ hj₂ _
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      refine ⟨l + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by omega, hl.2⟩
  rw [hbij, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun l ↦ ternaryDigit x (l + 1) = 1)]
  have hp1 : (∏ l ∈ (Finset.range n).filter (fun l ↦ ternaryDigit x (l + 1) = 1),
      kobayashiP a (ternaryDigit x (l + 1))) =
      (1 - 2 * a) ^ ((Finset.range n).filter fun l ↦ ternaryDigit x (l + 1) = 1).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [(Finset.mem_filter.mp hl).2, kobayashiP_one]
  have hp0 : (∏ l ∈ (Finset.range n).filter (fun l ↦ ¬ ternaryDigit x (l + 1) = 1),
      kobayashiP a (ternaryDigit x (l + 1))) =
      a ^ ((Finset.range n).filter fun l ↦ ¬ ternaryDigit x (l + 1) = 1).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    simp [kobayashiP, (Finset.mem_filter.mp hl).2]
  have hcomp : ((Finset.range n).filter fun l ↦ ¬ ternaryDigit x (l + 1) = 1).card =
      n - ((Finset.range n).filter fun l ↦ ternaryDigit x (l + 1) = 1).card := by
    have hsum : ∑ l ∈ Finset.range n,
        ((if ternaryDigit x (l + 1) = 1 then 1 else 0) +
          if ¬ ternaryDigit x (l + 1) = 1 then 1 else 0) = n := by
      calc ∑ l ∈ Finset.range n,
            ((if ternaryDigit x (l + 1) = 1 then 1 else 0) +
              if ¬ ternaryDigit x (l + 1) = 1 then 1 else 0)
          = ∑ _ ∈ Finset.range n, 1 := Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> rfl
        _ = n := by simp
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    omega
  rw [hp1, hp0, hcomp, mul_comm]

/-- `n`-th summand of Kobayashi's series representation `\eqref{eq:kobayashi}`. -/
noncomputable def kobayashiTerm (a x : ℝ) (n : ℕ) : ℝ :=
  (∏ l ∈ Finset.range n, kobayashiP a (ternaryDigit x (l + 1))) *
    kobayashiQ a (ternaryDigit x (n + 1))

/-- Kobayashi's ternary series representation of Okamoto's function (`\eqref{eq:kobayashi}`). -/
noncomputable def kobayashiFun (a x : ℝ) : ℝ :=
  ∑' n : ℕ, kobayashiTerm a x n

/-- Definitional expansion of `kobayashiFun`. -/
theorem kobayashiFun_def (a x : ℝ) : kobayashiFun a x = ∑' n : ℕ, kobayashiTerm a x n :=
  rfl

theorem abs_kobayashiTerm_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) (n : ℕ) :
    |kobayashiTerm a x n| ≤ okamotoContractionFactor a ^ n := by
  rw [kobayashiTerm, abs_mul]
  have hprod : |∏ l ∈ Finset.range n, kobayashiP a (ternaryDigit x (l + 1))| ≤
      okamotoContractionFactor a ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, abs_mul, pow_succ]
      refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg (okamotoContractionFactor_nonneg a) m)
      dsimp only [kobayashiP]
      split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
  have hq : |kobayashiQ a (ternaryDigit x (n + 1))| ≤ 1 := by
    dsimp only [kobayashiQ]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans (by simpa using hprod)

theorem summable_kobayashiTerm {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    Summable (kobayashiTerm a x) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (okamotoContractionFactor_nonneg a)
      (okamotoContractionFactor_lt_one ha0 ha1)) fun n ↦ ?_
  simpa [Real.norm_eq_abs] using abs_kobayashiTerm_le ha0 ha1 x n

/-- Kobayashi's series satisfies Okamoto's functional equation `\eqref{FE:F_a}` on `[0, 1]`. -/
theorem kobayashiFun_functional_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    kobayashiFun a x =
      if x ≤ 1 / 3 then a * kobayashiFun a (3 * x)
      else if x ≤ 2 / 3 then (1 - 2 * a) * kobayashiFun a (3 * x - 1) + a
      else a * kobayashiFun a (3 * x - 2) + (1 - a) := by
  rw [kobayashiFun_def, (summable_kobayashiTerm ha0 ha1 x).tsum_eq_zero_add]
  simp only [kobayashiTerm, Finset.range_zero, Finset.prod_empty, one_mul, zero_add]
  split_ifs with h1 h2
  · rcases lt_or_eq_of_le h1 with hlt | rfl
    · obtain ⟨hd1, _⟩ := ternaryDigit_three_mul hx0 hlt 0
      rw [hd1, kobayashiQ_zero, zero_add, kobayashiFun_def, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [Finset.prod_range_succ', hd1, kobayashiP_zero, kobayashiTerm]
      have hprod : (∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit x (k + 1 + 1))) =
          ∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit (3 * x) (k + 1)) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [(ternaryDigit_three_mul hx0 hlt k).2]
      rw [hprod, (ternaryDigit_three_mul hx0 hlt n).2]
      ring
    · obtain ⟨hd1, _⟩ := ternaryDigit_three_mul_sub_one le_rfl (by norm_num) 0
      rw [hd1, kobayashiQ_one]
      have hzero : ∀ n : ℕ,
          (∏ l ∈ Finset.range (n + 1), kobayashiP a (ternaryDigit (1 / 3) (l + 1))) *
            kobayashiQ a (ternaryDigit (1 / 3) (n + 1 + 1)) = 0 := fun n ↦ by
        have hdig : ternaryDigit (1 / 3) (n + 1 + 1) = 0 := by
          have hs := (ternaryDigit_three_mul_sub_one le_rfl (by norm_num) n).2
          norm_num at hs
          exact hs.symm
        rw [hdig, kobayashiQ_zero, mul_zero]
      simp_rw [hzero]
      rw [tsum_zero, add_zero]
      have hone : kobayashiFun a (3 * (1 / 3)) = 1 := by
        norm_num [kobayashiFun_def, kobayashiTerm]
        have hgeom : ∀ n : ℕ, a ^ n * (1 - a) = (1 - a) * a ^ n := fun n ↦ mul_comm _ _
        simp_rw [hgeom]
        rw [tsum_mul_left, tsum_geometric_of_lt_one ha0.le ha1]
        field_simp [sub_ne_zero.mpr ha1.ne']
      rw [hone, mul_one]
  · push Not at h1
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · obtain ⟨hd1, _⟩ := ternaryDigit_three_mul_sub_one h1.le hlt 0
      rw [hd1, kobayashiQ_one, kobayashiFun_def, ← tsum_mul_left, add_comm]
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [Finset.prod_range_succ', hd1, kobayashiP_one, kobayashiTerm]
      have hprod : (∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit x (k + 1 + 1))) =
          ∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit (3 * x - 1) (k + 1)) :=
        Finset.prod_congr rfl fun k _ ↦ by
          rw [(ternaryDigit_three_mul_sub_one h1.le hlt k).2]
      rw [hprod, (ternaryDigit_three_mul_sub_one h1.le hlt n).2]
      ring
    · obtain ⟨hd1, _⟩ := ternaryDigit_three_mul_sub_two le_rfl (by norm_num) 0
      rw [hd1, kobayashiQ_two]
      have hzero : ∀ n : ℕ,
          (∏ l ∈ Finset.range (n + 1), kobayashiP a (ternaryDigit (2 / 3) (l + 1))) *
            kobayashiQ a (ternaryDigit (2 / 3) (n + 1 + 1)) = 0 := fun n ↦ by
        have hdig : ternaryDigit (2 / 3) (n + 1 + 1) = 0 := by
          have hs := (ternaryDigit_three_mul_sub_two le_rfl (by norm_num) n).2
          norm_num at hs
          exact hs.symm
        rw [hdig, kobayashiQ_zero, mul_zero]
      simp_rw [hzero]
      rw [tsum_zero, add_zero]
      have hone : kobayashiFun a (3 * (2 / 3) - 1) = 1 := by
        norm_num [kobayashiFun_def, kobayashiTerm]
        have hgeom : ∀ n : ℕ, a ^ n * (1 - a) = (1 - a) * a ^ n := fun n ↦ mul_comm _ _
        simp_rw [hgeom]
        rw [tsum_mul_left, tsum_geometric_of_lt_one ha0.le ha1]
        field_simp [sub_ne_zero.mpr ha1.ne']
      rw [hone]
      ring
  · push Not at h1 h2
    obtain ⟨hd1, _⟩ := ternaryDigit_three_mul_sub_two h2.le hx1 0
    rw [hd1, kobayashiQ_two, kobayashiFun_def, ← tsum_mul_left, add_comm]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [Finset.prod_range_succ', hd1, kobayashiP_two, kobayashiTerm]
    have hprod : (∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit x (k + 1 + 1))) =
        ∏ k ∈ Finset.range n, kobayashiP a (ternaryDigit (3 * x - 2) (k + 1)) :=
      Finset.prod_congr rfl fun k _ ↦ by
        rw [(ternaryDigit_three_mul_sub_two h2.le hx1 k).2]
    rw [hprod, (ternaryDigit_three_mul_sub_two h2.le hx1 n).2]
    ring

/-- **Equality of Kobayashi's series and Okamoto's function** (`\eqref{eq:kobayashi}`):
for every `a ∈ (0, 1)` and `x ∈ [0, 1]`, `kobayashiFun a x = okamotoFun a x`. -/
theorem kobayashiFun_eq_okamotoFun {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    kobayashiFun a x = okamotoFun a x := by
  set r := okamotoContractionFactor a
  have hr0 : 0 ≤ r := okamotoContractionFactor_nonneg a
  have hr1 : r < 1 := okamotoContractionFactor_lt_one ha0 ha1
  let M : ℝ := 1 / (1 - r) + 1
  have hM : ∀ y ∈ Icc (0 : ℝ) 1, |kobayashiFun a y - okamotoFun a y| ≤ M := by
    intro y hy
    have hK : |kobayashiFun a y| ≤ 1 / (1 - r) := by
      rw [kobayashiFun_def]
      calc |∑' n : ℕ, kobayashiTerm a y n|
          ≤ ∑' n : ℕ, |kobayashiTerm a y n| :=
            norm_tsum_le_tsum_norm (summable_kobayashiTerm ha0 ha1 y).norm
        _ ≤ ∑' n : ℕ, r ^ n :=
            (summable_kobayashiTerm ha0 ha1 y).abs.tsum_le_tsum
              (fun n ↦ abs_kobayashiTerm_le ha0 ha1 y n)
              (summable_geometric_of_lt_one hr0 hr1)
        _ = 1 / (1 - r) := by rw [tsum_geometric_of_lt_one hr0 hr1, one_div]
    have hF := okamotoFun_mem_Icc ha0 ha1 hy
    calc |kobayashiFun a y - okamotoFun a y|
        ≤ |kobayashiFun a y| + |okamotoFun a y| := abs_sub _ _
      _ ≤ 1 / (1 - r) + 1 := by linarith [abs_of_nonneg hF.1, hF.2]
  have hstep : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, |kobayashiFun a y - okamotoFun a y| ≤ r ^ n * M := by
    intro n
    induction n with
    | zero => simpa using hM
    | succ n ih =>
      intro y hy
      rw [kobayashiFun_functional_eq ha0 ha1 hy.1 hy.2, okamotoFun_functional_eq ha0 ha1 hy]
      split_ifs with c1 c2
      · have hy3 : 3 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
        have hdiff : a * kobayashiFun a (3 * y) - a * okamotoFun a (3 * y) =
            a * (kobayashiFun a (3 * y) - okamotoFun a (3 * y)) := by ring
        rw [hdiff, abs_mul, pow_succ', mul_assoc]
        exact mul_le_mul (le_max_left _ _) (ih (3 * y) hy3) (abs_nonneg _) hr0
      · push Not at c1
        have hy3 : 3 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
        have hdiff : ((1 - 2 * a) * kobayashiFun a (3 * y - 1) + a) -
            ((1 - 2 * a) * okamotoFun a (3 * y - 1) + a) =
            (1 - 2 * a) * (kobayashiFun a (3 * y - 1) - okamotoFun a (3 * y - 1)) := by ring
        rw [hdiff, abs_mul, pow_succ', mul_assoc]
        exact mul_le_mul (le_max_right _ _) (ih (3 * y - 1) hy3) (abs_nonneg _) hr0
      · push Not at c1 c2
        have hy3 : 3 * y - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
        have hdiff : (a * kobayashiFun a (3 * y - 2) + (1 - a)) -
            (a * okamotoFun a (3 * y - 2) + (1 - a)) =
            a * (kobayashiFun a (3 * y - 2) - okamotoFun a (3 * y - 2)) := by ring
        rw [hdiff, abs_mul, pow_succ', mul_assoc]
        exact mul_le_mul (le_max_left _ _) (ih (3 * y - 2) hy3) (abs_nonneg _) hr0
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const M
  have hle0 : |kobayashiFun a x - okamotoFun a x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hstep n x ⟨hx0, hx1⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Complex extension of Kobayashi's `n`-th summand for holomorphic continuation in `a`. -/
noncomputable def kobayashiTermComplex (x : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (∏ l ∈ Finset.range n, if ternaryDigit x (l + 1) = 1 then 1 - 2 * z else z) *
    (if ternaryDigit x (n + 1) = 0 then 0 else if ternaryDigit x (n + 1) = 1 then z else 1 - z)

private lemma kobayashiTermComplex_ofReal (x t : ℝ) (n : ℕ) :
    kobayashiTermComplex x n (t : ℂ) = ((kobayashiTerm t x n : ℝ) : ℂ) := by
  simp only [kobayashiTermComplex, kobayashiTerm, kobayashiP, kobayashiQ]
  push_cast
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    split_ifs <;> push_cast <;> rfl
  · split_ifs <;> push_cast <;> rfl

private lemma exists_ball_kobayashiTermComplex_bound (x : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ r > 0, (∀ t : ℝ, t ∈ Ioo (a - r) (a + r) → 0 < t ∧ t < 1) ∧
      ∃ ρ < (1 : ℝ), 0 ≤ ρ ∧ ∀ n : ℕ, ∀ z ∈ Metric.ball (a : ℂ) r,
        ‖kobayashiTermComplex x n z‖ ≤ 2 * ρ ^ n := by
  let z₀ : ℂ := (a : ℂ)
  have hz₀1 : ‖z₀‖ < 1 := by
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, ha1⟩
  have hz₀2 : ‖1 - 2 * z₀‖ < 1 := by
    have hsub : (1 : ℂ) - 2 * z₀ = ((1 - 2 * a : ℝ) : ℂ) := by dsimp [z₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let ε : ℝ := min ((1 - ‖z₀‖) / 2) ((1 - ‖1 - 2 * z₀‖) / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  let ρ : ℝ := max (‖z₀‖ + ε) (‖1 - 2 * z₀‖ + 2 * ε)
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (by linarith [norm_nonneg z₀])
  have hρ1 : ρ < 1 := by
    rw [max_lt_iff]
    exact ⟨by have := min_le_left ((1 - ‖z₀‖) / 2) ((1 - ‖1 - 2 * z₀‖) / 4); linarith,
      by have := min_le_right ((1 - ‖z₀‖) / 2) ((1 - ‖1 - 2 * z₀‖) / 4); linarith⟩
  refine ⟨ε, hε_pos, fun t ht ↦ ?_, ρ, hρ1, hρ0, fun n z hz ↦ ?_⟩
  · have hnorm_z₀ : ‖z₀‖ = a := by simp [z₀, abs_of_pos ha0]
    have hε_le : ε ≤ (1 - a) / 2 := by
      have := min_le_left ((1 - ‖z₀‖) / 2) ((1 - ‖1 - 2 * z₀‖) / 4)
      linarith [hnorm_z₀]
    have hε_le2 : ε ≤ a := by
      have h1 : ε ≤ (1 - ‖1 - 2 * z₀‖) / 4 := min_le_right _ _
      have hsub : (1 : ℂ) - 2 * z₀ = ((1 - 2 * a : ℝ) : ℂ) := by dsimp [z₀]; push_cast; ring
      have h2 : 1 - 2 * a ≤ ‖1 - 2 * z₀‖ := by
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
      linarith
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ ≤ ρ := by
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + ε := by linarith
        _ ≤ ρ := le_max_left _ _
    have h12z_norm : ‖1 - 2 * z‖ ≤ ρ := by
      calc ‖1 - 2 * z‖ = ‖(1 - 2 * z₀) + (-2) * (z - z₀)‖ := by ring_nf
        _ ≤ ‖1 - 2 * z₀‖ + ‖(-2 : ℂ) * (z - z₀)‖ := norm_add_le _ _
        _ = ‖1 - 2 * z₀‖ + 2 * ‖z - z₀‖ := by simp
        _ ≤ ‖1 - 2 * z₀‖ + 2 * ε := by linarith
        _ ≤ ρ := le_max_right _ _
    rw [kobayashiTermComplex, norm_mul]
    have hprod : ‖∏ l ∈ Finset.range n, if ternaryDigit x (l + 1) = 1 then 1 - 2 * z else z‖ ≤
        ρ ^ n := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, norm_mul, pow_succ]
        refine mul_le_mul ih ?_ (norm_nonneg _) (pow_nonneg hρ0 m)
        split_ifs
        · exact h12z_norm
        · exact hz_norm
    have hq : ‖if ternaryDigit x (n + 1) = 0 then (0 : ℂ)
        else if ternaryDigit x (n + 1) = 1 then z else 1 - z‖ ≤ 2 := by
      split_ifs
      · simp
      · exact hz_norm.trans (hρ1.le.trans one_le_two)
      · calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by simp [hz_norm.trans hρ1.le]
          _ = 2 := by norm_num
    calc ‖∏ l ∈ Finset.range n, if ternaryDigit x (l + 1) = 1 then 1 - 2 * z else z‖ *
          ‖if ternaryDigit x (n + 1) = 0 then (0 : ℂ)
            else if ternaryDigit x (n + 1) = 1 then z else 1 - z‖
        ≤ ρ ^ n * 2 := mul_le_mul hprod hq (norm_nonneg _) (pow_nonneg hρ0 n)
      _ = 2 * ρ ^ n := mul_comm _ _

private lemma differentiable_kobayashiTermComplex (x : ℝ) (n : ℕ) :
    Differentiable ℂ (kobayashiTermComplex x n) := by
  unfold kobayashiTermComplex
  refine Differentiable.mul ?_ ?_
  · induction n with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.prod_range_succ]
      refine ih.mul ?_
      split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

/-- **Real-analyticity of `a ↦ F_a(x)` on `(0, 1)`**: for every `x ∈ [0, 1]`, `a ↦ okamotoFun a x`
is real-analytic at every `a ∈ (0, 1)`. -/
theorem analyticAt_okamotoFun_param {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    AnalyticAt ℝ (fun t : ℝ ↦ okamotoFun t x) a := by
  obtain ⟨r, hr, hsub, ρ, hρ1, hρ0, hbound⟩ := exists_ball_kobayashiTermComplex_bound x ha0 ha1
  have hdiff_term :
      ∀ n : ℕ, DifferentiableOn ℂ (kobayashiTermComplex x n) (Metric.ball (a : ℂ) r) :=
    fun n ↦ (differentiable_kobayashiTermComplex x n).differentiableOn
  have hdiff_tsum : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (Metric.ball (a : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2) hdiff_term Metric.isOpen_ball hbound
  have h_an_C : AnalyticAt ℂ (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (a : ℂ) :=
    hdiff_tsum.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have h_an_R : AnalyticAt ℝ (fun t : ℝ ↦ (∑' n : ℕ, kobayashiTermComplex x n (t : ℂ)).re) a :=
    Complex.reCLM.analyticAt _ |>.comp
      (h_an_C.restrictScalars.comp (Complex.ofRealCLM.analyticAt a))
  have hev : (fun t : ℝ ↦ okamotoFun t x) =ᶠ[𝓝 a]
      fun t : ℝ ↦ (∑' n : ℕ, kobayashiTermComplex x n (t : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self a hr) (lt_add_of_pos_right a hr)] with t ht
    obtain ⟨ht0, ht1⟩ := hsub t ht
    rw [← kobayashiFun_eq_okamotoFun ht0 ht1 hx0 hx1, kobayashiFun_def]
    simp_rw [kobayashiTermComplex_ofReal]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact h_an_R.congr hev.symm

/-- Term-by-term derivative of `kobayashiTerm a x n` with respect to `a`:
`s(ε_1(x))` for `n = 0`, and for `n ≥ 1`, the exact product-rule derivative of
`a ^ (n - I_1(1, n)) * (1 - 2a) ^ I_1(1, n) * q(ε_{n+1}(x))`. -/
noncomputable def kobayashiDerivTerm (a x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then kobayashiS (ternaryDigit x 1)
  else
    let k := ternaryOneCount 1 n x
    (((n - k : ℕ) : ℝ) * a ^ (n - k - 1) * (1 - 2 * a) ^ k -
        2 * (k : ℝ) * a ^ (n - k) * (1 - 2 * a) ^ (k - 1)) *
      kobayashiQ a (ternaryDigit x (n + 1)) +
    a ^ (n - k) * (1 - 2 * a) ^ k * kobayashiS (ternaryDigit x (n + 1))

private lemma hasDerivAt_kobayashiTerm (a x : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ kobayashiTerm t x n) (kobayashiDerivTerm a x n) a := by
  have hq_deriv : ∀ d : ℕ, HasDerivAt (fun t : ℝ ↦ kobayashiQ t d) (kobayashiS d) a := fun d ↦ by
    dsimp only [kobayashiQ, kobayashiS]
    split_ifs
    · exact hasDerivAt_const a (0 : ℝ)
    · exact hasDerivAt_id a
    · have hneg : HasDerivAt (fun t : ℝ ↦ 1 + -t) (-1) a :=
        (hasDerivAt_id a).neg.const_add (1 : ℝ)
      simpa [sub_eq_add_neg] using hneg
  cases n with
  | zero =>
    simpa [kobayashiTerm, kobayashiDerivTerm] using hq_deriv (ternaryDigit x 1)
  | succ m =>
    set n := m + 1
    set k := ternaryOneCount 1 n x
    have hk_le : k ≤ n := ternaryOneCount_le n x
    have hterm_eq : (fun t : ℝ ↦ kobayashiTerm t x n) =
        fun t : ℝ ↦ (t ^ (n - k) * (1 - 2 * t) ^ k) * kobayashiQ t (ternaryDigit x (n + 1)) := by
      ext t
      rw [kobayashiTerm, prod_kobayashiP_eq_pow]
    rw [hterm_eq]
    have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (n - k)) (((n - k : ℕ) : ℝ) * a ^ (n - k - 1)) a :=
      hasDerivAt_pow (n - k) a
    have h12 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) a := by
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 a := by simpa using (hasDerivAt_id a).const_mul 2
      have hneg : HasDerivAt (fun t : ℝ ↦ 1 + -(2 * t)) (-2) a := h2.neg.const_add (1 : ℝ)
      simpa [sub_eq_add_neg] using hneg
    have hpow2 : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) ^ k)
        ((k : ℝ) * (1 - 2 * a) ^ (k - 1) * (-2)) a :=
      (hasDerivAt_pow k (1 - 2 * a)).comp a h12
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ (n - k) * (1 - 2 * t) ^ k)
        (((n - k : ℕ) : ℝ) * a ^ (n - k - 1) * (1 - 2 * a) ^ k -
          2 * (k : ℝ) * a ^ (n - k) * (1 - 2 * a) ^ (k - 1)) a := by
      convert hpow1.mul hpow2 using 1
      ring
    convert hprod.mul (hq_deriv (ternaryDigit x (n + 1))) using 1
    simp [kobayashiDerivTerm, n, k]

/-- **Partial derivative of Okamoto's function with respect to `a`**: for every `a ∈ (0, 1)` and
`x ∈ [0, 1]`, `HasDerivAt (fun t ↦ okamotoFun t x) (∑' n : ℕ, kobayashiDerivTerm a x n) a`. -/
theorem hasDerivAt_okamotoFun_param {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun t : ℝ ↦ okamotoFun t x) (∑' n : ℕ, kobayashiDerivTerm a x n) a := by
  obtain ⟨r, hr, hsub, ρ, hρ1, hρ0, hbound⟩ := exists_ball_kobayashiTermComplex_bound x ha0 ha1
  have hdiff_term :
      ∀ n : ℕ, DifferentiableOn ℂ (kobayashiTermComplex x n) (Metric.ball (a : ℂ) r) :=
    fun n ↦ (differentiable_kobayashiTermComplex x n).differentiableOn
  have hsum_deriv_C := Complex.hasSum_deriv_of_summable_norm
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2) hdiff_term Metric.isOpen_ball
    hbound (Metric.mem_ball_self hr)
  have hdiff_tsum : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (Metric.ball (a : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2) hdiff_term Metric.isOpen_ball hbound
  have hd_C : HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z)
      (deriv (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (a : ℂ)) (a : ℂ) :=
    (hdiff_tsum.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasDerivAt
  have hd_R : HasDerivAt (fun t : ℝ ↦ (∑' n : ℕ, kobayashiTermComplex x n (t : ℂ)).re)
      (deriv (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (a : ℂ)).re a := by
    have hcomp := (Complex.reCLM.hasFDerivAt.comp (a : ℂ)
      (hd_C.hasFDerivAt.restrictScalars ℝ)).comp a Complex.ofRealCLM.hasFDerivAt
    simpa [Function.comp_def] using hcomp.hasDerivAt
  have hev : (fun t : ℝ ↦ okamotoFun t x) =ᶠ[𝓝 a]
      fun t : ℝ ↦ (∑' n : ℕ, kobayashiTermComplex x n (t : ℂ)).re := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self a hr) (lt_add_of_pos_right a hr)] with t ht
    obtain ⟨ht0, ht1⟩ := hsub t ht
    rw [← kobayashiFun_eq_okamotoFun ht0 ht1 hx0 hx1, kobayashiFun_def]
    simp_rw [kobayashiTermComplex_ofReal]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hd_ok : HasDerivAt (fun t : ℝ ↦ okamotoFun t x)
      (deriv (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (a : ℂ)).re a :=
    hd_R.congr_of_eventuallyEq hev
  have hterm_deriv_eq : ∀ n : ℕ,
      (deriv (kobayashiTermComplex x n) (a : ℂ)).re = kobayashiDerivTerm a x n := by
    intro n
    have hd_n_C : HasDerivAt (kobayashiTermComplex x n)
        (deriv (kobayashiTermComplex x n) (a : ℂ)) (a : ℂ) :=
      ((hdiff_term n).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasDerivAt
    have hd_n_R : HasDerivAt (fun t : ℝ ↦ (kobayashiTermComplex x n (t : ℂ)).re)
        (deriv (kobayashiTermComplex x n) (a : ℂ)).re a := by
      have hcomp := (Complex.reCLM.hasFDerivAt.comp (a : ℂ)
        (hd_n_C.hasFDerivAt.restrictScalars ℝ)).comp a Complex.ofRealCLM.hasFDerivAt
      simpa [Function.comp_def] using hcomp.hasDerivAt
    have hfun_eq : (fun t : ℝ ↦ (kobayashiTermComplex x n (t : ℂ)).re) =
        fun t : ℝ ↦ kobayashiTerm t x n := by
      ext t; simp [kobayashiTermComplex_ofReal]
    rw [hfun_eq] at hd_n_R
    exact hd_n_R.unique (hasDerivAt_kobayashiTerm a x n)
  have hsum_re : HasSum (fun n : ℕ ↦ (deriv (kobayashiTermComplex x n) (a : ℂ)).re)
      (deriv (fun z : ℂ ↦ ∑' n : ℕ, kobayashiTermComplex x n z) (a : ℂ)).re :=
    Complex.reCLM.hasSum hsum_deriv_C
  simp_rw [hterm_deriv_eq] at hsum_re
  rwa [hsum_re.tsum_eq]

/-- **Evaluation of `kobayashiDerivTerm` at `a = 1 / 3`** (`\eqref{expression-K1}`):
for every `x ∈ [0, 1]` and `n : ℕ`, `kobayashiDerivTerm (1 / 3) x n` equals
`(1 / 3) ^ n * (s(ε_{n+1}(x)) + (n - 3 I_1(1, n; x)) * ε_{n+1}(x))`. -/
theorem kobayashiDerivTerm_one_third {x : ℝ} (n : ℕ) :
    kobayashiDerivTerm (1 / 3) x n =
      (1 / 3 : ℝ) ^ n *
        (kobayashiS (ternaryDigit x (n + 1)) +
          ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) * (ternaryDigit x (n + 1) : ℝ)) := by
  have hq : kobayashiQ (1 / 3) (ternaryDigit x (n + 1)) = (ternaryDigit x (n + 1) : ℝ) / 3 :=
    kobayashiQ_one_third (ternaryDigit_lt_three x (n + 1))
  cases n with
  | zero =>
    simp [kobayashiDerivTerm]
  | succ m =>
    set n := m + 1
    set k := ternaryOneCount 1 n x
    have hk_le : k ≤ n := ternaryOneCount_le n x
    have h12 : (1 : ℝ) - 2 * (1 / 3 : ℝ) = 1 / 3 := by norm_num
    simp only [kobayashiDerivTerm, h12, hq]
    have hterm1 : ((n - k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n - k - 1) * (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ) =
        ((n : ℝ) - (k : ℝ)) * (1 / 3 : ℝ) ^ n := by
      rcases eq_or_lt_of_le hk_le with h_eq | h_lt
      · simp [h_eq]
      · rw [Nat.cast_sub hk_le]
        have hmul : ((n : ℝ) - (k : ℝ)) * (1 / 3 : ℝ) ^ (n - k - 1) *
            (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ) =
            ((n : ℝ) - (k : ℝ)) * ((1 / 3 : ℝ) ^ (n - k - 1) * (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ)) := by
          ring
        rw [hmul]
        congr 1
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
    have hterm2 : 2 * (k : ℝ) * (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ (k - 1) * (1 / 3 : ℝ) =
        2 * (k : ℝ) * (1 / 3 : ℝ) ^ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · simp [hk0]
      · have hmul : 2 * (k : ℝ) * (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ (k - 1) * (1 / 3 : ℝ) =
            2 * (k : ℝ) * ((1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ (k - 1) * (1 / 3 : ℝ)) := by
          ring
        rw [hmul]
        congr 1
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
    have hpow3 : (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ k = (1 / 3 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc ((((n - k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n - k - 1) * (1 / 3 : ℝ) ^ k -
            2 * (k : ℝ) * (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ (k - 1)) *
          ((ternaryDigit x (n + 1) : ℝ) / 3) +
          (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ k * kobayashiS (ternaryDigit x (n + 1)))
        = ((((n - k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n - k - 1) * (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ)) -
            (2 * (k : ℝ) * (1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ (k - 1) * (1 / 3 : ℝ))) *
          (ternaryDigit x (n + 1) : ℝ) +
          ((1 / 3 : ℝ) ^ (n - k) * (1 / 3 : ℝ) ^ k) * kobayashiS (ternaryDigit x (n + 1)) := by
            ring
      _ = (((n : ℝ) - (k : ℝ)) * (1 / 3 : ℝ) ^ n - 2 * (k : ℝ) * (1 / 3 : ℝ) ^ n) *
            (ternaryDigit x (n + 1) : ℝ) +
          (1 / 3 : ℝ) ^ n * kobayashiS (ternaryDigit x (n + 1)) := by
            rw [hterm1, hterm2, hpow3]
      _ = (1 / 3 : ℝ) ^ n *
            (kobayashiS (ternaryDigit x (n + 1)) +
              ((n : ℝ) - 3 * (k : ℝ)) * (ternaryDigit x (n + 1) : ℝ)) := by
            ring

/-- **Series formula `\eqref{expression-K1}` for `∂_a F_a(x)|_{a=1/3}`**: for every `x ∈ [0, 1]`,
`HasDerivAt (fun a ↦ okamotoFun a x) (∑' n, (1/3)^n * (s(ε_{n+1}(x)) + (n - 3 I_1) ε_{n+1}(x)))`
at `a = 1 / 3`. -/
theorem hasDerivAt_okamotoFun_one_third_series {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasDerivAt (fun a : ℝ ↦ okamotoFun a x)
      (∑' n : ℕ, (1 / 3 : ℝ) ^ n *
        (kobayashiS (ternaryDigit x (n + 1)) +
          ((n : ℝ) - 3 * (ternaryOneCount 1 n x : ℝ)) * (ternaryDigit x (n + 1) : ℝ)))
      (1 / 3) := by
  have hd := hasDerivAt_okamotoFun_param hx0 hx1 (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  simp_rw [kobayashiDerivTerm_one_third] at hd
  exact hd

/-- Counterexample at `x = 1 / 9`, `a = 1 / 3` to the unlabelled formula on line 270 of
`Draft-Okamoto-partial_derivative.tex`: `F_a(1 / 9) = a ^ 2` has derivative `2 / 3` at `a = 1 / 3`,
whereas omitting differentiation in the `n ≥ 1` summands yields `1 / 9 ≠ 2 / 3`. -/
theorem not_line270_formula_at_one_ninth :
    HasDerivAt (fun a : ℝ ↦ okamotoFun a (1 / 9)) (2 / 3) (1 / 3) ∧
      kobayashiS (ternaryDigit (1 / 9) 1) +
        (1 / 3 : ℝ) ^ (1 - ternaryOneCount 1 1 (1 / 9)) *
          (1 - 2 * (1 / 3 : ℝ)) ^ ternaryOneCount 1 1 (1 / 9) *
          kobayashiQ (1 / 3) (ternaryDigit (1 / 9) 2) = 1 / 9 := by
  have hF_19 : ∀ a ∈ Ioo (0 : ℝ) 1, okamotoFun a (1 / 9) = a ^ 2 := by
    intro a ha
    have h1 := okamotoFun_functional_eq ha.1 ha.2
      (⟨by norm_num, by norm_num⟩ : (1 / 9 : ℝ) ∈ Icc 0 1)
    split_ifs at h1 with h1a h1b
    · have h2 := okamotoFun_functional_eq ha.1 ha.2
        (⟨by norm_num, by norm_num⟩ : 3 * (1 / 9 : ℝ) ∈ Icc 0 1)
      split_ifs at h2 with h2a h2b
      · have h3 : 3 * (3 * (1 / 9 : ℝ)) = 1 := by norm_num
        rw [h1, h2, h3, okamotoFun_one ha.1 ha.2]
        ring
      · linarith
      · linarith
    · linarith
    · linarith
  have hd : HasDerivAt (fun a : ℝ ↦ okamotoFun a (1 / 9)) (2 / 3) (1 / 3) := by
    have hp : HasDerivAt (fun a : ℝ ↦ a ^ 2) (2 * (1 / 3 : ℝ) ^ 1) (1 / 3) := by
      simpa using hasDerivAt_pow 2 (1 / 3 : ℝ)
    have hev : (fun a : ℝ ↦ okamotoFun a (1 / 9)) =ᶠ[𝓝 (1 / 3 : ℝ)] fun a : ℝ ↦ a ^ 2 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
        with a ha
      exact hF_19 a ha
    convert hp.congr_of_eventuallyEq hev using 1
    norm_num
  have hd1 : ternaryDigit (1 / 9) 1 = 0 :=
    (ternaryDigit_three_mul (by norm_num) (by norm_num : (1 / 9 : ℝ) < 1 / 3) 0).1
  have hd2 : ternaryDigit (1 / 9) 2 = 1 := by
    have h1 := (ternaryDigit_three_mul (by norm_num) (by norm_num : (1 / 9 : ℝ) < 1 / 3) 0).2
    have h2 := (ternaryDigit_three_mul_sub_one (by norm_num : (1 / 3 : ℝ) ≤ 3 * (1 / 9))
      (by norm_num : 3 * (1 / 9 : ℝ) < 2 / 3) 0).1
    linarith
  have hcnt : ternaryOneCount 1 1 (1 / 9) = 0 := by
    rw [ternaryOneCount, ternaryDigitCount_def]
    norm_num [hd1]
  refine ⟨hd, ?_⟩
  rw [hd1, hd2, hcnt]
  norm_num

end KobayashiRepresentation

end Papers.arxiv_2110_11555
