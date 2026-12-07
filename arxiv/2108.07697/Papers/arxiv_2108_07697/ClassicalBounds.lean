module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keneth Adrian Precillas Dagal, Jose Arnaldo
   Bebita Dris, "On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number --
   Part II", arXiv:2108.07697 (v2), https://arxiv.org/abs/2108.07697. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_07697.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Abundancy Bounds $L(q) < I(q^k) + I(n^2) \le U(q)$ and Equality Conditions

Classical lower and upper bound functions $L(q)$ and $U(q)$, individual bounds on $I(q^k)$ and
$I(n^2)$, the sum bounds $L(q) < I(q^k) + I(n^2) \le U(q)$ and $\frac{57}{20} < I(q^k) + I(n^2)
< 3$, and the characterization of equality via $k = 1$ and the Descartes--Frenicle--Sorli
conjecture.

## Main declarations

- Classical bound functions: `lowerBoundL`, `upperBoundU`, `lowerBoundL_eq_rat`,
  `lowerBoundL_eq_three_sub`, `upperBoundU_eq_rat`, `upperBoundU_eq_three_sub`,
  `lowerBoundL_five`, `upperBoundU_five`, `prime_div_pred_lt_two_mul_pred_div`.
- Component bounds: `IsOddPerfectDecomp.cast_abundancyIndex_primePow`,
  `IsOddPerfectDecomp.abundancyIndex_primePow_bounds`,
  `IsOddPerfectDecomp.cast_abundancyIndex_primePow_eq_iff`,
  `IsOddPerfectDecomp.abundancyIndex_sq_bounds`,
  `IsOddPerfectDecomp.abundancyIndex_sub_prime_div_pred_mul_lt_zero`,
  `IsOddPerfectDecomp.abundancyIndex_sub_succ_div_prime_mul_nonneg`.
- Classical sum bounds and equality: `IsOddPerfectDecomp.abundancySum_bounds`,
  `IsOddPerfectDecomp.abundancySum_numerical_bounds`,
  `IsOddPerfectDecomp.abundancySum_eq_upperBoundU_iff`,
  `descartesFrenicleSorliConjecture_iff_abundancySum_eq_upperBoundU`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Section 1 (Introduction,
  lines 64--83): numerical bounds $57/20 < I(q^k) + I(n^2) < 3$, component inequalities,
  product inequalities, $L(q) < I(q^k) + I(n^2) \le U(q)$, and equivalence of equality with the
  Descartes--Frenicle--Sorli conjecture.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07697

section ClassicalBoundFunctions

/-- Classical lower-bound function $L(q) = \frac{2(q-1)}{q} + \frac{q}{q-1}$ for
$I(q^k) + I(n^2)$. -/
noncomputable def lowerBoundL (q : ℝ) : ℝ :=
  2 * (q - 1) / q + q / (q - 1)

/-- Definitional unfolding of `lowerBoundL`. -/
theorem lowerBoundL_def (q : ℝ) :
    lowerBoundL q = 2 * (q - 1) / q + q / (q - 1) := by
  rw [lowerBoundL]

/-- Classical upper-bound function $U(q) = \frac{2q}{q+1} + \frac{q+1}{q}$ for
$I(q^k) + I(n^2)$. -/
noncomputable def upperBoundU (q : ℝ) : ℝ :=
  2 * q / (q + 1) + (q + 1) / q

/-- Definitional unfolding of `upperBoundU`. -/
theorem upperBoundU_def (q : ℝ) :
    upperBoundU q = 2 * q / (q + 1) + (q + 1) / q := by
  rw [upperBoundU]

/-- Rational-function form $L(q) = \frac{3q^2 - 4q + 2}{q(q - 1)}$ for $q \notin \{0, 1\}$. -/
theorem lowerBoundL_eq_rat {q : ℝ} (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    lowerBoundL q = (3 * q ^ 2 - 4 * q + 2) / (q * (q - 1)) := by
  rw [lowerBoundL]
  field_simp [hq0, hq1]
  ring

/-- Excess form $L(q) = 3 - \frac{q - 2}{q(q - 1)}$ for $q \notin \{0, 1\}$. -/
theorem lowerBoundL_eq_three_sub {q : ℝ} (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    lowerBoundL q = 3 - (q - 2) / (q * (q - 1)) := by
  rw [lowerBoundL_eq_rat hq0 hq1]
  field_simp [hq0, hq1]
  ring

/-- Rational-function form $U(q) = \frac{3q^2 + 2q + 1}{q(q + 1)}$ for $q \notin \{0, -1\}$. -/
theorem upperBoundU_eq_rat {q : ℝ} (hq0 : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    upperBoundU q = (3 * q ^ 2 + 2 * q + 1) / (q * (q + 1)) := by
  rw [upperBoundU]
  field_simp [hq0, hq1]
  ring

/-- Excess form $U(q) = 3 - \frac{q - 1}{q(q + 1)}$ for $q \notin \{0, -1\}$. -/
theorem upperBoundU_eq_three_sub {q : ℝ} (hq0 : q ≠ 0) (hq1 : q + 1 ≠ 0) :
    upperBoundU q = 3 - (q - 1) / (q * (q + 1)) := by
  rw [upperBoundU_eq_rat hq0 hq1]
  field_simp [hq0, hq1]
  ring

/-- Evaluation $L(5) = 57 / 20$. -/
theorem lowerBoundL_five : lowerBoundL 5 = 57 / 20 := by
  rw [lowerBoundL]
  norm_num

/-- Evaluation $U(5) = 43 / 15$. -/
theorem upperBoundU_five : upperBoundU 5 = 43 / 15 := by
  rw [upperBoundU]
  norm_num

/-- Separation $\frac{q}{q - 1} < \frac{2(q - 1)}{q}$ for $q \ge 5$. -/
theorem prime_div_pred_lt_two_mul_pred_div {q : ℝ} (hq : 5 ≤ q) :
    q / (q - 1) < 2 * (q - 1) / q := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end ClassicalBoundFunctions

namespace IsOddPerfectDecomp

variable {m q k n : ℕ}

/-- Closed form $(I(q^k) : \mathbb{R}) = \frac{q^{k+1} - 1}{q^k (q - 1)}$. -/
theorem cast_abundancyIndex_primePow (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) =
      ((q : ℝ) ^ (k + 1) - 1) / ((q : ℝ) ^ k * ((q : ℝ) - 1)) := by
  exact_mod_cast h.2.2.1.abundancyIndex_pow_eq_sub_div k

/-- Bounds $\frac{q + 1}{q} \le (I(q^k) : \mathbb{R}) < \frac{q}{q - 1}$ for $m = q^k n^2$. -/
theorem abundancyIndex_primePow_bounds (h : IsOddPerfectDecomp m q k n) :
    ((q : ℝ) + 1) / (q : ℝ) ≤ ((q ^ k).abundancyIndex : ℝ) ∧
    ((q ^ k).abundancyIndex : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  rw [h.cast_abundancyIndex_primePow]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (mul_pos hqk_pos (by linarith))]
    have hpow : (q : ℝ) ≤ (q : ℝ) ^ k := le_self_pow₀ (by linarith) (by have := h.one_le_k; omega)
    have hsucc : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
    nlinarith
  · rw [div_lt_div_iff₀ (mul_pos hqk_pos (by linarith)) (by linarith)]
    have hsucc : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
    nlinarith

/-- Equality $(I(q^k) : \mathbb{R}) = \frac{q + 1}{q}$ holds if and only if $k = 1$. -/
theorem cast_abundancyIndex_primePow_eq_iff (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) = ((q : ℝ) + 1) / (q : ℝ) ↔ k = 1 := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by linarith) k
  rw [h.cast_abundancyIndex_primePow, div_eq_div_iff (mul_pos hqk_pos (by linarith)).ne'
    (by linarith)]
  have hsucc : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
  refine ⟨fun heq ↦ ?_, fun hk ↦ by subst hk; ring⟩
  have hqk_eq : (q : ℝ) ^ k = (q : ℝ) := by nlinarith
  by_contra hne1
  have hk_ge2 : 2 ≤ k := by have := h.one_le_k; omega
  have hpow_gt : (q : ℝ) < (q : ℝ) ^ k :=
    lt_self_pow₀ (by linarith) (by omega)
  linarith

/-- Bounds $\frac{2(q - 1)}{q} < (I(n^2) : \mathbb{R}) \le \frac{2q}{q + 1}$ for $m = q^k n^2$. -/
theorem abundancyIndex_sq_bounds (h : IsOddPerfectDecomp m q k n) :
    2 * ((q : ℝ) - 1) / (q : ℝ) < ((n ^ 2).abundancyIndex : ℝ) ∧
    ((n ^ 2).abundancyIndex : ℝ) ≤ 2 * (q : ℝ) / ((q : ℝ) + 1) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hprod := h.cast_abundancyIndex_mul_eq_two
  have ⟨hlow, hhigh⟩ := h.abundancyIndex_primePow_bounds
  have hI_qk_pos : 0 < ((q ^ k).abundancyIndex : ℝ) :=
    lt_of_lt_of_le (by positivity) hlow
  have hI_n2_eq : ((n ^ 2).abundancyIndex : ℝ) = 2 / ((q ^ k).abundancyIndex : ℝ) := by
    rw [eq_div_iff hI_qk_pos.ne', mul_comm, hprod]
  rw [hI_n2_eq]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) hI_qk_pos]
    have h1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < (q : ℝ) - 1)).mp hhigh
    nlinarith
  · rw [div_le_div_iff₀ hI_qk_pos (by linarith)]
    have h1 := (div_le_iff₀ (by linarith : (0 : ℝ) < (q : ℝ))).mp hlow
    nlinarith

/-- Product inequality $(I(q^k) - \frac{q}{q - 1})(I(n^2) - \frac{q}{q - 1}) < 0$. -/
theorem abundancyIndex_sub_prime_div_pred_mul_lt_zero (h : IsOddPerfectDecomp m q k n) :
    (((q ^ k).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1)) *
      (((n ^ 2).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1)) < 0 := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have h1 : ((q ^ k).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1) < 0 := by
    linarith [h.abundancyIndex_primePow_bounds.2]
  have h2 : 0 < ((n ^ 2).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1) := by
    linarith [prime_div_pred_lt_two_mul_pred_div hq_ge5, h.abundancyIndex_sq_bounds.1]
  exact mul_neg_of_neg_of_pos h1 h2

/-- Product inequality $(I(q^k) - \frac{q + 1}{q})(I(n^2) - \frac{q + 1}{q}) \ge 0$. -/
theorem abundancyIndex_sub_succ_div_prime_mul_nonneg (h : IsOddPerfectDecomp m q k n) :
    0 ≤ (((q ^ k).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) *
      (((n ^ 2).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have h1 : 0 ≤ ((q ^ k).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ) := by
    linarith [h.abundancyIndex_primePow_bounds.1]
  have h2 : 0 ≤ ((n ^ 2).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ) := by
    have hsep : ((q : ℝ) + 1) / (q : ℝ) < 2 * ((q : ℝ) - 1) / (q : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith [h.abundancyIndex_sq_bounds.1]
  exact mul_nonneg h1 h2

/-- Classical bounds $L(q) < (I(q^k) : \mathbb{R}) + (I(n^2) : \mathbb{R}) \le U(q)$
for any odd perfect number $m = q^k n^2$. -/
theorem abundancySum_bounds (h : IsOddPerfectDecomp m q k n) :
    lowerBoundL (q : ℝ) < ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ≤ upperBoundU (q : ℝ) := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hprod := h.cast_abundancyIndex_mul_eq_two
  refine ⟨?_, ?_⟩
  · have hneg := h.abundancyIndex_sub_prime_div_pred_mul_lt_zero
    rw [lowerBoundL]
    have hq1_pos : (0 : ℝ) < (q : ℝ) / ((q : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have hexp : (((q ^ k).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1)) *
        (((n ^ 2).abundancyIndex : ℝ) - (q : ℝ) / ((q : ℝ) - 1)) =
        2 - ((q : ℝ) / ((q : ℝ) - 1)) *
          (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) +
          ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 := by
      linear_combination hprod
    rw [hexp] at hneg
    have hmul : (2 * ((q : ℝ) - 1) / (q : ℝ) + (q : ℝ) / ((q : ℝ) - 1)) *
        ((q : ℝ) / ((q : ℝ) - 1)) <
        (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) *
          ((q : ℝ) / ((q : ℝ) - 1)) := by
      have hid : (2 * ((q : ℝ) - 1) / (q : ℝ) + (q : ℝ) / ((q : ℝ) - 1)) *
          ((q : ℝ) / ((q : ℝ) - 1)) = 2 + ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 := by
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
      linarith
    exact lt_of_mul_lt_mul_right hmul hq1_pos.le
  · have hnonneg := h.abundancyIndex_sub_succ_div_prime_mul_nonneg
    rw [upperBoundU]
    have hq_pos : (0 : ℝ) < ((q : ℝ) + 1) / (q : ℝ) := by positivity
    have hexp : (((q ^ k).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) *
        (((n ^ 2).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) =
        2 - (((q : ℝ) + 1) / (q : ℝ)) *
          (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) +
          (((q : ℝ) + 1) / (q : ℝ)) ^ 2 := by
      linear_combination hprod
    rw [hexp] at hnonneg
    have hmul : (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) *
        (((q : ℝ) + 1) / (q : ℝ)) ≤
        (2 * (q : ℝ) / ((q : ℝ) + 1) + ((q : ℝ) + 1) / (q : ℝ)) *
          (((q : ℝ) + 1) / (q : ℝ)) := by
      have hid : (2 * (q : ℝ) / ((q : ℝ) + 1) + ((q : ℝ) + 1) / (q : ℝ)) *
          (((q : ℝ) + 1) / (q : ℝ)) = 2 + (((q : ℝ) + 1) / (q : ℝ)) ^ 2 := by
        field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith]
      linarith
    exact le_of_mul_le_mul_right hmul hq_pos

/-- Numerical bounds $\frac{57}{20} < (I(q^k) : \mathbb{R}) + (I(n^2) : \mathbb{R}) < 3$
(Dris 2012). -/
theorem abundancySum_numerical_bounds (h : IsOddPerfectDecomp m q k n) :
    (57 : ℝ) / 20 < ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) ∧
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) < 3 := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  obtain ⟨hlow, hhigh⟩ := h.abundancySum_bounds
  refine ⟨?_, ?_⟩
  · have hL : (57 : ℝ) / 20 ≤ lowerBoundL (q : ℝ) := by
      rw [lowerBoundL_eq_three_sub (by linarith) (by linarith)]
      have hdiv : ((q : ℝ) - 2) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 3 / 20 := by
        rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1))]
        nlinarith
      linarith
    linarith
  · have hU : upperBoundU (q : ℝ) < 3 := by
      rw [upperBoundU_eq_three_sub (by linarith) (by linarith), sub_lt_self_iff]
      exact div_pos (by linarith) (by nlinarith)
    linarith

/-- For an odd perfect number $m = q^k n^2$, equality
$(I(q^k) : \mathbb{R}) + (I(n^2) : \mathbb{R}) = U(q)$ holds if and only if $k = 1$. -/
theorem abundancySum_eq_upperBoundU_iff (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) = upperBoundU (q : ℝ) ↔
      k = 1 := by
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hprod := h.cast_abundancyIndex_mul_eq_two
  have hq_pos : (0 : ℝ) < ((q : ℝ) + 1) / (q : ℝ) := by positivity
  refine ⟨fun heq ↦ ?_, fun hk ↦ ?_⟩
  · have hexp : (((q ^ k).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) *
        (((n ^ 2).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) = 0 := by
      have h1 : (((q ^ k).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) *
          (((n ^ 2).abundancyIndex : ℝ) - ((q : ℝ) + 1) / (q : ℝ)) =
          2 - (((q : ℝ) + 1) / (q : ℝ)) *
            (((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ)) +
            (((q : ℝ) + 1) / (q : ℝ)) ^ 2 := by
        linear_combination hprod
      rw [h1, heq, upperBoundU]
      field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith]
      ring
    rcases mul_eq_zero.mp hexp with hleft | hright
    · exact h.cast_abundancyIndex_primePow_eq_iff.mp (sub_eq_zero.mp hleft)
    · exfalso
      have hIn2 : ((n ^ 2).abundancyIndex : ℝ) = ((q : ℝ) + 1) / (q : ℝ) :=
        sub_eq_zero.mp hright
      have hsep : ((q : ℝ) + 1) / (q : ℝ) < 2 * ((q : ℝ) - 1) / (q : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      linarith [h.abundancyIndex_sq_bounds.1]
  · have hIqk : ((q ^ k).abundancyIndex : ℝ) = ((q : ℝ) + 1) / (q : ℝ) :=
      h.cast_abundancyIndex_primePow_eq_iff.mpr hk
    have hIn2 : ((n ^ 2).abundancyIndex : ℝ) = 2 * (q : ℝ) / ((q : ℝ) + 1) := by
      have : (((q : ℝ) + 1) / (q : ℝ)) * ((n ^ 2).abundancyIndex : ℝ) = 2 := by
        rwa [← hIqk]
      field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by linarith] at this ⊢
      linarith
    rw [hIqk, hIn2, upperBoundU, add_comm]

end IsOddPerfectDecomp

/-- Global equivalence: the Descartes--Frenicle--Sorli conjecture holds if and only if
$(I(q^k) : \mathbb{R}) + (I(n^2) : \mathbb{R}) = U(q)$ for every odd perfect decomposition
$m = q^k n^2$. -/
theorem descartesFrenicleSorliConjecture_iff_abundancySum_eq_upperBoundU :
    DescartesFrenicleSorliConjecture ↔
      ∀ m q k n : ℕ, IsOddPerfectDecomp m q k n →
        ((q ^ k).abundancyIndex : ℝ) + ((n ^ 2).abundancyIndex : ℝ) = upperBoundU (q : ℝ) := by
  refine ⟨fun hC m q k n h ↦ (h.abundancySum_eq_upperBoundU_iff).mpr (hC m q k n h),
    fun hU m q k n h ↦ (h.abundancySum_eq_upperBoundU_iff).mp (hU m q k n h)⟩

end Papers.arxiv_2108_07697

end
