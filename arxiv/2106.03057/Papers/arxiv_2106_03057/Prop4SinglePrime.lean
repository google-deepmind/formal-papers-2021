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

public import Papers.arxiv_2106_03057.Prop4LogSums

/-!
# Single-Prime Off-Diagonal Series and Smooth-Box Factorization for Proposition 3.4

This module formalizes single-prime off-diagonal factorial series (`primeOffDiagSum`,
`primePairConst`), smooth prime-exponent boxes (`boxFinset`), and block-level tail bounds
(`sum_smooth_box_tail_bound`) used in `Prop4OffDiag.lean` for Proposition 3.4
in Peng Gao's paper *Sharp lower bounds for moments of $\zeta'(\rho)$* (`arXiv:2106.03057v1`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction

/-- Single-prime truncated off-diagonal sum
`∑_{0 ≤ e ≤ K} ((k-1)^{e+a}/(e+a)!) (k^{e+b}/(e+b)!) / p^e`. -/
noncomputable def primeOffDiagSum (K : ℕ) (k : ℝ) (p a b : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (K + 1),
    ((k - 1) ^ (e + a) / ((e + a).factorial : ℝ)) * (k ^ (e + b) / ((e + b).factorial : ℝ)) /
      (p : ℝ) ^ e

/-- Definitional unfolding of `primeOffDiagSum`. -/
theorem primeOffDiagSum_def (K : ℕ) (k : ℝ) (p a b : ℕ) :
    primeOffDiagSum K k p a b = ∑ e ∈ Finset.range (K + 1),
      ((k - 1) ^ (e + a) / ((e + a).factorial : ℝ)) * (k ^ (e + b) / ((e + b).factorial : ℝ)) /
        (p : ℝ) ^ e := by rfl

/-- Single-prime `(a, b) = (0, 0)` off-diagonal estimate (for `1 ≤ K`). -/
theorem abs_primeOffDiagSum_zero_zero_le (K : ℕ) (hK : 1 ≤ K) {k : ℝ} (_hk : 0 < k) {p : ℕ}
    (hp : 2 ≤ p) :
    |primeOffDiagSum K k p 0 0| ≤
      1 + k * (k - 1) / (p : ℝ) +
        (k * (k - 1)) ^ 2 * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hquad : -((1 : ℝ) / 4) ≤ k * (k - 1) := by nlinarith [sq_nonneg (k - 1 / 2)]
  have hlin_nn : 0 ≤ 1 + k * (k - 1) / (p : ℝ) := by
    have : -(1 / 8 : ℝ) ≤ k * (k - 1) / (p : ℝ) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < p)]; nlinarith
    linarith
  have htail_bd : ∀ K' : ℕ, ∑ e ∈ Finset.range K',
      (|k * (k - 1)| / (p : ℝ)) ^ (e + 2) / (((e + 2).factorial : ℝ) ^ 2) ≤
      (k * (k - 1)) ^ 2 * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2 := fun K' ↦ by
    have hterm : ∀ e ∈ Finset.range K',
        (|k * (k - 1)| / (p : ℝ)) ^ (e + 2) / (((e + 2).factorial : ℝ) ^ 2) ≤
          ((k * (k - 1)) ^ 2 / (p : ℝ) ^ 2) *
            ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) := fun e _ ↦ by
      have hfac2 : (e.factorial : ℝ) ≤ ((e + 2).factorial : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast (Nat.factorial_le (by omega : e ≤ e + 2)).trans (Nat.le_mul_self _)
      have hpe : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ zero_le_two hp2 e
      rw [div_pow, pow_add, pow_add, sq_abs]
      calc |k * (k - 1)| ^ e * (k * (k - 1)) ^ 2 / ((p : ℝ) ^ e * (p : ℝ) ^ 2) /
              ((e + 2).factorial : ℝ) ^ 2
          ≤ |k * (k - 1)| ^ e * (k * (k - 1)) ^ 2 / ((2 : ℝ) ^ e * (p : ℝ) ^ 2) /
              (e.factorial : ℝ) := by gcongr
        _ = ((k * (k - 1)) ^ 2 / (p : ℝ) ^ 2) *
              ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) := by rw [div_pow]; ring
    calc ∑ e ∈ Finset.range K',
          (|k * (k - 1)| / (p : ℝ)) ^ (e + 2) / (((e + 2).factorial : ℝ) ^ 2)
        ≤ ((k * (k - 1)) ^ 2 / (p : ℝ) ^ 2) *
            ∑ e ∈ Finset.range K', (|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ) :=
          (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ((k * (k - 1)) ^ 2 / (p : ℝ) ^ 2) * Real.exp (|k * (k - 1)| / 2) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) K') (by positivity)
      _ = (k * (k - 1)) ^ 2 * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2 := by ring
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hsplit : primeOffDiagSum (K + 1) k p 0 0 =
      (1 + k * (k - 1) / (p : ℝ)) +
      ∑ x ∈ Finset.range K, (k * (k - 1)) ^ (x + 2) /
        ((((x + 2).factorial : ℝ) ^ 2) * (p : ℝ) ^ (x + 2)) := by
    rw [primeOffDiagSum, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, add_zero, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, mul_one]
    have hterm_eq : ∀ x : ℕ,
        ((k - 1) ^ (x + 1 + 1) / ((x + 1 + 1).factorial : ℝ)) *
          (k ^ (x + 1 + 1) / ((x + 1 + 1).factorial : ℝ)) / (p : ℝ) ^ (x + 1 + 1) =
        (k * (k - 1)) ^ (x + 2) / ((((x + 2).factorial : ℝ) ^ 2) * (p : ℝ) ^ (x + 2)) :=
      fun x ↦ by rw [show x + 1 + 1 = x + 2 by ring, mul_pow]; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm_eq x]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg hlin_nn).le
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ ?_).trans
      (htail_bd K))))
  have hden : |(((x + 2).factorial : ℝ) ^ 2 * (p : ℝ) ^ (x + 2))| =
      ((x + 2).factorial : ℝ) ^ 2 * (p : ℝ) ^ (x + 2) := abs_of_pos (by positivity)
  rw [abs_div, abs_pow, hden, div_pow, div_div, mul_comm ((p : ℝ) ^ (x + 2)) _]

private lemma abs_primeOffDiagSum_zero_succ_le (K : ℕ) {k : ℝ} (hk : 0 < k) {p : ℕ}
    (hp : 2 ≤ p) (b : ℕ) :
    |primeOffDiagSum K k p 0 b| / (p : ℝ) ^ b ≤
      (k / (p : ℝ)) ^ b / (b.factorial : ℝ) *
        (1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hterm : ∀ e ∈ Finset.range (K + 1),
      |((k - 1) ^ e / (e.factorial : ℝ)) * (k ^ (e + b) / ((e + b).factorial : ℝ)) /
        (p : ℝ) ^ e| / (p : ℝ) ^ b ≤
      ((k / (p : ℝ)) ^ b / (b.factorial : ℝ)) *
        (|k * (k - 1)| ^ e / (e.factorial : ℝ) / (p : ℝ) ^ e) := fun e _ ↦ by
    have hfac : (b.factorial : ℝ) ≤ ((e + b).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have ha1 : |(e.factorial : ℝ)| = e.factorial :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos e))
    have ha2 : |((e + b).factorial : ℝ)| = (e + b).factorial :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (e + b)))
    have ha3 : |((p : ℝ) ^ e)| = (p : ℝ) ^ e := abs_of_pos (by positivity)
    rw [abs_div, abs_mul, abs_div, abs_div, abs_pow, abs_pow, ha1, ha2, ha3,
      abs_of_pos hk, pow_add k e b]
    calc (|k - 1| ^ e / (e.factorial : ℝ)) * (k ^ e * k ^ b / ((e + b).factorial : ℝ)) /
          (p : ℝ) ^ e / (p : ℝ) ^ b
        ≤ (|k - 1| ^ e / (e.factorial : ℝ)) * (k ^ e * k ^ b / (b.factorial : ℝ)) /
            (p : ℝ) ^ e / (p : ℝ) ^ b := by
          gcongr
      _ = (k ^ b / (p : ℝ) ^ b / (b.factorial : ℝ)) *
            ((k ^ e * |k - 1| ^ e) / (e.factorial : ℝ) / (p : ℝ) ^ e) := by ring
      _ = ((k / (p : ℝ)) ^ b / (b.factorial : ℝ)) *
            (|k * (k - 1)| ^ e / (e.factorial : ℝ) / (p : ℝ) ^ e) := by
          rw [div_pow, abs_mul, abs_of_pos hk, mul_pow]
  have hsum_e : ∑ e ∈ Finset.range (K + 1), |k * (k - 1)| ^ e / (e.factorial : ℝ) / (p : ℝ) ^ e ≤
      1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) := by
    rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [add_comm (1 : ℝ)]; refine add_le_add_left ?_ 1
    have hsub : ∀ e ∈ Finset.range K,
        |k * (k - 1)| ^ (e + 1) / ((e + 1).factorial : ℝ) / (p : ℝ) ^ (e + 1) ≤
          (|k * (k - 1)| / (p : ℝ)) * ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) :=
      fun e _ ↦ by
        have hfac1 : (e.factorial : ℝ) ≤ ((e + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        have hpe : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ zero_le_two hp2 e
        rw [pow_succ', pow_succ']
        calc |k * (k - 1)| * |k * (k - 1)| ^ e / ((e + 1).factorial : ℝ) / ((p : ℝ) * (p : ℝ) ^ e)
            ≤ |k * (k - 1)| * |k * (k - 1)| ^ e / (e.factorial : ℝ) / ((p : ℝ) * (2 : ℝ) ^ e) := by
              gcongr
          _ = (|k * (k - 1)| / (p : ℝ)) * ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) := by
              rw [div_pow]; ring
    calc _ ≤ (|k * (k - 1)| / (p : ℝ)) *
            ∑ e ∈ Finset.range K, (|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ) :=
          (Finset.sum_le_sum hsub).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (|k * (k - 1)| / (p : ℝ)) * Real.exp (|k * (k - 1)| / 2) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) K) (by positivity)
      _ = |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) := by ring
  calc |primeOffDiagSum K k p 0 b| / (p : ℝ) ^ b
      ≤ (∑ e ∈ Finset.range (K + 1), |((k - 1) ^ e / (e.factorial : ℝ)) *
            (k ^ (e + b) / ((e + b).factorial : ℝ)) / (p : ℝ) ^ e|) / (p : ℝ) ^ b :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ e ∈ Finset.range (K + 1), |((k - 1) ^ e / (e.factorial : ℝ)) *
          (k ^ (e + b) / ((e + b).factorial : ℝ)) / (p : ℝ) ^ e| / (p : ℝ) ^ b :=
        Finset.sum_div _ _ _
    _ ≤ ((k / (p : ℝ)) ^ b / (b.factorial : ℝ)) *
          ∑ e ∈ Finset.range (K + 1), |k * (k - 1)| ^ e / (e.factorial : ℝ) / (p : ℝ) ^ e :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_e (by positivity)

/-- Single-prime second-order off-diagonal constant `primePairConst k` depending only on `k`. -/
noncomputable def primePairConst (k : ℝ) : ℝ :=
  ((k * (k - 1)) ^ 2 + k * |k * (k - 1)|) * Real.exp (|k * (k - 1)| / 2) +
    k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|)

/-- Definitional unfolding of `primePairConst`. -/
theorem primePairConst_def (k : ℝ) :
    primePairConst k =
      ((k * (k - 1)) ^ 2 + k * |k * (k - 1)|) * Real.exp (|k * (k - 1)| / 2) +
        k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|) := by rfl

/-- Nonnegativity of `primePairConst k`. -/
theorem primePairConst_nonneg (k : ℝ) : 0 ≤ primePairConst k := by
  dsimp only [primePairConst]
  have h1 : 0 ≤ (k * (k - 1)) ^ 2 + k * |k * (k - 1)| := by
    by_cases hk : 0 ≤ k
    · positivity
    · have hk0 : k < 0 := lt_of_not_ge hk
      have hk_neg : 0 ≤ -k := by linarith
      have h1k : 0 ≤ 1 - k := by linarith
      rw [abs_of_pos (mul_pos_of_neg_of_neg hk0 (by linarith))]
      have heq : (k * (k - 1)) ^ 2 + k * (k * (k - 1)) = (-k) ^ 2 * ((-k) * (1 - k)) := by ring
      rw [heq]; positivity
  exact add_nonneg (mul_nonneg h1 (Real.exp_pos _).le) (by positivity)

/-- Total single-prime sum `∑_{0 ≤ b ≤ K} |primeOffDiagSum K k p 0 b| / p^b`. -/
theorem sum_abs_primeOffDiagSum_zero_le (K : ℕ) {k : ℝ} (hk : 0 < k) {p : ℕ}
    (hp : 2 ≤ p) :
    ∑ b ∈ Finset.range (K + 1), |primeOffDiagSum K k p 0 b| / (p : ℝ) ^ b ≤
      (1 + k ^ 2 / (p : ℝ)) * (1 + primePairConst k / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have h1kp : 1 ≤ 1 + k ^ 2 / (p : ℝ) := le_add_of_nonneg_right (by positivity)
  rcases K with _ | K
  · simp only [primeOffDiagSum, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, abs_one]
    calc (1 : ℝ) ≤ 1 + k ^ 2 / (p : ℝ) := h1kp
      _ ≤ (1 + k ^ 2 / (p : ℝ)) * (1 + primePairConst k / (p : ℝ) ^ 2) :=
          le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (div_nonneg (primePairConst_nonneg k) (by positivity)))
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hb0 := abs_primeOffDiagSum_zero_zero_le (K + 1) (Nat.succ_pos K) hk hp
    have hb1 : |primeOffDiagSum (K + 1) k p 0 1| / (p : ℝ) ^ 1 ≤
        k / (p : ℝ) + k * |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2 := by
      have h1 := abs_primeOffDiagSum_zero_succ_le (K + 1) hk hp 1
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        h1.trans_eq (by ring)
    have htail : ∑ b ∈ Finset.range K, |primeOffDiagSum (K + 1) k p 0 (b + 2)| / (p : ℝ) ^ (b + 2) ≤
        k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|) / (p : ℝ) ^ 2 := by
      have hterm : ∀ b ∈ Finset.range K,
          |primeOffDiagSum (K + 1) k p 0 (b + 2)| / (p : ℝ) ^ (b + 2) ≤
            (k ^ 2 / (p : ℝ) ^ 2 * (1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / 2)) *
              ((k / 2) ^ b / (b.factorial : ℝ)) := fun b _ ↦ by
        have hfb : (b.factorial : ℝ) ≤ ((b + 2).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        have hpe : (2 : ℝ) ^ b ≤ (p : ℝ) ^ b := pow_le_pow_left₀ zero_le_two hp2 b
        have hdiv_p : 1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ≤
            1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / 2 := by gcongr
        have hkb : (k / (p : ℝ)) ^ (b + 2) / ((b + 2).factorial : ℝ) ≤
            (k ^ 2 / (p : ℝ) ^ 2) * ((k / 2) ^ b / (b.factorial : ℝ)) := by
          rw [pow_add, div_pow, div_pow]
          calc k ^ b / (p : ℝ) ^ b * (k ^ 2 / (p : ℝ) ^ 2) / ((b + 2).factorial : ℝ)
              ≤ k ^ b / (2 : ℝ) ^ b * (k ^ 2 / (p : ℝ) ^ 2) / (b.factorial : ℝ) := by
                gcongr
            _ = (k ^ 2 / (p : ℝ) ^ 2) * ((k / 2) ^ b / (b.factorial : ℝ)) := by
                rw [div_pow]; ring
        exact (abs_primeOffDiagSum_zero_succ_le (K + 1) hk hp (b + 2)).trans
          ((mul_le_mul hkb hdiv_p (by positivity) (by positivity)).trans_eq (by ring))
      have hlin : 1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / 2 ≤
          Real.exp (|k * (k - 1)|) := by
        set u : ℝ := |k * (k - 1)| / 2
        have h1 : 1 ≤ Real.exp u := Real.one_le_exp (by positivity)
        have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h3 : 1 + u * Real.exp u ≤ (1 + u) * Real.exp u := by nlinarith
        calc 1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / 2
            = 1 + u * Real.exp u := by dsimp only [u]; ring
          _ ≤ (1 + u) * Real.exp u := h3
          _ ≤ Real.exp u * Real.exp u := mul_le_mul_of_nonneg_right h2 (Real.exp_pos u).le
          _ = Real.exp (|k * (k - 1)|) := by
              rw [← Real.exp_add]; dsimp only [u]; congr 1; ring
      calc ∑ b ∈ Finset.range K, |primeOffDiagSum (K + 1) k p 0 (b + 2)| / (p : ℝ) ^ (b + 2)
          ≤ (k ^ 2 / (p : ℝ) ^ 2 * (1 + |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / 2)) *
              ∑ b ∈ Finset.range K, (k / 2) ^ b / (b.factorial : ℝ) :=
            (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (k ^ 2 / (p : ℝ) ^ 2 * Real.exp (|k * (k - 1)|)) * Real.exp (k / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity))
              (Real.sum_le_exp_of_nonneg (by positivity) K) (by positivity) (by positivity)
        _ = k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|) / (p : ℝ) ^ 2 := by
            rw [Real.exp_add]; ring
    have hsum_le : (∑ b ∈ Finset.range K,
            |primeOffDiagSum (K + 1) k p 0 (b + 1 + 1)| / (p : ℝ) ^ (b + 1 + 1) +
            |primeOffDiagSum (K + 1) k p 0 (0 + 1)| / (p : ℝ) ^ (0 + 1)) +
          |primeOffDiagSum (K + 1) k p 0 0| / (p : ℝ) ^ 0 ≤
        (1 + k ^ 2 / (p : ℝ)) + primePairConst k / (p : ℝ) ^ 2 := by
      simp only [zero_add, pow_zero, div_one]
      have htail' : ∑ b ∈ Finset.range K,
          |primeOffDiagSum (K + 1) k p 0 (b + 1 + 1)| / (p : ℝ) ^ (b + 1 + 1) ≤
          k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|) / (p : ℝ) ^ 2 := by
        simpa only [add_assoc] using htail
      have hrhs_split : (1 + k ^ 2 / (p : ℝ)) + primePairConst k / (p : ℝ) ^ 2 =
          (1 + k * (k - 1) / (p : ℝ) +
            (k * (k - 1)) ^ 2 * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2) +
          (k / (p : ℝ) + k * |k * (k - 1)| * Real.exp (|k * (k - 1)| / 2) / (p : ℝ) ^ 2) +
          (k ^ 2 * Real.exp (k / 2 + |k * (k - 1)|) / (p : ℝ) ^ 2) := by
        dsimp only [primePairConst]; ring
      linarith [hb0, hb1, htail', hrhs_split]
    have hprod_ge : (1 + k ^ 2 / (p : ℝ)) + primePairConst k / (p : ℝ) ^ 2 ≤
        (1 + k ^ 2 / (p : ℝ)) * (1 + primePairConst k / (p : ℝ) ^ 2) := by
      nlinarith [div_nonneg (primePairConst_nonneg k) (sq_nonneg (p : ℝ)), h1kp]
    exact hsum_le.trans hprod_ge

/-- Single-prime `(a, 0)` off-diagonal estimate. -/
theorem abs_primeOffDiagSum_succ_zero_le (K : ℕ) (k : ℝ) {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    |primeOffDiagSum K k p a 0| ≤
      (|k - 1| ^ a / (a.factorial : ℝ)) * Real.exp (|k * (k - 1)| / 2) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hterm : ∀ e ∈ Finset.range (K + 1),
      |((k - 1) ^ (e + a) / ((e + a).factorial : ℝ)) * (k ^ (e + 0) / ((e + 0).factorial : ℝ)) /
        (p : ℝ) ^ e| ≤
      (|k - 1| ^ a / (a.factorial : ℝ)) * ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) := by
    intro e _
    have hfac : (a.factorial : ℝ) ≤ ((e + a).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hpe : (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ zero_le_two hp2 e
    have ha1 : |((e + a).factorial : ℝ)| = (e + a).factorial :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (e + a)))
    have ha2 : |(e.factorial : ℝ)| = e.factorial :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos e))
    have ha3 : |((p : ℝ) ^ e)| = (p : ℝ) ^ e := abs_of_pos (by positivity)
    rw [add_zero, abs_div, abs_mul, abs_div, abs_div, abs_pow, abs_pow, ha1, ha2, ha3,
      pow_add |k - 1| e a]
    calc (|k - 1| ^ e * |k - 1| ^ a / ((e + a).factorial : ℝ)) *
            (|k| ^ e / (e.factorial : ℝ)) / (p : ℝ) ^ e
        ≤ (|k - 1| ^ e * |k - 1| ^ a / (a.factorial : ℝ)) *
            (|k| ^ e / (e.factorial : ℝ)) / (2 : ℝ) ^ e := by gcongr
      _ = (|k - 1| ^ a / (a.factorial : ℝ)) * ((|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ)) := by
          rw [div_pow, abs_mul, mul_pow]; ring
  calc |primeOffDiagSum K k p a 0|
      ≤ ∑ e ∈ Finset.range (K + 1), |((k - 1) ^ (e + a) / ((e + a).factorial : ℝ)) *
          (k ^ (e + 0) / ((e + 0).factorial : ℝ)) / (p : ℝ) ^ e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (|k - 1| ^ a / (a.factorial : ℝ)) *
          ∑ e ∈ Finset.range (K + 1), (|k * (k - 1)| / 2) ^ e / (e.factorial : ℝ) :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (K + 1))
        (by positivity)

/-- Finset of `P`-smooth positive integers with prime exponents capped at `K`. -/
noncomputable def boxFinset (P : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (P.pi fun _ ↦ Finset.range (K + 1)).image (fun e ↦ ∏ p ∈ P.attach, p.1 ^ e p.1 p.2)

private lemma factorization_prod_attach_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (e : ∀ p ∈ P, ℕ) (q : ℕ) :
    (∏ p ∈ P.attach, p.1 ^ e p.1 p.2).factorization q = if h : q ∈ P then e q h else 0 := by
  rw [Nat.factorization_prod_apply fun p _ ↦ pow_ne_zero _ (hP p.1 p.2).ne_zero,
    Finset.sum_congr rfl fun p _ ↦ by rw [(hP p.1 p.2).factorization_pow, Finsupp.single_apply]]
  split_ifs with hq
  · refine (Finset.sum_eq_single (⟨q, hq⟩ : {x // x ∈ P})
      (fun p _ hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hp)
      (fun h ↦ absurd (Finset.mem_attach P ⟨q, hq⟩) h)).trans ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · exact Finset.sum_eq_zero fun p _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ p.2) hq

/-- Membership characterization for `boxFinset P K`. -/
theorem mem_boxFinset_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {K : ℕ} {d : ℕ} :
    d ∈ boxFinset P K ↔
      d ≠ 0 ∧ (∀ p ∈ d.primeFactors, p ∈ P) ∧ ∀ p ∈ P, d.factorization p ≤ K := by
  constructor
  · intro hd; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    have he' := Finset.mem_pi.mp he
    have hd0 : (∏ p ∈ P.attach, p.1 ^ e p.1 p.2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (hP p.1 p.2).ne_zero
    refine ⟨hd0, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
    · have hnz := Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq)
      rw [factorization_prod_attach_eq hP e q] at hnz
      by_contra hnot; simp [hnot] at hnz
    · rw [factorization_prod_attach_eq hP e p]; split_ifs
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (he' p hp))
  · rintro ⟨hd0, hsupp, hK⟩
    refine Finset.mem_image.mpr ⟨fun p _ ↦ d.factorization p,
      Finset.mem_pi.mpr fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hK p hp)), ?_⟩
    rw [Finset.prod_attach P (fun p ↦ p ^ d.factorization p),
      ← Finset.prod_subset hsupp fun q _ hqn ↦ by
        simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0

/-- Factorization of sums over `boxFinset P K` into products over primes `p ∈ P`. -/
theorem sum_boxFinset_prod_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (K : ℕ)
    (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ boxFinset P K, ∏ p ∈ P, f p (d.factorization p)) =
      ∏ p ∈ P, ∑ e ∈ Finset.range (K + 1), f p e := by
  have hfac_e : ∀ (e : ∀ p ∈ P, ℕ) (p : ℕ) (hp : p ∈ P),
      (∏ q ∈ P.attach, q.1 ^ e q.1 q.2).factorization p = e p hp := fun e p hp ↦ by
    rw [factorization_prod_attach_eq hP e p]; split_ifs; rfl
  have hinj : Set.InjOn (fun e : ∀ p ∈ P, ℕ ↦ ∏ p ∈ P.attach, p.1 ^ e p.1 p.2)
      (P.pi fun _ ↦ Finset.range (K + 1) : Set (∀ p ∈ P, ℕ)) := by
    intro e₁ _ e₂ _ heq; ext p hp
    dsimp only at heq
    rw [← hfac_e e₁ p hp, heq, hfac_e e₂ p hp]
  rw [boxFinset, Finset.sum_image hinj, Finset.prod_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.prod_attach P (fun p ↦ f p ((∏ q ∈ P.attach, q.1 ^ e q.1 q.2).factorization p))]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [hfac_e e p.1 p.2]

/-- Prime-by-prime factorization of `freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / d`. -/
theorem prod_prime_primeOffDiag_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℝ)
    {d L₁ n : ℕ} (hd : d ≠ 0) (hL : L₁ ≠ 0) (hn : n ≠ 0)
    (hdP : ∀ p ∈ d.primeFactors, p ∈ P) (hLP : ∀ p ∈ L₁.primeFactors, p ∈ P)
    (hnP : ∀ p ∈ n.primeFactors, p ∈ P) :
    freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / (d : ℝ) =
      ∏ p ∈ P, ((k - 1) ^ (d.factorization p + L₁.factorization p) /
          (((d.factorization p + L₁.factorization p).factorial : ℝ))) *
        (k ^ (d.factorization p + n.factorization p) /
          (((d.factorization p + n.factorization p).factorial : ℝ))) /
        (p : ℝ) ^ d.factorization p := by
  have hprod_eq : ∀ {m : ℕ}, m ≠ 0 → (∀ p ∈ m.primeFactors, p ∈ P) →
      m = ∏ p ∈ P, p ^ m.factorization p := fun {m} hm hmP ↦ by
    rw [← Finset.prod_subset hmP fun q _ hqn ↦ by
      simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
    have hpf := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at hpf
    exact hpf.symm
  have hcop : ∀ e : ℕ → ℕ, (P : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (p ^ e p) (q ^ e q)) :=
    fun e p hp q hq hne ↦ ((hP p hp).coprime_iff_not_dvd.mpr fun hdvd ↦ hne
      (((Nat.dvd_prime (hP q hq)).mp hdvd).resolve_left (hP p hp).ne_one)).pow _ _
  have hfac_dL : freeCoeff (k - 1) (d * L₁) =
      ∏ p ∈ P, (k - 1) ^ (d.factorization p + L₁.factorization p) /
        (((d.factorization p + L₁.factorization p).factorial : ℝ)) := by
    nth_rw 1 [hprod_eq hd hdP, hprod_eq hL hLP, ← Finset.prod_mul_distrib]
    rw [show (∏ p ∈ P, p ^ d.factorization p * p ^ L₁.factorization p) =
        ∏ p ∈ P, p ^ (d.factorization p + L₁.factorization p) from
        Finset.prod_congr rfl fun p _ ↦ (pow_add _ _ _).symm,
      freeCoeff_prod_of_pairwiseCoprime _ _ _ (hcop _)]
    exact Finset.prod_congr rfl fun p hp ↦ freeCoeff_prime_pow _ (hP p hp) _
  have hfac_dn : freeCoeff k (d * n) =
      ∏ p ∈ P, k ^ (d.factorization p + n.factorization p) /
        (((d.factorization p + n.factorization p).factorial : ℝ)) := by
    nth_rw 1 [hprod_eq hd hdP, hprod_eq hn hnP, ← Finset.prod_mul_distrib]
    rw [show (∏ p ∈ P, p ^ d.factorization p * p ^ n.factorization p) =
        ∏ p ∈ P, p ^ (d.factorization p + n.factorization p) from
        Finset.prod_congr rfl fun p _ ↦ (pow_add _ _ _).symm,
      freeCoeff_prod_of_pairwiseCoprime _ _ _ (hcop _)]
    exact Finset.prod_congr rfl fun p hp ↦ freeCoeff_prime_pow _ (hP p hp) _
  have hd_cast : (d : ℝ) = ∏ p ∈ P, (p : ℝ) ^ d.factorization p := by
    nth_rw 1 [hprod_eq hd hdP, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow]
  rw [hfac_dL, hfac_dn, hd_cast, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]

/-- Smooth-box Rankin-trick tail bound on `boxFinset P K`. -/
theorem sum_smooth_box_tail_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (K : ℕ)
    {k : ℝ} (hk : 0 < k) (c₁ c₂ : ℝ) (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂) :
    (∑ d ∈ boxFinset P K, (c₁ ^ ArithmeticFunction.cardFactors d *
        |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ))) *
      (∑ n ∈ boxFinset P K, (c₂ ^ ArithmeticFunction.cardFactors n *
        freeCoeff k n / (n : ℝ))) ≤
      Real.exp ((c₁ * |k - 1| * k + c₂ * k) * ∑ p ∈ P, (1 / (p : ℝ))) := by
  have hfactor : ∀ {m : ℕ} {c α : ℝ}, m ≠ 0 → (∀ p ∈ m.primeFactors, p ∈ P) →
      (c ^ ArithmeticFunction.cardFactors m * |freeCoeff α m| / (m : ℝ)) =
        ∏ p ∈ P, ((c * |α| / (p : ℝ)) ^ m.factorization p / ((m.factorization p).factorial : ℝ)) :=
    fun {m c α} hm hmP ↦ by
      have hm_eq : m = ∏ p ∈ P, p ^ m.factorization p := by
        rw [← Finset.prod_subset hmP fun q _ hqn ↦ by
          simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
        have hpf := Nat.prod_factorization_pow_eq_self hm
        rw [Finsupp.prod, Nat.support_factorization] at hpf
        exact hpf.symm
      have hOm : ArithmeticFunction.cardFactors m = ∑ p ∈ P, m.factorization p := by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
          Nat.support_factorization]
        exact Finset.sum_subset hmP fun q _ hqn ↦
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hcop : (P : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (p ^ m.factorization p)
          (q ^ m.factorization q)) := fun p hp q hq hne ↦
        ((hP p hp).coprime_iff_not_dvd.mpr fun hd ↦ hne
          (((Nat.dvd_prime (hP q hq)).mp hd).resolve_left (hP p hp).ne_one)).pow _ _
      have hfc : |freeCoeff α m| = ∏ p ∈ P, |α| ^ m.factorization p /
          ((m.factorization p).factorial : ℝ) := by
        nth_rw 1 [hm_eq, freeCoeff_prod_of_pairwiseCoprime _ _ _ hcop, Finset.abs_prod]
        exact Finset.prod_congr rfl fun p hp ↦ by
          have ha_fac : |((m.factorization p).factorial : ℝ)| = (m.factorization p).factorial :=
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          rw [freeCoeff_prime_pow α (hP p hp), abs_div, abs_pow, ha_fac]
      have hm_cast : (m : ℝ) = ∏ p ∈ P, (p : ℝ) ^ m.factorization p := by
        nth_rw 1 [hm_eq, Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow]
      rw [hOm, ← Finset.prod_pow_eq_pow_sum, hfc, hm_cast, ← Finset.prod_mul_distrib,
        ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [div_pow, mul_pow]; ring
  have hfac_dn : ∀ {d : ℕ}, d ∈ boxFinset P K →
      c₁ ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) =
        ∏ p ∈ P, (c₁ * |k - 1| * k / (p : ℝ)) ^ d.factorization p /
          (((d.factorization p).factorial : ℝ) ^ 2) := by
    intro d hd; obtain ⟨hd0, hdP, _⟩ := (mem_boxFinset_iff hP).mp hd
    have h1 := hfactor (c := c₁) (α := k - 1) hd0 hdP
    have hcop : (P : Set ℕ).Pairwise (fun p q ↦ Nat.Coprime (p ^ d.factorization p)
        (q ^ d.factorization q)) := fun p hp q hq hne ↦
      ((hP p hp).coprime_iff_not_dvd.mpr fun hdvd ↦ hne
        (((Nat.dvd_prime (hP q hq)).mp hdvd).resolve_left (hP p hp).ne_one)).pow _ _
    have hd_eq : d = ∏ p ∈ P, p ^ d.factorization p := by
      rw [← Finset.prod_subset hdP fun q _ hqn ↦ by
        simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
      have hpf := Nat.prod_factorization_pow_eq_self hd0
      rw [Finsupp.prod, Nat.support_factorization] at hpf
      exact hpf.symm
    have hk_eq : freeCoeff k d = ∏ p ∈ P, k ^ d.factorization p /
        ((d.factorization p).factorial : ℝ) := by
      nth_rw 1 [hd_eq, freeCoeff_prod_of_pairwiseCoprime _ _ _ hcop]
      exact Finset.prod_congr rfl fun p hp ↦ freeCoeff_prime_pow k (hP p hp) _
    rw [show c₁ ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| *
          freeCoeff k d / (d : ℝ) =
        (c₁ ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| / (d : ℝ)) *
          freeCoeff k d by ring, h1, hk_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp only [div_pow, mul_pow, sq]; ring
  have hfac_n : ∀ {n : ℕ}, n ∈ boxFinset P K →
      c₂ ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ) =
        ∏ p ∈ P, (c₂ * k / (p : ℝ)) ^ n.factorization p / ((n.factorization p).factorial : ℝ) := by
    intro n hn; obtain ⟨hn0, hnP, _⟩ := (mem_boxFinset_iff hP).mp hn
    have hnn := freeCoeff_nonneg_of_nonneg hk.le n
    rw [← abs_of_nonneg hnn]
    simpa only [abs_of_nonneg hk.le] using hfactor (c := c₂) (α := k) hn0 hnP
  have hsum1 : ∑ d ∈ boxFinset P K,
        c₁ ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) ≤
      Real.exp (c₁ * |k - 1| * k * ∑ p ∈ P, (1 / (p : ℝ))) := by
    let f₁ : ℕ → ℕ → ℝ := fun p e ↦
      (c₁ * |k - 1| * k / (p : ℝ)) ^ e / ((e.factorial : ℝ) ^ 2)
    rw [Finset.sum_congr rfl fun d hd ↦ hfac_dn hd, sum_boxFinset_prod_eq hP K f₁,
      Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p _ ↦ ?_
    dsimp only [f₁]
    refine (Finset.sum_le_sum fun e _ ↦ div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by
        rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _)
          (Nat.one_le_cast.mpr (Nat.factorial_pos _)))).trans ?_
    exact (Real.sum_le_exp_of_nonneg (by positivity) (K + 1)).trans_eq (by ring_nf)
  have hsum2 : ∑ n ∈ boxFinset P K,
        c₂ ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ) ≤
      Real.exp (c₂ * k * ∑ p ∈ P, (1 / (p : ℝ))) := by
    let f₂ : ℕ → ℕ → ℝ := fun p e ↦ (c₂ * k / (p : ℝ)) ^ e / (e.factorial : ℝ)
    rw [Finset.sum_congr rfl fun n hn ↦ hfac_n hn, sum_boxFinset_prod_eq hP K f₂,
      Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun p _ ↦ ?_
    dsimp only [f₂]
    exact (Real.sum_le_exp_of_nonneg (by positivity) (K + 1)).trans_eq (by ring_nf)
  calc _ ≤ Real.exp (c₁ * |k - 1| * k * ∑ p ∈ P, (1 / (p : ℝ))) *
          Real.exp (c₂ * k * ∑ p ∈ P, (1 / (p : ℝ))) :=
        mul_le_mul hsum1 hsum2
          (Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (by positivity)
            (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Papers.arxiv_2106_03057
