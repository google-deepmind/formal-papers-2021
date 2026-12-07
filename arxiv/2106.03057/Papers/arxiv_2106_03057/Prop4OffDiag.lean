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

public import Papers.arxiv_2106_03057.Prop4SinglePrime

/-!
# Single-Block Off-Diagonal Estimates for Proposition 3.4

This module formalizes the single-block off-diagonal double sum `blockOffDiag` and its three
bounds (`blockOffDiag_le_caseA`, `blockOffDiag_two_le_le`, `blockOffDiag_le_caseB`) for
Proposition 3.4 in Peng Gao's paper *Sharp lower bounds for moments of
$\zeta'(\rho)$* (`arXiv:2106.03057v1`, `BoundsDerZetafcn.tex`, Subsection 3.7), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2106_03057

open Complex Filter Finset Real
open scoped ArithmeticFunction
open RiemannZeta.DerivativeMoments

/-- Single-block off-diagonal double sum `∑_{N₀} (1/N₀) |∑_d b_{k-1}(d L₁) b_k(d N₀) / d|`. -/
noncomputable def blockOffDiag (k : ℝ) (j : ℕ) (T : ℝ) (L₁ : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T)).filter
      (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ Nat.Coprime L₁ n ∧
        ArithmeticFunction.cardFactors n ≤ blockDeg k j T),
    (1 / (n : ℝ)) *
      |∑ d ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)|

/-- Definitional unfolding of `blockOffDiag`. -/
theorem blockOffDiag_def (k : ℝ) (j : ℕ) (T : ℝ) (L₁ : ℕ) :
    blockOffDiag k j T L₁ =
      ∑ n ∈ (Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T)).filter
          (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ primeBlock j T) ∧ Nat.Coprime L₁ n ∧
            ArithmeticFunction.cardFactors n ≤ blockDeg k j T),
        (1 / (n : ℝ)) *
          |∑ d ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
            blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)| := by
  rfl

/-- Nonnegativity of `blockOffDiag k j T L₁`. -/
theorem blockOffDiag_nonneg (k : ℝ) (j : ℕ) (T : ℝ) (L₁ : ℕ) :
    0 ≤ blockOffDiag k j T L₁ :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _)

private lemma blockOffDiag_inner_le {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : 1 < T) {L₁ n : ℕ} (hL0 : L₁ ≠ 0) (hn0 : n ≠ 0) :
    |∑ d ∈ Finset.Icc 1 (⌊T ^ kirilaAlpha j T⌋₊ ^ blockDeg k j T),
        blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)| ≤
      |freeCoeff (k - 1) L₁| * freeCoeff k n *
        ∑ d ∈ boxFinset (primeBlock j T) (blockDeg k j T),
          |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := by
  set P := primeBlock j T; set K := blockDeg k j T; set B := ⌊T ^ kirilaAlpha j T⌋₊ ^ K
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (mem_primeBlock_iff hj hT).mp hp |>.1
  have hd_sub : ∀ d ∈ Finset.Icc 1 B,
      |blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)| ≤
      if d ∈ boxFinset P K then
        |freeCoeff (k - 1) L₁| * freeCoeff k n * (|freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ))
      else 0 := fun d hd ↦ by
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    by_cases hnz : blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) = 0
    · rw [hnz, zero_div, abs_zero]; split_ifs
      · exact mul_nonneg (mul_nonneg (abs_nonneg _) (freeCoeff_nonneg_of_nonneg hk.le n))
          (div_nonneg (mul_nonneg (abs_nonneg _) (freeCoeff_nonneg_of_nonneg hk.le d))
            (Nat.cast_nonneg _))
      · exact le_rfl
    · have hbi1 : blockIndicator k j T (d * L₁) ≠ 0 :=
        fun h0 ↦ hnz (mul_eq_zero_of_left (by simp [blockCoeff_def, h0]) _)
      have hbi2 : blockIndicator k j T (d * n) ≠ 0 :=
        fun h0 ↦ hnz (mul_eq_zero_of_right _ (by simp [blockCoeff_def, h0]))
      rw [blockIndicator_def] at hbi1 hbi2
      split_ifs at hbi1 with c1 <;> [skip; exact absurd rfl hbi1]
      split_ifs at hbi2 with c2 <;> [skip; exact absurd rfl hbi2]
      have hdP : ∀ p ∈ d.primeFactors, p ∈ P := fun p hp ↦
        c1.2.1 p (Nat.primeFactors_mul hd0 hL0 ▸ Finset.mem_union_left _ hp)
      have hdOm : ArithmeticFunction.cardFactors d ≤ K := by
        have := c1.2.2; rw [ArithmeticFunction.cardFactors_mul hd0 hL0] at this; omega
      have hd_box : d ∈ boxFinset P K := (mem_boxFinset_iff hP).mpr
        ⟨hd0, hdP, fun p _ ↦ (factorization_le_cardFactors p d).trans hdOm⟩
      rw [ite_eq_left_iff.mpr (absurd hd_box), blockCoeff_def, blockCoeff_def,
        blockIndicator_def, ite_eq_left_iff.mpr (absurd c1),
        blockIndicator_def, ite_eq_left_iff.mpr (absurd c2), mul_one, mul_one,
        show (k - 1) ^ ArithmeticFunction.cardFactors (d * L₁) / multFuncG (d * L₁) =
          freeCoeff (k - 1) (d * L₁) from by
            rw [freeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h c1.1)],
        show k ^ ArithmeticFunction.cardFactors (d * n) / multFuncG (d * n) =
          freeCoeff k (d * n) from by
            rw [freeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h c2.1)],
        abs_div, abs_mul, Nat.abs_cast,
        abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le _)]
      have h1 := abs_freeCoeff_mul_le (k - 1) hd0 hL0
      have h2 := freeCoeff_nonneg_of_nonneg hk.le (d * n)
      have h3 : freeCoeff k (d * n) ≤ freeCoeff k d * freeCoeff k n := by
        simpa only [abs_of_nonneg h2, abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le d),
          abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le n)] using
          abs_freeCoeff_mul_le k hd0 hn0
      calc |freeCoeff (k - 1) (d * L₁)| * freeCoeff k (d * n) / (d : ℝ)
          ≤ (|freeCoeff (k - 1) d| * |freeCoeff (k - 1) L₁|) * (freeCoeff k d * freeCoeff k n) /
              (d : ℝ) := by gcongr
        _ = |freeCoeff (k - 1) L₁| * freeCoeff k n *
              (|freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) := by ring
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hd_sub).trans (by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ hd ↦ (Finset.mem_filter.mp hd).2)
      fun d _ _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (freeCoeff_nonneg_of_nonneg hk.le n))
        (div_nonneg (mul_nonneg (abs_nonneg _) (freeCoeff_nonneg_of_nonneg hk.le d))
          (Nat.cast_nonneg _))))

private lemma blockOffDiag_le_freeCoeff_exp {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : 1 < T) {L₁ : ℕ} (hL0 : L₁ ≠ 0) :
    blockOffDiag k j T L₁ ≤
      |freeCoeff (k - 1) L₁| *
        Real.exp ((|k - 1| * k + k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) *
        ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
  set P := primeBlock j T; set K := blockDeg k j T; set B := ⌊T ^ kirilaAlpha j T⌋₊ ^ K
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (mem_primeBlock_iff hj hT).mp hp |>.1
  have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) :=
    Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  have hterm : ∀ n ∈ (Finset.Icc 1 B).filter (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ P) ∧
        Nat.Coprime L₁ n ∧ ArithmeticFunction.cardFactors n ≤ K),
      (1 / (n : ℝ)) * |∑ d ∈ Finset.Icc 1 B,
        blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)| ≤
      |freeCoeff (k - 1) L₁| * (freeCoeff k n / (n : ℝ)) *
        ∑ d ∈ boxFinset P K, |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := fun n hn ↦ by
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    calc (1 / (n : ℝ)) * |∑ d ∈ Finset.Icc 1 B,
          blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)|
        ≤ (1 / (n : ℝ)) * (|freeCoeff (k - 1) L₁| * freeCoeff k n *
            ∑ d ∈ boxFinset P K, |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (blockOffDiag_inner_le hk hj hT hL0 hn0) (by positivity)
      _ = _ := by ring
  have hsum_n_sub : (Finset.Icc 1 B).filter (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ P) ∧
        Nat.Coprime L₁ n ∧ ArithmeticFunction.cardFactors n ≤ K) ⊆ boxFinset P K := fun n hn ↦ by
    obtain ⟨hnI, hnP, _, hnOm⟩ := Finset.mem_filter.mp hn
    exact (mem_boxFinset_iff hP).mpr
      ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, hnP,
        fun p _ ↦ (factorization_le_cardFactors p n).trans hnOm⟩
  have hsum_all : blockOffDiag k j T L₁ ≤ |freeCoeff (k - 1) L₁| *
      (∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
        |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) *
      (∑ n ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) := by
    calc blockOffDiag k j T L₁
        ≤ ∑ n ∈ (Finset.Icc 1 B).filter (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ P) ∧
              Nat.Coprime L₁ n ∧ ArithmeticFunction.cardFactors n ≤ K),
            |freeCoeff (k - 1) L₁| * (freeCoeff k n / (n : ℝ)) *
              ∑ d ∈ boxFinset P K, |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ boxFinset P K,
            |freeCoeff (k - 1) L₁| * (freeCoeff k n / (n : ℝ)) *
              ∑ d ∈ boxFinset P K, |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsum_n_sub fun _ _ _ ↦
            mul_nonneg (mul_nonneg (abs_nonneg _)
              (div_nonneg (freeCoeff_nonneg_of_nonneg hk.le _) (Nat.cast_nonneg _)))
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (abs_nonneg _)
                (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _))
      _ = _ := by
          simp only [one_pow, one_mul, ← Finset.sum_mul]
          rw [← Finset.mul_sum]; ring
  have htail_exp := sum_smooth_box_tail_bound hP K hk 1 1 zero_le_one zero_le_one
  simp only [one_mul] at htail_exp
  exact (hsum_all.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left htail_exp (abs_nonneg _))).trans
    (le_mul_of_one_le_right (by positivity) hprod_ge1)

/-- Single-block off-diagonal bound in Case A (`blockDeg k j T < 2 * Ω(L₁)`). -/
theorem blockOffDiag_le_caseA {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : 1 < T) {L₁ : ℕ} (hL0 : L₁ ≠ 0)
    (hLOm : blockDeg k j T < 2 * ArithmeticFunction.cardFactors L₁) :
    blockOffDiag k j T L₁ ≤
      (2 : ℝ) ^ (-(blockDeg k j T : ℝ) / 2) *
        Real.exp (2 * |k - 1| * (L₁.primeFactors.card : ℝ) +
          (|k - 1| * k + k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) *
        ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
  set P := primeBlock j T; set K := blockDeg k j T
  have hL_bd : |freeCoeff (k - 1) L₁| ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
      Real.exp (2 * |k - 1| * (L₁.primeFactors.card : ℝ)) := by
    have hLOm_real : (K : ℝ) < 2 * (ArithmeticFunction.cardFactors L₁ : ℝ) := by
      exact_mod_cast hLOm
    have h2 : (2 : ℝ) ^ (-(ArithmeticFunction.cardFactors L₁ : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    exact (abs_freeCoeff_le_two_neg_exp hL0).trans
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  calc blockOffDiag k j T L₁
      ≤ |freeCoeff (k - 1) L₁| *
          Real.exp ((|k - 1| * k + k) * ∑ p ∈ P, (1 / (p : ℝ))) *
          ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) := blockOffDiag_le_freeCoeff_exp hk hj hT hL0
    _ ≤ ((2 : ℝ) ^ (-(K : ℝ) / 2) * Real.exp (2 * |k - 1| * (L₁.primeFactors.card : ℝ))) *
          Real.exp ((|k - 1| * k + k) * ∑ p ∈ P, (1 / (p : ℝ))) *
          ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (-(K : ℝ) / 2) * Real.exp (2 * |k - 1| * (L₁.primeFactors.card : ℝ) +
          (|k - 1| * k + k) * ∑ p ∈ P, (1 / (p : ℝ))) *
          ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) := by
        rw [Real.exp_add]; ring

/-- Uniform single-block off-diagonal bound for `2 ≤ j` retaining `|freeCoeff (k - 1) L₁|`. -/
theorem blockOffDiag_two_le_le {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 2 ≤ j) {T : ℝ}
    (hT : Real.exp (Real.exp 10) ≤ T) {L₁ : ℕ} (hL0 : L₁ ≠ 0) :
    blockOffDiag k j T L₁ ≤
      |freeCoeff (k - 1) L₁| *
        Real.exp (10 * (|k - 1| * k + k)) *
        ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) := by
  have hT1 : 1 < T :=
    (one_lt_exp_iff.mpr (by linarith [Real.add_one_le_exp (10 : ℝ)])).trans_le hT
  have hsumj : ∑ p ∈ primeBlock j T, (1 / (p : ℝ)) ≤ 10 :=
    sum_primeBlock_one_div_le_ten hj hT
  calc blockOffDiag k j T L₁
      ≤ |freeCoeff (k - 1) L₁| *
          Real.exp ((|k - 1| * k + k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))) *
          ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) :=
        blockOffDiag_le_freeCoeff_exp hk (by omega) hT1 hL0
    _ ≤ |freeCoeff (k - 1) L₁| *
          Real.exp (10 * (|k - 1| * k + k)) *
          ∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ |k - 1| * k + k by positivity]))
            (abs_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma le_pow_of_primeFactors_subset {B K n : ℕ} (hn : n ≠ 0)
    (hP : ∀ p ∈ n.primeFactors, p ≤ B) (hB : 1 ≤ B)
    (hK : ArithmeticFunction.cardFactors n ≤ K) : n ≤ B ^ K := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have hcard : ArithmeticFunction.cardFactors n = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod.symm
    _ ≤ ∏ p ∈ n.primeFactors, B ^ n.factorization p :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hP p hp) _
    _ = B ^ ArithmeticFunction.cardFactors n := by rw [Finset.prod_pow_eq_pow_sum, ← hcard]
    _ ≤ B ^ K := Nat.pow_le_pow_right hB hK

/-- Single-block off-diagonal bound in Case B (`2 * Ω(L₁) ≤ blockDeg k j T`). -/
theorem blockOffDiag_le_caseB {k : ℝ} (hk : 0 < k) {j : ℕ} (hj : 1 ≤ j) {T : ℝ}
    (hT : 1 < T) {L₁ : ℕ} (hL0 : L₁ ≠ 0) (hLP : ∀ p ∈ L₁.primeFactors, p ∈ primeBlock j T)
    (hLOm : 2 * ArithmeticFunction.cardFactors L₁ ≤ blockDeg k j T) :
    blockOffDiag k j T L₁ ≤
      |freeCoeff (k - 1) L₁| *
        (Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) +
          2 * ((2 : ℝ) ^ (-(blockDeg k j T : ℝ) / 2) *
            Real.exp ((2 * |k - 1| * k + 2 * k) * ∑ p ∈ primeBlock j T, (1 / (p : ℝ))))) *
        (∏ p ∈ primeBlock j T, (1 + k ^ 2 / (p : ℝ))) *
        (∏ p ∈ primeBlock j T, (1 + primePairConst k / (p : ℝ) ^ 2)) := by
  set P := primeBlock j T; set K := blockDeg k j T; set B := ⌊T ^ kirilaAlpha j T⌋₊ ^ K
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ (mem_primeBlock_iff hj hT).mp hp |>.1
  have hL_box : L₁ ∈ boxFinset P K := (mem_boxFinset_iff hP).mpr
    ⟨hL0, hLP, fun p _ ↦ (factorization_le_cardFactors p L₁).trans (by omega)⟩
  set N_set := (Finset.Icc 1 B).filter (fun n ↦ (∀ p ∈ n.primeFactors, p ∈ P) ∧
    Nat.Coprime L₁ n ∧ ArithmeticFunction.cardFactors n ≤ K)
  let tailAmt : ℝ := (2 : ℝ) ^ (-(K : ℝ) / 2) *
    Real.exp ((2 * |k - 1| * k + 2 * k) * ∑ p ∈ P, (1 / (p : ℝ)))
  have htail_nn : 0 ≤ tailAmt := by positivity
  let S_n : ℕ → ℝ := fun n ↦ ∑ d ∈ Finset.Icc 1 B,
    blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ)
  let S_box : ℕ → ℝ := fun n ↦ ∑ d ∈ boxFinset P K,
    freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / (d : ℝ)
  have hS_box_eq : ∀ {n : ℕ}, n ≠ 0 → (∀ p ∈ n.primeFactors, p ∈ P) →
      S_box n = ∏ p ∈ P, primeOffDiagSum K k p (L₁.factorization p) (n.factorization p) := by
    intro n hn0 hnP; dsimp only [S_box]
    let g_p : ℕ → ℕ → ℝ := fun p e ↦
      ((k - 1) ^ (e + L₁.factorization p) / (((e + L₁.factorization p).factorial : ℝ))) *
        (k ^ (e + n.factorization p) / (((e + n.factorization p).factorial : ℝ))) /
        (p : ℝ) ^ e
    rw [Finset.sum_congr rfl fun d hd ↦
      prod_prime_primeOffDiag_eq hP k ((mem_boxFinset_iff hP).mp hd).1 hL0 hn0
        ((mem_boxFinset_iff hP).mp hd).2.1 hLP hnP,
      sum_boxFinset_prod_eq hP K g_p]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [primeOffDiagSum_def]
  have hS_eq_box : ∀ n ∈ N_set, 2 * ArithmeticFunction.cardFactors n ≤ K →
      |S_n n| ≤ |S_box n| + ∑ d ∈ boxFinset P K,
        if K < 2 * ArithmeticFunction.cardFactors d then
          |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0 := by
    intro n hn hnOm
    obtain ⟨hnI, hnP, _, _⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    have hS_sub : S_n n = ∑ d ∈ boxFinset P K,
        if ArithmeticFunction.cardFactors (d * L₁) ≤ K ∧
           ArithmeticFunction.cardFactors (d * n) ≤ K then
          freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / (d : ℝ)
        else 0 := by
      dsimp only [S_n]
      have hcongr : ∀ d ∈ Finset.Icc 1 B,
          blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) / (d : ℝ) =
          if d ∈ boxFinset P K then
            if ArithmeticFunction.cardFactors (d * L₁) ≤ K ∧
               ArithmeticFunction.cardFactors (d * n) ≤ K then
              freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / (d : ℝ)
            else 0
          else 0 := fun d hd ↦ by
        have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
        by_cases hcond : (∀ p ∈ d.primeFactors, p ∈ P) ∧
            ArithmeticFunction.cardFactors (d * L₁) ≤ K ∧
            ArithmeticFunction.cardFactors (d * n) ≤ K
        · have hdOm : ArithmeticFunction.cardFactors d ≤ K := by
            have := hcond.2.1; rw [ArithmeticFunction.cardFactors_mul hd0 hL0] at this; omega
          have hd_box := (mem_boxFinset_iff hP).mpr ⟨hd0, hcond.1,
            fun p _ ↦ (factorization_le_cardFactors p d).trans hdOm⟩
          have hdL_P : ∀ p ∈ (d * L₁).primeFactors, p ∈ P := fun p hp ↦ by
            rw [Nat.primeFactors_mul hd0 hL0, Finset.mem_union] at hp
            exact hp.elim (hcond.1 p) (hLP p)
          have hdn_P : ∀ p ∈ (d * n).primeFactors, p ∈ P := fun p hp ↦ by
            rw [Nat.primeFactors_mul hd0 hn0, Finset.mem_union] at hp
            exact hp.elim (hcond.1 p) (hnP p)
          have hi1 : blockIndicator k j T (d * L₁) = 1 := by
            rw [blockIndicator_def,
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨mul_ne_zero hd0 hL0, hdL_P, hcond.2.1⟩ h)]
          have hi2 : blockIndicator k j T (d * n) = 1 := by
            rw [blockIndicator_def,
              ite_eq_left_iff.mpr (fun h ↦ absurd ⟨mul_ne_zero hd0 hn0, hdn_P, hcond.2.2⟩ h)]
          rw [ite_eq_left_iff.mpr (absurd hd_box), ite_eq_left_iff.mpr (absurd hcond.2),
            blockCoeff_def, blockCoeff_def, hi1, hi2, mul_one, mul_one,
            freeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (mul_ne_zero hd0 hL0)),
            freeCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (mul_ne_zero hd0 hn0))]
        · have hz : blockCoeff k j T (k - 1) (d * L₁) * blockCoeff k j T k (d * n) = 0 := by
            by_contra hnz
            have hi1 : blockIndicator k j T (d * L₁) ≠ 0 :=
              fun h0 ↦ hnz (mul_eq_zero_of_left (by simp [blockCoeff_def, h0]) _)
            have hi2 : blockIndicator k j T (d * n) ≠ 0 :=
              fun h0 ↦ hnz (mul_eq_zero_of_right _ (by simp [blockCoeff_def, h0]))
            rw [blockIndicator_def] at hi1 hi2
            split_ifs at hi1 with c1 <;> [skip; exact absurd rfl hi1]
            split_ifs at hi2 with c2 <;> [skip; exact absurd rfl hi2]
            exact hcond ⟨fun p hp ↦ c1.2.1 p (Nat.primeFactors_mul hd0 hL0 ▸
              Finset.mem_union_left _ hp), c1.2.2, c2.2.2⟩
          rw [hz, zero_div]; split_ifs with hd_box hc_card
          · exact absurd ⟨((mem_boxFinset_iff hP).mp hd_box).2.1, hc_card⟩ hcond
          · rfl
          · rfl
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      refine Finset.sum_subset (fun _ hd ↦ (Finset.mem_filter.mp hd).2) fun d hd hnot ↦ ?_
      split_ifs with hc
      · exfalso; refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hd⟩)
        · exact Nat.pos_of_ne_zero ((mem_boxFinset_iff hP).mp hd).1
        · obtain ⟨hd0, hdP, _⟩ := (mem_boxFinset_iff hP).mp hd
          have hdOm : ArithmeticFunction.cardFactors d ≤ K := by
            have := hc.1; rw [ArithmeticFunction.cardFactors_mul hd0 hL0] at this; omega
          exact le_pow_of_primeFactors_subset hd0
            (fun p hp ↦ Nat.le_floor ((mem_primeBlock_iff hj hT).mp (hdP p hp)).2.2)
            (Nat.le_floor (by exact_mod_cast Real.one_le_rpow hT.le (kirilaAlpha_nonneg j T))) hdOm
      · rfl
    have hdiff : |S_n n| ≤ |S_box n| + ∑ d ∈ boxFinset P K,
        if K < 2 * ArithmeticFunction.cardFactors d then
          |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0 := by
      have hsub_sum : S_box n - S_n n = ∑ d ∈ boxFinset P K,
          if ¬ (ArithmeticFunction.cardFactors (d * L₁) ≤ K ∧
              ArithmeticFunction.cardFactors (d * n) ≤ K) then
            freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n) / (d : ℝ) else 0 := by
        rw [hS_sub]; dsimp only [S_box]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> ring
      have htri : |S_n n| ≤ |S_box n| + |S_box n - S_n n| := by
        calc |S_n n| = |S_box n + (S_n n - S_box n)| := by ring_nf
          _ ≤ |S_box n| + |S_n n - S_box n| := abs_add_le _ _
          _ = |S_box n| + |S_box n - S_n n| := by rw [abs_sub_comm]
      refine htri.trans (add_le_add le_rfl ?_)
      rw [hsub_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      have hd0 := ((mem_boxFinset_iff hP).mp hd).1
      by_cases hc : ArithmeticFunction.cardFactors (d * L₁) ≤ K ∧
          ArithmeticFunction.cardFactors (d * n) ≤ K
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hc h), abs_zero]
        split_ifs <;> positivity
      · have hK_lt : K < 2 * ArithmeticFunction.cardFactors d := by
          rw [not_and_or, not_le, not_le] at hc
          rcases hc with h1 | h2
          · rw [ArithmeticFunction.cardFactors_mul hd0 hL0] at h1; omega
          · rw [ArithmeticFunction.cardFactors_mul hd0 hn0] at h2; omega
        rw [ite_eq_left_iff.mpr (absurd hc), ite_eq_left_iff.mpr (absurd hK_lt), abs_div,
          Nat.abs_cast]
    exact hdiff
  have hS_box_bd : ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
      (1 / (n : ℝ)) * |S_box n| ≤
      |freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) *
        (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
        (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) := by
    let f : ℕ → ℕ → ℝ := fun p e ↦
      if p ∈ L₁.primeFactors then
        (if e = 0 then |primeOffDiagSum K k p (L₁.factorization p) 0| else 0)
      else |primeOffDiagSum K k p 0 e| / (p : ℝ) ^ e
    have hf_nn : ∀ p e, 0 ≤ f p e := fun p e ↦ by
      dsimp only [f]; split_ifs <;> positivity
    have hterm_eq : ∀ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
        (1 / (n : ℝ)) * |S_box n| = ∏ p ∈ P, f p (n.factorization p) := fun n hn ↦ by
      obtain ⟨hnI, hnP, hcop, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
      have hn_eq : n = ∏ p ∈ P, p ^ n.factorization p := by
        rw [← Finset.prod_subset hnP fun q _ hqn ↦ by
          simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]]
        exact (by simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hn0 : ∏ p ∈ n.primeFactors, _ = n).symm
      have hn_cast : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
        nth_rw 1 [hn_eq, Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [Nat.cast_pow]
      rw [hS_box_eq hn0 hnP, Finset.abs_prod, one_div, inv_mul_eq_div, hn_cast,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp only [f]; by_cases hpL : p ∈ L₁.primeFactors
      · have hnp0 : n.factorization p = 0 := by
          have hp_pr := Nat.prime_of_mem_primeFactors hpL
          by_contra hnz
          have hpn : p ∣ n := (hp_pr.dvd_iff_one_le_factorization hn0).mpr (Nat.pos_of_ne_zero hnz)
          exact hp_pr.ne_one ((Nat.coprime_self p).mp
            ((hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hpL)).coprime_dvd_right hpn))
        simp [hpL, hnp0]
      · have hLp0 : L₁.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [hpL, hLp0]
    have hsub_box : N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K) ⊆
        boxFinset P K := fun n hn ↦ by
      obtain ⟨hnI, hnP, _, hnOm⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      exact (mem_boxFinset_iff hP).mpr ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, hnP,
        fun p _ ↦ (factorization_le_cardFactors p n).trans hnOm⟩
    have hprod_f : ∏ p ∈ P, ∑ e ∈ Finset.range (K + 1), f p e ≤
        (∏ p ∈ L₁.primeFactors,
          (|k - 1| ^ L₁.factorization p / ((L₁.factorization p).factorial : ℝ)) *
            Real.exp (|k * (k - 1)| / 2)) *
        (∏ p ∈ P \ L₁.primeFactors,
          (1 + k ^ 2 / (p : ℝ)) * (1 + primePairConst k / (p : ℝ) ^ 2)) := by
      have hLP_sub : L₁.primeFactors ⊆ P := fun p hp ↦ hLP p hp
      rw [← Finset.prod_sdiff hLP_sub, mul_comm (∏ p ∈ L₁.primeFactors, _)]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _)
        fun p hp ↦ ?_) (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _)
        fun p hp ↦ ?_) (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _)
        (Finset.prod_nonneg fun p _ ↦ mul_nonneg (add_nonneg zero_le_one (by positivity))
          (add_nonneg zero_le_one (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))))
      · have hp2 : 2 ≤ p := (hP p (Finset.mem_sdiff.mp hp).1).two_le
        have hpL : p ∉ L₁.primeFactors := (Finset.mem_sdiff.mp hp).2
        have hcongr : ∑ e ∈ Finset.range (K + 1), f p e =
            ∑ e ∈ Finset.range (K + 1), |primeOffDiagSum K k p 0 e| / (p : ℝ) ^ e :=
          Finset.sum_congr rfl fun e _ ↦ by
            dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpL)]
        rw [hcongr]; exact sum_abs_primeOffDiagSum_zero_le K hk hp2
      · have hp2 : 2 ≤ p := (hP p (hLP p hp)).two_le
        have hcongr : ∑ e ∈ Finset.range (K + 1), f p e =
            |primeOffDiagSum K k p (L₁.factorization p) 0| := by
          have hsub : ∑ e ∈ Finset.range (K + 1), f p e = f p 0 :=
            Finset.sum_eq_single 0 (fun e _ he0 ↦ by dsimp only [f]; simp [hp, he0])
              (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h)
          rw [hsub]; dsimp only [f]; simp [hp]
        rw [hcongr]; exact abs_primeOffDiagSum_succ_zero_le K k hp2 (L₁.factorization p)
    have hL_prod_eq : (∏ p ∈ L₁.primeFactors,
          (|k - 1| ^ L₁.factorization p / ((L₁.factorization p).factorial : ℝ)) *
            Real.exp (|k * (k - 1)| / 2)) =
        |freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) := by
      have hL_eq : L₁ = ∏ p ∈ L₁.primeFactors, p ^ L₁.factorization p := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hL0).symm
      have hcopL : (L₁.primeFactors : Set ℕ).Pairwise
          (fun p q ↦ Nat.Coprime (p ^ L₁.factorization p) (q ^ L₁.factorization q)) :=
        fun p hp q hq hne ↦ ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr fun hd ↦
          hne (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hd).resolve_left
            (Nat.prime_of_mem_primeFactors hp).ne_one)).pow _ _
      have hfcL : |freeCoeff (k - 1) L₁| =
          ∏ p ∈ L₁.primeFactors, |k - 1| ^ L₁.factorization p /
            ((L₁.factorization p).factorial : ℝ) := by
        nth_rw 1 [hL_eq, freeCoeff_prod_of_pairwiseCoprime _ _ _ hcopL, Finset.abs_prod]
        exact Finset.prod_congr rfl fun p hp ↦ by
          have ha_fac : |((L₁.factorization p).factorial : ℝ)| = (L₁.factorization p).factorial :=
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          rw [freeCoeff_prime_pow (k - 1) (Nat.prime_of_mem_primeFactors hp), abs_div, abs_pow,
            ha_fac]
      rw [Finset.prod_mul_distrib, ← hfcL, Finset.prod_const, ← Real.exp_nat_mul,
        mul_comm (L₁.primeFactors.card : ℝ)]
    have hsdiff_le : (∏ p ∈ P \ L₁.primeFactors,
          (1 + k ^ 2 / (p : ℝ)) * (1 + primePairConst k / (p : ℝ) ^ 2)) ≤
        (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
          (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_mono_of_subset_of_one_le₀ Finset.sdiff_subset
        (fun p _ ↦ mul_nonneg (add_nonneg zero_le_one (by positivity))
          (add_nonneg zero_le_one (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))))
        (fun _ _ ↦ le_rfl) fun p _ _ ↦
        one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_right (div_nonneg (primePairConst_nonneg k) (sq_nonneg _)))
    calc ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
            (1 / (n : ℝ)) * |S_box n|
        = ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
            ∏ p ∈ P, f p (n.factorization p) := Finset.sum_congr rfl hterm_eq
      _ ≤ ∑ n ∈ boxFinset P K, ∏ p ∈ P, f p (n.factorization p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ hf_nn _ _
      _ = ∏ p ∈ P, ∑ e ∈ Finset.range (K + 1), f p e := sum_boxFinset_prod_eq hP K f
      _ ≤ (|freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ))) *
            ((∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
              (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2))) := by
          rw [← hL_prod_eq]
          exact hprod_f.trans (mul_le_mul_of_nonneg_left hsdiff_le
            (Finset.prod_nonneg fun _ _ ↦ by positivity))
      _ = _ := by ring
  have hsub_N : ∀ {p : ℕ → Prop} [DecidablePred p], N_set.filter p ⊆ boxFinset P K :=
    fun {_ _} n hn ↦ by
      obtain ⟨hnI, hnP, _, hnOm⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      exact (mem_boxFinset_iff hP).mpr ⟨by have := (Finset.mem_Icc.mp hnI).1; omega, hnP,
        fun p _ ↦ (factorization_le_cardFactors p n).trans hnOm⟩
  have hsumP_nn : 0 ≤ ∑ p ∈ P, (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp_tail : Real.exp ((2 * |k - 1| * k + 1 * k) * ∑ p ∈ P, (1 / (p : ℝ))) ≤
      Real.exp ((2 * |k - 1| * k + 2 * k) * ∑ p ∈ P, (1 / (p : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith [hk, hsumP_nn])
  have hexp_tail2 : Real.exp ((1 * |k - 1| * k + 2 * k) * ∑ p ∈ P, (1 / (p : ℝ))) ≤
      Real.exp ((2 * |k - 1| * k + 2 * k) * ∑ p ∈ P, (1 / (p : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith [mul_nonneg (abs_nonneg (k - 1)) hk.le]) hsumP_nn)
  have hTail_d : ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
      (1 / (n : ℝ)) * ∑ d ∈ boxFinset P K,
        (if K < 2 * ArithmeticFunction.cardFactors d then
          |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0) ≤
      |freeCoeff (k - 1) L₁| * tailAmt := by
    have hterm_n : ∀ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
        (1 / (n : ℝ)) * ∑ d ∈ boxFinset P K,
          (if K < 2 * ArithmeticFunction.cardFactors d then
            |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0) ≤
        |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
          (1 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
          ∑ d ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors d *
            |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := fun n hn ↦ by
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1; omega
      have hterm_d : ∀ d ∈ boxFinset P K,
          (if K < 2 * ArithmeticFunction.cardFactors d then
            |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0) ≤
          |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) * freeCoeff k n *
            (2 ^ ArithmeticFunction.cardFactors d * |freeCoeff (k - 1) d| * freeCoeff k d /
              (d : ℝ)) := fun d hd ↦ by
        have hd0 := ((mem_boxFinset_iff hP).mp hd).1
        split_ifs with hKd
        · have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (2 : ℝ) ^ ArithmeticFunction.cardFactors d := by
            rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add zero_lt_two]
            exact Real.one_le_rpow one_le_two (by
              linarith [show (K : ℝ) < 2 * (ArithmeticFunction.cardFactors d : ℝ) by
                exact_mod_cast hKd])
          have h1 := abs_freeCoeff_mul_le (k - 1) hd0 hL0
          have h2 := freeCoeff_nonneg_of_nonneg hk.le (d * n)
          have h3 : freeCoeff k (d * n) ≤ freeCoeff k d * freeCoeff k n := by
            simpa only [abs_of_nonneg h2, abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le d),
              abs_of_nonneg (freeCoeff_nonneg_of_nonneg hk.le n)] using
              abs_freeCoeff_mul_le k hd0 hn0
          rw [abs_mul, abs_of_nonneg h2]
          calc |freeCoeff (k - 1) (d * L₁)| * freeCoeff k (d * n) / (d : ℝ)
              ≤ (|freeCoeff (k - 1) d| * |freeCoeff (k - 1) L₁|) *
                  (freeCoeff k d * freeCoeff k n) / (d : ℝ) := by gcongr
            _ = 1 * (|freeCoeff (k - 1) L₁| * freeCoeff k n *
                  (|freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ))) := by ring
            _ ≤ ((2 : ℝ) ^ (-(K : ℝ) / 2) * (2 : ℝ) ^ ArithmeticFunction.cardFactors d) *
                  (|freeCoeff (k - 1) L₁| * freeCoeff k n *
                    (|freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ))) :=
                mul_le_mul_of_nonneg_right h2pow (mul_nonneg (mul_nonneg (abs_nonneg _)
                  (freeCoeff_nonneg_of_nonneg hk.le _)) (div_nonneg (mul_nonneg (abs_nonneg _)
                    (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _)))
            _ = _ := by ring
        · exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
            (freeCoeff_nonneg_of_nonneg hk.le _)) (div_nonneg (mul_nonneg
              (mul_nonneg (by positivity) (abs_nonneg _))
              (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _))
      calc (1 / (n : ℝ)) * ∑ d ∈ boxFinset P K, _
          ≤ (1 / (n : ℝ)) * (|freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) * freeCoeff k n *
              ∑ d ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm_d).trans_eq
              (Finset.mul_sum _ _ _).symm) (by positivity)
        _ = _ := by rw [one_pow, one_mul]; ring
    have hsum_d := sum_smooth_box_tail_bound hP K hk 2 1 (by norm_num) zero_le_one
    calc ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
          (1 / (n : ℝ)) * ∑ d ∈ boxFinset P K, _
        ≤ ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
            |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (1 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
              ∑ d ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := Finset.sum_le_sum hterm_n
      _ ≤ ∑ n ∈ boxFinset P K, |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
            (1 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
            ∑ d ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors d *
              |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
              (div_nonneg (mul_nonneg (by positivity) (freeCoeff_nonneg_of_nonneg hk.le _))
                (Nat.cast_nonneg _)))
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by positivity)
                (abs_nonneg _)) (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _))
      _ = |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
            ((∑ d ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) *
              (∑ n ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors n *
                freeCoeff k n / (n : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ |freeCoeff (k - 1) L₁| * ((2 : ℝ) ^ (-(K : ℝ) / 2) *
            Real.exp ((2 * |k - 1| * k + 1 * k) * ∑ p ∈ P, (1 / (p : ℝ)))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_d (by positivity)) (abs_nonneg _)
      _ ≤ |freeCoeff (k - 1) L₁| * tailAmt :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_tail (by positivity))
            (abs_nonneg _)
  have hN_large : ∑ n ∈ N_set.filter (fun n ↦ ¬ 2 * ArithmeticFunction.cardFactors n ≤ K),
      (1 / (n : ℝ)) * |S_n n| ≤ |freeCoeff (k - 1) L₁| * tailAmt := by
    have hterm_n : ∀ n ∈ N_set.filter (fun n ↦ ¬ 2 * ArithmeticFunction.cardFactors n ≤ K),
        (1 / (n : ℝ)) * |S_n n| ≤
        |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
          (2 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
          ∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
            |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := fun n hn ↦ by
      have hnf := Finset.mem_filter.mp hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnf.1).1).1; omega
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
          (2 : ℝ) ^ ArithmeticFunction.cardFactors n := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add zero_lt_two]
        exact Real.one_le_rpow one_le_two (by
          linarith [show (K : ℝ) < 2 * (ArithmeticFunction.cardFactors n : ℝ) by
            exact_mod_cast lt_of_not_ge hnf.2])
      have hbd := blockOffDiag_inner_le hk hj hT hL0 hn0
      calc (1 / (n : ℝ)) * |S_n n|
          ≤ (1 / (n : ℝ)) * (|freeCoeff (k - 1) L₁| * freeCoeff k n *
              ∑ d ∈ boxFinset P K, |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 1 * (|freeCoeff (k - 1) L₁| * (freeCoeff k n / (n : ℝ)) *
              ∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) := by
            simp_rw [one_pow, one_mul]; ring
        _ ≤ ((2 : ℝ) ^ (-(K : ℝ) / 2) * (2 : ℝ) ^ ArithmeticFunction.cardFactors n) *
              (|freeCoeff (k - 1) L₁| * (freeCoeff k n / (n : ℝ)) *
                ∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
                  |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right h2pow (mul_nonneg (mul_nonneg (abs_nonneg _)
              (div_nonneg (freeCoeff_nonneg_of_nonneg hk.le _) (Nat.cast_nonneg _)))
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by positivity)
                (abs_nonneg _)) (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _)))
        _ = _ := by ring
    have hsum_n := sum_smooth_box_tail_bound hP K hk 1 2 zero_le_one (by norm_num)
    calc ∑ n ∈ N_set.filter (fun n ↦ ¬ 2 * ArithmeticFunction.cardFactors n ≤ K),
          (1 / (n : ℝ)) * |S_n n|
        ≤ ∑ n ∈ N_set.filter (fun n ↦ ¬ 2 * ArithmeticFunction.cardFactors n ≤ K),
            |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (2 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
              ∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) := Finset.sum_le_sum hterm_n
      _ ≤ ∑ n ∈ boxFinset P K, |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
            (2 ^ ArithmeticFunction.cardFactors n * freeCoeff k n / (n : ℝ)) *
            ∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
              |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_N fun _ _ _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
              (div_nonneg (mul_nonneg (by positivity) (freeCoeff_nonneg_of_nonneg hk.le _))
                (Nat.cast_nonneg _)))
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by positivity)
                (abs_nonneg _)) (freeCoeff_nonneg_of_nonneg hk.le _)) (Nat.cast_nonneg _))
      _ = |freeCoeff (k - 1) L₁| * (2 : ℝ) ^ (-(K : ℝ) / 2) *
            ((∑ d ∈ boxFinset P K, 1 ^ ArithmeticFunction.cardFactors d *
                |freeCoeff (k - 1) d| * freeCoeff k d / (d : ℝ)) *
              (∑ n ∈ boxFinset P K, 2 ^ ArithmeticFunction.cardFactors n *
                freeCoeff k n / (n : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ |freeCoeff (k - 1) L₁| * ((2 : ℝ) ^ (-(K : ℝ) / 2) *
            Real.exp ((1 * |k - 1| * k + 2 * k) * ∑ p ∈ P, (1 / (p : ℝ)))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_n (by positivity)) (abs_nonneg _)
      _ ≤ |freeCoeff (k - 1) L₁| * tailAmt :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_tail2 (by positivity))
            (abs_nonneg _)
  have hN_small : ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
      (1 / (n : ℝ)) * |S_n n| ≤
      |freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) *
        (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
        (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) +
      |freeCoeff (k - 1) L₁| * tailAmt := by
    have hsplit : ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
          (1 / (n : ℝ)) * |S_n n| ≤
        (∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
            (1 / (n : ℝ)) * |S_box n|) +
          ∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
            (1 / (n : ℝ)) * ∑ d ∈ boxFinset P K,
              if K < 2 * ArithmeticFunction.cardFactors d then
                |freeCoeff (k - 1) (d * L₁) * freeCoeff k (d * n)| / (d : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have h1 := hS_eq_box n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact hsplit.trans (add_le_add hS_box_bd hTail_d)
  have hP₁_ge1 : (1 : ℝ) ≤ ∏ p ∈ P, (1 + k ^ 2 / (p : ℝ)) :=
    Finset.one_le_prod₀ fun _ _ ↦ le_add_of_nonneg_right (by positivity)
  have hP₂_ge1 : (1 : ℝ) ≤ ∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2) :=
    Finset.one_le_prod₀ fun _ _ ↦
      le_add_of_nonneg_right (div_nonneg (primePairConst_nonneg k) (sq_nonneg _))
  have hP12_ge1 : (1 : ℝ) ≤ (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
      (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) :=
    one_le_mul_of_one_le_of_one_le hP₁_ge1 hP₂_ge1
  have htail_mul : |freeCoeff (k - 1) L₁| * (2 * tailAmt) ≤
      |freeCoeff (k - 1) L₁| * (2 * tailAmt) *
        (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
        (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) :=
    (le_mul_of_one_le_right (by positivity) hP12_ge1).trans_eq (by ring)
  calc blockOffDiag k j T L₁
      = (∑ n ∈ N_set.filter (fun n ↦ 2 * ArithmeticFunction.cardFactors n ≤ K),
          (1 / (n : ℝ)) * |S_n n|) +
        ∑ n ∈ N_set.filter (fun n ↦ ¬ 2 * ArithmeticFunction.cardFactors n ≤ K),
          (1 / (n : ℝ)) * |S_n n| := by
        dsimp only [blockOffDiag, N_set, S_n]
        exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ |freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) *
          (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
          (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) +
        |freeCoeff (k - 1) L₁| * (2 * tailAmt) := by
        linarith [hN_small, hN_large]
    _ ≤ |freeCoeff (k - 1) L₁| * Real.exp (|k * (k - 1)| / 2 * (L₁.primeFactors.card : ℝ)) *
          (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
          (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) +
        |freeCoeff (k - 1) L₁| * (2 * tailAmt) *
          (∏ p ∈ P, (1 + k ^ 2 / (p : ℝ))) *
          (∏ p ∈ P, (1 + primePairConst k / (p : ℝ) ^ 2)) := add_le_add le_rfl htail_mul
    _ = _ := by ring

end Papers.arxiv_2106_03057
