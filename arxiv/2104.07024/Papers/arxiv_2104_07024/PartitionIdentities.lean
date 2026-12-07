module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad,
"Explicit Formula for the n-th Derivative of a Quotient", arXiv:2104.07024 (v4),
https://arxiv.org/abs/2104.07024 (DOI: 10.30538/psrp-oma2022.0117).
Original paper copyright (c) 2021 Roudy El Haddad, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2104_07024.PartitionMultinomial

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2104_07024.ReciprocalQuotient

/-!
# Partition Identities Derived from the Explicit Reciprocal Rule

This module formalizes Section 4.1 of Roudy El Haddad, *Explicit Formula for the $n$-th Derivative
of a Quotient* (`arXiv:2104.07024v4`), deriving classical and binomial-weighted partition
identities inside `namespace Papers.arxiv_2104_07024` by applying the explicit reciprocal rule
(`iteratedDeriv_one_div_eq_partition_sum` / `iteratedDeriv_inv_eq_partition_sum`) to $v(x) = e^x$
at $x = 0$, $v(x) = x^m$ at $x = 1$, and $v(x) = x^{-m}$ at $x = 1$:

- **Exponential reciprocal identities**:
  For all $n \in \mathbb{N}$, evaluates
  $\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} \prod_{i=1}^n (i!)^{-y_i}$
  to $\frac{(-1)^n}{n!}$ in $\mathbb{Q}$, together with the `coeffQ`, `coeffQBar`,
  factorial-`coeffP`, and `coeffPBar` reformulations.
- **Binomial reciprocal identities**:
  For all $n \in \mathbb{N}$ and $m \ge 1$, evaluates
  $\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} \prod_{i=1}^n \binom{m}{i}^{y_i}$
  to $(-1)^n \binom{n + m - 1}{m - 1}$ in $\mathbb{Z}$, along with the diagonal specialization
  $m = n$ ($n \ge 1$).
- **Negative-power reciprocal and alternating multinomial identities**:
  For all $n \in \mathbb{N}$ and $m \ge 1$, evaluates
  $\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|}$ weighted by
  $\prod_{i=1}^n \binom{i + m - 1}{m - 1}^{y_i}$ to $(-1)^n \binom{m}{n}$ in $\mathbb{Z}$,
  along with the $m = 1$ alternating partition-multinomial identity
  $\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} = (-1)^n \binom{1}{n}$.
- **Concrete intended-domain witness**:
  Evaluates all five families explicitly at $n = 4, m = 3$ over the five partitions of $4$.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2104_07024`:

- `sum_partCountMultinomial_neg_one_pow_mul_inv_factorial_pow`
- `sum_partCountMultinomial_neg_one_pow_mul_coeffQ`
- `sum_partCountMultinomial_mul_coeffQBar`
- `sum_card_factorial_neg_one_pow_mul_inv_factorial_pow`
- `sum_card_factorial_neg_one_pow_mul_coeffP`
- `sum_card_factorial_mul_coeffPBar`
- `sum_partCountMultinomial_neg_one_pow_mul_choose_pow`
- `sum_partCountMultinomial_neg_one_pow_mul_self_choose_pow`
- `sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow`
- `sum_partCountMultinomial_neg_one_pow`
- `sum_partCountMultinomial_neg_one_pow_eq_ite`
- `partition_identities_four_witness`

## Source correspondence

Source file: `DerivativeOfAQuotient.tex` (`arXiv:2104.07024v4`):

- Section 4.1, Proposition 4.1 and Remark (lines 382–424):
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_inv_factorial_pow`,
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_coeffQ`,
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_mul_coeffQBar`,
  `Papers.arxiv_2104_07024.sum_card_factorial_neg_one_pow_mul_inv_factorial_pow`,
  `Papers.arxiv_2104_07024.sum_card_factorial_neg_one_pow_mul_coeffP`,
  `Papers.arxiv_2104_07024.sum_card_factorial_mul_coeffPBar`.
- Section 4.1, Proposition 4.2 (lines 425–449):
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_choose_pow`.
- Section 4.1, Corollary 4.1 (lines 450–456):
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_self_choose_pow`.
- Section 4.1, Proposition 4.3 (``, lines 457–481):
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow`.
- Section 4.1, Corollary 4.2 (lines 483–494):
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow`,
  `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_eq_ite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_07024

open scoped Nat Topology

/-! ### Section 1: Analytic Derivative Helpers -/

private lemma iteratedDeriv_exp_eval (i : ℕ) (x : ℝ) :
    iteratedDeriv i Real.exp x = Real.exp x := by
  simpa using congrFun (iteratedDeriv_exp_const_mul i (1 : ℝ)) x

private lemma iteratedDeriv_exp_neg_eval (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun y : ℝ ↦ Real.exp (-y)) x = (-1 : ℝ) ^ i * Real.exp (-x) := by
  simpa [neg_one_mul] using congrFun (iteratedDeriv_exp_const_mul i (-1 : ℝ)) x

private lemma iteratedDeriv_zpow_of_ne_zero {n : ℕ} (k : ℤ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n (fun y : ℝ ↦ y ^ k) x =
      (∏ t ∈ Finset.range n, ((k : ℝ) - (t : ℝ))) * x ^ (k - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev :
        iteratedDeriv n (fun y : ℝ ↦ y ^ k) =ᶠ[𝓝 x]
          fun y : ℝ ↦ (∏ t ∈ Finset.range n, ((k : ℝ) - (t : ℝ))) * y ^ (k - n) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact ih hy
    rw [hev.deriv_eq]
    have hd :
        HasDerivAt
          (fun y : ℝ ↦ (∏ t ∈ Finset.range n, ((k : ℝ) - (t : ℝ))) * y ^ (k - n))
          ((∏ t ∈ Finset.range n, ((k : ℝ) - (t : ℝ))) *
            (((k - n : ℤ) : ℝ) * x ^ (k - n - 1))) x :=
      (hasDerivAt_zpow (k - n) x (.inl hx)).const_mul _
    rw [hd.deriv, Finset.prod_range_succ]
    push_cast
    rw [sub_sub]
    ring

private lemma prod_range_neg_nat_sub_eq (m i : ℕ) (hm : 1 ≤ m) :
    (∏ t ∈ Finset.range i, ((-(m : ℝ)) - (t : ℝ))) =
      (-1 : ℝ) ^ i * (i ! : ℝ) * ((i + m - 1).choose (m - 1) : ℝ) := by
  have hneg :
      (∏ t ∈ Finset.range i, ((-(m : ℝ)) - (t : ℝ))) =
        (-1 : ℝ) ^ i * ∏ t ∈ Finset.range i, ((m : ℝ) + (t : ℝ)) := by
    have hterm : ∀ t : ℕ, (-(m : ℝ)) - (t : ℝ) = (-1 : ℝ) * ((m : ℝ) + (t : ℝ)) := fun t ↦ by
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hasc : (∏ t ∈ Finset.range i, (m + t) : ℕ) = m.ascFactorial i := by
    clear hneg
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, mul_comm]
  have hchoose : m.ascFactorial i = i ! * (i + m - 1).choose (m - 1) := by
    have hmul : (m - 1)! * m.ascFactorial i = (m + i - 1)! :=
      Nat.factorial_mul_ascFactorial' m i hm
    have hch : (i + m - 1)! = (m - 1)! * i ! * (i + m - 1).choose (m - 1) := by
      have hle : m - 1 ≤ i + m - 1 := by omega
      have hsub : i + m - 1 - (m - 1) = i := by omega
      have hc := Nat.choose_mul_factorial_mul_factorial hle
      rw [hsub] at hc
      calc
        (i + m - 1)! = (i + m - 1).choose (m - 1) * (m - 1)! * i ! := hc.symm
        _ = (m - 1)! * i ! * (i + m - 1).choose (m - 1) := by ring
    have hpos : 0 < (m - 1)! := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hmul, show m + i - 1 = i + m - 1 by omega, hch]
    ring
  rw [hneg]
  have hcast : (∏ t ∈ Finset.range i, ((m : ℝ) + (t : ℝ))) =
      (i ! : ℝ) * ((i + m - 1).choose (m - 1) : ℝ) := by
    exact_mod_cast hasc.trans hchoose
  rw [hcast]
  ring

private lemma iteratedDeriv_neg_zpow_one {m n : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv n (fun y : ℝ ↦ y ^ (-(m : ℤ))) 1 =
      (-1 : ℝ) ^ n * (n ! : ℝ) * ((n + m - 1).choose (m - 1) : ℝ) := by
  rw [iteratedDeriv_zpow_of_ne_zero (-(m : ℤ)) one_ne_zero, one_zpow, mul_one]
  simpa using prod_range_neg_nat_sub_eq m n hm

private lemma iteratedDeriv_pos_pow_one (m i : ℕ) :
    iteratedDeriv i (fun y : ℝ ↦ y ^ m) 1 = (i ! : ℝ) * (m.choose i : ℝ) := by
  rw [iteratedDeriv_pow, one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rfl

private lemma iteratedDeriv_pos_zpow_one {m n : ℕ} :
    iteratedDeriv n (fun y : ℝ ↦ y ^ (m : ℤ)) 1 = (n ! : ℝ) * (m.choose n : ℝ) := by
  have hfun : (fun y : ℝ ↦ y ^ (m : ℤ)) = fun y : ℝ ↦ y ^ m := by
    funext y
    exact zpow_natCast y m
  rw [hfun]
  exact iteratedDeriv_pos_pow_one m n

/-! ### Section 2: Exponential Reciprocal Partition Identities -/

/-- Alternating partition-multinomial identity with reciprocal part-factorial weights:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|}
\prod_{i=1}^n (i!)^{-y_i} = \frac{(-1)^n}{n!}$. -/
theorem sum_partCountMultinomial_neg_one_pow_mul_inv_factorial_pow (n : ℕ) :
    (∑ p : n.Partition,
      (partCountMultinomial p : ℚ) * (-1 : ℚ) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i !) : ℚ) ^ (p.parts.count i)) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  have hv : IteratedDifferentiableAt ℝ n Real.exp 0 :=
    Real.contDiff_exp.contDiffAt.iteratedDifferentiableAt
  have hv0 : Real.exp 0 ≠ 0 := Real.exp_ne_zero 0
  have hrec := iteratedDeriv_one_div_eq_partition_sum hv hv0
  have hfun : (fun y : ℝ ↦ 1 / Real.exp y) = fun y : ℝ ↦ Real.exp (-y) := by
    funext y
    rw [one_div, Real.exp_neg]
  rw [hfun, iteratedDeriv_exp_neg_eval n 0] at hrec
  simp only [neg_zero, Real.exp_zero, mul_one, one_pow, div_one, iteratedDeriv_exp_eval] at hrec
  have hreal :
      ((∑ p : n.Partition,
        (partCountMultinomial p : ℚ) * (-1 : ℚ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 n, (1 : ℚ) / ((i !) : ℚ) ^ (p.parts.count i) : ℚ) : ℝ) =
        (((-1 : ℚ) ^ n / (n ! : ℚ) : ℚ) : ℝ) := by
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmul :
        (n ! : ℝ) *
          ∑ p : n.Partition,
            (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
              ∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i !) : ℝ) ^ (p.parts.count i) =
          (-1 : ℝ) ^ n := by
      convert hrec.symm using 3 with p
      simp only [div_pow, one_pow]
    have hdiv :
        ∑ p : n.Partition,
            (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
              ∏ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i !) : ℝ) ^ (p.parts.count i) =
          (-1 : ℝ) ^ n / (n ! : ℝ) :=
      (eq_div_iff hn_ne).mpr (by rw [mul_comm]; exact hmul)
    push_cast
    exact hdiv
  exact Rat.cast_injective hreal

/-- Alternating partition-multinomial identity in terms of `coeffQ`:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} q_k = \frac{(-1)^n}{n!}$. -/
theorem sum_partCountMultinomial_neg_one_pow_mul_coeffQ (n : ℕ) :
    (∑ p : n.Partition,
      (partCountMultinomial p : ℚ) * (-1 : ℚ) ^ p.parts.card * coeffQ p) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  simpa only [coeffQ_def] using sum_partCountMultinomial_neg_one_pow_mul_inv_factorial_pow n

/-- Signed partition-multinomial identity in terms of `coeffQBar`:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} \overline{q}_k = \frac{(-1)^n}{n!}$. -/
theorem sum_partCountMultinomial_mul_coeffQBar (n : ℕ) :
    (∑ p : n.Partition, (partCountMultinomial p : ℚ) * coeffQBar p) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  rw [← sum_partCountMultinomial_neg_one_pow_mul_coeffQ n]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeffQBar_eq_neg_one_pow_mul_coeffQ p, mul_assoc]

/-- Alternating part-count factorial partition identity:
$\sum_{p \vdash n} |p|! (-1)^{|p|} \prod_{i=1}^n \frac{1}{(i!)^{y_i} y_i!} = \frac{(-1)^n}{n!}$. -/
theorem sum_card_factorial_neg_one_pow_mul_inv_factorial_pow (n : ℕ) :
    (∑ p : n.Partition,
      (p.parts.card ! : ℚ) * (-1 : ℚ) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 n,
          (1 : ℚ) / (((i !) : ℚ) ^ (p.parts.count i) * ((p.parts.count i)! : ℚ))) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  rw [← sum_partCountMultinomial_neg_one_pow_mul_coeffQ n]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← coeffP_def, mul_right_comm (p.parts.card ! : ℚ),
    ← partCountMultinomial_mul_coeffQ_eq_card_factorial_mul_coeffP p, mul_right_comm]

/-- Alternating part-count factorial identity in terms of `coeffP`:
$\sum_{p \vdash n} |p|! (-1)^{|p|} p_k = \frac{(-1)^n}{n!}$. -/
theorem sum_card_factorial_neg_one_pow_mul_coeffP (n : ℕ) :
    (∑ p : n.Partition, (p.parts.card ! : ℚ) * (-1 : ℚ) ^ p.parts.card * coeffP p) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  simpa only [coeffP_def] using sum_card_factorial_neg_one_pow_mul_inv_factorial_pow n

/-- Signed part-count factorial identity in terms of `coeffPBar`:
$\sum_{p \vdash n} |p|! \overline{p}_k = \frac{(-1)^n}{n!}$. -/
theorem sum_card_factorial_mul_coeffPBar (n : ℕ) :
    (∑ p : n.Partition, (p.parts.card ! : ℚ) * coeffPBar p) =
      (-1 : ℚ) ^ n / (n ! : ℚ) := by
  rw [← sum_card_factorial_neg_one_pow_mul_coeffP n]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeffPBar_eq_neg_one_pow_mul_coeffP p, mul_assoc]

/-! ### Section 3: Binomial Reciprocal Partition Identities -/

/-- Binomial-weighted alternating partition-multinomial identity for `n : ℕ` and `1 ≤ m`:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} \prod_{i=1}^n \binom{m}{i}^{y_i} =
(-1)^n \binom{n + m - 1}{m - 1}$. -/
theorem sum_partCountMultinomial_neg_one_pow_mul_choose_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ p : n.Partition,
      (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 n, (m.choose i : ℤ) ^ (p.parts.count i)) =
      (-1 : ℤ) ^ n * ((n + m - 1).choose (m - 1) : ℤ) := by
  have hv : IteratedDifferentiableAt ℝ n (fun y : ℝ ↦ y ^ m) 1 :=
    iteratedDifferentiableAt_id.pow m
  have hv1 : (1 : ℝ) ^ m ≠ 0 := by simp
  have hrec := iteratedDeriv_one_div_eq_partition_sum hv hv1
  have hfun : (fun y : ℝ ↦ 1 / y ^ m) = fun y : ℝ ↦ y ^ (-(m : ℤ)) := by
    funext y
    rw [one_div, zpow_neg, zpow_natCast]
  rw [hfun, iteratedDeriv_neg_zpow_one hm] at hrec
  simp only [one_pow, div_one] at hrec
  have hreal :
      ((∑ p : n.Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 n, (m.choose i : ℤ) ^ (p.parts.count i) : ℤ) : ℝ) =
        (((-1 : ℤ) ^ n * ((n + m - 1).choose (m - 1) : ℤ) : ℤ) : ℝ) := by
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hprod_simp : ∀ p : n.Partition,
        ∏ i ∈ Finset.Icc 1 n,
            (iteratedDeriv i (fun y : ℝ ↦ y ^ m) 1 / (i ! : ℝ)) ^ (p.parts.count i) =
          ∏ i ∈ Finset.Icc 1 n, (m.choose i : ℝ) ^ (p.parts.count i) := by
      intro p
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [iteratedDeriv_pos_pow_one m i, mul_div_cancel_left₀ _ hi_ne]
    simp_rw [hprod_simp] at hrec
    have hmul :
        (n ! : ℝ) *
          ∑ p : n.Partition,
            (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
              ∏ i ∈ Finset.Icc 1 n, (m.choose i : ℝ) ^ (p.parts.count i) =
          (n ! : ℝ) * ((-1 : ℝ) ^ n * ((n + m - 1).choose (m - 1) : ℝ)) := by
      calc
        (n ! : ℝ) *
            ∑ p : n.Partition,
              (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
                ∏ i ∈ Finset.Icc 1 n, (m.choose i : ℝ) ^ (p.parts.count i)
            = (-1 : ℝ) ^ n * (n ! : ℝ) * ((n + m - 1).choose (m - 1) : ℝ) := hrec.symm
        _ = (n ! : ℝ) * ((-1 : ℝ) ^ n * ((n + m - 1).choose (m - 1) : ℝ)) := by ring
    push_cast
    exact mul_left_cancel₀ hn_ne hmul
  exact Int.cast_injective hreal

/-- Diagonal specialization `m = n` (`1 ≤ n`) of the binomial-weighted alternating partition
identity:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} \prod_{i=1}^n \binom{n}{i}^{y_i} =
(-1)^n \binom{2n - 1}{n - 1}$. -/
theorem sum_partCountMultinomial_neg_one_pow_mul_self_choose_pow {n : ℕ} (hn : 1 ≤ n) :
    (∑ p : n.Partition,
      (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 n, (n.choose i : ℤ) ^ (p.parts.count i)) =
      (-1 : ℤ) ^ n * ((2 * n - 1).choose (n - 1) : ℤ) := by
  simpa [two_mul] using sum_partCountMultinomial_neg_one_pow_mul_choose_pow n hn

/-! ### Section 4: Negative-Power Reciprocal and Alternating Multinomial Identities -/

/-- Multiset-binomial alternating partition-multinomial identity for `n : ℕ` and `1 ≤ m`:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|}
\prod_{i=1}^n \binom{i + m - 1}{m - 1}^{y_i} = (-1)^n \binom{m}{n}$. -/
theorem sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow (n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (∑ p : n.Partition,
      (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
        ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℤ) ^ (p.parts.count i)) =
      (-1 : ℤ) ^ n * (m.choose n : ℤ) := by
  have hv : IteratedDifferentiableAt ℝ n (fun y : ℝ ↦ y ^ (-(m : ℤ))) 1 :=
    iteratedDifferentiableAt_id.zpow one_ne_zero
  have hv1 : (1 : ℝ) ^ (-(m : ℤ)) ≠ 0 := by simp
  have hrec := iteratedDeriv_one_div_eq_partition_sum hv hv1
  have hfun : (fun y : ℝ ↦ 1 / y ^ (-(m : ℤ))) = fun y : ℝ ↦ y ^ (m : ℤ) := by
    funext y
    rw [one_div, zpow_neg, inv_inv]
  rw [hfun, iteratedDeriv_pos_zpow_one] at hrec
  simp only [one_zpow, one_pow, div_one] at hrec
  have hterm : ∀ p : n.Partition,
      ∏ i ∈ Finset.Icc 1 n,
          (iteratedDeriv i (fun y : ℝ ↦ y ^ (-(m : ℤ))) 1 / (i ! : ℝ)) ^ (p.parts.count i) =
        (-1 : ℝ) ^ n *
          ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i) := by
    intro p
    have heach :
        ∏ i ∈ Finset.Icc 1 n,
            (iteratedDeriv i (fun y : ℝ ↦ y ^ (-(m : ℤ))) 1 / (i ! : ℝ)) ^ (p.parts.count i) =
          ∏ i ∈ Finset.Icc 1 n,
            ((-1 : ℝ) ^ i) ^ (p.parts.count i) *
              ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [iteratedDeriv_neg_zpow_one hm, mul_assoc, mul_comm (i ! : ℝ), ← mul_assoc,
        mul_div_cancel_right₀ _ hi_ne, mul_pow]
    rw [heach, Finset.prod_mul_distrib]
    congr 1
    have hpow :
        ∏ i ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ i) ^ (p.parts.count i) =
          ∏ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (i * p.parts.count i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul]
    rw [hpow, Finset.prod_pow_eq_pow_sum, sum_Icc_mul_count p]
  simp_rw [hterm] at hrec
  have hreal :
      ((∑ p : n.Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℤ) ^ (p.parts.count i) : ℤ) : ℝ) =
        (((-1 : ℤ) ^ n * (m.choose n : ℤ) : ℤ) : ℝ) := by
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hmul_lhs :
        (n ! : ℝ) *
            ∑ p : n.Partition,
              (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
                ((-1 : ℝ) ^ n *
                  ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i)) =
          (-1 : ℝ) ^ n *
            ((n ! : ℝ) *
              ∑ p : n.Partition,
                (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
                  ∏ i ∈ Finset.Icc 1 n,
                    ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (p : n.Partition) _ ↦ ?_
      ring
    rw [hmul_lhs] at hrec
    have hmul :
        (n ! : ℝ) *
          ∑ p : n.Partition,
            (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
              ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i) =
          (n ! : ℝ) * ((-1 : ℝ) ^ n * (m.choose n : ℝ)) := by
      calc
        (n ! : ℝ) *
            ∑ p : n.Partition,
              (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
                ∏ i ∈ Finset.Icc 1 n, ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i)
            = (-1 : ℝ) ^ n *
                ((-1 : ℝ) ^ n *
                  ((n ! : ℝ) *
                    ∑ p : n.Partition,
                      (partCountMultinomial p : ℝ) * (-1 : ℝ) ^ p.parts.card *
                        ∏ i ∈ Finset.Icc 1 n,
                          ((i + m - 1).choose (m - 1) : ℝ) ^ (p.parts.count i))) := by
              rw [← mul_assoc, hsign, one_mul]
        _ = (-1 : ℝ) ^ n * ((n ! : ℝ) * (m.choose n : ℝ)) := by rw [← hrec]
        _ = (n ! : ℝ) * ((-1 : ℝ) ^ n * (m.choose n : ℝ)) := by ring
    push_cast
    exact mul_left_cancel₀ hn_ne hmul
  exact Int.cast_injective hreal

/-- Alternating sum over partitions of `n` of the part-multiplicity multinomial coefficients:
$\sum_{p \vdash n} \binom{|p|}{y_1, \dots, y_n} (-1)^{|p|} = (-1)^n \binom{1}{n}$. -/
theorem sum_partCountMultinomial_neg_one_pow (n : ℕ) :
    (∑ p : n.Partition, (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card) =
      (-1 : ℤ) ^ n * ((1 : ℕ).choose n : ℤ) := by
  simpa using sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow n (m := 1) le_rfl

/-- Piecewise evaluation of the alternating sum of partition multinomial coefficients:
`(-1)^n` for `n ≤ 1`, and `0` for `n ≥ 2`. -/
theorem sum_partCountMultinomial_neg_one_pow_eq_ite (n : ℕ) :
    (∑ p : n.Partition, (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card) =
      if n ≤ 1 then (-1 : ℤ) ^ n else 0 := by
  rw [sum_partCountMultinomial_neg_one_pow]
  split_ifs with hn
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl <;> simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-! ### Section 5: Concrete Intended-Domain Benchmark Witness -/

/-- Concrete intended-domain witness at `n = 4, m = 3` (over the five partitions of `4`:
`{4}`, `{3, 1}`, `{2, 2}`, `{2, 1, 1}`, `{1, 1, 1, 1}`): verifies the exact rational/integer
values of all five partition-identity families. -/
theorem partition_identities_four_witness :
    let p4 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {4} rfl
    let p31 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {3, 1} rfl
    let p22 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 2} rfl
    let p211 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 1, 1} rfl
    let p1111 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {1, 1, 1, 1} rfl
    ({p4, p31, p22, p211, p1111} : Finset (4 : ℕ).Partition).card = 5 ∧
      (∑ p : (4 : ℕ).Partition, (partCountMultinomial p : ℚ) * coeffQBar p) = 1 / 24 ∧
      (∑ p : (4 : ℕ).Partition, (p.parts.card ! : ℚ) * coeffPBar p) = 1 / 24 ∧
      (∑ p : (4 : ℕ).Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 4, ((3 : ℕ).choose i : ℤ) ^ (p.parts.count i)) = 15 ∧
      (∑ p : (4 : ℕ).Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 4, ((4 : ℕ).choose i : ℤ) ^ (p.parts.count i)) = 35 ∧
      (∑ p : (4 : ℕ).Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card *
          ∏ i ∈ Finset.Icc 1 4, ((i + 3 - 1).choose (3 - 1) : ℤ) ^ (p.parts.count i)) = 0 ∧
      (∑ p : (4 : ℕ).Partition,
        (partCountMultinomial p : ℤ) * (-1 : ℤ) ^ p.parts.card) = 0 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_partCountMultinomial_mul_coeffQBar 4]
    norm_num
  · rw [sum_card_factorial_mul_coeffPBar 4]
    norm_num
  · rw [sum_partCountMultinomial_neg_one_pow_mul_choose_pow 4 (by omega : 1 ≤ 3)]
    norm_num
    decide
  · rw [sum_partCountMultinomial_neg_one_pow_mul_self_choose_pow (by omega : 1 ≤ 4)]
    norm_num
    decide
  · rw [sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow 4 (by omega : 1 ≤ 3)]
    norm_num
  · rw [sum_partCountMultinomial_neg_one_pow_eq_ite 4]
    norm_num

end Papers.arxiv_2104_07024
