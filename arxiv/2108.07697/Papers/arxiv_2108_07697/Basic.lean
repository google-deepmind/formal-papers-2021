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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
public import «Papers».arxiv_2108_07697.Arithmetic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler Decomposition, Strict Ratio Lower Bound, and Ratio Chain

Euler's odd perfect number decomposition $m = q^k n^2$, the Descartes--Frenicle--Sorli
conjecture, the unconditional strict lower bound $q^k < \sigma_1(n^2)$, and the ratio chain
relating $\sigma_1(n^2)/q^k$ and $\gcd(n^2, \sigma_1(n^2))$.

## Main declarations

- Decomposition and conjecture: `IsOddPerfectDecomp`, `exists_isOddPerfectDecomp`,
  `DescartesFrenicleSorliConjecture`, `descartesFrenicleSorliConjecture_iff`.
- Structural and strict-ratio theorems: `IsOddPerfectDecomp.eq_eulerSpecialPrime`,
  `IsOddPerfectDecomp.k_lt_self`, `IsOddPerfectDecomp.sigma_one_mul_sigma_one_sq`,
  `IsOddPerfectDecomp.abundancyIndex_mul_eq_two`,
  `IsOddPerfectDecomp.prime_pow_dvd_sigma_one_sq`,
  `IsOddPerfectDecomp.prime_lt_sigma_one_sq_of_k_eq_one`,
  `IsOddPerfectDecomp.prime_pow_lt_sigma_one_sq`,
  `IsOddPerfectDecomp.one_lt_sigma_one_sq_div_prime_pow`,
  `IsOddPerfectDecomp.ratio_chain`.

## Source correspondence

- `main.tex` (`arXiv:2108.07697v2`), Section 1 (Introduction,
  lines 59--65), Section 3 (line 180, $\sigma(n^2)/q^k > 1$), and Section 3.2 (line 242, $k < m$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07697

open Finset Nat
open scoped ArithmeticFunction.sigma

section OddPerfectDecomposition

/-- Euler's canonical decomposition $m = q^k n^2$ of an odd perfect number with special prime
$q \equiv 1 \pmod 4$, exponent $k \equiv 1 \pmod 4$, and $\gcd(q, n) = 1$. -/
def IsOddPerfectDecomp (m q k n : ℕ) : Prop :=
  Odd m ∧ m.Perfect ∧ q.Prime ∧ q % 4 = 1 ∧ k % 4 = 1 ∧ q.Coprime n ∧ m = q ^ k * n ^ 2

/-- Every odd perfect number admits an `IsOddPerfectDecomp` representation. -/
theorem exists_isOddPerfectDecomp {m : ℕ} (ho : Odd m) (hp : m.Perfect) :
    ∃ q k n : ℕ, IsOddPerfectDecomp m q k n := by
  obtain ⟨q, k, n, hq, hq4, hk4, _, hcop, hm⟩ := hp.exists_eq_prime_pow_mul_sq_of_odd ho
  exact ⟨q, k, n, ho, hp, hq, hq4, hk4, hcop, hm⟩

/-- The Descartes--Frenicle--Sorli conjecture asserting that $k = 1$ in every Euler decomposition
$m = q^k n^2$ of an odd perfect number. -/
def DescartesFrenicleSorliConjecture : Prop :=
  ∀ m q k n : ℕ, IsOddPerfectDecomp m q k n → k = 1

/-- Definitional characterization of `DescartesFrenicleSorliConjecture`. -/
theorem descartesFrenicleSorliConjecture_iff :
    DescartesFrenicleSorliConjecture ↔ ∀ m q k n : ℕ, IsOddPerfectDecomp m q k n → k = 1 :=
  Iff.rfl

namespace IsOddPerfectDecomp

variable {m q k n : ℕ}

/-- The special prime $q$ satisfies $5 \le q$. -/
theorem five_le_q (h : IsOddPerfectDecomp m q k n) : 5 ≤ q :=
  h.2.2.1.five_le_of_mod_four_eq_one h.2.2.2.1

/-- The exponent $k$ satisfies $1 \le k$. -/
theorem one_le_k (h : IsOddPerfectDecomp m q k n) : 1 ≤ k := by
  have := h.2.2.2.2.1; omega

/-- The exponent $k$ is odd. -/
theorem odd_k (h : IsOddPerfectDecomp m q k n) : Odd k := by
  rw [Nat.odd_iff]; have := h.2.2.2.2.1; omega

/-- If $k \ne 1$, then $5 \le k$. -/
theorem five_le_k_of_ne_one (h : IsOddPerfectDecomp m q k n) (hk : k ≠ 1) : 5 ≤ k := by
  have := h.2.2.2.2.1; omega

/-- $n \ne 0$. -/
theorem n_ne_zero (h : IsOddPerfectDecomp m q k n) : n ≠ 0 :=
  Nat.ne_zero_of_prime_of_coprime h.2.2.1 h.2.2.2.2.2.1

/-- $n$ is odd. -/
theorem odd_n (h : IsOddPerfectDecomp m q k n) : Odd n :=
  Nat.odd_of_odd_eq_pow_mul_sq h.1 h.2.2.2.2.2.2

/-- $3 \le n$. -/
theorem three_le_n (h : IsOddPerfectDecomp m q k n) : 3 ≤ n := by
  have hn0 : n ≠ 0 := h.n_ne_zero
  have hodd : n % 2 = 1 := Nat.odd_iff.mp h.odd_n
  have hne1 : n ≠ 1 := by
    rintro rfl
    have hm_eq : m = q ^ k := by simpa using h.2.2.2.2.2.2
    have hdef : σ 1 (q ^ k) < 2 * q ^ k :=
      Nat.deficient_iff_sigma_one_lt_two_mul.mp (h.2.2.1.deficient_pow (m := k))
    have hperf : σ 1 (q ^ k) = 2 * q ^ k := hm_eq ▸ h.2.1.sigma_one_eq_two_mul
    omega
  omega

/-- Identification of $q$ and $k$ with `m.eulerSpecialPrime` and `m.factorization q`. -/
theorem eq_eulerSpecialPrime (h : IsOddPerfectDecomp m q k n) :
    q = m.eulerSpecialPrime ∧ m.factorization q = k := by
  have hfac : m.factorization q = k :=
    Nat.factorization_eq_of_eq_prime_pow_mul_sq h.2.2.1 h.2.2.2.2.2.1 h.n_ne_zero h.2.2.2.2.2.2
  have hod : Odd (m.factorization q) := hfac ▸ h.odd_k
  exact ⟨(h.2.1.eq_eulerSpecialPrime_iff h.1).mpr hod, hfac⟩

/-- Trivial upper bound $k < m = q^k n^2$. -/
theorem k_lt_self (h : IsOddPerfectDecomp m q k n) : k < m := by
  have hq : 5 ≤ q := h.five_le_q
  have hn : 3 ≤ n := h.three_le_n
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have h2_lt_q : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left (by omega) k
  have hqk_le_m : q ^ k ≤ q ^ k * n ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  rw [h.2.2.2.2.2.2]
  omega

/-- Multiplicative splitting $\sigma_1(q^k)\sigma_1(n^2) = 2 q^k n^2$. -/
theorem sigma_one_mul_sigma_one_sq (h : IsOddPerfectDecomp m q k n) :
    σ 1 (q ^ k) * σ 1 (n ^ 2) = 2 * (q ^ k * n ^ 2) := by
  rw [← (h.2.2.2.2.2.1.pow k 2).sigma_one_mul, ← h.2.2.2.2.2.2, h.2.1.sigma_one_eq_two_mul]

/-- Abundancy product $I(q^k) I(n^2) = 2$ in $\mathbb{Q}$. -/
theorem abundancyIndex_mul_eq_two (h : IsOddPerfectDecomp m q k n) :
    (q ^ k).abundancyIndex * (n ^ 2).abundancyIndex = 2 := by
  rw [← (h.2.2.2.2.2.1.pow k 2).abundancyIndex_mul, ← h.2.2.2.2.2.2, h.2.1.abundancyIndex_eq_two]

/-- Real abundancy product $(I(q^k) : \mathbb{R}) (I(n^2) : \mathbb{R}) = 2$. -/
theorem cast_abundancyIndex_mul_eq_two (h : IsOddPerfectDecomp m q k n) :
    ((q ^ k).abundancyIndex : ℝ) * ((n ^ 2).abundancyIndex : ℝ) = 2 := by
  exact_mod_cast h.abundancyIndex_mul_eq_two

/-- Exact divisibility $q^k \mid \sigma_1(n^2)$. -/
theorem prime_pow_dvd_sigma_one_sq (h : IsOddPerfectDecomp m q k n) :
    q ^ k ∣ σ 1 (n ^ 2) :=
  h.2.1.prime_pow_dvd_sigma_one_sq_of_eq_prime_pow_mul_sq h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

/-- Lower bound $q^k \le \sigma_1(n^2)$. -/
theorem prime_pow_le_sigma_one_sq (h : IsOddPerfectDecomp m q k n) :
    q ^ k ≤ σ 1 (n ^ 2) :=
  Nat.le_of_dvd (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 h.n_ne_zero))
    h.prime_pow_dvd_sigma_one_sq

/-- Ratio lower bound $1 \le \sigma_1(n^2)/q^k$. -/
theorem one_le_sigma_one_sq_div_prime_pow (h : IsOddPerfectDecomp m q k n) :
    (1 : ℝ) ≤ (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ) := by
  have hqk0 : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr h.2.2.1.pos) k
  rw [le_div_iff₀ hqk0, one_mul]
  have hcast : ((q ^ k : ℕ) : ℝ) ≤ (σ 1 (n ^ 2) : ℝ) :=
    Nat.cast_le.mpr h.prime_pow_le_sigma_one_sq
  push_cast at hcast
  exact hcast

/-- When $k = 1$, $q < \sigma_1(n^2)$ holds unconditionally because $n^2$ has at least two
distinct prime factors while $q$ is prime. -/
theorem prime_lt_sigma_one_sq_of_k_eq_one (h : IsOddPerfectDecomp m q k n) (hk : k = 1) :
    q < σ 1 (n ^ 2) := by
  have hle : q ≤ σ 1 (n ^ 2) := by simpa [hk] using h.prime_pow_le_sigma_one_sq
  refine lt_of_le_of_ne hle (fun heq ↦ ?_)
  have h3 : 3 ≤ m.primeFactors.card :=
    Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex h.1
      (by rw [h.2.1.abundancyIndex_eq_two])
  have hcard : m.primeFactors.card = n.primeFactors.card + 1 :=
    Nat.card_primeFactors_of_eq_prime_pow_mul_sq h.2.2.1 h.2.2.2.2.2.1 (by omega) h.2.2.2.2.2.2
  have h2 : 2 ≤ n.primeFactors.card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
  have hpr₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
  have hpr₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
  have hcop₁₂ : (p₁ ^ (2 * n.factorization p₁)).Coprime (p₂ ^ (2 * n.factorization p₂)) :=
    (hpr₁.coprime_iff_not_dvd.mpr fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).mp hd)).pow
      _ _
  have hdvd_n2 : p₁ ^ (2 * n.factorization p₁) * p₂ ^ (2 * n.factorization p₂) ∣ n ^ 2 := by
    have h1 : p₁ ^ (2 * n.factorization p₁) ∣ n ^ 2 := by
      rw [Nat.mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p₁) 2
    have h2' : p₂ ^ (2 * n.factorization p₂) ∣ n ^ 2 := by
      rw [Nat.mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p₂) 2
    exact hcop₁₂.mul_dvd_of_dvd_of_dvd h1 h2'
  have hdvd_sig : σ 1 (p₁ ^ (2 * n.factorization p₁)) * σ 1 (p₂ ^ (2 * n.factorization p₂)) ∣
      σ 1 (n ^ 2) := by
    rw [← hcop₁₂.sigma_one_mul]
    obtain ⟨c, hc⟩ := hdvd_n2
    rw [hc]
    have hpos_c : 0 < c := by
      by_contra! hc0
      rw [Nat.le_zero.mp hc0, mul_zero] at hc
      exact pow_ne_zero 2 h.n_ne_zero hc
    have hcop_c : (p₁ ^ (2 * n.factorization p₁) * p₂ ^ (2 * n.factorization p₂)).Coprime c := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.pow_left _ (hpr₁.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
        have hf_eq : (n ^ 2).factorization p₁ =
            (p₁ ^ (2 * n.factorization p₁) * p₂ ^ (2 * n.factorization p₂) * c).factorization p₁ :=
          congr_arg (fun t ↦ t.factorization p₁) hc
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hpr₁.ne_zero)
            (pow_ne_zero _ hpr₂.ne_zero)) hpos_c.ne',
          Nat.factorization_mul (pow_ne_zero _ hpr₁.ne_zero) (pow_ne_zero _ hpr₂.ne_zero),
          Finsupp.add_apply, Finsupp.add_apply, hpr₁.factorization_pow, Finsupp.single_eq_same,
          hpr₂.factorization_pow, Finsupp.single_eq_of_ne hne, add_zero] at hf_eq
        have := hpr₁.factorization_pos_of_dvd hpos_c.ne' hd
        omega
      · refine Nat.Coprime.pow_left _ (hpr₂.coprime_iff_not_dvd.mpr fun hd ↦ ?_)
        have hf_eq : (n ^ 2).factorization p₂ =
            (p₁ ^ (2 * n.factorization p₁) * p₂ ^ (2 * n.factorization p₂) * c).factorization p₂ :=
          congr_arg (fun t ↦ t.factorization p₂) hc
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hpr₁.ne_zero)
            (pow_ne_zero _ hpr₂.ne_zero)) hpos_c.ne',
          Nat.factorization_mul (pow_ne_zero _ hpr₁.ne_zero) (pow_ne_zero _ hpr₂.ne_zero),
          Finsupp.add_apply, Finsupp.add_apply, hpr₁.factorization_pow,
          Finsupp.single_eq_of_ne hne.symm, hpr₂.factorization_pow, Finsupp.single_eq_same,
          zero_add] at hf_eq
        have := hpr₂.factorization_pos_of_dvd hpos_c.ne' hd
        omega
    rw [hcop_c.sigma_one_mul]
    exact dvd_mul_right _ _
  rw [← heq] at hdvd_sig
  have hgt1_a : 1 < σ 1 (p₁ ^ (2 * n.factorization p₁)) := by
    have ha : 1 ≤ n.factorization p₁ := hpr₁.factorization_pos_of_dvd h.n_ne_zero
      (Nat.dvd_of_mem_primeFactors hp₁)
    have hp1_dvd : p₁ ∣ p₁ ^ (2 * n.factorization p₁) := dvd_pow_self p₁ (by omega)
    have hle1 : p₁ ≤ σ 1 (p₁ ^ (2 * n.factorization p₁)) :=
      (Nat.le_of_dvd (pow_pos hpr₁.pos _) hp1_dvd).trans
        (self_le_sigma_one (pow_pos hpr₁.pos _))
    have := hpr₁.two_le; omega
  have hgt1_b : 1 < σ 1 (p₂ ^ (2 * n.factorization p₂)) := by
    have hb : 1 ≤ n.factorization p₂ := hpr₂.factorization_pos_of_dvd h.n_ne_zero
      (Nat.dvd_of_mem_primeFactors hp₂)
    have hp2_dvd : p₂ ∣ p₂ ^ (2 * n.factorization p₂) := dvd_pow_self p₂ (by omega)
    have hle2 : p₂ ≤ σ 1 (p₂ ^ (2 * n.factorization p₂)) :=
      (Nat.le_of_dvd (pow_pos hpr₂.pos _) hp2_dvd).trans
        (self_le_sigma_one (pow_pos hpr₂.pos _))
    have := hpr₂.two_le; omega
  rcases h.2.2.1.eq_one_or_self_of_dvd _ (dvd_trans (dvd_mul_right _ _) hdvd_sig) with h1 | hself
  · omega
  · have hmul_le : σ 1 (p₁ ^ (2 * n.factorization p₁)) * σ 1 (p₂ ^ (2 * n.factorization p₂)) ≤ q :=
      Nat.le_of_dvd h.2.2.1.pos hdvd_sig
    rw [hself] at hmul_le
    nlinarith

/-- Unconditional strict lower bound $q^k < \sigma_1(n^2)$ for every odd perfect number
$m = q^k n^2$ with special prime $q$ (Dris 2012). For $k \ge 5$, if
$\sigma_1(n^2) = q^k$ then $n^2 = S \cdot T$ with $S = (q^r - 1)/(q - 1)$ coprime to
$T = (q^r + 1)/2$ ($r = (k+1)/2$), forcing $\sigma_1(S) = q^c$ to satisfy both $r \le c$ and
$(q - 1) q^c < 2 (q^r - 1)$. -/
theorem prime_pow_lt_sigma_one_sq (h : IsOddPerfectDecomp m q k n) :
    q ^ k < σ 1 (n ^ 2) := by
  by_cases hk1 : k = 1
  · simpa [hk1] using h.prime_lt_sigma_one_sq_of_k_eq_one hk1
  · refine lt_of_le_of_ne h.prime_pow_le_sigma_one_sq fun heq ↦ ?_
    have hk5 : 5 ≤ k := h.five_le_k_of_ne_one hk1
    have hk_mod : k % 4 = 1 := h.2.2.2.2.1
    set r := (k + 1) / 2
    have hkr : k + 1 = 2 * r := by dsimp [r]; omega
    have hr3 : 3 ≤ r := by dsimp [r]; omega
    have hr_odd : r % 2 = 1 := by dsimp [r]; omega
    have hq_pr : q.Prime := h.2.2.1
    have hq5 : 5 ≤ q := h.five_le_q
    have hq4 : q % 4 = 1 := h.2.2.2.1
    have hqk_pos : 0 < q ^ k := pow_pos hq_pr.pos k
    have hsig_qk : σ 1 (q ^ k) = 2 * n ^ 2 := by
      have hmul := h.sigma_one_mul_sigma_one_sq
      rw [heq.symm] at hmul
      exact Nat.eq_of_mul_eq_mul_right hqk_pos (by linarith)
    have hgeom_full : q ^ (k + 1) - 1 = 2 * (q - 1) * n ^ 2 := by
      have h1 := Nat.mul_pred_sigma_one_prime_pow hq_pr k
      rw [hsig_qk] at h1
      linarith
    set S := ∑ i ∈ Finset.range r, q ^ i
    have hS_mul : (q - 1) * S = q ^ r - 1 := by
      dsimp [S]
      rw [mul_comm]
      exact geom_sum_mul_of_one_le (by omega) r
    have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q hq_pr.pos
    have hdiff_sq : (q ^ r - 1) * (q ^ r + 1) = q ^ (k + 1) - 1 := by
      have hp : q ^ (k + 1) = (q ^ r) ^ 2 := by
        rw [hkr, mul_comm, pow_mul]
      have hsq_ge : 1 ≤ (q ^ r) ^ 2 := one_le_pow₀ hqr_pos
      rw [hp]
      zify [hqr_pos, hsq_ge]
      ring
    have hST_full : S * (q ^ r + 1) = 2 * n ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
      calc (q - 1) * (S * (q ^ r + 1)) = ((q - 1) * S) * (q ^ r + 1) := by ring
        _ = (q ^ r - 1) * (q ^ r + 1) := by rw [hS_mul]
        _ = q ^ (k + 1) - 1 := hdiff_sq
        _ = (q - 1) * (2 * n ^ 2) := by rw [hgeom_full]; ring
    have hqr_odd : q ^ r % 2 = 1 := by
      have hq_odd : Odd q := by rw [Nat.odd_iff]; omega
      exact Nat.odd_iff.mp hq_odd.pow
    set T := (q ^ r + 1) / 2
    have hT2 : q ^ r + 1 = 2 * T := by dsimp [T]; omega
    have hST : S * T = n ^ 2 := by
      rw [hT2] at hST_full
      linarith
    have hS_odd : Odd S := by
      dsimp [S]
      have hq_odd : Odd q := by rw [Nat.odd_iff]; omega
      rw [Nat.odd_iff, Finset.sum_nat_mod]
      have hcongr : ∑ i ∈ Finset.range r, q ^ i % 2 = ∑ _ ∈ Finset.range r, 1 :=
        Finset.sum_congr rfl fun i _ ↦ Nat.odd_iff.mp (hq_odd.pow (n := i))
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact hr_odd
    have hcop_ST : S.Coprime T := by
      set g := Nat.gcd S T
      have hgS : g ∣ S := Nat.gcd_dvd_left S T
      have hgT : g ∣ T := Nat.gcd_dvd_right S T
      have hg_sub : g ∣ q ^ r - 1 := dvd_trans hgS ⟨q - 1, by rw [mul_comm, hS_mul]⟩
      have hg_add : g ∣ q ^ r + 1 := dvd_trans hgT ⟨2, by rw [mul_comm, hT2]⟩
      have hg2 : g ∣ 2 := by
        have hsub_eq : (q ^ r + 1) - (q ^ r - 1) = 2 := by omega
        simpa [hsub_eq] using Nat.dvd_sub hg_add hg_sub
      have hg_odd : g % 2 = 1 := Nat.odd_iff.mp (hS_odd.of_dvd_nat hgS)
      have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
      change g = 1
      omega
    have hsig_S_dvd : σ 1 S ∣ q ^ k := by
      rw [heq, ← hST, hcop_ST.sigma_one_mul]
      exact dvd_mul_right _ _
    obtain ⟨c, -, hsig_S⟩ := (Nat.dvd_prime_pow hq_pr).mp hsig_S_dvd
    have hpow_lt_S : q ^ (r - 1) < S := by
      have hsplit : S = (∑ i ∈ Finset.range (r - 1), q ^ i) + q ^ (r - 1) := by
        dsimp [S]
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ r)).symm
        conv_lhs => rw [hr_eq, Finset.sum_range_succ]
      have h0_mem : 0 ∈ Finset.range (r - 1) := Finset.mem_range.mpr (by omega)
      have h1_le : 1 ≤ ∑ i ∈ Finset.range (r - 1), q ^ i := by
        simpa using Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0_mem
      omega
    have hS_gt1 : 1 < S := by
      have h1_le : 1 ≤ q ^ (r - 1) := Nat.one_le_pow (r - 1) q hq_pr.pos
      omega
    have hS_lt_sig : S < σ 1 S := by
      rw [ArithmeticFunction.sigma_one_apply]
      have hsub : ({1, S} : Finset ℕ) ⊆ S.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.one_mem_divisors.mpr (by omega)
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      have hsum : 1 + S ≤ ∑ d ∈ S.divisors, d := by
        simpa [Finset.sum_pair (by omega : (1 : ℕ) ≠ S)] using
          Finset.sum_le_sum_of_subset (f := id) hsub
      omega
    have hr_le_c : r ≤ c := by
      have hpow_lt : q ^ (r - 1) < q ^ c := by omega
      have hr1_lt : r - 1 < c := (Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hpow_lt
      omega
    have hn2_pos : 0 < n ^ 2 := pow_pos (by have := h.three_le_n; omega) 2
    have hT_pos : 0 < T := by
      by_contra! hT0
      have : T = 0 := by omega
      rw [this, mul_zero] at hST
      omega
    have hS_le_n2 : S ≤ n ^ 2 := by
      calc S ≤ S * T := Nat.le_mul_of_pos_right S hT_pos
        _ = n ^ 2 := hST
    have hqk_gt1 : 1 < q ^ k := one_lt_pow₀ (by omega) (by omega)
    have hS_mem : S ∈ m.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨dvd_trans ⟨T, hST.symm⟩ ?_, ?_⟩
      · exact ⟨q ^ k, by rw [h.2.2.2.2.2.2, mul_comm]⟩
      · calc S ≤ n ^ 2 := hS_le_n2
          _ < q ^ k * n ^ 2 := lt_mul_of_one_lt_left hn2_pos hqk_gt1
          _ = m := h.2.2.2.2.2.2.symm
    have hS_defic : σ 1 S < 2 * S :=
      Nat.deficient_iff_sigma_one_lt_two_mul.mp (h.2.1.deficient_of_mem_properDivisors hS_mem)
    have h4qc_lt : 4 * q ^ c < 2 * q ^ r := by
      calc 4 * q ^ c ≤ (q - 1) * q ^ c := Nat.mul_le_mul_right _ (by omega)
        _ = (q - 1) * σ 1 S := by rw [hsig_S]
        _ < (q - 1) * (2 * S) := Nat.mul_lt_mul_of_pos_left hS_defic (by omega)
        _ = 2 * ((q - 1) * S) := by ring
        _ = 2 * (q ^ r - 1) := by rw [hS_mul]
        _ < 2 * q ^ r := by omega
    have hqr_le_qc : q ^ r ≤ q ^ c := Nat.pow_le_pow_right hq_pr.pos hr_le_c
    have hqc_pos : 0 < q ^ c := pow_pos hq_pr.pos c
    omega

/-- Unconditional strict ratio lower bound $1 < \sigma_1(n^2) / q^k$ for every odd perfect
number $m = q^k n^2$. -/
theorem one_lt_sigma_one_sq_div_prime_pow (h : IsOddPerfectDecomp m q k n) :
    (1 : ℝ) < (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ) := by
  have hqk0 : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr h.2.2.1.pos) k
  rw [lt_div_iff₀ hqk0, one_mul]
  have hcast : ((q ^ k : ℕ) : ℝ) < (σ 1 (n ^ 2) : ℝ) :=
    Nat.cast_lt.mpr h.prime_pow_lt_sigma_one_sq
  push_cast at hcast
  exact hcast

/-- Integer quotient identity $\sigma_1(n^2) = \gcd(n^2, \sigma_1(n^2)) \cdot q^k$. -/
theorem sigma_one_sq_eq_gcd_mul_prime_pow (h : IsOddPerfectDecomp m q k n) :
    σ 1 (n ^ 2) = Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * q ^ k := by
  obtain ⟨d, hd⟩ := h.prime_pow_dvd_sigma_one_sq
  have hsig_eq : σ 1 (q ^ k) * (q ^ k * d) = 2 * (q ^ k * n ^ 2) := by
    rw [← hd]; exact h.sigma_one_mul_sigma_one_sq
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k h.2.2.1.ne_zero
  have h2n2 : 2 * n ^ 2 = d * σ 1 (q ^ k) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hqk0)
    linarith [show q ^ k * (2 * n ^ 2) = 2 * (q ^ k * n ^ 2) by ring,
      show q ^ k * (d * σ 1 (q ^ k)) = σ 1 (q ^ k) * (q ^ k * d) by ring]
  have hodd_sig : Odd (σ 1 (n ^ 2)) := by
    have hsq : n ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) :=
      Nat.sq_eq_prod_primeFactors_pow h.n_ne_zero
    rw [hsq, Nat.sigma_one_prod_prime_pow (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)]
    exact Nat.odd_finset_prod fun p hp ↦
      Nat.odd_sigma_one_prime_pow_of_even (Nat.prime_of_mem_primeFactors hp)
        (h.odd_n.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) (even_two_mul _)
  have hg_2n2 : Nat.gcd (2 * n ^ 2) (σ 1 (n ^ 2)) = d := by
    rw [h2n2, hd, mul_comm (q ^ k) d, Nat.gcd_mul_left]
    have hcop : (σ 1 (q ^ k)).Coprime (q ^ k) :=
      ((h.2.2.1.coprime_sigma_one_pow k).pow_left k).symm
    rw [hcop.gcd_eq_one, mul_one]
  have hg_n2 : Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) = d := by
    have hcop2 : Nat.Coprime 2 (σ 1 (n ^ 2)) := Nat.coprime_two_left.mpr hodd_sig
    rw [← hg_2n2]
    exact (hcop2.gcd_mul_left_cancel (n ^ 2)).symm
  conv_lhs => rw [hd]
  rw [hg_n2, mul_comm]

/-- Integer quotient identity $2 n^2 = \gcd(n^2, \sigma_1(n^2)) \cdot \sigma_1(q^k)$. -/
theorem two_mul_sq_eq_gcd_mul_sigma_one_prime_pow (h : IsOddPerfectDecomp m q k n) :
    2 * n ^ 2 = Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * σ 1 (q ^ k) := by
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k h.2.2.1.ne_zero
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hqk0)
  calc q ^ k * (2 * n ^ 2) = 2 * (q ^ k * n ^ 2) := by ring
    _ = σ 1 (q ^ k) * σ 1 (n ^ 2) := h.sigma_one_mul_sigma_one_sq.symm
    _ = σ 1 (q ^ k) * (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * q ^ k) := by
        conv_lhs => rw [h.sigma_one_sq_eq_gcd_mul_prime_pow]
    _ = q ^ k * (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * σ 1 (q ^ k)) := by ring

/-- Integer deficiency identity $D(n^2) = \gcd(n^2, \sigma_1(n^2)) \cdot s(q^k)$. -/
theorem deficiency_sq_eq_gcd_mul_aliquotSum_prime_pow (h : IsOddPerfectDecomp m q k n) :
    deficiency (n ^ 2) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (aliquotSum (q ^ k) : ℤ) := by
  have h2n2 : (2 * (n ^ 2 : ℤ)) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (σ 1 (q ^ k) : ℤ) := by
    exact_mod_cast h.two_mul_sq_eq_gcd_mul_sigma_one_prime_pow
  have hsig_n2 : (σ 1 (n ^ 2) : ℤ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * ((q ^ k : ℕ) : ℤ) := by
    exact_mod_cast h.sigma_one_sq_eq_gcd_mul_prime_pow
  rw [deficiency_def, Nat.cast_pow, h2n2, hsig_n2,
    cast_aliquotSum_int (pow_pos h.2.2.1.pos k), Nat.cast_pow]
  ring

/-- Integer aliquot-sum identity $2 s(n^2) = \gcd(n^2, \sigma_1(n^2)) \cdot D(q^k)$. -/
theorem two_mul_aliquotSum_sq_eq_gcd_mul_deficiency_prime_pow (h : IsOddPerfectDecomp m q k n) :
    2 * (aliquotSum (n ^ 2) : ℤ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * deficiency (q ^ k) := by
  have h2n2 : 2 * (n : ℤ) ^ 2 =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (σ 1 (q ^ k) : ℤ) := by
    have hcast : ((2 * n ^ 2 : ℕ) : ℤ) =
        ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * σ 1 (q ^ k) : ℕ) : ℤ) := by
      exact_mod_cast h.two_mul_sq_eq_gcd_mul_sigma_one_prime_pow
    push_cast at hcast; exact hcast
  have hsig_n2 : (σ 1 (n ^ 2) : ℤ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (q : ℤ) ^ k := by
    have hcast : ((σ 1 (n ^ 2) : ℕ) : ℤ) =
        ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * q ^ k : ℕ) : ℤ) := by
      exact_mod_cast h.sigma_one_sq_eq_gcd_mul_prime_pow
    push_cast at hcast; exact hcast
  rw [cast_aliquotSum_int (pow_pos (by have := h.three_le_n; omega) 2),
    deficiency_def, Nat.cast_pow, Nat.cast_pow]
  linarith [show 2 * ((σ 1 (n ^ 2) : ℤ) - (n : ℤ) ^ 2) =
      2 * (σ 1 (n ^ 2) : ℤ) - 2 * (n : ℤ) ^ 2 by ring,
    show (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (2 * (q : ℤ) ^ k - (σ 1 (q ^ k) : ℤ)) =
      2 * ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (q : ℤ) ^ k) -
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℤ) * (σ 1 (q ^ k) : ℤ) by ring]

/-- Ratio chain in $\mathbb{R}$ for $m = q^k n^2$:
$$\frac{\sigma_1(n^2)}{q^k} = \frac{2 n^2}{\sigma_1(q^k)} = \gcd(n^2, \sigma_1(n^2)) =
\frac{D(n^2)}{s(q^k)} = \frac{2 s(n^2)}{D(q^k)}.$$ -/
theorem ratio_chain (h : IsOddPerfectDecomp m q k n) :
    (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ) = (2 * (n : ℝ) ^ 2) / (σ 1 (q ^ k) : ℝ) ∧
    (2 * (n : ℝ) ^ 2) / (σ 1 (q ^ k) : ℝ) = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) ∧
    (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) =
      (deficiency (n ^ 2) : ℝ) / (aliquotSum (q ^ k) : ℝ) ∧
    (deficiency (n ^ 2) : ℝ) / (aliquotSum (q ^ k) : ℝ) =
      (2 * (aliquotSum (n ^ 2) : ℝ)) / (deficiency (q ^ k) : ℝ) := by
  have hqk0 : (q ^ k : ℝ) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr h.2.2.1.ne_zero)
  have hsig_qk0 : (σ 1 (q ^ k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero k h.2.2.1.ne_zero)).ne'
  have hq_ge5 : (5 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr h.five_le_q
  have hqk_gt1 : (1 : ℝ) < (q : ℝ) ^ k :=
    one_lt_pow₀ (by linarith) (by have := h.one_le_k; omega)
  have hsqk0 : (aliquotSum (q ^ k) : ℝ) ≠ 0 := by
    rw [cast_aliquotSum_prime_pow h.2.2.1 k]
    have hnum : (0 : ℝ) < (q : ℝ) ^ k - 1 := by linarith
    have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    exact (div_pos hnum hden).ne'
  have hdqk0 : (deficiency (q ^ k) : ℝ) ≠ 0 := by
    rw [cast_deficiency_prime_pow h.2.2.1 k]
    have hnum : (0 : ℝ) < (q : ℝ) ^ (k + 1) - 2 * (q : ℝ) ^ k + 1 := by
      have : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ k * (q : ℝ) := pow_succ (q : ℝ) k
      nlinarith
    have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    exact (div_pos hnum hden).ne'
  have e1 : (σ 1 (n ^ 2) : ℝ) = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) * (q ^ k : ℝ) := by
    exact_mod_cast h.sigma_one_sq_eq_gcd_mul_prime_pow
  have e2 : 2 * (n : ℝ) ^ 2 = (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) * (σ 1 (q ^ k) : ℝ) := by
    have hcast : ((2 * n ^ 2 : ℕ) : ℝ) =
        ((Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) * σ 1 (q ^ k) : ℕ) : ℝ) := by
      exact_mod_cast h.two_mul_sq_eq_gcd_mul_sigma_one_prime_pow
    push_cast at hcast; exact hcast
  have e3 : (deficiency (n ^ 2) : ℝ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) * (aliquotSum (q ^ k) : ℝ) := by
    exact_mod_cast h.deficiency_sq_eq_gcd_mul_aliquotSum_prime_pow
  have e4 : 2 * (aliquotSum (n ^ 2) : ℝ) =
      (Nat.gcd (n ^ 2) (σ 1 (n ^ 2)) : ℝ) * (deficiency (q ^ k) : ℝ) := by
    exact_mod_cast h.two_mul_aliquotSum_sq_eq_gcd_mul_deficiency_prime_pow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_div_iff hqk0 hsig_qk0, e1, e2]; ring
  · rw [div_eq_iff hsig_qk0, e2]
  · rw [eq_div_iff hsqk0, e3]
  · rw [div_eq_div_iff hsqk0 hdqk0, e3, e4]; ring

end IsOddPerfectDecomp

end OddPerfectDecomposition

end Papers.arxiv_2108_07697

end
