module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bodiu, "A note on some properties of
   the $\lambda$-Polynomial", arXiv:2110.05194 (v2), https://arxiv.org/abs/2110.05194. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2110_05194.LambdaPoly

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Prime Divisors and Congruence Properties of the $\lambda$-Polynomial (`arXiv:2110.05194`)

Formalizes Lemma 2.11 through Lemma 2.17 (including Remark 2.13) of David Bodiu,
*A note on some properties of the $\lambda$-Polynomial* (`arXiv:2110.05194v2`).

## Main declarations

- `Papers.arxiv_2110_05194.zmod_existsUnique_pow_eq`: if $p$ is prime and $\gcd(m, p - 1) = 1$
  with $m > 0$, then every element of $\mathbb{Z}/p\mathbb{Z}$ has a unique $m$-th root.
- `Papers.arxiv_2110_05194.prime_dvd_lambdaPoly_modEq_one`: if $a, b \in \mathbb{Z}$ are
  coprime, $n$ is an odd prime, and $p \neq n$ is a prime dividing $\lambda_n(a, b)$, then
  $p \equiv 1 \pmod n$.
- `Papers.arxiv_2110_05194.noncoprime_lambdaPoly_factors_modEq_one`: cluster decomposition of
  $\lambda_n(a, b)$ when $a, b$ are not coprime (Remark 2.13).
- `Papers.arxiv_2110_05194.prime_dvd_lambdaPoly_gt`: every prime divisor $p \neq n$ of
  $\lambda_n(a, b)$ satisfies $p > n$ when $\gcd(a, b) = 1$.
- `Papers.arxiv_2110_05194.odd_lambdaPoly`: $\lambda_n(a, b)$ is odd when $\gcd(a, b) = 1$
  and $n$ is an odd prime.
- `Papers.arxiv_2110_05194.lambdaPoly_modEq_one_of_isCoprime`: if $\gcd(a, b) = 1$ and
  $n \nmid \lambda_n(a, b)$, then $\lambda_n(a, b) \equiv 1 \pmod n$.
- `Papers.arxiv_2110_05194.lambdaPoly_modEq_one`: for arbitrary $a, b \in \mathbb{Z}$ and an
  odd prime $n$, if $n \nmid \lambda_n(a, b)$, then $\lambda_n(a, b) \equiv 1 \pmod n$.

## Source correspondence

- `sample.tex:149` (Lemma 2.11) →
  `Papers.arxiv_2110_05194.zmod_existsUnique_pow_eq`
- `sample.tex:152` (Theorem 2.12) →
  `Papers.arxiv_2110_05194.prime_dvd_lambdaPoly_modEq_one`
- `sample.tex:157` (Remark 2.13) →
  `Papers.arxiv_2110_05194.noncoprime_lambdaPoly_factors_modEq_one`
- `sample.tex:159` (Corollary 2.14) →
  `Papers.arxiv_2110_05194.prime_dvd_lambdaPoly_gt`
- `sample.tex:164` (Corollary 2.15) →
  `Papers.arxiv_2110_05194.odd_lambdaPoly`
- `sample.tex:169` (Corollary 2.16) →
  `Papers.arxiv_2110_05194.lambdaPoly_modEq_one_of_isCoprime`
- `sample.tex:174` (Lemma 2.17) →
  `Papers.arxiv_2110_05194.lambdaPoly_modEq_one`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05194

private lemma exists_pow_inv_exponent {p m : ℕ} (hp : Nat.Prime p) (hm_pos : 0 < m)
    (hcop : Nat.Coprime m (p - 1)) :
    ∃ k : ℕ, 0 < k ∧ (p - 1) ∣ (m * k - 1) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, zero_lt_one, by simp⟩
  · have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hpm1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have hbezout : (1 : ℤ) =
        (m : ℤ) * Nat.gcdA m (p - 1) + ((p - 1 : ℕ) : ℤ) * Nat.gcdB m (p - 1) := by
      have hg := Nat.gcd_eq_gcd_ab m (p - 1)
      rw [hcop.gcd_eq_one, Nat.cast_one] at hg
      exact hg
    set u : ℤ := Nat.gcdA m (p - 1)
    set r : ℤ := u % ((p - 1 : ℕ) : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg u (by omega)
    set k : ℕ := r.toNat
    have hk_cast : (k : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hdvd_int : ((p - 1 : ℕ) : ℤ) ∣ ((m : ℤ) * (k : ℤ) - 1) := by
      have hdiv_r : ((p - 1 : ℕ) : ℤ) ∣ (u - r) :=
        ⟨u / ((p - 1 : ℕ) : ℤ), by
          have := Int.mul_ediv_add_emod u ((p - 1 : ℕ) : ℤ)
          omega⟩
      refine ⟨-Nat.gcdB m (p - 1) - (m : ℤ) * ((u - r) / ((p - 1 : ℕ) : ℤ)), ?_⟩
      obtain ⟨q, hq⟩ := hdiv_r
      have hq' : (u - r) / ((p - 1 : ℕ) : ℤ) = q := by
        rw [hq]
        exact Int.mul_ediv_cancel_left q hpm1_pos.ne'
      rw [hq', hk_cast]
      linear_combination -hbezout - (m : ℤ) * hq
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, Nat.cast_zero, mul_zero, zero_sub] at hdvd_int
      have hdvd_one : ((p - 1 : ℕ) : ℤ) ∣ (1 : ℤ) := dvd_neg.mp hdvd_int
      have hle := Int.le_of_dvd zero_lt_one hdvd_one
      omega
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm_pos (Nat.pos_of_ne_zero hk_ne)
    refine ⟨k, Nat.pos_of_ne_zero hk_ne, ?_⟩
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hmk_pos, Nat.cast_mul, Nat.cast_one]
    exact hdvd_int

/-- Existence and uniqueness of $m$-th roots in $\mathbb{Z}/p\mathbb{Z}$ when $p$ is prime,
$m > 0$, and $\gcd(m, p - 1) = 1$ (Gauss, *Disquisitiones Arithmeticae*). -/
lemma zmod_existsUnique_pow_eq {p m : ℕ} (hp : Nat.Prime p) (hm_pos : 0 < m)
    (hcop : Nat.Coprime m (p - 1)) (y : ZMod p) :
    ∃! x : ZMod p, x ^ m = y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk_pos, q, hq⟩ := exists_pow_inv_exponent hp hm_pos hcop
  have hmk : k * m = 1 + (p - 1) * q := by
    have h1 : 1 ≤ m * k := Nat.mul_pos hm_pos hk_pos
    rw [mul_comm k m]
    omega
  have hsurj : Function.Surjective (fun x : ZMod p ↦ x ^ m) := by
    intro z
    refine ⟨z ^ k, ?_⟩
    dsimp only
    by_cases hz : z = 0
    · subst hz
      simp [hk_pos.ne', hm_pos.ne']
    · rw [← pow_mul, hmk, pow_add, pow_one, pow_mul,
        ZMod.pow_card_sub_one_eq_one hz, one_pow, mul_one]
  have hbij : Function.Bijective (fun x : ZMod p ↦ x ^ m) :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact hbij.existsUnique y

/-- Main theorem (Theorem 2.12): let $a, b \in \mathbb{Z}$ be coprime and let $n$ be an odd
prime. If $p \neq n$ is a prime dividing $\lambda_n(a, b)$, then $p \equiv 1 \pmod n$. -/
theorem prime_dvd_lambdaPoly_modEq_one {n p : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n)
    (hp_prime : Nat.Prime p) (hp_ne : p ≠ n) {a b : ℤ} (hab : IsCoprime a b)
    (hdiv : (p : ℤ) ∣ lambdaPoly n a b) :
    p ≡ 1 [MOD n] := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hdiv_sum : (p : ℤ) ∣ (a ^ n + b ^ n) := by
    rw [← add_mul_lambdaPoly hn_odd a b]
    exact dvd_mul_of_dvd_right hdiv (a + b)
  have hcast_zero : ((a ^ n + b ^ n : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ n + b ^ n) p).mpr hdiv_sum
  have hpow_eq : (a : ZMod p) ^ n = (-b : ZMod p) ^ n := by
    push_cast at hcast_zero ⊢
    rw [hn_odd.neg_pow]
    exact eq_neg_of_add_eq_zero_left hcast_zero
  have hndiv : n ∣ p - 1 := by
    by_contra hnot_dvd
    have hcop : Nat.Coprime n (p - 1) := hn_prime.coprime_iff_not_dvd.mpr hnot_dvd
    obtain ⟨_, _, huniq⟩ :=
      zmod_existsUnique_pow_eq hp_prime hn_prime.pos hcop ((-b : ZMod p) ^ n)
    have ha_eq : (a : ZMod p) = (-b : ZMod p) :=
      (huniq (a : ZMod p) hpow_eq).trans (huniq (-b : ZMod p) rfl).symm
    have hadd_zero : ((a + b : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ha_eq, neg_add_cancel]
    have hp_dvd_add : (p : ℤ) ∣ (a + b) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) p).mp hadd_zero
    have hp_dvd_n : (p : ℤ) ∣ (n : ℤ) :=
      dvd_of_dvd_add_of_dvd_lambdaPoly hn_odd hn_prime.one_lt hab hp_dvd_add hdiv
    have hpn : p ∣ n := Int.natCast_dvd.mp hp_dvd_n
    exact hp_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hn_prime).mp hpn)
  exact ((Nat.modEq_iff_dvd' hp_prime.one_lt.le).mpr hndiv).symm

/-- Remark 2.13: when $a, b \in \mathbb{Z}$ are not both zero, factoring out $d = \gcd(a, b)$
gives $\lambda_n(a, b) = d^{n-1} \lambda_n(a', b')$ with $\gcd(a', b') = 1$, where each prime
divisor $p \neq n$ of $d$ satisfies $p^{n-1} \equiv 1 \pmod n$ and each prime divisor $q \neq n$
of $\lambda_n(a', b')$ satisfies $q \equiv 1 \pmod n$. -/
theorem noncoprime_lambdaPoly_factors_modEq_one {n : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n)
    {a b : ℤ} (hab_ne : a ≠ 0 ∨ b ≠ 0) :
    ∃ (d : ℕ) (a' b' : ℤ),
      0 < d ∧
      a = (d : ℤ) * a' ∧
      b = (d : ℤ) * b' ∧
      IsCoprime a' b' ∧
      lambdaPoly n a b = (d : ℤ) ^ (n - 1) * lambdaPoly n a' b' ∧
      (∀ p : ℕ, Nat.Prime p → p ≠ n → p ∣ d → p ^ (n - 1) ≡ 1 [MOD n]) ∧
      (∀ q : ℕ, Nat.Prime q → q ≠ n → (q : ℤ) ∣ lambdaPoly n a' b' → q ≡ 1 [MOD n]) := by
  set d : ℕ := Int.gcd a b
  have hd_pos : 0 < d := Int.gcd_pos_iff.mpr hab_ne
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left (a := a) (b := b)
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right (a := a) (b := b)
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hgcd1 : Int.gcd a' b' = 1 := by
    have hmul : Int.gcd ((d : ℤ) * a') ((d : ℤ) * b') = d * Int.gcd a' b' := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    have h0 : d * 1 = d * Int.gcd a' b' := by
      calc
        d * 1 = d := mul_one d
        _ = Int.gcd a b := rfl
        _ = Int.gcd ((d : ℤ) * a') ((d : ℤ) * b') := by rw [← ha', ← hb']
        _ = d * Int.gcd a' b' := hmul
    exact (Nat.mul_left_cancel hd_pos h0).symm
  have hcop' : IsCoprime a' b' := Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
  refine ⟨d, a', b', hd_pos, ha', hb', hcop', ?_, ?_, ?_⟩
  · conv_lhs => arg 2; rw [ha']
    conv_lhs => arg 3; rw [hb']
    exact lambdaPoly_mul_left hn_odd hn_prime.one_lt a' b' (d : ℤ)
  · intro p hp hp_ne _
    have hcop_pn : Nat.Coprime p n :=
      (hp.coprime_iff_not_dvd).mpr fun hnp ↦
        hp_ne ((Nat.prime_dvd_prime_iff_eq hp hn_prime).mp hnp)
    exact Nat.ModEq.pow_card_sub_one_eq_one hn_prime hcop_pn
  · intro q hq hq_ne hq_div
    exact prime_dvd_lambdaPoly_modEq_one hn_prime hn_odd hq hq_ne hcop' hq_div

/-- Lower bound on prime divisors (Corollary 2.14): if $a, b \in \mathbb{Z}$ are coprime, $n$ is
an odd prime, and $p \neq n$ is a prime dividing $\lambda_n(a, b)$, then $p > n$. -/
theorem prime_dvd_lambdaPoly_gt {n p : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n)
    (hp_prime : Nat.Prime p) (hp_ne : p ≠ n) {a b : ℤ} (hab : IsCoprime a b)
    (hdiv : (p : ℤ) ∣ lambdaPoly n a b) :
    n < p := by
  have hmod : p ≡ 1 [MOD n] :=
    prime_dvd_lambdaPoly_modEq_one hn_prime hn_odd hp_prime hp_ne hab hdiv
  by_contra hle
  push Not at hle
  have hlt : p < n := lt_of_le_of_ne hle hp_ne
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hn_prime.one_lt] at hmod
  exact hp_prime.ne_one hmod

/-- Oddness (Corollary 2.15): if $a, b \in \mathbb{Z}$ are coprime and $n$ is an odd prime, then
$\lambda_n(a, b)$ is odd. -/
theorem odd_lambdaPoly {n : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n) {a b : ℤ}
    (hab : IsCoprime a b) :
    Odd (lambdaPoly n a b) := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro htwo
  have hne : 2 ≠ n := by
    intro h2n
    subst h2n
    exact Nat.not_odd_iff_even.mpr even_two hn_odd
  have hgt : n < 2 :=
    prime_dvd_lambdaPoly_gt hn_prime hn_odd Nat.prime_two hne hab htwo
  exact Nat.not_lt_of_ge hn_prime.two_le hgt

/-- Congruence modulo $n$ in the coprime case (Corollary 2.16): if $a, b \in \mathbb{Z}$ are
coprime, $n$ is an odd prime, and $n \nmid \lambda_n(a, b)$, then
$\lambda_n(a, b) \equiv 1 \pmod n$. -/
theorem lambdaPoly_modEq_one_of_isCoprime {n : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n)
    {a b : ℤ} (hab : IsCoprime a b) (hndiv : ¬ (n : ℤ) ∣ lambdaPoly n a b) :
    lambdaPoly n a b ≡ 1 [ZMOD (n : ℤ)] := by
  have : Fact n.Prime := ⟨hn_prime⟩
  have hpos : 0 < lambdaPoly n a b := lambdaPoly_pos_of_isCoprime hn_odd hn_prime.one_lt hab
  set m : ℕ := (lambdaPoly n a b).natAbs
  have hm_cast : (m : ℤ) = lambdaPoly n a b := Int.natAbs_of_nonneg hpos.le
  have hm_ne : m ≠ 0 := by omega
  rw [← ZMod.intCast_eq_intCast_iff, ← hm_cast, Int.cast_natCast, Int.cast_one]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm_ne]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hp_dvd_lam : (p : ℤ) ∣ lambdaPoly n a b := by
    rw [← hm_cast]
    exact Int.natCast_dvd.mpr hp_dvd_m
  have hp_ne : p ≠ n := by
    intro hpn
    subst hpn
    exact hndiv hp_dvd_lam
  have hmod : p ≡ 1 [MOD n] :=
    prime_dvd_lambdaPoly_modEq_one hn_prime hn_odd hp_prime hp_ne hab hp_dvd_lam
  have hp_one : (p : ZMod n) = 1 := by
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff p 1 n).mpr hmod
  simp [hp_one]

/-- General congruence modulo $n$ (Lemma 2.17): let $a, b \in \mathbb{Z}$ (not necessarily
coprime) and let $n$ be an odd prime. If $n \nmid \lambda_n(a, b)$, then
$\lambda_n(a, b) \equiv 1 \pmod n$. -/
theorem lambdaPoly_modEq_one {n : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n) (a b : ℤ)
    (hndiv : ¬ (n : ℤ) ∣ lambdaPoly n a b) :
    lambdaPoly n a b ≡ 1 [ZMOD (n : ℤ)] := by
  have : Fact n.Prime := ⟨hn_prime⟩
  have hndiv_add : ¬ (n : ℤ) ∣ (a + b) :=
    mt (prime_dvd_add_iff_dvd_lambdaPoly hn_prime hn_odd a b).mp hndiv
  have hadd_ne : ((a + b : ℤ) : ZMod n) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) n).mp hndiv_add
  have hprod :
      ((a + b : ℤ) : ZMod n) * ((lambdaPoly n a b : ℤ) : ZMod n) =
        ((a + b : ℤ) : ZMod n) * 1 := by
    have hmul : (((a + b) * lambdaPoly n a b : ℤ) : ZMod n) = ((a ^ n + b ^ n : ℤ) : ZMod n) := by
      rw [add_mul_lambdaPoly hn_odd a b]
    push_cast at hmul ⊢
    rw [hmul, ZMod.pow_card, ZMod.pow_card, mul_one]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
  exact mul_left_cancel₀ hadd_ne hprod

/-- Concrete intended-domain sanity check: for $n = 3, a = 2, b = 1$, $\lambda_3(2, 1) = 3$. -/
example : lambdaPoly 3 2 1 = 3 := by
  decide

/-- Concrete intended-domain sanity check: for $n = 3, a = 3, b = 1$, $\lambda_3(3, 1) = 7$
(coprime inputs with $3 \nmid \lambda_3(3, 1)$ and $\lambda_3(3, 1) \equiv 1 \pmod 3$). -/
example : lambdaPoly 3 3 1 = 7 := by
  decide

end Papers.arxiv_2110_05194
