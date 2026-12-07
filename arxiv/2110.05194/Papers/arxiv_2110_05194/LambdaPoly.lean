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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2110_05194.Preliminary

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Definition and Algebraic Properties of the $\lambda$-Polynomial (`arXiv:2110.05194`, Section 2)

Formalizes Definition 2.1 through Proposition 2.10 (including Remark 2.3) of David Bodiu,
*A note on some properties of the $\lambda$-Polynomial* (`arXiv:2110.05194v2`).

## Main declarations

- `Papers.arxiv_2110_05194.lambdaPoly`: the polynomial
  $\lambda_n(a, b) = \sum_{i=0}^{n-1} (-1)^i a^{n-1-i} b^i$.
- `Papers.arxiv_2110_05194.add_mul_lambdaPoly`: $(a + b) \lambda_n(a, b) = a^n + b^n$ for odd
  $n$.
- `Papers.arxiv_2110_05194.lambdaPoly_eq_ite`: piecewise closed form of $\lambda_n(a, b)$.
- `Papers.arxiv_2110_05194.lambdaPoly_nonneg`: non-negativity $\lambda_n(a, b) \ge 0$ for odd
  $n > 1$.
- `Papers.arxiv_2110_05194.lambdaPoly_comm`: symmetry $\lambda_n(a, b) = \lambda_n(b, a)$.
- `Papers.arxiv_2110_05194.lambdaPoly_mul_left`: homogeneity
  $\lambda_n(da, db) = d^{n-1} \lambda_n(a, b)$.
- `Papers.arxiv_2110_05194.isCoprime_lambdaPoly`: $\lambda_n(a, b)$ is coprime to $a$ and $b$
  when $\gcd(a, b) = 1$.
- `Papers.arxiv_2110_05194.dvd_of_dvd_add_of_dvd_lambdaPoly`: every common divisor of $a + b$
  and $\lambda_n(a, b)$ divides $n$ when $\gcd(a, b) = 1$.
- `Papers.arxiv_2110_05194.prime_dvd_add_iff_dvd_lambdaPoly`: for an odd prime $n$, $n \mid a + b$
  if and only if $n \mid \lambda_n(a, b)$.

## Source correspondence

- `sample.tex:69` (Definition 2.1) →
  `Papers.arxiv_2110_05194.lambdaPoly`, `Papers.arxiv_2110_05194.lambdaPoly_eq_ite`
- `sample.tex:83` (Lemma 2.2) →
  `Papers.arxiv_2110_05194.lambdaPoly_nonneg`
- `sample.tex:88` (Remark 2.3) →
  `Papers.arxiv_2110_05194.lambdaPoly_pos_of_ne_zero`,
  `Papers.arxiv_2110_05194.lambdaPoly_pos_of_isCoprime`
- `sample.tex:90` (Lemma 2.4) →
  `Papers.arxiv_2110_05194.lambdaPoly_comm`
- `sample.tex:95` (Lemma 2.5) →
  `Papers.arxiv_2110_05194.lambdaPoly_mul_left`
- `sample.tex:100` (Corollary 2.6) →
  `Papers.arxiv_2110_05194.lambdaPoly_neg_left`
- `sample.tex:107` (Corollary 2.7) →
  `Papers.arxiv_2110_05194.lambdaPoly_neg_neg`
- `sample.tex:116` (Lemma 2.8) →
  `Papers.arxiv_2110_05194.isCoprime_lambdaPoly`
- `sample.tex:121` (Proposition 2.9) →
  `Papers.arxiv_2110_05194.dvd_of_dvd_add_of_dvd_lambdaPoly`
- `sample.tex:142` (Proposition 2.10) →
  `Papers.arxiv_2110_05194.prime_dvd_add_iff_dvd_lambdaPoly`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_05194

/-- The $\lambda$-polynomial $\lambda_n(a, b) = \sum_{i=0}^{n-1} (-1)^i a^{n-1-i} b^i$,
defined for $a, b \in \mathbb{Z}$ and odd integers $n > 1$ as the cofactor of $a + b$ in
$a^n + b^n$. -/
@[expose]
def lambdaPoly (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * a ^ (n - 1 - i) * b ^ i

/-- Unfolding formula for `lambdaPoly`. -/
lemma lambdaPoly_def (n : ℕ) (a b : ℤ) :
    lambdaPoly n a b = ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * a ^ (n - 1 - i) * b ^ i :=
  rfl

/-- Fundamental factorization $(a + b) \lambda_n(a, b) = a^n + b^n$ for odd $n$. -/
lemma add_mul_lambdaPoly {n : ℕ} (hn : Odd n) (a b : ℤ) :
    (a + b) * lambdaPoly n a b = a ^ n + b ^ n := by
  have hrefl :
      lambdaPoly n a b = ∑ i ∈ Finset.range n, a ^ i * (-b) ^ (n - 1 - i) := by
    rw [lambdaPoly_def, ← Finset.sum_range_reflect (fun i ↦ a ^ i * (-b) ^ (n - 1 - i)) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hidx : n - 1 - (n - 1 - i) = i := by omega
    rw [hidx, neg_eq_neg_one_mul b, mul_pow]
    ring
  rw [hrefl, mul_comm]
  have hgeom := geom_sum₂_mul a (-b) n
  rw [sub_neg_eq_add, hn.neg_pow, sub_neg_eq_add] at hgeom
  exact hgeom

/-- Diagonal value $\lambda_n(a, -a) = n a^{n-1}$. -/
@[simp]
lemma lambdaPoly_neg_right (n : ℕ) (a : ℤ) :
    lambdaPoly n a (-a) = (n : ℤ) * a ^ (n - 1) := by
  rw [lambdaPoly_def]
  have hterm : ∀ i ∈ Finset.range n,
      (-1 : ℤ) ^ i * a ^ (n - 1 - i) * (-a) ^ i = a ^ (n - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [neg_eq_neg_one_mul a, mul_pow, ← mul_assoc, mul_right_comm ((-1 : ℤ) ^ i), ← pow_add,
      ← two_mul, Even.neg_one_pow (even_two_mul i), one_mul, ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Quotient formula $\lambda_n(a, b) = (a^n + b^n) / (a + b)$ when $b \neq -a$ and $n$ is odd. -/
lemma lambdaPoly_eq_div {n : ℕ} (hn : Odd n) {a b : ℤ} (hab : b ≠ -a) :
    lambdaPoly n a b = (a ^ n + b ^ n) / (a + b) := by
  have hab' : a + b ≠ 0 := by omega
  rw [← add_mul_lambdaPoly hn a b, Int.mul_ediv_cancel_left _ hab']

/-- Piecewise equivalent definition of $\lambda_n(a, b)$ from Definition 2.1. -/
lemma lambdaPoly_eq_ite {n : ℕ} (hn : Odd n) (a b : ℤ) :
    lambdaPoly n a b =
      if b = -a then (n : ℤ) * a ^ (n - 1) else (a ^ n + b ^ n) / (a + b) := by
  split_ifs with h
  · subst h
    exact lambdaPoly_neg_right n a
  · exact lambdaPoly_eq_div hn h

private lemma lambdaPoly_pos_of_add_ne_zero {n : ℕ} (hn_odd : Odd n) {a b : ℤ}
    (hab : b ≠ -a) :
    0 < lambdaPoly n a b := by
  have hprod := add_mul_lambdaPoly hn_odd a b
  have hmono := Odd.strictMono_pow (R := ℤ) hn_odd
  rcases lt_trichotomy (a + b) 0 with hneg | hzero | hpos
  · have hlt : a < -b := by omega
    have hpow : a ^ n < (-b) ^ n := hmono hlt
    rw [hn_odd.neg_pow] at hpow
    nlinarith
  · exfalso
    exact hab (by omega)
  · have hlt : -b < a := by omega
    have hpow : (-b) ^ n < a ^ n := hmono hlt
    rw [hn_odd.neg_pow] at hpow
    nlinarith

/-- Non-negativity: for $a, b \in \mathbb{Z}$ and an odd integer $n > 1$,
$\lambda_n(a, b) \ge 0$. -/
lemma lambdaPoly_nonneg {n : ℕ} (hn_odd : Odd n) (_hn_gt : 1 < n) (a b : ℤ) :
    0 ≤ lambdaPoly n a b := by
  by_cases hab : b = -a
  · subst hab
    rw [lambdaPoly_neg_right]
    have heven : Even (n - 1) := hn_odd.tsub_odd odd_one
    exact mul_nonneg (Nat.cast_nonneg n) (heven.pow_nonneg a)
  · exact (lambdaPoly_pos_of_add_ne_zero hn_odd hab).le

/-- Remark 2.3 (first part): if $a \neq 0$ or $b \neq 0$ and $n > 1$ is odd, then
$\lambda_n(a, b) > 0$. -/
lemma lambdaPoly_pos_of_ne_zero {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) {a b : ℤ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < lambdaPoly n a b := by
  by_cases hneg : b = -a
  · subst hneg
    have ha : a ≠ 0 := by
      rcases hab with ha | hna
      · exact ha
      · exact fun h ↦ hna (by simp [h])
    rw [lambdaPoly_neg_right]
    have heven : Even (n - 1) := hn_odd.tsub_odd odd_one
    have hpow_nonneg : 0 ≤ a ^ (n - 1) := heven.pow_nonneg a
    have hpow_ne : a ^ (n - 1) ≠ 0 := pow_ne_zero _ ha
    have hn_pos : (0 : ℤ) < n := by omega
    exact mul_pos hn_pos (lt_of_le_of_ne hpow_nonneg (Ne.symm hpow_ne))
  · exact lambdaPoly_pos_of_add_ne_zero hn_odd hneg

/-- Remark 2.3 (second part): if $a, b \in \mathbb{Z}$ are coprime and $n > 1$ is odd, then
$\lambda_n(a, b) > 0$. -/
lemma lambdaPoly_pos_of_isCoprime {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) {a b : ℤ}
    (hab : IsCoprime a b) :
    0 < lambdaPoly n a b :=
  lambdaPoly_pos_of_ne_zero hn_odd hn_gt hab.ne_zero_or_ne_zero

/-- Symmetry: for $a, b \in \mathbb{Z}$ and an odd integer $n > 1$,
$\lambda_n(a, b) = \lambda_n(b, a)$. -/
lemma lambdaPoly_comm {n : ℕ} (hn_odd : Odd n) (_hn_gt : 1 < n) (a b : ℤ) :
    lambdaPoly n a b = lambdaPoly n b a := by
  by_cases hab : b = -a
  · subst hab
    have heven : Even (n - 1) := hn_odd.tsub_odd odd_one
    calc
      lambdaPoly n a (-a) = (n : ℤ) * a ^ (n - 1) := lambdaPoly_neg_right n a
      _ = (n : ℤ) * (-a) ^ (n - 1) := by rw [heven.neg_pow]
      _ = lambdaPoly n (-a) (-(-a)) := (lambdaPoly_neg_right n (-a)).symm
      _ = lambdaPoly n (-a) a := by rw [neg_neg]
  · have hab' : a + b ≠ 0 := by omega
    apply mul_left_cancel₀ hab'
    rw [add_mul_lambdaPoly hn_odd a b, add_comm a b, add_mul_lambdaPoly hn_odd b a, add_comm]

/-- Homogeneity: for $a, b, d \in \mathbb{Z}$ and an odd integer $n > 1$,
$\lambda_n(d a, d b) = d^{n-1} \lambda_n(a, b)$. -/
lemma lambdaPoly_mul_left {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) (a b d : ℤ) :
    lambdaPoly n (d * a) (d * b) = d ^ (n - 1) * lambdaPoly n a b := by
  by_cases hab : b = -a
  · subst hab
    rw [mul_neg, lambdaPoly_neg_right, lambdaPoly_neg_right, mul_pow]
    ring
  · by_cases hd : d = 0
    · subst hd
      have hne : n - 1 ≠ 0 := by omega
      rw [zero_mul, zero_mul, zero_pow hne, zero_mul, lambdaPoly_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        simp [hne]
      · simp [hi0]
    · have hda : d * (a + b) ≠ 0 := mul_ne_zero hd (by omega)
      apply mul_left_cancel₀ hda
      have hlin : d * a + d * b = d * (a + b) := by ring
      rw [← hlin, add_mul_lambdaPoly hn_odd (d * a) (d * b), hlin, mul_pow, mul_pow, ← mul_add,
        ← add_mul_lambdaPoly hn_odd a b]
      have hpow : d ^ n = d * d ^ (n - 1) := by
        conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
      rw [hpow]
      ring

/-- Sign symmetry: for $a, b \in \mathbb{Z}$ and an odd integer $n > 1$,
$\lambda_n(-a, b) = \lambda_n(a, -b)$. -/
lemma lambdaPoly_neg_left {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) (a b : ℤ) :
    lambdaPoly n (-a) b = lambdaPoly n a (-b) := by
  have heven : Even (n - 1) := hn_odd.tsub_odd odd_one
  calc
    lambdaPoly n (-a) b = lambdaPoly n ((-1) * a) ((-1) * (-b)) := by ring_nf
    _ = (-1 : ℤ) ^ (n - 1) * lambdaPoly n a (-b) := lambdaPoly_mul_left hn_odd hn_gt a (-b) (-1)
    _ = lambdaPoly n a (-b) := by rw [heven.neg_one_pow, one_mul]

/-- Evenness: for $a, b \in \mathbb{Z}$ and an odd integer $n > 1$,
$\lambda_n(-a, -b) = \lambda_n(a, b)$. -/
lemma lambdaPoly_neg_neg {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) (a b : ℤ) :
    lambdaPoly n (-a) (-b) = lambdaPoly n a b := by
  have heven : Even (n - 1) := hn_odd.tsub_odd odd_one
  calc
    lambdaPoly n (-a) (-b) = lambdaPoly n ((-1) * a) ((-1) * b) := by ring_nf
    _ = (-1 : ℤ) ^ (n - 1) * lambdaPoly n a b := lambdaPoly_mul_left hn_odd hn_gt a b (-1)
    _ = lambdaPoly n a b := by rw [heven.neg_one_pow, one_mul]

/-- Coprimality with arguments: if $a, b \in \mathbb{Z}$ are coprime and $n > 1$ is odd, then
$\lambda_n(a, b)$ is coprime to both $a$ and $b$. -/
lemma isCoprime_lambdaPoly {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) {a b : ℤ}
    (hab : IsCoprime a b) :
    IsCoprime (lambdaPoly n a b) a ∧ IsCoprime (lambdaPoly n a b) b := by
  have hsum : IsCoprime (a ^ n * b ^ n) (a ^ n + b ^ n) := isCoprime_mul_add hab.pow
  have hn_ne : n ≠ 0 := by omega
  have hsum_a : IsCoprime (a ^ n + b ^ n) a :=
    (hsum.symm.of_mul_right_left).of_isCoprime_of_dvd_right (dvd_pow_self a hn_ne)
  have hsum_b : IsCoprime (a ^ n + b ^ n) b :=
    (hsum.symm.of_mul_right_right).of_isCoprime_of_dvd_right (dvd_pow_self b hn_ne)
  rw [← add_mul_lambdaPoly hn_odd a b] at hsum_a hsum_b
  exact ⟨hsum_a.of_mul_left_right, hsum_b.of_mul_left_right⟩

private lemma add_dvd_lambdaPoly_sub_middle {n : ℕ} (hn_odd : Odd n) (a b : ℤ) :
    (a + b) ∣
      (lambdaPoly n a b - (-1 : ℤ) ^ ((n - 1) / 2) * (n : ℤ) * a ^ ((n - 1) / 2) *
        b ^ ((n - 1) / 2)) := by
  set I : Ideal ℤ := Ideal.span ({a + b} : Set ℤ)
  set q : ℤ →+* ℤ ⧸ I := Ideal.Quotient.mk I
  have hq_add : q (a + b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqb : q b = -q a := by
    have hsum : q a + q b = 0 := by simpa [map_add] using hq_add
    exact eq_neg_of_add_eq_zero_right hsum
  have hq_lam : q (lambdaPoly n a b) = (n : ℤ ⧸ I) * (q a) ^ (n - 1) := by
    rw [lambdaPoly_def, map_sum]
    have hterm : ∀ i ∈ Finset.range n,
        q ((-1 : ℤ) ^ i * a ^ (n - 1 - i) * b ^ i) = (q a) ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [map_mul, map_pow, map_neg, map_one, hqb]
      rw [neg_eq_neg_one_mul (q a), mul_pow, ← mul_assoc,
        mul_right_comm ((-1 : ℤ ⧸ I) ^ i), ← pow_add, ← two_mul,
        Even.neg_one_pow (even_two_mul i), one_mul, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set m : ℕ := (n - 1) / 2
  have hn_eq : 2 * m = n - 1 := by
    obtain ⟨k, hk⟩ := hn_odd
    omega
  have hq_mid :
      q ((-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m) = (n : ℤ ⧸ I) * (q a) ^ (n - 1) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hqb]
    rw [neg_eq_neg_one_mul (q a), mul_pow]
    calc
      (-1 : ℤ ⧸ I) ^ m * (n : ℤ ⧸ I) * (q a) ^ m * ((-1 : ℤ ⧸ I) ^ m * (q a) ^ m)
        = ((-1 : ℤ ⧸ I) ^ m * (-1 : ℤ ⧸ I) ^ m) * (n : ℤ ⧸ I) * ((q a) ^ m * (q a) ^ m) := by ring
      _ = (n : ℤ ⧸ I) * (q a) ^ (2 * m) := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul, ← pow_add,
            ← two_mul]
      _ = (n : ℤ ⧸ I) * (q a) ^ (n - 1) := by rw [hn_eq]
  have hq_zero :
      q (lambdaPoly n a b - (-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m) = 0 := by
    rw [map_sub, hq_lam, hq_mid, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq_zero)

/-- Common divisors of $a + b$ and $\lambda_n(a, b)$: if $a, b \in \mathbb{Z}$ are coprime and
$n > 1$ is odd, then every common divisor of $a + b$ and $\lambda_n(a, b)$ divides $n$. -/
lemma dvd_of_dvd_add_of_dvd_lambdaPoly {n : ℕ} (hn_odd : Odd n) (hn_gt : 1 < n) {a b : ℤ}
    (hab : IsCoprime a b) {d : ℤ} (hd₁ : d ∣ (a + b)) (hd₂ : d ∣ lambdaPoly n a b) :
    d ∣ (n : ℤ) := by
  set m : ℕ := (n - 1) / 2
  have hm_pos : 0 < m := by
    obtain ⟨k, hk⟩ := hn_odd
    omega
  have hdiv_ab :
      (a + b) ∣
        (lambdaPoly n a b - (-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m) :=
    add_dvd_lambdaPoly_sub_middle hn_odd a b
  have hd_sub : d ∣ (lambdaPoly n a b - (-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m) :=
    dvd_trans hd₁ hdiv_ab
  have hd_mid : d ∣ (-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m := by
    have hdiff := dvd_sub hd₂ hd_sub
    simpa using hdiff
  have hd_prod : d ∣ (n : ℤ) * (a * b) ^ m := by
    have hrew : (-1 : ℤ) ^ m * (n : ℤ) * a ^ m * b ^ m =
        (-1 : ℤ) ^ m * ((n : ℤ) * (a * b) ^ m) := by
      rw [mul_pow]
      ring
    rw [hrew] at hd_mid
    have hunit : IsUnit ((-1 : ℤ) ^ m) := by
      rcases Nat.even_or_odd m with hm | hm
      · rw [hm.neg_one_pow]
        exact isUnit_one
      · rw [hm.neg_one_pow]
        exact isUnit_one.neg
    exact hunit.dvd_mul_left.mp hd_mid
  have hcop_pow : IsCoprime ((a * b) ^ m) ((a + b) ^ 1) :=
    isCoprime_pow_mul_pow_add hab hm_pos zero_lt_one
  rw [pow_one] at hcop_pow
  have hcop_d : IsCoprime d ((a * b) ^ m) :=
    (hcop_pow.symm).of_isCoprime_of_dvd_left hd₁
  exact hcop_d.dvd_of_dvd_mul_right hd_prod

/-- Divisibility by an odd prime $n$: $n \mid (a + b)$ if and only if $n \mid \lambda_n(a, b)$. -/
lemma prime_dvd_add_iff_dvd_lambdaPoly {n : ℕ} (hn_prime : Nat.Prime n) (hn_odd : Odd n)
    (a b : ℤ) :
    (n : ℤ) ∣ (a + b) ↔ (n : ℤ) ∣ lambdaPoly n a b := by
  have : Fact n.Prime := ⟨hn_prime⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hab
    have hb : (b : ZMod n) = -(a : ZMod n) := by
      have hsum : (a : ZMod n) + (b : ZMod n) = 0 := by simpa using hab
      exact eq_neg_of_add_eq_zero_right hsum
    rw [lambdaPoly_def, Int.cast_sum]
    have hterm : ∀ i ∈ Finset.range n,
        (-1 : ZMod n) ^ i * (a : ZMod n) ^ (n - 1 - i) * (b : ZMod n) ^ i =
          (a : ZMod n) ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hb, neg_eq_neg_one_mul (a : ZMod n), mul_pow, ← mul_assoc,
        mul_right_comm ((-1 : ZMod n) ^ i), ← pow_add, ← two_mul,
        Even.neg_one_pow (even_two_mul i), one_mul, ← pow_add]
      congr 1
      omega
    push_cast
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul]
  · intro hlam
    have hmul : (((a + b) * lambdaPoly n a b : ℤ) : ZMod n) = 0 := by
      simp [hlam]
    rw [add_mul_lambdaPoly hn_odd a b, Int.cast_add, Int.cast_pow, Int.cast_pow,
      ZMod.pow_card, ZMod.pow_card, ← Int.cast_add] at hmul
    exact hmul

end Papers.arxiv_2110_05194
