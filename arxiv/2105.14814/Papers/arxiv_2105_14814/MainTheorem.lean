module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Refik Keskin, Zafer Şiar, "A Note on
   Terai's Conjecture Concerning the Exponential Diophantine Equation x^{2}+b^{y}=c^{z}",
   arXiv:2105.14814, https://arxiv.org/abs/2105.14814. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PaperLib.NumberTheory.ExponentialEquation.GaussianPowerSum

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2105_14814.Preliminaries

/-!
# Terai's Conjecture When $b = m^2 - n^2$ Is a Product of Two Primes and $c \equiv 5 \pmod{8}$

This module formalizes the Section 3 proof and main theorem of Refik Keskin and Zafer Şiar, *"A Note
on Terai's Conjecture Concerning the Exponential Diophantine Equation $x^{2}+b^{y}=c^{z}$"*
(`arXiv:2105.14814v1`).

Given coprime positive integers $m > n > 0$ of opposite parity such that $m^2 + n^2 \equiv 5
\pmod{8}$ and both $p = m + n$ and $q = m - n$ are primes, the unique positive integer solution to
$$x^2 + (m^2 - n^2)^y = (m^2 + n^2)^z$$
is $(x, y, z) = (2 m n, 2, 2)$, establishing `Nat.TeraiPythagoreanConjectureFor` on the positive
primitive Pythagorean triple $(2 m n, m^2 - n^2, m^2 + n^2)$.

## Main declarations

* `Papers.arxiv_2105_14814.exists_even_exponents_and_odd_euclid`: Jacobi-symbol parity reduction
  showing $y = 2 r$ and $z = 2 k$ with $r, k$ odd, together with Euclid parametrization of the
  primitive Pythagorean triple $(x, (m^2 - n^2)^r, (m^2 + n^2)^k)$.
* `Papers.arxiv_2105_14814.not_sub_eq_one_of_prime_add_sub`: exclusion of the degenerate coprime
  factorization $u - v = 1$, $u + v = (m + n)^r (m - n)^r$ via Cohn's perfect Pell powers theorem.
* `Papers.arxiv_2105_14814.sub_and_add_eq_prime_pow_and_pow_sum`: deduction that $u - v =
  (m - n)^r$, $u + v = (m + n)^r$, and $(m + n)^{2 r} + (m - n)^{2 r} = 2 (m^2 + n^2)^k$.
* `Papers.arxiv_2105_14814.exists_gaussian_parametrization_and_two_mul_prime_pow`: Gaussian
  integer parametrization $m^2 + n^2 = c^2 + d^2$ with $\langle u, v \rangle = \langle c, d
  \rangle^k$ and the conjugate power-sum formulas for $2 (m + n)^r$ and $2 (m - n)^r$.
* `Papers.arxiv_2105_14814.gaussian_dvd_prime_pow_and_abs_sq_sub_sq`: Gaussian congruences modulo
  $c + d$ and $c - d$ forcing $|c + \varepsilon d| = m + n$, $|c - \varepsilon d| = m - n$,
  $|c^2 - d^2| = m^2 - n^2$, and $(c d)^2 = (m n)^2$.
* `Papers.arxiv_2105_14814.sub_sq_dvd_odd_exp_of_gt_one`: geometric-sum congruence modulo
  $m^2 - n^2$ showing $m^2 - n^2 \mid k$ whenever $k > 1$ and $r > 1$.
* `Papers.arxiv_2105_14814.not_gt_one_and_gt_one_exponents`,
  `Papers.arxiv_2105_14814.exponents_eq_one`: exclusion of $k > 1 \land r > 1$ via
  `pow_ne_sq_add_succ_sq_of_odd` and `zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow`, concluding
  $r = 1 \land k = 1$.
* `Papers.arxiv_2105_14814.eq_two_mul_and_two_of_sq_add_pow_eq_pow`: main uniqueness theorem for
  $x^2 + (m^2 - n^2)^y = (m^2 + n^2)^z$ in positive integers.
* `Papers.arxiv_2105_14814.teraiPythagoreanConjectureFor_euclid`: specialization of Terai's
  conjecture `Nat.TeraiPythagoreanConjectureFor (2 * m * n) (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2)`.
* `Papers.arxiv_2105_14814.teraiPythagoreanConjectureFor_20_21_29`,
  `Papers.arxiv_2105_14814.teraiPythagoreanConjectureFor_12_35_37`,
  `Papers.arxiv_2105_14814.teraiPythagoreanConjectureFor_36_77_85`: concrete intended-domain
  witnesses covering odd-$m$/even-$n$, even-$m$/odd-$n$, and composite $b$ and $c$.

## Source correspondence

* `main.tex` (`arXiv:2105.14814v1`):
  * Section 1, Theorem 1 (lines 92–105):
    `eq_two_mul_and_two_of_sq_add_pow_eq_pow`, `teraiPythagoreanConjectureFor_euclid`.
  * Section 3, Jacobi parity and Euclid reduction (lines 163–225):
    `exists_even_exponents_and_odd_euclid`.
  * Section 3, exclusion of $u - v = 1$ (lines 226–245):
    `not_sub_eq_one_of_prime_add_sub`.
  * Section 3, prime-power splitting (lines 226–254):
    `sub_and_add_eq_prime_pow_and_pow_sum`.
  * Section 3, Gaussian power formulas (lines 255–278):
    `exists_gaussian_parametrization_and_two_mul_prime_pow`.
  * Section 3, congruences modulo $c \pm d$ (lines 279–346):
    `gaussian_dvd_prime_pow_and_abs_sq_sub_sq`.
  * Section 3, geometric-sum divisibility (lines 346–398):
    `sub_sq_dvd_odd_exp_of_gt_one`.
  * Section 3, Zhu–Le–Togbé contradiction and exponent collapse (lines 396–420):
    `not_gt_one_and_gt_one_exponents`, `exponents_eq_one`.

## Formalization Notes

* `main.tex` (`arXiv:2105.14814v1`):
  * Section 3 (lines 255–262) applies Lemma 2 (`2 ∣ y`) to `(x, y) = ((p^r + q^r)/2, (p^r - q^r)/2)`
    and concludes `2 ∣ d` in `x + i y = (c + i d)^k`; when `m` is even, `n` is odd, and `r = k = 1`
    (witnessed at `(m, n) = (6, 1)` by `errata_section3_gaussian_even_imag_counterexample`), `2 ∤ y`
    and `d = 1` is odd. Repaired in `exists_gaussian_odd_pow_of_mordell` by handling both `2 ∣ v`
    and `2 ∣ u` without requiring `2 ∣ d`.
  * Abstract and Section 1 (lines 52–54, 89–92) equate `b` being a product of two primes and
    `c ≡ 5 (mod 8)` with Theorem 1's hypotheses (`m + n` and `m - n` both prime), omitting
    `m - n = 1`, `m + n = p q` (witnessed at `(m, n) = (11, 10)` by
    `errata_intro_two_primes_not_euclid_primes_counterexample`).
  * Section 3 (line 218) has a display sign typo `-(2 / (m^2 + n^2))^r = (-1)^r` (witnessed at
    `(m, n, r) = (5, 2, 1)` by `errata_section3_jacobi_sign_typo`).
-/

public section

namespace Papers.arxiv_2105_14814

/-! ### 1. Arithmetic, Parity, and Jacobi Symbol Helpers -/

private lemma nat_coprime_of_int_gcd {a b : ℕ} (h : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    a.Coprime b :=
  Nat.coprime_iff_gcd_eq_one.mpr (Int.gcd_natCast_natCast a b ▸ h)

private lemma int_gcd_of_nat_coprime {a b : ℕ} (h : a.Coprime b) :
    Int.gcd (a : ℤ) (b : ℤ) = 1 :=
  (Int.gcd_natCast_natCast a b).trans h.gcd_eq_one

private lemma sq_mod_eight_eq_mod_four (a : ℕ) : a ^ 2 % 8 = (a % 4) ^ 2 % 8 := by
  let q : ℕ := a / 4
  let r : ℕ := a % 4
  have ha : a = 4 * q + r := (Nat.div_add_mod a 4).symm
  calc a ^ 2 % 8 = (8 * (2 * q ^ 2 + q * r) + r ^ 2) % 8 := by rw [ha]; ring_nf
    _ = r ^ 2 % 8 := Nat.mul_add_mod 8 _ _

private lemma sub_sq_mod_eight_of_add_sq_mod_eight {m n : ℕ}
    (hmn : n < m) (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5) :
    (m ^ 2 - n ^ 2) % 8 = 3 ∨ (m ^ 2 - n ^ 2) % 8 = 5 := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  have hadd : (m ^ 2 % 8 + n ^ 2 % 8) % 8 = 5 := by rw [← Nat.add_mod, hmod8]
  rw [sq_mod_eight_eq_mod_four m, sq_mod_eight_eq_mod_four n] at hadd
  let rm : ℕ := m % 4
  let rn : ℕ := n % 4
  have hrm : rm < 4 := Nat.mod_lt m (by decide)
  have hrn : rn < 4 := Nat.mod_lt n (by decide)
  have hcases : (m ^ 2 % 8 = 1 ∧ n ^ 2 % 8 = 4) ∨ (m ^ 2 % 8 = 4 ∧ n ^ 2 % 8 = 1) := by
    rw [sq_mod_eight_eq_mod_four m, sq_mod_eight_eq_mod_four n]
    change (rm ^ 2 % 8 = 1 ∧ rn ^ 2 % 8 = 4) ∨ (rm ^ 2 % 8 = 4 ∧ rn ^ 2 % 8 = 1)
    change (rm ^ 2 % 8 + rn ^ 2 % 8) % 8 = 5 at hadd
    interval_cases rm <;> interval_cases rn <;> omega
  have hsum : (m ^ 2 - n ^ 2) + n ^ 2 = m ^ 2 := Nat.sub_add_cancel hle
  have hmod_sum : ((m ^ 2 - n ^ 2) % 8 + n ^ 2 % 8) % 8 = m ^ 2 % 8 := by
    rw [← Nat.add_mod, hsum]
  have hlt : (m ^ 2 - n ^ 2) % 8 < 8 := Nat.mod_lt _ (by decide)
  rcases hcases with ⟨hm8, hn8⟩ | ⟨hm8, hn8⟩ <;> omega

private lemma jacobiSym_two_eq_neg_one_of_mod_eight {b : ℕ} (hb : b % 8 = 3 ∨ b % 8 = 5) :
    jacobiSym 2 b = -1 := by
  have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hb_odd, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

private lemma jacobiSym_sub_sq_and_add_sq {m n : ℕ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5) :
    jacobiSym (-1) (m ^ 2 + n ^ 2) = 1 ∧
      jacobiSym 2 (m ^ 2 + n ^ 2) = -1 ∧
      jacobiSym 2 (m ^ 2 - n ^ 2) = -1 ∧
      jacobiSym ((m ^ 2 - n ^ 2 : ℕ) : ℤ) (m ^ 2 + n ^ 2) = -1 ∧
      jacobiSym ((m ^ 2 + n ^ 2 : ℕ) : ℤ) (m ^ 2 - n ^ 2) = -1 := by
  let b : ℕ := m ^ 2 - n ^ 2
  let c : ℕ := m ^ 2 + n ^ 2
  have hprim := isPosPrimitive_of_euclid hn hmn hcop hpar
  have hc_odd : Odd c := Nat.odd_iff.mpr (by dsimp [c]; omega)
  have hc_mod4 : c % 4 = 1 := by dsimp [c]; omega
  have hj_neg1_c : jacobiSym (-1) c = 1 := by
    rw [jacobiSym.at_neg_one hc_odd, ZMod.χ₄_nat_one_mod_four hc_mod4]
  have hj_2_c : jacobiSym 2 c = -1 :=
    jacobiSym_two_eq_neg_one_of_mod_eight (Or.inr hmod8)
  have hb_mod8 : b % 8 = 3 ∨ b % 8 = 5 := sub_sq_mod_eight_of_add_sq_mod_eight hmn hmod8
  have hj_2_b : jacobiSym 2 b = -1 := jacobiSym_two_eq_neg_one_of_mod_eight hb_mod8
  have hleg_cop_c : (2 * m * n).Coprime c := nat_coprime_of_int_gcd hprim.coprime_xz
  have hleg_cop_b : (2 * m * n).Coprime b := nat_coprime_of_int_gcd hprim.gcd_legs
  have hn_cop_c : Int.gcd (n : ℤ) c = 1 :=
    int_gcd_of_nat_coprime (hleg_cop_c.of_dvd_left ⟨2 * m, by ring⟩)
  have hn_cop_b : Int.gcd (n : ℤ) b = 1 :=
    int_gcd_of_nat_coprime (hleg_cop_b.of_dvd_left ⟨2 * m, by ring⟩)
  have hbc_rel : (b : ℤ) + 2 * (n : ℤ) ^ 2 = (c : ℤ) := by
    dsimp [b, c]
    rw [Nat.cast_sub (Nat.pow_le_pow_left hmn.le 2)]
    push_cast
    ring
  have hj_bc : jacobiSym (b : ℤ) c = -1 := by
    have hmod : (b : ℤ) % (c : ℤ) = (-1 * 2 * (n : ℤ) ^ 2) % (c : ℤ) := by
      have hdiff : (b : ℤ) - (-1 * 2 * (n : ℤ) ^ 2) = 1 * (c : ℤ) := by linarith
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff]
      exact Int.mul_emod_left _ _
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.mul_left,
      hj_neg1_c, hj_2_c, jacobiSym.sq_one' hn_cop_c]
    decide
  have hj_cb : jacobiSym (c : ℤ) b = -1 := by
    have hmod : (c : ℤ) % (b : ℤ) = (2 * (n : ℤ) ^ 2) % (b : ℤ) := by
      have hdiff : (c : ℤ) - 2 * (n : ℤ) ^ 2 = 1 * (b : ℤ) := by linarith
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff]
      exact Int.mul_emod_left _ _
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left, hj_2_b, jacobiSym.sq_one' hn_cop_b]
    decide
  exact ⟨hj_neg1_c, hj_2_c, hj_2_b, hj_bc, hj_cb⟩

private lemma even_of_neg_one_pow_eq_one {e : ℕ} (h : (-1 : ℤ) ^ e = 1) : Even e := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  omega

private lemma odd_of_neg_one_pow_eq_neg_one {e : ℕ} (h : (-1 : ℤ) ^ e = -1) : Odd e := by
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  rw [hev.neg_one_pow] at h
  omega

/-! ### 2. Jacobi Parity Reduction and Euclid Parametrization -/

/-- For coprime `m > n > 0` of opposite parity with `(m ^ 2 + n ^ 2) % 8 = 5`, any positive integer
solution `(x, y, z)` to `x ^ 2 + (m ^ 2 - n ^ 2) ^ y = (m ^ 2 + n ^ 2) ^ z` has even exponents
`y = 2 * r` and `z = 2 * k` with `r` and `k` odd, and admits coprime `u > v > 0` of opposite parity
such that `x = 2 * u * v`, `(m ^ 2 - n ^ 2) ^ r = u ^ 2 - v ^ 2`, and
`(m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2`. -/
theorem exists_even_exponents_and_odd_euclid {m n x y z : ℕ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x ^ 2 + (m ^ 2 - n ^ 2) ^ y = (m ^ 2 + n ^ 2) ^ z) :
    ∃ r k u v : ℕ,
      y = 2 * r ∧ z = 2 * k ∧ Odd r ∧ Odd k ∧
      x ^ 2 + (m ^ 2 - n ^ 2) ^ (2 * r) = (m ^ 2 + n ^ 2) ^ (2 * k) ∧
      0 < v ∧ v < u ∧ u.Coprime v ∧ u % 2 ≠ v % 2 ∧
      x = 2 * u * v ∧
      (m ^ 2 - n ^ 2) ^ r = u ^ 2 - v ^ 2 ∧
      (m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2 := by
  let b : ℕ := m ^ 2 - n ^ 2
  let c : ℕ := m ^ 2 + n ^ 2
  have hprim_mn := isPosPrimitive_of_euclid hn hmn hcop hpar
  have hbc_cop : b.Coprime c := nat_coprime_of_int_gcd hprim_mn.coprime_yz
  obtain ⟨hj_neg1_c, hj_2_c, hj_2_b, hj_bc, hj_cb⟩ :=
    jacobiSym_sub_sq_and_add_sq hn hmn hcop hpar hmod8
  have hx_cop_c : x.Coprime c := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓx hℓc ↦ ?_
    obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    have hℓ_cz : ℓ ∣ c ^ (z' + 1) := dvd_mul_of_dvd_right hℓc (c ^ z')
    have hℓ_x2 : ℓ ∣ x ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hℓx x
    have hℓ_by : ℓ ∣ b ^ y := (Nat.dvd_add_right hℓ_x2).mp (heq.symm ▸ hℓ_cz)
    exact hℓ.not_dvd_one (hbc_cop.gcd_eq_one ▸ Nat.dvd_gcd (hℓ.dvd_of_dvd_pow hℓ_by) hℓc)
  have hx_cop_b : x.Coprime b := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓx hℓb ↦ ?_
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    have hℓ_by : ℓ ∣ b ^ (y' + 1) := dvd_mul_of_dvd_right hℓb (b ^ y')
    have hℓ_x2 : ℓ ∣ x ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hℓx x
    have hℓ_cz : ℓ ∣ c ^ z := heq ▸ dvd_add hℓ_x2 hℓ_by
    exact hℓ.not_dvd_one (hbc_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓb (hℓ.dvd_of_dvd_pow hℓ_cz))
  have heqz : (x : ℤ) ^ 2 + (b : ℤ) ^ y = (c : ℤ) ^ z := by exact_mod_cast heq
  have hy_even : Even y := by
    obtain ⟨z', hzz'⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    change z = z' + 1 at hzz'
    have hmod : ((x : ℤ) ^ 2) % (c : ℤ) = (-1 * (b : ℤ) ^ y) % (c : ℤ) := by
      have h1 : (x : ℤ) ^ 2 - (-1 * (b : ℤ) ^ y) = (c : ℤ) ^ z' * (c : ℤ) := by
        rw [← pow_succ, ← hzz']; linarith
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, h1]
      exact Int.mul_emod_left _ _
    have hj : (1 : ℤ) = (-1 : ℤ) ^ y := by
      have h := jacobiSym.mod_left' hmod
      rw [jacobiSym.sq_one' (int_gcd_of_nat_coprime hx_cop_c), jacobiSym.mul_left,
        hj_neg1_c, one_mul, jacobiSym.pow_left, hj_bc] at h
      exact h
    exact even_of_neg_one_pow_eq_one hj.symm
  have hz_even : Even z := by
    obtain ⟨y', hyy'⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    change y = y' + 1 at hyy'
    have hmod : ((x : ℤ) ^ 2) % (b : ℤ) = ((c : ℤ) ^ z) % (b : ℤ) := by
      have h1 : (c : ℤ) ^ z - (x : ℤ) ^ 2 = (b : ℤ) ^ y' * (b : ℤ) := by
        rw [← pow_succ, ← hyy']; linarith
      symm
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, h1]
      exact Int.mul_emod_left _ _
    have hj : (1 : ℤ) = (-1 : ℤ) ^ z := by
      have h := jacobiSym.mod_left' hmod
      rw [jacobiSym.sq_one' (int_gcd_of_nat_coprime hx_cop_b), jacobiSym.pow_left, hj_cb] at h
      exact h
    exact even_of_neg_one_pow_eq_one hj.symm
  obtain ⟨r, hy_eq⟩ := even_iff_two_dvd.mp hy_even
  obtain ⟨k, hz_eq⟩ := even_iff_two_dvd.mp hz_even
  have hr_pos : 0 < r := by omega
  have hk_pos : 0 < k := by omega
  have heq_rk : x ^ 2 + b ^ (2 * r) = c ^ (2 * k) := by rwa [← hy_eq, ← hz_eq]
  have hb_pos : 0 < b := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hmn two_ne_zero)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hprim_x : PythagoreanTriple.IsPosPrimitive (x : ℤ) ((b ^ r : ℕ) : ℤ) ((c ^ k : ℕ) : ℤ) := by
    rw [PythagoreanTriple.isPosPrimitive_iff]
    refine ⟨?_, by exact_mod_cast hx, by exact_mod_cast pow_pos hb_pos r,
      by exact_mod_cast pow_pos hc_pos k, int_gcd_of_nat_coprime (hx_cop_b.pow_right r)⟩
    change (x : ℤ) * (x : ℤ) + ((b ^ r : ℕ) : ℤ) * ((b ^ r : ℕ) : ℤ) =
      ((c ^ k : ℕ) : ℤ) * ((c ^ k : ℕ) : ℤ)
    have hnat : x * x + b ^ r * b ^ r = c ^ k * c ^ k := by
      calc x * x + b ^ r * b ^ r = x ^ 2 + (b ^ r) ^ 2 := by ring
        _ = x ^ 2 + b ^ (2 * r) := by rw [mul_comm 2 r, pow_mul]
        _ = c ^ (2 * k) := heq_rk
        _ = (c ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
        _ = c ^ k * c ^ k := by ring
    exact_mod_cast hnat
  have hx_even : 2 ∣ x := by
    have hb_odd : Odd b := by
      have hmod := sub_sq_mod_eight_of_add_sq_mod_eight hmn hmod8
      exact Nat.odd_iff.mpr (by dsimp [b]; omega)
    have hc_odd : Odd c := Nat.odd_iff.mpr (by dsimp [c]; omega)
    rcases hb_odd.pow (n := 2 * r) with ⟨tb, htb⟩
    rcases hc_odd.pow (n := 2 * k) with ⟨tc, htc⟩
    have hx2_ev : 2 ∣ x ^ 2 := ⟨tc - tb, by omega⟩
    exact Nat.prime_two.dvd_of_dvd_pow hx2_ev
  obtain ⟨u, v, hv_pos, hvu, huv_cop, huv_par, hx_uv, hbr_uv, hck_uv⟩ :=
    exists_euclid_of_isPosPrimitive hprim_x hx_even
  have hu_cop_c : u.Coprime c := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓu hℓc ↦ ?_
    obtain ⟨k', hkk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hℓ_ck : ℓ ∣ c ^ k := hkk' ▸ dvd_mul_of_dvd_right hℓc (c ^ k')
    have hℓ_u2 : ℓ ∣ u ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hℓu u
    have hℓ_v2 : ℓ ∣ v ^ 2 := (Nat.dvd_add_right hℓ_u2).mp (hck_uv ▸ hℓ_ck)
    exact hℓ.not_dvd_one (huv_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓu (hℓ.dvd_of_dvd_pow hℓ_v2))
  have hv_cop_b : v.Coprime b := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓv hℓb ↦ ?_
    obtain ⟨r', hrr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hℓ_br : ℓ ∣ b ^ r := hrr' ▸ dvd_mul_of_dvd_right hℓb (b ^ r')
    have hℓ_v2 : ℓ ∣ v ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hℓv v
    have hℓ_u2 : ℓ ∣ u ^ 2 := by
      have hu2 : b ^ r + v ^ 2 = u ^ 2 := by
        rw [hbr_uv]
        exact Nat.sub_add_cancel (Nat.pow_le_pow_left hvu.le 2)
      exact hu2 ▸ dvd_add hℓ_br hℓ_v2
    exact hℓ.not_dvd_one (huv_cop.gcd_eq_one ▸ Nat.dvd_gcd (hℓ.dvd_of_dvd_pow hℓ_u2) hℓv)
  have hbr_z : (b : ℤ) ^ r = (u : ℤ) ^ 2 - (v : ℤ) ^ 2 := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hbr_uv
    rw [Nat.cast_sub (Nat.pow_le_pow_left hvu.le 2)] at h1
    simpa using h1
  have hck_z : (c : ℤ) ^ k = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hck_uv
  have hr_odd : Odd r := by
    obtain ⟨k', hkk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    change k = k' + 1 at hkk'
    have hmod : (2 * (u : ℤ) ^ 2) % (c : ℤ) = ((b : ℤ) ^ r) % (c : ℤ) := by
      have h1 : 2 * (u : ℤ) ^ 2 - (b : ℤ) ^ r = (c : ℤ) ^ k' * (c : ℤ) := by
        rw [← pow_succ, ← hkk']; linarith
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, h1]
      exact Int.mul_emod_left _ _
    have hj : (-1 : ℤ) = (-1 : ℤ) ^ r := by
      have h := jacobiSym.mod_left' hmod
      rw [jacobiSym.mul_left, hj_2_c, jacobiSym.sq_one' (int_gcd_of_nat_coprime hu_cop_c),
        mul_one, jacobiSym.pow_left, hj_bc] at h
      exact h
    exact odd_of_neg_one_pow_eq_neg_one hj.symm
  have hk_odd : Odd k := by
    obtain ⟨r', hrr'⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    change r = r' + 1 at hrr'
    have hmod : (2 * (v : ℤ) ^ 2) % (b : ℤ) = ((c : ℤ) ^ k) % (b : ℤ) := by
      have h1 : (c : ℤ) ^ k - 2 * (v : ℤ) ^ 2 = (b : ℤ) ^ r' * (b : ℤ) := by
        rw [← pow_succ, ← hrr']; linarith
      symm
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, h1]
      exact Int.mul_emod_left _ _
    have hj : (-1 : ℤ) = (-1 : ℤ) ^ k := by
      have h := jacobiSym.mod_left' hmod
      rw [jacobiSym.mul_left, hj_2_b, jacobiSym.sq_one' (int_gcd_of_nat_coprime hv_cop_b),
        mul_one, jacobiSym.pow_left, hj_cb] at h
      exact h
    exact odd_of_neg_one_pow_eq_neg_one hj.symm
  exact ⟨r, k, u, v, hy_eq, hz_eq, hr_odd, hk_odd, heq_rk, hv_pos, hvu, huv_cop, huv_par,
    hx_uv, hbr_uv, hck_uv⟩

/-! ### 3. Prime-Power Factorization of $u^2 - v^2$ and Exclusion of $u - v = 1$ -/

private lemma three_le_sub_and_five_le_add {m n : ℕ}
    (hn : 0 < n) (hmn : n < m) (hpar : m % 2 ≠ n % 2) (hsub_prime : (m - n).Prime) :
    3 ≤ m - n ∧ 5 ≤ m + n := by
  have hsub_odd : (m - n) % 2 = 1 := by omega
  have hsub_ge2 : 2 ≤ m - n := hsub_prime.two_le
  have hsub_ge3 : 3 ≤ m - n := by omega
  exact ⟨hsub_ge3, by omega⟩

private lemma two_mul_add_sq_eq_add_sq_add_sub_sq {m n : ℕ} (hmn : n < m) :
    2 * (m ^ 2 + n ^ 2) = (m + n) ^ 2 + (m - n) ^ 2 := by
  have hz : 2 * ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) =
      ((m : ℤ) + (n : ℤ)) ^ 2 + ((m : ℤ) - (n : ℤ)) ^ 2 := by ring
  have hsub : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := Nat.cast_sub hmn.le
  rw [← hsub] at hz
  exact_mod_cast hz

/-- The degenerate factorization `u - v = 1` and `u + v = (m + n) ^ r * (m - n) ^ r` cannot occur
for odd `k`, positive `r`, and `(m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2` when `m - n` is prime and
`m, n` have opposite parity with `0 < n < m`. -/
theorem not_sub_eq_one_of_prime_add_sub {m n r k u v : ℕ}
    (hn : 0 < n) (hmn : n < m) (hpar : m % 2 ≠ n % 2) (hsub_prime : (m - n).Prime)
    (hr : 0 < r) (hk_odd : Odd k)
    (huv_sub : u - v = 1) (huv_add : u + v = (m + n) ^ r * (m - n) ^ r)
    (hc_pow : (m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2) :
    False := by
  obtain ⟨hq_ge3, hp_ge5⟩ := three_le_sub_and_five_le_add hn hmn hpar hsub_prime
  have hu_eq : u = v + 1 := by omega
  let pq : ℕ := (m + n) * (m - n)
  have huv_add' : u + v = pq ^ r := by rw [huv_add, ← mul_pow]
  have hpell : 2 * (m ^ 2 + n ^ 2) ^ k = (pq ^ r) ^ 2 + 1 := by
    calc 2 * (m ^ 2 + n ^ 2) ^ k = 2 * (u ^ 2 + v ^ 2) := by rw [hc_pow]
      _ = (u + v) ^ 2 + 1 := by rw [hu_eq]; ring
      _ = (pq ^ r) ^ 2 + 1 := by rw [huv_add']
  have hk1 : k = 1 := by
    rcases hk_odd with ⟨t, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    · exfalso
      rcases (cohn_two_mul_pow_eq_sq_add_one_iff (by omega : 2 < 2 * t + 1)).mp hpell with
          ⟨_, hc1⟩ | ⟨_, _, hk4⟩
      · nlinarith [hn, hmn]
      · omega
  rw [hk1, pow_one, two_mul_add_sq_eq_add_sq_add_sub_sq hmn] at hpell
  have hpq2_le : pq ^ 2 ≤ (pq ^ r) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_self_pow hr.ne' pq) 2
  have hpq_gt : (m + n) ^ 2 + (m - n) ^ 2 < pq ^ 2 + 1 := by
    dsimp [pq]
    rw [mul_pow]
    have hq2 : 9 ≤ (m - n) ^ 2 := by nlinarith
    have hp2 : 25 ≤ (m + n) ^ 2 := by nlinarith
    nlinarith
  omega

/-- Coprime factorization of `(m ^ 2 - n ^ 2) ^ r = u ^ 2 - v ^ 2` when `m + n` and `m - n` are
primes: `u - v = (m - n) ^ r`, `u + v = (m + n) ^ r`, and
`(m + n) ^ (2 * r) + (m - n) ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k`. -/
theorem sub_and_add_eq_prime_pow_and_pow_sum {m n r k u v : ℕ}
    (hn : 0 < n) (hmn : n < m) (hpar : m % 2 ≠ n % 2)
    (hadd_prime : (m + n).Prime) (hsub_prime : (m - n).Prime)
    (hr : 0 < r) (hk_odd : Odd k)
    (hv : 0 < v) (hvu : v < u) (huv_cop : u.Coprime v) (huv_par : u % 2 ≠ v % 2)
    (hb_pow : (m ^ 2 - n ^ 2) ^ r = u ^ 2 - v ^ 2)
    (hc_pow : (m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2) :
    u - v = (m - n) ^ r ∧
      u + v = (m + n) ^ r ∧
      (m + n) ^ (2 * r) + (m - n) ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k := by
  let p : ℕ := m + n
  let q : ℕ := m - n
  let A : ℕ := u - v
  let B : ℕ := u + v
  have hqp : q < p := by dsimp [p, q]; omega
  have hpq_cop : p.Coprime q :=
    (hadd_prime.coprime_iff_not_dvd).mpr fun h ↦ by
      have hle := Nat.le_of_dvd (by dsimp [q]; omega) h
      omega
  have hpqr_cop : (p ^ r).Coprime (q ^ r) := hpq_cop.pow r r
  have hAB_lt : A < B := by dsimp [A, B]; omega
  have hAB_cop : A.Coprime B := by
    refine Nat.coprime_of_dvd fun ℓ hℓ hℓA hℓB ↦ ?_
    have hℓ_ne2 : ℓ ≠ 2 := by
      rintro rfl
      have hB_odd : B % 2 = 1 := by dsimp [B]; omega
      rcases hℓB with ⟨s, hs⟩
      omega
    have h2u : A + B = 2 * u := by dsimp [A, B]; omega
    have h2v : B - A = 2 * v := by dsimp [A, B]; omega
    have hℓ_2u : ℓ ∣ 2 * u := h2u ▸ dvd_add hℓA hℓB
    have hℓ_2v : ℓ ∣ 2 * v := h2v ▸ Nat.dvd_sub hℓB hℓA
    have hℓu : ℓ ∣ u := (hℓ.dvd_mul.mp hℓ_2u).resolve_left (fun h ↦ hℓ_ne2
      ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ.ne_one))
    have hℓv : ℓ ∣ v := (hℓ.dvd_mul.mp hℓ_2v).resolve_left (fun h ↦ hℓ_ne2
      ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hℓ.ne_one))
    exact hℓ.not_dvd_one (huv_cop.gcd_eq_one ▸ Nat.dvd_gcd hℓu hℓv)
  have hAB_mul : A * B = p ^ r * q ^ r := by
    calc A * B = u ^ 2 - v ^ 2 := by dsimp [A, B]; rw [Nat.sq_sub_sq, mul_comm]
      _ = (m ^ 2 - n ^ 2) ^ r := hb_pow.symm
      _ = (p * q) ^ r := by rw [Nat.sq_sub_sq]
      _ = p ^ r * q ^ r := mul_pow p q r
  have hpr_pos : 0 < p ^ r := pow_pos hadd_prime.pos r
  have hqr_pos : 0 < q ^ r := pow_pos hsub_prime.pos r
  have hpr_split : p ^ r ∣ A ∨ p ^ r ∣ B := by
    by_cases hpA : p ∣ A
    · left
      have hpB_ndvd : ¬ p ∣ B := fun hpB ↦
        hadd_prime.not_dvd_one (hAB_cop.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB)
      have hcop_prB : (p ^ r).Coprime B :=
        ((hadd_prime.coprime_iff_not_dvd).mpr hpB_ndvd).pow_left r
      exact hcop_prB.dvd_of_dvd_mul_right ⟨q ^ r, hAB_mul⟩
    · right
      have hcop_prA : (p ^ r).Coprime A :=
        ((hadd_prime.coprime_iff_not_dvd).mpr hpA).pow_left r
      exact hcop_prA.dvd_of_dvd_mul_left ⟨q ^ r, hAB_mul⟩
  have hqr_split : q ^ r ∣ A ∨ q ^ r ∣ B := by
    have hAB_mul' : A * B = q ^ r * p ^ r := hAB_mul.trans (mul_comm _ _)
    by_cases hqA : q ∣ A
    · left
      have hqB_ndvd : ¬ q ∣ B := fun hqB ↦
        hsub_prime.not_dvd_one (hAB_cop.gcd_eq_one ▸ Nat.dvd_gcd hqA hqB)
      have hcop_qrB : (q ^ r).Coprime B :=
        ((hsub_prime.coprime_iff_not_dvd).mpr hqB_ndvd).pow_left r
      exact hcop_qrB.dvd_of_dvd_mul_right ⟨p ^ r, hAB_mul'⟩
    · right
      have hcop_qrA : (q ^ r).Coprime A :=
        ((hsub_prime.coprime_iff_not_dvd).mpr hqA).pow_left r
      exact hcop_qrA.dvd_of_dvd_mul_left ⟨p ^ r, hAB_mul'⟩
  have hAB_eq : A = q ^ r ∧ B = p ^ r := by
    rcases hpr_split with hprA | hprB <;> rcases hqr_split with hqrA | hqrB
    · exfalso
      have hdvd : p ^ r * q ^ r ∣ A := hpqr_cop.mul_dvd_of_dvd_of_dvd hprA hqrA
      have hle : p ^ r * q ^ r ≤ A := Nat.le_of_dvd (by dsimp [A]; omega) hdvd
      have hB1 : B ≤ 1 := by nlinarith [hAB_mul, hpr_pos, hqr_pos]
      omega
    · exfalso
      rcases hprA with ⟨sa, hsa⟩
      rcases hqrB with ⟨sb, hsb⟩
      have hsab : sa * sb = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpr_pos hqr_pos)
        calc p ^ r * q ^ r * (sa * sb) = (p ^ r * sa) * (q ^ r * sb) := by ring
          _ = A * B := by rw [← hsa, ← hsb]
          _ = p ^ r * q ^ r * 1 := by rw [hAB_mul, mul_one]
      have hsa1 : sa = 1 := Nat.eq_one_of_mul_eq_one_right hsab
      have hsb1 : sb = 1 := Nat.eq_one_of_mul_eq_one_left hsab
      rw [hsa1, mul_one] at hsa
      rw [hsb1, mul_one] at hsb
      have hlt_pq : q ^ r < p ^ r := Nat.pow_lt_pow_left hqp hr.ne'
      omega
    · rcases hqrA with ⟨sa, hsa⟩
      rcases hprB with ⟨sb, hsb⟩
      have hsab : sa * sb = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpr_pos hqr_pos)
        calc p ^ r * q ^ r * (sa * sb) = (q ^ r * sa) * (p ^ r * sb) := by ring
          _ = A * B := by rw [← hsa, ← hsb]
          _ = p ^ r * q ^ r * 1 := by rw [hAB_mul, mul_one]
      have hsa1 : sa = 1 := Nat.eq_one_of_mul_eq_one_right hsab
      have hsb1 : sb = 1 := Nat.eq_one_of_mul_eq_one_left hsab
      exact ⟨by rw [hsa, hsa1, mul_one], by rw [hsb, hsb1, mul_one]⟩
    · exfalso
      have hdvd : p ^ r * q ^ r ∣ B := hpqr_cop.mul_dvd_of_dvd_of_dvd hprB hqrB
      rcases hdvd with ⟨sb, hsb⟩
      have hAsb : A * sb = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpr_pos hqr_pos)
        calc p ^ r * q ^ r * (A * sb) = A * (p ^ r * q ^ r * sb) := by ring
          _ = A * B := by rw [← hsb]
          _ = p ^ r * q ^ r * 1 := by rw [hAB_mul, mul_one]
      have hA1 : A = 1 := Nat.eq_one_of_mul_eq_one_right hAsb
      have hsb1 : sb = 1 := Nat.eq_one_of_mul_eq_one_left hAsb
      rw [hsb1, mul_one] at hsb
      exact not_sub_eq_one_of_prime_add_sub hn hmn hpar hsub_prime hr hk_odd hA1 hsb hc_pow
  refine ⟨hAB_eq.1, hAB_eq.2, ?_⟩
  have hsum_z : ((p : ℤ) ^ r) ^ 2 + ((q : ℤ) ^ r) ^ 2 = 2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) := by
    have hAz : (u : ℤ) - (v : ℤ) = (q : ℤ) ^ r := by
      have h1 := congrArg (Nat.cast (R := ℤ)) hAB_eq.1
      rw [Nat.cast_sub hvu.le] at h1
      simpa using h1
    have hBz : (u : ℤ) + (v : ℤ) = (p : ℤ) ^ r := by exact_mod_cast hAB_eq.2
    rw [← hBz, ← hAz]
    ring
  have hsum_nat : (p ^ r) ^ 2 + (q ^ r) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by exact_mod_cast hsum_z
  calc p ^ (2 * r) + q ^ (2 * r)
      = (p ^ r) ^ 2 + (q ^ r) ^ 2 := by rw [mul_comm 2 r, pow_mul, pow_mul]
    _ = 2 * (u ^ 2 + v ^ 2) := hsum_nat
    _ = 2 * (m ^ 2 + n ^ 2) ^ k := by rw [hc_pow]

/-! ### 4. Gaussian-Integer Parametrization and Power-Sum Formulas -/

private lemma exists_gaussian_odd_pow_of_mordell {u v z k : ℕ}
    (hz : 0 < z) (hk_odd : Odd k) (huv_cop : u.Coprime v) (huv_par : u % 2 ≠ v % 2)
    (heq : z ^ k = u ^ 2 + v ^ 2) :
    ∃ c d : ℤ,
      (z : ℤ) = c ^ 2 + d ^ 2 ∧
      IsCoprime c d ∧
      (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt) = (⟨c, d⟩ : GaussianInt) ^ k := by
  have hk_pos : 0 < k := by rcases hk_odd with ⟨t, rfl⟩; omega
  have hz_pos : (0 : ℤ) < (z : ℤ) := Int.natCast_pos.mpr hz
  have hcop_z : IsCoprime (u : ℤ) (v : ℤ) := huv_cop.isCoprime
  have heq_z : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (z : ℤ) ^ k := by exact_mod_cast heq.symm
  rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2
  · have hv_even : (2 : ℤ) ∣ (v : ℤ) := ⟨(v / 2 : ℕ), by omega⟩
    obtain ⟨u₀, v₀, s₁, s₂, hz_eq, huv₀, _, hs₁, hs₂, hpow_c⟩ :=
      mordell_sq_add_sq_eq_pow hz_pos hk_pos hcop_z hv_even heq_z
    let c : ℤ := s₁ * (u₀ : ℤ)
    let d : ℤ := s₁ * s₂ * (v₀ : ℤ)
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> rfl
    have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> rfl
    have hs₁_pow : (s₁ : ℂ) ^ k = (s₁ : ℂ) := by
      rcases hk_odd with ⟨t, rfl⟩
      rw [pow_succ, pow_mul, ← Int.cast_pow, hs₁_sq, Int.cast_one, one_pow, one_mul]
    have hpow_g : (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt) = (⟨c, d⟩ : GaussianInt) ^ k := by
      rw [← GaussianInt.toComplex_inj]
      change GaussianInt.toComplex ⟨(u : ℤ), (v : ℤ)⟩ = GaussianInt.toComplex (⟨c, d⟩ ^ k)
      rw [map_pow, GaussianInt.toComplex_def', GaussianInt.toComplex_def']
      dsimp [c, d]
      push_cast
      calc (u : ℂ) + (v : ℂ) * Complex.I
          = (u : ℂ) + Complex.I * (v : ℂ) := by ring
        _ = (s₁ : ℂ) * ((u₀ : ℂ) + (s₂ : ℂ) * Complex.I * (v₀ : ℂ)) ^ k := hpow_c
        _ = (s₁ : ℂ) ^ k * ((u₀ : ℂ) + (s₂ : ℂ) * Complex.I * (v₀ : ℂ)) ^ k := by rw [hs₁_pow]
        _ = ((s₁ : ℂ) * (u₀ : ℂ) + (s₁ : ℂ) * (s₂ : ℂ) * (v₀ : ℂ) * Complex.I) ^ k := by
            rw [← mul_pow]; congr 1; ring
    refine ⟨c, d, ?_, ?_, hpow_g⟩
    · calc (z : ℤ) = (u₀ : ℤ) ^ 2 + (v₀ : ℤ) ^ 2 := hz_eq
        _ = s₁ ^ 2 * (u₀ : ℤ) ^ 2 + s₁ ^ 2 * s₂ ^ 2 * (v₀ : ℤ) ^ 2 := by
            rw [hs₁_sq, hs₂_sq]; ring
        _ = c ^ 2 + d ^ 2 := by dsimp [c, d]; ring
    · refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      have hca : c.natAbs = u₀ := by rcases hs₁ with rfl | rfl <;> simp [c]
      have hda : d.natAbs = v₀ := by
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp [d]
      rw [Int.gcd, hca, hda]
      exact huv₀
  · have hu_even : (2 : ℤ) ∣ (u : ℤ) := ⟨(u / 2 : ℕ), by omega⟩
    have heq_z_swap : (v : ℤ) ^ 2 + (u : ℤ) ^ 2 = (z : ℤ) ^ k := by linear_combination heq_z
    obtain ⟨u₀, v₀, s₁, s₂, hz_eq, huv₀, _, hs₁, hs₂, hpow_c⟩ :=
      mordell_sq_add_sq_eq_pow hz_pos hk_pos hcop_z.symm hu_even heq_z_swap
    let c' : ℤ := s₁ * (u₀ : ℤ)
    let d' : ℤ := s₁ * s₂ * (v₀ : ℤ)
    have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> rfl
    have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> rfl
    have hs₁_pow : (s₁ : ℂ) ^ k = (s₁ : ℂ) := by
      rcases hk_odd with ⟨t, rfl⟩
      rw [pow_succ, pow_mul, ← Int.cast_pow, hs₁_sq, Int.cast_one, one_pow, one_mul]
    have hvu_g : (⟨(v : ℤ), (u : ℤ)⟩ : GaussianInt) = (⟨c', d'⟩ : GaussianInt) ^ k := by
      rw [← GaussianInt.toComplex_inj]
      change GaussianInt.toComplex ⟨(v : ℤ), (u : ℤ)⟩ = GaussianInt.toComplex (⟨c', d'⟩ ^ k)
      rw [map_pow, GaussianInt.toComplex_def', GaussianInt.toComplex_def']
      dsimp [c', d']
      push_cast
      calc (v : ℂ) + (u : ℂ) * Complex.I
          = (v : ℂ) + Complex.I * (u : ℂ) := by ring
        _ = (s₁ : ℂ) * ((u₀ : ℂ) + (s₂ : ℂ) * Complex.I * (v₀ : ℂ)) ^ k := hpow_c
        _ = (s₁ : ℂ) ^ k * ((u₀ : ℂ) + (s₂ : ℂ) * Complex.I * (v₀ : ℂ)) ^ k := by rw [hs₁_pow]
        _ = ((s₁ : ℂ) * (u₀ : ℂ) + (s₁ : ℂ) * (s₂ : ℂ) * (v₀ : ℂ) * Complex.I) ^ k := by
            rw [← mul_pow]; congr 1; ring
    have hvu_conj : (⟨(v : ℤ), -(u : ℤ)⟩ : GaussianInt) = (⟨c', -d'⟩ : GaussianInt) ^ k := by
      simpa [star_pow] using congrArg star hvu_g
    rcases hk_odd with ⟨t, rfl⟩
    let s : ℤ := (-1) ^ t
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num
    let ω : GaussianInt := ⟨0, s⟩
    have hω_sq : ω ^ 2 = -1 := by
      have h1 : ω ^ 2 = ⟨-(s ^ 2), 0⟩ := by ext <;> simp [ω, sq]
      rw [h1, hs_sq]; ext <;> decide
    have hω_pow : ω ^ (2 * t + 1) = ⟨0, 1⟩ := by
      rw [pow_succ, pow_mul, hω_sq, show ((-1 : GaussianInt) ^ t) = (s : GaussianInt) by simp [s]]
      ext
      · simp [ω]
      · simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero, ω]
        linear_combination hs_sq
    let c : ℤ := s * d'
    let d : ℤ := s * c'
    refine ⟨c, d, ?_, ?_, ?_⟩
    · calc (z : ℤ) = (u₀ : ℤ) ^ 2 + (v₀ : ℤ) ^ 2 := hz_eq
        _ = s ^ 2 * s₁ ^ 2 * s₂ ^ 2 * (v₀ : ℤ) ^ 2 + s ^ 2 * s₁ ^ 2 * (u₀ : ℤ) ^ 2 := by
            rw [hs_sq, hs₁_sq, hs₂_sq]; ring
        _ = c ^ 2 + d ^ 2 := by dsimp [c, d, c', d']; ring
    · refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
      have hs_or : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℤ t
      have hca : c.natAbs = v₀ := by
        rcases hs_or with hs0 | hs0 <;> rcases hs₁ with rfl | rfl <;>
          rcases hs₂ with rfl | rfl <;> simp [c, d', hs0]
      have hda : d.natAbs = u₀ := by
        rcases hs_or with hs0 | hs0 <;> rcases hs₁ with rfl | rfl <;> simp [d, c', hs0]
      rw [Int.gcd, hca, hda]
      exact huv₀.symm
    · have hcd : (⟨c, d⟩ : GaussianInt) = ω * ⟨c', -d'⟩ := by ext <;> simp [ω, c, d]
      calc (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt)
          = (⟨0, 1⟩ : GaussianInt) * ⟨(v : ℤ), -(u : ℤ)⟩ := by ext <;> simp
        _ = ω ^ (2 * t + 1) * (⟨c', -d'⟩ : GaussianInt) ^ (2 * t + 1) := by
            rw [hω_pow, hvu_conj]
        _ = (⟨c, d⟩ : GaussianInt) ^ (2 * t + 1) := by rw [← mul_pow, ← hcd]

/-- Gaussian-integer parametrization of `(m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2` for odd `k`, with
`u - v = (m - n) ^ r` and `u + v = (m + n) ^ r`: produces coprime integers `c, d` such that
`m ^ 2 + n ^ 2 = c ^ 2 + d ^ 2`, `⟨u, v⟩ = ⟨c, d⟩ ^ k`,
`2 * (m + n) ^ r = ⟨c, d⟩ ^ k * (1 - i) + ⟨c, -d⟩ ^ k * (1 + i)`, and
`2 * (m - n) ^ r = ⟨c, d⟩ ^ k * (1 + i) + ⟨c, -d⟩ ^ k * (1 - i)` in `GaussianInt`. -/
theorem exists_gaussian_parametrization_and_two_mul_prime_pow {m n r k u v : ℕ}
    (hmn : n < m) (hk_odd : Odd k)
    (hvu : v < u) (huv_cop : u.Coprime v) (huv_par : u % 2 ≠ v % 2)
    (huv_sub : u - v = (m - n) ^ r) (huv_add : u + v = (m + n) ^ r)
    (hc_pow : (m ^ 2 + n ^ 2) ^ k = u ^ 2 + v ^ 2) :
    ∃ c d : ℤ,
      ((m ^ 2 + n ^ 2 : ℕ) : ℤ) = c ^ 2 + d ^ 2 ∧
      IsCoprime c d ∧
      (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt) = (⟨c, d⟩ : GaussianInt) ^ k ∧
      ((2 * ((m + n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
        (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩ ∧
      ((2 * ((m - n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
        (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, 1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ := by
  have hc_pos : 0 < m ^ 2 + n ^ 2 := by nlinarith [hmn]
  obtain ⟨c, d, hc_cd, hcd_cop, hpow⟩ :=
    exists_gaussian_odd_pow_of_mordell hc_pos hk_odd huv_cop huv_par hc_pow
  have hpow_conj : (⟨(u : ℤ), -(v : ℤ)⟩ : GaussianInt) = (⟨c, -d⟩ : GaussianInt) ^ k := by
    simpa [star_pow] using congrArg star hpow
  have hadd_z : (u : ℤ) + (v : ℤ) = ((m + n : ℕ) : ℤ) ^ r := by exact_mod_cast huv_add
  have hsub_z : (u : ℤ) - (v : ℤ) = ((m - n : ℕ) : ℤ) ^ r := by
    have h1 := congrArg (Nat.cast (R := ℤ)) huv_sub
    rw [Nat.cast_sub hvu.le] at h1
    simpa using h1
  have huv1 : (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt) * ⟨1, -1⟩ +
      (⟨(u : ℤ), -(v : ℤ)⟩ : GaussianInt) * ⟨1, 1⟩ =
      ((2 * ((u : ℤ) + (v : ℤ)) : ℤ) : GaussianInt) := by
    ext <;> simp <;> ring
  have huv2 : (⟨(u : ℤ), (v : ℤ)⟩ : GaussianInt) * ⟨1, 1⟩ +
      (⟨(u : ℤ), -(v : ℤ)⟩ : GaussianInt) * ⟨1, -1⟩ =
      ((2 * ((u : ℤ) - (v : ℤ)) : ℤ) : GaussianInt) := by
    ext <;> simp <;> ring
  refine ⟨c, d, hc_cd, hcd_cop, hpow, ?_, ?_⟩
  · rw [← hpow, ← hpow_conj, huv1, hadd_z]
  · rw [← hpow, ← hpow_conj, huv2, hsub_z]

/-! ### 5. Congruences Modulo $c \pm d$ and Exact Prime-Power Identification -/

private lemma int_dvd_of_gaussianInt_intCast_dvd {a b : ℤ}
    (h : (a : GaussianInt) ∣ (b : GaussianInt)) : a ∣ b := by
  rcases h with ⟨w, hw⟩
  have hre := congrArg Zsqrtd.re hw
  simp only [Zsqrtd.re_intCast, Zsqrtd.re_mul, Zsqrtd.im_intCast, mul_zero, zero_mul,
    add_zero] at hre
  exact ⟨w.re, hre⟩

private lemma one_add_i_pow_four_mul_add_two_add_conj (t : ℕ) :
    (⟨1, 1⟩ : GaussianInt) ^ (4 * t + 2) + (⟨1, -1⟩ : GaussianInt) ^ (4 * t + 2) = 0 := by
  have hsq1 : (⟨1, 1⟩ : GaussianInt) ^ 2 = ⟨0, 2⟩ := by ext <;> decide
  have hsq2 : (⟨1, -1⟩ : GaussianInt) ^ 2 = -⟨0, 2⟩ := by ext <;> decide
  have heq : 4 * t + 2 = 2 * (2 * t + 1) := by omega
  rw [heq, pow_mul, pow_mul, hsq1, hsq2, Odd.neg_pow ⟨t, rfl⟩]
  exact add_neg_cancel _

private lemma gaussian_congr_dvd_two_mul_pow {c d P : ℤ} {k : ℕ}
    (hP_add : ((2 * P : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩) :
    (k % 4 = 1 → (c + d) ∣ 2 * P) ∧ (k % 4 = 3 → (c - d) ∣ 2 * P) := by
  have hmod_add1 : ((c + d : ℤ) : GaussianInt) ∣
      (⟨c, d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, -1⟩) ^ k := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ k)
    exact ⟨1, by ext <;> simp⟩
  have hmod_add2 : ((c + d : ℤ) : GaussianInt) ∣
      (⟨c, -d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, 1⟩) ^ k := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ k)
    exact ⟨1, by ext <;> simp⟩
  have hmod_sub1 : ((c - d : ℤ) : GaussianInt) ∣
      (⟨c, d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, 1⟩) ^ k := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ k)
    exact ⟨1, by ext <;> simp⟩
  have hmod_sub2 : ((c - d : ℤ) : GaussianInt) ∣
      (⟨c, -d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, -1⟩) ^ k := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ k)
    exact ⟨1, by ext <;> simp⟩
  constructor
  · intro hk1
    let t : ℕ := k / 4
    have hkt : k = 4 * t + 1 := by omega
    have hrem : ((-d : GaussianInt) * ⟨1, -1⟩) ^ k * ⟨1, -1⟩ +
        ((-d : GaussianInt) * ⟨1, 1⟩) ^ k * ⟨1, 1⟩ = 0 := by
      rw [mul_pow, mul_pow, mul_assoc, ← pow_succ, mul_assoc, ← pow_succ, ← mul_add, hkt,
        show 4 * t + 1 + 1 = 4 * t + 2 by omega,
        add_comm ((⟨1, -1⟩ : GaussianInt) ^ (4 * t + 2)),
        one_add_i_pow_four_mul_add_two_add_conj, mul_zero]
    have hdvd_g : ((c + d : ℤ) : GaussianInt) ∣ ((2 * P : ℤ) : GaussianInt) := by
      have hcomb := dvd_add (dvd_mul_of_dvd_left hmod_add1 ⟨1, -1⟩)
        (dvd_mul_of_dvd_left hmod_add2 ⟨1, 1⟩)
      have hlin : ((⟨c, d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, -1⟩) ^ k) * ⟨1, -1⟩ +
          ((⟨c, -d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, 1⟩) ^ k) * ⟨1, 1⟩ =
          ((2 * P : ℤ) : GaussianInt) := by
        calc ((⟨c, d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, -1⟩) ^ k) * ⟨1, -1⟩ +
              ((⟨c, -d⟩ : GaussianInt) ^ k - ((-d : GaussianInt) * ⟨1, 1⟩) ^ k) * ⟨1, 1⟩
            = ((⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩) -
              (((-d : GaussianInt) * ⟨1, -1⟩) ^ k * ⟨1, -1⟩ +
                ((-d : GaussianInt) * ⟨1, 1⟩) ^ k * ⟨1, 1⟩) := by ring
          _ = ((2 * P : ℤ) : GaussianInt) := by rw [← hP_add, hrem, sub_zero]
      exact hlin ▸ hcomb
    exact int_dvd_of_gaussianInt_intCast_dvd hdvd_g
  · intro hk3
    let t : ℕ := k / 4
    have hkt : k = 4 * t + 3 := by omega
    have hrem : ((d : GaussianInt) * ⟨1, 1⟩) ^ k * ⟨1, -1⟩ +
        ((d : GaussianInt) * ⟨1, -1⟩) ^ k * ⟨1, 1⟩ = 0 := by
      rw [mul_pow, mul_pow, hkt, show 4 * t + 3 = (4 * t + 2) + 1 by omega,
        pow_succ (⟨1, 1⟩ : GaussianInt), pow_succ (⟨1, -1⟩ : GaussianInt)]
      calc (d : GaussianInt) ^ ((4 * t + 2) + 1) * (⟨1, 1⟩ ^ (4 * t + 2) * ⟨1, 1⟩) * ⟨1, -1⟩ +
            (d : GaussianInt) ^ ((4 * t + 2) + 1) * (⟨1, -1⟩ ^ (4 * t + 2) * ⟨1, -1⟩) * ⟨1, 1⟩
          = (d : GaussianInt) ^ ((4 * t + 2) + 1) * ((⟨1, 1⟩ : GaussianInt) * ⟨1, -1⟩) *
              (⟨1, 1⟩ ^ (4 * t + 2) + ⟨1, -1⟩ ^ (4 * t + 2)) := by ring
        _ = 0 := by rw [one_add_i_pow_four_mul_add_two_add_conj, mul_zero]
    have hdvd_g : ((c - d : ℤ) : GaussianInt) ∣ ((2 * P : ℤ) : GaussianInt) := by
      have hcomb := dvd_add (dvd_mul_of_dvd_left hmod_sub1 ⟨1, -1⟩)
        (dvd_mul_of_dvd_left hmod_sub2 ⟨1, 1⟩)
      have hlin : ((⟨c, d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, 1⟩) ^ k) * ⟨1, -1⟩ +
          ((⟨c, -d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, -1⟩) ^ k) * ⟨1, 1⟩ =
          ((2 * P : ℤ) : GaussianInt) := by
        calc ((⟨c, d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, 1⟩) ^ k) * ⟨1, -1⟩ +
              ((⟨c, -d⟩ : GaussianInt) ^ k - ((d : GaussianInt) * ⟨1, -1⟩) ^ k) * ⟨1, 1⟩
            = ((⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩) -
              (((d : GaussianInt) * ⟨1, 1⟩) ^ k * ⟨1, -1⟩ +
                ((d : GaussianInt) * ⟨1, -1⟩) ^ k * ⟨1, 1⟩) := by ring
          _ = ((2 * P : ℤ) : GaussianInt) := by rw [← hP_add, hrem, sub_zero]
      exact hlin ▸ hcomb
    exact int_dvd_of_gaussianInt_intCast_dvd hdvd_g

private lemma exponents_eq_one_of_pow_sum_eq_sq_sum {p q t₁ t₂ : ℕ}
    (hq : 3 ≤ q) (hpq : q < p) (heq : p ^ (2 * t₁) + q ^ (2 * t₂) = p ^ 2 + q ^ 2) :
    t₁ = 1 ∧ t₂ = 1 := by
  have hp : 4 ≤ p := by omega
  rcases eq_or_ne t₂ 0 with rfl | ht₂_ne0
  · exfalso
    rw [mul_zero, pow_zero] at heq
    rcases eq_or_ne t₁ 0 with rfl | ht₁_ne0
    · rw [mul_zero, pow_zero] at heq
      nlinarith
    · rcases eq_or_ne t₁ 1 with rfl | ht₁_ne1
      · rw [mul_one] at heq
        nlinarith
      · have ht₁_ge2 : 2 ≤ t₁ := by omega
        have hp4_le : p ^ 4 ≤ p ^ (2 * t₁) := Nat.pow_le_pow_right (by omega) (by omega)
        have hp4_eq : p ^ 4 = p ^ 2 * p ^ 2 := by ring
        have hp2 : 16 ≤ p ^ 2 := by nlinarith
        have hq2 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpq.le 2
        have hlt : p ^ 2 + q ^ 2 < p ^ 4 + 1 := by rw [hp4_eq]; nlinarith
        omega
  · rcases eq_or_ne t₁ 0 with rfl | ht₁_ne0
    · exfalso
      rw [mul_zero, pow_zero] at heq
      rcases eq_or_ne t₂ 1 with rfl | ht₂_ne1
      · rw [mul_one] at heq
        nlinarith
      · have ht₂_ge2 : 2 ≤ t₂ := by omega
        let Q : ℕ := q ^ t₂
        have hQ_ge : q ^ 2 ≤ Q := Nat.pow_le_pow_right (by omega) ht₂_ge2
        have hQ_sq : 1 + Q ^ 2 = p ^ 2 + q ^ 2 := by
          simpa [Q] using (show 1 + (q ^ t₂) ^ 2 = p ^ 2 + q ^ 2 by
            rwa [mul_comm 2 t₂, pow_mul] at heq)
        have hp_lt_Q2 : p ^ 2 < Q ^ 2 := by nlinarith
        have hQm1_lt_p2 : (Q - 1) ^ 2 < p ^ 2 := by
          have hQ1 : 1 ≤ Q := by nlinarith
          have hz : ((Q - 1 : ℕ) : ℤ) ^ 2 < (p : ℤ) ^ 2 := by
            rw [Nat.cast_sub hQ1]
            have hQz : (q : ℤ) ^ 2 ≤ (Q : ℤ) := by exact_mod_cast hQ_ge
            have hsqz : 1 + (Q : ℤ) ^ 2 = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by exact_mod_cast hQ_sq
            have hq9 : (9 : ℤ) ≤ (q : ℤ) ^ 2 := by
              have hq3z : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
              nlinarith
            have hexp : ((Q : ℤ) - 1) ^ 2 = (Q : ℤ) ^ 2 - 2 * (Q : ℤ) + 1 := by ring
            push_cast
            linarith
          exact_mod_cast hz
        have hp_lt_Q : p < Q := (Nat.pow_lt_pow_iff_left two_ne_zero).mp hp_lt_Q2
        have hQm1_lt_p : Q - 1 < p := (Nat.pow_lt_pow_iff_left two_ne_zero).mp hQm1_lt_p2
        omega
    · have ht₁_ge1 : 1 ≤ t₁ := by omega
      have ht₂_ge1 : 1 ≤ t₂ := by omega
      have hp_le : p ^ 2 ≤ p ^ (2 * t₁) := Nat.pow_le_pow_right (by omega) (by omega)
      have hq_le : q ^ 2 ≤ q ^ (2 * t₂) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · by_contra ht₁_ne1
        have hp_lt : p ^ 2 < p ^ (2 * t₁) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · by_contra ht₂_ne1
        have hq_lt : q ^ 2 < q ^ (2 * t₂) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega

/-- Congruences modulo `c + d` and `c - d` on the Gaussian power-sum formulas imply
`|c + ε * d| = m + n` and `|c - ε * d| = m - n` for some `ε ∈ {1, -1}`, forcing
`c ^ 2 - d ^ 2 = ± (m ^ 2 - n ^ 2)` and `(c * d) ^ 2 = (m * n) ^ 2`. -/
theorem gaussian_dvd_prime_pow_and_abs_sq_sub_sq {m n r k : ℕ} {c d : ℤ}
    (hn : 0 < n) (hmn : n < m) (hpar : m % 2 ≠ n % 2)
    (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5)
    (hadd_prime : (m + n).Prime) (hsub_prime : (m - n).Prime)
    (hk_odd : Odd k)
    (hc_cd : ((m ^ 2 + n ^ 2 : ℕ) : ℤ) = c ^ 2 + d ^ 2)
    (hp_form : ((2 * ((m + n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩)
    (hq_form : ((2 * ((m - n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, 1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, -1⟩) :
    (c ^ 2 - d ^ 2 = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∨
        c ^ 2 - d ^ 2 = -((m ^ 2 - n ^ 2 : ℕ) : ℤ)) ∧
      (c * d) ^ 2 = ((m : ℤ) * (n : ℤ)) ^ 2 := by
  let p : ℕ := m + n
  let q : ℕ := m - n
  obtain ⟨hq_ge3, _⟩ := three_le_sub_and_five_le_add hn hmn hpar hsub_prime
  have hqp : q < p := by dsimp [p, q]; omega
  have hq_form_swap : ((2 * ((q : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -(-d)⟩ : GaussianInt) ^ k * ⟨1, 1⟩ := by
    rw [neg_neg, add_comm]
    exact hq_form
  have hp_div := gaussian_congr_dvd_two_mul_pow hp_form
  have hq_div := gaussian_congr_dvd_two_mul_pow hq_form_swap
  have hcd_sum_odd : Odd (c ^ 2 + d ^ 2) := by
    rw [← hc_cd]
    have hc_odd_nat : Odd (m ^ 2 + n ^ 2) := Nat.odd_iff.mpr (by omega)
    rcases hc_odd_nat with ⟨t, ht⟩
    exact ⟨t, by exact_mod_cast ht⟩
  have hadd_odd : Odd (c + d) := by
    have hsq_odd : Odd ((c + d) ^ 2) := by
      rcases hcd_sum_odd with ⟨t, ht⟩
      exact ⟨t + c * d, by linear_combination ht⟩
    exact Int.odd_pow' two_ne_zero |>.mp hsq_odd
  have hsub_odd : Odd (c - d) := by
    rcases hadd_odd with ⟨t, ht⟩
    exact ⟨t - d, by linarith⟩
  have hcop2_add : IsCoprime (c + d) 2 := by
    rcases hadd_odd with ⟨t, ht⟩
    exact ⟨1, -t, by linarith⟩
  have hcop2_sub : IsCoprime (c - d) 2 := by
    rcases hsub_odd with ⟨t, ht⟩
    exact ⟨1, -t, by linarith⟩
  have hk_mod4 : k % 4 = 1 ∨ k % 4 = 3 := by rcases hk_odd with ⟨t, rfl⟩; omega
  obtain ⟨ε, hε_or, hdvd_p, hdvd_q⟩ :
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (c + ε * d) ∣ (p : ℤ) ^ r ∧ (c - ε * d) ∣ (q : ℤ) ^ r := by
    rcases hk_mod4 with hk1 | hk3
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [one_mul]
        exact hcop2_add.dvd_of_dvd_mul_left (hp_div.1 hk1)
      · rw [one_mul]
        exact hcop2_sub.dvd_of_dvd_mul_left (by simpa [sub_eq_add_neg] using hq_div.1 hk1)
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · rw [neg_one_mul, ← sub_eq_add_neg]
        exact hcop2_sub.dvd_of_dvd_mul_left (hp_div.2 hk3)
      · rw [neg_one_mul, sub_neg_eq_add]
        exact hcop2_add.dvd_of_dvd_mul_left (by simpa using hq_div.2 hk3)
  have hdvd_p_nat : (c + ε * d).natAbs ∣ p ^ r := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_p
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at h
  have hdvd_q_nat : (c - ε * d).natAbs ∣ q ^ r := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_q
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at h
  obtain ⟨t₁, _, ht₁_eq⟩ := (Nat.dvd_prime_pow hadd_prime).mp hdvd_p_nat
  obtain ⟨t₂, _, ht₂_eq⟩ := (Nat.dvd_prime_pow hsub_prime).mp hdvd_q_nat
  have hε_sq : ε ^ 2 = 1 := by rcases hε_or with rfl | rfl <;> rfl
  have hsum_pq_z : ((p : ℤ) ^ t₁) ^ 2 + ((q : ℤ) ^ t₂) ^ 2 = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by
    have h1 : ((c + ε * d).natAbs : ℤ) ^ 2 = (c + ε * d) ^ 2 := Int.natAbs_sq _
    have h2 : ((c - ε * d).natAbs : ℤ) ^ 2 = (c - ε * d) ^ 2 := Int.natAbs_sq _
    rw [ht₁_eq, Nat.cast_pow] at h1
    rw [ht₂_eq, Nat.cast_pow] at h2
    have h2mn := congrArg (Nat.cast (R := ℤ)) (two_mul_add_sq_eq_add_sq_add_sub_sq hmn)
    push_cast at h2mn
    calc ((p : ℤ) ^ t₁) ^ 2 + ((q : ℤ) ^ t₂) ^ 2
        = (c + ε * d) ^ 2 + (c - ε * d) ^ 2 := by rw [h1, h2]
      _ = 2 * (c ^ 2 + ε ^ 2 * d ^ 2) := by ring
      _ = 2 * (c ^ 2 + d ^ 2) := by rw [hε_sq, one_mul]
      _ = 2 * ((m ^ 2 + n ^ 2 : ℕ) : ℤ) := by rw [← hc_cd]
      _ = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by simpa [p, q] using h2mn
  have hsum_pq : p ^ (2 * t₁) + q ^ (2 * t₂) = p ^ 2 + q ^ 2 := by
    have hnat : (p ^ t₁) ^ 2 + (q ^ t₂) ^ 2 = p ^ 2 + q ^ 2 := by exact_mod_cast hsum_pq_z
    simpa [pow_mul, mul_comm 2] using hnat
  obtain ⟨rfl, rfl⟩ := exponents_eq_one_of_pow_sum_eq_sq_sum hq_ge3 hqp hsum_pq
  rw [pow_one] at ht₁_eq ht₂_eq
  have habs_prod : (c ^ 2 - d ^ 2).natAbs = m ^ 2 - n ^ 2 := by
    have hprod : c ^ 2 - d ^ 2 = (c + ε * d) * (c - ε * d) := by
      calc c ^ 2 - d ^ 2 = c ^ 2 - ε ^ 2 * d ^ 2 := by rw [hε_sq, one_mul]
        _ = (c + ε * d) * (c - ε * d) := by ring
    rw [hprod, Int.natAbs_mul, ht₁_eq, ht₂_eq]
    exact (Nat.sq_sub_sq m n).symm
  have hsub_or : c ^ 2 - d ^ 2 = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∨
      c ^ 2 - d ^ 2 = -((m ^ 2 - n ^ 2 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq (c ^ 2 - d ^ 2) with h | h <;> rw [habs_prod] at h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨hsub_or, ?_⟩
  have hsub_sq : (c ^ 2 - d ^ 2) ^ 2 = ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2 := by
    have hcast : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hmn.le 2)]
      push_cast
      rfl
    rcases hsub_or with h | h
    · rw [h, hcast]
    · rw [h, hcast]; ring
  have hadd_sq : (c ^ 2 + d ^ 2) ^ 2 = ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) ^ 2 := by
    rw [← hc_cd]; push_cast; ring
  have h4 : 4 * (c * d) ^ 2 = 4 * ((m : ℤ) * (n : ℤ)) ^ 2 := by
    calc 4 * (c * d) ^ 2 = (c ^ 2 + d ^ 2) ^ 2 - (c ^ 2 - d ^ 2) ^ 2 := by ring
      _ = ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) ^ 2 - ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) ^ 2 := by
          rw [hadd_sq, hsub_sq]
      _ = 4 * ((m : ℤ) * (n : ℤ)) ^ 2 := by ring
  linarith

/-! ### 6. Geometric-Sum Congruence Modulo $m^2 - n^2$ and Final Contradiction -/

private lemma gaussianInt_cancel_intCast {M : ℤ} (hM : M ≠ 0) {w₁ w₂ : GaussianInt}
    (h : (M : GaussianInt) * w₁ = (M : GaussianInt) * w₂) : w₁ = w₂ := by
  ext
  · have hre := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul,
      add_zero] at hre
    exact mul_left_cancel₀ hM hre
  · have him := congrArg Zsqrtd.im h
    simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul, add_zero] at him
    exact mul_left_cancel₀ hM him

/-- When `1 < k`, `1 < r`, and `k` is odd, multiplying the Gaussian power-sum formulas for
`2 * (m + n) ^ r` and `2 * (m - n) ^ r` and factoring `α ^ (2 * k) + β ^ (2 * k)` via the
geometric sum modulo `m ^ 2 - n ^ 2` forces `m ^ 2 - n ^ 2 ∣ k`. -/
theorem sub_sq_dvd_odd_exp_of_gt_one {m n r k : ℕ} {c d : ℤ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hr1 : 1 < r) (hk1 : 1 < k) (hk_odd : Odd k)
    (hp_form : ((2 * ((m + n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩)
    (hq_form : ((2 * ((m - n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, 1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, -1⟩)
    (hcd_sub : c ^ 2 - d ^ 2 = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∨
      c ^ 2 - d ^ 2 = -((m ^ 2 - n ^ 2 : ℕ) : ℤ))
    (hcd_mul_sq : (c * d) ^ 2 = ((m : ℤ) * (n : ℤ)) ^ 2) :
    m ^ 2 - n ^ 2 ∣ k := by
  let b : ℕ := m ^ 2 - n ^ 2
  have hb_pos : 0 < b := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hmn two_ne_zero)
  let α : GaussianInt := ⟨c, d⟩
  let β : GaussianInt := ⟨c, -d⟩
  have hmul_two : (⟨1, -1⟩ : GaussianInt) * ⟨1, 1⟩ = 2 := by ext <;> decide
  have hsq_sum_zero : (⟨1, -1⟩ : GaussianInt) ^ 2 + (⟨1, 1⟩ : GaussianInt) ^ 2 = 0 := by
    ext <;> decide
  have hb_pq : ((b : ℤ) ^ r : ℤ) =
      (((m + n : ℕ) : ℤ) ^ r) * (((m - n : ℕ) : ℤ) ^ r) := by
    have hnat : b ^ r = (m + n) ^ r * (m - n) ^ r := by
      dsimp [b]; rw [Nat.sq_sub_sq, mul_pow]
    exact_mod_cast hnat
  have heq_311 : ((4 * (b : ℤ) ^ r : ℤ) : GaussianInt) = 2 * (α ^ (2 * k) + β ^ (2 * k)) := by
    have hprod := congrArg₂ (· * ·) hp_form hq_form
    have hlhs : ((2 * ((m + n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) *
        ((2 * ((m - n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
        ((4 * (b : ℤ) ^ r : ℤ) : GaussianInt) := by
      rw [← Int.cast_mul]
      congr 1
      linarith [hb_pq]
    rw [hlhs] at hprod
    calc ((4 * (b : ℤ) ^ r : ℤ) : GaussianInt)
        = (α ^ k * ⟨1, -1⟩ + β ^ k * ⟨1, 1⟩) * (α ^ k * ⟨1, 1⟩ + β ^ k * ⟨1, -1⟩) := hprod
      _ = (α ^ (2 * k) + β ^ (2 * k)) * ((⟨1, -1⟩ : GaussianInt) * ⟨1, 1⟩) +
            α ^ k * β ^ k * ((⟨1, -1⟩ : GaussianInt) ^ 2 + (⟨1, 1⟩ : GaussianInt) ^ 2) := by
          rw [pow_mul, pow_mul]; ring
      _ = 2 * (α ^ (2 * k) + β ^ (2 * k)) := by rw [hmul_two, hsq_sum_zero]; ring
  have htwo_br : 2 * ((b : ℤ) : GaussianInt) ^ r = α ^ (2 * k) + β ^ (2 * k) := by
    apply gaussianInt_cancel_intCast (M := 2) (by decide)
    calc (2 : GaussianInt) * (2 * ((b : ℤ) : GaussianInt) ^ r)
        = ((4 * (b : ℤ) ^ r : ℤ) : GaussianInt) := by push_cast; ring
      _ = (2 : GaussianInt) * (α ^ (2 * k) + β ^ (2 * k)) := by simpa using heq_311
  let A : GaussianInt := ∑ j ∈ Finset.range k, (α ^ 2) ^ (k - 1 - j) * (-β ^ 2) ^ j
  have hA_geom : A * (α ^ 2 + β ^ 2) = α ^ (2 * k) + β ^ (2 * k) := by
    have hg := geom_sum₂_mul (-β ^ 2) (α ^ 2) k
    have hA_eq : A = ∑ j ∈ Finset.range k, (-β ^ 2) ^ j * (α ^ 2) ^ (k - 1 - j) := by
      dsimp [A]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hsub : -β ^ 2 - α ^ 2 = -(α ^ 2 + β ^ 2) := by ring
    rw [← hA_eq, hsub, Odd.neg_pow hk_odd (β ^ 2), ← pow_mul, ← pow_mul] at hg
    linear_combination -hg
  have hαβ_sq_sum : α ^ 2 + β ^ 2 = ((2 * (c ^ 2 - d ^ 2) : ℤ) : GaussianInt) := by
    ext <;> simp [α, β, sq] <;> ring
  have hB_dvd_A : ((b : ℤ) : GaussianInt) ∣ A := by
    have hr_succ : r = (r - 1) + 1 := by omega
    have h2b_ne : (2 * (b : ℤ) : ℤ) ≠ 0 := by omega
    rcases hcd_sub with hpos | hneg
    · have hcancel : ((2 * (b : ℤ) : ℤ) : GaussianInt) * A =
          ((2 * (b : ℤ) : ℤ) : GaussianInt) * ((b : ℤ) : GaussianInt) ^ (r - 1) := by
        calc ((2 * (b : ℤ) : ℤ) : GaussianInt) * A
            = A * (α ^ 2 + β ^ 2) := by rw [hαβ_sq_sum, hpos]; ring
          _ = 2 * ((b : ℤ) : GaussianInt) ^ r := hA_geom.trans htwo_br.symm
          _ = ((2 * (b : ℤ) : ℤ) : GaussianInt) * ((b : ℤ) : GaussianInt) ^ (r - 1) := by
              conv_lhs => rw [hr_succ, pow_succ]
              push_cast
              ring
      have hA_val := gaussianInt_cancel_intCast h2b_ne hcancel
      rw [hA_val]
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
      rw [hr'', pow_succ]
      exact dvd_mul_left _ _
    · have hcancel : ((2 * (b : ℤ) : ℤ) : GaussianInt) * A =
          ((2 * (b : ℤ) : ℤ) : GaussianInt) * (-(((b : ℤ) : GaussianInt) ^ (r - 1))) := by
        calc ((2 * (b : ℤ) : ℤ) : GaussianInt) * A
            = -(A * (α ^ 2 + β ^ 2)) := by rw [hαβ_sq_sum, hneg]; push_cast; ring
          _ = -(2 * ((b : ℤ) : GaussianInt) ^ r) := by rw [hA_geom, htwo_br]
          _ = ((2 * (b : ℤ) : ℤ) : GaussianInt) * (-(((b : ℤ) : GaussianInt) ^ (r - 1))) := by
              conv_lhs => rw [hr_succ, pow_succ]
              push_cast
              ring
      have hA_val := gaussianInt_cancel_intCast h2b_ne hcancel
      rw [hA_val]
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
      rw [hr'', pow_succ]
      exact dvd_neg.mpr (dvd_mul_left _ _)
  have hB_dvd_αβ : ((b : ℤ) : GaussianInt) ∣ α ^ 2 - (-β ^ 2) := by
    rw [sub_neg_eq_add, hαβ_sq_sum]
    rcases hcd_sub with hpos | hneg
    · rw [hpos]; exact ⟨2, by push_cast; ring⟩
    · rw [hneg]; exact ⟨-2, by push_cast; ring⟩
  have hB_dvd_A_sub : ((b : ℤ) : GaussianInt) ∣
      A - (k : GaussianInt) * (β ^ 2) ^ (k - 1) := by
    have hsum_dvd : ((b : ℤ) : GaussianInt) ∣
        ∑ j ∈ Finset.range k,
          ((α ^ 2) ^ (k - 1 - j) * (-β ^ 2) ^ j - (-β ^ 2) ^ (k - 1)) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_eq : (k - 1 - j) + j = k - 1 := by omega
      have hpow_dvd : ((b : ℤ) : GaussianInt) ∣
          (α ^ 2) ^ (k - 1 - j) - (-β ^ 2) ^ (k - 1 - j) :=
        dvd_trans hB_dvd_αβ (sub_dvd_pow_sub_pow _ _ _)
      have hmul := dvd_mul_of_dvd_left hpow_dvd ((-β ^ 2) ^ j)
      rwa [sub_mul, ← pow_add, hj_eq] at hmul
    have hkm1_even : Even (k - 1) := by rcases hk_odd with ⟨s, rfl⟩; exact ⟨s, by omega⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hkm1_even.neg_pow] at hsum_dvd
    exact hsum_dvd
  rcases hk_odd with ⟨s, rfl⟩
  have hkm1 : 2 * s + 1 - 1 = 2 * s := by omega
  rw [hkm1] at hB_dvd_A_sub
  have hB_dvd_β2 : ((b : ℤ) : GaussianInt) ∣ β ^ 2 - ⟨0, -2 * c * d⟩ := by
    have hdiff : β ^ 2 - ⟨0, -2 * c * d⟩ = ((c ^ 2 - d ^ 2 : ℤ) : GaussianInt) := by
      ext
      · simp [β, sq]; ring
      · simp [β, sq]; ring
    rw [hdiff]
    rcases hcd_sub with hpos | hneg
    · rw [hpos]
    · rw [hneg]; exact ⟨-1, by push_cast; ring⟩
  have hpure_pow : (⟨0, -2 * c * d⟩ : GaussianInt) ^ (2 * s) =
      (((-1 : ℤ) ^ s * (2 * (m : ℤ) * (n : ℤ)) ^ (2 * s) : ℤ) : GaussianInt) := by
    have hsq : (⟨0, -2 * c * d⟩ : GaussianInt) ^ 2 =
        ((-(2 * (m : ℤ) * (n : ℤ)) ^ 2 : ℤ) : GaussianInt) := by
      ext
      · simp only [sq, Zsqrtd.re_mul, mul_zero, zero_add, Zsqrtd.re_intCast]
        linear_combination -4 * hcd_mul_sq
      · simp [sq]
    rw [pow_mul, hsq, ← Int.cast_pow]
    congr 1
    rw [neg_pow, ← pow_mul]
  have hB_dvd_βpow : ((b : ℤ) : GaussianInt) ∣
      (β ^ 2) ^ (2 * s) -
        (((-1 : ℤ) ^ s * (2 * (m : ℤ) * (n : ℤ)) ^ (2 * s) : ℤ) : GaussianInt) := by
    rw [← hpure_pow]
    exact dvd_trans hB_dvd_β2 (sub_dvd_pow_sub_pow _ _ (2 * s))
  have hB_dvd_prod_g : ((b : ℤ) : GaussianInt) ∣
      (((2 * s + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ s * (2 * (m : ℤ) * (n : ℤ)) ^ (2 * s) : ℤ) := by
    have h1 := dvd_sub hB_dvd_A hB_dvd_A_sub
    rw [sub_sub_cancel] at h1
    have h2 := dvd_mul_of_dvd_right hB_dvd_βpow ((2 * s + 1 : ℕ) : GaussianInt)
    rw [mul_sub] at h2
    have h3 := dvd_sub h1 h2
    rw [sub_sub_cancel] at h3
    convert h3 using 1
    push_cast
    ring
  have hB_dvd_prod_z : (b : ℤ) ∣
      ((2 * s + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ s * ((2 * m * n : ℕ) : ℤ) ^ (2 * s) := by
    simpa [mul_assoc] using int_dvd_of_gaussianInt_intCast_dvd hB_dvd_prod_g
  have hb_dvd_nat : b ∣ (2 * s + 1) * (2 * m * n) ^ (2 * s) := by
    have habs := Int.natAbs_dvd_natAbs.mpr hB_dvd_prod_z
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide,
      one_pow, mul_one, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_pow,
      Int.natAbs_natCast] at habs
  have hprim_mn := isPosPrimitive_of_euclid hn hmn hcop hpar
  have hb_cop_leg : b.Coprime (2 * m * n) := (nat_coprime_of_int_gcd hprim_mn.gcd_legs).symm
  exact (hb_cop_leg.pow_right (2 * s)).dvd_of_dvd_mul_right hb_dvd_nat

/-- It is impossible that both odd exponents `k > 1` and `r > 1` occur simultaneously, by combining
`sub_sq_dvd_odd_exp_of_gt_one`, `pow_ne_sq_add_succ_sq_of_odd`, and
`zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow`. -/
theorem not_gt_one_and_gt_one_exponents {m n r k : ℕ} {c d : ℤ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hadd_prime : (m + n).Prime) (hsub_prime : (m - n).Prime)
    (hr1 : 1 < r) (hk1 : 1 < k) (hk_odd : Odd k)
    (hpow_sum : (m + n) ^ (2 * r) + (m - n) ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k)
    (hp_form : ((2 * ((m + n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, -1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, 1⟩)
    (hq_form : ((2 * ((m - n : ℕ) : ℤ) ^ r : ℤ) : GaussianInt) =
      (⟨c, d⟩ : GaussianInt) ^ k * ⟨1, 1⟩ + (⟨c, -d⟩ : GaussianInt) ^ k * ⟨1, -1⟩)
    (hcd_sub : c ^ 2 - d ^ 2 = ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ∨
      c ^ 2 - d ^ 2 = -((m ^ 2 - n ^ 2 : ℕ) : ℤ))
    (hcd_mul_sq : (c * d) ^ 2 = ((m : ℤ) * (n : ℤ)) ^ 2) :
    False := by
  let p : ℕ := m + n
  let q : ℕ := m - n
  obtain ⟨hq_ge3, hp_ge5⟩ := three_le_sub_and_five_le_add hn hmn hpar hsub_prime
  have hdvd_k : m ^ 2 - n ^ 2 ∣ k :=
    sub_sq_dvd_odd_exp_of_gt_one hn hmn hcop hpar hr1 hk1 hk_odd
      hp_form hq_form hcd_sub hcd_mul_sq
  rw [Nat.sq_sub_sq] at hdvd_k
  obtain ⟨a, hk_eq⟩ := hdvd_k
  have ha_pos : 0 < a := by
    by_contra ha0
    obtain rfl : a = 0 := by omega
    omega
  have hk_odd' : Odd (p * q * a) := hk_eq ▸ hk_odd
  have hqa_odd : Odd (q * a) := by
    have hq_odd : Odd q := (Nat.odd_mul.mp (Nat.odd_mul.mp hk_odd').1).2
    have ha_odd : Odd a := (Nat.odd_mul.mp hk_odd').2
    exact hq_odd.mul ha_odd
  have hqa_ge3 : 3 ≤ q * a := by nlinarith
  let Y : ℕ := (m ^ 2 + n ^ 2) ^ (q * a)
  have hc_ge5 : 5 ≤ m ^ 2 + n ^ 2 := by nlinarith [hn, hmn]
  have hY_pos : 0 < Y := pow_pos (by omega) (q * a)
  have hY_ns : ¬ Nat.IsSumOfConsecutiveSquares Y := by
    rw [Nat.isSumOfConsecutiveSquares_iff]
    rintro ⟨w, hw⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · have hY_ge5 : 5 ≤ Y := le_trans hc_ge5 (Nat.le_self_pow (by omega) _)
      omega
    · exact pow_ne_sq_add_succ_sq_of_odd hqa_ge3 hqa_odd (by omega) (Nat.pos_of_ne_zero hw0) hw
  have hprim_mn := isPosPrimitive_of_euclid hn hmn hcop hpar
  have hbc_cop : (m ^ 2 - n ^ 2).Coprime (m ^ 2 + n ^ 2) :=
    nat_coprime_of_int_gcd hprim_mn.coprime_yz
  have hq_cop_c : q.Coprime (m ^ 2 + n ^ 2) :=
    hbc_cop.of_dvd_left ⟨p, (Nat.sq_sub_sq m n).trans (mul_comm p q)⟩
  have hqr_cop_Y : (q ^ r).Coprime Y := hq_cop_c.pow r (q * a)
  have heq_310 : (q ^ r) ^ 2 + p ^ (2 * r) = 2 * Y ^ p := by
    calc (q ^ r) ^ 2 + p ^ (2 * r)
        = p ^ (2 * r) + q ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]; ring
      _ = 2 * (m ^ 2 + n ^ 2) ^ k := hpow_sum
      _ = 2 * Y ^ p := by
          dsimp [Y]
          rw [← pow_mul, hk_eq]
          congr 2
          ring
  exact zhu_le_togbe_sq_add_prime_even_pow_ne_two_mul_pow
    hadd_prime hadd_prime (by omega : 3 < p) hY_ns
    (pow_pos (by omega) r) hY_pos (by omega : 0 < r) hqr_cop_Y heq_310

/-- Once `¬ (1 < k ∧ 1 < r)` holds for positive exponents `r, k` satisfying
`(m + n) ^ (2 * r) + (m - n) ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k`, both exponents equal `1`. -/
theorem exponents_eq_one {m n r k : ℕ}
    (hn : 0 < n) (hmn : n < m) (hpar : m % 2 ≠ n % 2) (hsub_prime : (m - n).Prime)
    (hr : 0 < r) (hk : 0 < k) (hnot : ¬ (1 < k ∧ 1 < r))
    (hpow_sum : (m + n) ^ (2 * r) + (m - n) ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k) :
    r = 1 ∧ k = 1 := by
  let p : ℕ := m + n
  let q : ℕ := m - n
  change p ^ (2 * r) + q ^ (2 * r) = 2 * (m ^ 2 + n ^ 2) ^ k at hpow_sum
  obtain ⟨hq_ge3, hp_ge5⟩ := three_le_sub_and_five_le_add hn hmn hpar hsub_prime
  have h2c : 2 * (m ^ 2 + n ^ 2) = p ^ 2 + q ^ 2 := two_mul_add_sq_eq_add_sq_add_sub_sq hmn
  have hor : k = 1 ∨ r = 1 := by omega
  rcases hor with rfl | rfl
  · refine ⟨?_, rfl⟩
    rw [pow_one, h2c] at hpow_sum
    by_contra hr_ne1
    have hp_lt : p ^ 2 < p ^ (2 * r) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hq_lt : q ^ 2 < q ^ (2 * r) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · refine ⟨rfl, ?_⟩
    rw [mul_one, ← h2c] at hpow_sum
    by_contra hk_ne1
    have hc_gt1 : 1 < m ^ 2 + n ^ 2 := by nlinarith
    have hc_lt : m ^ 2 + n ^ 2 < (m ^ 2 + n ^ 2) ^ k := by
      conv_lhs => rw [← pow_one (m ^ 2 + n ^ 2)]
      exact Nat.pow_lt_pow_right hc_gt1 (by omega)
    omega

/-! ### 7. Main Uniqueness Theorem, Terai Conjecture Bridge, and Concrete Witnesses -/

/-- For coprime positive integers `m > n > 0` of opposite parity such that
`(m ^ 2 + n ^ 2) % 8 = 5` and both `m + n` and `m - n` are primes, a triple of positive integers
`(x, y, z)` satisfies `x ^ 2 + (m ^ 2 - n ^ 2) ^ y = (m ^ 2 + n ^ 2) ^ z` if and only if
`(x, y, z) = (2 * m * n, 2, 2)`. -/
theorem eq_two_mul_and_two_of_sq_add_pow_eq_pow {m n x y z : ℕ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5)
    (hadd_prime : (m + n).Prime) (hsub_prime : (m - n).Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + (m ^ 2 - n ^ 2) ^ y = (m ^ 2 + n ^ 2) ^ z ↔
      x = 2 * m * n ∧ y = 2 ∧ z = 2 := by
  constructor
  · intro heq
    obtain ⟨r, k, u, v, rfl, rfl, hr_odd, hk_odd, _, hv_pos, hvu, huv_cop, huv_par,
        rfl, hb_pow, hc_pow⟩ :=
      exists_even_exponents_and_odd_euclid hn hmn hcop hpar hmod8 hx hy hz heq
    have hr_pos : 0 < r := by rcases hr_odd with ⟨t, rfl⟩; omega
    have hk_pos : 0 < k := by rcases hk_odd with ⟨t, rfl⟩; omega
    obtain ⟨huv_sub, huv_add, hpow_sum⟩ :=
      sub_and_add_eq_prime_pow_and_pow_sum hn hmn hpar hadd_prime hsub_prime hr_pos hk_odd
        hv_pos hvu huv_cop huv_par hb_pow hc_pow
    obtain ⟨c, d, hc_cd, _, _, hp_form, hq_form⟩ :=
      exists_gaussian_parametrization_and_two_mul_prime_pow hmn hk_odd hvu huv_cop huv_par
        huv_sub huv_add hc_pow
    obtain ⟨hcd_sub, hcd_mul_sq⟩ :=
      gaussian_dvd_prime_pow_and_abs_sq_sub_sq hn hmn hpar hmod8 hadd_prime hsub_prime hk_odd
        hc_cd hp_form hq_form
    have hnot : ¬ (1 < k ∧ 1 < r) := fun ⟨hk1, hr1⟩ ↦
      not_gt_one_and_gt_one_exponents hn hmn hcop hpar hadd_prime hsub_prime hr1 hk1 hk_odd
        hpow_sum hp_form hq_form hcd_sub hcd_mul_sq
    obtain ⟨rfl, rfl⟩ :=
      exponents_eq_one hn hmn hpar hsub_prime hr_pos hk_pos hnot hpow_sum
    rw [pow_one] at huv_sub huv_add
    have hu_eq : u = m := by omega
    have hv_eq : v = n := by omega
    exact ⟨by rw [hu_eq, hv_eq], rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hz_id : ((2 * m * n : ℕ) : ℤ) ^ 2 + ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ^ 2 =
        ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ^ 2 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hmn.le 2)]
      push_cast
      ring
    exact_mod_cast hz_id

/-- Terai's conjecture `Nat.TeraiPythagoreanConjectureFor` holds for every positive primitive
Pythagorean triple `(2 * m * n, m ^ 2 - n ^ 2, m ^ 2 + n ^ 2)` generated by coprime `m > n > 0` of
opposite parity with `(m ^ 2 + n ^ 2) % 8 = 5` and `m + n`, `m - n` both prime. -/
theorem teraiPythagoreanConjectureFor_euclid {m n : ℕ}
    (hn : 0 < n) (hmn : n < m) (hcop : m.Coprime n) (hpar : m % 2 ≠ n % 2)
    (hmod8 : (m ^ 2 + n ^ 2) % 8 = 5)
    (hadd_prime : (m + n).Prime) (hsub_prime : (m - n).Prime) :
    Nat.TeraiPythagoreanConjectureFor (2 * m * n) (m ^ 2 - n ^ 2) (m ^ 2 + n ^ 2) := by
  rw [Nat.teraiPythagoreanConjectureFor_iff]
  intro x y z hx hy hz hsol
  exact (eq_two_mul_and_two_of_sq_add_pow_eq_pow
    hn hmn hcop hpar hmod8 hadd_prime hsub_prime hx hy hz).mp hsol

/-- Concrete intended-domain witness `(m, n) = (5, 2)` (odd `m`, even `n`, `b = 3 * 7 = 21`,
`c = 29`): Terai's conjecture holds for `(20, 21, 29)`. -/
theorem teraiPythagoreanConjectureFor_20_21_29 :
    Nat.TeraiPythagoreanConjectureFor 20 21 29 :=
  teraiPythagoreanConjectureFor_euclid (m := 5) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete intended-domain witness `(m, n) = (6, 1)` (even `m`, odd `n`, `b = 5 * 7 = 35`,
`c = 37`): Terai's conjecture holds for `(12, 35, 37)`. -/
theorem teraiPythagoreanConjectureFor_12_35_37 :
    Nat.TeraiPythagoreanConjectureFor 12 35 37 :=
  teraiPythagoreanConjectureFor_euclid (m := 6) (n := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete intended-domain witness `(m, n) = (9, 2)` with both `b = 7 * 11 = 77` and
`c = 5 * 17 = 85` composite (outside prime and prime-power special cases): Terai's conjecture
holds for `(36, 77, 85)`. -/
theorem teraiPythagoreanConjectureFor_36_77_85 :
    Nat.TeraiPythagoreanConjectureFor 36 77 85 :=
  teraiPythagoreanConjectureFor_euclid (m := 9) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 8. Source Discrepancy Counterexamples -/

/-- Counterexample to the literal Section 3 step (lines 255–262 of `arXiv:2105.14814v1`) applying
Lemma 2 (`2 ∣ y`) to `(x, y) = ((p^r + q^r)/2, (p^r - q^r)/2)` and claiming `2 ∣ d` in
`x + i y = (c + i d)^k`: at the valid Theorem 1 input `(m, n) = (6, 1)` with solution `(12, 2, 2)`
(`r = k = 1`, `p = 7`, `q = 5`), `(p^1 - q^1)/2 = 1` is odd and `⟨6, 1⟩ = ⟨c, d⟩^1` forces
`d = 1` (odd). -/
theorem errata_section3_gaussian_even_imag_counterexample :
    let m : ℕ := 6
    let n : ℕ := 1
    let p : ℕ := m + n
    let q : ℕ := m - n
    0 < n ∧ n < m ∧ m.Coprime n ∧ m % 2 ≠ n % 2 ∧ (m ^ 2 + n ^ 2) % 8 = 5 ∧
      p.Prime ∧ q.Prime ∧
      12 ^ 2 + (m ^ 2 - n ^ 2) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 ∧
      ¬ 2 ∣ ((p ^ 1 - q ^ 1) / 2) ∧
      ¬ ∃ c d : ℤ, (2 : ℤ) ∣ d ∧
        (⟨(((p ^ 1 + q ^ 1 : ℕ) / 2 : ℕ) : ℤ),
          (((p ^ 1 - q ^ 1 : ℕ) / 2 : ℕ) : ℤ)⟩ : GaussianInt) =
          (⟨c, d⟩ : GaussianInt) ^ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  rintro ⟨c, d, hd, hpow⟩
  rw [pow_one] at hpow
  have him : (1 : ℤ) = d := by simpa using congrArg Zsqrtd.im hpow
  rw [← him] at hd
  omega

/-- Counterexample to the Abstract and Section 1 equivalence prose (lines 52–54, 89–92 of
`arXiv:2105.14814v1`) equating `b` being a product of two primes and `c ≡ 5 (mod 8)` with
Theorem 1's hypotheses (`m + n` and `m - n` both prime): `(m, n) = (11, 10)` gives the positive
primitive Pythagorean triple `(220, 21, 221)` with `2 ∣ 220`, `21 = 3 * 7` a product of two primes,
and `221 % 8 = 5`, yet neither `m + n = 21` nor `m - n = 1` is prime. -/
theorem errata_intro_two_primes_not_euclid_primes_counterexample :
    let m : ℕ := 11
    let n : ℕ := 10
    PythagoreanTriple.IsPosPrimitive ((2 * m * n : ℕ) : ℤ)
        ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      2 ∣ (2 * m * n) ∧
      (m ^ 2 - n ^ 2 = 3 * 7 ∧ Nat.Prime 3 ∧ Nat.Prime 7) ∧
      (m ^ 2 + n ^ 2) % 8 = 5 ∧
      ¬ (m + n).Prime ∧ ¬ (m - n).Prime := by
  refine ⟨isPosPrimitive_of_euclid (m := 11) (n := 10)
      (by decide) (by decide) (by decide) (by decide),
    by decide, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Witness to the display sign typo in Section 3 (line 218 of `arXiv:2105.14814v1`), where
`-(2 / (m^2 + n^2))^r = (-1)^r` includes a spurious minus sign (`m = 5, n = 2, r = 1`). -/
theorem errata_section3_jacobi_sign_typo :
    let m : ℕ := 5
    let n : ℕ := 2
    let r : ℕ := 1
    jacobiSym (-((2 * (n : ℤ) ^ 2) ^ r)) (m ^ 2 + n ^ 2) = (jacobiSym 2 (m ^ 2 + n ^ 2)) ^ r ∧
      -(jacobiSym 2 (m ^ 2 + n ^ 2)) ^ r ≠ (-1 : ℤ) ^ r := by
  have hj : jacobiSym 2 (5 ^ 2 + 2 ^ 2 : ℕ) = -1 :=
    jacobiSym_two_eq_neg_one_of_mod_eight (by decide)
  have hjneg : jacobiSym (-(2 * (2 : ℤ) ^ 2) ^ 1) (5 ^ 2 + 2 ^ 2 : ℕ) = -1 := by
    have h1 : jacobiSym (-1 * (2 ^ 3 : ℤ)) (5 ^ 2 + 2 ^ 2 : ℕ) = -1 := by
      rw [jacobiSym.mul_left, jacobiSym.pow_left]
      have hneg1 : jacobiSym (-1) (5 ^ 2 + 2 ^ 2 : ℕ) = 1 := by
        rw [jacobiSym.at_neg_one (by decide : Odd (5 ^ 2 + 2 ^ 2)),
          ZMod.χ₄_nat_one_mod_four (by decide)]
      rw [hneg1, hj]
      decide
    simpa using h1
  have hj29 : jacobiSym 2 29 = -1 := by simpa using hj
  refine ⟨?_, ?_⟩
  · simpa [hj29] using hjneg
  · simp [hj29]

end Papers.arxiv_2105_14814
