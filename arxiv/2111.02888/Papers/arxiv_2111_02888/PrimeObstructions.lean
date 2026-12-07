module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "Other special cases of a
   square problem", arXiv:2111.02888 (v2), https://arxiv.org/abs/2111.02888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02888.PrimeRatio
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Margin Inequalities, Quadratic Nonresidue Incongruences, and Prime-Power Obstructions

This module formalizes **Theorem 1**, **Theorem 2**, **Theorem 3**, and **Theorem 4** of Section 2
(*Our researches*) of Yasushi Ieno, *Other special cases of a square problem*
(`arXiv:2111.02888v2`, `square_problem_02.tex`, lines 106–172):

1. **Theorem 1** (`leg_sq_ge_two_mul_add_one`, `theorem1_inequalities`,
   `square_problem_02.tex:106–121`): in any rational-distance square configuration $(x, y, z)$, all
   eight margin inequalities hold:
   $$x^2 \ge 2 y + 1, \quad y^2 \ge 2 x + 1, \quad (z - x)^2 \ge 2 y + 1, \quad
     y^2 \ge 2(z - x) + 1,$$
   $$x^2 \ge 2(z - y) + 1, \quad (z - y)^2 \ge 2 x + 1, \quad (z - x)^2 \ge 2(z - y) + 1, \quad
     (z - y)^2 \ge 2(z - x) + 1.$$
2. **Theorem 2** (`prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one`,
   `theorem2_not_modEq_of_legendreSym_two_eq_neg_one`,
   `not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one`,
   `square_problem_02.tex:123–142`): for any odd prime $p$ with Legendre symbol
   $\left(\frac{2}{p}\right) = -1$ and any primitive rational-distance square configuration
   $(x, y, z)$, none of the four corner leg pairs can be congruent modulo $p$:
   $$x \not\equiv y \pmod{p}, \quad z - x \not\equiv y \pmod{p}, \quad
     x \not\equiv z - y \pmod{p}, \quad z - x \not\equiv z - y \pmod{p}.$$
   In particular, $p$ cannot divide both legs of any of the four corner right triangles.
3. **Theorem 3** (`even_leg_eq_of_odd_prime_leg`, `theorem3_not_odd_prime`,
   `square_problem_02.tex:146–161`): in any rational-distance square configuration $(x, y, z)$,
   neither $x$ nor $z - x$ can be an odd prime number.
4. **Theorem 4** (`even_leg_eq_of_prime_pow_of_not_dvd`,
   `theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one`,
   `square_problem_02.tex:163–172`): for any odd prime $p$ with $\left(\frac{2}{p}\right) = -1$ and
   any positive integer $n \ge 1$, in any primitive rational-distance square configuration
   $(x, y, z)$, neither $x$ nor $z - x$ can equal $p^n$.

## Main declarations

- `Papers.arxiv_2111_02888.leg_sq_ge_two_mul_add_one`: single-triangle inequality
  $a^2 \ge 2 b + 1 \wedge b^2 \ge 2 a + 1$.
- `Papers.arxiv_2111_02888.theorem1_inequalities`: Theorem 1 (all 8 margin inequalities).
- `Papers.arxiv_2111_02888.prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one`: if
  $a^2 + b^2$ is a square, $a \equiv b \pmod{p}$, and $\left(\frac{2}{p}\right) = -1$, then
  $p \mid a$ and $p \mid b$.
- `Papers.arxiv_2111_02888.theorem2_not_modEq_of_legendreSym_two_eq_neg_one`: Theorem 2.
- `Papers.arxiv_2111_02888.not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one`: $p$ does not
  divide both legs of any corner triangle when $\left(\frac{2}{p}\right) = -1$.
- `Papers.arxiv_2111_02888.even_leg_eq_of_odd_prime_leg`: if $x$ is an odd prime and $x^2 + y^2$
  is a square with $y > 0$, then $2 y = x^2 - 1$.
- `Papers.arxiv_2111_02888.theorem3_not_odd_prime`: Theorem 3.
- `Papers.arxiv_2111_02888.even_leg_eq_of_prime_pow_of_not_dvd`: if $p$ is an odd prime,
  $n \ge 1$, $x = p^n$, $y > 0$, $x^2 + y^2$ is a square, and $p$ does not divide both legs, then
  $2 y = x^2 - 1$.
- `Papers.arxiv_2111_02888.theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one`: Theorem 4.

## Source correspondence

- `square_problem_02.tex`:
  - **Theorem 1** (`lines 106–121`): `leg_sq_ge_two_mul_add_one`, `theorem1_inequalities`.
  - **Theorem 2** (`lines 123–142`): `prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one`,
    `theorem2_not_modEq_of_legendreSym_two_eq_neg_one`,
    `not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one`.
  - **Theorem 3** (`lines 146–161`): `even_leg_eq_of_odd_prime_leg`, `theorem3_not_odd_prime`.
  - **Theorem 4** (`lines 163–172`): `even_leg_eq_of_prime_pow_of_not_dvd`,
    `theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

/-! ### Theorem 1: Margin inequalities -/

/-- For any integer right triangle with positive legs $a, b > 0$ and square sum $a^2 + b^2$,
the hypotenuse is at least $\max(a + 1, b + 1)$, so $a^2 \ge 2 b + 1$ and $b^2 \ge 2 a + 1$
(`square_problem_02.tex:116–118`). -/
theorem leg_sq_ge_two_mul_add_one {a b : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hsq : IsSquare (a ^ 2 + b ^ 2)) :
    a ^ 2 ≥ 2 * b + 1 ∧ b ^ 2 ≥ 2 * a + 1 := by
  obtain ⟨r, hr⟩ := hsq
  let c : ℤ := |r|
  have hc_nonneg : 0 ≤ c := abs_nonneg r
  have hc_sq : c ^ 2 = a ^ 2 + b ^ 2 := by
    calc c ^ 2 = r * r := by rw [sq_abs, sq]
      _ = a ^ 2 + b ^ 2 := hr.symm
  have hbc : b + 1 ≤ c := by
    by_contra hlt
    have hcb : c ≤ b := by omega
    nlinarith
  have hac : a + 1 ≤ c := by
    by_contra hlt
    have hca : c ≤ a := by omega
    nlinarith
  have hbc2 : (b + 1) ^ 2 ≤ c ^ 2 := by nlinarith
  have hac2 : (a + 1) ^ 2 ≤ c ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1** (`square_problem_02.tex:106–121`): in any rational-distance square configuration
$(x, y, z)$, all eight quadratic-linear margin inequalities hold:
$x^2 \ge 2 y + 1$, $y^2 \ge 2 x + 1$, $(z - x)^2 \ge 2 y + 1$, $y^2 \ge 2(z - x) + 1$,
$x^2 \ge 2(z - y) + 1$, $(z - y)^2 \ge 2 x + 1$, $(z - x)^2 \ge 2(z - y) + 1$, and
$(z - y)^2 \ge 2(z - x) + 1$. -/
theorem theorem1_inequalities {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    x ^ 2 ≥ 2 * y + 1 ∧ y ^ 2 ≥ 2 * x + 1 ∧
      (z - x) ^ 2 ≥ 2 * y + 1 ∧ y ^ 2 ≥ 2 * (z - x) + 1 ∧
      x ^ 2 ≥ 2 * (z - y) + 1 ∧ (z - y) ^ 2 ≥ 2 * x + 1 ∧
      (z - x) ^ 2 ≥ 2 * (z - y) + 1 ∧ (z - y) ^ 2 ≥ 2 * (z - x) + 1 := by
  obtain ⟨hx_pos, hx_lt, hy_pos, hy_lt⟩ := pos_margins_of_isRationalDistanceSquare h
  have hzx_pos : 0 < z - x := by linarith
  have hzy_pos : 0 < z - y := by linarith
  obtain ⟨h1, h2⟩ := leg_sq_ge_two_mul_add_one hx_pos hy_pos h.isSquare_origin
  obtain ⟨h3, h4⟩ := leg_sq_ge_two_mul_add_one hzx_pos hy_pos h.isSquare_bottomRight
  obtain ⟨h5, h6⟩ := leg_sq_ge_two_mul_add_one hx_pos hzy_pos h.isSquare_topLeft
  obtain ⟨h7, h8⟩ := leg_sq_ge_two_mul_add_one hzx_pos hzy_pos h.isSquare_topRight
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### Theorem 2: Quadratic nonresidue incongruences modulo $p$ -/

/-- If $p$ is a prime with Legendre symbol $\left(\frac{2}{p}\right) = -1$ and $a^2 + b^2$ is a
square in $\mathbb{Z}$ with $a \equiv b \pmod{p}$, then $p \mid a$ and $p \mid b$
(`square_problem_02.tex:129–132`). -/
theorem prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one
    {p : ℕ} [Fact p.Prime] (hleg : legendreSym p 2 = -1)
    {a b : ℤ} (hsq : IsSquare (a ^ 2 + b ^ 2)) (hmod : a ≡ b [ZMOD (p : ℤ)]) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  obtain ⟨w, hw⟩ := hsq
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ a - b := hmod.symm.dvd
  have hdvd : (p : ℤ) ∣ w ^ 2 - 2 * b ^ 2 := by
    refine ⟨k * (a + b), ?_⟩
    linear_combination -hw + (a + b) * hk
  have hb_dvd : (p : ℤ) ∣ b := (legendreSym.prime_dvd_of_eq_neg_one hleg hdvd).2
  have ha_dvd : (p : ℤ) ∣ a := by
    convert dvd_add ⟨k, hk⟩ hb_dvd using 1
    ring
  exact ⟨ha_dvd, hb_dvd⟩

/-- **Theorem 2** (`square_problem_02.tex:123–142`): for any odd prime $p$ with
$\left(\frac{2}{p}\right) = -1$ and any primitive rational-distance square configuration
$(x, y, z)$,
$$x \not\equiv y \pmod{p}, \quad z - x \not\equiv y \pmod{p}, \quad
  x \not\equiv z - y \pmod{p}, \quad z - x \not\equiv z - y \pmod{p}.$$ -/
theorem theorem2_not_modEq_of_legendreSym_two_eq_neg_one
    {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) (hleg : legendreSym p 2 = -1)
    {x y z : ℤ} (h : IsPrimitiveRationalDistanceSquare x y z) :
    ¬ (x ≡ y [ZMOD (p : ℤ)]) ∧ ¬ (z - x ≡ y [ZMOD (p : ℤ)]) ∧
      ¬ (x ≡ z - y [ZMOD (p : ℤ)]) ∧ ¬ (z - x ≡ z - y [ZMOD (p : ℤ)]) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_gt_two : 2 < p := by
    have := hp_prime.two_le
    omega
  have h_origin : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c →
      ¬ (a ≡ b [ZMOD (p : ℤ)]) := by
    intro a b c hprim hmod
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨ha_dvd, hb_dvd⟩ :=
      prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one hleg hsq.isSquare_origin hmod
    have hmod_opp : c - a ≡ c - b [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : (c - b) - (c - a) = a - b := by ring
      rw [this]
      exact dvd_sub ha_dvd hb_dvd
    obtain ⟨hca_dvd, _⟩ :=
      prime_dvd_legs_of_modEq_of_legendreSym_two_eq_neg_one hleg hsq.isSquare_topRight hmod_opp
    have hc_dvd : (p : ℤ) ∣ c := by
      convert dvd_add ha_dvd hca_dvd using 1
      ring
    have hab_dvd : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd.mpr (Int.dvd_gcd ha_dvd hb_dvd)
    have habc_dvd : p ∣ Int.gcd (Int.gcd a b) c := Int.dvd_gcd hab_dvd hc_dvd
    rw [hprim.gcd_eq_one] at habc_dvd
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega) habc_dvd
  exact ⟨h_origin h, h_origin h.reflect_x, h_origin h.reflect_y, h_origin h.reflect_x.reflect_y⟩

/-- For any odd prime $p$ with $\left(\frac{2}{p}\right) = -1$ and any primitive rational-distance
square configuration $(x, y, z)$, $p$ cannot divide both legs of any of the four corner right
triangles (`square_problem_02.tex:134, 168, 181`). -/
theorem not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one
    {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) (hleg : legendreSym p 2 = -1)
    {x y z : ℤ} (h : IsPrimitiveRationalDistanceSquare x y z) :
    ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) ∧ ¬ ((p : ℤ) ∣ z - x ∧ (p : ℤ) ∣ y) ∧
      ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ z - y) ∧ ¬ ((p : ℤ) ∣ z - x ∧ (p : ℤ) ∣ z - y) := by
  obtain ⟨h1, h2, h3, h4⟩ := theorem2_not_modEq_of_legendreSym_two_eq_neg_one hp_odd hleg h
  have h_imp : ∀ {a b : ℤ}, (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b → a ≡ b [ZMOD (p : ℤ)] := by
    rintro a b ⟨ha, hb⟩
    exact Int.modEq_iff_dvd.mpr (dvd_sub hb ha)
  exact ⟨fun hxy ↦ h1 (h_imp hxy), fun hzxy ↦ h2 (h_imp hzxy),
    fun hxzy ↦ h3 (h_imp hxzy), fun hzxzy ↦ h4 (h_imp hzxzy)⟩

/-! ### Theorem 3: Neither $x$ nor $z - x$ is an odd prime -/

private lemma eq_one_and_eq_self_of_mul_eq_prime {a b p : ℤ}
    (ha : 0 < a) (hb : 1 < b) (hp : Nat.Prime p.natAbs) (hmul : a * b = p) :
    a = 1 ∧ b = p := by
  have hdvd : a.natAbs ∣ p.natAbs := ⟨b.natAbs, by rw [← Int.natAbs_mul, hmul]⟩
  rcases hp.eq_one_or_self_of_dvd a.natAbs hdvd with ha1 | haself
  · have ha_eq : a = 1 := by
      have := Int.natAbs_of_nonneg ha.le
      omega
    rw [ha_eq, one_mul] at hmul
    exact ⟨ha_eq, hmul⟩
  · exfalso
    have hap : a = p := by
      have hp_pos : 0 < p := by nlinarith
      have := Int.natAbs_of_nonneg ha.le
      have := Int.natAbs_of_nonneg hp_pos.le
      omega
    nlinarith

/-- If $x$ is a positive odd prime, $y > 0$, and $x^2 + y^2$ is a square, then $y$ is uniquely
determined by $x$ via $2 y = x^2 - 1$ (`square_problem_02.tex:151–154`). -/
theorem even_leg_eq_of_odd_prime_leg {x y : ℤ}
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hx_odd : x % 2 = 1)
    (hx_prime : Nat.Prime x.natAbs) (hsq : IsSquare (x ^ 2 + y ^ 2)) :
    2 * y = x ^ 2 - 1 := by
  obtain ⟨k, u, v, hk_pos, _, hv_pos, hvu, _, _, hx_eq, hy_eq⟩ :=
    exists_scaled_euclid_of_odd_leg hx_pos hy_pos hx_odd hsq
  have hkuv_pos : 0 < k * (u - v) := mul_pos hk_pos (by linarith)
  have huv_gt : 1 < u + v := by linarith
  have hmul : (k * (u - v)) * (u + v) = x := by
    calc (k * (u - v)) * (u + v) = k * (u ^ 2 - v ^ 2) := by ring
      _ = x := hx_eq.symm
  obtain ⟨hkuv_one, huv_eq⟩ := eq_one_and_eq_self_of_mul_eq_prime hkuv_pos huv_gt hx_prime hmul
  have hk_one : k = 1 := by
    have : u - v ≥ 1 := by linarith
    nlinarith
  have huv_sub : u - v = 1 := by
    rw [hk_one, one_mul] at hkuv_one
    exact hkuv_one
  calc 2 * y = 4 * k * u * v := by linarith
    _ = 4 * u * v := by rw [hk_one]; ring
    _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
    _ = x ^ 2 - 1 := by rw [huv_eq, huv_sub]; ring

/-- **Theorem 3** (`square_problem_02.tex:146–161`): in any rational-distance square configuration
$(x, y, z)$, neither $x$ nor $z - x$ can be an odd prime number. -/
theorem theorem3_not_odd_prime {x y z : ℤ} (h : IsRationalDistanceSquare x y z) :
    ¬ (x % 2 = 1 ∧ Nat.Prime x.natAbs) ∧
      ¬ ((z - x) % 2 = 1 ∧ Nat.Prime (z - x).natAbs) := by
  have h_left : ∀ {a b c : ℤ}, IsRationalDistanceSquare a b c →
      ¬ (a % 2 = 1 ∧ Nat.Prime a.natAbs) := by
    rintro a b c hsq ⟨ha_odd, ha_prime⟩
    obtain ⟨ha_pos, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hcb_pos : 0 < c - b := by linarith
    have hy1 := even_leg_eq_of_odd_prime_leg ha_pos hb_pos ha_odd ha_prime hsq.isSquare_origin
    have hy2 := even_leg_eq_of_odd_prime_leg ha_pos hcb_pos ha_odd ha_prime hsq.isSquare_topLeft
    exact lemma2_not_on_midline (Or.inr (by linarith)) hsq
  exact ⟨h_left h, h_left h.reflect_x⟩

/-! ### Theorem 4: Prime-power obstructions for primes with $\left(\frac{2}{p}\right) = -1$ -/

private lemma prime_dvd_of_gt_one_of_dvd_prime_pow
    {p n : ℕ} (hp : Nat.Prime p) {d : ℤ} (hd_gt : 1 < d) (hdvd : d ∣ (p : ℤ) ^ n) :
    (p : ℤ) ∣ d := by
  have hd_nat_ne_one : d.natAbs ≠ 1 := by omega
  let q : ℕ := d.natAbs.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hd_nat_ne_one
  have hq_dvd_d : q ∣ d.natAbs := Nat.minFac_dvd d.natAbs
  have hd_dvd_pn : d.natAbs ∣ p ^ n := by
    have : d.natAbs ∣ ((p : ℤ) ^ n).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_d hd_dvd_pn)
  have hqp : q = p := by
    rcases (Nat.dvd_prime hp).mp hq_dvd_p with hq1 | hqp
    · exact False.elim (hq_prime.ne_one hq1)
    · exact hqp
  rw [hqp] at hq_dvd_d
  exact Int.natCast_dvd.mpr hq_dvd_d

/-- If $p$ is an odd prime, $n \ge 1$, $x = p^n$, $y > 0$, $x^2 + y^2$ is a square, and $p$ does
not divide both $x$ and $y$, then $y$ is uniquely determined by $x$ via $2 y = x^2 - 1$
(`square_problem_02.tex:167–169`). -/
theorem even_leg_eq_of_prime_pow_of_not_dvd
    {p n : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) (hn : 0 < n)
    {x y : ℤ} (hx_eq : x = (p : ℤ) ^ n) (hy_pos : 0 < y)
    (hnot_dvd : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) (hsq : IsSquare (x ^ 2 + y ^ 2)) :
    2 * y = x ^ 2 - 1 := by
  have hp_pos : 0 < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hx_odd : x % 2 = 1 := by
    rw [hx_eq]
    have hp_odd_z : (p : ℤ) % 2 = 1 := by omega
    clear hx_eq hx_pos hnot_dvd hsq
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simpa using hp_odd_z
      · rw [pow_succ, Int.mul_emod, ih hm_pos, hp_odd_z]; decide
  obtain ⟨k, u, v, hk_pos, _, hv_pos, hvu, huv_cop, _, hx_k, hy_k⟩ :=
    exists_scaled_euclid_of_odd_leg hx_pos hy_pos hx_odd hsq
  have hk_one : k = 1 := by
    by_contra hk_ne
    have hk_gt : 1 < k := by omega
    have hk_dvd_x : k ∣ (p : ℤ) ^ n := ⟨u ^ 2 - v ^ 2, by linarith⟩
    have hp_dvd_k : (p : ℤ) ∣ k := prime_dvd_of_gt_one_of_dvd_prime_pow hp hk_gt hk_dvd_x
    have hp_dvd_x : (p : ℤ) ∣ x := dvd_trans hp_dvd_k ⟨u ^ 2 - v ^ 2, hx_k⟩
    have hp_dvd_y : (p : ℤ) ∣ y := dvd_trans hp_dvd_k ⟨2 * u * v, by linarith⟩
    exact hnot_dvd ⟨hp_dvd_x, hp_dvd_y⟩
  have huv_prod : (u - v) * (u + v) = (p : ℤ) ^ n := by
    calc (u - v) * (u + v) = 1 * (u ^ 2 - v ^ 2) := by ring
      _ = x := by rw [← hk_one, ← hx_k]
      _ = (p : ℤ) ^ n := hx_eq
  have huv_sub_one : u - v = 1 := by
    by_contra hsub_ne
    have hsub_gt : 1 < u - v := by omega
    have hadd_gt : 1 < u + v := by linarith
    have hp_sub : (p : ℤ) ∣ u - v :=
      prime_dvd_of_gt_one_of_dvd_prime_pow hp hsub_gt ⟨u + v, huv_prod.symm⟩
    have hp_add : (p : ℤ) ∣ u + v :=
      prime_dvd_of_gt_one_of_dvd_prime_pow hp hadd_gt ⟨u - v, by linarith⟩
    have hp_2u : (p : ℤ) ∣ 2 * u := by
      convert dvd_add hp_add hp_sub using 1; ring
    have hp_2v : (p : ℤ) ∣ 2 * v := by
      convert dvd_sub hp_add hp_sub using 1; ring
    have hp2_cop : IsCoprime (p : ℤ) 2 := by
      have : (p : ℤ) % 2 = 1 := by omega
      exact ⟨1, -((p : ℤ) / 2), by omega⟩
    have hp_u : (p : ℤ) ∣ u := hp2_cop.dvd_of_dvd_mul_left hp_2u
    have hp_v : (p : ℤ) ∣ v := hp2_cop.dvd_of_dvd_mul_left hp_2v
    have hp_gcd : p ∣ Int.gcd u v := Int.dvd_gcd hp_u hp_v
    rw [huv_cop] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  have huv_add : u + v = x := by
    calc u + v = (u - v) * (u + v) := by rw [huv_sub_one, one_mul]
      _ = x := by rw [huv_prod, ← hx_eq]
  calc 2 * y = 4 * k * u * v := by linarith
    _ = 4 * u * v := by rw [hk_one]; ring
    _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
    _ = x ^ 2 - 1 := by rw [huv_add, huv_sub_one]; ring

/-- **Theorem 4** (`square_problem_02.tex:163–172`): for any odd prime $p$ with Legendre symbol
$\left(\frac{2}{p}\right) = -1$, any positive integer $n \ge 1$, and any primitive
rational-distance square configuration $(x, y, z)$, $x \ne p^n$ and $z - x \ne p^n$. -/
theorem theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    {p n : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) (hleg : legendreSym p 2 = -1) (hn : 0 < n)
    {x y z : ℤ} (h : IsPrimitiveRationalDistanceSquare x y z) :
    x ≠ (p : ℤ) ^ n ∧ z - x ≠ (p : ℤ) ^ n := by
  have hp_prime : Nat.Prime p := Fact.out
  have h_left : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c → a ≠ (p : ℤ) ^ n := by
    intro a b c hprim ha_eq
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨_, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hcb_pos : 0 < c - b := by linarith
    obtain ⟨hnot_ab, _, hnot_acb, _⟩ :=
      not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hp_odd hleg hprim
    have hy1 := even_leg_eq_of_prime_pow_of_not_dvd
      hp_prime hp_odd hn ha_eq hb_pos hnot_ab hsq.isSquare_origin
    have hy2 := even_leg_eq_of_prime_pow_of_not_dvd
      hp_prime hp_odd hn ha_eq hcb_pos hnot_acb hsq.isSquare_topLeft
    exact lemma2_not_on_midline (Or.inr (by linarith)) hsq
  exact ⟨h_left h, h_left h.reflect_x⟩

end Papers.arxiv_2111_02888

end
