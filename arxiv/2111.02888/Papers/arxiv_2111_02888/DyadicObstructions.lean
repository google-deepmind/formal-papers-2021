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

public import Papers.arxiv_2111_02888.PrimeObstructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Dyadic-Dominant Even-Margin Obstructions (Theorem 5 and Corollary 5.1)

This module formalizes **Theorem 5** and **Corollary 5.1** of Section 2 (*Our researches*) of
Yasushi Ieno, *Other special cases of a square problem* (`arXiv:2111.02888v2`,
`square_problem_02.tex`, lines 174–201):

1. **Theorem 5** (`odd_leg_mod_four_eq_three_of_dyadic_dominant`,
   `theorem5_not_dyadic_dominant_even_margin`, `theorem5_not_dyadic_dominant_prod`,
   `square_problem_02.tex:174–193`): for odd primes $p_1, \dots, p_j$ each satisfying
   $p_i \equiv 1 \pmod{4}$ or $\left(\frac{2}{p_i}\right) = -1$, and exponents
   $l_1, \dots, l_j \in \mathbb{N}$ with $\prod_{i=1}^j p_i^{l_i} < 2^h$ (so $h \ge 1$), neither $y$
   nor $z - y$ can equal $2^{h+1} \prod_{i=1}^j p_i^{l_i}$ in any primitive rational-distance
   square configuration $(x, y, z)$.
2. **Corollary 5.1** (`corollary5_1_not_pow_two`, `square_problem_02.tex:197–201`): for any positive
   integer $h \ge 1$, neither $y$ nor $z - y$ can equal $2^{h+1}$ in any primitive rational-distance
   square configuration $(x, y, z)$.

## Main declarations

- `Papers.arxiv_2111_02888.odd_leg_mod_four_eq_three_of_dyadic_dominant`: single-triangle
  congruence step $a \equiv 3 \pmod{4}$ for Theorem 5.
- `Papers.arxiv_2111_02888.theorem5_not_dyadic_dominant_even_margin`: Theorem 5 (general odd
  dyadic-dominated factor $m < 2^h$).
- `Papers.arxiv_2111_02888.theorem5_not_dyadic_dominant_prod`: Theorem 5 (indexed prime-power
  product form).
- `Papers.arxiv_2111_02888.corollary5_1_not_pow_two`: Corollary 5.1 ($y \ne 2^{h+1}$ and
  $z - y \ne 2^{h+1}$).

## Source correspondence

- `square_problem_02.tex`:
  - **Theorem 5** (`lines 174–193`): `odd_leg_mod_four_eq_three_of_dyadic_dominant`,
    `theorem5_not_dyadic_dominant_even_margin`, `theorem5_not_dyadic_dominant_prod`.
  - **Corollary 5.1 & Remark 5.1** (`lines 197–201`): `corollary5_1_not_pow_two`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

/-! ### Theorem 5 and Corollary 5.1: Dyadic-dominant even margins -/

private lemma nat_mod_four_eq_one_of_prime_dvd :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos hprime
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · let p : ℕ := n.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨q, hq_eq⟩ := Nat.minFac_dvd n
      have hq_pos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq_eq
        omega
      have hq_lt : q < n := by
        have hp_gt : 1 < p := hp_prime.one_lt
        nlinarith
      have hp_mod : p % 4 = 1 := hprime p hp_prime hp_dvd
      have hq_mod : q % 4 = 1 := ih q hq_lt hq_pos (fun r hr hrd ↦
        hprime r hr (dvd_trans hrd ⟨p, by rw [hq_eq, mul_comm]⟩))
      rw [hq_eq, Nat.mul_mod, hp_mod, hq_mod]

private lemma int_mod_four_eq_one_of_prime_dvd {k : ℤ} (hk_pos : 0 < k)
    (h : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ k → p % 4 = 1) : k % 4 = 1 := by
  have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk_pos.ne'
  have hmod : k.natAbs % 4 = 1 :=
    nat_mod_four_eq_one_of_prime_dvd k.natAbs hpos (fun p hp hpd ↦
      h p hp (hkn ▸ Int.natCast_dvd_natCast.mpr hpd))
  omega

/-- Single-triangle congruence step of **Theorem 5** (`square_problem_02.tex:179–190`): if $a > 0$
is odd, $b = 2^{h+1} m$ with $0 < m < 2^h$ (so $h \ge 1$), $a^2 + b^2$ is a square, and every
prime divisor $p$ of $m$ either satisfies $p \equiv 1 \pmod{4}$ or does not divide both $a$ and
$b$, then $a \equiv 3 \pmod{4}$. -/
theorem odd_leg_mod_four_eq_three_of_dyadic_dominant
    {a b m : ℤ} {h_exp : ℕ}
    (ha_pos : 0 < a) (ha_odd : a % 2 = 1)
    (hm_pos : 0 < m) (hm_lt : m < (2 : ℤ) ^ h_exp)
    (hb_eq : b = (2 : ℤ) ^ (h_exp + 1) * m)
    (hprimes : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ m →
      p % 4 = 1 ∨ ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b))
    (hsq : IsSquare (a ^ 2 + b ^ 2)) :
    a % 4 = 3 := by
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  obtain ⟨k, u, v, hk_pos, hk_odd, hv_pos, hvu, _, huv_par, ha_k, hb_k⟩ :=
    exists_scaled_euclid_of_odd_leg ha_pos hb_pos ha_odd hsq
  have hkuv : k * u * v = (2 : ℤ) ^ h_exp * m := by
    have : 2 * (k * u * v) = 2 * ((2 : ℤ) ^ h_exp * m) := by
      calc 2 * (k * u * v) = 2 * k * u * v := by ring
        _ = b := hb_k.symm
        _ = (2 : ℤ) ^ (h_exp + 1) * m := hb_eq
        _ = 2 * ((2 : ℤ) ^ h_exp * m) := by rw [pow_succ']; ring
    linarith
  have hk_mod4 : k % 4 = 1 := by
    apply int_mod_four_eq_one_of_prime_dvd hk_pos
    intro p hp hp_dvd_k
    have hp_odd_z : (p : ℤ) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one (p : ℤ) with hp2 | hp2
      · exfalso
        have h2k : (2 : ℤ) ∣ k := dvd_trans (Int.dvd_of_emod_eq_zero hp2) hp_dvd_k
        omega
      · exact hp2
    have hp_cop_2 : IsCoprime (p : ℤ) 2 := ⟨1, -((p : ℤ) / 2), by omega⟩
    have hp_cop_2h : IsCoprime (p : ℤ) ((2 : ℤ) ^ h_exp) := IsCoprime.pow_right hp_cop_2
    have hp_dvd_2hm : (p : ℤ) ∣ (2 : ℤ) ^ h_exp * m :=
      dvd_trans hp_dvd_k ⟨u * v, by linarith⟩
    have hp_dvd_m : (p : ℤ) ∣ m := hp_cop_2h.dvd_of_dvd_mul_left hp_dvd_2hm
    have hp_dvd_a : (p : ℤ) ∣ a := dvd_trans hp_dvd_k ⟨u ^ 2 - v ^ 2, ha_k⟩
    have hp_dvd_b : (p : ℤ) ∣ b := dvd_trans hp_dvd_k ⟨2 * u * v, by linarith⟩
    rcases hprimes p hp hp_dvd_m with hp4 | hnot_ab
    · exact hp4
    · exact False.elim (hnot_ab ⟨hp_dvd_a, hp_dvd_b⟩)
  have hu_even : u % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
    · exact hu2
    · exfalso
      have hku_odd : (k * u) % 2 = 1 := by rw [Int.mul_emod, hk_odd, hu2]; decide
      have h2_cop_ku : IsCoprime (2 : ℤ) (k * u) :=
        IsCoprime.symm ⟨1, -((k * u) / 2), by omega⟩
      have h2h_cop_ku : IsCoprime ((2 : ℤ) ^ h_exp) (k * u) := IsCoprime.pow_left h2_cop_ku
      have h2h_dvd_v : (2 : ℤ) ^ h_exp ∣ v :=
        h2h_cop_ku.dvd_of_dvd_mul_left ⟨m, by linarith⟩
      have h2h_le_v : (2 : ℤ) ^ h_exp ≤ v := Int.le_of_dvd hv_pos h2h_dvd_v
      have hu_cop_2 : IsCoprime u (2 : ℤ) := ⟨1, -(u / 2), by omega⟩
      have hu_cop_2h : IsCoprime u ((2 : ℤ) ^ h_exp) := IsCoprime.pow_right hu_cop_2
      have hu_dvd_m : u ∣ m :=
        hu_cop_2h.dvd_of_dvd_mul_left ⟨k * v, by linarith⟩
      have hu_le_m : u ≤ m := Int.le_of_dvd hm_pos hu_dvd_m
      linarith
  have hv_odd : v % 2 = 1 := by omega
  have hu2_mod4 : u ^ 2 % 4 = 0 := by
    obtain ⟨u₀, rfl⟩ := Int.dvd_of_emod_eq_zero hu_even
    have : (2 * u₀) ^ 2 = 4 * u₀ ^ 2 := by ring
    rw [this, Int.mul_emod_right]
  have hv2_mod4 : v ^ 2 % 4 = 1 := by
    have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
    rcases hv4 with hv4 | hv4 <;>
    · rw [sq, Int.mul_emod, hv4]; decide
  have huv2_mod4 : (u ^ 2 - v ^ 2) % 4 = 3 := by omega
  rw [ha_k, Int.mul_emod, hk_mod4, huv2_mod4]
  decide

/-- **Theorem 5** (`square_problem_02.tex:174–193`): in any primitive rational-distance square
configuration $(x, y, z)$, if $m$ is a positive odd integer with $m < 2^h$ (so $h \ge 1$) such that
every prime factor $p$ of $m$ satisfies $p \equiv 1 \pmod{4}$ or $\left(\frac{2}{p}\right) = -1$,
then $y \ne 2^{h+1} m$ and $z - y \ne 2^{h+1} m$. (Evenness of $y$ or $z - y$ automatically forces
$x$ to be odd.) -/
theorem theorem5_not_dyadic_dominant_even_margin
    {x y z m : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hm_pos : 0 < m) (hm_odd : m % 2 = 1) (hm_lt : m < (2 : ℤ) ^ h_exp)
    (hprimes : ∀ p : ℕ, (hp : Nat.Prime p) → (p : ℤ) ∣ m →
      p % 4 = 1 ∨ @legendreSym p ⟨hp⟩ 2 = -1) :
    y ≠ (2 : ℤ) ^ (h_exp + 1) * m ∧ z - y ≠ (2 : ℤ) ^ (h_exp + 1) * m := by
  have h_y : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c →
      b ≠ (2 : ℤ) ^ (h_exp + 1) * m := by
    intro a b c hprim hb_eq
    have hb_even : b % 2 = 0 := by
      have h2b : (2 : ℤ) ∣ b := by
        rw [hb_eq, pow_succ']
        exact ⟨(2 : ℤ) ^ h_exp * m, by ring⟩
      exact Int.emod_eq_zero_of_dvd h2b
    have hpar := even_z_and_odd_even_of_isPrimitive hprim
    have ha_odd : a % 2 = 1 := by omega
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨ha_pos, ha_lt, _, _⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hca_pos : 0 < c - a := by linarith
    have hc_even : c % 2 = 0 := hpar.1
    have hca_odd : (c - a) % 2 = 1 := by omega
    have hprimes_origin : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ m →
        p % 4 = 1 ∨ ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
      intro p hp hp_m
      have : Fact p.Prime := ⟨hp⟩
      rcases hprimes p hp hp_m with hp4 | hleg
      · exact Or.inl hp4
      · have hp_odd : p % 2 = 1 := by
          by_contra hp_even
          have h2p : (2 : ℤ) ∣ (p : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
          have h2m : (2 : ℤ) ∣ m := dvd_trans h2p hp_m
          omega
        exact Or.inr
          (not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hp_odd hleg hprim).1
    have hprimes_bottomRight : ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ m →
        p % 4 = 1 ∨ ¬ ((p : ℤ) ∣ c - a ∧ (p : ℤ) ∣ b) := by
      intro p hp hp_m
      have : Fact p.Prime := ⟨hp⟩
      rcases hprimes p hp hp_m with hp4 | hleg
      · exact Or.inl hp4
      · have hp_odd : p % 2 = 1 := by
          by_contra hp_even
          have h2p : (2 : ℤ) ∣ (p : ℤ) := Int.dvd_of_emod_eq_zero (by omega)
          have h2m : (2 : ℤ) ∣ m := dvd_trans h2p hp_m
          omega
        exact Or.inr
          (not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hp_odd hleg hprim).2.1
    have ha_mod4 : a % 4 = 3 :=
      odd_leg_mod_four_eq_three_of_dyadic_dominant
        ha_pos ha_odd hm_pos hm_lt hb_eq hprimes_origin hsq.isSquare_origin
    have hca_mod4 : (c - a) % 4 = 3 :=
      odd_leg_mod_four_eq_three_of_dyadic_dominant
        hca_pos hca_odd hm_pos hm_lt hb_eq hprimes_bottomRight hsq.isSquare_bottomRight
    have hc4 : (4 : ℤ) ∣ c := four_dvd_z_of_odd_x hsq ha_odd
    omega
  exact ⟨h_y h, h_y h.reflect_y⟩

private lemma odd_prod_prime_pow {j : ℕ} (p l : Fin j → ℕ)
    (hp_odd : ∀ i : Fin j, p i % 2 = 1) :
    (∏ i : Fin j, (p i : ℤ) ^ (l i)) % 2 = 1 := by
  have hnat : (∏ i : Fin j, (p i) ^ (l i)) % 2 = 1 := by
    induction j with
    | zero => rfl
    | succ n ih =>
      rw [Fin.prod_univ_castSucc, Nat.mul_mod]
      have h1 : (∏ i : Fin n, p i.castSucc ^ l i.castSucc) % 2 = 1 :=
        ih (fun i ↦ p i.castSucc) (fun i ↦ l i.castSucc) (fun i ↦ hp_odd i.castSucc)
      have h2 : (p (Fin.last n) ^ l (Fin.last n)) % 2 = 1 := by
        have hp_last := hp_odd (Fin.last n)
        clear ih h1 hp_odd
        induction (l (Fin.last n)) with
        | zero => rfl
        | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm, hp_last]
      rw [h1, h2]
  have hcast : (∏ i : Fin j, (p i : ℤ) ^ (l i)) = ((∏ i : Fin j, (p i) ^ (l i) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hcast]
  omega

private lemma exists_fin_of_prime_dvd_prod {j : ℕ} {q : ℕ} (hq : Nat.Prime q)
    (p l : Fin j → ℕ) (hp : ∀ i : Fin j, Nat.Prime (p i))
    (hdvd : (q : ℤ) ∣ ∏ i : Fin j, (p i : ℤ) ^ (l i)) :
    ∃ i : Fin j, q = p i := by
  have hdvd_nat : q ∣ ∏ i : Fin j, (p i) ^ (l i) := by
    have hcast : ((∏ i : Fin j, (p i) ^ (l i) : ℕ) : ℤ) = ∏ i : Fin j, (p i : ℤ) ^ (l i) := by
      push_cast; rfl
    rw [← hcast] at hdvd
    exact Int.natCast_dvd_natCast.mp hdvd
  clear hdvd
  induction j with
  | zero =>
    exact False.elim (hq.not_dvd_one hdvd_nat)
  | succ n ih =>
    rw [Fin.prod_univ_castSucc] at hdvd_nat
    rcases hq.dvd_mul.mp hdvd_nat with h1 | h2
    · obtain ⟨i, hi⟩ :=
        ih (fun i ↦ p i.castSucc) (fun i ↦ l i.castSucc) (fun i ↦ hp i.castSucc) h1
      exact ⟨i.castSucc, hi⟩
    · have hq_pi : q ∣ p (Fin.last n) := hq.dvd_of_dvd_pow h2
      rcases (Nat.dvd_prime (hp (Fin.last n))).mp hq_pi with hq1 | hq_eq
      · exact False.elim (hq.ne_one hq1)
      · exact ⟨Fin.last n, hq_eq⟩

/-- **Theorem 5 (indexed prime-power product form)** (`square_problem_02.tex:174–176`): for odd
primes $p_1, \dots, p_j$ each satisfying $p_i \equiv 1 \pmod{4}$ or
$\left(\frac{2}{p_i}\right) = -1$ and exponents $l_1, \dots, l_j \in \mathbb{N}$ with
$\prod_{i=1}^j p_i^{l_i} < 2^h$ (so $h \ge 1$), neither $y$ nor $z - y$ can equal
$2^{h+1} \prod_{i=1}^j p_i^{l_i}$ in any primitive rational-distance square configuration
$(x, y, z)$. -/
theorem theorem5_not_dyadic_dominant_prod
    {x y z : ℤ} {h_exp j : ℕ} (p l : Fin j → ℕ)
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hp_prime : ∀ i : Fin j, Nat.Prime (p i))
    (hp_odd : ∀ i : Fin j, p i % 2 = 1)
    (hp_cond : ∀ i : Fin j, p i % 4 = 1 ∨ @legendreSym (p i) ⟨hp_prime i⟩ 2 = -1)
    (hprod_lt : (∏ i : Fin j, (p i : ℤ) ^ (l i)) < (2 : ℤ) ^ h_exp) :
    y ≠ (2 : ℤ) ^ (h_exp + 1) * (∏ i : Fin j, (p i : ℤ) ^ (l i)) ∧
      z - y ≠ (2 : ℤ) ^ (h_exp + 1) * (∏ i : Fin j, (p i : ℤ) ^ (l i)) := by
  have hm_pos : 0 < (∏ i : Fin j, (p i : ℤ) ^ (l i)) := by
    apply Finset.prod_pos
    intro i _
    have : 0 < (p i : ℤ) := Int.natCast_pos.mpr (hp_prime i).pos
    positivity
  have hm_odd : (∏ i : Fin j, (p i : ℤ) ^ (l i)) % 2 = 1 :=
    odd_prod_prime_pow p l hp_odd
  apply theorem5_not_dyadic_dominant_even_margin h hm_pos hm_odd hprod_lt
  intro q hq hq_dvd
  obtain ⟨i, rfl⟩ := exists_fin_of_prime_dvd_prod hq p l hp_prime hq_dvd
  exact hp_cond i

/-- **Corollary 5.1** (`square_problem_02.tex:197–201`): for any positive integer $h \ge 1$ and any
primitive rational-distance square configuration $(x, y, z)$, $y \ne 2^{h+1}$ and
$z - y \ne 2^{h+1}$. -/
theorem corollary5_1_not_pow_two
    {x y z : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z) (hh : 0 < h_exp) :
    y ≠ (2 : ℤ) ^ (h_exp + 1) ∧ z - y ≠ (2 : ℤ) ^ (h_exp + 1) := by
  have h1_lt : (1 : ℤ) < (2 : ℤ) ^ h_exp := by
    have : 2 ^ 1 ≤ 2 ^ h_exp := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  have h5 := theorem5_not_dyadic_dominant_even_margin
    (m := 1) h (by decide) (by decide) h1_lt
    (fun p hp hp1 ↦ False.elim (hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)))
  simpa using h5

end Papers.arxiv_2111_02888

end
