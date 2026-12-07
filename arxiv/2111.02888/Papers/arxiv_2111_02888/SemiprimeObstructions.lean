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

public import Papers.arxiv_2111_02888.DyadicObstructions
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Semiprime and Prime-Power Odd-Margin Obstructions and the $z = 60$ Analysis

This module formalizes **Corollary 5.2**, **Corollary 5.3**, **Theorem 6**, and all concrete
examples and exclusions of **Section 3** (*Discussion and Conclusions*) of Yasushi Ieno,
*Other special cases of a square problem* (`arXiv:2111.02888v2`,
`square_problem_02.tex`, lines 203–263):

1. **Corollary 5.2 and Corollary 5.3** (`even_leg_eq_of_semiprime_of_not_dvd`,
   `corollary5_2_not_semiprime_dyadic_dominant`, `corollary5_2_not_semiprime_dyadic_dominant_prod`,
   `corollary5_2_not_prime_pow_dyadic_dominant`, `corollary5_3_not_semiprime_pow_two_diff`,
   `corollary5_3_not_semiprime_pow_two_diff_jacobi`,
   `square_problem_02.tex:203–213`): neither $x$ nor $z - x$ can equal $q_1 q_2$ where $q_1, q_2$
   are odd primes (or odd prime powers, including $q_2 = 1$) whose prime factors $r$ satisfy
   $\left(\frac{2}{r}\right) = -1$ and $(q_1^2 - q_2^2) / 4 = 2^h m$ with $0 < m < 2^h$ odd
   whose prime factors satisfy $p \equiv 1 \pmod{4}$ or $\left(\frac{2}{p}\right) = -1$
   (Corollary 5.2), or $(q_1^2 - q_2^2) / 4 = 2^h$ with $h \ge 1$ (Corollary 5.3).
   For Corollary 5.3 (`corollary5_3_not_semiprime_pow_two_diff_jacobi`), assuming only the literal
   Jacobi symbol conditions $\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$ on
   arbitrary odd positive integers $q_1, q_2$ forces $h = 2$, $q_1 = 5$, and $q_2 = 3$.
2. **Theorem 6** (`theorem6_not_both_semiprime_of_legendreSym_two_eq_neg_one`,
   `square_problem_02.tex:215–230`): $x$ and $z - x$ cannot simultaneously have the form
   $p_1 p_2$ and $q_1 q_2$ for odd primes $p_1 \ne p_2$ and $q_1 \ne q_2$ with
   $\left(\frac{2}{p_1}\right) = \left(\frac{2}{p_2}\right) = \left(\frac{2}{q_1}\right) =
   \left(\frac{2}{q_2}\right) = -1$.
3. **Section 3 examples and complete $z = 60$ impossibility** (`section3_three_vertex_examples`,
   `z_sixty_excluded_x_by_theorem3`, `z_sixty_excluded_x_by_theorem4`,
   `z_sixty_excluded_y_by_theorem5`, `not_isPrimitiveRationalDistanceSquare_sixty`,
   `not_isRationalDistanceSquare_sixty`, `square_problem_02.tex:233–263`).

## Main declarations

- `Papers.arxiv_2111_02888.even_leg_eq_of_semiprime_of_not_dvd`: single-triangle semiprime
  leg equation $2 b = q_1^2 q_2^2 - 1 \lor 2 b = q_1^2 - q_2^2$.
- `Papers.arxiv_2111_02888.corollary5_2_not_semiprime_dyadic_dominant`: Corollary 5.2 (for odd
  primes $q_1, q_2$ and general odd dyadic-dominated $m < 2^h$).
- `Papers.arxiv_2111_02888.corollary5_2_not_semiprime_dyadic_dominant_prod`: Corollary 5.2
  (indexed prime-power product form $m = \prod_{i=1}^j p_i^{l_i}$).
- `Papers.arxiv_2111_02888.corollary5_2_not_prime_pow_dyadic_dominant`: Corollary 5.2
  generalized to odd prime powers $q_1, q_2$ (including $q_2 = 1$).
- `Papers.arxiv_2111_02888.corollary5_3_not_semiprime_pow_two_diff`: Corollary 5.3 (for odd
  primes $q_1, q_2$).
- `Papers.arxiv_2111_02888.corollary5_3_not_semiprime_pow_two_diff_jacobi`: Corollary 5.3 for
  arbitrary odd positive integers $q_1, q_2$ with Jacobi symbols
  $\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$.
- `Papers.arxiv_2111_02888.theorem6_not_both_semiprime_of_legendreSym_two_eq_neg_one`: Theorem 6.
- `Papers.arxiv_2111_02888.section3_three_vertex_examples`,
  `Papers.arxiv_2111_02888.z_sixty_excluded_x_by_theorem3`,
  `Papers.arxiv_2111_02888.z_sixty_excluded_x_by_theorem4`,
  `Papers.arxiv_2111_02888.z_sixty_excluded_y_by_theorem5`,
  `Papers.arxiv_2111_02888.not_isPrimitiveRationalDistanceSquare_sixty`,
  `Papers.arxiv_2111_02888.not_isRationalDistanceSquare_sixty`:
  Section 3 examples and the complete $z = 60$ impossibility proof.

## Source correspondence

- `square_problem_02.tex`:
  - **Corollary 5.2** (`lines 203–207`): `corollary5_2_not_semiprime_dyadic_dominant`,
    `corollary5_2_not_semiprime_dyadic_dominant_prod`,
    `corollary5_2_not_prime_pow_dyadic_dominant`.
  - **Corollary 5.3 & Remark 5.3** (`lines 209–213`): `corollary5_3_not_semiprime_pow_two_diff`,
    `corollary5_3_not_semiprime_pow_two_diff_jacobi`.
  - **Theorem 6** (`lines 215–230`): `even_leg_eq_of_semiprime_of_not_dvd`,
    `theorem6_not_both_semiprime_of_legendreSym_two_eq_neg_one`.
  - **Section 3** (`lines 233–263`): `section3_three_vertex_examples`,
    `z_sixty_excluded_x_by_theorem3`, `z_sixty_excluded_x_by_theorem4`,
    `z_sixty_excluded_y_by_theorem5`, `not_isPrimitiveRationalDistanceSquare_sixty`,
    `not_isRationalDistanceSquare_sixty`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

/-! ### Corollaries 5.2 and 5.3 and Theorem 6: Semiprime odd margins -/

private lemma prime_or_prime_dvd_of_gt_one_of_dvd_mul
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    {d : ℤ} (hd_gt : 1 < d) (hdvd : d ∣ (q₁ : ℤ) * (q₂ : ℤ)) :
    (q₁ : ℤ) ∣ d ∨ (q₂ : ℤ) ∣ d := by
  have hd_ne_one : d.natAbs ≠ 1 := by omega
  let r : ℕ := d.natAbs.minFac
  have hr_prime : Nat.Prime r := Nat.minFac_prime hd_ne_one
  have hr_dvd_d : r ∣ d.natAbs := Nat.minFac_dvd d.natAbs
  have hd_dvd_q12 : d.natAbs ∣ q₁ * q₂ := by
    have : d.natAbs ∣ ((q₁ : ℤ) * (q₂ : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  have hr_dvd_q12 : r ∣ q₁ * q₂ := dvd_trans hr_dvd_d hd_dvd_q12
  rcases hr_prime.dvd_mul.mp hr_dvd_q12 with hr1 | hr2
  · rcases (Nat.dvd_prime hq₁).mp hr1 with hr_one | hr_eq
    · exact False.elim (hr_prime.ne_one hr_one)
    · rw [hr_eq] at hr_dvd_d
      exact Or.inl (Int.natCast_dvd.mpr hr_dvd_d)
  · rcases (Nat.dvd_prime hq₂).mp hr2 with hr_one | hr_eq
    · exact False.elim (hr_prime.ne_one hr_one)
    · rw [hr_eq] at hr_dvd_d
      exact Or.inr (Int.natCast_dvd.mpr hr_dvd_d)

/-- If $x = q_1 q_2$ is the product of two odd primes $q_2 \le q_1$, $b > 0$, $x^2 + b^2$ is a
square, and neither $q_1$ nor $q_2$ divides both $x$ and $b$, then
$2 b = q_1^2 q_2^2 - 1$ or $2 b = q_1^2 - q_2^2$ (`square_problem_02.tex:220–222`). -/
theorem even_leg_eq_of_semiprime_of_not_dvd
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) (hq_le : q₂ ≤ q₁)
    {x b : ℤ} (hx_eq : x = (q₁ : ℤ) * (q₂ : ℤ)) (hb_pos : 0 < b)
    (hnot₁ : ¬ ((q₁ : ℤ) ∣ x ∧ (q₁ : ℤ) ∣ b))
    (hnot₂ : ¬ ((q₂ : ℤ) ∣ x ∧ (q₂ : ℤ) ∣ b))
    (hsq : IsSquare (x ^ 2 + b ^ 2)) :
    2 * b = (q₁ : ℤ) ^ 2 * (q₂ : ℤ) ^ 2 - 1 ∨ 2 * b = (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by
  have hq₁_pos : 0 < (q₁ : ℤ) := Int.natCast_pos.mpr hq₁.pos
  have hq₂_pos : 0 < (q₂ : ℤ) := Int.natCast_pos.mpr hq₂.pos
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hx_odd : x % 2 = 1 := by
    rw [hx_eq, Int.mul_emod]
    have h1 : (q₁ : ℤ) % 2 = 1 := by omega
    have h2 : (q₂ : ℤ) % 2 = 1 := by omega
    rw [h1, h2]; decide
  obtain ⟨k, u, v, hk_pos, _, hv_pos, hvu, _, _, hx_k, hb_k⟩ :=
    exists_scaled_euclid_of_odd_leg hx_pos hb_pos hx_odd hsq
  have hk_one : k = 1 := by
    by_contra hk_ne
    have hk_gt : 1 < k := by omega
    have hk_dvd : k ∣ (q₁ : ℤ) * (q₂ : ℤ) := ⟨u ^ 2 - v ^ 2, by linarith⟩
    rcases prime_or_prime_dvd_of_gt_one_of_dvd_mul hq₁ hq₂ hk_gt hk_dvd with h1 | h2
    · exact hnot₁ ⟨dvd_trans h1 ⟨u ^ 2 - v ^ 2, hx_k⟩, dvd_trans h1 ⟨2 * u * v, by linarith⟩⟩
    · exact hnot₂ ⟨dvd_trans h2 ⟨u ^ 2 - v ^ 2, hx_k⟩, dvd_trans h2 ⟨2 * u * v, by linarith⟩⟩
  have huv_prod : (u - v) * (u + v) = (q₁ : ℤ) * (q₂ : ℤ) := by
    calc (u - v) * (u + v) = 1 * (u ^ 2 - v ^ 2) := by ring
      _ = x := by rw [← hk_one, ← hx_k]
      _ = (q₁ : ℤ) * (q₂ : ℤ) := hx_eq
  let a : ℕ := (u - v).natAbs
  let c : ℕ := (u + v).natAbs
  have ha_eq : (a : ℤ) = u - v := Int.natAbs_of_nonneg (by linarith)
  have hc_eq : (c : ℤ) = u + v := Int.natAbs_of_nonneg (by linarith)
  have ha_lt_c : a < c := by omega
  have hac_prod : a * c = q₁ * q₂ := by
    have : ((a * c : ℕ) : ℤ) = ((q₁ * q₂ : ℕ) : ℤ) := by
      push_cast
      rw [ha_eq, hc_eq, huv_prod]
    exact_mod_cast this
  by_cases ha1 : a = 1
  · left
    have hc_val : c = q₁ * q₂ := by rw [ha1, one_mul] at hac_prod; exact hac_prod
    have huv_sub : u - v = 1 := by omega
    have huv_add : u + v = (q₁ : ℤ) * (q₂ : ℤ) := by
      rw [← hc_eq, hc_val]; push_cast; rfl
    calc 2 * b = 4 * k * u * v := by linarith
      _ = 4 * u * v := by rw [hk_one]; ring
      _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
      _ = (q₁ : ℤ) ^ 2 * (q₂ : ℤ) ^ 2 - 1 := by rw [huv_add, huv_sub]; ring
  · right
    have ha_gt : 1 < u - v := by omega
    have ha_dvd : a ∣ q₁ * q₂ := ⟨c, hac_prod.symm⟩
    have hq_div : q₁ ∣ a ∨ q₂ ∣ a := by
      have hdvd_uv : u - v ∣ (q₁ : ℤ) * (q₂ : ℤ) := ⟨u + v, huv_prod.symm⟩
      rcases prime_or_prime_dvd_of_gt_one_of_dvd_mul hq₁ hq₂ ha_gt hdvd_uv with h1 | h2
      · left; exact Int.natCast_dvd_natCast.mp (ha_eq.symm ▸ h1)
      · right; exact Int.natCast_dvd_natCast.mp (ha_eq.symm ▸ h2)
    have ha_q2 : a = q₂ ∧ c = q₁ := by
      rcases hq_div with ⟨t, ht⟩ | ⟨t, ht⟩
      · have ht_pos : 0 < t := by
          by_contra ht0
          have : t = 0 := by omega
          rw [this, mul_zero] at ht; omega
        have htc : t * c = q₂ := by
          apply Nat.eq_of_mul_eq_mul_left hq₁.pos
          calc q₁ * (t * c) = (q₁ * t) * c := by ring
            _ = a * c := by rw [← ht]
            _ = q₁ * q₂ := hac_prod
        have hc_le : c ≤ q₂ := by
          rw [← htc]
          exact Nat.le_mul_of_pos_left c ht_pos
        have hq1_le_a : q₁ ≤ a := by
          rw [ht]
          exact Nat.le_mul_of_pos_right q₁ ht_pos
        omega
      · have ht_pos : 0 < t := by
          by_contra ht0
          have : t = 0 := by omega
          rw [this, mul_zero] at ht; omega
        have htc : c * t = q₁ := by
          apply Nat.eq_of_mul_eq_mul_left hq₂.pos
          calc q₂ * (c * t) = (q₂ * t) * c := by ring
            _ = a * c := by rw [← ht]
            _ = q₁ * q₂ := hac_prod
            _ = q₂ * q₁ := mul_comm _ _
        rcases (Nat.dvd_prime hq₁).mp ⟨t, htc.symm⟩ with hc1 | hcq1
        · omega
        · rw [hcq1] at htc
          have ht1 : t = 1 := Nat.eq_of_mul_eq_mul_left hq₁.pos (by rw [htc, mul_one])
          rw [ht1, mul_one] at ht
          exact ⟨ht, hcq1⟩
    have huv_sub : u - v = (q₂ : ℤ) := by rw [← ha_eq, ha_q2.1]
    have huv_add : u + v = (q₁ : ℤ) := by rw [← hc_eq, ha_q2.2]
    calc 2 * b = 4 * k * u * v := by linarith
      _ = 4 * u * v := by rw [hk_one]; ring
      _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
      _ = (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by rw [huv_add, huv_sub]

private lemma four_dvd_sq_sub_sq_of_odd
    {q₁ q₂ : ℕ} (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1) :
    (4 : ℤ) ∣ (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by
  have h1 : (q₁ : ℤ) % 4 = 1 ∨ (q₁ : ℤ) % 4 = 3 := by omega
  have h2 : (q₂ : ℤ) % 4 = 1 ∨ (q₂ : ℤ) % 4 = 3 := by omega
  have hq1_4 : (q₁ : ℤ) ^ 2 % 4 = 1 := by
    rcases h1 with h1 | h1 <;> · rw [sq, Int.mul_emod, h1]; decide
  have hq2_4 : (q₂ : ℤ) ^ 2 % 4 = 1 := by
    rcases h2 with h2 | h2 <;> · rw [sq, Int.mul_emod, h2]; decide
  exact Int.dvd_of_emod_eq_zero (by omega)

private lemma odd_pow_mod_two (p k : ℕ) (hp : p % 2 = 1) : (p ^ k : ℤ) % 2 = 1 := by
  have hpz : (p : ℤ) % 2 = 1 := by omega
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ, Int.mul_emod, ih, hpz]; decide

/-- **Corollary 5.2** (`square_problem_02.tex:203–207`): in any primitive rational-distance square
configuration $(x, y, z)$, neither $x$ nor $z - x$ can equal $q_1 q_2$ where $q_1, q_2$ are odd
primes with $\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$ and
$(q_1^2 - q_2^2) / 4 = 2^h m$ (i.e. $q_1^2 - q_2^2 = 4 \cdot 2^h m$) for $0 < m < 2^h$ odd
(so $h \ge 1$) whose prime divisors $p$ each satisfy $p \equiv 1 \pmod{4}$ or
$\left(\frac{2}{p}\right) = -1$. -/
theorem corollary5_2_not_semiprime_dyadic_dominant
    {q₁ q₂ : ℕ} [Fact q₁.Prime] [Fact q₂.Prime]
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1)
    (hleg₁ : legendreSym q₁ 2 = -1) (hleg₂ : legendreSym q₂ 2 = -1)
    {x y z m : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hm_pos : 0 < m) (hm_odd : m % 2 = 1) (hm_lt : m < (2 : ℤ) ^ h_exp)
    (hprimes : ∀ p : ℕ, (hp : Nat.Prime p) → (p : ℤ) ∣ m →
      p % 4 = 1 ∨ @legendreSym p ⟨hp⟩ 2 = -1)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 = (2 : ℤ) ^ h_exp * m) :
    x ≠ (q₁ : ℤ) * (q₂ : ℤ) ∧ z - x ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
  have hq₁_prime : Nat.Prime q₁ := Fact.out
  have hq₂_prime : Nat.Prime q₂ := Fact.out
  have h4_dvd : (4 : ℤ) ∣ (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 :=
    four_dvd_sq_sub_sq_of_odd hq₁_odd hq₂_odd
  have hdiff_exact : (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 = 2 * ((2 : ℤ) ^ (h_exp + 1) * m) := by
    have hdiv := Int.ediv_mul_cancel h4_dvd
    have h2pow : (2 : ℤ) ^ (h_exp + 1) = 2 * (2 : ℤ) ^ h_exp := pow_succ' 2 h_exp
    rw [hdiff] at hdiv
    rw [h2pow]
    linarith
  have hq_le : q₂ ≤ q₁ := by
    have hpos : 0 < (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by
      rw [hdiff_exact]; positivity
    nlinarith
  have h_left : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c →
      a ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
    intro a b c hprim ha_eq
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨_, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    have hcb_pos : 0 < c - b := by linarith
    obtain ⟨hnot1_ab, _, hnot1_acb, _⟩ :=
      not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hq₁_odd hleg₁ hprim
    obtain ⟨hnot2_ab, _, hnot2_acb, _⟩ :=
      not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hq₂_odd hleg₂ hprim
    have hb_or := even_leg_eq_of_semiprime_of_not_dvd
      hq₁_prime hq₂_prime hq₁_odd hq₂_odd hq_le ha_eq hb_pos hnot1_ab hnot2_ab
      hsq.isSquare_origin
    have hcb_or := even_leg_eq_of_semiprime_of_not_dvd
      hq₁_prime hq₂_prime hq₁_odd hq₂_odd hq_le ha_eq hcb_pos hnot1_acb hnot2_acb
      hsq.isSquare_topLeft
    obtain ⟨hy_ne, hcy_ne⟩ :=
      theorem5_not_dyadic_dominant_even_margin hprim hm_pos hm_odd hm_lt hprimes
    rcases hb_or with hb1 | hb2
    · rcases hcb_or with hcb1 | hcb2
      · exact lemma2_not_on_midline (Or.inr (by linarith)) hsq
      · exact hcy_ne (by linarith)
    · exact hy_ne (by linarith)
  exact ⟨h_left h, h_left h.reflect_x⟩

private lemma odd_prod_prime_pow_semiprime {j : ℕ} (p l : Fin j → ℕ)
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

private lemma exists_fin_of_prime_dvd_prod_semiprime {j : ℕ} {q : ℕ} (hq : Nat.Prime q)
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
  | zero => exact False.elim (hq.not_dvd_one hdvd_nat)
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

/-- **Corollary 5.2 (indexed prime-power product form)** (`square_problem_02.tex:203–207`):
in any primitive rational-distance square configuration $(x, y, z)$, neither $x$ nor $z - x$ can
equal $q_1 q_2$ where $q_1, q_2$ are odd primes with
$\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$ and
$(q_1^2 - q_2^2) / 4 = 2^h \prod_{i=1}^j p_i^{l_i}$ with $\prod_{i=1}^j p_i^{l_i} < 2^h$ for odd
primes $p_1, \dots, p_j$ each satisfying $p_i \equiv 1 \pmod{4}$ or
$\left(\frac{2}{p_i}\right) = -1$. -/
theorem corollary5_2_not_semiprime_dyadic_dominant_prod
    {q₁ q₂ : ℕ} [Fact q₁.Prime] [Fact q₂.Prime]
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1)
    (hleg₁ : legendreSym q₁ 2 = -1) (hleg₂ : legendreSym q₂ 2 = -1)
    {x y z : ℤ} {h_exp j : ℕ} (p l : Fin j → ℕ)
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hp_prime : ∀ i : Fin j, Nat.Prime (p i))
    (hp_odd : ∀ i : Fin j, p i % 2 = 1)
    (hp_cond : ∀ i : Fin j, p i % 4 = 1 ∨ @legendreSym (p i) ⟨hp_prime i⟩ 2 = -1)
    (hprod_lt : (∏ i : Fin j, (p i : ℤ) ^ (l i)) < (2 : ℤ) ^ h_exp)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 =
      (2 : ℤ) ^ h_exp * (∏ i : Fin j, (p i : ℤ) ^ (l i))) :
    x ≠ (q₁ : ℤ) * (q₂ : ℤ) ∧ z - x ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
  have hm_pos : 0 < (∏ i : Fin j, (p i : ℤ) ^ (l i)) := by
    apply Finset.prod_pos
    intro i _
    have : 0 < (p i : ℤ) := Int.natCast_pos.mpr (hp_prime i).pos
    positivity
  have hm_odd : (∏ i : Fin j, (p i : ℤ) ^ (l i)) % 2 = 1 :=
    odd_prod_prime_pow_semiprime p l hp_odd
  apply corollary5_2_not_semiprime_dyadic_dominant
    hq₁_odd hq₂_odd hleg₁ hleg₂ h hm_pos hm_odd hprod_lt _ hdiff
  intro r hr hr_dvd
  obtain ⟨i, rfl⟩ := exists_fin_of_prime_dvd_prod_semiprime hr p l hp_prime hr_dvd
  exact hp_cond i

/-- **Corollary 5.3** (`square_problem_02.tex:209–213`): in any primitive rational-distance square
configuration $(x, y, z)$, neither $x$ nor $z - x$ can equal $q_1 q_2$ where $q_1, q_2$ are odd
primes with $\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$ and
$(q_1^2 - q_2^2) / 4 = 2^h$ for a positive integer $h \ge 1$. -/
theorem corollary5_3_not_semiprime_pow_two_diff
    {q₁ q₂ : ℕ} [Fact q₁.Prime] [Fact q₂.Prime]
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1)
    (hleg₁ : legendreSym q₁ 2 = -1) (hleg₂ : legendreSym q₂ 2 = -1)
    {x y z : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hh : 0 < h_exp)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 = (2 : ℤ) ^ h_exp) :
    x ≠ (q₁ : ℤ) * (q₂ : ℤ) ∧ z - x ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
  have h1_lt : (1 : ℤ) < (2 : ℤ) ^ h_exp := by
    have : 2 ^ 1 ≤ 2 ^ h_exp := Nat.pow_le_pow_right (by decide) hh
    exact_mod_cast this
  exact corollary5_2_not_semiprime_dyadic_dominant
    hq₁_odd hq₂_odd hleg₁ hleg₂ h (m := 1) (by decide) (by decide) h1_lt
    (fun p hp hp1 ↦ False.elim (hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)))
    (by simpa using hdiff)

private lemma legendreSym_three_two : @legendreSym 3 ⟨by decide⟩ 2 = -1 := by decide

private lemma legendreSym_five_two : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by decide

private lemma prime_pow_dvd_or_dvd_of_coprime {p k a c : ℕ}
    (hp : Nat.Prime p) (hac : Nat.Coprime a c) (hdvd : p ^ k ∣ a * c) :
    p ^ k ∣ a ∨ p ^ k ∣ c := by
  by_cases hpa : p ∣ a
  · left
    have hnpc : ¬ p ∣ c := fun hpc ↦ hp.not_dvd_one (hac ▸ Nat.dvd_gcd hpa hpc)
    have hcop : Nat.Coprime (p ^ k) c := (hp.coprime_iff_not_dvd.mpr hnpc).pow_left k
    exact hcop.dvd_of_dvd_mul_right hdvd
  · right
    have hcop : Nat.Coprime (p ^ k) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    exact hcop.dvd_of_dvd_mul_left hdvd

private lemma even_leg_eq_of_coprime_prime_pow_of_not_dvd
    {p₁ p₂ k₁ k₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hp₁_odd : p₁ % 2 = 1) (hp₂_odd : p₂ % 2 = 1)
    (hp_ne : p₁ ≠ p₂) (hq_le : p₂ ^ k₂ ≤ p₁ ^ k₁)
    {x b : ℤ} (hx_eq : x = (p₁ ^ k₁ : ℤ) * (p₂ ^ k₂ : ℤ)) (hb_pos : 0 < b)
    (hnot₁ : ¬ ((p₁ : ℤ) ∣ x ∧ (p₁ : ℤ) ∣ b))
    (hnot₂ : ¬ ((p₂ : ℤ) ∣ x ∧ (p₂ : ℤ) ∣ b))
    (hsq : IsSquare (x ^ 2 + b ^ 2)) :
    2 * b = (p₁ ^ k₁ : ℤ) ^ 2 * (p₂ ^ k₂ : ℤ) ^ 2 - 1 ∨
      2 * b = (p₁ ^ k₁ : ℤ) ^ 2 - (p₂ ^ k₂ : ℤ) ^ 2 := by
  let q₁ : ℕ := p₁ ^ k₁
  let q₂ : ℕ := p₂ ^ k₂
  have hq₁_pos : 0 < q₁ := pow_pos hp₁.pos k₁
  have hq₂_pos : 0 < q₂ := pow_pos hp₂.pos k₂
  have hq₁_z : (q₁ : ℤ) = (p₁ ^ k₁ : ℤ) := rfl
  have hq₂_z : (q₂ : ℤ) = (p₂ ^ k₂ : ℤ) := rfl
  have hx_q : x = (q₁ : ℤ) * (q₂ : ℤ) := by rw [hq₁_z, hq₂_z]; exact hx_eq
  have hx_pos : 0 < x := by rw [hx_q]; positivity
  have hx_odd : x % 2 = 1 := by
    rw [hx_eq, Int.mul_emod, odd_pow_mod_two p₁ k₁ hp₁_odd, odd_pow_mod_two p₂ k₂ hp₂_odd]
    decide
  obtain ⟨k, u, v, hk_pos, _, hv_pos, hvu, huv_cop, _, hx_k, hb_k⟩ :=
    exists_scaled_euclid_of_odd_leg hx_pos hb_pos hx_odd hsq
  have hk_one : k = 1 := by
    by_contra hk_ne
    have hk_gt : 1 < k := by omega
    have hk_dvd : k ∣ (q₁ : ℤ) * (q₂ : ℤ) := ⟨u ^ 2 - v ^ 2, by linarith⟩
    let r : ℕ := k.natAbs.minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime (by omega)
    have hr_dvd_k : r ∣ k.natAbs := Nat.minFac_dvd k.natAbs
    have hk_dvd_nat : k.natAbs ∣ q₁ * q₂ := by
      have h1 : k.natAbs ∣ ((q₁ : ℤ) * (q₂ : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hk_dvd
      rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    have hr_dvd_prod : r ∣ q₁ * q₂ := dvd_trans hr_dvd_k hk_dvd_nat
    have hr_eq : r = p₁ ∨ r = p₂ := by
      rcases hr_prime.dvd_mul.mp hr_dvd_prod with h1 | h2
      · left
        rcases (Nat.dvd_prime hp₁).mp (hr_prime.dvd_of_dvd_pow h1) with h_one | h_eq
        · exact False.elim (hr_prime.ne_one h_one)
        · exact h_eq
      · right
        rcases (Nat.dvd_prime hp₂).mp (hr_prime.dvd_of_dvd_pow h2) with h_one | h_eq
        · exact False.elim (hr_prime.ne_one h_one)
        · exact h_eq
    have hr_dvd_kz : (r : ℤ) ∣ k := Int.natCast_dvd.mpr hr_dvd_k
    rcases hr_eq with rfl | rfl
    · exact hnot₁ ⟨dvd_trans hr_dvd_kz ⟨u ^ 2 - v ^ 2, hx_k⟩,
        dvd_trans hr_dvd_kz ⟨2 * u * v, by linarith⟩⟩
    · exact hnot₂ ⟨dvd_trans hr_dvd_kz ⟨u ^ 2 - v ^ 2, hx_k⟩,
        dvd_trans hr_dvd_kz ⟨2 * u * v, by linarith⟩⟩
  have huv_prod : (u - v) * (u + v) = (q₁ : ℤ) * (q₂ : ℤ) := by
    calc (u - v) * (u + v) = 1 * (u ^ 2 - v ^ 2) := by ring
      _ = x := by rw [← hk_one, ← hx_k]
      _ = (q₁ : ℤ) * (q₂ : ℤ) := hx_q
  let a : ℕ := (u - v).natAbs
  let c : ℕ := (u + v).natAbs
  have ha_eq : (a : ℤ) = u - v := Int.natAbs_of_nonneg (by linarith)
  have hc_eq : (c : ℤ) = u + v := Int.natAbs_of_nonneg (by linarith)
  have ha_pos : 0 < a := by omega
  have hc_pos : 0 < c := by omega
  have ha_lt_c : a < c := by omega
  have hac_prod : a * c = q₁ * q₂ := by
    have : ((a * c : ℕ) : ℤ) = ((q₁ * q₂ : ℕ) : ℤ) := by
      push_cast
      rw [ha_eq, hc_eq, huv_prod]
    exact_mod_cast this
  have hac_cop : Nat.Coprime a c := by
    by_contra hnot_cop
    let g : ℕ := (Nat.gcd a c).minFac
    have hg_prime : Nat.Prime g := Nat.minFac_prime hnot_cop
    have hg_gcd : g ∣ Nat.gcd a c := Nat.minFac_dvd (Nat.gcd a c)
    have hg_a : (g : ℤ) ∣ (a : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hg_gcd (Nat.gcd_dvd_left a c))
    have hg_c : (g : ℤ) ∣ (c : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hg_gcd (Nat.gcd_dvd_right a c))
    have hg_2u : (g : ℤ) ∣ 2 * u := by
      convert dvd_add hg_c hg_a using 1
      linarith
    have hg_2v : (g : ℤ) ∣ 2 * v := by
      convert dvd_sub hg_c hg_a using 1
      linarith
    have hg_odd : g % 2 = 1 := by
      by_contra hg_even
      have h2g : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
      have h2ac : 2 ∣ a * c :=
        dvd_trans h2g (dvd_trans hg_gcd (dvd_trans (Nat.gcd_dvd_left a c) ⟨c, rfl⟩))
      have hac_odd : (a * c) % 2 = 1 := by
        have : ((a * c : ℕ) : ℤ) % 2 = 1 := by
          push_cast
          rw [ha_eq, hc_eq, huv_prod, ← hx_q]
          exact hx_odd
        omega
      omega
    have hg2_cop : IsCoprime (g : ℤ) 2 := ⟨1, -((g : ℤ) / 2), by omega⟩
    have hg_u : (g : ℤ) ∣ u := hg2_cop.dvd_of_dvd_mul_left hg_2u
    have hg_v : (g : ℤ) ∣ v := hg2_cop.dvd_of_dvd_mul_left hg_2v
    have hg_uv : g ∣ Int.gcd u v := Int.dvd_gcd hg_u hg_v
    rw [huv_cop] at hg_uv
    exact hg_prime.ne_one (Nat.dvd_one.mp hg_uv)
  have hq1_div : q₁ ∣ a ∨ q₁ ∣ c :=
    prime_pow_dvd_or_dvd_of_coprime hp₁ hac_cop ⟨q₂, hac_prod⟩
  have hq2_div : q₂ ∣ a ∨ q₂ ∣ c :=
    prime_pow_dvd_or_dvd_of_coprime hp₂ hac_cop ⟨q₁, by rw [hac_prod, mul_comm]⟩
  have hq_cop : Nat.Coprime q₁ q₂ :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hp_ne).pow_left k₁ |>.pow_right k₂
  rcases hq1_div with hq1_a | hq1_c <;> rcases hq2_div with hq2_a | hq2_c
  · obtain ⟨t, ht⟩ := hq1_a
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht; omega
    have hq2_dvd_t : q₂ ∣ t := hq_cop.symm.dvd_of_dvd_mul_left (ht ▸ hq2_a)
    have hq2_le : q₂ ≤ t := Nat.le_of_dvd ht_pos hq2_dvd_t
    have hq12_le_a : q₁ * q₂ ≤ a := by rw [ht]; exact Nat.mul_le_mul_left q₁ hq2_le
    nlinarith
  · have hq1_le : q₁ ≤ a := Nat.le_of_dvd ha_pos hq1_a
    have hq2_le : q₂ ≤ c := Nat.le_of_dvd hc_pos hq2_c
    nlinarith
  · right
    have hq2_le : q₂ ≤ a := Nat.le_of_dvd ha_pos hq2_a
    have hq1_le : q₁ ≤ c := Nat.le_of_dvd hc_pos hq1_c
    have ha_val : a = q₂ := by
      by_contra hne
      have : q₂ + 1 ≤ a := by omega
      nlinarith
    have hc_val : c = q₁ := by
      rw [ha_val] at hac_prod
      exact Nat.eq_of_mul_eq_mul_left hq₂_pos (by linarith)
    have huv_sub : u - v = (q₂ : ℤ) := by rw [← ha_eq, ha_val]
    have huv_add : u + v = (q₁ : ℤ) := by rw [← hc_eq, hc_val]
    calc 2 * b = 4 * k * u * v := by linarith
      _ = 4 * u * v := by rw [hk_one]; ring
      _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
      _ = (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by rw [huv_add, huv_sub]
      _ = (p₁ ^ k₁ : ℤ) ^ 2 - (p₂ ^ k₂ : ℤ) ^ 2 := by rw [hq₁_z, hq₂_z]
  · left
    obtain ⟨t, ht⟩ := hq1_c
    have ht_pos : 0 < t := by
      by_contra h0
      have : t = 0 := by omega
      rw [this, mul_zero] at ht; omega
    have hq2_dvd_t : q₂ ∣ t := hq_cop.symm.dvd_of_dvd_mul_left (ht ▸ hq2_c)
    have hq2_le : q₂ ≤ t := Nat.le_of_dvd ht_pos hq2_dvd_t
    have hq12_le_c : q₁ * q₂ ≤ c := by rw [ht]; exact Nat.mul_le_mul_left q₁ hq2_le
    have ha_val : a = 1 := by
      by_contra hne
      have h2a : 2 ≤ a := by omega
      have h1 : 2 * (q₁ * q₂) ≤ a * c := Nat.mul_le_mul h2a hq12_le_c
      omega
    have hc_val : c = q₁ * q₂ := by rw [ha_val, one_mul] at hac_prod; exact hac_prod
    have huv_sub : u - v = 1 := by omega
    have huv_add : u + v = (q₁ : ℤ) * (q₂ : ℤ) := by
      rw [← hc_eq, hc_val]
      push_cast
      rfl
    calc 2 * b = 4 * k * u * v := by linarith
      _ = 4 * u * v := by rw [hk_one]; ring
      _ = (u + v) ^ 2 - (u - v) ^ 2 := by ring
      _ = (q₁ : ℤ) ^ 2 * (q₂ : ℤ) ^ 2 - 1 := by rw [huv_add, huv_sub]; ring
      _ = (p₁ ^ k₁ : ℤ) ^ 2 * (p₂ ^ k₂ : ℤ) ^ 2 - 1 := by rw [hq₁_z, hq₂_z]

/-- **Corollary 5.2 (prime-power generalization)** (`square_problem_02.tex:203–207`): in any
primitive rational-distance square configuration $(x, y, z)$, neither $x$ nor $z - x$ can equal
$q_1 q_2$ where $q_1, q_2$ are odd positive integers that are prime powers (allowing $q_2 = 1$)
whose prime divisors $r$ each satisfy $\left(\frac{2}{r}\right) = -1$ and
$(q_1^2 - q_2^2) / 4 = 2^h m$ for $0 < m < 2^h$ odd whose prime divisors $p$ each satisfy
$p \equiv 1 \pmod{4}$ or $\left(\frac{2}{p}\right) = -1$. -/
theorem corollary5_2_not_prime_pow_dyadic_dominant
    {q₁ q₂ : ℕ} (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1)
    (hq₁_pp : IsPrimePow q₁) (hq₂_pp : q₂ = 1 ∨ IsPrimePow q₂)
    (hq_primes : ∀ r : ℕ, (hr : Nat.Prime r) → r ∣ q₁ * q₂ →
      r % 2 = 1 ∧ @legendreSym r ⟨hr⟩ 2 = -1)
    {x y z m : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hm_pos : 0 < m) (hm_odd : m % 2 = 1) (hm_lt : m < (2 : ℤ) ^ h_exp)
    (hprimes : ∀ p : ℕ, (hp : Nat.Prime p) → (p : ℤ) ∣ m →
      p % 4 = 1 ∨ @legendreSym p ⟨hp⟩ 2 = -1)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 = (2 : ℤ) ^ h_exp * m) :
    x ≠ (q₁ : ℤ) * (q₂ : ℤ) ∧ z - x ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
  have h4_dvd : (4 : ℤ) ∣ (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 :=
    four_dvd_sq_sub_sq_of_odd hq₁_odd hq₂_odd
  have hdiff_exact : (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 = 2 * ((2 : ℤ) ^ (h_exp + 1) * m) := by
    have hdiv := Int.ediv_mul_cancel h4_dvd
    have h2pow : (2 : ℤ) ^ (h_exp + 1) = 2 * (2 : ℤ) ^ h_exp := pow_succ' 2 h_exp
    rw [hdiff] at hdiv
    rw [h2pow]
    linarith
  have hq_le : q₂ ≤ q₁ := by
    have hpos : 0 < (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by
      rw [hdiff_exact]; positivity
    nlinarith
  obtain ⟨p₁, k₁, hp₁, hk₁_pos, rfl⟩ := (isPrimePow_nat_iff q₁).mp hq₁_pp
  have hp₁_dvd : p₁ ∣ p₁ ^ k₁ * q₂ := dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) q₂
  obtain ⟨hp₁_odd, hleg₁⟩ := hq_primes p₁ hp₁ hp₁_dvd
  have : Fact p₁.Prime := ⟨hp₁⟩
  rcases hq₂_pp with rfl | hq₂_ispp
  · have hmul : ((p₁ ^ k₁ : ℕ) : ℤ) * ((1 : ℕ) : ℤ) = (p₁ : ℤ) ^ k₁ := by push_cast; ring
    rw [hmul]
    exact theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one hp₁_odd hleg₁ hk₁_pos h
  · obtain ⟨p₂, k₂, hp₂, hk₂_pos, rfl⟩ := (isPrimePow_nat_iff q₂).mp hq₂_ispp
    have hp₂_dvd : p₂ ∣ p₁ ^ k₁ * p₂ ^ k₂ :=
      dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) (p₁ ^ k₁)
    obtain ⟨hp₂_odd, hleg₂⟩ := hq_primes p₂ hp₂ hp₂_dvd
    have : Fact p₂.Prime := ⟨hp₂⟩
    by_cases hp_eq : p₁ = p₂
    · subst hp_eq
      have hmul : ((p₁ ^ k₁ : ℕ) : ℤ) * ((p₁ ^ k₂ : ℕ) : ℤ) = (p₁ : ℤ) ^ (k₁ + k₂) := by
        push_cast
        rw [← pow_add]
      rw [hmul]
      exact theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
        hp₁_odd hleg₁ (by omega) h
    · have hdiff_pow : (p₁ ^ k₁ : ℤ) ^ 2 - (p₂ ^ k₂ : ℤ) ^ 2 =
          2 * ((2 : ℤ) ^ (h_exp + 1) * m) := by
        push_cast at hdiff_exact
        exact hdiff_exact
      have h_left : ∀ {a b c : ℤ}, IsPrimitiveRationalDistanceSquare a b c →
          a ≠ ((p₁ ^ k₁ : ℕ) : ℤ) * ((p₂ ^ k₂ : ℕ) : ℤ) := by
        intro a b c hprim ha_eq
        have ha_eq' : a = (p₁ ^ k₁ : ℤ) * (p₂ ^ k₂ : ℤ) := by
          push_cast at ha_eq
          exact ha_eq
        have hsq := hprim.isRationalDistanceSquare
        obtain ⟨_, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
        have hcb_pos : 0 < c - b := by linarith
        obtain ⟨hnot1_ab, _, hnot1_acb, _⟩ :=
          not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hp₁_odd hleg₁ hprim
        obtain ⟨hnot2_ab, _, hnot2_acb, _⟩ :=
          not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hp₂_odd hleg₂ hprim
        have hb_or := even_leg_eq_of_coprime_prime_pow_of_not_dvd
          hp₁ hp₂ hp₁_odd hp₂_odd hp_eq hq_le ha_eq' hb_pos hnot1_ab hnot2_ab
          hsq.isSquare_origin
        have hcb_or := even_leg_eq_of_coprime_prime_pow_of_not_dvd
          hp₁ hp₂ hp₁_odd hp₂_odd hp_eq hq_le ha_eq' hcb_pos hnot1_acb hnot2_acb
          hsq.isSquare_topLeft
        obtain ⟨hy_ne, hcy_ne⟩ :=
          theorem5_not_dyadic_dominant_even_margin hprim hm_pos hm_odd hm_lt hprimes
        rcases hb_or with hb1 | hb2
        · rcases hcb_or with hcb1 | hcb2
          · exact lemma2_not_on_midline (Or.inr (by linarith)) hsq
          · exact hcy_ne (by linarith [hdiff_pow])
        · exact hy_ne (by linarith [hdiff_pow])
      exact ⟨h_left h, h_left h.reflect_x⟩

private lemma mod_eight_eq_three_or_five_of_jacobiSym_two_eq_neg_one
    {q : ℕ} (hq_odd : Odd q) (hjac : jacobiSym 2 q = -1) :
    q % 8 = 3 ∨ q % 8 = 5 := by
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight] at hjac
  split_ifs at hjac
  omega

private lemma eq_five_and_three_of_pow_two_quarter_diff
    {q₁ q₂ h_exp : ℕ}
    (hq₁_mod : q₁ % 8 = 3 ∨ q₁ % 8 = 5) (hq₂_mod : q₂ % 8 = 3 ∨ q₂ % 8 = 5)
    (hh : 0 < h_exp)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 = (2 : ℤ) ^ h_exp) :
    h_exp = 2 ∧ q₁ = 5 ∧ q₂ = 3 := by
  have hq₁_odd : q₁ % 2 = 1 := by omega
  have hq₂_odd : q₂ % 2 = 1 := by omega
  have h4_dvd : (4 : ℤ) ∣ (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 :=
    four_dvd_sq_sub_sq_of_odd hq₁_odd hq₂_odd
  have hdiff_z : (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 = 4 * (2 : ℤ) ^ h_exp := by
    have hdiv := Int.ediv_mul_cancel h4_dvd
    rw [hdiff] at hdiv
    linarith
  have hq_lt : q₂ < q₁ := by
    have hpos : 0 < (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by
      rw [hdiff_z]; positivity
    nlinarith
  let a : ℕ := (q₁ - q₂) / 2
  let c : ℕ := (q₁ + q₂) / 2
  have ha_def : 2 * a = q₁ - q₂ := by omega
  have hc_def : 2 * c = q₁ + q₂ := by omega
  have ha_pos : 0 < a := by omega
  have ha_lt_c : a < c := by omega
  have hac_sum : a + c = q₁ := by omega
  have hac_sub : c - a = q₂ := by omega
  have hac_prod : a * c = 2 ^ h_exp := by
    have hz : ((a * c : ℕ) : ℤ) = ((2 ^ h_exp : ℕ) : ℤ) := by
      have ha_z : 2 * (a : ℤ) = (q₁ : ℤ) - (q₂ : ℤ) := by omega
      have hc_z : 2 * (c : ℤ) = (q₁ : ℤ) + (q₂ : ℤ) := by omega
      have h4ac : 4 * ((a : ℤ) * (c : ℤ)) = 4 * (2 : ℤ) ^ h_exp := by
        calc 4 * ((a : ℤ) * (c : ℤ)) = (2 * (a : ℤ)) * (2 * (c : ℤ)) := by ring
          _ = ((q₁ : ℤ) - (q₂ : ℤ)) * ((q₁ : ℤ) + (q₂ : ℤ)) := by rw [ha_z, hc_z]
          _ = (q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2 := by ring
          _ = 4 * (2 : ℤ) ^ h_exp := hdiff_z
      push_cast
      linarith
    exact_mod_cast hz
  have ha_one : a = 1 := by
    by_contra ha_ne
    have ha_gt : 1 < a := by omega
    have hc_gt : 1 < c := by omega
    let r₁ : ℕ := a.minFac
    have hr₁_prime : Nat.Prime r₁ := Nat.minFac_prime (by omega)
    have hr₁_dvd : r₁ ∣ 2 ^ h_exp := dvd_trans (Nat.minFac_dvd a) ⟨c, hac_prod.symm⟩
    have hr₁_two : r₁ = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (hr₁_prime.dvd_of_dvd_pow hr₁_dvd) with h1 | h2
      · exact False.elim (hr₁_prime.ne_one h1)
      · exact h2
    have h2a : 2 ∣ a := hr₁_two ▸ Nat.minFac_dvd a
    let r₂ : ℕ := c.minFac
    have hr₂_prime : Nat.Prime r₂ := Nat.minFac_prime (by omega)
    have hr₂_dvd : r₂ ∣ 2 ^ h_exp :=
      dvd_trans (Nat.minFac_dvd c) ⟨a, by rw [mul_comm, hac_prod]⟩
    have hr₂_two : r₂ = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (hr₂_prime.dvd_of_dvd_pow hr₂_dvd) with h1 | h2
      · exact False.elim (hr₂_prime.ne_one h1)
      · exact h2
    have h2c : 2 ∣ c := hr₂_two ▸ Nat.minFac_dvd c
    have h2q₁ : 2 ∣ q₁ := hac_sum ▸ dvd_add h2a h2c
    omega
  have hc_eq : c = 2 ^ h_exp := by rw [ha_one, one_mul] at hac_prod; exact hac_prod
  have hq₁_pow : q₁ = 2 ^ h_exp + 1 := by omega
  have hq₂_pow : q₂ = 2 ^ h_exp - 1 := by omega
  have hh_ne_one : h_exp ≠ 1 := by
    rintro rfl
    have : q₂ = 1 := by omega
    omega
  have hh_lt_three : h_exp < 3 := by
    by_contra hh_ge
    have hk : ∃ k : ℕ, h_exp = k + 3 := ⟨h_exp - 3, by omega⟩
    rcases hk with ⟨k, rfl⟩
    have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    have hq₁_eq8 : q₁ = 8 * 2 ^ k + 1 := by rw [hq₁_pow, hpow]
    have hq₁_mod1 : q₁ % 8 = 1 := by omega
    omega
  have hh_eq : h_exp = 2 := by omega
  subst hh_eq
  exact ⟨rfl, by omega, by omega⟩

/-- **Corollary 5.3 (literal Jacobi-symbol form)** (`square_problem_02.tex:209–213`): for
arbitrary odd positive integers $q_1, q_2$ with Jacobi symbols
$\left(\frac{2}{q_1}\right) = \left(\frac{2}{q_2}\right) = -1$ and
$(q_1^2 - q_2^2) / 4 = 2^h$ ($h \ge 1$), one necessarily has $h = 2$, $q_1 = 5$, and $q_2 = 3$
(both prime), so neither $x$ nor $z - x$ can equal $q_1 q_2$ in any primitive rational-distance
square configuration $(x, y, z)$. -/
theorem corollary5_3_not_semiprime_pow_two_diff_jacobi
    {q₁ q₂ : ℕ} (hq₁_pos : 0 < q₁) (hq₂_pos : 0 < q₂)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂)
    (hjac₁ : jacobiSym 2 q₁ = -1) (hjac₂ : jacobiSym 2 q₂ = -1)
    {x y z : ℤ} {h_exp : ℕ}
    (h : IsPrimitiveRationalDistanceSquare x y z)
    (hh : 0 < h_exp)
    (hdiff : ((q₁ : ℤ) ^ 2 - (q₂ : ℤ) ^ 2) / 4 = (2 : ℤ) ^ h_exp) :
    x ≠ (q₁ : ℤ) * (q₂ : ℤ) ∧ z - x ≠ (q₁ : ℤ) * (q₂ : ℤ) := by
  have hq₁_mod := mod_eight_eq_three_or_five_of_jacobiSym_two_eq_neg_one hq₁_odd hjac₁
  have hq₂_mod := mod_eight_eq_three_or_five_of_jacobiSym_two_eq_neg_one hq₂_odd hjac₂
  obtain ⟨rfl, rfl, rfl⟩ :=
    eq_five_and_three_of_pow_two_quarter_diff hq₁_mod hq₂_mod hh hdiff
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact corollary5_3_not_semiprime_pow_two_diff
    (q₁ := 5) (q₂ := 3) (by decide) (by decide) legendreSym_five_two legendreSym_three_two
    h hh hdiff

private lemma theorem6_ordered
    {P₁ P₂ Q₁ Q₂ : ℕ} [Fact P₁.Prime] [Fact P₂.Prime] [Fact Q₁.Prime] [Fact Q₂.Prime]
    (hP₁_odd : P₁ % 2 = 1) (hP₂_odd : P₂ % 2 = 1)
    (hQ₁_odd : Q₁ % 2 = 1) (hQ₂_odd : Q₂ % 2 = 1)
    (hP_lt : P₂ < P₁) (hQ_lt : Q₂ < Q₁)
    (hL_P₁ : legendreSym P₁ 2 = -1) (hL_P₂ : legendreSym P₂ 2 = -1)
    (hL_Q₁ : legendreSym Q₁ 2 = -1) (hL_Q₂ : legendreSym Q₂ 2 = -1)
    {x y z : ℤ} (h : IsPrimitiveRationalDistanceSquare x y z) :
    ¬ (x = (P₁ : ℤ) * (P₂ : ℤ) ∧ z - x = (Q₁ : ℤ) * (Q₂ : ℤ)) := by
  rintro ⟨hx_eq, hzx_eq⟩
  have hP₁_prime : Nat.Prime P₁ := Fact.out
  have hP₂_prime : Nat.Prime P₂ := Fact.out
  have hQ₁_prime : Nat.Prime Q₁ := Fact.out
  have hQ₂_prime : Nat.Prime Q₂ := Fact.out
  have hsq := h.isRationalDistanceSquare
  obtain ⟨hx_pos, hx_lt, hy_pos, hy_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
  have hzx_pos : 0 < z - x := by linarith
  have hzy_pos : 0 < z - y := by linarith
  obtain ⟨hnotP1_xy, _, hnotP1_xzy, _⟩ :=
    not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hP₁_odd hL_P₁ h
  obtain ⟨hnotP2_xy, _, hnotP2_xzy, _⟩ :=
    not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hP₂_odd hL_P₂ h
  obtain ⟨_, hnotQ1_zxy, _, hnotQ1_zxzy⟩ :=
    not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hQ₁_odd hL_Q₁ h
  obtain ⟨_, hnotQ2_zxy, _, hnotQ2_zxzy⟩ :=
    not_prime_dvd_both_legs_of_legendreSym_two_eq_neg_one hQ₂_odd hL_Q₂ h
  have hy_P := even_leg_eq_of_semiprime_of_not_dvd
    hP₁_prime hP₂_prime hP₁_odd hP₂_odd hP_lt.le hx_eq hy_pos hnotP1_xy hnotP2_xy
    hsq.isSquare_origin
  have hzy_P := even_leg_eq_of_semiprime_of_not_dvd
    hP₁_prime hP₂_prime hP₁_odd hP₂_odd hP_lt.le hx_eq hzy_pos hnotP1_xzy hnotP2_xzy
    hsq.isSquare_topLeft
  have hy_Q := even_leg_eq_of_semiprime_of_not_dvd
    hQ₁_prime hQ₂_prime hQ₁_odd hQ₂_odd hQ_lt.le hzx_eq hy_pos hnotQ1_zxy hnotQ2_zxy
    hsq.isSquare_bottomRight
  have hzy_Q := even_leg_eq_of_semiprime_of_not_dvd
    hQ₁_prime hQ₂_prime hQ₁_odd hQ₂_odd hQ_lt.le hzx_eq hzy_pos hnotQ1_zxzy hnotQ2_zxzy
    hsq.isSquare_topRight
  have h2y_ne : 2 * y ≠ 2 * (z - y) := fun heq ↦
    lemma2_not_on_midline (Or.inr (by linarith)) hsq
  have hP₂_ge3 : (3 : ℤ) ≤ (P₂ : ℤ) := by
    have := hP₂_prime.two_le; omega
  have hQ₂_ge3 : (3 : ℤ) ≤ (Q₂ : ℤ) := by
    have := hQ₂_prime.two_le; omega
  have hP_gap : (P₁ : ℤ) ^ 2 - (P₂ : ℤ) ^ 2 < (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 - 1 := by
    have h1 : 0 < (P₁ : ℤ) ^ 2 + 1 := by positivity
    have h2 : 0 < (P₂ : ℤ) ^ 2 - 1 := by nlinarith
    have h3 : 0 < ((P₁ : ℤ) ^ 2 + 1) * ((P₂ : ℤ) ^ 2 - 1) := mul_pos h1 h2
    have h4 : ((P₁ : ℤ) ^ 2 + 1) * ((P₂ : ℤ) ^ 2 - 1) =
        (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 - 1 - ((P₁ : ℤ) ^ 2 - (P₂ : ℤ) ^ 2) := by ring
    linarith
  have hQ_gap : (Q₁ : ℤ) ^ 2 - (Q₂ : ℤ) ^ 2 < (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 - 1 := by
    have h1 : 0 < (Q₁ : ℤ) ^ 2 + 1 := by positivity
    have h2 : 0 < (Q₂ : ℤ) ^ 2 - 1 := by nlinarith
    have h3 : 0 < ((Q₁ : ℤ) ^ 2 + 1) * ((Q₂ : ℤ) ^ 2 - 1) := mul_pos h1 h2
    have h4 : ((Q₁ : ℤ) ^ 2 + 1) * ((Q₂ : ℤ) ^ 2 - 1) =
        (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 - 1 - ((Q₁ : ℤ) ^ 2 - (Q₂ : ℤ) ^ 2) := by ring
    linarith
  have hP_pair :
      (2 * y = (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 - 1 ∧
        2 * (z - y) = (P₁ : ℤ) ^ 2 - (P₂ : ℤ) ^ 2) ∨
      (2 * y = (P₁ : ℤ) ^ 2 - (P₂ : ℤ) ^ 2 ∧
        2 * (z - y) = (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 - 1) := by
    rcases hy_P with h1 | h2 <;> rcases hzy_P with h3 | h4
    · exact False.elim (h2y_ne (by linarith))
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr ⟨h2, h3⟩
    · exact False.elim (h2y_ne (by linarith))
  have hQ_pair :
      (2 * y = (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 - 1 ∧
        2 * (z - y) = (Q₁ : ℤ) ^ 2 - (Q₂ : ℤ) ^ 2) ∨
      (2 * y = (Q₁ : ℤ) ^ 2 - (Q₂ : ℤ) ^ 2 ∧
        2 * (z - y) = (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 - 1) := by
    rcases hy_Q with h1 | h2 <;> rcases hzy_Q with h3 | h4
    · exact False.elim (h2y_ne (by linarith))
    · exact Or.inl ⟨h1, h4⟩
    · exact Or.inr ⟨h2, h3⟩
    · exact False.elim (h2y_ne (by linarith))
  have hprod_sq_eq : (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 - 1 = (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 - 1 := by
    rcases hP_pair with ⟨hP1, hP2⟩ | ⟨hP1, hP2⟩ <;>
    rcases hQ_pair with ⟨hQ1, hQ2⟩ | ⟨hQ1, hQ2⟩ <;>
    linarith
  have hsq_eq : x ^ 2 = (z - x) ^ 2 := by
    calc x ^ 2 = (P₁ : ℤ) ^ 2 * (P₂ : ℤ) ^ 2 := by rw [hx_eq]; ring
      _ = (Q₁ : ℤ) ^ 2 * (Q₂ : ℤ) ^ 2 := by linarith
      _ = (z - x) ^ 2 := by rw [hzx_eq]; ring
  have hfac : (x - (z - x)) * (x + (z - x)) = 0 := by linear_combination hsq_eq
  have hx_eq_zx : x = z - x := by
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  exact lemma2_not_on_midline (Or.inl (by linarith)) hsq

/-- **Theorem 6** (`square_problem_02.tex:215–230`): in any primitive rational-distance square
configuration $(x, y, z)$, $x$ and $z - x$ cannot simultaneously equal $p_1 p_2$ and $q_1 q_2$
where $p_1, p_2, q_1, q_2$ are odd primes with $p_1 \ne p_2$, $q_1 \ne q_2$, and
$\left(\frac{2}{p_1}\right) = \left(\frac{2}{p_2}\right) = \left(\frac{2}{q_1}\right) =
\left(\frac{2}{q_2}\right) = -1$. -/
theorem theorem6_not_both_semiprime_of_legendreSym_two_eq_neg_one
    {p₁ p₂ q₁ q₂ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime] [Fact q₁.Prime] [Fact q₂.Prime]
    (hp₁_odd : p₁ % 2 = 1) (hp₂_odd : p₂ % 2 = 1)
    (hq₁_odd : q₁ % 2 = 1) (hq₂_odd : q₂ % 2 = 1)
    (hp_ne : p₁ ≠ p₂) (hq_ne : q₁ ≠ q₂)
    (hleg_p₁ : legendreSym p₁ 2 = -1) (hleg_p₂ : legendreSym p₂ 2 = -1)
    (hleg_q₁ : legendreSym q₁ 2 = -1) (hleg_q₂ : legendreSym q₂ 2 = -1)
    {x y z : ℤ} (h : IsPrimitiveRationalDistanceSquare x y z) :
    ¬ (x = (p₁ : ℤ) * (p₂ : ℤ) ∧ z - x = (q₁ : ℤ) * (q₂ : ℤ)) := by
  rintro ⟨hx_eq, hzx_eq⟩
  rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt <;>
  rcases lt_or_gt_of_ne hq_ne with hq_lt | hq_gt
  · exact theorem6_ordered hp₂_odd hp₁_odd hq₂_odd hq₁_odd hp_lt hq_lt
      hleg_p₂ hleg_p₁ hleg_q₂ hleg_q₁ h
      ⟨by rw [hx_eq, mul_comm], by rw [hzx_eq, mul_comm]⟩
  · exact theorem6_ordered hp₂_odd hp₁_odd hq₁_odd hq₂_odd hp_lt hq_gt
      hleg_p₂ hleg_p₁ hleg_q₁ hleg_q₂ h
      ⟨by rw [hx_eq, mul_comm], hzx_eq⟩
  · exact theorem6_ordered hp₁_odd hp₂_odd hq₂_odd hq₁_odd hp_gt hq_lt
      hleg_p₁ hleg_p₂ hleg_q₂ hleg_q₁ h
      ⟨hx_eq, by rw [hzx_eq, mul_comm]⟩
  · exact theorem6_ordered hp₁_odd hp₂_odd hq₁_odd hq₂_odd hp_gt hq_gt
      hleg_p₁ hleg_p₂ hleg_q₁ hleg_q₂ h
      ⟨hx_eq, hzx_eq⟩

/-! ### Section 3: Three-vertex rational-distance examples and the complete $z = 60$ analysis -/

/-- **Section 3 three-vertex distance examples** (`square_problem_02.tex:239`): the interior triples
$(x, y, z) = (7, 24, 52)$ and $(x, y, z) = (297, 304, 700)$ each have three integer distances to
vertices of the square of side $z$. -/
theorem section3_three_vertex_examples :
    IsThreeVertexDistanceSquare 7 24 52 ∧ IsThreeVertexDistanceSquare 297 304 700 :=
  ⟨isThreeVertexDistanceSquare_7_24_52, isThreeVertexDistanceSquare_297_304_700⟩

/-- **Section 3 exclusions at $z = 60$ by Theorem 3** (`square_problem_02.tex:248–250`): for
$z = 60$, no rational-distance square configuration $(x, y, 60)$ can have $x$ in the list of $20$
odd integers $\{1, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 55, 57, 59\}$ for
which either $x$ or $60 - x$ is an odd prime. -/
theorem z_sixty_excluded_x_by_theorem3 {x y : ℤ}
    (hx : x ∈ ({1, 3, 5, 7, 11, 13, 17, 19, 23, 29,
                31, 37, 41, 43, 47, 49, 53, 55, 57, 59} : Finset ℤ)) :
    ¬ IsRationalDistanceSquare x y 60 := by
  intro hsq
  obtain ⟨h1, h2⟩ := theorem3_not_odd_prime hsq
  fin_cases hx <;>
  · first
    | exact h1 ⟨by decide, by decide⟩
    | exact h2 ⟨by decide, by decide⟩

/-- **Section 3 exclusions at $z = 60$ by Theorem 4** (`square_problem_02.tex:252–254`): for
$z = 60$, no primitive rational-distance square configuration $(x, y, 60)$ can have $x$ in the list
of $10$ odd integers $\{3, 5, 9, 25, 27, 33, 35, 51, 55, 57\}$ for which either $x$ or $60 - x$ is a
prime power $3^n$ or $5^n$. -/
theorem z_sixty_excluded_x_by_theorem4 {x y : ℤ}
    (hx : x ∈ ({3, 5, 9, 25, 27, 33, 35, 51, 55, 57} : Finset ℤ)) :
    ¬ IsPrimitiveRationalDistanceSquare x y 60 := by
  intro hprim
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h3_1 := (theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    (p := 3) (n := 1) (by decide) legendreSym_three_two (by decide) hprim)
  have h3_2 := (theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    (p := 3) (n := 2) (by decide) legendreSym_three_two (by decide) hprim)
  have h3_3 := (theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    (p := 3) (n := 3) (by decide) legendreSym_three_two (by decide) hprim)
  have h5_1 := (theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    (p := 5) (n := 1) (by decide) legendreSym_five_two (by decide) hprim)
  have h5_2 := (theorem4_not_prime_pow_of_legendreSym_two_eq_neg_one
    (p := 5) (n := 2) (by decide) legendreSym_five_two (by decide) hprim)
  fin_cases hx <;> omega

/-- **Section 3 exclusions at $z = 60$ by Theorem 5** (`square_problem_02.tex:256–258`): for
$z = 60$, no primitive rational-distance square configuration $(x, y, 60)$ can have $y$ in the list
of $12$ multiples of $4$, $\{4, 8, 12, 16, 24, 28, 32, 36, 44, 48, 52, 56\}$, for which either $y$
or $60 - y$ equals $2^{h+1}$ ($h \in \{1, 2, 3, 4\}$) or $2^{h+1} \cdot 3$ ($h \in \{2, 3\}$). -/
theorem z_sixty_excluded_y_by_theorem5 {x y : ℤ}
    (hprim : IsPrimitiveRationalDistanceSquare x y 60)
    (hy : y ∈ ({4, 8, 12, 16, 24, 28, 32, 36, 44, 48, 52, 56} : Finset ℤ)) :
    False := by
  have h_pow1 := corollary5_1_not_pow_two (h_exp := 1) hprim (by decide)
  have h_pow2 := corollary5_1_not_pow_two (h_exp := 2) hprim (by decide)
  have h_pow3 := corollary5_1_not_pow_two (h_exp := 3) hprim (by decide)
  have h_pow4 := corollary5_1_not_pow_two (h_exp := 4) hprim (by decide)
  have h_m3 : ∀ p : ℕ, (hp : Nat.Prime p) → (p : ℤ) ∣ 3 →
      p % 4 = 1 ∨ @legendreSym p ⟨hp⟩ 2 = -1 := by
    intro p hp hp3
    have hdvd : p ∣ 3 := Int.natCast_dvd_natCast.mp hp3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with hp1 | hp_eq
    · exact False.elim (hp.ne_one hp1)
    · subst hp_eq
      exact Or.inr legendreSym_three_two
  have h_24 := theorem5_not_dyadic_dominant_even_margin
    (m := 3) (h_exp := 2) hprim (by decide) (by decide) (by decide) h_m3
  have h_48 := theorem5_not_dyadic_dominant_even_margin
    (m := 3) (h_exp := 3) hprim (by decide) (by decide) (by decide) h_m3
  fin_cases hy <;> omega

/-- **Section 3 main conclusion for primitive triples at $z = 60$** (`square_problem_02.tex:258`):
combining Theorem 5 (excluding $y \in \{4, 8, 12, 16, 24, 28, 32, 36, 44, 48, 52, 56\}$) and Lemma 3
at $n = 3$ (excluding $y \in \{20, 40\}$), no primitive rational-distance square configuration
exists for $z = 60$. -/
theorem not_isPrimitiveRationalDistanceSquare_sixty (x y : ℤ) :
    ¬ IsPrimitiveRationalDistanceSquare x y 60 := by
  have h_odd_x : ∀ {a b : ℤ}, IsPrimitiveRationalDistanceSquare a b 60 → a % 2 = 1 → False := by
    intro a b hprim ha_odd
    have hsq := hprim.isRationalDistanceSquare
    obtain ⟨_, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq
    obtain ⟨k, rfl⟩ := four_dvd_y_of_odd_x hsq ha_odd
    have hk_range : 4 * k ∈ ({4, 8, 12, 16, 24, 28, 32, 36, 44, 48, 52, 56} : Finset ℤ) ∨
        (4 * k = 20 ∨ 4 * k = 40) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rcases hk_range with h5 | h3
    · exact z_sixty_excluded_y_by_theorem5 hprim h5
    · exact lemma3_three_at_sixty h3 hsq
  intro hprim
  rcases (even_z_and_odd_even_of_isPrimitive hprim).2 with ⟨hx_odd, _⟩ | ⟨_, hy_odd⟩
  · exact h_odd_x hprim hx_odd
  · exact h_odd_x hprim.swap_xy hy_odd

/-- **Section 3 complete impossibility at $z = 60$** (`square_problem_02.tex:258`): no
rational-distance square configuration $(x, y, 60)$ (primitive or imprimitive) exists. -/
theorem not_isRationalDistanceSquare_sixty (x y : ℤ) :
    ¬ IsRationalDistanceSquare x y 60 := by
  intro hsq
  obtain ⟨g, x₀, y₀, z₀, hg_pos, _, _, hz_eq, hprim⟩ := hsq.exists_primitive
  have h_odd_z₀ : ∀ {a b : ℤ}, IsPrimitiveRationalDistanceSquare a b z₀ → a % 2 = 1 → False := by
    intro a b hprim₀ ha_odd
    obtain ⟨m, hm_eq⟩ := twelve_dvd_z_of_isPrimitive_of_odd_x hprim₀ ha_odd
    have hz₀_pos : 0 < z₀ := hprim₀.isRationalDistanceSquare.pos_z
    have hm_pos : 0 < m := by linarith
    have hgm : g * m = 5 := by
      have : 60 = 12 * (g * m) := by
        calc (60 : ℤ) = g * z₀ := hz_eq
          _ = g * (12 * m) := by rw [hm_eq]
          _ = 12 * (g * m) := by ring
      linarith
    have hm_le : m ≤ 5 := by nlinarith
    have hm_cases : z₀ = 12 ∨ z₀ = 60 := by
      have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hm_cases with hz12 | hz60
    · rw [hz12] at hprim₀
      have hsq₁₂ := hprim₀.isRationalDistanceSquare
      obtain ⟨_, _, hb_pos, hb_lt⟩ := pos_margins_of_isRationalDistanceSquare hsq₁₂
      obtain ⟨k, rfl⟩ := four_dvd_y_of_odd_x hsq₁₂ ha_odd
      have h_pow1 := corollary5_1_not_pow_two (h_exp := 1) hprim₀ (by decide)
      omega
    · rw [hz60] at hprim₀
      exact not_isPrimitiveRationalDistanceSquare_sixty a b hprim₀
  rcases (even_z_and_odd_even_of_isPrimitive hprim).2 with ⟨hx_odd, _⟩ | ⟨_, hy_odd⟩
  · exact h_odd_z₀ hprim hx_odd
  · exact h_odd_z₀ hprim.swap_xy hy_odd

end Papers.arxiv_2111_02888

end
