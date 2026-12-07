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

public import Papers.arxiv_2111_02888.Basic
import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Edge Impossibility and Strict Interior Margin Positivity (Lemma 1)

This module formalizes **Lemma 1** (`square_problem_02.tex:71–74`) and strict interior margin
positivity (`square_problem_02.tex:84`) of Yasushi Ieno, *Other special cases of a square problem*
(`arXiv:2111.02888v2`):

- On the edges of a square with integer side-width ($x = 0$, $x = z$, $y = 0$, or $y = z$), no point
  has four integer distances to the vertices (`lemma1_not_on_edge`,
  `rationalDistanceSquareSideRatioConjecture_one`).
- Consequently, every rational-distance square configuration satisfies $0 < x < z$ and
  $0 < y < z$ (`pos_margins_of_isRationalDistanceSquare`).

## Main declarations

- `Papers.arxiv_2111_02888.lemma1_not_on_edge`: Lemma 1.
- `Papers.arxiv_2111_02888.rationalDistanceSquareSideRatioConjecture_one`: conjecture slice at
  $n = 1$.
- `Papers.arxiv_2111_02888.pos_margins_of_isRationalDistanceSquare`: $0 < x < z$ and $0 < y < z$.
- `Papers.arxiv_2111_02888.eq_and_eq_of_mul_eq_mul_of_isCoprime`,
  `Papers.arxiv_2111_02888.exists_four_factor_of_mul_eq_mul`,
  `Papers.arxiv_2111_02888.odd_and_odd_of_mul_odd`: shared coprime four-factor decomposition and
  parity helpers for Fermat descent.

## Source correspondence

- `square_problem_02.tex`:
  - **Lemma 1** (`lines 71–74, 84`): `lemma1_not_on_edge`,
    `rationalDistanceSquareSideRatioConjecture_one`, `pos_margins_of_isRationalDistanceSquare`.
-/

public section

namespace Papers.arxiv_2111_02888

open PaperLib.Diophantine

private lemma sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_four_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

private lemma sq_emod_eight_of_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have h : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h <;>
  · rw [sq, Int.mul_emod, h]; decide

/-! ### Quartic descent for Lemma 1 (edges) -/

/-- If $A \cdot D = B \cdot C$ in $\mathbb{Z}$ with $A, C > 0$ and $\gcd(A, B) = \gcd(C, D) = 1$,
then $A = C$ and $B = D$. -/
theorem eq_and_eq_of_mul_eq_mul_of_isCoprime {A B C D : ℤ}
    (hA : 0 < A) (hC : 0 < C)
    (hAB : IsCoprime A B) (hCD : IsCoprime C D) (hmul : A * D = B * C) :
    A = C ∧ B = D := by
  have hAC : A ∣ C := hAB.dvd_of_dvd_mul_left ⟨D, by linarith⟩
  have hCA : C ∣ A := hCD.dvd_of_dvd_mul_left ⟨B, by linarith⟩
  have h1 : A = C := Int.dvd_antisymm hA.le hC.le hAC hCA
  rw [h1] at hmul
  exact ⟨h1, mul_right_cancel₀ hC.ne' (by linarith)⟩

/-- Four-factor decomposition of $u_1 v_1 = u_2 v_2$ in $\mathbb{Z}$ for coprime pairs
$(u_1, v_1)$ and $(u_2, v_2)$. -/
theorem exists_four_factor_of_mul_eq_mul {u₁ v₁ u₂ v₂ : ℤ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₂ : 0 < v₂)
    (hcop₁ : Int.gcd u₁ v₁ = 1) (hcop₂ : Int.gcd u₂ v₂ = 1)
    (hmul : u₁ * v₁ = u₂ * v₂) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      Int.gcd a b = 1 ∧ Int.gcd a c = 1 ∧ Int.gcd a d = 1 ∧
      Int.gcd b c = 1 ∧ Int.gcd b d = 1 ∧ Int.gcd c d = 1 ∧
      u₁ = a * b ∧ v₁ = c * d ∧ u₂ = a * c ∧ v₂ = b * d := by
  let a : ℤ := (Int.gcd u₁ u₂ : ℤ)
  have hd_pos : 0 < Int.gcd u₁ u₂ := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu₁.ne')
  have ha_pos : 0 < a := Int.natCast_pos.mpr hd_pos
  obtain ⟨b, hb⟩ := Int.gcd_dvd_left u₁ u₂
  obtain ⟨c, hc⟩ := Int.gcd_dvd_right u₁ u₂
  have hb_pos : 0 < b := pos_of_mul_pos_right (hb ▸ hu₁) ha_pos.le
  have hc_pos : 0 < c := pos_of_mul_pos_right (hc ▸ hu₂) ha_pos.le
  have hbc_cop : Int.gcd b c = 1 := by
    have h1 := Int.gcd_mul_left a b c
    rw [← hb, ← hc, Int.natAbs_natCast] at h1
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
  have hbv_eq : b * v₁ = c * v₂ := by
    apply mul_left_cancel₀ ha_pos.ne'
    calc a * (b * v₁) = (a * b) * v₁ := by ring
      _ = u₁ * v₁ := by rw [← hb]
      _ = u₂ * v₂ := hmul
      _ = (a * c) * v₂ := by rw [← hc]
      _ = a * (c * v₂) := by ring
  have hbdvd : b ∣ v₂ :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hbc_cop).dvd_of_dvd_mul_left ⟨v₁, hbv_eq.symm⟩
  obtain ⟨d, hd⟩ := hbdvd
  have hd_pos : 0 < d := pos_of_mul_pos_right (hd ▸ hv₂) hb_pos.le
  have hv₁_eq : v₁ = c * d := by
    apply mul_left_cancel₀ hb_pos.ne'
    calc b * v₁ = c * v₂ := hbv_eq
      _ = c * (b * d) := by rw [hd]
      _ = b * (c * d) := by ring
  have hc₁ : IsCoprime (a * b) (c * d) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (hb ▸ hv₁_eq ▸ hcop₁)
  have hc₂ : IsCoprime (a * c) (b * d) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (hc ▸ hd ▸ hcop₂)
  refine ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos,
    Int.isCoprime_iff_gcd_eq_one.mp hc₂.of_mul_left_left.of_mul_right_left,
    Int.isCoprime_iff_gcd_eq_one.mp hc₁.of_mul_left_left.of_mul_right_left,
    Int.isCoprime_iff_gcd_eq_one.mp hc₁.of_mul_left_left.of_mul_right_right,
    hbc_cop,
    Int.isCoprime_iff_gcd_eq_one.mp hc₁.of_mul_left_right.of_mul_right_right,
    Int.isCoprime_iff_gcd_eq_one.mp hc₂.of_mul_left_right.of_mul_right_right,
    hb, hv₁_eq, hc, hd⟩

/-- If $a b \equiv 1 \pmod{2}$ in $\mathbb{Z}$, then both $a$ and $b$ are odd. -/
theorem odd_and_odd_of_mul_odd {a b : ℤ} (h : (a * b) % 2 = 1) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have ha := Int.emod_two_eq_zero_or_one a
  have hb := Int.emod_two_eq_zero_or_one b
  rw [Int.mul_emod] at h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h ⊢

private lemma descent_step_sq_sub_sq_eq_sq_add_sq {n : ℕ}
    (hn_odd : n % 2 = 1) (hnp : Nat.Prime (n ^ 2 + 4))
    {u v₀ b c : ℤ} (hu_pos : 0 < u) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hu_odd : u % 2 = 1) (hv₀_even : v₀ % 2 = 0) (hc_odd : c % 2 = 1)
    (hcop_uv₀ : Int.gcd u v₀ = 1) (hcop_nu : Int.gcd (n : ℤ) u = 1)
    (hcop_bc : Int.gcd b c = 1)
    (heq1 : u ^ 2 - ((n : ℤ) * v₀) ^ 2 = b ^ 2 + c ^ 2)
    (heq2 : 2 * u * v₀ = b * c) :
    ∃ u₁ v₁ b₁ c₁ : ℤ, 0 < u₁ ∧ u₁ < u ∧ 0 < v₁ ∧ 0 < b₁ ∧ 0 < c₁ ∧
      Int.gcd u₁ v₁ = 1 ∧ Int.gcd b₁ c₁ = 1 ∧
      u₁ ^ 2 - v₁ ^ 2 = b₁ ^ 2 + c₁ ^ 2 ∧ 2 * u₁ * v₁ = (n : ℤ) * b₁ * c₁ := by
  have hcop_u2v : Int.gcd u (2 * v₀) = 1 := by
    have hu2 : IsCoprime u 2 := ⟨1, -(u / 2), by omega⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp
      (hu2.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hcop_uv₀))
  obtain ⟨p, q, r, s, hp_pos, hq_pos, hr_pos, hs_pos,
      _, _, hps_cop, hqr_cop, _, hrs_cop,
      hu_eq, h2v_eq, hb_eq, hc_eq⟩ :=
    exists_four_factor_of_mul_eq_mul hu_pos hb_pos hc_pos
      hcop_u2v hcop_bc (by linarith)
  have hp_odd : p % 2 = 1 := (odd_and_odd_of_mul_odd (hu_eq ▸ hu_odd)).1
  have hq_odd : q % 2 = 1 := (odd_and_odd_of_mul_odd (hu_eq ▸ hu_odd)).2
  have hs_odd : s % 2 = 1 := (odd_and_odd_of_mul_odd (hc_eq ▸ hc_odd)).2
  have hr_mod4 : r % 4 = 0 := by
    have hv4 : (r * s) % 4 = 0 := by
      have : 2 * v₀ = r * s := h2v_eq
      omega
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases hs4 with hs4 | hs4 <;>
    · rw [Int.mul_emod, hs4] at hv4; omega
  obtain ⟨r₀, hr₀_eq⟩ : (2 : ℤ) ∣ r := Int.dvd_of_emod_eq_zero (by omega)
  have hr₀_pos : 0 < r₀ := by linarith
  have hr₀_even : r₀ % 2 = 0 := by omega
  have hv₀_eq : v₀ = r₀ * s := by rw [hr₀_eq] at h2v_eq; linarith
  have hb_eq' : b = 2 * p * r₀ := by rw [hb_eq, hr₀_eq]; ring
  have hqr₀_cop : Int.gcd q r₀ = 1 := by
    have h1 : IsCoprime q (2 * r₀) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (hr₀_eq ▸ hqr_cop)
    exact Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_right
  have hpoly : p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) = s ^ 2 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) := by
    calc p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2)
        = (p * q) ^ 2 - (2 * p * r₀) ^ 2 := by ring
      _ = u ^ 2 - b ^ 2 := by rw [← hu_eq, ← hb_eq']
      _ = ((n : ℤ) * v₀) ^ 2 + c ^ 2 := by linarith [heq1]
      _ = ((n : ℤ) * (r₀ * s)) ^ 2 + (q * s) ^ 2 := by rw [hv₀_eq, hc_eq]
      _ = s ^ 2 * (q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2) := by ring
  have hB_pos : 0 < q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2 := by positivity
  have hA_pos : 0 < q ^ 2 - 4 * r₀ ^ 2 := by
    have : 0 < p ^ 2 * (q ^ 2 - 4 * r₀ ^ 2) := by
      rw [hpoly]; positivity
    exact pos_of_mul_pos_right this (by positivity)
  let A0 := q ^ 2 - 4 * r₀ ^ 2
  let B0 := q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2
  let gd : ℕ := Int.gcd A0 B0
  have hgd_pos : 0 < gd := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hA_pos.ne')
  let g : ℤ := (gd : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr hgd_pos
  obtain ⟨A, hA⟩ := Int.gcd_dvd_left A0 B0
  obtain ⟨B, hB⟩ := Int.gcd_dvd_right A0 B0
  have hA1_pos : 0 < A := pos_of_mul_pos_right (hA ▸ hA_pos) hg_pos.le
  have hB1_pos : 0 < B := pos_of_mul_pos_right (hB ▸ hB_pos) hg_pos.le
  have hAB_cop : IsCoprime A B := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h1 := Int.gcd_mul_left g A B
    rw [← hA, ← hB, Int.natAbs_natCast] at h1
    exact Nat.eq_of_mul_eq_mul_left hgd_pos (by linarith)
  have hps_cop2 : IsCoprime (p ^ 2) (s ^ 2) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hps_cop).pow
  have hpB : p ^ 2 * A = s ^ 2 * B := by
    apply mul_left_cancel₀ hg_pos.ne'
    calc g * (p ^ 2 * A) = p ^ 2 * (g * A) := by ring
      _ = p ^ 2 * A0 := by rw [← hA]
      _ = s ^ 2 * B0 := hpoly
      _ = s ^ 2 * (g * B) := by rw [← hB]
      _ = g * (s ^ 2 * B) := by ring
  obtain ⟨hp2B, hAs2⟩ :=
    eq_and_eq_of_mul_eq_mul_of_isCoprime (by positivity) hB1_pos hps_cop2 hAB_cop.symm hpB
  have hA_eq : q ^ 2 - 4 * r₀ ^ 2 = g * s ^ 2 := by rw [hAs2]; exact hA
  have hB_eq : q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2 = g * p ^ 2 := by rw [hp2B]; exact hB
  have hg_dvd : g ∣ (n : ℤ) ^ 2 + 4 := by
    obtain ⟨uq, ur, huqr⟩ : IsCoprime (q ^ 2) (r₀ ^ 2) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hqr₀_cop).pow
    refine ⟨uq * ((n : ℤ) ^ 2 * s ^ 2 + 4 * p ^ 2) + ur * (p ^ 2 - s ^ 2), ?_⟩
    linear_combination -((n : ℤ) ^ 2 + 4) * huqr +
      uq * ((n : ℤ) ^ 2 * hA_eq + 4 * hB_eq) + ur * (hB_eq - hA_eq)
  have hgd_dvd : gd ∣ n ^ 2 + 4 := by
    have : (gd : ℤ) ∣ ((n ^ 2 + 4 : ℕ) : ℤ) := by
      push_cast; exact hg_dvd
    exact Int.natCast_dvd_natCast.mp this
  have hg_eq_one : g = 1 := by
    rcases hnp.eq_one_or_self_of_dvd gd hgd_dvd with h1 | hself
    · change (gd : ℤ) = 1
      exact_mod_cast h1
    · exfalso
      have hg_val : g = (n : ℤ) ^ 2 + 4 := by
        change (gd : ℤ) = (n : ℤ) ^ 2 + 4
        exact_mod_cast hself
      have hn_odd_z : (n : ℤ) % 2 = 1 := by omega
      have hn2_8 : (n : ℤ) ^ 2 % 8 = 1 := sq_emod_eight_of_odd hn_odd_z
      have hq2_8 : q ^ 2 % 8 = 1 := sq_emod_eight_of_odd hq_odd
      have hs2_8 : s ^ 2 % 8 = 1 := sq_emod_eight_of_odd hs_odd
      have hr0_8 : (4 * r₀ ^ 2) % 8 = 0 := by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hr₀_even
        have : 4 * (2 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
        rw [this, Int.mul_emod_right]
      have hlhs : (q ^ 2 - 4 * r₀ ^ 2) % 8 = 1 := by omega
      have hrhs : (g * s ^ 2) % 8 = 5 := by
        rw [hg_val, Int.mul_emod, hs2_8]
        omega
      rw [hA_eq] at hlhs
      omega
  rw [hg_eq_one, one_mul] at hA_eq hB_eq
  have hn_pos : 0 < (n : ℤ) := by
    have : 0 < n := by omega
    exact Int.natCast_pos.mpr this
  have hprim1 : PythagoreanTriple.IsPosPrimitive q ((n : ℤ) * r₀) p := by
    refine ⟨?_, hq_pos, by positivity, hp_pos, ?_⟩
    · calc q * q + (n : ℤ) * r₀ * ((n : ℤ) * r₀)
          = q ^ 2 + (n : ℤ) ^ 2 * r₀ ^ 2 := by ring
        _ = p ^ 2 := hB_eq
        _ = p * p := sq p
    · have hqn : IsCoprime q (n : ℤ) := by
        have hnu : IsCoprime (n : ℤ) (p * q) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (hu_eq ▸ hcop_nu)
        exact hnu.of_mul_right_right.symm
      exact Int.isCoprime_iff_gcd_eq_one.mp
        (hqn.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hqr₀_cop))
  have hprim2 : PythagoreanTriple.IsPosPrimitive s (2 * r₀) q := by
    refine ⟨?_, hs_pos, by positivity, hq_pos, ?_⟩
    · calc s * s + 2 * r₀ * (2 * r₀)
          = s ^ 2 + 4 * r₀ ^ 2 := by ring
        _ = q ^ 2 := by linarith [hA_eq]
        _ = q * q := sq q
    · rw [← hr₀_eq, Int.gcd_comm]
      exact hrs_cop
  obtain ⟨u₁, v₁, hv₁_pos, hvu₁, huv₁_cop, _, hq_uv₁, hnr₀_uv₁, hp_uv₁⟩ :=
    hprim1.exists_euclid_of_odd_left hq_odd
  obtain ⟨b₁, c₁, hc₁_pos, hcb₁, hbc₁_cop, _, _, h2r₀_bc₁, hq_bc₁⟩ :=
    hprim2.exists_euclid_of_odd_left hs_odd
  have hu₁_pos : 0 < u₁ := by linarith
  have hb₁_pos : 0 < b₁ := by linarith
  have hu₁_lt_u : u₁ < u := by
    have h1 : u₁ ≤ u₁ ^ 2 := Int.le_self_sq u₁
    have h2 : 0 < v₁ ^ 2 := by positivity
    have h3 : u₁ < p := by linarith
    have h4 : p ≤ u := by
      rw [hu_eq]
      exact le_mul_of_one_le_right hp_pos.le hq_pos
    exact lt_of_lt_of_le h3 h4
  refine ⟨u₁, v₁, b₁, c₁, hu₁_pos, hu₁_lt_u, hv₁_pos, hb₁_pos, hc₁_pos,
    huv₁_cop, hbc₁_cop, by linarith, ?_⟩
  have hr₀_bc₁ : r₀ = b₁ * c₁ := by linarith
  linear_combination -hnr₀_uv₁ + (n : ℤ) * hr₀_bc₁

private lemma not_exists_sq_sub_sq_eq_sq_add_sq :
    ¬ ∃ m : ℕ, ∃ v b c : ℤ, 0 < m ∧ 0 < v ∧ 0 < b ∧ 0 < c ∧
      Int.gcd (m : ℤ) v = 1 ∧ Int.gcd b c = 1 ∧
      (m : ℤ) ^ 2 - v ^ 2 = b ^ 2 + c ^ 2 ∧ 2 * (m : ℤ) * v = b * c := by
  classical
  intro hex
  let m : ℕ := Nat.find hex
  obtain ⟨v, b, c, hm_pos, hv_pos, hb_pos, hc_pos, hcop_uv, hcop_bc, heq1, heq2⟩ :=
    Nat.find_spec hex
  have hmin : ∀ k : ℕ, (∃ v' b' c' : ℤ, 0 < k ∧ 0 < v' ∧ 0 < b' ∧ 0 < c' ∧
      Int.gcd (k : ℤ) v' = 1 ∧ Int.gcd b' c' = 1 ∧
      (k : ℤ) ^ 2 - v' ^ 2 = b' ^ 2 + c' ^ 2 ∧ 2 * (k : ℤ) * v' = b' * c') → m ≤ k :=
    fun k hk ↦ Nat.find_min' hex hk
  let u : ℤ := (m : ℤ)
  have hu_pos : 0 < u := Int.natCast_pos.mpr hm_pos
  have hbc_not_both_even : ¬ (b % 2 = 0 ∧ c % 2 = 0) := by
    rintro ⟨hb2, hc2⟩
    have h2 : 2 ∣ Int.gcd b c :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero hb2) (Int.dvd_of_emod_eq_zero hc2)
    rw [hcop_bc] at h2; revert h2; decide
  have hbc_not_both_odd : ¬ (b % 2 = 1 ∧ c % 2 = 1) := by
    rintro ⟨hb2, hc2⟩
    have h1 : (b * c) % 2 = 1 := by rw [Int.mul_emod, hb2, hc2]; decide
    have h2 : (b * c) % 2 = 0 := by
      have : b * c = 2 * (u * v) := by linarith
      rw [this, Int.mul_emod_right]
    omega
  have hwlog_bc : ∃ b₀ c₀ : ℤ, 0 < b₀ ∧ 0 < c₀ ∧ b₀ % 2 = 0 ∧ c₀ % 2 = 1 ∧
      Int.gcd b₀ c₀ = 1 ∧ u ^ 2 - v ^ 2 = b₀ ^ 2 + c₀ ^ 2 ∧ 2 * u * v = b₀ * c₀ := by
    rcases Int.emod_two_eq_zero_or_one b with hb2 | hb2
    · exact ⟨b, c, hb_pos, hc_pos, hb2, by omega, hcop_bc, heq1, heq2⟩
    · exact ⟨c, b, hc_pos, hb_pos, by omega, hb2, by rwa [Int.gcd_comm],
        by linarith, by linarith⟩
  obtain ⟨b₀, c₀, hb₀_pos, hc₀_pos, hb₀_even, hc₀_odd, hcop_b₀c₀, heq1', heq2'⟩ := hwlog_bc
  have hbc_mod4 : (b₀ ^ 2 + c₀ ^ 2) % 4 = 1 := by
    have hc4 := sq_emod_four_of_odd hc₀_odd
    obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb₀_even
    have hb4 : (2 * k) ^ 2 % 4 = 0 := by
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Int.mul_emod_right]
    omega
  have huv_not_both_even : ¬ (u % 2 = 0 ∧ v % 2 = 0) := by
    rintro ⟨hu2, hv2⟩
    have h2 : 2 ∣ Int.gcd u v :=
      Int.dvd_gcd (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
    rw [hcop_uv] at h2; revert h2; decide
  have hu_odd : u % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
    · exfalso
      have hv2 : v % 2 = 1 := by omega
      have hv4 := sq_emod_four_of_odd hv2
      obtain ⟨k, hku⟩ := Int.dvd_of_emod_eq_zero hu2
      have hu4 : u ^ 2 % 4 = 0 := by
        rw [hku]
        have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        rw [this, Int.mul_emod_right]
      omega
    · exact hu2
  have hv_even : v % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exact hv2
    · exfalso
      have hu4 := sq_emod_four_of_odd hu_odd
      have hv4 := sq_emod_four_of_odd hv2
      omega
  obtain ⟨u₁, v₁, b₁, c₁, hu₁_pos, hu₁_lt_u, hv₁_pos, hb₁_pos, hc₁_pos,
      huv₁_cop, hbc₁_cop, heq1_1, heq2_1⟩ :=
    descent_step_sq_sub_sq_eq_sq_add_sq (n := 1) (by decide) (by decide)
      hu_pos hb₀_pos hc₀_pos hu_odd hv_even hc₀_odd
      hcop_uv (Int.gcd_one_left u) hcop_b₀c₀
      (by simpa using heq1') (by simpa using heq2')
  have hle := hmin u₁.natAbs ⟨v₁, b₁, c₁, Int.natAbs_pos.mpr hu₁_pos.ne',
    hv₁_pos, hb₁_pos, hc₁_pos,
    by rwa [Int.natAbs_of_nonneg hu₁_pos.le], hbc₁_cop,
    by rw [Int.natAbs_of_nonneg hu₁_pos.le]; exact heq1_1,
    by rw [Int.natAbs_of_nonneg hu₁_pos.le]; simpa using heq2_1⟩
  have : (u₁.natAbs : ℤ) = u₁ := Int.natAbs_of_nonneg hu₁_pos.le
  omega

private lemma not_exists_edge_triangles {x₀ z₀ b₀ c₀ : ℤ}
    (hprim1 : PythagoreanTriple.IsPosPrimitive x₀ z₀ b₀)
    (hprim2 : PythagoreanTriple.IsPosPrimitive (z₀ - x₀) z₀ c₀) : False := by
  have hz₀_even : z₀ % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one z₀ with hz2 | hz2
    · exact hz2
    · exfalso
      have hx2 : x₀ % 2 = 0 := by
        rcases hprim1.even_odd with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · omega
      have hzx2 : (z₀ - x₀) % 2 = 0 := by
        rcases hprim2.even_odd with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · omega
      omega
  have hx₀_odd : x₀ % 2 = 1 := by
    rcases hprim1.even_odd with ⟨_, h2⟩ | ⟨h1, _⟩
    · omega
    · exact h1
  have hzx₀_odd : (z₀ - x₀) % 2 = 1 := by omega
  obtain ⟨u₁, v₁, hv₁_pos, hvu₁, huv₁_cop, huv₁_par, hx₀_eq, hz₀_eq1, _⟩ :=
    hprim1.exists_euclid_of_odd_left hx₀_odd
  obtain ⟨u₂, v₂, hv₂_pos, hvu₂, huv₂_cop, huv₂_par, hzx₀_eq, hz₀_eq2, _⟩ :=
    hprim2.exists_euclid_of_odd_left hzx₀_odd
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_pos : 0 < u₂ := by linarith
  obtain ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos,
      _, _, had_cop, hbc_cop, _, _,
      hu₁_eq, hv₁_eq, hu₂_eq, hv₂_eq⟩ :=
    exists_four_factor_of_mul_eq_mul hu₁_pos hu₂_pos hv₂_pos
      huv₁_cop huv₂_cop (by linarith)
  have hsum : (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) = 2 * a * b * c * d := by
    calc (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2)
        = (a * b) ^ 2 - (c * d) ^ 2 + ((a * c) ^ 2 - (b * d) ^ 2) := by ring
      _ = (u₁ ^ 2 - v₁ ^ 2) + (u₂ ^ 2 - v₂ ^ 2) := by
          rw [← hu₁_eq, ← hv₁_eq, ← hu₂_eq, ← hv₂_eq]
      _ = x₀ + (z₀ - x₀) := by rw [← hx₀_eq, ← hzx₀_eq]
      _ = z₀ := by ring
      _ = 2 * u₁ * v₁ := hz₀_eq1
      _ = 2 * (a * b) * (c * d) := by rw [hu₁_eq, hv₁_eq]
      _ = 2 * a * b * c * d := by ring
  have ha2d2_pos : 0 < a ^ 2 - d ^ 2 := by
    have : 0 < (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) := by rw [hsum]; positivity
    exact pos_of_mul_pos_left this (by positivity)
  have had_both_odd : a % 2 = 1 ∧ d % 2 = 1 := by
    by_contra hnot
    have had_not_both_even : ¬ (a % 2 = 0 ∧ d % 2 = 0) := by
      rintro ⟨ha2, hd2⟩
      have h2 : 2 ∣ Int.gcd a d :=
        Int.dvd_gcd (Int.dvd_of_emod_eq_zero ha2) (Int.dvd_of_emod_eq_zero hd2)
      rw [had_cop] at h2; revert h2; decide
    have had_one_even : (a * d) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2 <;>
      · rw [Int.mul_emod, ha2, hd2]; omega
    have hbc_odd : b % 2 = 1 ∧ c % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2
      · have hd2 : d % 2 = 1 := by omega
        have hu₁_even : u₁ % 2 = 0 := by rw [hu₁_eq, Int.mul_emod, ha2, zero_mul, Int.zero_emod]
        have hv₁_odd : v₁ % 2 = 1 := by omega
        have hu₂_even : u₂ % 2 = 0 := by rw [hu₂_eq, Int.mul_emod, ha2, zero_mul, Int.zero_emod]
        have hv₂_odd : v₂ % 2 = 1 := by omega
        exact ⟨(odd_and_odd_of_mul_odd (hv₂_eq ▸ hv₂_odd)).1,
               (odd_and_odd_of_mul_odd (hv₁_eq ▸ hv₁_odd)).1⟩
      · have hd2 : d % 2 = 0 := by omega
        have hv₁_even : v₁ % 2 = 0 := by rw [hv₁_eq, Int.mul_emod, hd2, mul_zero, Int.zero_emod]
        have hu₁_odd : u₁ % 2 = 1 := by omega
        have hv₂_even : v₂ % 2 = 0 := by rw [hv₂_eq, Int.mul_emod, hd2, mul_zero, Int.zero_emod]
        have hu₂_odd : u₂ % 2 = 1 := by omega
        exact ⟨(odd_and_odd_of_mul_odd (hu₁_eq ▸ hu₁_odd)).2,
               (odd_and_odd_of_mul_odd (hu₂_eq ▸ hu₂_odd)).2⟩
    have hb4 := sq_emod_four_of_odd hbc_odd.1
    have hc4 := sq_emod_four_of_odd hbc_odd.2
    have had_odd : (a ^ 2 - d ^ 2) % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one a with ha2 | ha2 <;>
      rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2
      · omega
      · have hd4' := sq_emod_four_of_odd hd2
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero ha2
        have hk2 : (2 * k) ^ 2 % 2 = 0 := by
          have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          rw [this, Int.mul_emod_right]
        omega
      · have ha4' := sq_emod_four_of_odd ha2
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hd2
        have hk2 : (2 * k) ^ 2 % 2 = 0 := by
          have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          rw [this, Int.mul_emod_right]
        omega
      · omega
    have hlhs4 : ((a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2)) % 4 = 2 := by
      have h1 : (a ^ 2 - d ^ 2) % 4 = 1 ∨ (a ^ 2 - d ^ 2) % 4 = 3 := by omega
      have h2 : (b ^ 2 + c ^ 2) % 4 = 2 := by omega
      rcases h1 with h1 | h1 <;>
      · rw [Int.mul_emod, h1, h2]; decide
    have hrhs4 : (2 * a * b * c * d) % 4 = 0 := by
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero had_one_even
      have : 2 * a * b * c * d = 4 * (k * b * c) := by
        calc 2 * a * b * c * d = 2 * (a * d) * b * c := by ring
          _ = 2 * (2 * k) * b * c := by rw [hk]
          _ = 4 * (k * b * c) := by ring
      rw [this, Int.mul_emod_right]
    rw [hsum] at hlhs4
    omega
  rcases had_both_odd with ⟨ha_odd, hd_odd⟩
  obtain ⟨u, hu_eq⟩ : (2 : ℤ) ∣ a + d := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨v, hv_eq⟩ : (2 : ℤ) ∣ a - d := Int.dvd_of_emod_eq_zero (by omega)
  have ha_uv : a = u + v := by linarith
  have hd_uv : d = u - v := by linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by
    have h4uv : 0 < (4 * u) * v := by
      have : (4 * u) * v = a ^ 2 - d ^ 2 := by rw [ha_uv, hd_uv]; ring
      rw [this]; exact ha2d2_pos
    exact pos_of_mul_pos_right h4uv (by positivity)
  have huv_cop : Int.gcd u v = 1 := by
    obtain ⟨x1, y1, hxy1⟩ : IsCoprime a d := Int.isCoprime_iff_gcd_eq_one.mpr had_cop
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ⟨x1 + y1, x1 - y1, by linear_combination hxy1 - x1 * ha_uv - y1 * hd_uv⟩
  have hmul_uv : (2 * u * v) * (b ^ 2 + c ^ 2) = (u ^ 2 - v ^ 2) * (b * c) := by
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    calc 2 * ((2 * u * v) * (b ^ 2 + c ^ 2))
        = (a ^ 2 - d ^ 2) * (b ^ 2 + c ^ 2) := by rw [ha_uv, hd_uv]; ring
      _ = 2 * a * b * c * d := hsum
      _ = 2 * ((u ^ 2 - v ^ 2) * (b * c)) := by rw [ha_uv, hd_uv]; ring
  have hcop_uv_left : IsCoprime (2 * u * v) (u ^ 2 - v ^ 2) := by
    have huv_isCop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv_cop
    have h2_odd : (u ^ 2 - v ^ 2) % 2 = 1 := by
      have : u ^ 2 - v ^ 2 = a * d := by rw [ha_uv, hd_uv]; ring
      rw [this, Int.mul_emod, ha_odd, hd_odd]; decide
    have h2_cop : IsCoprime (2 : ℤ) (u ^ 2 - v ^ 2) :=
      IsCoprime.symm ⟨1, -((u ^ 2 - v ^ 2) / 2), by omega⟩
    have hu_cop : IsCoprime u (u ^ 2 - v ^ 2) := by
      obtain ⟨x1, y1, hxy1⟩ := huv_isCop.pow (m := 2) (n := 2)
      exact ⟨x1 * u + y1 * u, -y1, by linear_combination hxy1⟩
    have hv_cop : IsCoprime v (u ^ 2 - v ^ 2) := by
      obtain ⟨x1, y1, hxy1⟩ := huv_isCop.pow (m := 2) (n := 2)
      exact ⟨(x1 + y1) * v, x1, by linear_combination hxy1⟩
    exact (h2_cop.mul_left hu_cop).mul_left hv_cop
  have hcop_bc_right : IsCoprime (b * c) (b ^ 2 + c ^ 2) := by
    have hbc_isCop : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc_cop
    have hb_cop : IsCoprime b (b ^ 2 + c ^ 2) := by
      obtain ⟨x1, y1, hxy1⟩ := hbc_isCop.pow (m := 2) (n := 2)
      exact ⟨x1 * b - y1 * b, y1, by linear_combination hxy1⟩
    have hc_cop : IsCoprime c (b ^ 2 + c ^ 2) := by
      obtain ⟨x1, y1, hxy1⟩ := hbc_isCop.pow (m := 2) (n := 2)
      exact ⟨y1 * c - x1 * c, x1, by linear_combination hxy1⟩
    exact hb_cop.mul_left hc_cop
  obtain ⟨h2uv_eq, hu2v2_eq⟩ :=
    eq_and_eq_of_mul_eq_mul_of_isCoprime (by positivity) (by positivity)
      hcop_uv_left hcop_bc_right hmul_uv
  exact not_exists_sq_sub_sq_eq_sq_add_sq ⟨u.natAbs, v, b, c,
    Int.natAbs_pos.mpr hu_pos.ne', hv_pos, hb_pos, hc_pos,
    by rwa [Int.natAbs_of_nonneg hu_pos.le], hbc_cop,
    by rw [Int.natAbs_of_nonneg hu_pos.le]; exact hu2v2_eq,
    by rw [Int.natAbs_of_nonneg hu_pos.le]; exact h2uv_eq⟩

/-- **Lemma 1** (`square_problem_02.tex:71–74`): on the edge of a square with integer
side-width ($x = 0$, $x = z$, $y = 0$, or $y = z$), no point has four integer distances to the
vertices. -/
theorem lemma1_not_on_edge {x y z : ℤ}
    (hedge : x = 0 ∨ x = z ∨ y = 0 ∨ y = z) : ¬ IsRationalDistanceSquare x y z := by
  have h_y0 : ∀ {a c : ℤ}, ¬ IsRationalDistanceSquare a 0 c := by
    intro a c hsq
    obtain ⟨g, x₀, y₀, z₀, hg_pos, _, hy_eq, _, hprim⟩ := hsq.exists_primitive
    have hy₀ : y₀ = 0 := mul_left_cancel₀ hg_pos.ne' (by linarith)
    have hsq₀ := hprim.isRationalDistanceSquare
    rw [hy₀] at hsq₀
    have hz₀_pos : 0 < z₀ := hsq₀.pos_z
    rcases eq_or_lt_of_le hsq₀.nonneg_x with rfl | hx₀_pos
    · exact (not_on_diagonal hsq₀).1 rfl
    · rcases eq_or_lt_of_le hsq₀.le_z_x with rfl | hx₀_lt
      · exact (not_on_diagonal hsq₀).2 (by ring)
      · have hgcd : Int.gcd x₀ z₀ = 1 := by
          have h1 := hprim.gcd_eq_one
          rw [hy₀, Int.gcd_zero_right, Int.natAbs_of_nonneg hx₀_pos.le] at h1
          exact h1
        obtain ⟨r1, hr1⟩ := hsq₀.isSquare_topLeft
        obtain ⟨r2, hr2⟩ := hsq₀.isSquare_topRight
        let b₀ := |r1|
        let c₀ := |r2|
        have hb₀_sq : x₀ * x₀ + z₀ * z₀ = b₀ * b₀ := by
          calc x₀ * x₀ + z₀ * z₀ = x₀ ^ 2 + (z₀ - 0) ^ 2 := by ring
            _ = r1 * r1 := hr1
            _ = b₀ * b₀ := (abs_mul_abs_self r1).symm
        have hc₀_sq : (z₀ - x₀) * (z₀ - x₀) + z₀ * z₀ = c₀ * c₀ := by
          calc (z₀ - x₀) * (z₀ - x₀) + z₀ * z₀ = (z₀ - x₀) ^ 2 + (z₀ - 0) ^ 2 := by ring
            _ = r2 * r2 := hr2
            _ = c₀ * c₀ := (abs_mul_abs_self r2).symm
        have hb₀_pos : 0 < b₀ := by
          have : 0 < x₀ ^ 2 + (z₀ - 0) ^ 2 := by positivity
          have hr1_ne : r1 ≠ 0 := by rintro rfl; linarith
          exact abs_pos.mpr hr1_ne
        have hc₀_pos : 0 < c₀ := by
          have hzx : 0 < z₀ - x₀ := by linarith
          have : 0 < (z₀ - x₀) ^ 2 + (z₀ - 0) ^ 2 := by positivity
          have hr2_ne : r2 ≠ 0 := by rintro rfl; linarith
          exact abs_pos.mpr hr2_ne
        have hgcd2 : Int.gcd (z₀ - x₀) z₀ = 1 := by
          obtain ⟨u, v, huv⟩ : IsCoprime x₀ z₀ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
          exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-u, v + u, by linear_combination huv⟩
        exact not_exists_edge_triangles
          ⟨hb₀_sq, hx₀_pos, hz₀_pos, hb₀_pos, hgcd⟩
          ⟨hc₀_sq, by linarith, hz₀_pos, hc₀_pos, hgcd2⟩
  rcases hedge with rfl | rfl | rfl | rfl
  · intro hsq; exact h_y0 hsq.swap_xy
  · intro hsq; exact h_y0 (by simpa using hsq.reflect_x.swap_xy)
  · exact h_y0
  · intro hsq; exact h_y0 (by simpa using hsq.reflect_y)

/-- **Lemma 1 (conjecture slice form)**:
`PaperLib.Diophantine.RationalDistanceSquareSideRatioConjecture 1`
holds unconditionally under standard Lean axioms. -/
theorem rationalDistanceSquareSideRatioConjecture_one :
    RationalDistanceSquareSideRatioConjecture 1 := by
  rw [rationalDistanceSquareSideRatioConjecture_iff]
  intro x y z hratio hsq
  apply lemma1_not_on_edge (x := x) (y := y) (z := z) _ hsq
  rcases hratio with h | h | h | h <;> omega

/-- Every rational-distance square configuration $(x, y, z)$ lies strictly inside the square:
$0 < x < z$ and $0 < y < z$ (`square_problem_02.tex:84`). -/
theorem pos_margins_of_isRationalDistanceSquare {x y z : ℤ}
    (h : IsRationalDistanceSquare x y z) :
    0 < x ∧ x < z ∧ 0 < y ∧ y < z := by
  have hx0 : x ≠ 0 := fun h0 ↦ lemma1_not_on_edge (Or.inl h0) h
  have hxz : x ≠ z := fun hz ↦ lemma1_not_on_edge (Or.inr (Or.inl hz)) h
  have hy0 : y ≠ 0 := fun h0 ↦ lemma1_not_on_edge (Or.inr (Or.inr (Or.inl h0))) h
  have hyz : y ≠ z := fun hz ↦ lemma1_not_on_edge (Or.inr (Or.inr (Or.inr hz))) h
  have := h.nonneg_x
  have := h.le_z_x
  have := h.nonneg_y
  have := h.le_z_y
  omega

end Papers.arxiv_2111_02888

end
