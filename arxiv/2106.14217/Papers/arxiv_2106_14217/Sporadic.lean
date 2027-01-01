module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Eleven
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyTwo.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.HigmanSims.Basic

import Papers.arxiv_2106_14217.Minimal

/-!
# Sporadic Simple Groups (`arXiv:2106.14217` §5.4)

This file formalizes concrete sporadic non-cograph witnesses under standard Lean axioms on
`TauCeti`'s verified permutation models:

* `obs_5_8` (**Observation 5.8**): the Mathieu group `M₁₁` (`TauCeti.Sporadic.M11`) is not a
  power-cograph group, proved via an explicit `4`-`6` witness (`g ^ 2 = h ^ 3`).
* `not_isPCG_M22` (part of **Theorem 5.9**): the Mathieu group `M₂₂` (`TauCeti.Sporadic.M22`) is
  not a power-cograph group, proved via an explicit `4`-`6` witness.
* `not_isPCG_HS` (part of **Theorem 5.9**): the Higman–Sims group `HS` (`TauCeti.Sporadic.HS`) is
  not a power-cograph group, witnessed by an element of order `20` (which generates a cyclic
  subgroup of non-prime-power, non-semiprime order, or equivalently gives a `4`-`10` witness).
-/

public section

open Subgroup

namespace Papers.arxiv_2106_14217

private lemma ord_eq_four_of_pow {G : Type*} [Group G] {x : G}
    (hx4 : x ^ 4 = 1) (hx2 : x ^ 2 ≠ 1) : orderOf x = 4 := by
  have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd hdvd (by decide)
  · rfl

private lemma ord_eq_six_of_pow {G : Type*} [Group G] {x : G}
    (hx6 : x ^ 6 = 1) (hx2 : x ^ 2 ≠ 1) (hx3 : x ^ 3 ≠ 1) : orderOf x = 6 := by
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hne3 : orderOf x ≠ 3 := fun h3 ↦ hx3 (by rw [← h3, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

private lemma ord_eq_ten_of_pow {G : Type*} [Group G] {x : G}
    (hx10 : x ^ 10 = 1) (hx2 : x ^ 2 ≠ 1) (hx5 : x ^ 5 ≠ 1) : orderOf x = 10 := by
  have hdvd : orderOf x ∣ 2 * 5 := orderOf_dvd_of_pow_eq_one hx10
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd₂ with rfl | rfl
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [orderOf_eq_one_iff.mp hd_eq.symm, one_pow]) hx2
  · simp only [one_mul] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hx5
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hx2
  · exact hd_eq.symm

/-- **Observation 5.8 (`M₁₁`)**: the Mathieu group `M₁₁` (`TauCeti.Sporadic.M11`) is not a
power-cograph group. -/
theorem obs_5_8 : ¬ IsPCG TauCeti.Sporadic.M11 := by
  let a : TauCeti.Sporadic.M11 := ⟨TauCeti.Sporadic.M11.a, TauCeti.Sporadic.M11.a_mem⟩
  let b : TauCeti.Sporadic.M11 := ⟨TauCeti.Sporadic.M11.b, TauCeti.Sporadic.M11.b_mem⟩
  let g : TauCeti.Sporadic.M11 := a * b * a * b⁻¹ * a * b⁻¹ * a * b
  let h : TauCeti.Sporadic.M11 := a * b * a * b * a
  have hg4 : g ^ 4 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
      TauCeti.Sporadic.M11.b⁻¹ * TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b⁻¹ *
      TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b) ^ 4 = 1
    rw [TauCeti.Sporadic.M11.a_def, TauCeti.Sporadic.M11.b_def]
    decide +kernel)
  have hg2 : g ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
      TauCeti.Sporadic.M11.b⁻¹ * TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b⁻¹ *
      TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M11.a_def, TauCeti.Sporadic.M11.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh6 : h ^ 6 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
      TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a) ^ 6 = 1
    rw [TauCeti.Sporadic.M11.a_def, TauCeti.Sporadic.M11.b_def]
    decide +kernel)
  have hh2 : h ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
      TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M11.a_def, TauCeti.Sporadic.M11.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh3 : h ^ 3 = g ^ 2 := Subtype.ext (by
    change (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
      TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a) ^ 3 =
      (TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b * TauCeti.Sporadic.M11.a *
        TauCeti.Sporadic.M11.b⁻¹ * TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b⁻¹ *
        TauCeti.Sporadic.M11.a * TauCeti.Sporadic.M11.b) ^ 2
    rw [TauCeti.Sporadic.M11.a_def, TauCeti.Sporadic.M11.b_def]
    decide +kernel)
  exact not_isPCG_of_four_six_eq (ord_eq_four_of_pow hg4 hg2)
    (ord_eq_six_of_pow hh6 hh2 (hh3 ▸ hg2)) hh3.symm

/-- **Section 5.4 (`M₂₂`, part of Theorem 5.9)**: the Mathieu group `M₂₂` (`TauCeti.Sporadic.M22`)
is not a power-cograph group. -/
theorem not_isPCG_M22 : ¬ IsPCG TauCeti.Sporadic.M22 := by
  let a : TauCeti.Sporadic.M22 := ⟨TauCeti.Sporadic.M22.a, TauCeti.Sporadic.M22.a_mem⟩
  let b : TauCeti.Sporadic.M22 := ⟨TauCeti.Sporadic.M22.b, TauCeti.Sporadic.M22.b_mem⟩
  let g : TauCeti.Sporadic.M22 := b * b * a * b * a * b * a * b * a * b
  let h : TauCeti.Sporadic.M22 :=
    a * b * a * b⁻¹ * a * b * a * b * a * b⁻¹ * a * b * a * b⁻¹
  have hg4 : g ^ 4 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b) ^ 4 = 1
    rw [TauCeti.Sporadic.M22.a_def, TauCeti.Sporadic.M22.b_def]
    decide +kernel)
  have hg2 : g ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M22.a_def, TauCeti.Sporadic.M22.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh6 : h ^ 6 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b⁻¹) ^ 6 = 1
    rw [TauCeti.Sporadic.M22.a_def, TauCeti.Sporadic.M22.b_def]
    decide +kernel)
  have hh2 : h ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b⁻¹) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M22.a_def, TauCeti.Sporadic.M22.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh3 : h ^ 3 = g ^ 2 := Subtype.ext (by
    change (TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
      TauCeti.Sporadic.M22.b⁻¹ * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
      TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b⁻¹) ^ 3 =
      (TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
        TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b *
        TauCeti.Sporadic.M22.a * TauCeti.Sporadic.M22.b * TauCeti.Sporadic.M22.a *
        TauCeti.Sporadic.M22.b) ^ 2
    rw [TauCeti.Sporadic.M22.a_def, TauCeti.Sporadic.M22.b_def]
    decide +kernel)
  exact not_isPCG_of_four_six_eq (ord_eq_four_of_pow hg4 hg2)
    (ord_eq_six_of_pow hh6 hh2 (hh3 ▸ hg2)) hh3.symm

/-- **Section 5.4 (`HS`, part of Theorem 5.9)**: the Higman–Sims group `HS` (`TauCeti.Sporadic.HS`)
is not a power-cograph group. -/
theorem not_isPCG_HS : ¬ IsPCG TauCeti.Sporadic.HS := by
  let a : TauCeti.Sporadic.HS := ⟨TauCeti.Sporadic.HS.a, TauCeti.Sporadic.HS.a_mem⟩
  let b : TauCeti.Sporadic.HS := ⟨TauCeti.Sporadic.HS.b, TauCeti.Sporadic.HS.b_mem⟩
  let x : TauCeti.Sporadic.HS := a * b * a * b * a * b * a * b⁻¹
  let g : TauCeti.Sporadic.HS := x ^ 5
  let h : TauCeti.Sporadic.HS := x ^ 2
  have hx20 : x ^ 20 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a *
      TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b *
      TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b⁻¹) ^ 20 = 1
    decide +kernel)
  have hx10 : x ^ 10 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a *
      TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b *
      TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b⁻¹) ^ 10 = 1 at hv
    exact absurd hv (by decide +kernel)
  have hx4 : x ^ 4 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a *
      TauCeti.Sporadic.HS.b * TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b *
      TauCeti.Sporadic.HS.a * TauCeti.Sporadic.HS.b⁻¹) ^ 4 = 1 at hv
    exact absurd hv (by decide +kernel)
  have hg4 : g ^ 4 = 1 := by dsimp only [g]; rw [← pow_mul]; exact hx20
  have hg2 : g ^ 2 ≠ 1 := by dsimp only [g]; rw [← pow_mul]; exact hx10
  have hh10 : h ^ 10 = 1 := by dsimp only [h]; rw [← pow_mul]; exact hx20
  have hh2 : h ^ 2 ≠ 1 := by dsimp only [h]; rw [← pow_mul]; exact hx4
  have hh5 : h ^ 5 = g ^ 2 := by dsimp only [g, h]; rw [← pow_mul, ← pow_mul]
  have hord_g : orderOf g = 2 * 2 := ord_eq_four_of_pow hg4 hg2
  have hord_h : orderOf h = 2 * 5 := ord_eq_ten_of_pow hh10 hh2 (by rw [hh5]; exact hg2)
  exact thm_3_1.mpr ⟨g, h, 2, 5, 2, Nat.prime_two, by decide, Nat.prime_two, by decide,
    hord_g, hord_h, hh5.symm, fun h ↦ absurd h (by decide)⟩

end Papers.arxiv_2106_14217
