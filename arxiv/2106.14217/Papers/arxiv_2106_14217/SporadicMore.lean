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
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.Twelve.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyThree.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.PermutationModel
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Janko.Two.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.McLaughlin.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Three.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Fischer.TwentyTwo.Basic

import Papers.arxiv_2106_14217.Minimal

/-!
# Additional Sporadic Simple Groups (`arXiv:2106.14217` §5.4, Theorem 5.9)

Concrete non-cograph proofs under standard Lean axioms on `TauCeti`'s permutation models for:

* `not_isPCG_M12` (`M₁₂`, `4`-`6` witness)
* `not_isPCG_M23` (`M₂₃`, `4`-`6` witness)
* `not_isPCG_M24` (`M₂₄`, element of order `12`)
* `not_isPCG_J2` (`J₂`, element of order `12`)
* `not_isPCG_McL` (`McL`, element of order `12`)
* `not_isPCG_Co3` (`Co₃`, element of order `24`, square has order `12`)
* `not_isPCG_Fi22` (`Fi₂₂`, element of order `20`)
-/

public section

namespace Papers.arxiv_2106_14217

private lemma ord_eq_four_of_pow' {G : Type*} [Group G] {x : G}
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

private lemma ord_eq_six_of_pow' {G : Type*} [Group G] {x : G}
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

private lemma ord_eq_ten_of_pow' {G : Type*} [Group G] {x : G}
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

private lemma not_isPCG_of_pow_twelve {G : Type*} [Group G] [Finite G] {x : G}
    (hx12 : x ^ 12 = 1) (hx4 : x ^ 4 ≠ 1) (hx6 : x ^ 6 ≠ 1) : ¬ IsPCG G := by
  have hg4 : (x ^ 3) ^ 4 = 1 := by rw [← pow_mul]; exact hx12
  have hg2 : (x ^ 3) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hx6
  have hh6 : (x ^ 2) ^ 6 = 1 := by rw [← pow_mul]; exact hx12
  have hh2 : (x ^ 2) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hx4
  have hh3 : (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
  exact not_isPCG_of_four_six_eq (ord_eq_four_of_pow' hg4 hg2)
    (ord_eq_six_of_pow' hh6 hh2 (hh3 ▸ hg2)) hh3.symm

private lemma not_isPCG_of_pow_twenty {G : Type*} [Group G] [Finite G] {x : G}
    (hx20 : x ^ 20 = 1) (hx4 : x ^ 4 ≠ 1) (hx10 : x ^ 10 ≠ 1) : ¬ IsPCG G := by
  have hg4 : (x ^ 5) ^ 4 = 1 := by rw [← pow_mul]; exact hx20
  have hg2 : (x ^ 5) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hx10
  have hh10 : (x ^ 2) ^ 10 = 1 := by rw [← pow_mul]; exact hx20
  have hh2 : (x ^ 2) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hx4
  have hh5 : (x ^ 2) ^ 5 = (x ^ 5) ^ 2 := by rw [← pow_mul, ← pow_mul]
  exact thm_3_1.mpr ⟨x ^ 5, x ^ 2, 2, 5, 2, Nat.prime_two, by decide, Nat.prime_two, by decide,
    ord_eq_four_of_pow' hg4 hg2, ord_eq_ten_of_pow' hh10 hh2 (hh5 ▸ hg2), hh5.symm,
    fun h ↦ absurd h (by decide)⟩

/-- **Section 5.4 (`M₁₂`, part of Theorem 5.9)**: `M₁₂` is not a power-cograph group. -/
theorem not_isPCG_M12 : ¬ IsPCG TauCeti.Sporadic.M12 := by
  let a : TauCeti.Sporadic.M12 := ⟨TauCeti.Sporadic.M12.a, TauCeti.Sporadic.M12.a_mem⟩
  let b : TauCeti.Sporadic.M12 := ⟨TauCeti.Sporadic.M12.b, TauCeti.Sporadic.M12.b_mem⟩
  let g : TauCeti.Sporadic.M12 :=
    a * b * a * b⁻¹ * a * b * a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹
  let h : TauCeti.Sporadic.M12 :=
    a * b⁻¹ * a * b * a * b * a * b⁻¹ * a * b * a * b⁻¹ * a * b⁻¹ * a * b
  have hg4 : g ^ 4 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹) ^ 4 = 1
    rw [TauCeti.Sporadic.M12.a_def, TauCeti.Sporadic.M12.b_def]
    decide +kernel)
  have hg2 : g ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b⁻¹) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M12.a_def, TauCeti.Sporadic.M12.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh6 : h ^ 6 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b) ^ 6 = 1
    rw [TauCeti.Sporadic.M12.a_def, TauCeti.Sporadic.M12.b_def]
    decide +kernel)
  have hh2 : h ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M12.a_def, TauCeti.Sporadic.M12.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh3 : h ^ 3 = g ^ 2 := Subtype.ext (by
    change (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
      TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a *
      TauCeti.Sporadic.M12.b) ^ 3 =
      (TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
        TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b *
        TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
        TauCeti.Sporadic.M12.b⁻¹ * TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b⁻¹ *
        TauCeti.Sporadic.M12.a * TauCeti.Sporadic.M12.b * TauCeti.Sporadic.M12.a *
        TauCeti.Sporadic.M12.b⁻¹) ^ 2
    rw [TauCeti.Sporadic.M12.a_def, TauCeti.Sporadic.M12.b_def]
    decide +kernel)
  exact not_isPCG_of_four_six_eq (ord_eq_four_of_pow' hg4 hg2)
    (ord_eq_six_of_pow' hh6 hh2 (hh3 ▸ hg2)) hh3.symm

/-- **Section 5.4 (`M₂₃`, part of Theorem 5.9)**: `M₂₃` is not a power-cograph group. -/
theorem not_isPCG_M23 : ¬ IsPCG TauCeti.Sporadic.M23 := by
  let a : TauCeti.Sporadic.M23 := ⟨TauCeti.Sporadic.M23.a, TauCeti.Sporadic.M23.a_mem⟩
  let b : TauCeti.Sporadic.M23 := ⟨TauCeti.Sporadic.M23.b, TauCeti.Sporadic.M23.b_mem⟩
  let g : TauCeti.Sporadic.M23 :=
    a * b * b * a * b * a * b⁻¹ * a * b * b * a * b * b
  let h : TauCeti.Sporadic.M23 :=
    b * a * b * a * b * b * a * b⁻¹ * a * b
  have hg4 : g ^ 4 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a *
      TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.b) ^ 4 = 1
    rw [TauCeti.Sporadic.M23.a_def, TauCeti.Sporadic.M23.b_def]
    decide +kernel)
  have hg2 : g ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a *
      TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.b) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M23.a_def, TauCeti.Sporadic.M23.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh6 : h ^ 6 = 1 := Subtype.ext (by
    change (TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a *
      TauCeti.Sporadic.M23.b) ^ 6 = 1
    rw [TauCeti.Sporadic.M23.a_def, TauCeti.Sporadic.M23.b_def]
    decide +kernel)
  have hh2 : h ^ 2 ≠ 1 := fun h1 ↦ by
    have hv := congrArg Subtype.val h1
    change (TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a *
      TauCeti.Sporadic.M23.b) ^ 2 = 1 at hv
    rw [TauCeti.Sporadic.M23.a_def, TauCeti.Sporadic.M23.b_def] at hv
    exact absurd hv (by decide +kernel)
  have hh3 : h ^ 3 = g ^ 2 := Subtype.ext (by
    change (TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
      TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a *
      TauCeti.Sporadic.M23.b) ^ 3 =
      (TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.b *
        TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a *
        TauCeti.Sporadic.M23.b⁻¹ * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
        TauCeti.Sporadic.M23.b * TauCeti.Sporadic.M23.a * TauCeti.Sporadic.M23.b *
        TauCeti.Sporadic.M23.b) ^ 2
    rw [TauCeti.Sporadic.M23.a_def, TauCeti.Sporadic.M23.b_def]
    decide +kernel)
  exact not_isPCG_of_four_six_eq (ord_eq_four_of_pow' hg4 hg2)
    (ord_eq_six_of_pow' hh6 hh2 (hh3 ▸ hg2)) hh3.symm

/-- **Section 5.4 (`M₂₄`, part of Theorem 5.9)**: `M₂₄` is not a power-cograph group. -/
theorem not_isPCG_M24 : ¬ IsPCG TauCeti.Sporadic.M24 := by
  let a : TauCeti.Sporadic.M24 := ⟨TauCeti.Sporadic.M24.a, TauCeti.Sporadic.M24.a_mem⟩
  let b : TauCeti.Sporadic.M24 := ⟨TauCeti.Sporadic.M24.b, TauCeti.Sporadic.M24.b_mem⟩
  let x : TauCeti.Sporadic.M24 := a * b * a * b⁻¹
  exact not_isPCG_of_pow_twelve (x := x)
    (Subtype.ext (by
      change (TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b *
        TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b⁻¹) ^ 12 = 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b *
        TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b⁻¹) ^ 4 ≠ 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b *
        TauCeti.Sporadic.M24.a * TauCeti.Sporadic.M24.b⁻¹) ^ 6 ≠ 1
      decide +kernel))

/-- **Section 5.4 (`J₂`, part of Theorem 5.9)**: `J₂` is not a power-cograph group. -/
theorem not_isPCG_J2 : ¬ IsPCG TauCeti.Sporadic.J2 := by
  let a : TauCeti.Sporadic.J2 := ⟨TauCeti.Sporadic.J2.a, TauCeti.Sporadic.J2.a_mem⟩
  let b : TauCeti.Sporadic.J2 := ⟨TauCeti.Sporadic.J2.b, TauCeti.Sporadic.J2.b_mem⟩
  let x : TauCeti.Sporadic.J2 := a * b * a * b⁻¹
  exact not_isPCG_of_pow_twelve (x := x)
    (Subtype.ext (by
      change (TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b *
        TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b⁻¹) ^ 12 = 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b *
        TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b⁻¹) ^ 4 ≠ 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b *
        TauCeti.Sporadic.J2.a * TauCeti.Sporadic.J2.b⁻¹) ^ 6 ≠ 1
      decide +kernel))

/-- **Section 5.4 (`McL`, part of Theorem 5.9)**: `McL` is not a power-cograph group. -/
theorem not_isPCG_McL : ¬ IsPCG TauCeti.Sporadic.McL := by
  let a : TauCeti.Sporadic.McL := ⟨TauCeti.Sporadic.McL.a, TauCeti.Sporadic.McL.a_mem⟩
  let b : TauCeti.Sporadic.McL := ⟨TauCeti.Sporadic.McL.b, TauCeti.Sporadic.McL.b_mem⟩
  let x : TauCeti.Sporadic.McL := a * b * b
  exact not_isPCG_of_pow_twelve (x := x)
    (Subtype.ext (by
      change (TauCeti.Sporadic.McL.a * TauCeti.Sporadic.McL.b * TauCeti.Sporadic.McL.b) ^ 12 = 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.McL.a * TauCeti.Sporadic.McL.b * TauCeti.Sporadic.McL.b) ^ 4 ≠ 1
      decide +kernel))
    (fun h1 ↦ absurd (congrArg Subtype.val h1) (by
      change (TauCeti.Sporadic.McL.a * TauCeti.Sporadic.McL.b * TauCeti.Sporadic.McL.b) ^ 6 ≠ 1
      decide +kernel))

private lemma co3_pow24 :
    (TauCeti.Sporadic.Co3.a * TauCeti.Sporadic.Co3.b * TauCeti.Sporadic.Co3.b) ^ 24 = 1 := by
  decide +kernel

private lemma co3_pow8_ne :
    ((TauCeti.Sporadic.Co3.a * TauCeti.Sporadic.Co3.b * TauCeti.Sporadic.Co3.b) ^ 8) 0 ≠ 0 := by
  decide +kernel

private lemma co3_pow12_ne :
    ((TauCeti.Sporadic.Co3.a * TauCeti.Sporadic.Co3.b * TauCeti.Sporadic.Co3.b) ^ 12) 0 ≠ 0 := by
  decide +kernel

/-- **Section 5.4 (`Co₃`, part of Theorem 5.9)**: `Co₃` is not a power-cograph group. -/
theorem not_isPCG_Co3 : ¬ IsPCG TauCeti.Sporadic.Co3 := by
  let a : TauCeti.Sporadic.Co3 := ⟨TauCeti.Sporadic.Co3.a, TauCeti.Sporadic.Co3.a_mem⟩
  let b : TauCeti.Sporadic.Co3 := ⟨TauCeti.Sporadic.Co3.b, TauCeti.Sporadic.Co3.b_mem⟩
  let g : TauCeti.Sporadic.Co3 := a * b * b
  have h12 : (g ^ 2) ^ 12 = 1 := by
    rw [← pow_mul]
    exact Subtype.ext co3_pow24
  have h4 : (g ^ 2) ^ 4 ≠ 1 := fun h1 ↦ by
    rw [← pow_mul] at h1
    exact co3_pow8_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  have h6 : (g ^ 2) ^ 6 ≠ 1 := fun h1 ↦ by
    rw [← pow_mul] at h1
    exact co3_pow12_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  exact not_isPCG_of_pow_twelve h12 h4 h6

/-- **Section 5.4 (`Fi₂₂`, part of Theorem 5.9)**: `Fi₂₂` is not a power-cograph group. -/
theorem not_isPCG_Fi22 : ¬ IsPCG TauCeti.Sporadic.Fi22 := by
  let a : TauCeti.Sporadic.Fi22 := ⟨TauCeti.Sporadic.Fi22.a, TauCeti.Sporadic.Fi22.a_mem⟩
  let b : TauCeti.Sporadic.Fi22 := ⟨TauCeti.Sporadic.Fi22.b, TauCeti.Sporadic.Fi22.b_mem⟩
  let x : TauCeti.Sporadic.Fi22 := a * b⁻¹
  exact not_isPCG_of_pow_twenty (x := x)
    (Subtype.ext (by
      change (TauCeti.Sporadic.Fi22.a * TauCeti.Sporadic.Fi22.b⁻¹) ^ 20 = 1
      decide +kernel))
    (fun h1 ↦ by
      have hv := DFunLike.congr_fun (congrArg Subtype.val h1) 0
      change ((TauCeti.Sporadic.Fi22.a * TauCeti.Sporadic.Fi22.b⁻¹) ^ 4) 0 = 0 at hv
      exact absurd hv (by decide +kernel))
    (fun h1 ↦ by
      have hv := DFunLike.congr_fun (congrArg Subtype.val h1) 0
      change ((TauCeti.Sporadic.Fi22.a * TauCeti.Sporadic.Fi22.b⁻¹) ^ 10) 0 = 0 at hv
      exact absurd hv (by decide +kernel))

end Papers.arxiv_2106_14217
