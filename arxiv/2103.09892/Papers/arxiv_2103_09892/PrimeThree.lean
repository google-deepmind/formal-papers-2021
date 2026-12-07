module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen P. Humphries, Nathan L. Nicholson,
   "Difference sets disjoint from a subgroup II: groups of order $4p^2$", arXiv:2103.09892,
   https://arxiv.org/abs/2103.09892, DOI: https://doi.org/10.1007/s00373-021-02355-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MenonDifferenceSet.Drad

import Papers.arxiv_2103_09892.Defs
import Papers.arxiv_2103_09892.Sec3_CharacterCases
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-!
# Unconditional Elimination for $p = 3$ ($|G| = 36$)

This module supplies the unconditional proof for $p = 3$ ($|G| = 4 \cdot 3^2 = 36$) of Theorem 1.2
(`main.tex:122-124`) of Humphries–Nicholson (`arXiv:2103.09892`) under standard
Lean axioms, covering the case $p = 3$ not covered by Iiams' classification (Theorem 2.1,
`main.tex:147-152`), which requires $p \ge 5$.

## Main declarations

- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_order_36`
- `Papers.arxiv_2103_09892.not_isDradGroup_order_36`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - Theorem 1.2 (`main.tex:122-124`): supplies the unconditional $p = 3$, $|G| = 36$ case of
    Theorem 1.2 (not covered by Theorem 2.1, which requires $p \ge 5$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09892

open PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet PaperLib.GroupTheory

section Helpers

private lemma normal_card_two_le_center {M : Type*} [Group M] {K : Subgroup M}
    (hK_norm : K.Normal) (hK_card : Nat.card K = 2) : K ≤ Subgroup.center M := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  classical
  have hfc : Fintype.card K = 2 := by rw [← Nat.card_eq_fintype_card, hK_card]
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro m
  by_cases hx1 : x = 1
  · simp [hx1]
  · have hconj : m * x * m⁻¹ ∈ K := hK_norm.conj_mem x hx m
    have hconj_ne : m * x * m⁻¹ ≠ 1 := fun h1 ↦ hx1 (by
      calc x = m⁻¹ * (m * x * m⁻¹) * m := by group
      _ = 1 := by rw [h1]; group)
    have hpair_card : ({(1 : K), ⟨x, hx⟩} : Finset K).card = 2 :=
      Finset.card_pair (fun h ↦ hx1 (congrArg Subtype.val h).symm)
    have huniv : ({(1 : K), ⟨x, hx⟩} : Finset K) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hfc, hpair_card])
    have hmem : (⟨m * x * m⁻¹, hconj⟩ : K) ∈ ({(1 : K), ⟨x, hx⟩} : Finset K) := by
      rw [huniv]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact absurd (congrArg Subtype.val h1) hconj_ne
    · exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (Finset.mem_singleton.mp h2))

private lemma zpowers_eq_top_of_card_three {K : Type*} [Group K] (hcard : Nat.card K = 3)
    {u : K} (hu : u ≠ 1) : Subgroup.zpowers u = ⊤ := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : orderOf u ∣ 3 := hcard ▸ orderOf_dvd_natCard u
  have hord : orderOf u = 3 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd).resolve_left
      (fun h1 ↦ hu (orderOf_eq_one_iff.mp h1))
  exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])

private def conjRightAut {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal) (g : G) :
    MulAut N where
  toFun a := ⟨g⁻¹ * a.1 * g, hN.conj_mem' a.1 a.2 g⟩
  invFun a := ⟨g * a.1 * g⁻¹, hN.conj_mem a.1 a.2 g⟩
  left_inv a := Subtype.ext (by change g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1; group)
  right_inv a := Subtype.ext (by change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1; group)
  map_mul' a b := Subtype.ext (by
    change g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g); group)

private lemma conjRightAut_sq {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal)
    (g : G) (a : N) :
    conjRightAut N hN g (conjRightAut N hN g a) = conjRightAut N hN (g ^ 2) a :=
  Subtype.ext (by
    change g⁻¹ * (g⁻¹ * a.1 * g) * g = (g ^ 2)⁻¹ * a.1 * g ^ 2
    rw [sq, mul_inv_rev]; group)

private lemma conjRightAut_involution {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal)
    {g : G} (hg : g ^ 2 = 1) (a : N) :
    conjRightAut N hN g (conjRightAut N hN g a) = a := by
  rw [conjRightAut_sq, hg]
  exact Subtype.ext (by change (1 : G)⁻¹ * a.1 * 1 = a.1; group)

private def eigPlus {P : Type*} [Group P] (α : MulAut P) : Subgroup P where
  carrier := {a : P | α a = a}
  mul_mem' {a b} ha hb := by change α (a * b) = a * b; rw [map_mul]; exact congrArg₂ (· * ·) ha hb
  one_mem' := map_one α
  inv_mem' {a} ha := by change α a⁻¹ = a⁻¹; rw [map_inv]; exact congrArg (·⁻¹) ha

private def eigMinus {P : Type*} [Group P] (hcomm : ∀ a b : P, a * b = b * a)
    (α : MulAut P) : Subgroup P where
  carrier := {a : P | α a = a⁻¹}
  mul_mem' {a b} ha hb := by
    change α (a * b) = (a * b)⁻¹
    rw [map_mul, (show α a = a⁻¹ from ha), (show α b = b⁻¹ from hb), mul_inv_rev, hcomm a⁻¹ b⁻¹]
  one_mem' := by simp
  inv_mem' {a} ha := by change α a⁻¹ = a⁻¹⁻¹; rw [map_inv, (show α a = a⁻¹ from ha)]

private lemma eig_decomp {P : Type*} [Group P] (hcomm : ∀ a b : P, a * b = b * a)
    (hcard : Nat.card P = 9) (α : MulAut P) (hα : ∀ a : P, α (α a) = a) :
    Nat.card (eigPlus α) * Nat.card (eigMinus hcomm α) = 9 ∧
      (Nat.card (eigMinus hcomm α) = 1 ∨ Nat.card (eigMinus hcomm α) = 3 ∨
        Nat.card (eigMinus hcomm α) = 9) ∧
      (∀ a : P, ∃ b ∈ eigPlus α, ∃ c ∈ eigMinus hcomm α, a = b * c) := by
  have : Finite P := Nat.finite_of_card_ne_zero (by omega)
  have hpow9 : ∀ a : P, a ^ 9 = 1 := fun a ↦
    orderOf_dvd_iff_pow_eq_one.mp (hcard ▸ orderOf_dvd_natCard a)
  let φ : eigPlus α × eigMinus hcomm α →* P :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun p q ↦ by
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        rw [mul_assoc, ← mul_assoc q.1.1 p.2.1 q.2.1, hcomm q.1.1 p.2.1, mul_assoc, ← mul_assoc] }
  have hsurj : ∀ a : P, ∃ b ∈ eigPlus α, ∃ c ∈ eigMinus hcomm α, a = b * c := fun a ↦ by
    refine ⟨(a * α a) ^ 5, ?_, (a * (α a)⁻¹) ^ 5, ?_, ?_⟩
    · change α ((a * α a) ^ 5) = (a * α a) ^ 5
      rw [map_pow, map_mul, hα a, hcomm (α a) a]
    · change α ((a * (α a)⁻¹) ^ 5) = ((a * (α a)⁻¹) ^ 5)⁻¹
      rw [map_pow, map_mul, map_inv, hα a, ← inv_pow, mul_inv_rev, inv_inv, hcomm (α a) a⁻¹]
    · have hcomm_ab : Commute (a * α a) (a * (α a)⁻¹) := hcomm _ _
      rw [← hcomm_ab.mul_pow]
      have hsq : (a * α a) * (a * (α a)⁻¹) = a ^ 2 := by
        calc (a * α a) * (a * (α a)⁻¹) = a * (α a * a) * (α a)⁻¹ := by group
        _ = a * (a * α a) * (α a)⁻¹ := by rw [hcomm (α a) a]
        _ = a ^ 2 := by rw [sq]; group
      rw [hsq, ← pow_mul, show 2 * 5 = 9 + 1 by decide, pow_add, pow_one, hpow9 a, one_mul]
  have hinj : Function.Injective φ := by
    intro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ hbc
    have hmul : (b₂⁻¹ * b₁).1 * (c₂⁻¹ * c₁).1 = 1 := by
      calc (b₂.1⁻¹ * b₁.1) * (c₂.1⁻¹ * c₁.1)
        _ = b₂.1⁻¹ * (b₁.1 * c₂.1⁻¹) * c₁.1 := by group
        _ = b₂.1⁻¹ * (c₂.1⁻¹ * b₁.1) * c₁.1 := by rw [hcomm b₁.1 c₂.1⁻¹]
        _ = b₂.1⁻¹ * c₂.1⁻¹ * (b₁.1 * c₁.1) := by group
        _ = b₂.1⁻¹ * c₂.1⁻¹ * (b₂.1 * c₂.1) := by rw [show b₁.1 * c₁.1 = b₂.1 * c₂.1 from hbc]
        _ = b₂.1⁻¹ * (c₂.1⁻¹ * b₂.1) * c₂.1 := by group
        _ = b₂.1⁻¹ * (b₂.1 * c₂.1⁻¹) * c₂.1 := by rw [hcomm c₂.1⁻¹ b₂.1]
        _ = 1 := by group
    set b : eigPlus α := b₂⁻¹ * b₁
    set c : eigMinus hcomm α := c₂⁻¹ * c₁
    have hbc_same : b.1 = c.1 := by
      have hbα : α b.1 = b.1 := b.2
      have hcα : α c.1 = c.1⁻¹ := c.2
      calc b.1 = α b.1 := hbα.symm
      _ = α c.1⁻¹ := by rw [eq_inv_of_mul_eq_one_left hmul]
      _ = (α c.1)⁻¹ := map_inv α c.1
      _ = c.1 := by rw [hcα, inv_inv]
    have hc2 : c.1 ^ 2 = 1 := by
      calc c.1 ^ 2 = c.1 * c.1 := sq c.1
      _ = b.1 * c.1 := by rw [← hbc_same]
      _ = 1 := hmul
    have hc1 : c.1 = 1 := by
      have h9 := hpow9 c.1
      rw [show (9 : ℕ) = 2 * 4 + 1 by decide, pow_add, pow_mul, hc2, one_pow, one_mul,
        pow_one] at h9
      exact h9
    exact Prod.ext (inv_mul_eq_one.mp (Subtype.ext (hbc_same.trans hc1))).symm
      (inv_mul_eq_one.mp (Subtype.ext hc1)).symm
  have hbij : Function.Bijective φ :=
    ⟨hinj, fun a ↦ let ⟨b, hb, c, hc, habc⟩ := hsurj a; ⟨(⟨b, hb⟩, ⟨c, hc⟩), habc.symm⟩⟩
  have hprod : Nat.card (eigPlus α) * Nat.card (eigMinus hcomm α) = 9 := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective φ hbij), hcard]
  obtain ⟨k, hk2, hkn⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (⟨Nat.card (eigPlus α), by linarith⟩ : Nat.card (eigMinus hcomm α) ∣ 3 ^ 2)
  have hcases : Nat.card (eigMinus hcomm α) = 1 ∨ Nat.card (eigMinus hcomm α) = 3 ∨
      Nat.card (eigMinus hcomm α) = 9 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [hkn]
  exact ⟨hprod, hcases, hsurj⟩

private lemma no_eigMinus_card_three {P : Type*} [Group P] (hcomm : ∀ a b : P, a * b = b * a)
    {σ : MulAut P} (hcard : Nat.card (eigMinus hcomm (σ ^ 2)) = 3) : False := by
  let K : Subgroup P := eigMinus hcomm (σ ^ 2)
  have hcardK : Nat.card K = 3 := hcard
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hcardK]; decide) (1 : K)
  have hσ_mem : σ u.1 ∈ K := by
    change (σ ^ 2) (σ u.1) = (σ u.1)⁻¹
    have hu2 : σ (σ u.1) = u.1⁻¹ := u.2
    calc (σ ^ 2) (σ u.1) = σ (σ (σ u.1)) := rfl
    _ = σ (u.1⁻¹) := by rw [hu2]
    _ = (σ u.1)⁻¹ := map_inv σ u.1
  have hu3_K : u ^ 3 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [← hcardK]; exact orderOf_dvd_natCard u)
  have hu3 : u.1 ^ 3 = 1 := congrArg Subtype.val hu3_K
  have hzp : Subgroup.zpowers u = ⊤ := zpowers_eq_top_of_card_three hcardK hu
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (by rw [hzp]; exact Subgroup.mem_top (⟨σ u.1, hσ_mem⟩ : K))
  have hσu_eq : σ u.1 = u.1 ^ m := congrArg Subtype.val hm.symm
  have hpow_m : u.1 ^ m = u.1 ^ (m % 3) := by
    have hdiv : m = 3 * (m / 3) + m % 3 := (Int.mul_ediv_add_emod m 3).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, show u.1 ^ (3 : ℤ) = 1 from by exact_mod_cast hu3,
      one_zpow, one_mul]
  have hinv_u : u.1⁻¹ = u.1 ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hu3])
  have hu_sq_ne : u.1 ^ 2 ≠ 1 := fun h2 ↦ hu (Subtype.ext (by
    have h1 := hu3
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, h2, one_mul, pow_one] at h1
    exact h1))
  have hσ2 : σ (σ u.1) = u.1⁻¹ := u.2
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h0 | h1 | h2
  · have hσu1 : σ u.1 = 1 := by rw [hσu_eq, hpow_m, h0, zpow_zero]
    rw [hσu1, map_one] at hσ2
    exact hu (Subtype.ext (inv_eq_one.mp hσ2.symm))
  · have hσu1 : σ u.1 = u.1 := by rw [hσu_eq, hpow_m, h1, zpow_one]
    rw [hσu1, hσu1] at hσ2
    exact hu_sq_ne (calc u.1 ^ 2 = u.1 * u.1 := sq u.1
      _ = u.1 * u.1⁻¹ := congrArg (u.1 * ·) hσ2
      _ = 1 := mul_inv_cancel u.1)
  · have hσu1 : σ u.1 = u.1⁻¹ := by
      rw [hσu_eq, hpow_m, h2, show u.1 ^ (2 : ℤ) = u.1 ^ 2 from zpow_natCast u.1 2, ← hinv_u]
    rw [hσu1, map_inv, hσu1, inv_inv] at hσ2
    exact hu_sq_ne (calc u.1 ^ 2 = u.1 * u.1 := sq u.1
      _ = u.1 * u.1⁻¹ := congrArg (u.1 * ·) hσ2
      _ = 1 := mul_inv_cancel u.1)

private lemma sylow_three_normal_of_order_36 {G : Type*} [Group G]
    (hcard : Nat.card G = 36) {H : Subgroup G} (hH_norm : H.Normal) (hH_card : Nat.card H = 6)
    (P : Sylow 3 G) :
    P.toSubgroup.Normal ∧ Nat.card P = 9 := by
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 3) (G := H)
  have hQ_card : Nat.card Q = 3 := by
    have hfac6 : (6 : ℕ).factorization 3 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, (by decide : Nat.Prime 2).factorization, hp3.factorization]
      simp
    rw [Sylow.card_eq_multiplicity, hH_card, hfac6, pow_one]
  have hQ_idx : (Q : Subgroup H).index = 2 := by
    have hmul := Subgroup.card_mul_index (Q : Subgroup H)
    rw [show Nat.card (Q : Subgroup H) = Nat.card Q from rfl, hQ_card, hH_card] at hmul
    omega
  have : Unique (Sylow 3 H) := Sylow.unique_of_normal Q (Subgroup.normal_of_index_eq_two hQ_idx)
  have hQ_char : (Q : Subgroup H).Characteristic := Sylow.characteristic_of_subsingleton Q
  let Q' : Subgroup G := (Q : Subgroup H).map H.subtype
  have hQ'_card : Nat.card Q' = 3 := by
    have heqv :=
      Subgroup.equivMapOfInjective (Q : Subgroup H) H.subtype (Subgroup.subtype_injective H)
    rw [← Nat.card_congr heqv.toEquiv, hQ_card]
  have hQ'_pg : IsPGroup 3 Q' := IsPGroup.of_card (n := 1) (by simpa using hQ'_card)
  have hQ'_le_H : Q' ≤ H := Subgroup.map_subtype_le (Q : Subgroup H)
  have hQ'_norm : Q'.Normal := by
    refine ⟨fun q hq g ↦ ?_⟩
    rcases Subgroup.mem_map.mp hq with ⟨x, hxQ, rfl⟩
    let ϕ : H ≃* H :=
      { toFun := fun y ↦ ⟨g * y.1 * g⁻¹, hH_norm.conj_mem y.1 y.2 g⟩
        invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, hH_norm.conj_mem' y.1 y.2 g⟩
        left_inv := fun y ↦ Subtype.ext (by change g⁻¹ * (g * y.1 * g⁻¹) * g = y.1; group)
        right_inv := fun y ↦ Subtype.ext (by change g * (g⁻¹ * y.1 * g) * g⁻¹ = y.1; group)
        map_mul' := fun y₁ y₂ ↦ Subtype.ext (by
          change g * (y₁.1 * y₂.1) * g⁻¹ = (g * y₁.1 * g⁻¹) * (g * y₂.1 * g⁻¹); group) }
    have hmap := Subgroup.characteristic_iff_map_eq.mp hQ_char ϕ
    exact Subgroup.mem_map.mpr ⟨ϕ x, hmap ▸ Subgroup.mem_map_of_mem ϕ.toMonoidHom hxQ, rfl⟩
  have hP_card : Nat.card P = 9 := by
    have hfac36 : (36 : ℕ).factorization 3 = 2 := by
      rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, (by decide : Nat.Prime 2).factorization, hp3.factorization]
      simp
    rw [Sylow.card_eq_multiplicity, hcard, hfac36]; decide
  have hQ'_le_P : Q' ≤ P.toSubgroup := IsPGroup.le_sylow_of_normal hQ'_pg P
  have hH_quot_card : Nat.card (H.map (QuotientGroup.mk' Q')) = 2 := by
    let ψ := (QuotientGroup.mk' Q').domRestrict H
    have hker : ψ.ker = Q'.subgroupOf H := by ext ⟨x, hx⟩; simp [ψ]
    have hrange : ψ.range = H.map (QuotientGroup.mk' Q') := by
      ext y; simp only [MonoidHom.mem_range, Subgroup.mem_map, Subtype.exists]
      exact exists_congr fun x ↦ ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh⟩⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hrange, hker,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ'_le_H).toEquiv, hQ'_card, hH_card] at hmul
    omega
  have hH_quot_center : H.map (QuotientGroup.mk' Q') ≤ Subgroup.center (G ⧸ Q') :=
    normal_card_two_le_center
      (Subgroup.Normal.map hH_norm _ (QuotientGroup.mk'_surjective Q')) hH_quot_card
  have hH_le_normP : H ≤ Subgroup.normalizer (P.toSubgroup : Set G) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro a
    have hconj_eq (k : G) (hk : k ∈ H) (x : G) :
        QuotientGroup.mk' Q' (k * x * k⁻¹) = QuotientGroup.mk' Q' x := by
      have hc := Subgroup.mem_center_iff.mp
        (hH_quot_center (Subgroup.mem_map_of_mem _ hk)) (QuotientGroup.mk' Q' x)
      rw [map_mul, map_mul, map_inv, ← hc, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hq : a⁻¹ * (h * a * h⁻¹) ∈ Q' := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' Q' (a⁻¹ * (h * a * h⁻¹)) = 1
        rw [map_mul, map_inv, hconj_eq h hh a, inv_mul_cancel]
      simpa [mul_assoc] using P.toSubgroup.mul_mem ha (hQ'_le_P hq)
    · have hq : (h * a * h⁻¹)⁻¹ * a ∈ Q' := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' Q' ((h * a * h⁻¹)⁻¹ * a) = 1
        have h1 := hconj_eq h⁻¹ (H.inv_mem hh) (h * a * h⁻¹)
        rw [inv_inv, show h⁻¹ * (h * a * h⁻¹) * h = a by group] at h1
        rw [map_mul, map_inv, ← h1, inv_mul_cancel]
      simpa [mul_assoc] using P.toSubgroup.mul_mem ha (hQ'_le_P hq)
  have hnormP_card_div : 18 ∣ Nat.card (Subgroup.normalizer (P.toSubgroup : Set G)) :=
    Nat.lcm_dvd (hH_card ▸ Subgroup.card_dvd_of_le hH_le_normP)
      (hP_card ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer)
  have hnormP_idx_dvd : (Subgroup.normalizer (P.toSubgroup : Set G)).index ∣ 2 := by
    rcases hnormP_card_div with ⟨m, hm⟩
    have hmul := Subgroup.index_mul_card (Subgroup.normalizer (P.toSubgroup : Set G))
    rw [hm, hcard] at hmul
    refine ⟨m, Nat.mul_left_cancel (by decide : 0 < 18) ?_⟩
    nlinarith
  have hnormP_mod : (Subgroup.normalizer (P.toSubgroup : Set G)).index ≡ 1 [MOD 3] := by
    have hcard_sylow :
        Nat.card (Sylow 3 G) = (Subgroup.normalizer (P.toSubgroup : Set G)).index :=
      (Nat.card_congr (Sylow.equivQuotientNormalizer P)).trans (Subgroup.index_eq_card _).symm
    rw [← hcard_sylow]
    exact card_sylow_modEq_one 3 G
  have hnormP_idx_one : (Subgroup.normalizer (P.toSubgroup : Set G)).index = 1 := by
    have hle := Nat.le_of_dvd (by decide) hnormP_idx_dvd
    have hpos : 0 < (Subgroup.normalizer (P.toSubgroup : Set G)).index :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    rcases (by omega : (Subgroup.normalizer (P.toSubgroup : Set G)).index = 1 ∨
        (Subgroup.normalizer (P.toSubgroup : Set G)).index = 2) with h1 | h2
    · exact h1
    · rw [h2] at hnormP_mod; exact absurd hnormP_mod (by decide)
  exact ⟨Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp hnormP_idx_one), hP_card⟩

private lemma exists_quot_gen_order_four {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {H : Subgroup G} {D : Finset G} (hD : D.IsDradDifferenceSet v k l H)
    (hcard : Nat.card G = 36) (hH_card : Nat.card H = 6) {P : Subgroup G}
    (hP_card : Nat.card P = 9) (hP_norm : P.Normal) :
    ∃ z : G, z ^ 4 = 1 ∧ z ∉ P ∧ z ^ 2 ∉ P ∧ z ^ 2 ≠ 1 ∧ (z ^ 2) ^ 2 = 1 ∧
      (QuotientGroup.mk' P z) ^ 2 ≠ 1 ∧ Subgroup.zpowers (QuotientGroup.mk' P z) = ⊤ := by
  have hP_pow9 : ∀ a ∈ P, a ^ 9 = 1 := fun a ha ↦ by
    have ha9 : (⟨a, ha⟩ : P) ^ 9 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by rw [← hP_card]; exact orderOf_dvd_natCard (⟨a, ha⟩ : P))
    exact congrArg Subtype.val ha9
  let πP : G →* G ⧸ P := QuotientGroup.mk' P
  have hquot_card : Nat.card (G ⧸ P) = 4 := by
    have hmul := Subgroup.index_mul_card P
    rw [Subgroup.index_eq_card, hP_card, hcard] at hmul; omega
  have hquot_pow4 : ∀ q : G ⧸ P, q ^ 4 = 1 := fun q ↦
    orderOf_dvd_iff_pow_eq_one.mp (hquot_card ▸ orderOf_dvd_natCard q)
  have hg₀_ex : ∃ g₀ : G, (πP g₀) ^ 2 ≠ 1 := by
    by_contra hno; push Not at hno
    have hH_surj : H.map πP = ⊤ := by
      rw [eq_top_iff]; intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P q
      have hg2_mem : g ^ 2 ∈ P :=
        (QuotientGroup.eq_one_iff (g ^ 2)).mp (by change πP (g ^ 2) = 1; rw [map_pow]; exact hno g)
      have hg9_sq : (g ^ 9) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm 9 2, pow_mul]; exact hP_pow9 (g ^ 2) hg2_mem
      have hg9_π : πP (g ^ 9) = πP g := by
        rw [map_pow, show (9 : ℕ) = 4 * 2 + 1 by decide, pow_add, pow_mul,
          hquot_pow4 (πP g), one_pow, one_mul, pow_one]
      exact Subgroup.mem_map.mpr ⟨g ^ 9, hD.sq_eq_one_mem_subgroup hg9_sq, hg9_π⟩
    let ψ := πP.domRestrict H
    have hrange : ψ.range = ⊤ := by
      rw [← hH_surj]; ext y
      simp only [MonoidHom.mem_range, Subgroup.mem_map, Subtype.exists]
      exact exists_congr fun x ↦ ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh⟩⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hrange,
      show Nat.card (⊤ : Subgroup (G ⧸ P)) = Nat.card (G ⧸ P) from
        Nat.card_congr (Equiv.Set.univ _), hquot_card, hH_card] at hmul
    omega
  obtain ⟨g₀, hg₀⟩ := hg₀_ex
  let z : G := g₀ ^ 9
  have hπz_eq : πP z = πP g₀ := by
    change πP (g₀ ^ 9) = πP g₀
    rw [map_pow, show (9 : ℕ) = 4 * 2 + 1 by decide, pow_add, pow_mul,
      hquot_pow4 (πP g₀), one_pow, one_mul, pow_one]
  have hz4 : z ^ 4 = 1 := by
    have hg₀4_mem : g₀ ^ 4 ∈ P :=
      (QuotientGroup.eq_one_iff (g₀ ^ 4)).mp
        (by change πP (g₀ ^ 4) = 1; rw [map_pow]; exact hquot_pow4 (πP g₀))
    change (g₀ ^ 9) ^ 4 = 1
    rw [← pow_mul, mul_comm 9 4, pow_mul]; exact hP_pow9 (g₀ ^ 4) hg₀4_mem
  have hπz2_ne : (πP z) ^ 2 ≠ 1 := by rwa [hπz_eq]
  have hz2_notP : z ^ 2 ∉ P := fun hmem ↦
    hπz2_ne (by rw [← map_pow]; exact (QuotientGroup.eq_one_iff (z ^ 2)).mpr hmem)
  have hz_notP : z ∉ P := fun hmem ↦ hz2_notP (P.pow_mem hmem 2)
  have hz_zpowers : Subgroup.zpowers (πP z) = ⊤ := by
    have hdvd : orderOf (πP z) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (hquot_pow4 (πP z))
    have hndvd2 : ¬ orderOf (πP z) ∣ 2 := mt orderOf_dvd_iff_pow_eq_one.mp hπz2_ne
    have hle : orderOf (πP z) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hord : orderOf (πP z) = 4 := by
      rcases (by omega : orderOf (πP z) = 0 ∨ orderOf (πP z) = 1 ∨ orderOf (πP z) = 2 ∨
          orderOf (πP z) = 3 ∨ orderOf (πP z) = 4) with h0 | h1 | h2 | h3 | h4
      · exact absurd (h0 ▸ hdvd) (by decide)
      · exact absurd (h1 ▸ (by decide : 1 ∣ 2)) hndvd2
      · exact absurd (h2 ▸ (by decide : 2 ∣ 2)) hndvd2
      · exact absurd (h3 ▸ hdvd) (by decide)
      · exact h4
    exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hquot_card])
  exact ⟨z, hz4, hz_notP, hz2_notP, fun h1 ↦ hz2_notP (h1 ▸ P.one_mem),
    by rw [← pow_mul]; exact hz4, hπz2_ne, hz_zpowers⟩

private lemma not_isDrad_inv_ext_case {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {H : Subgroup G} {D : Finset G} (hcard : Fintype.card G = 4 * 3 ^ 2)
    (hD : D.IsDradDifferenceSet v k l H) {P : Subgroup G} (hP_card : Nat.card P = 9)
    (hP_norm : P.Normal) (hP_comm : ∀ a b : P, a * b = b * a) {z : G}
    (hz_notP : z ∉ P) (hz2_notP : z ^ 2 ∉ P) (hz2_ne : z ^ 2 ≠ 1) (hz2_sq : (z ^ 2) ^ 2 = 1)
    (hπz2_ne : (QuotientGroup.mk' P z) ^ 2 ≠ 1)
    (hz2_comm_P : ∀ a ∈ P, z ^ 2 * a = a * z ^ 2)
    (hconj_P_right : ∀ a ∈ P, z⁻¹ * a * z = a⁻¹) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hcard_nat : Nat.card G = 36 := by rw [Nat.card_eq_fintype_card, hcard]; decide
  let πP : G →* G ⧸ P := QuotientGroup.mk' P
  have hconj_P : ∀ a ∈ P, z * a * z⁻¹ = a⁻¹ := fun a ha ↦ by
    have hback := hconj_P_right (z * a * z⁻¹) (hP_norm.conj_mem a ha z)
    rw [show z⁻¹ * (z * a * z⁻¹) * z = a by group] at hback
    exact inv_eq_iff_eq_inv.mp hback.symm
  let N : Subgroup G := (Subgroup.zpowers (πP (z ^ 2))).comap πP
  have hN_mem : ∀ n ∈ N, ∃ a ∈ P, n = a ∨ n = a * z ^ 2 := fun n hn ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hsq : (πP (z ^ 2)) ^ 2 = 1 := by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff ((z ^ 2) ^ 2)).mpr (hz2_sq ▸ P.one_mem)
    have hpow_m : (πP (z ^ 2)) ^ m = (πP (z ^ 2)) ^ (m % 2) := by
      have hdiv : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, show (πP (z ^ 2)) ^ (2 : ℤ) = 1 from by
        exact_mod_cast hsq, one_zpow, one_mul]
    rw [hpow_m] at hm
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h0 | h1
    · rw [h0, zpow_zero] at hm
      exact ⟨n, (QuotientGroup.eq_one_iff n).mp hm.symm, Or.inl rfl⟩
    · rw [h1, zpow_one] at hm
      have hnP : n * (z ^ 2)⁻¹ ∈ P := by
        rw [← QuotientGroup.eq_one_iff]
        change πP (n * (z ^ 2)⁻¹) = 1
        rw [map_mul, map_inv, ← hm, mul_inv_cancel]
      exact ⟨n * (z ^ 2)⁻¹, hnP, Or.inr (by group)⟩
  have hP_le_N : P ≤ N := fun a ha ↦ by
    change πP a ∈ Subgroup.zpowers (πP (z ^ 2))
    rw [show πP a = 1 from (QuotientGroup.eq_one_iff a).mpr ha]
    exact Subgroup.one_mem _
  have hz2_memN : z ^ 2 ∈ N := Subgroup.mem_zpowers (πP (z ^ 2))
  have hN_card : Nat.card N = 18 := by
    let fN : P × Bool → N := fun ⟨a, b⟩ ↦
      if b then ⟨a.1 * z ^ 2, N.mul_mem (hP_le_N a.2) hz2_memN⟩ else ⟨a.1, hP_le_N a.2⟩
    have hfN_inj : Function.Injective fN := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;>
        simp only [fN, Bool.false_eq_true, ↓reduceIte, Subtype.mk.injEq] at h
      · exact Prod.ext (Subtype.ext h) rfl
      · exact absurd ((by rw [h]; group : z ^ 2 = a₂.1⁻¹ * a₁.1) ▸
          P.mul_mem (P.inv_mem a₂.2) a₁.2) hz2_notP
      · exact absurd ((by rw [← h]; group : z ^ 2 = a₁.1⁻¹ * a₂.1) ▸
          P.mul_mem (P.inv_mem a₁.2) a₂.2) hz2_notP
      · exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
    have hfN_surj : Function.Surjective fN := fun ⟨n, hn⟩ ↦ by
      rcases hN_mem n hn with ⟨a, ha, hna | hna⟩
      · exact ⟨(⟨a, ha⟩, false), Subtype.ext hna.symm⟩
      · exact ⟨(⟨a, ha⟩, true), Subtype.ext hna.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective fN ⟨hfN_inj, hfN_surj⟩), Nat.card_prod, hP_card,
      show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; decide]
  have hN_idx : N.index = 2 := by
    have hmul := Subgroup.index_mul_card N
    rw [hN_card, hcard_nat] at hmul; omega
  have hN_comm : ∀ x y : N, x * y = y * x := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
    obtain ⟨a, ha, hxa | hxa⟩ := hN_mem x hx <;>
      obtain ⟨b, hb, hyb | hyb⟩ := hN_mem y hy <;>
      apply Subtype.ext <;> change x * y = y * x <;> rw [hxa, hyb] <;>
      have hab : a * b = b * a := congrArg Subtype.val (hP_comm ⟨a, ha⟩ ⟨b, hb⟩)
    · exact hab
    · calc a * (b * z ^ 2) = (a * b) * z ^ 2 := (mul_assoc _ _ _).symm
      _ = (b * a) * z ^ 2 := by rw [hab]
      _ = b * (a * z ^ 2) := mul_assoc _ _ _
      _ = b * (z ^ 2 * a) := by rw [hz2_comm_P a ha]
      _ = (b * z ^ 2) * a := (mul_assoc _ _ _).symm
    · calc (a * z ^ 2) * b = a * (z ^ 2 * b) := mul_assoc _ _ _
      _ = a * (b * z ^ 2) := by rw [hz2_comm_P b hb]
      _ = (a * b) * z ^ 2 := (mul_assoc _ _ _).symm
      _ = (b * a) * z ^ 2 := by rw [hab]
      _ = b * (a * z ^ 2) := mul_assoc _ _ _
    · calc (a * z ^ 2) * (b * z ^ 2) = a * (z ^ 2 * b) * z ^ 2 := by group
      _ = a * (b * z ^ 2) * z ^ 2 := by rw [hz2_comm_P b hb]
      _ = (a * b) * (z ^ 2) ^ 2 := by group
      _ = (b * a) * (z ^ 2) ^ 2 := by rw [hab]
      _ = b * (a * z ^ 2) * z ^ 2 := by group
      _ = b * (z ^ 2 * a) * z ^ 2 := by rw [hz2_comm_P a ha]
      _ = (b * z ^ 2) * (a * z ^ 2) := by group
  have hz_notN : z ∉ N := fun hzN ↦ by
    obtain ⟨a, ha, ha_eq | ha_eq⟩ := hN_mem z hzN
    · exact hz_notP (ha_eq ▸ ha)
    · have hπeq : πP z = πP (z ^ 2) := calc
        πP z = πP (a * z ^ 2) := congrArg πP ha_eq
        _ = πP a * πP (z ^ 2) := map_mul πP a (z ^ 2)
        _ = πP (z ^ 2) := by rw [show πP a = 1 from (QuotientGroup.eq_one_iff a).mpr ha, one_mul]
      exact hπz2_ne (by
        rw [hπeq, ← map_pow]
        exact (QuotientGroup.eq_one_iff ((z ^ 2) ^ 2)).mpr (hz2_sq ▸ P.one_mem))
  have hN_conj : ∀ n ∈ N, z * n * z⁻¹ = n⁻¹ := fun n hn ↦ by
    obtain ⟨a, ha, hna | hna⟩ := hN_mem n hn <;> rw [hna]
    · exact hconj_P a ha
    · have hz2_inv : (z ^ 2)⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz2_sq)
      calc z * (a * z ^ 2) * z⁻¹ = (z * a * z⁻¹) * (z * z ^ 2 * z⁻¹) := by group
      _ = a⁻¹ * z ^ 2 := by rw [hconj_P a ha, show z * z ^ 2 * z⁻¹ = z ^ 2 by rw [sq]; group]
      _ = z ^ 2 * a⁻¹ := (hz2_comm_P a⁻¹ (P.inv_mem ha)).symm
      _ = (z ^ 2)⁻¹ * a⁻¹ := by rw [hz2_inv]
      _ = (a * z ^ 2)⁻¹ := (mul_inv_rev a (z ^ 2)).symm
  exact Finset.not_isDradDifferenceSet_of_abelian_index_two_inv_ext hp3 (by decide : Odd 3) hcard
    (Subgroup.normal_of_index_eq_two hN_idx) hN_idx hN_comm hz_notN hz2_memN hz2_ne hz2_sq
    hN_conj hD

end Helpers

/-- No group `G` of order `36 = 4 * 3 ^ 2` admits a DRAD difference set (Theorem 1.2,
`main.tex:122-124`, unconditional $p = 3$ case). -/
theorem not_isDradDifferenceSet_order_36 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {H : Subgroup G} {D : Finset G} (hcard : Fintype.card G = 4 * 3 ^ 2) :
    ¬ D.IsDradDifferenceSet v k l H := by
  intro hD
  have hp3 : Nat.Prime 3 := by decide
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hcard_nat : Nat.card G = 36 := by rw [Nat.card_eq_fintype_card, hcard]; decide
  have hH_card : Nat.card H = 6 := by
    have hparams := drad_four_mul_prime_sq_params hp3 hcard hD; omega
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨hP_norm, hP_card⟩ :=
    sylow_three_normal_of_order_36 hcard_nat hD.subgroup_normal hH_card P
  have hP_comm : ∀ a b : P.toSubgroup, a * b = b * a :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP_card).is_comm.comm
  obtain ⟨z, hz4, hz_notP, hz2_notP, hz2_ne, hz2_sq, hπz2_ne, hz_zpowers⟩ :=
    exists_quot_gen_order_four hD hcard_nat hH_card hP_card hP_norm
  let πP : G →* G ⧸ P.toSubgroup := QuotientGroup.mk' P.toSubgroup
  let σ : MulAut P.toSubgroup := conjRightAut P.toSubgroup hP_norm z
  let τ : MulAut P.toSubgroup := conjRightAut P.toSubgroup hP_norm (z ^ 2)
  have hσ_sq : σ ^ 2 = τ := MulEquiv.ext fun a ↦ conjRightAut_sq P.toSubgroup hP_norm z a
  have hτ_inv : ∀ a : P.toSubgroup, τ (τ a) = a :=
    conjRightAut_involution P.toSubgroup hP_norm hz2_sq
  have hτ_decomp := eig_decomp hP_comm hP_card τ hτ_inv
  have hz2_centralizes_P : ∀ a : P.toSubgroup, τ a = a := by
    rcases hτ_decomp.2.1 with h1 | h3 | h9
    · have hplus_card : Nat.card (eigPlus τ) = 9 := by
        have hmul := hτ_decomp.1; rw [h1, mul_one] at hmul; exact hmul
      have htop : eigPlus τ = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hplus_card, hP_card])
      exact fun a ↦ (by rw [htop]; exact Subgroup.mem_top a : a ∈ eigPlus τ)
    · exact absurd (no_eigMinus_card_three hP_comm (hσ_sq.symm ▸ h3)) False.elim
    · exfalso
      have htop : eigMinus hP_comm τ = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h9, hP_card])
      have hz2_memH : z ^ 2 ∈ H := hD.sq_eq_one_mem_subgroup hz2_sq
      have hP_le_H : P.toSubgroup ≤ H := fun a ha ↦ by
        have hτa : τ ⟨a, ha⟩ = ⟨a, ha⟩⁻¹ :=
          (by rw [htop]; exact Subgroup.mem_top (⟨a, ha⟩ : P.toSubgroup) :
            (⟨a, ha⟩ : P.toSubgroup) ∈ eigMinus hP_comm τ)
        have hconj_a : (z ^ 2)⁻¹ * a * z ^ 2 = a⁻¹ := congrArg Subtype.val hτa
        have hz2_inv : (z ^ 2)⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz2_sq)
        have hza_sq : (z ^ 2 * a) ^ 2 = 1 := by
          calc (z ^ 2 * a) ^ 2 = (z ^ 2 * a * z ^ 2) * a := by rw [sq]; group
          _ = ((z ^ 2)⁻¹ * a * z ^ 2) * a := by rw [hz2_inv]
          _ = a⁻¹ * a := by rw [hconj_a]
          _ = 1 := inv_mul_cancel a
        rw [show a = (z ^ 2)⁻¹ * (z ^ 2 * a) by group]
        exact H.mul_mem (H.inv_mem hz2_memH) (hD.sq_eq_one_mem_subgroup hza_sq)
      have hle_card := Subgroup.card_le_of_le hP_le_H
      rw [show Nat.card P.toSubgroup = Nat.card P from rfl, hP_card, hH_card] at hle_card
      omega
  have hσ_inv : ∀ a : P.toSubgroup, σ (σ a) = a := fun a ↦
    (congrArg (fun f : MulAut P.toSubgroup ↦ f a) hσ_sq).trans (hz2_centralizes_P a)
  have hz2_comm_P : ∀ a ∈ P.toSubgroup, z ^ 2 * a = a * z ^ 2 := fun a ha ↦ by
    have hτa : (z ^ 2)⁻¹ * a * z ^ 2 = a := congrArg Subtype.val (hz2_centralizes_P ⟨a, ha⟩)
    calc z ^ 2 * a = z ^ 2 * ((z ^ 2)⁻¹ * a * z ^ 2) := by rw [hτa]
    _ = a * z ^ 2 := by group
  have hσ_decomp := eig_decomp hP_comm hP_card σ hσ_inv
  rcases hσ_decomp.2.1 with h1 | h3 | h9
  · have hplus_card : Nat.card (eigPlus σ) = 9 := by
      have hmul := hσ_decomp.1; rw [h1, mul_one] at hmul; exact hmul
    have htop : eigPlus σ = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hplus_card, hP_card])
    have hz_comm_P : ∀ a ∈ P.toSubgroup, z * a = a * z := fun a ha ↦ by
      have hσa : z⁻¹ * a * z = a := congrArg Subtype.val
        (by rw [htop]; exact Subgroup.mem_top (⟨a, ha⟩ : P.toSubgroup) :
          (⟨a, ha⟩ : P.toSubgroup) ∈ eigPlus σ)
      calc z * a = z * (z⁻¹ * a * z) := by rw [hσa]
      _ = a * z := by group
    have hG_decomp : ∀ g : G, ∃ a ∈ P.toSubgroup, ∃ m : ℤ, g = a * z ^ m := fun g ↦ by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz_zpowers ▸ Subgroup.mem_top (πP g))
      have ha : g * (z ^ m)⁻¹ ∈ P.toSubgroup := by
        rw [← QuotientGroup.eq_one_iff]
        change πP (g * (z ^ m)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hm, mul_inv_cancel]
      exact ⟨g * (z ^ m)⁻¹, ha, m, by group⟩
    have hG_comm : ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁ := fun g₁ g₂ ↦ by
      obtain ⟨a₁, ha₁, m₁, rfl⟩ := hG_decomp g₁
      obtain ⟨a₂, ha₂, m₂, rfl⟩ := hG_decomp g₂
      have ha₁₂ : a₁ * a₂ = a₂ * a₁ := congrArg Subtype.val (hP_comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
      have hz₁a₂ : z ^ m₁ * a₂ = a₂ * z ^ m₁ := (Commute.zpow_left (hz_comm_P a₂ ha₂) m₁).eq
      have hz₂a₁ : z ^ m₂ * a₁ = a₁ * z ^ m₂ := (Commute.zpow_left (hz_comm_P a₁ ha₁) m₂).eq
      have hz₁₂ : z ^ m₁ * z ^ m₂ = z ^ m₂ * z ^ m₁ := (Commute.zpow_zpow_self z m₁ m₂).eq
      calc (a₁ * z ^ m₁) * (a₂ * z ^ m₂) = a₁ * (z ^ m₁ * a₂) * z ^ m₂ := by group
      _ = a₁ * (a₂ * z ^ m₁) * z ^ m₂ := by rw [hz₁a₂]
      _ = (a₁ * a₂) * (z ^ m₁ * z ^ m₂) := by group
      _ = (a₂ * a₁) * (z ^ m₂ * z ^ m₁) := by rw [ha₁₂, hz₁₂]
      _ = a₂ * (a₁ * z ^ m₂) * z ^ m₁ := by group
      _ = a₂ * (z ^ m₂ * a₁) * z ^ m₁ := by rw [hz₂a₁]
      _ = (a₂ * z ^ m₂) * (a₁ * z ^ m₁) := by group
    let hcg : CommGroup G := { ‹Group G› with mul_comm := hG_comm }
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (@drad_abelian_isPGroup_two G hcg _ _ v k l ⟨H, D, hD⟩)
    rw [hcard_nat] at hn
    have hdvd : 3 ∣ 2 ^ n := ⟨12, by omega⟩
    exact absurd (hp3.dvd_of_dvd_pow hdvd) (by decide)
  · have hplus_card : Nat.card (eigPlus σ) = 3 := by
      have hmul := hσ_decomp.1; rw [h3] at hmul; omega
    have : Finite (eigPlus σ) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (eigPlus σ) := Fintype.ofFinite (eigPlus σ)
    have : Finite (eigMinus hP_comm σ) := Nat.finite_of_card_ne_zero (by omega)
    have : Fintype (eigMinus hP_comm σ) := Fintype.ofFinite (eigMinus hP_comm σ)
    obtain ⟨gx, hgx⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [← Nat.card_eq_fintype_card]; omega) (1 : eigPlus σ)
    obtain ⟨gy, hgy⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [← Nat.card_eq_fintype_card]; omega) (1 : eigMinus hP_comm σ)
    have hgx3 : gx.1.1 ^ 3 = 1 := congrArg (fun u : eigPlus σ ↦ u.1.1)
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard gx).trans (dvd_of_eq hplus_card)))
    have hgy3 : gy.1.1 ^ 3 = 1 := congrArg (fun u : eigMinus hP_comm σ ↦ u.1.1)
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard gy).trans (dvd_of_eq h3)))
    have hgxy : gx.1.1 * gy.1.1 = gy.1.1 * gx.1.1 := congrArg Subtype.val (hP_comm gx.1 gy.1)
    have hconjx : z⁻¹ * gx.1.1 * z = gx.1.1 := congrArg Subtype.val gx.2
    have hconjy : z⁻¹ * gy.1.1 * z = gy.1.1⁻¹ := congrArg Subtype.val gy.2
    let φ : IiamsG11 3 →* G := IiamsG11.lift gx.1.1 gy.1.1 z hgx3 hgy3 hgxy hz4 hconjx hconjy
    have hzp_x : Subgroup.zpowers gx = ⊤ := zpowers_eq_top_of_card_three hplus_card hgx
    have hzp_y : Subgroup.zpowers gy = ⊤ := zpowers_eq_top_of_card_three h3 hgy
    have hP_le_range : P.toSubgroup ≤ φ.range := fun a ha ↦ by
      obtain ⟨b, hb, c, hc, habc⟩ := hσ_decomp.2.2 ⟨a, ha⟩
      obtain ⟨mx, hmx⟩ := Subgroup.mem_zpowers_iff.mp
        (by rw [hzp_x]; exact Subgroup.mem_top (⟨b, hb⟩ : eigPlus σ))
      obtain ⟨my, hmy⟩ := Subgroup.mem_zpowers_iff.mp
        (by rw [hzp_y]; exact Subgroup.mem_top (⟨c, hc⟩ : eigMinus hP_comm σ))
      have hb_mem : b.1 ∈ φ.range := ⟨IiamsG11.x 3 ^ mx, by
        rw [map_zpow]
        change φ (IiamsG11.x 3) ^ mx = b.1
        rw [show φ (IiamsG11.x 3) = gx.1.1 from IiamsG11.lift_x _ _ _ _ _ _ _ _ _]
        exact congrArg (fun u : eigPlus σ ↦ u.1.1) hmx⟩
      have hc_mem : c.1 ∈ φ.range := ⟨IiamsG11.y 3 ^ my, by
        rw [map_zpow]
        change φ (IiamsG11.y 3) ^ my = c.1
        rw [show φ (IiamsG11.y 3) = gy.1.1 from IiamsG11.lift_y _ _ _ _ _ _ _ _ _]
        exact congrArg (fun u : eigMinus hP_comm σ ↦ u.1.1) hmy⟩
      have ha_eq : a = b.1 * c.1 := congrArg Subtype.val habc
      exact ha_eq ▸ φ.range.mul_mem hb_mem hc_mem
    have hz_mem_range : z ∈ φ.range := ⟨IiamsG11.z 3, IiamsG11.lift_z _ _ _ _ _ _ _ _ _⟩
    have hφ_surj : Function.Surjective φ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff]; intro g _
      obtain ⟨mz, hmz⟩ := Subgroup.mem_zpowers_iff.mp (hz_zpowers ▸ Subgroup.mem_top (πP g))
      have hgp : g * (z ^ mz)⁻¹ ∈ P.toSubgroup := by
        rw [← QuotientGroup.eq_one_iff]
        change πP (g * (z ^ mz)⁻¹) = 1; rw [map_mul, map_inv, map_zpow, hmz, mul_inv_cancel]
      rw [show g = (g * (z ^ mz)⁻¹) * z ^ mz by group]
      exact φ.range.mul_mem (hP_le_range hgp) (φ.range.zpow_mem hz_mem_range mz)
    classical
    let _ : Finite (IiamsG11 3) := IiamsG11.finite hp3
    let _ : Fintype (IiamsG11 3) := Fintype.ofFinite (IiamsG11 3)
    have hcard_g11 : Fintype.card (IiamsG11 3) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, IiamsG11.natCard_eq hp3, hcard]
    let e : IiamsG11 3 ≃* G := MulEquiv.ofBijective φ
      ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_g11⟩)
    exact not_isDradDifferenceSet_iiamsG11 hp3 (by decide : Odd 3)
      (e.symm.isDradDifferenceSet_map_iff.mpr hD)
  · have htop : eigMinus hP_comm σ = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h9, hP_card])
    have hconj_P_right : ∀ a ∈ P.toSubgroup, z⁻¹ * a * z = a⁻¹ := fun a ha ↦
      congrArg Subtype.val
        (by rw [htop]; exact Subgroup.mem_top (⟨a, ha⟩ : P.toSubgroup) :
          (⟨a, ha⟩ : P.toSubgroup) ∈ eigMinus hP_comm σ)
    exact not_isDrad_inv_ext_case hcard hD hP_card hP_norm hP_comm hz_notP hz2_notP hz2_ne hz2_sq
      hπz2_ne hz2_comm_P hconj_P_right

/-- No group `G` of order `36 = 4 * 3 ^ 2` is a DRAD difference set group (Theorem 1.2,
`main.tex:122-124`, unconditional $p = 3$ case). -/
theorem not_isDradGroup_order_36 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (v k l : ℕ) (hcard : Fintype.card G = 4 * 3 ^ 2) :
    ¬ Group.IsDradGroup v k l G :=
  fun ⟨_, _, hD⟩ ↦ not_isDradDifferenceSet_order_36 hcard hD

end Papers.arxiv_2103_09892
