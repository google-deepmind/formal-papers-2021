module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Griffin Johnston, Michael Tait, and Craig
   Timmons, "Upper and lower bounds on the size of $B_k[g]$ sets", arXiv:2105.03706 (v2),
   https://arxiv.org/abs/2105.03706. Original paper copyright (c) 2021 Griffin Johnston, Michael
   Tait, and Craig Timmons, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Bose–Chowla $B_k[1]$ Sets, Cyclic Quotient $B_k[g]$ Sets, and Integer Lifts

This module formalizes the Bose–Chowla finite-field construction of $B_k[1]$ sets in
$\mathbb{Z}_{q^k - 1}$, the quotient-subgroup construction of $B_k[g]$ sets of size $q$ in
$\mathbb{Z}_{q^k - 1} / H \cong \mathbb{Z}_{(q^k - 1)/g}$ when $g \mid q - 1$, and the integer lift
producing $B_k[g]$ subsets of $\{1, \dots, n\}$ for arbitrary prime powers $q$.

## Main declarations

All declarations below live in `Papers.arxiv_2105_03706`:

* `isMulSidonOfOrder_of_injOn`, `isAddSidonOfOrder_of_injOn`,
  `isMulSidonOfOrder_image_of_injective`, `isAddSidonOfOrder_image_of_injective`,
  `isMulSidonOfOrder_image_iff_of_injective`, `isAddSidonOfOrder_image_iff_of_injective`,
  `isMulSidonOfOrder_mulEquiv_image_iff`, `isAddSidonOfOrder_addEquiv_image_iff`,
  `isMulSidonOfOrder_mul_right_image_iff`, `isAddSidonOfOrder_add_right_image_iff`,
  `isMulSidonOfOrder_mul_left_image_iff`, `isAddSidonOfOrder_add_left_image_iff`,
  `isMulSidonOfOrder_quotient_mk_image`, `isAddSidonOfOrder_quotient_mk_image`:
  transfer of higher Sidon properties along homomorphisms injective on the set, equivalences,
  translations, and finite-subgroup quotients.
* `orderOf_eq_card_sub_one_of_forall_mem_zpowers`, `pow_val_natCast`,
  `pow_val_add`, `pow_val_multiset_sum`,
  `pow_val_eq_pow_val_iff`, `exists_pow_val_eq`,
  `adjoin_eq_top_of_forall_mem_zpowers`,
  `natDegree_minpoly_of_forall_mem_zpowers`,
  `notMem_range_algebraMap_of_forall_mem_zpowers`,
  `pow_card_eq_self_iff_mem_range_algebraMap`:
  modular exponentiation of multiplicative generators, minimal-polynomial degree, and subfield
  characterization via `x ^ q = x`.
* `boseChowlaSet`, `boseChowlaSet_def`, `mem_boseChowlaSet_iff`, `card_boseChowlaSet`,
  `isAddSidonOfOrder_boseChowlaSet`:
  the Bose–Chowla set $A = \{a \in \mathbb{Z}_{q^k - 1} : \theta^a - \theta \in \mathbb{F}_q\}$,
  its exact cardinality $q$, and the Bose–Chowla theorem establishing that $A$ is an additive
  $B_k[1]$ set.
* `boseChowlaSubgroup`, `boseChowlaSubgroup_def`, `mem_boseChowlaSubgroup_iff`,
  `card_boseChowlaSubgroup`, `eq_boseChowlaSubgroup_iff_card_eq`,
  `boseChowlaSet_sub_inter_subgroup_eq_zero`:
  the unique subgroup $H \le \mathbb{Z}_{N}$ of order $g$ when $g \mid N$, and the difference-set
  disjointness $(A - A) \cap H = \{0\}$ when $g \mid q - 1$.
* `boseChowlaQuotSet`, `boseChowlaQuotSet_def`, `mem_boseChowlaQuotSet_iff`,
  `card_boseChowlaQuotSet`, `isAddSidonOfOrder_boseChowlaQuotSet`,
  `ker_castHom_div_eq_boseChowlaSubgroup`, `boseChowlaQuotAddEquiv`,
  `boseChowlaQuotAddEquiv_def`, `boseChowlaQuotAddEquiv_mk`,
  `boseChowlaQuotAddEquiv_symm_apply`, `exists_subset_Icc_isAddSidonOfOrder_of_zmod`,
  `exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow`:
  the quotient $B_k[g]$ set $A_H \subseteq \mathbb{Z}_{q^k - 1} / H$, cyclic group isomorphism
  $\mathbb{Z}_N / H \simeq_+ \mathbb{Z}_{N / g}$, lift to $\{1, \dots, n\} \subseteq \mathbb{Z}$,
  and prime-power instantiation via `GaloisField` and `FiniteField.Extension`.

## Source correspondence

Section 3 of `main.tex`:
* Lines 353–364 (Bose–Chowla $B_k[1]$ set $A$ and unique order-$g$ subgroup $H$):
  `boseChowlaSet`, `card_boseChowlaSet`, `isAddSidonOfOrder_boseChowlaSet`,
  `boseChowlaSubgroup`, `card_boseChowlaSubgroup`, `eq_boseChowlaSubgroup_iff_card_eq`.
* Lemma 3.1 (lines 370–389):
  `boseChowlaSet_sub_inter_subgroup_eq_zero`.
* Lines 418–435 ((3.2), quotient $B_k[g]$ set $A_H$ of size $q$):
  `boseChowlaQuotSet`, `card_boseChowlaQuotSet`, `isAddSidonOfOrder_boseChowlaQuotSet`.
* Lines 474–480 (isomorphism with $\mathbb{Z}_{(q^k - 1)/g}$ and integer lift to $\{1, \dots, n\}$):
  `boseChowlaQuotAddEquiv`, `exists_subset_Icc_isAddSidonOfOrder_of_zmod`,
  `exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_03706

open scoped Pointwise IntermediateField

/-! ### 1. Transfer, Translation, and Quotient Principles for $B_k[g]$ Sets -/

section MapInjOn

private lemma multiset_eq_of_map_eq_of_injOn {α β : Type*} {S : Set α} {f : α → β}
    (hf : S.InjOn f) {u v : Multiset α} (hu : ∀ a ∈ u, a ∈ S) (hv : ∀ a ∈ v, a ∈ S)
    (hmap : u.map f = v.map f) : u = v := by
  induction u using Multiset.induction_on generalizing v with
  | empty => exact (Multiset.map_eq_zero.mp hmap.symm).symm
  | cons a u ih =>
    rw [Multiset.map_cons] at hmap
    obtain ⟨b, hbv, hfb⟩ := Multiset.mem_map.mp (hmap ▸ Multiset.mem_cons_self (f a) (u.map f))
    obtain rfl : b = a := hf (hv b hbv) (hu a (Multiset.mem_cons_self a u)) hfb
    obtain ⟨v', rfl⟩ := Multiset.exists_cons_of_mem hbv
    rw [Multiset.map_cons, Multiset.cons_inj_right] at hmap
    exact congrArg (b ::ₘ ·) (ih (fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hv x (Multiset.mem_cons_of_mem hx)) hmap)

private lemma sym_eq_of_map_eq_of_injOn {α β : Type*} {S : Set α} {f : α → β} {k : ℕ}
    (hf : S.InjOn f) {m₁ m₂ : Sym α k} (hm₁ : ∀ a ∈ m₁, a ∈ S) (hm₂ : ∀ a ∈ m₂, a ∈ S)
    (hmap : Sym.map f m₁ = Sym.map f m₂) : m₁ = m₂ := by
  apply Sym.ext
  have hm := congrArg (fun s : Sym β k ↦ (s : Multiset β)) hmap
  rw [Sym.coe_map, Sym.coe_map] at hm
  exact multiset_eq_of_map_eq_of_injOn hf hm₁ hm₂ hm

end MapInjOn

section CommMonoidTransfer

variable {α β : Type*} [CommMonoid α] [CommMonoid β]

/-- Pulling back a multiplicative $B_k[g]$ set along a monoid homomorphism `φ : α →* β` that is
injective on `S` preserves the $B_k[g]$ property. -/
@[to_additive
/-- Pulling back an additive $B_k[g]$ set along an additive monoid homomorphism `φ : α →+ β`
that is injective on `S` preserves the $B_k[g]$ property. -/]
theorem isMulSidonOfOrder_of_injOn {S : Set α} {φ : α →* β} {k g : ℕ}
    (hφ : S.InjOn φ) (hS : Set.IsMulSidonOfOrder (φ '' S) k g) :
    Set.IsMulSidonOfOrder S k g := by
  classical
  intro p F hF
  have hinj : (F : Set (Sym α k)).InjOn (Sym.map φ) := fun m₁ hm₁ m₂ hm₂ hmap ↦
    sym_eq_of_map_eq_of_injOn hφ (hF m₁ hm₁).1 (hF m₂ hm₂).1 hmap
  rw [← Finset.card_image_of_injOn hinj]
  refine hS (φ p) (F.image (Sym.map φ)) fun m' hm' ↦ ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun b hb ↦ ?_, by rw [Sym.coe_map, ← map_multiset_prod, (hF m hm).2]⟩
  obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb
  exact ⟨a, (hF m hm).1 a ha, rfl⟩

/-- Pushing forward a multiplicative $B_k[g]$ set along an injective monoid homomorphism
`φ : α →* β` preserves the $B_k[g]$ property. -/
@[to_additive
/-- Pushing forward an additive $B_k[g]$ set along an injective additive monoid homomorphism
`φ : α →+ β` preserves the $B_k[g]$ property. -/]
theorem isMulSidonOfOrder_image_of_injective {S : Set α} {φ : α →* β} {k g : ℕ}
    (hφ : Function.Injective φ) (hS : Set.IsMulSidonOfOrder S k g) :
    Set.IsMulSidonOfOrder (φ '' S) k g := by
  classical
  rcases (φ '' S).eq_empty_or_nonempty with hEmpty | ⟨_, a₀, _, _⟩
  · rw [hEmpty]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.isMulSidonOfOrder_zero (Set.isMulSidonOfOrder_zero_iff.mp hS)
    · exact Set.isMulSidonOfOrder_empty (Nat.pos_of_ne_zero hk0)
  · intro p' F' hF'
    rcases F'.eq_empty_or_nonempty with rfl | ⟨m₀', hm₀'⟩
    · simp
    · let inv : β → α := fun b ↦ if hb : b ∈ φ '' S then hb.choose else a₀
      have hinv_mem : ∀ {b : β}, b ∈ φ '' S → inv b ∈ S := by
        intro b hb; simp only [inv, hb, ↓reduceDIte]; exact hb.choose_spec.1
      have hφ_inv : ∀ {b : β}, b ∈ φ '' S → φ (inv b) = b := by
        intro b hb; simp only [inv, hb, ↓reduceDIte]; exact hb.choose_spec.2
      have hmap_inv : ∀ {m' : Sym β k}, m' ∈ F' → Sym.map φ (Sym.map inv m') = m' := by
        intro m' hm'
        apply Sym.ext
        rw [Sym.coe_map, Sym.coe_map, Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id (m' : Multiset β)]
        exact Multiset.map_congr rfl fun b hb ↦ hφ_inv ((hF' m' hm').1 b hb)
      have hinj : (F' : Set (Sym β k)).InjOn (Sym.map inv) := fun m₁' hm₁' m₂' hm₂' h_eq ↦ by
        rw [← hmap_inv hm₁', ← hmap_inv hm₂', h_eq]
      let p : α := (Sym.map inv m₀' : Multiset α).prod
      have hp : φ p = p' := by
        dsimp only [p]; rw [map_multiset_prod, ← Sym.coe_map, hmap_inv hm₀', (hF' m₀' hm₀').2]
      rw [← Finset.card_image_of_injOn hinj]
      refine hS p (F'.image (Sym.map inv)) fun m hm ↦ ?_
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      refine ⟨fun a ha ↦ ?_,
        hφ (by rw [map_multiset_prod, ← Sym.coe_map, hmap_inv hm', (hF' m' hm').2, hp])⟩
      obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
      exact hinv_mem ((hF' m' hm').1 b hb)

/-- An injective monoid homomorphism preserves and reflects the multiplicative $B_k[g]$
property. -/
@[to_additive
/-- An injective additive monoid homomorphism preserves and reflects the additive $B_k[g]$
property. -/]
theorem isMulSidonOfOrder_image_iff_of_injective {S : Set α} {φ : α →* β} {k g : ℕ}
    (hφ : Function.Injective φ) :
    Set.IsMulSidonOfOrder (φ '' S) k g ↔ Set.IsMulSidonOfOrder S k g :=
  ⟨fun h ↦ isMulSidonOfOrder_of_injOn hφ.injOn h,
   fun h ↦ isMulSidonOfOrder_image_of_injective hφ h⟩

/-- Multiplicative equivalences preserve and reflect the multiplicative $B_k[g]$ property. -/
@[to_additive
/-- Additive equivalences preserve and reflect the additive $B_k[g]$ property. -/]
theorem isMulSidonOfOrder_mulEquiv_image_iff (e : α ≃* β) (S : Set α) (k g : ℕ) :
    Set.IsMulSidonOfOrder (e '' S) k g ↔ Set.IsMulSidonOfOrder S k g :=
  isMulSidonOfOrder_image_iff_of_injective (φ := e.toMonoidHom) e.injective

end CommMonoidTransfer

section TranslationAndQuotient

/-- Right translation `(· * c)` in a commutative group preserves and reflects the multiplicative
$B_k[g]$ property. -/
@[to_additive
/-- Right translation `(· + c)` in an additive commutative group preserves and reflects the
additive $B_k[g]$ property. -/]
theorem isMulSidonOfOrder_mul_right_image_iff {α : Type*} [CommGroup α]
    (S : Set α) (c : α) (k g : ℕ) :
    Set.IsMulSidonOfOrder ((· * c) '' S) k g ↔ Set.IsMulSidonOfOrder S k g := by
  classical
  have aux : ∀ (T : Set α) (d : α),
      Set.IsMulSidonOfOrder ((· * d) '' T) k g → Set.IsMulSidonOfOrder T k g := by
    intro T d hT p F hF
    have hinj : (F : Set (Sym α k)).InjOn (Sym.map (· * d)) := fun m₁ hm₁ m₂ hm₂ hmap ↦
      sym_eq_of_map_eq_of_injOn (fun _ _ _ _ h ↦ mul_right_cancel h)
        (hF m₁ hm₁).1 (hF m₂ hm₂).1 hmap
    rw [← Finset.card_image_of_injOn hinj]
    refine hT (p * d ^ k) (F.image (Sym.map (· * d))) fun m' hm' ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hb
      exact ⟨a, (hF m hm).1 a ha, rfl⟩
    · have hprod : ∀ u : Multiset α, (u.map (· * d)).prod = u.prod * d ^ u.card := by
        intro u
        induction u using Multiset.induction_on with
        | empty => simp
        | cons x u ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.prod_cons, Multiset.card_cons,
            pow_succ']
          ac_rfl
      rw [Sym.coe_map, hprod, Sym.card_coe, (hF m hm).2]
  refine ⟨aux S c, fun hS ↦ aux ((· * c) '' S) c⁻¹ ?_⟩
  have hinv : (· * c⁻¹) '' ((· * c) '' S) = S := by ext x; simp
  rwa [hinv]

/-- Left translation `(c * ·)` in a commutative group preserves and reflects the multiplicative
$B_k[g]$ property. -/
@[to_additive
/-- Left translation `(c + ·)` in an additive commutative group preserves and reflects the
additive $B_k[g]$ property. -/]
theorem isMulSidonOfOrder_mul_left_image_iff {α : Type*} [CommGroup α]
    (S : Set α) (c : α) (k g : ℕ) :
    Set.IsMulSidonOfOrder ((c * ·) '' S) k g ↔ Set.IsMulSidonOfOrder S k g := by
  have hcomm : (c * · : α → α) = (· * c) := funext fun x ↦ mul_comm c x
  rw [hcomm, isMulSidonOfOrder_mul_right_image_iff]

/-- If `S` is a multiplicative $B_k[1]$ subset of a commutative group `G` and `H` is a finite
subgroup of `G` of cardinality at most `g`, then the image of `S` in `G ⧸ H` is a multiplicative
$B_k[g]$ set. -/
@[to_additive
/-- If `S` is an additive $B_k[1]$ subset of an additive commutative group `G` and `H` is a finite
subgroup of `G` of cardinality at most `g`, then the image of `S` in `G ⧸ H` is an additive
$B_k[g]$ set. -/]
theorem isMulSidonOfOrder_quotient_mk_image {G : Type*} [CommGroup G]
    (H : Subgroup G) [Finite H] {S : Set G} {k g : ℕ}
    (hS : Set.IsMulSidonOfOrder S k 1) (hcard : Nat.card H ≤ g) :
    Set.IsMulSidonOfOrder (QuotientGroup.mk' H '' S) k g := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let π : G →* G ⧸ H := QuotientGroup.mk' H
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, _⟩
  · rw [Set.image_empty]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.isMulSidonOfOrder_zero (Nat.le_trans Nat.card_pos hcard)
    · exact Set.isMulSidonOfOrder_empty (Nat.pos_of_ne_zero hk0)
  · intro cbar F' hF'
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective H cbar
    let σ : G ⧸ H → G := fun y ↦ if hy : y ∈ π '' S then hy.choose else s₀
    have hσ_mem : ∀ {y : G ⧸ H}, y ∈ π '' S → σ y ∈ S := by
      intro y hy; simp only [σ, hy, ↓reduceDIte]; exact hy.choose_spec.1
    have hπ_σ : ∀ {y : G ⧸ H}, y ∈ π '' S → π (σ y) = y := by
      intro y hy; simp only [σ, hy, ↓reduceDIte]; exact hy.choose_spec.2
    have hmap_σ : ∀ {m' : Sym (G ⧸ H) k}, m' ∈ F' → Sym.map π (Sym.map σ m') = m' := by
      intro m' hm'
      apply Sym.ext
      rw [Sym.coe_map, Sym.coe_map, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (m' : Multiset (G ⧸ H))]
      exact Multiset.map_congr rfl fun y hy ↦ hπ_σ ((hF' m' hm').1 y hy)
    have hσ_inj : (F' : Set (Sym (G ⧸ H) k)).InjOn (Sym.map σ) :=
      fun m₁' hm₁' m₂' hm₂' h_eq ↦ by
        rw [← hmap_σ hm₁', ← hmap_σ hm₂', h_eq]
    let F : Finset (Sym G k) := F'.image (Sym.map σ)
    have hF_mem : ∀ {m : Sym G k}, m ∈ F → ∀ x ∈ m, x ∈ S := by
      intro m hm x hx
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨y, hy, rfl⟩ := Sym.mem_map.mp hx
      exact hσ_mem ((hF' m' hm').1 y hy)
    have hF_coset : ∀ {m : Sym G k}, m ∈ F → (m : Multiset G).prod / c ∈ H := by
      intro m hm
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      rw [← QuotientGroup.eq_one_iff]
      change π ((Sym.map σ m' : Multiset G).prod / c) = 1
      rw [map_div, map_multiset_prod, ← Sym.coe_map]
      change ((Sym.map π (Sym.map σ m') : Sym (G ⧸ H) k) : Multiset (G ⧸ H)).prod / π c = 1
      rw [hmap_σ hm', (hF' m' hm').2, div_self']
    let f : Sym G k → G := fun m ↦ (m : Multiset G).prod / c
    have hf_inj : (F : Set (Sym G k)).InjOn f := by
      intro m₁ hm₁ m₂ hm₂ hfeq
      have hprod : (m₁ : Multiset G).prod = (m₂ : Multiset G).prod := by
        simpa [f, div_eq_div_iff_comm] using congrArg (· * c) hfeq
      have hle : ({m₁, m₂} : Finset (Sym G k)).card ≤ 1 := by
        refine hS (m₁ : Multiset G).prod {m₁, m₂} fun m hm ↦ ?_
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hF_mem hm₁, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hm'
          exact ⟨hF_mem hm₂, hprod.symm⟩
      by_contra hne
      have h2 : ({m₁, m₂} : Finset (Sym G k)).card = 2 := Finset.card_pair hne
      omega
    let Hset : Finset G := Finset.univ.image (Subtype.val : H → G)
    have hsub : F.image f ⊆ Hset := fun h hh ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_image.mpr ⟨⟨f m, hF_coset hm⟩, Finset.mem_univ _, rfl⟩
    have hHcard : Hset.card = Nat.card H := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        Fintype.card_eq_nat_card]
    calc F'.card = F.card := (Finset.card_image_of_injOn hσ_inj).symm
      _ = (F.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ Hset.card := Finset.card_le_card hsub
      _ = Nat.card H := hHcard
      _ ≤ g := hcard

end TranslationAndQuotient

/-! ### 2. Primitive Generators, Minimal Polynomials, and the Bose–Chowla $B_k[1]$ Set -/

open Polynomial

private lemma sub_one_dvd_pow_sub_one (q k : ℕ) : q - 1 ∣ q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hqk1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq1
      have hmul : q ≤ q ^ k * q := by simpa using Nat.mul_le_mul_right q hqk1
      have hsplit : q ^ (k + 1) - 1 = (q ^ k - 1) * q + (q - 1) := by
        rw [pow_succ, Nat.sub_mul, one_mul]; omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ih q) dvd_rfl

/-- For any finite nontrivial type `α` (in particular any finite field), `Fintype.card α - 1` is
nonzero, giving `ZMod (Fintype.card α - 1)` its canonical `Fintype` structure. -/
local instance instNeZeroCardSubOne {α : Type*} [Fintype α] [Nontrivial α] :
    NeZero (Fintype.card α - 1) :=
  ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩

section PrimitiveUnitFintype

variable {L : Type*} [Field L] [Fintype L]

/-- A generator `θ` of the multiplicative group `Lˣ` of a finite field `L` has multiplicative order
`Fintype.card L - 1`. -/
theorem orderOf_eq_card_sub_one_of_forall_mem_zpowers {θ : Lˣ}
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) :
    orderOf θ = Fintype.card L - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_eq_fintype_card, Fintype.card_units]

/-- Modular exponentiation of a unit `θ : Lˣ` along a natural cast into
`ZMod (Fintype.card L - 1)` agrees with ordinary exponentiation `θ ^ n`. -/
theorem pow_val_natCast (θ : Lˣ) (n : ℕ) :
    θ ^ (n : ZMod (Fintype.card L - 1)).val = θ ^ n := by
  classical
  have hpow : θ ^ (Fintype.card L - 1) = 1 := by rw [← Fintype.card_units, pow_card_eq_one]
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n (Fintype.card L - 1)]
  rw [pow_add, pow_mul, hpow, one_pow, one_mul]

/-- Modular exponentiation of a unit `θ : Lˣ` converts addition in `ZMod (Fintype.card L - 1)` into
multiplication in `Lˣ`. -/
theorem pow_val_add (θ : Lˣ) (a b : ZMod (Fintype.card L - 1)) :
    θ ^ (a + b).val = θ ^ a.val * θ ^ b.val := by
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod (Fintype.card L - 1)) := by simp [Nat.cast_add]
  rw [hab, pow_val_natCast, pow_add]

/-- Modular exponentiation of a unit `θ : Lˣ` converts multiset sums in
`ZMod (Fintype.card L - 1)` into multiset products in `Lˣ`. -/
theorem pow_val_multiset_sum (θ : Lˣ) (m : Multiset (ZMod (Fintype.card L - 1))) :
    θ ^ m.sum.val = (m.map fun a ↦ θ ^ a.val).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.sum_cons, pow_val_add, ih, Multiset.map_cons, Multiset.prod_cons]

/-- For a generator `θ` of `Lˣ`, the map `a ↦ θ ^ a.val` on `ZMod (Fintype.card L - 1)` is
injective. -/
theorem pow_val_eq_pow_val_iff {θ : Lˣ} (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    {a b : ZMod (Fintype.card L - 1)} :
    θ ^ a.val = θ ^ b.val ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [pow_eq_pow_iff_modEq, orderOf_eq_card_sub_one_of_forall_mem_zpowers hθ] at h
  apply ZMod.val_injective
  rwa [Nat.ModEq, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at h

/-- For a generator `θ` of `Lˣ`, every unit `u : Lˣ` is `θ ^ a.val` for some
`a : ZMod (Fintype.card L - 1)`. -/
theorem exists_pow_val_eq {θ : Lˣ} (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) (u : Lˣ) :
    ∃ a : ZMod (Fintype.card L - 1), θ ^ a.val = u := by
  obtain ⟨m, rfl⟩ := (isOfFinOrder_of_finite θ).mem_powers_iff_mem_zpowers.mpr (hθ u)
  exact ⟨(m : ZMod (Fintype.card L - 1)), pow_val_natCast θ m⟩

end PrimitiveUnitFintype

section PrimitiveUnitFinite

variable (Fq : Type*) [Field Fq] {L : Type*} [Field L] [Finite L] [Algebra Fq L]

/-- A generator `θ` of `Lˣ` generates `L` as a field extension over any subfield `Fq`. -/
theorem adjoin_eq_top_of_forall_mem_zpowers {θ : Lˣ} (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) :
    Fq⟮(θ : L)⟯ = ⊤ := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [eq_top_iff]
  rintro x -
  by_cases hx : x = 0
  · subst hx; exact zero_mem _
  · obtain ⟨a, ha⟩ := exists_pow_val_eq hθ (Units.mk0 x hx)
    have hxpow : x = (θ : L) ^ a.val := by simpa using (congrArg Units.val ha).symm
    rw [hxpow]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self Fq (θ : L)) a.val

/-- If `θ` generates `Lˣ`, the minimal polynomial of `(θ : L)` over `Fq` has degree
`Module.finrank Fq L`. -/
theorem natDegree_minpoly_of_forall_mem_zpowers {θ : Lˣ}
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) :
    (minpoly Fq (θ : L)).natDegree = Module.finrank Fq L :=
  (Field.primitive_element_iff_minpoly_natDegree_eq Fq (θ : L)).mp
    (adjoin_eq_top_of_forall_mem_zpowers Fq hθ)

/-- If `θ` generates `Lˣ` and `2 ≤ Module.finrank Fq L`, then `(θ : L)` does not lie in the image
of `Fq`. -/
theorem notMem_range_algebraMap_of_forall_mem_zpowers {θ : Lˣ}
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) (hk : 2 ≤ Module.finrank Fq L) :
    (θ : L) ∉ Set.range (algebraMap Fq L) := by
  rintro ⟨c, hc⟩
  have hdeg := natDegree_minpoly_of_forall_mem_zpowers Fq hθ
  rw [← hc, minpoly.algebraMap_eq (algebraMap Fq L).injective c, minpoly.eq_X_sub_C',
    natDegree_X_sub_C] at hdeg
  omega

end PrimitiveUnitFinite

section SubfieldCharacterization

/-- In any field extension `L` of a finite field `Fq`, an element `x : L` satisfies
`x ^ Fintype.card Fq = x` if and only if `x` lies in `Set.range (algebraMap Fq L)`. -/
theorem pow_card_eq_self_iff_mem_range_algebraMap (Fq : Type*) [Field Fq] [Fintype Fq]
    {L : Type*} [Field L] [Algebra Fq L] {x : L} :
    x ^ Fintype.card Fq = x ↔ x ∈ Set.range (algebraMap Fq L) := by
  classical
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let q := Fintype.card Fq
    have hq : 1 < q := Fintype.one_lt_card
    let p : L[X] := X ^ q - X
    have hp0 : p ≠ 0 := X_pow_sub_X_ne_zero hq
    let R : Finset L := Finset.univ.image (algebraMap Fq L)
    have hsub : R ⊆ p.roots.toFinset := fun y hy ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, eval_sub, eval_pow, eval_X,
        ← map_pow, FiniteField.pow_card, sub_self]
    have hcard_le : p.roots.toFinset.card ≤ R.card := by
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := card_roots' p
        _ = q := natDegree_X_pow_sub_X hq
        _ = R.card := by
          rw [Finset.card_image_of_injective _ (algebraMap Fq L).injective, Finset.card_univ]
    have hEq : R = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard_le
    have hx_root : x ∈ R := by
      rw [hEq, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, eval_sub, eval_pow, eval_X,
        sub_eq_zero]
      exact hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx_root
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, FiniteField.pow_card]

end SubfieldCharacterization

section BoseChowlaSet

variable (Fq : Type*) [Field Fq] {L : Type*} [Field L] [Fintype L] [Algebra Fq L]

/-- **Bose–Chowla Set**: given a field `Fq`, a finite extension `L` of `Fq`, and a unit
`θ : Lˣ`, `boseChowlaSet Fq θ` is the subset of `ZMod (Fintype.card L - 1)` consisting
of those exponents `a` for which `θ ^ a.val - θ` belongs to `Fq`. -/
noncomputable def boseChowlaSet (θ : Lˣ) : Finset (ZMod (Fintype.card L - 1)) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun a : ZMod (Fintype.card L - 1) ↦
    ((θ ^ a.val : Lˣ) : L) - (θ : L) ∈ Set.range (algebraMap Fq L)

/-- Definitional unfolding of `boseChowlaSet`. -/
theorem boseChowlaSet_def (θ : Lˣ) :
    boseChowlaSet Fq θ =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun a : ZMod (Fintype.card L - 1) ↦
         ((θ ^ a.val : Lˣ) : L) - (θ : L) ∈ Set.range (algebraMap Fq L)) := by
  rfl

variable {Fq} in
/-- Membership in `boseChowlaSet Fq θ` holds if and only if `θ ^ a.val - θ` lies in
`Set.range (algebraMap Fq L)`. -/
@[simp, grind =]
theorem mem_boseChowlaSet_iff {θ : Lˣ} {a : ZMod (Fintype.card L - 1)} :
    a ∈ boseChowlaSet Fq θ ↔
      ((θ ^ a.val : Lˣ) : L) - (θ : L) ∈ Set.range (algebraMap Fq L) := by
  simp [boseChowlaSet_def]

/-- When `θ` generates `Lˣ` and `2 ≤ Module.finrank Fq L`, the Bose–Chowla set
`boseChowlaSet Fq θ` has cardinality `Fintype.card Fq`. -/
theorem card_boseChowlaSet [Fintype Fq] {θ : Lˣ} (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    (hk : 2 ≤ Module.finrank Fq L) :
    (boseChowlaSet Fq θ).card = Fintype.card Fq := by
  classical
  have hθ_notMem := notMem_range_algebraMap_of_forall_mem_zpowers Fq hθ hk
  have hunit : ∀ c : Fq, (θ : L) + algebraMap Fq L c ≠ 0 := fun c hzero ↦
    hθ_notMem ⟨-c, by rw [map_neg]; linear_combination -hzero⟩
  let φ : Fq → ZMod (Fintype.card L - 1) := fun c ↦
    (exists_pow_val_eq hθ (Units.mk0 ((θ : L) + algebraMap Fq L c) (hunit c))).choose
  have hφ_spec : ∀ c : Fq, ((θ ^ (φ c).val : Lˣ) : L) = (θ : L) + algebraMap Fq L c :=
    fun c ↦ by
      simpa using congrArg Units.val (exists_pow_val_eq hθ
        (Units.mk0 ((θ : L) + algebraMap Fq L c) (hunit c))).choose_spec
  have hφ_inj : Function.Injective φ := fun c₁ c₂ heq ↦ (algebraMap Fq L).injective <| by
    have h1 := hφ_spec c₁; rw [heq, hφ_spec c₂] at h1; exact add_left_cancel h1.symm
  have hEq : Finset.univ.image φ = boseChowlaSet Fq θ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_boseChowlaSet_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc ▸ by rw [hφ_spec c, add_sub_cancel_left]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    exact ⟨c, (pow_val_eq_pow_val_iff hθ).mp (Units.ext (by rw [hφ_spec c, hc, add_sub_cancel]))⟩
  rw [← hEq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]

/-- **Bose–Chowla Theorem**: if `θ` generates `Lˣ` and `Module.finrank Fq L = k`, then
`boseChowlaSet Fq θ` is an additive $B_k[1]$ set in `ZMod (Fintype.card L - 1)`. -/
theorem isAddSidonOfOrder_boseChowlaSet {θ : Lˣ} (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    {k : ℕ} (hk : Module.finrank Fq L = k) :
    Set.IsAddSidonOfOrder (boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1))) k 1 := by
  classical
  let N := Fintype.card L - 1
  let β : ZMod N → Fq := fun a ↦
    if ha : (θ : L) - ((θ ^ a.val : Lˣ) : L) ∈ Set.range (algebraMap Fq L) then ha.choose else 0
  have hβ_range : ∀ {a : ZMod N}, a ∈ boseChowlaSet Fq θ →
      (θ : L) - ((θ ^ a.val : Lˣ) : L) ∈ Set.range (algebraMap Fq L) := fun ha ↦ by
    obtain ⟨c, hc⟩ := mem_boseChowlaSet_iff.mp ha
    exact ⟨-c, by rw [map_neg, hc, neg_sub]⟩
  have hβ_spec : ∀ {a : ZMod N}, a ∈ boseChowlaSet Fq θ →
      algebraMap Fq L (β a) = (θ : L) - ((θ ^ a.val : Lˣ) : L) := fun ha ↦ by
    have hr := hβ_range ha; simp only [β, hr, ↓reduceDIte]; exact hr.choose_spec
  have hβ_inj : (boseChowlaSet Fq θ : Set (ZMod N)).InjOn β := fun a₁ ha₁ a₂ ha₂ hEq ↦ by
    apply (pow_val_eq_pow_val_iff hθ).mp; ext
    have h1 := hβ_spec (Finset.mem_coe.mp ha₁)
    have h2 := hβ_spec (Finset.mem_coe.mp ha₂)
    rw [hEq] at h1
    linear_combination -(h1.symm.trans h2)
  let P : Multiset (ZMod N) → Fq[X] := fun u ↦ ((u.map β).map fun c ↦ X - C c).prod
  have hP_monic : ∀ u : Multiset (ZMod N), (P u).Monic := fun u ↦
    monic_multiset_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c
  have hP_natDegree : ∀ u : Multiset (ZMod N), (P u).natDegree = u.card := fun u ↦ by
    induction u using Multiset.induction_on with
    | empty => simp [P]
    | cons a u ih =>
      have hcons : P (a ::ₘ u) = (X - C (β a)) * P u := by simp [P]
      rw [hcons, (monic_X_sub_C (β a)).natDegree_mul (hP_monic u), ih, natDegree_X_sub_C,
        Multiset.card_cons, add_comm]
  have hP_aeval : ∀ {u : Multiset (ZMod N)}, (∀ a ∈ u, a ∈ boseChowlaSet Fq θ) →
      aeval (θ : L) (P u) = ((θ ^ u.sum.val : Lˣ) : L) := by
    intro u hu
    have hcoe_prod : (((u.map fun a ↦ θ ^ a.val).prod : Lˣ) : L) =
        (u.map fun a ↦ ((θ ^ a.val : Lˣ) : L)).prod := by
      induction u using Multiset.induction_on with
      | empty => simp
      | cons a u ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Units.val_mul,
          ih (fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx)),
          Multiset.map_cons, Multiset.prod_cons]
    dsimp only [P]
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map, pow_val_multiset_sum, hcoe_prod]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha ↦ ?_)
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C]
    rw [hβ_spec (hu a ha), sub_sub_cancel]
  intro p F hF
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  have hm₁A : ∀ a ∈ (m₁ : Multiset (ZMod N)), a ∈ boseChowlaSet Fq θ :=
    fun a ha ↦ Finset.mem_coe.mp ((hF m₁ hm₁).1 a ha)
  have hm₂A : ∀ a ∈ (m₂ : Multiset (ZMod N)), a ∈ boseChowlaSet Fq θ :=
    fun a ha ↦ Finset.mem_coe.mp ((hF m₂ hm₂).1 a ha)
  have haeval_eq : aeval (θ : L) (P m₁ - P m₂) = 0 := by
    rw [map_sub, hP_aeval hm₁A, hP_aeval hm₂A, (hF m₁ hm₁).2, (hF m₂ hm₂).2, sub_self]
  have hdvd : minpoly Fq (θ : L) ∣ P m₁ - P m₂ := minpoly.dvd Fq (θ : L) haeval_eq
  have hP_eq : P m₁ = P m₂ := by
    by_contra hne
    have hdeg_m₁ : (P m₁).degree = (k : WithBot ℕ) := by
      rw [degree_eq_natDegree (hP_monic m₁).ne_zero, hP_natDegree, Sym.card_coe]
    have hdeg_m₂ : (P m₂).degree = (k : WithBot ℕ) := by
      rw [degree_eq_natDegree (hP_monic m₂).ne_zero, hP_natDegree, Sym.card_coe]
    have hlt : (P m₁ - P m₂).degree < (k : WithBot ℕ) := hdeg_m₁ ▸
      degree_sub_lt_left (hdeg_m₁.trans hdeg_m₂.symm) (hP_monic m₁).ne_zero
        ((hP_monic m₁).leadingCoeff.trans (hP_monic m₂).leadingCoeff.symm)
    have hmin_deg : (minpoly Fq (θ : L)).degree = (k : WithBot ℕ) := by
      rw [degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (θ : L))),
        natDegree_minpoly_of_forall_mem_zpowers Fq hθ, hk]
    exact not_lt_of_ge (hmin_deg ▸ Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)) hlt
  have hroots : ((m₁ : Multiset (ZMod N)).map β) = ((m₂ : Multiset (ZMod N)).map β) := by
    simpa only [P, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hP_eq
  exact sym_eq_of_map_eq_of_injOn hβ_inj (hF m₁ hm₁).1 (hF m₂ hm₂).1
    (Sym.ext (by simpa only [Sym.coe_map] using hroots))

end BoseChowlaSet

/-! ### 3. Order-$g$ Subgroup $H$ and Difference-Set Disjointness $(A - A) \cap H = \{0\}$ -/

section BoseChowlaSubgroup

/-- The additive subgroup of `ZMod N` generated by `(N / g : ℕ)`. When `g ∣ N` with `1 ≤ N`, this is
the unique subgroup of `ZMod N` of cardinality `g`. -/
def boseChowlaSubgroup (N g : ℕ) : AddSubgroup (ZMod N) :=
  AddSubgroup.zmultiples ((N / g : ℕ) : ZMod N)

/-- Definitional unfolding of `boseChowlaSubgroup`. -/
theorem boseChowlaSubgroup_def (N g : ℕ) :
    boseChowlaSubgroup N g = AddSubgroup.zmultiples ((N / g : ℕ) : ZMod N) := by
  rfl

/-- An element of `ZMod N` belongs to `boseChowlaSubgroup N g` if and only if it is an integer
multiple of `(N / g : ℕ)`. -/
@[simp, grind =]
theorem mem_boseChowlaSubgroup_iff {N g : ℕ} {x : ZMod N} :
    x ∈ boseChowlaSubgroup N g ↔ ∃ s : ℤ, s • ((N / g : ℕ) : ZMod N) = x :=
  AddSubgroup.mem_zmultiples_iff

/-- When `1 ≤ N`, `1 ≤ g`, and `g ∣ N`, `boseChowlaSubgroup N g` has cardinality `g`. -/
theorem card_boseChowlaSubgroup {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g) (hdvd : g ∣ N) :
    Nat.card (boseChowlaSubgroup N g) = g := by
  have hdiv_ne : N / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hN hdvd) hg).ne'
  rw [boseChowlaSubgroup_def, Nat.card_zmultiples, ZMod.addOrderOf_coe' N hdiv_ne,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd (by omega)]

/-- Uniqueness of the subgroup of order `g` in `ZMod N`: when `[NeZero N]`, `1 ≤ g`, and `g ∣ N`,
an additive subgroup `H'` of `ZMod N` equals `boseChowlaSubgroup N g` if and only if
`Nat.card H' = g`. -/
theorem eq_boseChowlaSubgroup_iff_card_eq {N g : ℕ} [NeZero N] (hg : 1 ≤ g) (hdvd : g ∣ N)
    {H' : AddSubgroup (ZMod N)} :
    H' = boseChowlaSubgroup N g ↔ Nat.card H' = g := by
  have hN : 1 ≤ N := NeZero.one_le
  refine ⟨fun h ↦ h ▸ card_boseChowlaSubgroup hN hg hdvd, fun hcard ↦ ?_⟩
  have hle : H' ≤ boseChowlaSubgroup N g := fun x hx ↦ by
    have hgx : g • x = 0 := congrArg Subtype.val
      (show g • (⟨x, hx⟩ : H') = 0 by rw [← hcard]; exact card_nsmul_eq_zero')
    have hdvd_mul : N ∣ g * x.val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [ZMod.natCast_zmod_val] using hgx)
    have hdvd_mul' : g * (N / g) ∣ g * x.val := (Nat.mul_div_cancel' hdvd).symm ▸ hdvd_mul
    obtain ⟨s, hs⟩ := (Nat.mul_dvd_mul_iff_left hg).mp hdvd_mul'
    refine mem_boseChowlaSubgroup_iff.mpr ⟨s, ?_⟩
    calc (s : ℤ) • ((N / g : ℕ) : ZMod N)
        = (((N / g) * s : ℕ) : ZMod N) := by rw [natCast_zsmul]; simp [mul_comm]
      _ = x := by rw [← hs, ZMod.natCast_zmod_val]
  exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [card_boseChowlaSubgroup hN hg hdvd, hcard])

/-- **Difference-Set Disjointness**: if `Module.finrank Fq L = k` with `2 ≤ k`, `θ` generates `Lˣ`,
and `g ∣ Fintype.card Fq - 1`, then the difference set `A - A` of the Bose–Chowla set
`A = boseChowlaSet Fq θ` intersects `boseChowlaSubgroup (Fintype.card L - 1) g` solely in
`{0}`. -/
theorem boseChowlaSet_sub_inter_subgroup_eq_zero (Fq : Type*) [Field Fq] [Fintype Fq]
    {L : Type*} [Field L] [Fintype L] [Algebra Fq L] {θ : Lˣ} {k g : ℕ}
    (hk : Module.finrank Fq L = k) (hk2 : 2 ≤ k)
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    (hdvd : g ∣ Fintype.card Fq - 1) :
    (((boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1))) -
        (boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1)))) ∩
      (boseChowlaSubgroup (Fintype.card L - 1) g : Set (ZMod (Fintype.card L - 1)))) = {0} := by
  classical
  let q := Fintype.card Fq
  let N := Fintype.card L - 1
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcardL : Fintype.card L = q ^ k := by
    rw [← hk, Module.card_eq_pow_finrank (K := Fq) (V := L)]
  have hN_eq : N = q ^ k - 1 := by simp [N, hcardL]
  have hgN : g ∣ N := dvd_trans hdvd (hN_eq ▸ sub_one_dvd_pow_sub_one q k)
  apply Set.Subset.antisymm
  · rintro x ⟨hx_sub, hx_H⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx_sub
    obtain ⟨s, hs⟩ := mem_boseChowlaSubgroup_iff.mp (SetLike.mem_coe.mp hx_H)
    let m : ℕ := (s : ZMod N).val
    have hab_nat : a - b = ((m * (N / g) : ℕ) : ZMod N) := by
      rw [← hs, zsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hpow_one : (θ ^ (a - b).val) ^ (q - 1) = 1 := by
      obtain ⟨r, hr⟩ := hdvd
      have hNg : (N / g) * g = N := Nat.div_mul_cancel hgN
      have hN1 : θ ^ N = 1 := by
        dsimp only [N]
        rw [← orderOf_eq_card_sub_one_of_forall_mem_zpowers hθ, pow_orderOf_eq_one]
      have hexp : m * (N / g) * (q - 1) = N * (m * r) := by
        rw [hr]; calc m * (N / g) * (g * r) = (N / g * g) * (m * r) := by ring
          _ = N * (m * r) := by rw [hNg]
      rw [hab_nat, pow_val_natCast, ← pow_mul, hexp, pow_mul, hN1, one_pow]
    let γ : L := ((θ ^ (a - b).val : Lˣ) : L)
    have hγ_q : γ ^ q = γ := by
      have hγ1 : γ ^ (q - 1) = 1 := by simpa [γ] using congrArg Units.val hpow_one
      have hq_split : q = q - 1 + 1 := by omega
      conv_lhs => rw [hq_split, pow_succ, hγ1, one_mul]
    obtain ⟨c, hc⟩ := (pow_card_eq_self_iff_mem_range_algebraMap Fq).mp hγ_q
    obtain ⟨α, hα⟩ := mem_boseChowlaSet_iff.mp (Finset.mem_coe.mp ha)
    obtain ⟨β, hβ⟩ := mem_boseChowlaSet_iff.mp (Finset.mem_coe.mp hb)
    have hmul : θ ^ (a - b).val * θ ^ b.val = θ ^ a.val := by rw [← pow_val_add, sub_add_cancel]
    have hmulL : algebraMap Fq L c * ((θ : L) + algebraMap Fq L β) =
        (θ : L) + algebraMap Fq L α := by
      have hL := congrArg Units.val hmul
      simp only [Units.val_mul] at hL
      rw [hc]
      calc γ * ((θ : L) + algebraMap Fq L β)
          = γ * ((θ ^ b.val : Lˣ) : L) := by rw [hβ, add_sub_cancel]
        _ = ((θ ^ a.val : Lˣ) : L) := hL
        _ = (θ : L) + algebraMap Fq L α := by rw [hα, add_sub_cancel]
    have hc1 : c = 1 := by
      by_contra hc_ne
      have hc_sub : c - 1 ≠ 0 := sub_ne_zero.mpr hc_ne
      have hlin : algebraMap Fq L (c - 1) * (θ : L) = algebraMap Fq L (α - c * β) := by
        rw [map_sub, map_one, map_sub, map_mul]; linear_combination hmulL
      have hneL : algebraMap Fq L (c - 1) ≠ 0 :=
        (map_ne_zero_iff (algebraMap Fq L) (algebraMap Fq L).injective).mpr hc_sub
      exact notMem_range_algebraMap_of_forall_mem_zpowers Fq hθ (hk ▸ hk2)
        ⟨(c - 1)⁻¹ * (α - c * β), by rw [map_mul, map_inv₀, ← hlin, inv_mul_cancel_left₀ hneL]⟩
    subst hc1
    rw [map_one] at hc
    have hpow_eq : θ ^ (a - b).val = θ ^ (0 : ZMod N).val := Units.ext (by simpa [γ] using hc.symm)
    exact Set.mem_singleton_iff.mpr ((pow_val_eq_pow_val_iff hθ).mp hpow_eq)
  · rintro _ rfl
    have hcard_pos : 0 < (boseChowlaSet Fq θ).card := by
      rw [card_boseChowlaSet Fq hθ (hk ▸ hk2)]; omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨⟨a₀, Finset.mem_coe.mpr ha₀, a₀, Finset.mem_coe.mpr ha₀, sub_self a₀⟩, zero_mem _⟩

end BoseChowlaSubgroup

/-! ### 4. Quotient Group $B_k[g]$ Set, Cyclic Isomorphism, and Integer Lift -/

section BoseChowlaQuotient

variable (Fq : Type*) [Field Fq] {L : Type*} [Field L] [Fintype L] [Algebra Fq L]

/-- **Quotient Bose–Chowla Set**: the image of `boseChowlaSet Fq θ` in the quotient
group `(ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g`. -/
noncomputable def boseChowlaQuotSet (θ : Lˣ) (g : ℕ) :
    Finset ((ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g) :=
  let _ := Classical.propDecidable
  (boseChowlaSet Fq θ).image
    (QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g))

/-- Definitional unfolding of `boseChowlaQuotSet`. -/
theorem boseChowlaQuotSet_def (θ : Lˣ) (g : ℕ) :
    boseChowlaQuotSet Fq θ g =
      (let _ := Classical.propDecidable
       (boseChowlaSet Fq θ).image
         (QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g))) := by
  rfl

variable {Fq} in
/-- Membership in `boseChowlaQuotSet Fq θ g` holds if and only if the coset lifts to an
element of `boseChowlaSet Fq θ`. -/
@[simp, grind =]
theorem mem_boseChowlaQuotSet_iff {θ : Lˣ} {g : ℕ}
    {x : (ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g} :
    x ∈ boseChowlaQuotSet Fq θ g ↔
      ∃ a ∈ boseChowlaSet Fq θ,
        QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g) a = x := by
  simp [boseChowlaQuotSet_def]

private lemma injOn_mk_boseChowlaSet [Fintype Fq] {θ : Lˣ} {k g : ℕ}
    (hk : Module.finrank Fq L = k) (hk2 : 2 ≤ k)
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) (hdvd : g ∣ Fintype.card Fq - 1) :
    (boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1))).InjOn
      (QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g)) := by
  intro a ha b hb hmk
  have hmem : -a + b ∈ boseChowlaSubgroup (Fintype.card L - 1) g := QuotientAddGroup.eq.mp hmk
  have hba : b - a ∈
      (((boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1))) -
          (boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1)))) ∩
        (boseChowlaSubgroup (Fintype.card L - 1) g : Set (ZMod (Fintype.card L - 1)))) :=
    ⟨Set.sub_mem_sub hb ha, by simpa [sub_eq_add_neg, add_comm] using hmem⟩
  rw [boseChowlaSet_sub_inter_subgroup_eq_zero Fq hk hk2 hθ hdvd,
    Set.mem_singleton_iff, sub_eq_zero] at hba
  exact hba.symm

/-- When `Module.finrank Fq L = k` with `2 ≤ k`, `θ` generates `Lˣ`, and
`g ∣ Fintype.card Fq - 1`, `boseChowlaQuotSet Fq θ g` has cardinality `Fintype.card Fq`. -/
theorem card_boseChowlaQuotSet [Fintype Fq] {θ : Lˣ} {k g : ℕ}
    (hk : Module.finrank Fq L = k) (hk2 : 2 ≤ k)
    (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ) (hdvd : g ∣ Fintype.card Fq - 1) :
    (boseChowlaQuotSet Fq θ g).card = Fintype.card Fq := by
  classical
  have hEq : boseChowlaQuotSet Fq θ g =
      (boseChowlaSet Fq θ).image
        (QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g)) := by ext x; simp
  rw [hEq, Finset.card_image_of_injOn (injOn_mk_boseChowlaSet Fq hk hk2 hθ hdvd),
    card_boseChowlaSet Fq hθ (hk ▸ hk2)]

/-- When `Module.finrank Fq L = k`, `θ` generates `Lˣ`, `1 ≤ g`, and
`g ∣ Fintype.card Fq - 1`, `boseChowlaQuotSet Fq θ g` is an additive $B_k[g]$ set in
`(ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g`. -/
theorem isAddSidonOfOrder_boseChowlaQuotSet [Fintype Fq] {θ : Lˣ} {k g : ℕ}
    (hk : Module.finrank Fq L = k) (hθ : ∀ u : Lˣ, u ∈ Subgroup.zpowers θ)
    (hg : 1 ≤ g) (hdvd : g ∣ Fintype.card Fq - 1) :
    Set.IsAddSidonOfOrder
      (boseChowlaQuotSet Fq θ g :
        Set ((ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g)) k g := by
  have hN : 1 ≤ Fintype.card L - 1 := NeZero.one_le
  have hgN : g ∣ Fintype.card L - 1 := by
    refine dvd_trans hdvd ?_
    rw [Module.card_eq_pow_finrank (K := Fq) (V := L), hk]
    exact sub_one_dvd_pow_sub_one (Fintype.card Fq) k
  have hcoe : (boseChowlaQuotSet Fq θ g :
      Set ((ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g)) =
      QuotientAddGroup.mk' (boseChowlaSubgroup (Fintype.card L - 1) g) ''
        (boseChowlaSet Fq θ : Set (ZMod (Fintype.card L - 1))) := by simp [boseChowlaQuotSet_def]
  rw [hcoe]
  exact isAddSidonOfOrder_quotient_mk_image
    (boseChowlaSubgroup (Fintype.card L - 1) g)
    (isAddSidonOfOrder_boseChowlaSet Fq hθ hk)
    (card_boseChowlaSubgroup hN hg hgN).le

end BoseChowlaQuotient

section CyclicQuotientAndIntLift

/-- When `1 ≤ N`, `1 ≤ g`, and `g ∣ N`, the kernel of reduction modulo `N / g` on `ZMod N` is
`boseChowlaSubgroup N g`. -/
theorem ker_castHom_div_eq_boseChowlaSubgroup {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g)
    (hdvd : g ∣ N) :
    ((ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (N / g))).toAddMonoidHom).ker =
      boseChowlaSubgroup N g := by
  have _ : NeZero N := ⟨by omega⟩
  have hpos : 1 ≤ N / g := Nat.div_pos (Nat.le_of_dvd hN hdvd) hg
  have _ : NeZero (N / g) := ⟨by omega⟩
  ext x
  rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    mem_boseChowlaSubgroup_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := (ZMod.natCast_eq_zero_iff x.val (N / g)).mp
      (by simpa [ZMod.natCast_zmod_val] using hx)
    refine ⟨s, ?_⟩
    calc (s : ℤ) • ((N / g : ℕ) : ZMod N)
        = (((N / g) * s : ℕ) : ZMod N) := by rw [natCast_zsmul]; simp [mul_comm]
      _ = x := by rw [← hs, ZMod.natCast_zmod_val]
  · rintro ⟨s, rfl⟩
    rw [map_zsmul, map_natCast, ZMod.natCast_self, zsmul_zero]

/-- Canonical additive isomorphism `(ZMod N) ⧸ boseChowlaSubgroup N g ≃+ ZMod (N / g)` induced by
reduction modulo `N / g` when `1 ≤ N`, `1 ≤ g`, and `g ∣ N`. -/
noncomputable def boseChowlaQuotAddEquiv {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g) (hdvd : g ∣ N) :
    (ZMod N) ⧸ boseChowlaSubgroup N g ≃+ ZMod (N / g) :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (ker_castHom_div_eq_boseChowlaSubgroup hN hg hdvd).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (N / g))).toAddMonoidHom
      (by
        have hpos : 1 ≤ N / g := Nat.div_pos (Nat.le_of_dvd hN hdvd) hg
        have _ : NeZero (N / g) := ⟨by omega⟩
        exact fun y ↦ ⟨(y.val : ZMod N), by simp⟩))

/-- Definitional unfolding of `boseChowlaQuotAddEquiv`. -/
theorem boseChowlaQuotAddEquiv_def {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g) (hdvd : g ∣ N) :
    boseChowlaQuotAddEquiv hN hg hdvd =
      (QuotientAddGroup.quotientAddEquivOfEq
        (ker_castHom_div_eq_boseChowlaSubgroup hN hg hdvd).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective
          (ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (N / g))).toAddMonoidHom
          (by
            have hpos : 1 ≤ N / g := Nat.div_pos (Nat.le_of_dvd hN hdvd) hg
            have _ : NeZero (N / g) := ⟨by omega⟩
            exact fun y ↦ ⟨(y.val : ZMod N), by simp⟩)) := by
  rfl

/-- Applying `boseChowlaQuotAddEquiv` to a coset `(x : _ ⧸ _)` reduces `x` modulo `N / g`. -/
@[simp]
theorem boseChowlaQuotAddEquiv_mk {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g) (hdvd : g ∣ N)
    (x : ZMod N) :
    boseChowlaQuotAddEquiv hN hg hdvd (x : (ZMod N) ⧸ boseChowlaSubgroup N g) =
      ZMod.castHom (Nat.div_dvd_of_dvd hdvd) (ZMod (N / g)) x := by
  rfl

/-- The inverse of `boseChowlaQuotAddEquiv` sends `y : ZMod (N / g)` to the coset of
`(y.val : ZMod N)`. -/
@[simp]
theorem boseChowlaQuotAddEquiv_symm_apply {N g : ℕ} (hN : 1 ≤ N) (hg : 1 ≤ g) (hdvd : g ∣ N)
    (y : ZMod (N / g)) :
    (boseChowlaQuotAddEquiv hN hg hdvd).symm y =
      ((y.val : ZMod N) : (ZMod N) ⧸ boseChowlaSubgroup N g) := by
  have hpos : 1 ≤ N / g := Nat.div_pos (Nat.le_of_dvd hN hdvd) hg
  have _ : NeZero (N / g) := ⟨by omega⟩
  apply (boseChowlaQuotAddEquiv hN hg hdvd).injective
  rw [AddEquiv.apply_symm_apply, boseChowlaQuotAddEquiv_mk, map_natCast, ZMod.natCast_zmod_val]

/-- Any additive $B_k[g]$ subset `B : Finset (ZMod μ)` (with `[NeZero μ]` and `μ ≤ n`) lifts via
`x ↦ (x.val : ℤ) + 1` to an additive $B_k[g]$ subset of `Finset.Icc 1 (n : ℤ)` of the same
cardinality. -/
theorem exists_subset_Icc_isAddSidonOfOrder_of_zmod {μ n k g : ℕ} [NeZero μ]
    (hμn : μ ≤ n) {B : Finset (ZMod μ)}
    (hB : Set.IsAddSidonOfOrder (B : Set (ZMod μ)) k g) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (n : ℤ) ∧ A.card = B.card ∧ Set.IsAddSidonOfOrder (A : Set ℤ) k g := by
  let liftEmb : ZMod μ ↪ ℤ :=
    ⟨fun x ↦ (x.val : ℤ) + 1,
      fun x y (h : (x.val : ℤ) + 1 = (y.val : ℤ) + 1) ↦ ZMod.val_injective μ (by omega)⟩
  let A : Finset ℤ := B.map liftEmb
  refine ⟨A, ?_, Finset.card_map liftEmb, ?_⟩
  · intro z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
    rw [Finset.mem_Icc]
    have hlt : x.val < μ := x.val_lt
    change 1 ≤ (x.val : ℤ) + 1 ∧ (x.val : ℤ) + 1 ≤ (n : ℤ)
    omega
  · let φ : ℤ →+ ZMod μ := Int.castAddHom (ZMod μ)
    have hφ_lift : ∀ x : ZMod μ, φ (liftEmb x) = x + 1 := fun x ↦ by simp [φ, liftEmb]
    have hinj : (A : Set ℤ).InjOn φ := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₁)
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₂)
      rw [hφ_lift, hφ_lift] at hEq
      rw [add_right_cancel hEq]
    have himg : φ '' (A : Set ℤ) = (· + (1 : ZMod μ)) '' (B : Set (ZMod μ)) := by
      ext y; simp only [A, Finset.coe_map, Set.image_image, hφ_lift]
    refine isAddSidonOfOrder_of_injOn hinj ?_
    rwa [himg, isAddSidonOfOrder_add_right_image_iff]

/-- **Prime-Power $B_k[g]$ Construction in $\{1, \dots, n\}$**: for any `2 ≤ k`, `1 ≤ g`, prime
power `q` with `g ∣ q - 1`, and `(q ^ k - 1) / g ≤ n`, there exists an additive $B_k[g]$ subset
`A ⊆ Finset.Icc 1 (n : ℤ)` of cardinality `q`. -/
theorem exists_subset_Icc_isAddSidonOfOrder_of_isPrimePow
    {k g q n : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hdvd : g ∣ q - 1) (hn : (q ^ k - 1) / g ≤ n) :
    ∃ A : Finset ℤ,
      A ⊆ Finset.Icc 1 (n : ℤ) ∧ A.card = q ∧ Set.IsAddSidonOfOrder (A : Set ℤ) k g := by
  classical
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero k := ⟨by omega⟩
  let Fq := GaloisField p r
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have hcard_Fq : Fintype.card Fq = p ^ r := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr.ne']
  let L := FiniteField.Extension Fq p k
  let _ : Fintype L := Fintype.ofFinite L
  have hfinrank : Module.finrank Fq L = k := FiniteField.finrank_extension Fq p k
  have hcard_L : Fintype.card L = (p ^ r) ^ k := by
    rw [Module.card_eq_pow_finrank (K := Fq) (V := L), hcard_Fq, hfinrank]
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hdvd_Fq : g ∣ Fintype.card Fq - 1 := hcard_Fq.symm ▸ hdvd
  let N := Fintype.card L - 1
  have hN_eq : N = (p ^ r) ^ k - 1 := by simp [N, hcard_L]
  have hN : 1 ≤ N := NeZero.one_le
  have hgN : g ∣ N := hN_eq ▸ dvd_trans hdvd (sub_one_dvd_pow_sub_one (p ^ r) k)
  let e := boseChowlaQuotAddEquiv hN hg hgN
  let B : Finset (ZMod (N / g)) := (boseChowlaQuotSet Fq θ g).map e.toEquiv.toEmbedding
  have hB_card : B.card = p ^ r := by
    rw [Finset.card_map, card_boseChowlaQuotSet Fq hfinrank hk hθ hdvd_Fq, hcard_Fq]
  have hB_sidon : Set.IsAddSidonOfOrder (B : Set (ZMod (N / g))) k g := by
    have hcoe : (B : Set (ZMod (N / g))) =
        e '' (boseChowlaQuotSet Fq θ g :
          Set ((ZMod (Fintype.card L - 1)) ⧸ boseChowlaSubgroup (Fintype.card L - 1) g)) := by
      simp [B]
    rw [hcoe, isAddSidonOfOrder_addEquiv_image_iff]
    exact isAddSidonOfOrder_boseChowlaQuotSet Fq hfinrank hθ hg hdvd_Fq
  have hμ_pos : 1 ≤ N / g := Nat.div_pos (Nat.le_of_dvd hN hgN) hg
  have _ : NeZero (N / g) := ⟨by omega⟩
  obtain ⟨A, hAIcc, hAcard, hAsidon⟩ :=
    exists_subset_Icc_isAddSidonOfOrder_of_zmod (hN_eq ▸ hn : N / g ≤ n) hB_sidon
  exact ⟨A, hAIcc, hAcard.trans hB_card, hAsidon⟩

end CyclicQuotientAndIntLift

end Papers.arxiv_2105_03706
