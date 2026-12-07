module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Bordg, Lawrence Paulson, Wenda Li,
   "Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types",
   arXiv:2104.09366, https://arxiv.org/abs/2104.09366, DOI:
   https://doi.org/10.1080/10586458.2022.2062073. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09366.CarrierAlgebra
public import Papers.arxiv_2104_09366.Topology

/-!
# Explicit-Carrier Presheaves and Sheaves of Rings, Morphisms, Induced and Direct Image Sheaves

This module formalizes presheaves and sheaves of (not necessarily commutative) rings, their
morphisms and isomorphisms, induced sheaves on open subsets, and direct image sheaves along
continuous maps from Section 3 (*Sheaves of Rings*) of Anthony Bordg, Lawrence Paulson, and
Wenda Li, *Simple Type Theory is not too Simple: Grothendieck's Schemes without Dependent Types*
(`arXiv:2104.09366v3`).

## Main declarations

- `IsPresheafOfRings`, `IsPresheafHom`, `IsPresheafIso`: explicit-carrier presheaves of rings and
  their morphisms and isomorphisms.
- `IsSheafOfRings`, `IsSheafHom`, `IsSheafIso`: sheaves of rings with universe-polymorphic
  `IsSheafOfRings.locality_of_cover`, `IsSheafOfRings.glueing_of_cover`,
  `IsSheafOfRings.eq_of_res_eq_of_cover`, and `IsSheafOfRings.existsUnique_glue`.
- `indSheaf`, `indRingMorphisms`, `indSheaf_isSheaf`, `indSheaf_self_isSheafIso`: restriction of
  a sheaf to an open subset.
- `imSheaf`, `imSheafMorphisms`, `imSheaf_isSheaf`, `imSheaf_id_isSheafIso`: direct image of a
  sheaf along a continuous map.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`:
  - `locale presheaf_of_rings` and `is_ring_from_is_homomorphism` (lines 401–459):
    `IsPresheafOfRings`, `IsPresheafOfRings.isRing_of_isOpen`.
  - `locale morphism_presheaves_of_rings`, `comp_of_presheaves`, identity-morphism remark, and
    `locale iso_presheaves_of_rings` (lines 467–536):
    `IsPresheafHom`, `IsPresheafHom.comp`, `IsPresheafHom.id`, `IsPresheafIso`.
  - `locale sheaf_of_rings`, `locale morphism_sheaves_of_rings`, and `iso_sheaves_of_rings`
    (lines 540–568, 1186):
    `IsSheafOfRings`, `IsSheafHom`, `IsSheafIso`.
  - `locale ind_sheaf` and `ind_sheaf_is_sheaf` (lines 570–604):
    `indSheaf`, `indSheaf_isSheaf`.
  - `locale im_sheaf` and `im_sheaf_is_sheaf` (lines 607–637):
    `imSheaf`, `imSheaf_isSheaf`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w z

/-! ### Presheaves of rings -/

/-- Explicit-carrier presheaf of (possibly non-commutative) rings on `(S, isOpen)`, where each
open subset `U` carries a ring `(ℱ U, addStr U, mulStr U, zeroStr U, oneStr U)` and each
inclusion `V ⊆ U` of open subsets has a restriction ring homomorphism `ρ U V`. -/
def IsPresheafOfRings {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) : Prop :=
  IsTopSpace S isOpen ∧
    (∀ ⦃U V : Set α⦄, isOpen U → isOpen V → V ⊆ U →
      IsRingHom (ρ U V)
        (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        (ℱ V) (addStr V) (mulStr V) (zeroStr V) (oneStr V)) ∧
    ℱ ∅ = {b} ∧
    (∀ ⦃U : Set α⦄, isOpen U → ∀ ⦃x : β⦄, x ∈ ℱ U → ρ U U x = x) ∧
    (∀ ⦃U V W : Set α⦄ ⦃x : β⦄,
      isOpen U → isOpen V → isOpen W → V ⊆ U → W ⊆ V → x ∈ ℱ U →
        ρ U W x = ρ V W (ρ U V x))

/-- Definitional unfolding of `IsPresheafOfRings`. -/
theorem isPresheafOfRings_def {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) :
    IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr =
      (IsTopSpace S isOpen ∧
        (∀ ⦃U V : Set α⦄, isOpen U → isOpen V → V ⊆ U →
          IsRingHom (ρ U V)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ V) (addStr V) (mulStr V) (zeroStr V) (oneStr V)) ∧
        ℱ ∅ = {b} ∧
        (∀ ⦃U : Set α⦄, isOpen U → ∀ ⦃x : β⦄, x ∈ ℱ U → ρ U U x = x) ∧
        (∀ ⦃U V W : Set α⦄ ⦃x : β⦄,
          isOpen U → isOpen V → isOpen W → V ⊆ U → W ⊆ V → x ∈ ℱ U →
            ρ U W x = ρ V W (ρ U V x))) :=
  rfl

/-- Logical characterization of `IsPresheafOfRings`. -/
@[simp, grind =]
theorem isPresheafOfRings_iff {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) :
    IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr ↔
      IsTopSpace S isOpen ∧
        (∀ ⦃U V : Set α⦄, isOpen U → isOpen V → V ⊆ U →
          IsRingHom (ρ U V)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ V) (addStr V) (mulStr V) (zeroStr V) (oneStr V)) ∧
        ℱ ∅ = {b} ∧
        (∀ ⦃U : Set α⦄, isOpen U → ∀ ⦃x : β⦄, x ∈ ℱ U → ρ U U x = x) ∧
        (∀ ⦃U V W : Set α⦄ ⦃x : β⦄,
          isOpen U → isOpen V → isOpen W → V ⊆ U → W ⊆ V → x ∈ ℱ U →
            ρ U W x = ρ V W (ρ U V x)) :=
  Iff.rfl

section PresheafAPI

variable {α : Type u} {β : Type v}
  {S U V W : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}

/-- Underlying topological space `IsTopSpace S isOpen` of a presheaf of rings. -/
theorem IsPresheafOfRings.isTopSpace
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsTopSpace S isOpen :=
  h.1

/-- Restriction map `ρ U V` is a carrier-set ring homomorphism for open `V ⊆ U`. -/
theorem IsPresheafOfRings.isRingHom_res
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) (hV : isOpen V) (hVU : V ⊆ U) :
    IsRingHom (ρ U V)
      (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
      (ℱ V) (addStr V) (mulStr V) (zeroStr V) (oneStr V) :=
  h.2.1 hU hV hVU

/-- Empty open set carrier equality `ℱ ∅ = {b}`. -/
theorem IsPresheafOfRings.empty_eq
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    ℱ ∅ = {b} :=
  h.2.2.1

/-- Identity restriction law `ρ U U x = x` for `x ∈ ℱ U`. -/
theorem IsPresheafOfRings.res_id
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) {x : β} (hx : x ∈ ℱ U) :
    ρ U U x = x :=
  h.2.2.2.1 hU hx

/-- Functoriality of restriction `ρ U W x = ρ V W (ρ U V x)` for open `W ⊆ V ⊆ U`. -/
theorem IsPresheafOfRings.res_comp
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) (hV : isOpen V) (hW : isOpen W) (hVU : V ⊆ U) (hWV : W ⊆ V)
    {x : β} (hx : x ∈ ℱ U) :
    ρ U W x = ρ V W (ρ U V x) :=
  h.2.2.2.2 hU hV hW hVU hWV hx

/-- For every open set `U`, `ℱ U` with its ring operations is a carrier-set ring
(`is_ring_from_is_homomorphism`, `article.tex` lines 455–459). -/
theorem IsPresheafOfRings.isRing_of_isOpen
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) :
    IsRing (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U) := by
  have hhom := h.isRingHom_res hU hU Set.Subset.rfl
  rw [isRingHom_def] at hhom
  exact hhom.1

/-- Restricting a section `x ∈ ℱ U` to an open subset `V ⊆ U` lands in `ℱ V`. -/
theorem IsPresheafOfRings.res_mem
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) (hV : isOpen V) (hVU : V ⊆ U) {x : β} (hx : x ∈ ℱ U) :
    ρ U V x ∈ ℱ V := by
  have hhom := h.isRingHom_res hU hV hVU
  rw [isRingHom_def] at hhom
  exact hhom.2.2.1 hx

/-- The additive identity on `ℱ ∅` equals `b`. -/
theorem IsPresheafOfRings.zeroStr_empty_eq
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    zeroStr ∅ = b := by
  have hR := h.isRing_of_isOpen h.isTopSpace.isOpen_empty
  rw [isRing_def, isAddAbGroup_def] at hR
  have hz : zeroStr ∅ ∈ ℱ ∅ := hR.1.1
  rw [h.empty_eq] at hz
  exact hz

/-- The multiplicative identity on `ℱ ∅` equals `b`. -/
theorem IsPresheafOfRings.oneStr_empty_eq
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    oneStr ∅ = b := by
  have hR := h.isRing_of_isOpen h.isTopSpace.isOpen_empty
  rw [isRing_def, isMonoid_def] at hR
  have ho : oneStr ∅ ∈ ℱ ∅ := hR.2.1.1
  rw [h.empty_eq] at ho
  exact ho

/-- Restricting any section `x ∈ ℱ U` over an open set `U` to `∅` yields `b`. -/
theorem IsPresheafOfRings.res_to_empty
    (h : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hU : isOpen U) {x : β} (hx : x ∈ ℱ U) :
    ρ U ∅ x = b := by
  have hmem := h.res_mem hU h.isTopSpace.isOpen_empty (Set.empty_subset U) hx
  rw [h.empty_eq] at hmem
  exact hmem

end PresheafAPI

/-! ### Morphisms and isomorphisms of presheaves of rings -/

/-- Morphism of presheaves of rings `famMorphisms : Set α → β → γ` on `(X, isOpen)`, consisting
of a ring homomorphism `famMorphisms U : ℱ U → ℱ' U` for every open `U` commuting with the
restriction maps (`locale morphism_presheaves_of_rings`, `article.tex` lines 479–499). -/
def IsPresheafHom {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) : Prop :=
  IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
    IsPresheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
    (∀ ⦃U : Set α⦄, isOpen U →
      IsRingHom (famMorphisms U)
        (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U)) ∧
    (∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      isOpen U → isOpen V → V ⊆ U → x ∈ ℱ U →
        ρ' U V (famMorphisms U x) = famMorphisms V (ρ U V x))

/-- Definitional unfolding of `IsPresheafHom`. -/
theorem isPresheafHom_def {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms =
      (IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsPresheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        (∀ ⦃U : Set α⦄, isOpen U →
          IsRingHom (famMorphisms U)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U)) ∧
        (∀ ⦃U V : Set α⦄ ⦃x : β⦄,
          isOpen U → isOpen V → V ⊆ U → x ∈ ℱ U →
            ρ' U V (famMorphisms U x) = famMorphisms V (ρ U V x))) :=
  rfl

/-- Logical characterization of `IsPresheafHom`. -/
@[simp, grind =]
theorem isPresheafHom_iff {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ↔
      IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsPresheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        (∀ ⦃U : Set α⦄, isOpen U →
          IsRingHom (famMorphisms U)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U)) ∧
        (∀ ⦃U V : Set α⦄ ⦃x : β⦄,
          isOpen U → isOpen V → V ⊆ U → x ∈ ℱ U →
            ρ' U V (famMorphisms U x) = famMorphisms V (ρ U V x)) :=
  Iff.rfl

/-- Isomorphism of presheaves of rings on `(X, isOpen)` (`locale iso_presheaves_of_rings`,
`article.tex` lines 529–536). -/
def IsPresheafIso {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) : Prop :=
  IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ∧
    ∃ ψ : Set α → γ → β,
      IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
        ℱ ρ b addStr mulStr zeroStr oneStr ψ ∧
      (∀ ⦃U : Set α⦄, isOpen U →
        (∀ x ∈ ℱ' U, famMorphisms U (ψ U x) = x) ∧
        (∀ x ∈ ℱ U, ψ U (famMorphisms U x) = x))

/-- Definitional unfolding of `IsPresheafIso`. -/
theorem isPresheafIso_def {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms =
      (IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ∧
        ∃ ψ : Set α → γ → β,
          IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
            ℱ ρ b addStr mulStr zeroStr oneStr ψ ∧
          (∀ ⦃U : Set α⦄, isOpen U →
            (∀ x ∈ ℱ' U, famMorphisms U (ψ U x) = x) ∧
            (∀ x ∈ ℱ U, ψ U (famMorphisms U x) = x))) :=
  rfl

/-- Logical characterization of `IsPresheafIso`. -/
@[simp, grind =]
theorem isPresheafIso_iff {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ↔
      IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ∧
        ∃ ψ : Set α → γ → β,
          IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
            ℱ ρ b addStr mulStr zeroStr oneStr ψ ∧
          (∀ ⦃U : Set α⦄, isOpen U →
            (∀ x ∈ ℱ' U, famMorphisms U (ψ U x) = x) ∧
            (∀ x ∈ ℱ U, ψ U (famMorphisms U x) = x)) :=
  Iff.rfl

section PresheafHomAPI

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
  {X U V : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
  {ℱ' : Set α → Set γ} {ρ' : Set α → Set α → γ → γ} {b' : γ}
  {addStr' mulStr' : Set α → γ → γ → γ} {zeroStr' oneStr' : Set α → γ}
  {ℱ'' : Set α → Set δ} {ρ'' : Set α → Set α → δ → δ} {b'' : δ}
  {addStr'' mulStr'' : Set α → δ → δ → δ} {zeroStr'' oneStr'' : Set α → δ}
  {φ φ₁ : Set α → β → γ} {φ' : Set α → γ → δ}

/-- Source presheaf projection from `IsPresheafHom`. -/
theorem IsPresheafHom.source
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr :=
  h.1

/-- Target presheaf projection from `IsPresheafHom`. -/
theorem IsPresheafHom.target
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' :=
  h.2.1

/-- Component ring homomorphism projection from `IsPresheafHom`. -/
theorem IsPresheafHom.isRingHom
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) (hU : isOpen U) :
    IsRingHom (φ U)
      (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
      (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U) :=
  h.2.2.1 hU

/-- Naturality (commuting diagram with restrictions) from `IsPresheafHom`. -/
theorem IsPresheafHom.comm
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ)
    (hU : isOpen U) (hV : isOpen V) (hVU : V ⊆ U) {x : β} (hx : x ∈ ℱ U) :
    ρ' U V (φ U x) = φ V (ρ U V x) :=
  h.2.2.2 hU hV hVU hx

/-- Congruence of presheaf morphisms on open-set carriers. -/
theorem IsPresheafHom.congr
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ)
    (heq : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ U, φ₁ U x = φ U x) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ₁ := by
  refine ⟨h.source, h.target, fun U hU ↦ (h.isRingHom hU).congr (heq hU), ?_⟩
  intro U V x hU hV hVU hx
  rw [heq hU x hx, heq hV _ (h.source.res_mem hU hV hVU hx), h.comm hU hV hVU hx]

/-- Identity morphism of a presheaf of rings (`article.tex` line 524). -/
theorem IsPresheafHom.id
    (h : IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ ρ b addStr mulStr zeroStr oneStr (fun _ ↦ _root_.id) :=
  ⟨h, h, fun _ hU ↦ IsRingHom.id (h.isRing_of_isOpen hU), fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- Composition of presheaf morphisms (`comp_of_presheaves`, `article.tex` lines 510–520). -/
theorem IsPresheafHom.comp
    (h' : IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' φ')
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' (fun U ↦ φ' U ∘ φ U) := by
  refine ⟨h.source, h'.target, fun U hU ↦ (h'.isRingHom hU).comp (h.isRingHom hU), ?_⟩
  intro U V x hU hV hVU hx
  have hhom := h.isRingHom hU
  rw [isRingHom_def] at hhom
  simp only [Function.comp_apply]
  rw [h'.comm hU hV hVU (hhom.2.2.1 hx), h.comm hU hV hVU hx]

/-- Composition of presheaf morphisms using explicit domain restriction to `ℱ U`
(`article.tex` line 519). -/
theorem IsPresheafHom.comp_restrict
    (h' : IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' φ')
    (h : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) (dflt : δ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr''
      (fun U x ↦ @ite δ (x ∈ ℱ U) (Classical.propDecidable _) (φ' U (φ U x)) dflt) := by
  refine (h'.comp h).congr fun U _ x hx ↦ ?_
  simp only [hx, ↓reduceIte, Function.comp_apply]

/-- Underlying presheaf morphism of a presheaf isomorphism. -/
theorem IsPresheafIso.isPresheafHom
    (h : IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ :=
  h.1

/-- Identity presheaf isomorphism. -/
theorem IsPresheafIso.id
    (h : IsPresheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ ρ b addStr mulStr zeroStr oneStr (fun _ ↦ _root_.id) :=
  ⟨IsPresheafHom.id h, fun _ ↦ _root_.id, IsPresheafHom.id h,
    fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- Any two-sided inverse presheaf morphism gives an `IsPresheafIso` in the reverse direction. -/
theorem IsPresheafIso.symm_of_inv {ψ : Set α → γ → β}
    (hφ : IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ)
    (hψ : IsPresheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ ρ b addStr mulStr zeroStr oneStr ψ)
    (hright : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ' U, φ U (ψ U x) = x)
    (hleft : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ U, ψ U (φ U x) = x) :
    IsPresheafIso X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ ρ b addStr mulStr zeroStr oneStr ψ :=
  ⟨hψ, φ, hφ, fun _ hU ↦ ⟨hleft hU, hright hU⟩⟩

/-- Composition of presheaf isomorphisms. -/
theorem IsPresheafIso.comp
    (h' : IsPresheafIso X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' φ')
    (h : IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' (fun U ↦ φ' U ∘ φ U) := by
  rcases h with ⟨hφ, ψ, hψ, hinv⟩
  rcases h' with ⟨hφ', ψ', hψ', hinv'⟩
  refine ⟨hφ'.comp hφ, fun U ↦ ψ U ∘ ψ' U, hψ.comp hψ', fun U hU ↦ ⟨?_, ?_⟩⟩
  · intro z hz
    have hmem : ψ' U z ∈ ℱ' U := by
      have hhom := hψ'.isRingHom hU
      rw [isRingHom_def] at hhom
      exact hhom.2.2.1 hz
    simp only [Function.comp_apply]
    rw [(hinv hU).1 _ hmem, (hinv' hU).1 z hz]
  · intro x hx
    have hmem : φ U x ∈ ℱ' U := by
      have hhom := hφ.isRingHom hU
      rw [isRingHom_def] at hhom
      exact hhom.2.2.1 hx
    simp only [Function.comp_apply]
    rw [(hinv' hU).2 _ hmem, (hinv hU).2 x hx]

/-- A presheaf morphism is an isomorphism of presheaves iff each open-set component `φ U` is a
carrier-set ring isomorphism `IsRingIso`. -/
theorem isPresheafIso_iff_forall_isRingIso :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ ↔
      IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ ∧
        ∀ ⦃U : Set α⦄, isOpen U →
          IsRingIso (φ U)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U) := by
  constructor
  · rintro ⟨hφ, ψ, hψ, hinv⟩
    refine ⟨hφ, fun U hU ↦ ?_⟩
    rw [isRingIso_def]
    exact ⟨hφ.isRingHom hU, ψ U, hψ.isRingHom hU, (hinv hU).2, (hinv hU).1⟩
  · rintro ⟨hφ, hiso⟩
    classical
    have hex_inv : ∀ U, isOpen U →
        ∃ ξ : γ → β,
          IsRingHom ξ
            (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U) ∧
          (∀ x ∈ ℱ U, ξ (φ U x) = x) ∧ (∀ y ∈ ℱ' U, φ U (ξ y) = y) := by
      intro U hU
      have h := hiso hU
      rw [isRingIso_def] at h
      exact h.2
    let ψ : Set α → γ → β := fun U y ↦
      if hU : isOpen U then (hex_inv U hU).choose y else b
    have hψ_spec : ∀ {U : Set α} (hU : isOpen U),
        IsRingHom (ψ U)
          (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U)
          (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U) ∧
        (∀ x ∈ ℱ U, ψ U (φ U x) = x) ∧ (∀ y ∈ ℱ' U, φ U (ψ U y) = y) := by
      intro U hU
      have hψ_eq : ψ U = (hex_inv U hU).choose := by
        funext y
        exact dite_eq_left_of_eq_true (eq_true hU)
      rw [hψ_eq]
      exact (hex_inv U hU).choose_spec
    refine ⟨hφ, ψ, ⟨hφ.target, hφ.source, fun U hU ↦ (hψ_spec hU).1, ?_⟩,
      fun U hU ↦ ⟨(hψ_spec hU).2.2, (hψ_spec hU).2.1⟩⟩
    intro U V y hU hV hVU hy
    have hψV_mem : ψ V (ρ' U V y) ∈ ℱ V := by
      have hhom := (hψ_spec hV).1
      rw [isRingHom_def] at hhom
      exact hhom.2.2.1 (hφ.target.res_mem hU hV hVU hy)
    have hψU_mem : ψ U y ∈ ℱ U := by
      have hhom := (hψ_spec hU).1
      rw [isRingHom_def] at hhom
      exact hhom.2.2.1 hy
    have hres_mem : ρ U V (ψ U y) ∈ ℱ V := hφ.source.res_mem hU hV hVU hψU_mem
    have hcalc : φ V (ρ U V (ψ U y)) = ρ' U V y := by
      calc φ V (ρ U V (ψ U y))
          = ρ' U V (φ U (ψ U y)) := (hφ.comm hU hV hVU hψU_mem).symm
        _ = ρ' U V y := by rw [(hψ_spec hU).2.2 y hy]
    calc ρ U V (ψ U y)
        = ψ V (φ V (ρ U V (ψ U y))) := ((hψ_spec hV).2.1 _ hres_mem).symm
      _ = ψ V (ρ' U V y) := by rw [hcalc]

end PresheafHomAPI

/-! ### Sheaves of rings, universe-polymorphic covers, and morphisms -/

/-- Explicit-carrier sheaf of (possibly non-commutative) rings on `(S, isOpen)`, strengthening
`IsPresheafOfRings` with locality and glueing along open covers (`locale sheaf_of_rings`,
`article.tex` lines 552–562). -/
def IsSheafOfRings {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) : Prop :=
  IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
    (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : β⦄,
      IsOpenCoverOfOpenSubset S isOpen U I V →
      (∀ i ∈ I, V i ⊆ U) → s ∈ ℱ U →
      (∀ i ∈ I, ρ U (V i) s = zeroStr (V i)) → s = zeroStr U) ∧
    (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : ι → β⦄,
      IsOpenCoverOfOpenSubset S isOpen U I V →
      (∀ i ∈ I, V i ⊆ U ∧ s i ∈ ℱ (V i)) →
      (∀ i ∈ I, ∀ j ∈ I, ρ (V i) (V i ∩ V j) (s i) = ρ (V j) (V i ∩ V j) (s j)) →
      ∃ t ∈ ℱ U, ∀ i ∈ I, ρ U (V i) t = s i)

/-- Definitional unfolding of `IsSheafOfRings`. -/
theorem isSheafOfRings_def {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) :
    IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr =
      (IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : β⦄,
          IsOpenCoverOfOpenSubset S isOpen U I V →
          (∀ i ∈ I, V i ⊆ U) → s ∈ ℱ U →
          (∀ i ∈ I, ρ U (V i) s = zeroStr (V i)) → s = zeroStr U) ∧
        (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : ι → β⦄,
          IsOpenCoverOfOpenSubset S isOpen U I V →
          (∀ i ∈ I, V i ⊆ U ∧ s i ∈ ℱ (V i)) →
          (∀ i ∈ I, ∀ j ∈ I, ρ (V i) (V i ∩ V j) (s i) = ρ (V j) (V i ∩ V j) (s j)) →
          ∃ t ∈ ℱ U, ∀ i ∈ I, ρ U (V i) t = s i)) :=
  rfl

/-- Logical characterization of `IsSheafOfRings`. -/
@[simp, grind =]
theorem isSheafOfRings_iff {α : Type u} {β : Type v}
    (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β)
    (zeroStr oneStr : Set α → β) :
    IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr ↔
      IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : β⦄,
          IsOpenCoverOfOpenSubset S isOpen U I V →
          (∀ i ∈ I, V i ⊆ U) → s ∈ ℱ U →
          (∀ i ∈ I, ρ U (V i) s = zeroStr (V i)) → s = zeroStr U) ∧
        (∀ ⦃ι : Type u⦄ ⦃U : Set α⦄ ⦃I : Set ι⦄ ⦃V : ι → Set α⦄ ⦃s : ι → β⦄,
          IsOpenCoverOfOpenSubset S isOpen U I V →
          (∀ i ∈ I, V i ⊆ U ∧ s i ∈ ℱ (V i)) →
          (∀ i ∈ I, ∀ j ∈ I, ρ (V i) (V i ∩ V j) (s i) = ρ (V j) (V i ∩ V j) (s j)) →
          ∃ t ∈ ℱ U, ∀ i ∈ I, ρ U (V i) t = s i) :=
  Iff.rfl

/-- Morphism of sheaves of rings on `(X, isOpen)` (`locale morphism_sheaves_of_rings`,
`article.tex` line 567). -/
def IsSheafHom {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) : Prop :=
  IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
    IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms

/-- Definitional unfolding of `IsSheafHom`. -/
theorem isSheafHom_def {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms =
      (IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms) :=
  rfl

/-- Logical characterization of `IsSheafHom`. -/
@[simp, grind =]
theorem isSheafHom_iff {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ↔
      IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms :=
  Iff.rfl

/-- Isomorphism of sheaves of rings on `(X, isOpen)` (`iso_sheaves_of_rings`,
`article.tex` line 1186). -/
def IsSheafIso {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) : Prop :=
  IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
    IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms

/-- Definitional unfolding of `IsSheafIso`. -/
theorem isSheafIso_def {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms =
      (IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms) :=
  rfl

/-- Logical characterization of `IsSheafIso`. -/
@[simp, grind =]
theorem isSheafIso_iff {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β)
    (ℱ' : Set α → Set γ) (ρ' : Set α → Set α → γ → γ) (b' : γ)
    (addStr' mulStr' : Set α → γ → γ → γ) (zeroStr' oneStr' : Set α → γ)
    (famMorphisms : Set α → β → γ) :
    IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms ↔
      IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr ∧
        IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' ∧
        IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' famMorphisms :=
  Iff.rfl

section SheafAPI

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
  {S X : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
  {ℱ' : Set α → Set γ} {ρ' : Set α → Set α → γ → γ} {b' : γ}
  {addStr' mulStr' : Set α → γ → γ → γ} {zeroStr' oneStr' : Set α → γ}
  {ℱ'' : Set α → Set δ} {ρ'' : Set α → Set α → δ → δ} {b'' : δ}
  {addStr'' mulStr'' : Set α → δ → δ → δ} {zeroStr'' oneStr'' : Set α → δ}
  {φ φ₁ : Set α → β → γ} {φ' : Set α → γ → δ}

/-- Underlying `IsPresheafOfRings` from `IsSheafOfRings`. -/
theorem IsSheafOfRings.isPresheafOfRings
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr :=
  h.1

/-- Underlying `IsTopSpace S isOpen` from `IsSheafOfRings`. -/
theorem IsSheafOfRings.isTopSpace
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsTopSpace S isOpen :=
  h.1.isTopSpace

/-- Universe-polymorphic locality of a sheaf of rings over any open cover `(I, V)` indexed by an
arbitrary type `ι : Type z` (`Set.image` reindexing onto `Set α`). -/
theorem IsSheafOfRings.locality_of_cover {ι : Type z}
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U : Set α} {I : Set ι} {V : ι → Set α} {s : β}
    (hcov : IsOpenCoverOfOpenSubset S isOpen U I V)
    (hsub : ∀ i ∈ I, V i ⊆ U) (hs : s ∈ ℱ U)
    (hzero : ∀ i ∈ I, ρ U (V i) s = zeroStr (V i)) :
    s = zeroStr U := by
  refine h.2.1 hcov.image ?_ hs ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact hsub i hi
  · rintro _ ⟨i, hi, rfl⟩
    exact hzero i hi

/-- Universe-polymorphic glueing of compatible sections over any open cover `(I, V)` indexed by an
arbitrary type `ι : Type z` (`Set.image` reindexing onto `Set α`). -/
theorem IsSheafOfRings.glueing_of_cover {ι : Type z}
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U : Set α} {I : Set ι} {V : ι → Set α} {s : ι → β}
    (hcov : IsOpenCoverOfOpenSubset S isOpen U I V)
    (hmem : ∀ i ∈ I, V i ⊆ U ∧ s i ∈ ℱ (V i))
    (hcompat : ∀ i ∈ I, ∀ j ∈ I,
      ρ (V i) (V i ∩ V j) (s i) = ρ (V j) (V i ∩ V j) (s j)) :
    ∃ t ∈ ℱ U, ∀ i ∈ I, ρ U (V i) t = s i := by
  classical
  let sImg : Set α → β := fun W ↦
    if hW : ∃ i ∈ I, V i = W then s hW.choose else b
  have hsImg_eq : ∀ {i : ι} (hi : i ∈ I), sImg (V i) = s i := by
    intro i hi
    have hex : ∃ j ∈ I, V j = V i := ⟨i, hi, rfl⟩
    have heq : sImg (V i) = s hex.choose := dite_eq_left_of_eq_true (eq_true hex)
    rw [heq]
    have hjI : hex.choose ∈ I := hex.choose_spec.1
    have hjV : V hex.choose = V i := hex.choose_spec.2
    have hcomp := hcompat hex.choose hjI i hi
    have hinter_j : V hex.choose ∩ V i = V hex.choose := by
      rw [hjV, Set.inter_self]
    have hinter_i : V hex.choose ∩ V i = V i := by
      rw [hjV, Set.inter_self]
    have hL : ρ (V hex.choose) (V hex.choose ∩ V i) (s hex.choose) = s hex.choose := by
      rw [hinter_j]
      exact h.isPresheafOfRings.res_id (hcov.isOpen_cover hjI) (hmem _ hjI).2
    have hR : ρ (V i) (V hex.choose ∩ V i) (s i) = s i := by
      rw [hinter_i]
      exact h.isPresheafOfRings.res_id (hcov.isOpen_cover hi) (hmem i hi).2
    rw [hL, hR] at hcomp
    exact hcomp
  obtain ⟨t, htU, htres⟩ := h.2.2 hcov.image
    (by
      rintro W ⟨i, hi, rfl⟩
      exact ⟨(hmem i hi).1, by change sImg (V i) ∈ ℱ (V i); rw [hsImg_eq hi]; exact (hmem i hi).2⟩)
    (by
      rintro W₁ ⟨i, hi, rfl⟩ W₂ ⟨j, hj, rfl⟩
      change ρ (V i) (V i ∩ V j) (sImg (V i)) = ρ (V j) (V i ∩ V j) (sImg (V j))
      rw [hsImg_eq hi, hsImg_eq hj]
      exact hcompat i hi j hj)
  refine ⟨t, htU, fun i hi ↦ ?_⟩
  have hti := htres (V i) ⟨i, hi, rfl⟩
  change ρ U (V i) t = sImg (V i) at hti
  rwa [hsImg_eq hi] at hti

/-- Two sections over `U` agreeing on every member of an open cover `(I, V)` of `U` are equal. -/
theorem IsSheafOfRings.eq_of_res_eq_of_cover {ι : Type z}
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U : Set α} {I : Set ι} {V : ι → Set α} {s t : β}
    (hcov : IsOpenCoverOfOpenSubset S isOpen U I V)
    (hsub : ∀ i ∈ I, V i ⊆ U) (hs : s ∈ ℱ U) (ht : t ∈ ℱ U)
    (heq : ∀ i ∈ I, ρ U (V i) s = ρ U (V i) t) :
    s = t := by
  have hRU := h.isPresheafOfRings.isRing_of_isOpen hcov.isOpen_subset
  have hdiff_zero : subOn (ℱ U) (addStr U) (zeroStr U) s t = zeroStr U := by
    refine h.locality_of_cover hcov hsub
      (hRU.1.2.1 hs (hRU.negOn_mem_of_mem ht)) ?_
    intro i hi
    have hhom := h.isPresheafOfRings.isRingHom_res hcov.isOpen_subset
      (hcov.isOpen_cover hi) (hsub i hi)
    rw [hhom.map_subOn hs ht, heq i hi]
    exact (h.isPresheafOfRings.isRing_of_isOpen (hcov.isOpen_cover hi)).subOn_self
      (h.isPresheafOfRings.res_mem hcov.isOpen_subset (hcov.isOpen_cover hi) (hsub i hi) ht)
  exact (hRU.subOn_eq_zero_iff hs ht).mp hdiff_zero

/-- Unique glueing of compatible sections on a sheaf of rings: there exists a unique section
`t ∈ ℱ U` restricting to `s i` on each `V i`. -/
theorem IsSheafOfRings.existsUnique_glue {ι : Type z}
    (h : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U : Set α} {I : Set ι} {V : ι → Set α} {s : ι → β}
    (hcov : IsOpenCoverOfOpenSubset S isOpen U I V)
    (hmem : ∀ i ∈ I, V i ⊆ U ∧ s i ∈ ℱ (V i))
    (hcompat : ∀ i ∈ I, ∀ j ∈ I,
      ρ (V i) (V i ∩ V j) (s i) = ρ (V j) (V i ∩ V j) (s j)) :
    ∃! t : β, t ∈ ℱ U ∧ ∀ i ∈ I, ρ U (V i) t = s i := by
  obtain ⟨t, htU, htres⟩ := h.glueing_of_cover hcov hmem hcompat
  refine ⟨t, ⟨htU, htres⟩, ?_⟩
  rintro t' ⟨ht'U, ht'res⟩
  exact h.eq_of_res_eq_of_cover hcov (fun i hi ↦ (hmem i hi).1) ht'U htU
    fun i hi ↦ (ht'res i hi).trans (htres i hi).symm

/-- Source sheaf projection from `IsSheafHom`. -/
theorem IsSheafHom.source
    (h : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr :=
  h.1

/-- Target sheaf projection from `IsSheafHom`. -/
theorem IsSheafHom.target
    (h : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' :=
  h.2.1

/-- Underlying presheaf morphism from `IsSheafHom`. -/
theorem IsSheafHom.isPresheafHom
    (h : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ :=
  h.2.2

/-- Congruence of sheaf morphisms on open-set carriers. -/
theorem IsSheafHom.congr
    (h : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ)
    (heq : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ U, φ₁ U x = φ U x) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ₁ :=
  ⟨h.source, h.target, h.isPresheafHom.congr heq⟩

/-- Identity sheaf morphism. -/
theorem IsSheafHom.id
    (h : IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ ρ b addStr mulStr zeroStr oneStr (fun _ ↦ _root_.id) :=
  ⟨h, h, IsPresheafHom.id h.isPresheafOfRings⟩

/-- Composition of sheaf morphisms. -/
theorem IsSheafHom.comp
    (h' : IsSheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' φ')
    (h : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' (fun U ↦ φ' U ∘ φ U) :=
  ⟨h.source, h'.target, h'.isPresheafHom.comp h.isPresheafHom⟩

/-- Source sheaf projection from `IsSheafIso`. -/
theorem IsSheafIso.source
    (h : IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr :=
  h.1

/-- Target sheaf projection from `IsSheafIso`. -/
theorem IsSheafIso.target
    (h : IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafOfRings X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' :=
  h.2.1

/-- Underlying presheaf isomorphism from `IsSheafIso`. -/
theorem IsSheafIso.isPresheafIso
    (h : IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsPresheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ :=
  h.2.2

/-- Underlying sheaf morphism from `IsSheafIso`. -/
theorem IsSheafIso.isSheafHom
    (h : IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ :=
  ⟨h.source, h.target, h.isPresheafIso.isPresheafHom⟩

/-- Identity sheaf isomorphism. -/
theorem IsSheafIso.id
    (h : IsSheafOfRings X isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ ρ b addStr mulStr zeroStr oneStr (fun _ ↦ _root_.id) :=
  ⟨h, h, IsPresheafIso.id h.isPresheafOfRings⟩

/-- Any two-sided inverse sheaf morphism gives an `IsSheafIso` in the reverse direction. -/
theorem IsSheafIso.symm_of_inv {ψ : Set α → γ → β}
    (hφ : IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ)
    (hψ : IsSheafHom X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ ρ b addStr mulStr zeroStr oneStr ψ)
    (hright : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ' U, φ U (ψ U x) = x)
    (hleft : ∀ ⦃U : Set α⦄, isOpen U → ∀ x ∈ ℱ U, ψ U (φ U x) = x) :
    IsSheafIso X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ ρ b addStr mulStr zeroStr oneStr ψ :=
  ⟨hφ.target, hφ.source, IsPresheafIso.symm_of_inv hφ.isPresheafHom hψ.isPresheafHom hright hleft⟩

/-- Composition of sheaf isomorphisms. -/
theorem IsSheafIso.comp
    (h' : IsSheafIso X isOpen ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr'
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' φ')
    (h : IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ) :
    IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      ℱ'' ρ'' b'' addStr'' mulStr'' zeroStr'' oneStr'' (fun U ↦ φ' U ∘ φ U) :=
  ⟨h.source, h'.target, h'.isPresheafIso.comp h.isPresheafIso⟩

/-- A sheaf morphism is an isomorphism of sheaves iff each open-set component `φ U` is a
carrier-set ring isomorphism `IsRingIso`. -/
theorem isSheafIso_iff_forall_isRingIso :
    IsSheafIso X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
        ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ ↔
      IsSheafHom X isOpen ℱ ρ b addStr mulStr zeroStr oneStr
          ℱ' ρ' b' addStr' mulStr' zeroStr' oneStr' φ ∧
        ∀ ⦃U : Set α⦄, isOpen U →
          IsRingIso (φ U)
            (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
            (ℱ' U) (addStr' U) (mulStr' U) (zeroStr' U) (oneStr' U) := by
  constructor
  · intro h
    exact ⟨h.isSheafHom, (isPresheafIso_iff_forall_isRingIso.mp h.isPresheafIso).2⟩
  · rintro ⟨h, hiso⟩
    exact ⟨h.source, h.target,
      isPresheafIso_iff_forall_isRingIso.mpr ⟨h.isPresheafHom, hiso⟩⟩

end SheafAPI

/-! ### Induced sheaf on an open subset -/

/-- Carrier family of the induced sheaf on `U` (`ind_sheaf`, `article.tex` line 582). -/
def indSheaf {α : Type u} {β : Type v} (ℱ : Set α → Set β) (U V : Set α) : Set β :=
  ℱ (U ∩ V)

/-- Restriction maps of the induced sheaf on `U` (`ind_ring_morphisms`, `article.tex` line 585). -/
def indRingMorphisms {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (U V W : Set α) : β → β :=
  ρ (U ∩ V) (U ∩ W)

/-- Addition operation of the induced sheaf on `U` (`ind_add_str`, `article.tex` line 588). -/
def indAddStr {α : Type u} {β : Type v}
    (addStr : Set α → β → β → β) (U V : Set α) : β → β → β :=
  addStr (U ∩ V)

/-- Multiplication operation of the induced sheaf on `U` (`ind_mult_str`, `article.tex` l. 591). -/
def indMulStr {α : Type u} {β : Type v}
    (mulStr : Set α → β → β → β) (U V : Set α) : β → β → β :=
  mulStr (U ∩ V)

/-- Additive unit of the induced sheaf on `U` (`ind_zero_str`, `article.tex` line 594). -/
def indZeroStr {α : Type u} {β : Type v}
    (zeroStr : Set α → β) (U V : Set α) : β :=
  zeroStr (U ∩ V)

/-- Multiplicative unit of the induced sheaf on `U` (`ind_one_str`, `article.tex` line 597). -/
def indOneStr {α : Type u} {β : Type v}
    (oneStr : Set α → β) (U V : Set α) : β :=
  oneStr (U ∩ V)

section IndSheafAPI

variable {α : Type u} {β : Type v}
  {S U : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}

theorem indSheaf_def (ℱ : Set α → Set β) (U V : Set α) :
    indSheaf ℱ U V = ℱ (U ∩ V) := rfl

theorem indRingMorphisms_def (ρ : Set α → Set α → β → β) (U V W : Set α) :
    indRingMorphisms ρ U V W = ρ (U ∩ V) (U ∩ W) := rfl

theorem indAddStr_def (addStr : Set α → β → β → β) (U V : Set α) :
    indAddStr addStr U V = addStr (U ∩ V) := rfl

theorem indMulStr_def (mulStr : Set α → β → β → β) (U V : Set α) :
    indMulStr mulStr U V = mulStr (U ∩ V) := rfl

theorem indZeroStr_def (zeroStr : Set α → β) (U V : Set α) :
    indZeroStr zeroStr U V = zeroStr (U ∩ V) := rfl

theorem indOneStr_def (oneStr : Set α → β) (U V : Set α) :
    indOneStr oneStr U V = oneStr (U ∩ V) := rfl

/-- Restricting a presheaf of rings on `(S, isOpen)` to an open subset `U` yields a presheaf of
rings on `(U, indIsOpen S isOpen U)`. -/
theorem indSheaf_isPresheafOfRings
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) (hU : isOpen U) :
    IsPresheafOfRings U (indIsOpen S isOpen U)
      (indSheaf ℱ U) (indRingMorphisms ρ U) b
      (indAddStr addStr U) (indMulStr mulStr U)
      (indZeroStr zeroStr U) (indOneStr oneStr U) := by
  have hS := hℱ.isTopSpace
  have hUS : U ⊆ S := hS.subset_carrier hU
  refine ⟨indIsOpen_isTopSpace hS hUS, ?_, ?_, ?_, ?_⟩
  · intro V W hV hW hWV
    rw [indIsOpen_iff_of_isOpen hS hU] at hV hW
    have hUV : U ∩ V = V := Set.inter_eq_right.mpr hV.1
    have hUW : U ∩ W = W := Set.inter_eq_right.mpr hW.1
    rw [indRingMorphisms_def, indSheaf_def, indSheaf_def,
      indAddStr_def, indAddStr_def, indMulStr_def, indMulStr_def,
      indZeroStr_def, indZeroStr_def, indOneStr_def, indOneStr_def, hUV, hUW]
    exact hℱ.isRingHom_res hV.2 hW.2 hWV
  · rw [indSheaf_def, Set.inter_empty]
    exact hℱ.empty_eq
  · intro V hV x hx
    rw [indIsOpen_iff_of_isOpen hS hU] at hV
    have hUV : U ∩ V = V := Set.inter_eq_right.mpr hV.1
    rw [indRingMorphisms_def, hUV]
    rw [indSheaf_def, hUV] at hx
    exact hℱ.res_id hV.2 hx
  · intro V₁ V₂ V₃ x hV₁ hV₂ hV₃ hV₂₁ hV₃₂ hx
    rw [indIsOpen_iff_of_isOpen hS hU] at hV₁ hV₂ hV₃
    have hUV₁ : U ∩ V₁ = V₁ := Set.inter_eq_right.mpr hV₁.1
    have hUV₂ : U ∩ V₂ = V₂ := Set.inter_eq_right.mpr hV₂.1
    have hUV₃ : U ∩ V₃ = V₃ := Set.inter_eq_right.mpr hV₃.1
    rw [indRingMorphisms_def, indRingMorphisms_def, indRingMorphisms_def, hUV₁, hUV₂, hUV₃]
    rw [indSheaf_def, hUV₁] at hx
    exact hℱ.res_comp hV₁.2 hV₂.2 hV₃.2 hV₂₁ hV₃₂ hx

/-- Restricting a sheaf of rings on `(S, isOpen)` to an open subset `U` yields a sheaf of rings on
`(U, indIsOpen S isOpen U)` (`ind_sheaf_is_sheaf`, `article.tex` lines 599–602). -/
theorem indSheaf_isSheaf
    (hℱ : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) (hU : isOpen U) :
    IsSheafOfRings U (indIsOpen S isOpen U)
      (indSheaf ℱ U) (indRingMorphisms ρ U) b
      (indAddStr addStr U) (indMulStr mulStr U)
      (indZeroStr zeroStr U) (indOneStr oneStr U) := by
  have hS := hℱ.isTopSpace
  refine ⟨indSheaf_isPresheafOfRings hℱ.isPresheafOfRings hU, ?_, ?_⟩
  · intro ι W I V s hcov hsub hs hzero
    have hcovS : IsOpenCoverOfOpenSubset S isOpen W I V := hcov.of_indIsOpen hS hU
    have hWU : U ∩ W = W :=
      Set.inter_eq_right.mpr ((indIsOpen_iff_of_isOpen hS hU).mp hcov.isOpen_subset).1
    have hViU : ∀ i ∈ I, U ∩ V i = V i := fun i hi ↦
      Set.inter_eq_right.mpr ((indIsOpen_iff_of_isOpen hS hU).mp (hcov.isOpen_cover hi)).1
    rw [indSheaf_def, hWU] at hs
    rw [indZeroStr_def, hWU]
    refine hℱ.locality_of_cover hcovS hsub hs fun i hi ↦ ?_
    have hz := hzero i hi
    rwa [indRingMorphisms_def, indZeroStr_def, hWU, hViU i hi] at hz
  · intro ι W I V s hcov hmem hcompat
    have hcovS : IsOpenCoverOfOpenSubset S isOpen W I V := hcov.of_indIsOpen hS hU
    have hWU : U ∩ W = W :=
      Set.inter_eq_right.mpr ((indIsOpen_iff_of_isOpen hS hU).mp hcov.isOpen_subset).1
    have hViU : ∀ i ∈ I, U ∩ V i = V i := fun i hi ↦
      Set.inter_eq_right.mpr ((indIsOpen_iff_of_isOpen hS hU).mp (hcov.isOpen_cover hi)).1
    have hVijU : ∀ i ∈ I, ∀ j ∈ I, U ∩ (V i ∩ V j) = V i ∩ V j := fun i hi j _ ↦
      Set.inter_eq_right.mpr (Set.inter_subset_left.trans
        ((indIsOpen_iff_of_isOpen hS hU).mp (hcov.isOpen_cover hi)).1)
    obtain ⟨t, htW, htres⟩ := hℱ.glueing_of_cover hcovS
      (fun i hi ↦ by
        obtain ⟨hsubi, hsi⟩ := hmem i hi
        rw [indSheaf_def, hViU i hi] at hsi
        exact ⟨hsubi, hsi⟩)
      (fun i hi j hj ↦ by
        have hc := hcompat i hi j hj
        rwa [indRingMorphisms_def, indRingMorphisms_def,
          hViU i hi, hViU j hj, hVijU i hi j hj] at hc)
    refine ⟨t, ?_, fun i hi ↦ ?_⟩
    · rwa [indSheaf_def, hWU]
    · rw [indRingMorphisms_def, hWU, hViU i hi]
      exact htres i hi

/-- The identity family `fun _ ↦ id` is an isomorphism of sheaves between a sheaf `ℱ` on
`(S, isOpen)` and its induced sheaf on `S` itself (`(S, indIsOpen S isOpen S)`). -/
theorem indSheaf_self_isSheafIso
    (hℱ : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsSheafIso S isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      (indSheaf ℱ S) (indRingMorphisms ρ S) b
      (indAddStr addStr S) (indMulStr mulStr S)
      (indZeroStr zeroStr S) (indOneStr oneStr S)
      (fun _ ↦ _root_.id) := by
  have hS := hℱ.isTopSpace
  have hind := indSheaf_isSheaf hℱ hS.isOpen_carrier
  have hind_eq : indIsOpen S isOpen S = isOpen := indIsOpen_self_eq hS
  have hind' : IsSheafOfRings S isOpen
      (indSheaf ℱ S) (indRingMorphisms ρ S) b
      (indAddStr addStr S) (indMulStr mulStr S)
      (indZeroStr zeroStr S) (indOneStr oneStr S) := hind_eq ▸ hind
  have hφ : IsSheafHom S isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      (indSheaf ℱ S) (indRingMorphisms ρ S) b
      (indAddStr addStr S) (indMulStr mulStr S)
      (indZeroStr zeroStr S) (indOneStr oneStr S) (fun _ ↦ _root_.id) := by
    refine ⟨hℱ, hind', hℱ.isPresheafOfRings, hind'.isPresheafOfRings, ?_, ?_⟩
    · intro U hU
      have hSU : S ∩ U = U := Set.inter_eq_right.mpr (hS.subset_carrier hU)
      rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def, hSU]
      exact IsRingHom.id (hℱ.isPresheafOfRings.isRing_of_isOpen hU)
    · intro U V x hU hV hVU hx
      have hSU : S ∩ U = U := Set.inter_eq_right.mpr (hS.subset_carrier hU)
      have hSV : S ∩ V = V := Set.inter_eq_right.mpr (hS.subset_carrier hV)
      rw [indRingMorphisms_def, hSU, hSV]
      rfl
  refine ⟨hℱ, hind', hφ.isPresheafHom, fun _ ↦ _root_.id, ?_,
    fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  refine ⟨hind'.isPresheafOfRings, hℱ.isPresheafOfRings, ?_, ?_⟩
  · intro U hU
    have hSU : S ∩ U = U := Set.inter_eq_right.mpr (hS.subset_carrier hU)
    rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def, hSU]
    exact IsRingHom.id (hℱ.isPresheafOfRings.isRing_of_isOpen hU)
  · intro U V x hU hV hVU hx
    have hSU : S ∩ U = U := Set.inter_eq_right.mpr (hS.subset_carrier hU)
    have hSV : S ∩ V = V := Set.inter_eq_right.mpr (hS.subset_carrier hV)
    rw [indRingMorphisms_def, hSU, hSV]
    rfl

end IndSheafAPI

/-! ### Direct image sheaf -/

/-- Carrier family of the direct image sheaf `f_* ℱ` (`im_sheaf`, `article.tex` line 614). -/
def imSheaf {α : Type u} {β : Type v} {γ : Type w}
    (ℱ : Set α → Set β) (S : Set α) (f : α → γ) (V : Set γ) : Set β :=
  ℱ (preimageIn S f V)

/-- Restriction maps of the direct image sheaf `f_* ℱ` (`im_sheaf_morphisms`,
`article.tex` line 617). -/
def imSheafMorphisms {α : Type u} {β : Type v} {γ : Type w}
    (ρ : Set α → Set α → β → β) (S : Set α) (f : α → γ) (U V : Set γ) : β → β :=
  ρ (preimageIn S f U) (preimageIn S f V)

/-- Addition operation of the direct image sheaf (`add_im_sheaf`, `article.tex` line 620). -/
def imAddStr {α : Type u} {β : Type v} {γ : Type w}
    (addStr : Set α → β → β → β) (S : Set α) (f : α → γ) (V : Set γ) : β → β → β :=
  addStr (preimageIn S f V)

/-- Multiplication operation of the direct image sheaf (`mult_im_sheaf`,
`article.tex` line 623). -/
def imMulStr {α : Type u} {β : Type v} {γ : Type w}
    (mulStr : Set α → β → β → β) (S : Set α) (f : α → γ) (V : Set γ) : β → β → β :=
  mulStr (preimageIn S f V)

/-- Additive unit of the direct image sheaf (`zero_im_sheaf`, `article.tex` line 626). -/
def imZeroStr {α : Type u} {β : Type v} {γ : Type w}
    (zeroStr : Set α → β) (S : Set α) (f : α → γ) (V : Set γ) : β :=
  zeroStr (preimageIn S f V)

/-- Multiplicative unit of the direct image sheaf (`one_im_sheaf`, `article.tex` line 629). -/
def imOneStr {α : Type u} {β : Type v} {γ : Type w}
    (oneStr : Set α → β) (S : Set α) (f : α → γ) (V : Set γ) : β :=
  oneStr (preimageIn S f V)

section ImSheafAPI

variable {α : Type u} {β : Type v} {γ : Type w}
  {S : Set α} {isOpen : Set α → Prop} {S' : Set γ} {isOpen' : Set γ → Prop} {f : α → γ}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}

theorem imSheaf_def (ℱ : Set α → Set β) (S : Set α) (f : α → γ) (V : Set γ) :
    imSheaf ℱ S f V = ℱ (preimageIn S f V) := rfl

theorem imSheafMorphisms_def (ρ : Set α → Set α → β → β) (S : Set α) (f : α → γ) (U V : Set γ) :
    imSheafMorphisms ρ S f U V = ρ (preimageIn S f U) (preimageIn S f V) := rfl

theorem imAddStr_def (addStr : Set α → β → β → β) (S : Set α) (f : α → γ) (V : Set γ) :
    imAddStr addStr S f V = addStr (preimageIn S f V) := rfl

theorem imMulStr_def (mulStr : Set α → β → β → β) (S : Set α) (f : α → γ) (V : Set γ) :
    imMulStr mulStr S f V = mulStr (preimageIn S f V) := rfl

theorem imZeroStr_def (zeroStr : Set α → β) (S : Set α) (f : α → γ) (V : Set γ) :
    imZeroStr zeroStr S f V = zeroStr (preimageIn S f V) := rfl

theorem imOneStr_def (oneStr : Set α → β) (S : Set α) (f : α → γ) (V : Set γ) :
    imOneStr oneStr S f V = oneStr (preimageIn S f V) := rfl

/-- The direct image of a presheaf of rings along a continuous map is a presheaf of rings. -/
theorem imSheaf_isPresheafOfRings
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hf : IsContinuousMap S isOpen S' isOpen' f) :
    IsPresheafOfRings S' isOpen'
      (imSheaf ℱ S f) (imSheafMorphisms ρ S f) b
      (imAddStr addStr S f) (imMulStr mulStr S f)
      (imZeroStr zeroStr S f) (imOneStr oneStr S f) := by
  refine ⟨hf.isTopSpace_target, ?_, ?_, ?_, ?_⟩
  · intro U V hU hV hVU
    rw [imSheafMorphisms_def, imSheaf_def, imSheaf_def,
      imAddStr_def, imAddStr_def, imMulStr_def, imMulStr_def,
      imZeroStr_def, imZeroStr_def, imOneStr_def, imOneStr_def]
    exact hℱ.isRingHom_res (hf.isOpen_preimageIn hU) (hf.isOpen_preimageIn hV) (preimageIn_mono hVU)
  · rw [imSheaf_def, preimageIn_empty]
    exact hℱ.empty_eq
  · intro U hU x hx
    rw [imSheafMorphisms_def]
    rw [imSheaf_def] at hx
    exact hℱ.res_id (hf.isOpen_preimageIn hU) hx
  · intro U V W x hU hV hW hVU hWV hx
    rw [imSheafMorphisms_def, imSheafMorphisms_def, imSheafMorphisms_def]
    rw [imSheaf_def] at hx
    exact hℱ.res_comp (hf.isOpen_preimageIn hU) (hf.isOpen_preimageIn hV)
      (hf.isOpen_preimageIn hW) (preimageIn_mono hVU) (preimageIn_mono hWV) hx

/-- The direct image of a sheaf of rings along a continuous map is a sheaf of rings
(`im_sheaf_is_sheaf`, `article.tex` lines 631–634). -/
theorem imSheaf_isSheaf
    (hℱ : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hf : IsContinuousMap S isOpen S' isOpen' f) :
    IsSheafOfRings S' isOpen'
      (imSheaf ℱ S f) (imSheafMorphisms ρ S f) b
      (imAddStr addStr S f) (imMulStr mulStr S f)
      (imZeroStr zeroStr S f) (imOneStr oneStr S f) := by
  refine ⟨imSheaf_isPresheafOfRings hℱ.isPresheafOfRings hf, ?_, ?_⟩
  · intro ι U I V s hcov hsub hs hzero
    obtain ⟨hcov_pre, hsub_pre⟩ := hcov.preimageIn_and_subset hf hsub
    rw [imSheaf_def] at hs
    rw [imZeroStr_def]
    refine hℱ.locality_of_cover hcov_pre hsub_pre hs fun i hi ↦ ?_
    simpa [imSheafMorphisms_def, imZeroStr_def] using hzero i hi
  · intro ι U I V s hcov hmem hcompat
    obtain ⟨hcov_pre, hsub_pre⟩ := hcov.preimageIn_and_subset hf fun i hi ↦ (hmem i hi).1
    obtain ⟨t, htU, htres⟩ := hℱ.glueing_of_cover hcov_pre
      (fun i hi ↦ ⟨hsub_pre i hi, by simpa [imSheaf_def] using (hmem i hi).2⟩)
      (fun i hi j hj ↦ by
        have hc := hcompat i hi j hj
        simpa [imSheafMorphisms_def, preimageIn_inter] using hc)
    exact ⟨t, by simpa [imSheaf_def] using htU,
      fun i hi ↦ by simpa [imSheafMorphisms_def] using htres i hi⟩

/-- The identity family `fun _ ↦ id` is an isomorphism of sheaves between a sheaf `ℱ` on
`(S, isOpen)` and its direct image sheaf along `_root_.id`. -/
theorem imSheaf_id_isSheafIso
    (hℱ : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr) :
    IsSheafIso S isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      (imSheaf ℱ S _root_.id) (imSheafMorphisms ρ S _root_.id) b
      (imAddStr addStr S _root_.id) (imMulStr mulStr S _root_.id)
      (imZeroStr zeroStr S _root_.id) (imOneStr oneStr S _root_.id)
      (fun _ ↦ _root_.id) := by
  have hS := hℱ.isTopSpace
  have him := imSheaf_isSheaf hℱ (IsContinuousMap.id hS)
  have hφ : IsSheafHom S isOpen ℱ ρ b addStr mulStr zeroStr oneStr
      (imSheaf ℱ S _root_.id) (imSheafMorphisms ρ S _root_.id) b
      (imAddStr addStr S _root_.id) (imMulStr mulStr S _root_.id)
      (imZeroStr zeroStr S _root_.id) (imOneStr oneStr S _root_.id) (fun _ ↦ _root_.id) := by
    refine ⟨hℱ, him, hℱ.isPresheafOfRings, him.isPresheafOfRings, ?_, ?_⟩
    · intro U hU
      have hpre : preimageIn S _root_.id U = U := preimageIn_id_of_subset (hS.subset_carrier hU)
      rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hpre]
      exact IsRingHom.id (hℱ.isPresheafOfRings.isRing_of_isOpen hU)
    · intro U V x hU hV hVU hx
      have hpreU : preimageIn S _root_.id U = U := preimageIn_id_of_subset (hS.subset_carrier hU)
      have hpreV : preimageIn S _root_.id V = V := preimageIn_id_of_subset (hS.subset_carrier hV)
      rw [imSheafMorphisms_def, hpreU, hpreV]
      rfl
  refine ⟨hℱ, him, hφ.isPresheafHom, fun _ ↦ _root_.id, ?_,
    fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  refine ⟨him.isPresheafOfRings, hℱ.isPresheafOfRings, ?_, ?_⟩
  · intro U hU
    have hpre : preimageIn S _root_.id U = U := preimageIn_id_of_subset (hS.subset_carrier hU)
    rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hpre]
    exact IsRingHom.id (hℱ.isPresheafOfRings.isRing_of_isOpen hU)
  · intro U V x hU hV hVU hx
    have hpreU : preimageIn S _root_.id U = U := preimageIn_id_of_subset (hS.subset_carrier hU)
    have hpreV : preimageIn S _root_.id V = V := preimageIn_id_of_subset (hS.subset_carrier hV)
    rw [imSheafMorphisms_def, hpreU, hpreV]
    rfl

end ImSheafAPI

/-! ### Concrete benchmark witnesses and sanity checks -/

section SanityChecks

/-- Constant presheaf of `Quaternion ℝ` on the singleton space `{()}`: a concrete non-commutative
sheaf of rings witnessing non-vacuity of `IsSheafOfRings` beyond commutative rings. -/
theorem isSheafOfRings_singleton_quaternion :
    IsSheafOfRings ({()} : Set Unit) (fun U ↦ U = ∅ ∨ U = {()})
      (fun U ↦ if U = ∅ then {(0 : Quaternion ℝ)} else Set.univ)
      (fun U V x ↦ if V = ∅ then 0 else if U = V then x else 0)
      (0 : Quaternion ℝ)
      (fun _ x y ↦ x + y) (fun _ x y ↦ x * y) (fun _ ↦ 0)
      (fun U ↦ if U = ∅ then 0 else 1) ∧
      ∃ x y : Quaternion ℝ, x * y ≠ y * x := by
  have hne : ({()} : Set Unit) ≠ ∅ := Set.singleton_ne_empty ()
  have hzeroRing : IsRing ({(0 : Quaternion ℝ)} : Set (Quaternion ℝ))
      (fun x y ↦ x + y) (fun x y ↦ x * y) 0 0 := by
    refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b ha hb
      rw [Set.mem_singleton_iff] at ha hb ⊢
      change a + b = 0
      rw [ha, hb, add_zero]
    · intro a b c _ _ _; exact add_assoc a b c
    · intro a b _ _; exact add_comm a b
    · intro a _; exact zero_add a
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      exact ⟨0, rfl, by change a + 0 = 0; rw [ha, add_zero]⟩
    · intro a b ha hb
      rw [Set.mem_singleton_iff] at ha hb ⊢
      change a * b = 0
      rw [ha, hb, mul_zero]
    · intro a b c _ _ _; exact mul_assoc a b c
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      change 0 * a = a
      rw [ha, zero_mul]
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      change a * 0 = a
      rw [ha, mul_zero]
    · intro a b c _ _ _; exact mul_add a b c
    · intro a b c _ _ _; exact add_mul a b c
  have hunivRing : IsRing (Set.univ : Set (Quaternion ℝ))
      (fun x y ↦ x + y) (fun x y ↦ x * y) 0 1 := isRing_univ (Quaternion ℝ)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, Quaternion.exists_mul_ne_mul_real⟩
  · refine ⟨Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · rintro U (rfl | rfl)
      · exact Set.empty_subset _
      · exact Set.Subset.rfl
    · rintro U V (rfl | rfl) (rfl | rfl) <;> simp
    · intro F hF
      by_cases hmem : ({()} : Set Unit) ∈ F
      · right; apply Set.Subset.antisymm
        · intro x hx; rw [Set.mem_sUnion] at hx; rcases hx with ⟨U, hUF, hxU⟩
          rcases hF U hUF with rfl | rfl
          · exact hxU.elim
          · exact hxU
        · intro x hx; exact Set.mem_sUnion.mpr ⟨{()}, hmem, hx⟩
      · left; apply Set.sUnion_eq_empty.mpr; intro U hUF
        rcases hF U hUF with rfl | rfl
        · rfl
        · exact absurd hUF hmem
  · intro U V hU hV hVU
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
    · simp only [↓reduceIte]
      refine ⟨hzeroRing, hzeroRing, ?_, ?_, ?_, ?_, ?_⟩
      · intro x _; simp
      · intro x y _ _; simp
      · simp
      · intro x y _ _; simp
      · simp
    · exact absurd (hVU rfl) (Set.notMem_empty ())
    · simp only [hne, ↓reduceIte]
      refine ⟨hunivRing, hzeroRing, ?_, ?_, ?_, ?_, ?_⟩
      · intro x _; simp
      · intro x y _ _; simp
      · simp
      · intro x y _ _; simp
      · simp
    · simp only [hne, ↓reduceIte]
      refine ⟨hunivRing, hunivRing, ?_, ?_, ?_, ?_, ?_⟩
      · intro x _; simp
      · intro x y _ _; simp
      · simp
      · intro x y _ _; simp
      · simp
  · simp
  · intro U hU x hx
    rcases hU with rfl | rfl
    · simp only [↓reduceIte, Set.mem_singleton_iff] at hx ⊢; exact hx.symm
    · simp [hne]
  · intro U V W x hU hV hW hVU hWV hx
    rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> rcases hW with rfl | rfl
    all_goals try (exact absurd (hVU rfl) (Set.notMem_empty ()))
    all_goals try (exact absurd (hWV rfl) (Set.notMem_empty ()))
    all_goals simp [hne]
  · intro ι U I V s hcov hsub hs hzero
    rcases hcov.isOpen_subset with rfl | rfl
    · simp only [↓reduceIte, Set.mem_singleton_iff] at hs; exact hs
    · have hmem : () ∈ (⋃ i ∈ I, V i) := hcov.subset_biUnion rfl
      rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hVi⟩
      rcases hcov.isOpen_cover hi with hVe | hVfull
      · rw [hVe] at hVi; exact False.elim hVi
      · have hzi := hzero i hi
        rw [hVfull] at hzi
        simpa [hne] using hzi
  · intro ι U I V s hcov hmem hcompat
    rcases hcov.isOpen_subset with rfl | rfl
    · refine ⟨0, by simp, fun i hi ↦ ?_⟩
      have hVi : V i = ∅ := Set.Subset.antisymm (hmem i hi).1 (Set.empty_subset (V i))
      have hsi := (hmem i hi).2
      rw [hVi] at hsi
      simp only [↓reduceIte, Set.mem_singleton_iff] at hsi
      simp [hVi, hsi]
    · have hmemU : () ∈ (⋃ i ∈ I, V i) := hcov.subset_biUnion rfl
      rcases Set.mem_iUnion₂.mp hmemU with ⟨i₀, hi₀, hVi₀⟩
      have hV₀ : V i₀ = {()} := by
        rcases hcov.isOpen_cover hi₀ with hVe | hVfull
        · rw [hVe] at hVi₀; exact False.elim hVi₀
        · exact hVfull
      refine ⟨s i₀, by simp [hne], fun i hi ↦ ?_⟩
      rcases hcov.isOpen_cover hi with hVe | hVfull
      · have hsi := (hmem i hi).2
        rw [hVe] at hsi
        simp only [↓reduceIte, Set.mem_singleton_iff] at hsi
        simp [hVe, hsi]
      · have hcomp := hcompat i₀ hi₀ i hi
        rw [hV₀, hVfull, Set.inter_self] at hcomp
        simp only [hne, ↓reduceIte] at hcomp
        simp [hVfull, hne, hcomp]

/-- Negative sanity check: a presheaf assigning `ℤ` to `{false, true}` with trivial zero
restriction maps onto `{false}` and `{true}` fails locality and therefore cannot satisfy
`IsSheafOfRings`. -/
theorem not_isSheafOfRings_zero_res_two_point :
    ¬ IsSheafOfRings (Set.univ : Set Bool) (fun _ ↦ True)
      (fun U ↦ if U = ∅ then {(0 : ℤ)} else Set.univ)
      (fun U V x ↦ if U = V then x else 0)
      (0 : ℤ)
      (fun _ x y ↦ x + y) (fun _ x y ↦ x * y) (fun _ ↦ 0)
      (fun U ↦ if U = ∅ then 0 else 1) := by
  intro h
  have hcov : IsOpenCoverOfOpenSubset (Set.univ : Set Bool) (fun _ ↦ True)
      Set.univ (Set.univ : Set Bool) (fun b ↦ {b}) :=
    IsOpenCoverOfOpenSubset.mk_of_isOpen h.isTopSpace trivial (fun _ _ ↦ trivial)
      fun b _ ↦ Set.mem_iUnion₂.mpr ⟨b, Set.mem_univ b, rfl⟩
  have hloc := h.locality_of_cover hcov (fun _ _ ↦ Set.subset_univ _)
    (by
      have hne_empty : (Set.univ : Set Bool) ≠ ∅ := Set.univ_nonempty.ne_empty
      split_ifs
      · exact absurd (by assumption) hne_empty
      · exact Set.mem_univ (1 : ℤ) :
      (1 : ℤ) ∈ if (Set.univ : Set Bool) = ∅ then {(0 : ℤ)} else Set.univ)
    (fun b _ ↦ by
      have hne : (Set.univ : Set Bool) ≠ {b} := by
        intro heq
        have hmem : (!b) ∈ ({b} : Set Bool) := heq ▸ Set.mem_univ (!b)
        cases b <;> simp at hmem
      split_ifs
      · exact absurd (by assumption) hne
      · rfl)
  simp at hloc

end SanityChecks

end Papers.arxiv_2104_09366
