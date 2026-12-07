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

public import Papers.arxiv_2104_09366.PresheafAndSheaf

/-!
# Direct Limits of Explicit-Carrier Presheaves of Rings

This module formalizes the direct limit (filtered colimit) of an explicit-carrier presheaf of
(not necessarily commutative) rings over a downward-directed family of open subsets, together with
its ring structure, canonical cocone morphisms, and universal property from Section 3 (*Direct
Limit of a Presheaf of Rings*) of Anthony Bordg, Lawrence Paulson, and Wenda Li, *Simple Type
Theory is not too Simple: Grothendieck's Schemes without Dependent Types* (`arXiv:2104.09366v3`).

Given a presheaf of rings `ℱ` with restriction maps `ρ` on `(S, isOpen)` and a downward-directed
collection `I` of open subsets of `S`, pairs `(U, s)` with `U ∈ I` and `s ∈ ℱ U` are identified
under `directLimRel` whenever their restrictions agree on a common open refinement `W ∈ I` with
`W ⊆ U ∩ V`. Equivalence classes `directLimClass ρ I ℱ U s` form the carrier `directLimCarrier`,
equipped with representative-independent ring operations `directLimAdd` and `directLimMul`.

## Main declarations

- `IsDirectedOpenFamily`: downward-directed family of open subsets, with projections and finite
  refinement helpers.
- `directLimRel`, `directLimClass`, `directLimCarrier`: direct-limit equivalence relation,
  equivalence classes, and partition carrier, with reflexivity, symmetry, transitivity, class
  equality `directLimClass_eq_iff`, and restriction invariance `directLimClass_res_eq`.
- `getLowerBound`, `directLimAdd`, `directLimMul`: classical lower-bound selector and binary
  operations on equivalence classes, with representative-independent evaluation lemmas
  `directLimAdd_class`, `directLimMul_class`, `directLimClass_zero_eq`, and
  `directLimClass_one_eq`.
- `directLim_isRing`, `IsSheafOfRings.directLim_isRing`, `directLim_isCommRing`: ring and
  commutative-ring structures on the direct limit.
- `canonicalFun`, `canonicalFun_isRingHom`, `canonicalFun_comp_res`: canonical ring homomorphisms
  from each `ℱ U` (`U ∈ I`) into the direct limit commuting with restrictions.
- `directLimDesc`, `directLim_universal_property`, `directLim_universal_property_exists_unique_on`:
  induced morphism out of the direct limit and its global extensional and carrier-wise universal
  properties.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`:
  - `locale direct_lim` assumptions `subset_of_opens` and `has_lower_bound` (lines 868–871):
    `IsDirectedOpenFamily`.
  - `definition rel` and equivalence interpretation (lines 874–880): `directLimRel`,
    `directLimRel_refl`, `directLimRel_symm`, `directLimRel_trans`.
  - `definition class_of` and `definition carrier_direct_lim` (lines 882–886): `directLimClass`,
    `directLimCarrier`.
  - `definition get_lower_bound`, `definition add_rel`, and `definition mult_rel` (lines 888–908):
    `getLowerBound`, `directLimAdd`, `directLimMul`.
  - `lemma direct_lim_is_ring` (lines 909–911): `directLim_isRing`,
    `IsSheafOfRings.directLim_isRing`, `directLim_isCommRing`.
  - `definition canonical_fun` (lines 919–921): `canonicalFun`, `canonicalFun_isRingHom`,
    `canonicalFun_comp_res`.
  - `proposition universal_property` (lines 935–947): `directLim_universal_property`,
    `directLim_universal_property_exists_unique_on`.

## Formalization notes

1. While `locale direct_lim` in `article.tex` (line 868) inherits from `sheaf_of_rings`, the prose
   definition (lines 842, 861–863) states the direct limit for any presheaf of rings and none of
   the direct-limit proofs use sheaf locality or glueing; we prove all results for
   `IsPresheafOfRings` and provide `IsSheafOfRings.directLim_isRing` as a convenience corollary.
2. In Isabelle's `HOL-Algebra` / `ballarin-exploring` library, `ring_homomorphism` includes
   extensionality outside the source carrier (`map u carrier_direct_lim A`), giving global
   uniqueness `∃! u` on the function type. We formalize both global uniqueness with `IsExtMap`
   (`directLim_universal_property`) and carrier-wise uniqueness for arbitrary `IsRingHom` maps
   (`directLim_universal_property_exists_unique_on`).
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w

/-! ### Downward-directed families of open sets -/

/-- A collection `I : Set (Set α)` of subsets is a downward-directed family of open sets with
respect to `isOpen` if every member of `I` is open and any two members of `I` admit a common
refinement in `I`. -/
def IsDirectedOpenFamily {α : Type u} (isOpen : Set α → Prop) (I : Set (Set α)) : Prop :=
  (∀ ⦃U : Set α⦄, U ∈ I → isOpen U) ∧
    (∀ ⦃U V : Set α⦄, U ∈ I → V ∈ I → ∃ W ∈ I, W ⊆ U ∩ V)

/-- Definitional unfolding of `IsDirectedOpenFamily`. -/
theorem isDirectedOpenFamily_def {α : Type u} (isOpen : Set α → Prop) (I : Set (Set α)) :
    IsDirectedOpenFamily isOpen I =
      ((∀ ⦃U : Set α⦄, U ∈ I → isOpen U) ∧
        (∀ ⦃U V : Set α⦄, U ∈ I → V ∈ I → ∃ W ∈ I, W ⊆ U ∩ V)) :=
  rfl

/-- Logical characterization of `IsDirectedOpenFamily`. -/
@[simp, grind =]
theorem isDirectedOpenFamily_iff {α : Type u} (isOpen : Set α → Prop) (I : Set (Set α)) :
    IsDirectedOpenFamily isOpen I ↔
      (∀ ⦃U : Set α⦄, U ∈ I → isOpen U) ∧
        (∀ ⦃U V : Set α⦄, U ∈ I → V ∈ I → ∃ W ∈ I, W ⊆ U ∩ V) :=
  Iff.rfl

section DirectedOpenFamilyAPI

variable {α : Type u} {isOpen : Set α → Prop} {I : Set (Set α)}

/-- Every member of a downward-directed open family `I` satisfies `isOpen`. -/
theorem IsDirectedOpenFamily.isOpen_of_mem (hI : IsDirectedOpenFamily isOpen I)
    {U : Set α} (hU : U ∈ I) : isOpen U :=
  hI.1 hU

/-- Any two members `U, V ∈ I` of a downward-directed open family contain a common `W ∈ I`. -/
theorem IsDirectedOpenFamily.exists_subset_inter (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} (hU : U ∈ I) (hV : V ∈ I) : ∃ W ∈ I, W ⊆ U ∩ V :=
  hI.2 hU hV

/-- Any three members `U₁, U₂, U₃ ∈ I` of a downward-directed open family contain a common
refinement `W ∈ I`. -/
theorem IsDirectedOpenFamily.exists_subset_three (hI : IsDirectedOpenFamily isOpen I)
    {U₁ U₂ U₃ : Set α} (h₁ : U₁ ∈ I) (h₂ : U₂ ∈ I) (h₃ : U₃ ∈ I) :
    ∃ W ∈ I, W ⊆ U₁ ∧ W ⊆ U₂ ∧ W ⊆ U₃ := by
  obtain ⟨W₁₂, hW₁₂, hsub₁₂⟩ := hI.exists_subset_inter h₁ h₂
  obtain ⟨W, hW, hsub⟩ := hI.exists_subset_inter hW₁₂ h₃
  exact ⟨W, hW, fun x hx ↦ (hsub₁₂ (hsub hx).1).1,
    fun x hx ↦ (hsub₁₂ (hsub hx).1).2, fun x hx ↦ (hsub hx).2⟩

end DirectedOpenFamilyAPI

/-! ### Direct-limit equivalence relation, classes, and carrier -/

/-- Direct-limit equivalence relation on pairs `(U, s) : Set α × β`: both open sets lie in `I`,
their sections belong to the corresponding presheaf carriers, and their restrictions agree on some
`W ∈ I` contained in `U ∩ V`. -/
def directLimRel {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (x y : Set α × β) : Prop :=
  (x.1 ∈ I ∧ y.1 ∈ I) ∧ (x.2 ∈ ℱ x.1 ∧ y.2 ∈ ℱ y.1) ∧
    ∃ W ∈ I, W ⊆ x.1 ∩ y.1 ∧ ρ x.1 W x.2 = ρ y.1 W y.2

/-- Definitional unfolding of `directLimRel`. -/
theorem directLimRel_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (x y : Set α × β) :
    directLimRel ρ I ℱ x y =
      ((x.1 ∈ I ∧ y.1 ∈ I) ∧ (x.2 ∈ ℱ x.1 ∧ y.2 ∈ ℱ y.1) ∧
        ∃ W ∈ I, W ⊆ x.1 ∩ y.1 ∧ ρ x.1 W x.2 = ρ y.1 W y.2) :=
  rfl

/-- Logical characterization of `directLimRel`. -/
@[simp, grind =]
theorem directLimRel_iff {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (x y : Set α × β) :
    directLimRel ρ I ℱ x y ↔
      (x.1 ∈ I ∧ y.1 ∈ I) ∧ (x.2 ∈ ℱ x.1 ∧ y.2 ∈ ℱ y.1) ∧
        ∃ W ∈ I, W ⊆ x.1 ∩ y.1 ∧ ρ x.1 W x.2 = ρ y.1 W y.2 :=
  Iff.rfl

/-- Equivalence class of `(U, s)` under `directLimRel`. -/
def directLimClass {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (U : Set α) (s : β) : Set (Set α × β) :=
  {y : Set α × β | directLimRel ρ I ℱ (U, s) y}

/-- Definitional unfolding of `directLimClass`. -/
theorem directLimClass_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (U : Set α) (s : β) :
    directLimClass ρ I ℱ U s = {y : Set α × β | directLimRel ρ I ℱ (U, s) y} :=
  rfl

/-- Membership characterization for `directLimClass`. -/
@[simp, grind =]
theorem mem_directLimClass_iff {α : Type u} {β : Type v}
    {ρ : Set α → Set α → β → β} {I : Set (Set α)} {ℱ : Set α → Set β}
    {U : Set α} {s : β} {y : Set α × β} :
    y ∈ directLimClass ρ I ℱ U s ↔ directLimRel ρ I ℱ (U, s) y :=
  Iff.rfl

/-- Carrier set of the direct limit of `ℱ` over `I`, consisting of all equivalence classes
`directLimClass ρ I ℱ U s` for `U ∈ I` and `s ∈ ℱ U`. -/
def directLimCarrier {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β) :
    Set (Set (Set α × β)) :=
  {C : Set (Set α × β) | ∃ U ∈ I, ∃ s ∈ ℱ U, C = directLimClass ρ I ℱ U s}

/-- Definitional unfolding of `directLimCarrier`. -/
theorem directLimCarrier_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β) :
    directLimCarrier ρ I ℱ =
      {C : Set (Set α × β) | ∃ U ∈ I, ∃ s ∈ ℱ U, C = directLimClass ρ I ℱ U s} :=
  rfl

/-- Membership characterization for `directLimCarrier`. -/
@[simp, grind =]
theorem mem_directLimCarrier_iff {α : Type u} {β : Type v}
    {ρ : Set α → Set α → β → β} {I : Set (Set α)} {ℱ : Set α → Set β}
    {C : Set (Set α × β)} :
    C ∈ directLimCarrier ρ I ℱ ↔ ∃ U ∈ I, ∃ s ∈ ℱ U, C = directLimClass ρ I ℱ U s :=
  Iff.rfl

section DirectLimRelAPI

variable {α : Type u} {β : Type v}
  {S : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
  {I : Set (Set α)}

/-- Reflexivity of `directLimRel` on valid pairs `x = (U, s)` with `U ∈ I` and `s ∈ ℱ U`. -/
theorem directLimRel_refl {x : Set α × β} (hxI : x.1 ∈ I) (hxs : x.2 ∈ ℱ x.1) :
    directLimRel ρ I ℱ x x :=
  ⟨⟨hxI, hxI⟩, ⟨hxs, hxs⟩, x.1, hxI, Set.subset_inter Set.Subset.rfl Set.Subset.rfl, rfl⟩

/-- Symmetry of `directLimRel`. -/
theorem directLimRel_symm {x y : Set α × β} (h : directLimRel ρ I ℱ x y) :
    directLimRel ρ I ℱ y x := by
  rcases h with ⟨⟨hxI, hyI⟩, ⟨hxs, hys⟩, W, hWI, hWsub, heq⟩
  exact ⟨⟨hyI, hxI⟩, ⟨hys, hxs⟩, W, hWI, Set.inter_comm x.1 y.1 ▸ hWsub, heq.symm⟩

/-- Transitivity of `directLimRel` for a presheaf of rings over a downward-directed open family. -/
theorem directLimRel_trans
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {x y z : Set α × β}
    (hxy : directLimRel ρ I ℱ x y) (hyz : directLimRel ρ I ℱ y z) :
    directLimRel ρ I ℱ x z := by
  rcases hxy with ⟨⟨hxI, hyI⟩, ⟨hxs, hys⟩, W₁, hW₁I, hW₁sub, heq₁⟩
  rcases hyz with ⟨⟨_, hzI⟩, ⟨_, hzs⟩, W₂, hW₂I, hW₂sub, heq₂⟩
  obtain ⟨W, hWI, hWsub⟩ := hI.exists_subset_inter hW₁I hW₂I
  have hWW₁ : W ⊆ W₁ := fun a ha ↦ (hWsub ha).1
  have hWW₂ : W ⊆ W₂ := fun a ha ↦ (hWsub ha).2
  have hW₁x : W₁ ⊆ x.1 := fun a ha ↦ (hW₁sub ha).1
  have hW₁y : W₁ ⊆ y.1 := fun a ha ↦ (hW₁sub ha).2
  have hW₂y : W₂ ⊆ y.1 := fun a ha ↦ (hW₂sub ha).1
  have hW₂z : W₂ ⊆ z.1 := fun a ha ↦ (hW₂sub ha).2
  refine ⟨⟨hxI, hzI⟩, ⟨hxs, hzs⟩, W, hWI,
    fun a ha ↦ ⟨hW₁x (hWW₁ ha), hW₂z (hWW₂ ha)⟩, ?_⟩
  have hxo := hI.isOpen_of_mem hxI
  have hyo := hI.isOpen_of_mem hyI
  have hzo := hI.isOpen_of_mem hzI
  have hW₁o := hI.isOpen_of_mem hW₁I
  have hW₂o := hI.isOpen_of_mem hW₂I
  have hWo := hI.isOpen_of_mem hWI
  calc ρ x.1 W x.2
      = ρ W₁ W (ρ x.1 W₁ x.2) := hℱ.res_comp hxo hW₁o hWo hW₁x hWW₁ hxs
    _ = ρ W₁ W (ρ y.1 W₁ y.2) := by rw [heq₁]
    _ = ρ y.1 W y.2 := (hℱ.res_comp hyo hW₁o hWo hW₁y hWW₁ hys).symm
    _ = ρ W₂ W (ρ y.1 W₂ y.2) := hℱ.res_comp hyo hW₂o hWo hW₂y hWW₂ hys
    _ = ρ W₂ W (ρ z.1 W₂ z.2) := by rw [heq₂]
    _ = ρ z.1 W z.2 := (hℱ.res_comp hzo hW₂o hWo hW₂z hWW₂ hzs).symm

/-- Every valid pair `(U, s)` (`U ∈ I`, `s ∈ ℱ U`) defines an element of `directLimCarrier`. -/
theorem directLimClass_mem {U : Set α} {s : β} (hU : U ∈ I) (hs : s ∈ ℱ U) :
    directLimClass ρ I ℱ U s ∈ directLimCarrier ρ I ℱ :=
  ⟨U, hU, s, hs, rfl⟩

/-- Every valid pair `(U, s)` (`U ∈ I`, `s ∈ ℱ U`) belongs to its own equivalence class. -/
theorem mem_directLimClass_self {U : Set α} {s : β} (hU : U ∈ I) (hs : s ∈ ℱ U) :
    (U, s) ∈ directLimClass ρ I ℱ U s :=
  directLimRel_refl hU hs

/-- Every equivalence class `directLimClass ρ I ℱ U s` for `U ∈ I` and `s ∈ ℱ U` is nonempty. -/
theorem directLimClass_nonempty {U : Set α} {s : β} (hU : U ∈ I) (hs : s ∈ ℱ U) :
    (directLimClass ρ I ℱ U s).Nonempty :=
  ⟨(U, s), mem_directLimClass_self hU hs⟩

/-- Two equivalence classes `directLimClass ρ I ℱ U s` and `directLimClass ρ I ℱ V t` (`U, V ∈ I`,
`s ∈ ℱ U`, `t ∈ ℱ V`) are equal if and only if `s` and `t` restrict to the same section on some
`W ∈ I` with `W ⊆ U ∩ V`. -/
theorem directLimClass_eq_iff
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} {s t : β}
    (hU : U ∈ I) (hs : s ∈ ℱ U) (hV : V ∈ I) (ht : t ∈ ℱ V) :
    directLimClass ρ I ℱ U s = directLimClass ρ I ℱ V t ↔
      ∃ W ∈ I, W ⊆ U ∩ V ∧ ρ U W s = ρ V W t := by
  constructor
  · intro heq
    have hmem : (V, t) ∈ directLimClass ρ I ℱ U s := heq ▸ mem_directLimClass_self hV ht
    exact hmem.2.2
  · intro hW
    have hrel : directLimRel ρ I ℱ (U, s) (V, t) := ⟨⟨hU, hV⟩, ⟨hs, ht⟩, hW⟩
    ext y
    exact ⟨fun hy ↦ directLimRel_trans hℱ hI (directLimRel_symm hrel) hy,
      fun hy ↦ directLimRel_trans hℱ hI hrel hy⟩

/-- Restricting `s ∈ ℱ U` (`U ∈ I`) along `V ⊆ U` (`V ∈ I`) preserves its direct-limit equivalence
class. -/
theorem directLimClass_res_eq
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} {s : β}
    (hU : U ∈ I) (hV : V ∈ I) (hVU : V ⊆ U) (hs : s ∈ ℱ U) :
    directLimClass ρ I ℱ V (ρ U V s) = directLimClass ρ I ℱ U s := by
  have hUo := hI.isOpen_of_mem hU
  have hVo := hI.isOpen_of_mem hV
  have hres : ρ U V s ∈ ℱ V := hℱ.res_mem hUo hVo hVU hs
  rw [directLimClass_eq_iff hℱ hI hV hres hU hs]
  exact ⟨V, hV, Set.subset_inter Set.Subset.rfl hVU, hℱ.res_id hVo hres⟩

/-- Any two elements of `directLimCarrier ρ I ℱ` can be represented over a single common open set
`W ∈ I`. -/
private lemma exists_common_rep₂
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {X Y : Set (Set α × β)}
    (hX : X ∈ directLimCarrier ρ I ℱ) (hY : Y ∈ directLimCarrier ρ I ℱ) :
    ∃ W ∈ I, ∃ a ∈ ℱ W, ∃ c ∈ ℱ W,
      X = directLimClass ρ I ℱ W a ∧ Y = directLimClass ρ I ℱ W c := by
  rcases hX with ⟨U₁, hU₁, s₁, hs₁, rfl⟩
  rcases hY with ⟨U₂, hU₂, s₂, hs₂, rfl⟩
  obtain ⟨W, hW, hWsub⟩ := hI.exists_subset_inter hU₁ hU₂
  have hWU₁ : W ⊆ U₁ := fun x hx ↦ (hWsub hx).1
  have hWU₂ : W ⊆ U₂ := fun x hx ↦ (hWsub hx).2
  refine ⟨W, hW,
    ρ U₁ W s₁, hℱ.res_mem (hI.isOpen_of_mem hU₁) (hI.isOpen_of_mem hW) hWU₁ hs₁,
    ρ U₂ W s₂, hℱ.res_mem (hI.isOpen_of_mem hU₂) (hI.isOpen_of_mem hW) hWU₂ hs₂,
    (directLimClass_res_eq hℱ hI hU₁ hW hWU₁ hs₁).symm,
    (directLimClass_res_eq hℱ hI hU₂ hW hWU₂ hs₂).symm⟩

/-- Any three elements of `directLimCarrier ρ I ℱ` can be represented over a single common open set
`W ∈ I`. -/
private lemma exists_common_rep₃
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {X Y Z : Set (Set α × β)}
    (hX : X ∈ directLimCarrier ρ I ℱ) (hY : Y ∈ directLimCarrier ρ I ℱ)
    (hZ : Z ∈ directLimCarrier ρ I ℱ) :
    ∃ W ∈ I, ∃ a ∈ ℱ W, ∃ c ∈ ℱ W, ∃ d ∈ ℱ W,
      X = directLimClass ρ I ℱ W a ∧ Y = directLimClass ρ I ℱ W c ∧
        Z = directLimClass ρ I ℱ W d := by
  obtain ⟨W₁, hW₁, a₁, ha₁, c₁, hc₁, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
  rcases hZ with ⟨U₃, hU₃, s₃, hs₃, rfl⟩
  obtain ⟨W, hW, hWsub⟩ := hI.exists_subset_inter hW₁ hU₃
  have hWW₁ : W ⊆ W₁ := fun x hx ↦ (hWsub hx).1
  have hWU₃ : W ⊆ U₃ := fun x hx ↦ (hWsub hx).2
  have hW₁o := hI.isOpen_of_mem hW₁
  have hWo := hI.isOpen_of_mem hW
  refine ⟨W, hW,
    ρ W₁ W a₁, hℱ.res_mem hW₁o hWo hWW₁ ha₁,
    ρ W₁ W c₁, hℱ.res_mem hW₁o hWo hWW₁ hc₁,
    ρ U₃ W s₃, hℱ.res_mem (hI.isOpen_of_mem hU₃) hWo hWU₃ hs₃,
    (directLimClass_res_eq hℱ hI hW₁ hW hWW₁ ha₁).symm,
    (directLimClass_res_eq hℱ hI hW₁ hW hWW₁ hc₁).symm,
    (directLimClass_res_eq hℱ hI hU₃ hW hWU₃ hs₃).symm⟩

end DirectLimRelAPI

/-! ### Lower-bound choice and binary operations on the direct limit -/

/-- Classical selector choosing a set `W ∈ I` contained in both `U` and `V` when one exists, and
defaulting to `∅` otherwise. -/
noncomputable def getLowerBound {α : Type u} (I : Set (Set α)) (U V : Set α) : Set α :=
  @dite (Set α) (∃ W ∈ I, W ⊆ U ∧ W ⊆ V) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ ∅)

/-- Definitional unfolding of `getLowerBound`. -/
theorem getLowerBound_def {α : Type u} (I : Set (Set α)) (U V : Set α) :
    getLowerBound I U V =
      @dite (Set α) (∃ W ∈ I, W ⊆ U ∧ W ⊆ V) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ ∅) :=
  rfl

/-- For `U, V ∈ I` in a downward-directed open family `I`, `getLowerBound I U V` belongs to `I` and
is contained in both `U` and `V`. -/
theorem getLowerBound_spec {α : Type u} {isOpen : Set α → Prop} {I : Set (Set α)}
    (hI : IsDirectedOpenFamily isOpen I) {U V : Set α} (hU : U ∈ I) (hV : V ∈ I) :
    getLowerBound I U V ∈ I ∧ getLowerBound I U V ⊆ U ∧ getLowerBound I U V ⊆ V := by
  classical
  obtain ⟨W, hWI, hWsub⟩ := hI.exists_subset_inter hU hV
  have hex : ∃ Z ∈ I, Z ⊆ U ∧ Z ⊆ V := ⟨W, hWI, fun a ha ↦ (hWsub ha).1, fun a ha ↦ (hWsub ha).2⟩
  have heq : getLowerBound I U V = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact hex.choose_spec

/-- Addition of equivalence classes in the direct limit, defined by choosing representatives of
`X` and `Y`, restricting both to `getLowerBound I x.1 y.1`, and adding in that section ring
(defaulting to `∅` if either class is empty). -/
noncomputable def directLimAdd {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (addStr : Set α → β → β → β)
    (I : Set (Set α)) (ℱ : Set α → Set β)
    (X Y : Set (Set α × β)) : Set (Set α × β) :=
  @dite (Set (Set α × β)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
    (fun h ↦
      let x := h.1.some
      let y := h.2.some
      let w := getLowerBound I x.1 y.1
      directLimClass ρ I ℱ w (addStr w (ρ x.1 w x.2) (ρ y.1 w y.2)))
    (fun _ ↦ ∅)

/-- Definitional unfolding of `directLimAdd`. -/
theorem directLimAdd_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (addStr : Set α → β → β → β)
    (I : Set (Set α)) (ℱ : Set α → Set β) (X Y : Set (Set α × β)) :
    directLimAdd ρ addStr I ℱ X Y =
      @dite (Set (Set α × β)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
        (fun h ↦
          let x := h.1.some
          let y := h.2.some
          let w := getLowerBound I x.1 y.1
          directLimClass ρ I ℱ w (addStr w (ρ x.1 w x.2) (ρ y.1 w y.2)))
        (fun _ ↦ ∅) :=
  rfl

/-- Multiplication of equivalence classes in the direct limit, defined by choosing representatives
of `X` and `Y`, restricting both to `getLowerBound I x.1 y.1`, and multiplying in that section ring
(defaulting to `∅` if either class is empty). -/
noncomputable def directLimMul {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (mulStr : Set α → β → β → β)
    (I : Set (Set α)) (ℱ : Set α → Set β)
    (X Y : Set (Set α × β)) : Set (Set α × β) :=
  @dite (Set (Set α × β)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
    (fun h ↦
      let x := h.1.some
      let y := h.2.some
      let w := getLowerBound I x.1 y.1
      directLimClass ρ I ℱ w (mulStr w (ρ x.1 w x.2) (ρ y.1 w y.2)))
    (fun _ ↦ ∅)

/-- Definitional unfolding of `directLimMul`. -/
theorem directLimMul_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (mulStr : Set α → β → β → β)
    (I : Set (Set α)) (ℱ : Set α → Set β) (X Y : Set (Set α × β)) :
    directLimMul ρ mulStr I ℱ X Y =
      @dite (Set (Set α × β)) (X.Nonempty ∧ Y.Nonempty) (Classical.propDecidable _)
        (fun h ↦
          let x := h.1.some
          let y := h.2.some
          let w := getLowerBound I x.1 y.1
          directLimClass ρ I ℱ w (mulStr w (ρ x.1 w x.2) (ρ y.1 w y.2)))
        (fun _ ↦ ∅) :=
  rfl

section DirectLimOpsAPI

variable {α : Type u} {β : Type v}
  {S : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
  {I : Set (Set α)}

/-- Common refinement lemma aligning chosen class representatives `x ∈ ⌊U, s⌋` and `y ∈ ⌊V, t⌋`
with an arbitrary refinement `W ∈ I` (`W ⊆ U ∩ V`). -/
private lemma exists_common_refinement_of_rel
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V W w : Set α} {s t : β} {x y : Set α × β}
    (hU : U ∈ I) (hs : s ∈ ℱ U) (hV : V ∈ I) (ht : t ∈ ℱ V)
    (hW : W ∈ I) (hWsub : W ⊆ U ∩ V)
    (hx : directLimRel ρ I ℱ (U, s) x) (hy : directLimRel ρ I ℱ (V, t) y)
    (hwI : w ∈ I) (hwx : w ⊆ x.1) (hwy : w ⊆ y.1) :
    ∃ Z ∈ I, Z ⊆ w ∩ W ∧
      ρ w Z (ρ x.1 w x.2) = ρ W Z (ρ U W s) ∧
      ρ w Z (ρ y.1 w y.2) = ρ W Z (ρ V W t) := by
  rcases hx with ⟨⟨_, hxI⟩, ⟨_, hxs⟩, W₁, hW₁I, hW₁sub, heq₁⟩
  rcases hy with ⟨⟨_, hyI⟩, ⟨_, hys⟩, W₂, hW₂I, hW₂sub, heq₂⟩
  obtain ⟨Z₁, hZ₁I, hZ₁sub⟩ := hI.exists_subset_inter hW₁I hW₂I
  obtain ⟨Z₂, hZ₂I, hZ₂sub⟩ := hI.exists_subset_inter hwI hW
  obtain ⟨Z, hZI, hZsub⟩ := hI.exists_subset_inter hZ₁I hZ₂I
  have hZW₁ : Z ⊆ W₁ := fun a ha ↦ (hZ₁sub (hZsub ha).1).1
  have hZW₂ : Z ⊆ W₂ := fun a ha ↦ (hZ₁sub (hZsub ha).1).2
  have hZw : Z ⊆ w := fun a ha ↦ (hZ₂sub (hZsub ha).2).1
  have hZW : Z ⊆ W := fun a ha ↦ (hZ₂sub (hZsub ha).2).2
  have hWU : W ⊆ U := fun a ha ↦ (hWsub ha).1
  have hWV : W ⊆ V := fun a ha ↦ (hWsub ha).2
  have hW₁U : W₁ ⊆ U := fun a ha ↦ (hW₁sub ha).1
  have hW₁x : W₁ ⊆ x.1 := fun a ha ↦ (hW₁sub ha).2
  have hW₂V : W₂ ⊆ V := fun a ha ↦ (hW₂sub ha).1
  have hW₂y : W₂ ⊆ y.1 := fun a ha ↦ (hW₂sub ha).2
  have hZo := hI.isOpen_of_mem hZI
  have hwo := hI.isOpen_of_mem hwI
  have hWo := hI.isOpen_of_mem hW
  have hUo := hI.isOpen_of_mem hU
  have hVo := hI.isOpen_of_mem hV
  refine ⟨Z, hZI, Set.subset_inter hZw hZW, ?_, ?_⟩
  · calc ρ w Z (ρ x.1 w x.2)
        = ρ x.1 Z x.2 := (hℱ.res_comp (hI.isOpen_of_mem hxI) hwo hZo hwx hZw hxs).symm
      _ = ρ W₁ Z (ρ x.1 W₁ x.2) :=
          hℱ.res_comp (hI.isOpen_of_mem hxI) (hI.isOpen_of_mem hW₁I) hZo hW₁x hZW₁ hxs
      _ = ρ W₁ Z (ρ U W₁ s) := by rw [heq₁]
      _ = ρ U Z s := (hℱ.res_comp hUo (hI.isOpen_of_mem hW₁I) hZo hW₁U hZW₁ hs).symm
      _ = ρ W Z (ρ U W s) := hℱ.res_comp hUo hWo hZo hWU hZW hs
  · calc ρ w Z (ρ y.1 w y.2)
        = ρ y.1 Z y.2 := (hℱ.res_comp (hI.isOpen_of_mem hyI) hwo hZo hwy hZw hys).symm
      _ = ρ W₂ Z (ρ y.1 W₂ y.2) :=
          hℱ.res_comp (hI.isOpen_of_mem hyI) (hI.isOpen_of_mem hW₂I) hZo hW₂y hZW₂ hys
      _ = ρ W₂ Z (ρ V W₂ t) := by rw [heq₂]
      _ = ρ V Z t := (hℱ.res_comp hVo (hI.isOpen_of_mem hW₂I) hZo hW₂V hZW₂ ht).symm
      _ = ρ W Z (ρ V W t) := hℱ.res_comp hVo hWo hZo hWV hZW ht

/-- Representative-independent evaluation of `directLimAdd`: for any `U, V ∈ I`, `s ∈ ℱ U`,
`t ∈ ℱ V`, and any common refinement `W ∈ I` with `W ⊆ U ∩ V`, the sum of `⌊U, s⌋` and `⌊V, t⌋` is
`⌊W, addStr W (ρ U W s) (ρ V W t)⌋`. -/
theorem directLimAdd_class
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V W : Set α} {s t : β}
    (hU : U ∈ I) (hs : s ∈ ℱ U) (hV : V ∈ I) (ht : t ∈ ℱ V)
    (hW : W ∈ I) (hWsub : W ⊆ U ∩ V) :
    directLimAdd ρ addStr I ℱ (directLimClass ρ I ℱ U s) (directLimClass ρ I ℱ V t) =
      directLimClass ρ I ℱ W (addStr W (ρ U W s) (ρ V W t)) := by
  classical
  have hne : (directLimClass ρ I ℱ U s).Nonempty ∧ (directLimClass ρ I ℱ V t).Nonempty :=
    ⟨directLimClass_nonempty hU hs, directLimClass_nonempty hV ht⟩
  rw [directLimAdd_def, dite_eq_left_of_eq_true (eq_true hne)]
  set x := hne.1.some
  set y := hne.2.some
  set w := getLowerBound I x.1 y.1
  have hx : directLimRel ρ I ℱ (U, s) x := hne.1.some_mem
  have hy : directLimRel ρ I ℱ (V, t) y := hne.2.some_mem
  obtain ⟨hwI, hwx, hwy⟩ := getLowerBound_spec hI hx.1.2 hy.1.2
  have hwo := hI.isOpen_of_mem hwI
  have hWo := hI.isOpen_of_mem hW
  have hrxw : ρ x.1 w x.2 ∈ ℱ w := hℱ.res_mem (hI.isOpen_of_mem hx.1.2) hwo hwx hx.2.1.2
  have hryw : ρ y.1 w y.2 ∈ ℱ w := hℱ.res_mem (hI.isOpen_of_mem hy.1.2) hwo hwy hy.2.1.2
  have hrUW : ρ U W s ∈ ℱ W :=
    hℱ.res_mem (hI.isOpen_of_mem hU) hWo (fun a ha ↦ (hWsub ha).1) hs
  have hrVW : ρ V W t ∈ ℱ W :=
    hℱ.res_mem (hI.isOpen_of_mem hV) hWo (fun a ha ↦ (hWsub ha).2) ht
  have hsum_w : addStr w (ρ x.1 w x.2) (ρ y.1 w y.2) ∈ ℱ w :=
    (hℱ.isRing_of_isOpen hwo).1.2.1 hrxw hryw
  have hsum_W : addStr W (ρ U W s) (ρ V W t) ∈ ℱ W :=
    (hℱ.isRing_of_isOpen hWo).1.2.1 hrUW hrVW
  rw [directLimClass_eq_iff hℱ hI hwI hsum_w hW hsum_W]
  obtain ⟨Z, hZI, hZsub, heq₁, heq₂⟩ :=
    exists_common_refinement_of_rel hℱ hI hU hs hV ht hW hWsub hx hy hwI hwx hwy
  have hZo := hI.isOpen_of_mem hZI
  have hhom_w := hℱ.isRingHom_res hwo hZo (fun a ha ↦ (hZsub ha).1)
  have hhom_W := hℱ.isRingHom_res hWo hZo (fun a ha ↦ (hZsub ha).2)
  refine ⟨Z, hZI, hZsub, ?_⟩
  rw [hhom_w.2.2.2.1 hrxw hryw, hhom_W.2.2.2.1 hrUW hrVW, heq₁, heq₂]

/-- Representative-independent evaluation of `directLimMul`: for any `U, V ∈ I`, `s ∈ ℱ U`,
`t ∈ ℱ V`, and any common refinement `W ∈ I` with `W ⊆ U ∩ V`, the product of `⌊U, s⌋` and `⌊V, t⌋`
is `⌊W, mulStr W (ρ U W s) (ρ V W t)⌋`. -/
theorem directLimMul_class
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V W : Set α} {s t : β}
    (hU : U ∈ I) (hs : s ∈ ℱ U) (hV : V ∈ I) (ht : t ∈ ℱ V)
    (hW : W ∈ I) (hWsub : W ⊆ U ∩ V) :
    directLimMul ρ mulStr I ℱ (directLimClass ρ I ℱ U s) (directLimClass ρ I ℱ V t) =
      directLimClass ρ I ℱ W (mulStr W (ρ U W s) (ρ V W t)) := by
  classical
  have hne : (directLimClass ρ I ℱ U s).Nonempty ∧ (directLimClass ρ I ℱ V t).Nonempty :=
    ⟨directLimClass_nonempty hU hs, directLimClass_nonempty hV ht⟩
  rw [directLimMul_def, dite_eq_left_of_eq_true (eq_true hne)]
  set x := hne.1.some
  set y := hne.2.some
  set w := getLowerBound I x.1 y.1
  have hx : directLimRel ρ I ℱ (U, s) x := hne.1.some_mem
  have hy : directLimRel ρ I ℱ (V, t) y := hne.2.some_mem
  obtain ⟨hwI, hwx, hwy⟩ := getLowerBound_spec hI hx.1.2 hy.1.2
  have hwo := hI.isOpen_of_mem hwI
  have hWo := hI.isOpen_of_mem hW
  have hrxw : ρ x.1 w x.2 ∈ ℱ w := hℱ.res_mem (hI.isOpen_of_mem hx.1.2) hwo hwx hx.2.1.2
  have hryw : ρ y.1 w y.2 ∈ ℱ w := hℱ.res_mem (hI.isOpen_of_mem hy.1.2) hwo hwy hy.2.1.2
  have hrUW : ρ U W s ∈ ℱ W :=
    hℱ.res_mem (hI.isOpen_of_mem hU) hWo (fun a ha ↦ (hWsub ha).1) hs
  have hrVW : ρ V W t ∈ ℱ W :=
    hℱ.res_mem (hI.isOpen_of_mem hV) hWo (fun a ha ↦ (hWsub ha).2) ht
  have hprod_w : mulStr w (ρ x.1 w x.2) (ρ y.1 w y.2) ∈ ℱ w :=
    (hℱ.isRing_of_isOpen hwo).2.1.2.1 hrxw hryw
  have hprod_W : mulStr W (ρ U W s) (ρ V W t) ∈ ℱ W :=
    (hℱ.isRing_of_isOpen hWo).2.1.2.1 hrUW hrVW
  rw [directLimClass_eq_iff hℱ hI hwI hprod_w hW hprod_W]
  obtain ⟨Z, hZI, hZsub, heq₁, heq₂⟩ :=
    exists_common_refinement_of_rel hℱ hI hU hs hV ht hW hWsub hx hy hwI hwx hwy
  have hZo := hI.isOpen_of_mem hZI
  have hhom_w := hℱ.isRingHom_res hwo hZo (fun a ha ↦ (hZsub ha).1)
  have hhom_W := hℱ.isRingHom_res hWo hZo (fun a ha ↦ (hZsub ha).2)
  refine ⟨Z, hZI, hZsub, ?_⟩
  rw [hhom_w.2.2.2.2.2.1 hrxw hryw, hhom_W.2.2.2.2.2.1 hrUW hrVW, heq₁, heq₂]

/-- Same-set evaluation of `directLimAdd` on two sections over the same `W ∈ I`. -/
theorem directLimAdd_same
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {W : Set α} {s t : β} (hW : W ∈ I) (hs : s ∈ ℱ W) (ht : t ∈ ℱ W) :
    directLimAdd ρ addStr I ℱ (directLimClass ρ I ℱ W s) (directLimClass ρ I ℱ W t) =
      directLimClass ρ I ℱ W (addStr W s t) := by
  have hWo := hI.isOpen_of_mem hW
  rw [directLimAdd_class hℱ hI hW hs hW ht hW (Set.subset_inter Set.Subset.rfl Set.Subset.rfl),
    hℱ.res_id hWo hs, hℱ.res_id hWo ht]

/-- Same-set evaluation of `directLimMul` on two sections over the same `W ∈ I`. -/
theorem directLimMul_same
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {W : Set α} {s t : β} (hW : W ∈ I) (hs : s ∈ ℱ W) (ht : t ∈ ℱ W) :
    directLimMul ρ mulStr I ℱ (directLimClass ρ I ℱ W s) (directLimClass ρ I ℱ W t) =
      directLimClass ρ I ℱ W (mulStr W s t) := by
  have hWo := hI.isOpen_of_mem hW
  rw [directLimMul_class hℱ hI hW hs hW ht hW (Set.subset_inter Set.Subset.rfl Set.Subset.rfl),
    hℱ.res_id hWo hs, hℱ.res_id hWo ht]

/-- The zero equivalence class `⌊U, zeroStr U⌋` in the direct limit is independent of `U ∈ I`. -/
theorem directLimClass_zero_eq
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} (hU : U ∈ I) (hV : V ∈ I) :
    directLimClass ρ I ℱ U (zeroStr U) = directLimClass ρ I ℱ V (zeroStr V) := by
  have hUo := hI.isOpen_of_mem hU
  have hVo := hI.isOpen_of_mem hV
  rw [directLimClass_eq_iff hℱ hI hU (hℱ.isRing_of_isOpen hUo).1.1
    hV (hℱ.isRing_of_isOpen hVo).1.1]
  obtain ⟨W, hW, hWsub⟩ := hI.exists_subset_inter hU hV
  have hWo := hI.isOpen_of_mem hW
  refine ⟨W, hW, hWsub, ?_⟩
  rw [(hℱ.isRingHom_res hUo hWo (fun a ha ↦ (hWsub ha).1)).2.2.2.2.1,
    (hℱ.isRingHom_res hVo hWo (fun a ha ↦ (hWsub ha).2)).2.2.2.2.1]

/-- The multiplicative-unit equivalence class `⌊U, oneStr U⌋` in the direct limit is independent of
`U ∈ I`. -/
theorem directLimClass_one_eq
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} (hU : U ∈ I) (hV : V ∈ I) :
    directLimClass ρ I ℱ U (oneStr U) = directLimClass ρ I ℱ V (oneStr V) := by
  have hUo := hI.isOpen_of_mem hU
  have hVo := hI.isOpen_of_mem hV
  rw [directLimClass_eq_iff hℱ hI hU (hℱ.isRing_of_isOpen hUo).2.1.1
    hV (hℱ.isRing_of_isOpen hVo).2.1.1]
  obtain ⟨W, hW, hWsub⟩ := hI.exists_subset_inter hU hV
  have hWo := hI.isOpen_of_mem hW
  refine ⟨W, hW, hWsub, ?_⟩
  rw [(hℱ.isRingHom_res hUo hWo (fun a ha ↦ (hWsub ha).1)).2.2.2.2.2.2,
    (hℱ.isRingHom_res hVo hWo (fun a ha ↦ (hWsub ha).2)).2.2.2.2.2.2]

/-! ### Ring structure on the direct limit -/

/-- For any presheaf of rings `ℱ` over a downward-directed open family `I` and any `U ∈ I`, the
direct limit `(directLimCarrier ρ I ℱ, directLimAdd, directLimMul, ⌊U, zeroStr U⌋, ⌊U, oneStr U⌋)`
is a carrier-set ring. -/
theorem directLim_isRing
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U : Set α} (hU : U ∈ I) :
    IsRing (directLimCarrier ρ I ℱ)
      (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
      (directLimClass ρ I ℱ U (zeroStr U)) (directLimClass ρ I ℱ U (oneStr U)) := by
  have hUo := hI.isOpen_of_mem hU
  refine ⟨⟨directLimClass_mem hU (hℱ.isRing_of_isOpen hUo).1.1, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨directLimClass_mem hU (hℱ.isRing_of_isOpen hUo).2.1.1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro X Y hX hY
    obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
    rw [directLimAdd_same hℱ hI hW ha hc]
    exact directLimClass_mem hW ((hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)).1.2.1 ha hc)
  · intro X Y Z hX hY hZ
    obtain ⟨W, hW, a, ha, c, hc, d, hd, rfl, rfl, rfl⟩ := exists_common_rep₃ hℱ hI hX hY hZ
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimAdd_same hℱ hI hW ha hc, directLimAdd_same hℱ hI hW (hRW.1.2.1 ha hc) hd,
      directLimAdd_same hℱ hI hW hc hd, directLimAdd_same hℱ hI hW ha (hRW.1.2.1 hc hd),
      hRW.1.2.2.1 ha hc hd]
  · intro X Y hX hY
    obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
    rw [directLimAdd_same hℱ hI hW ha hc, directLimAdd_same hℱ hI hW hc ha,
      (hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)).1.2.2.2.1 ha hc]
  · rintro _ ⟨W, hW, a, ha, rfl⟩
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimClass_zero_eq hℱ hI hU hW, directLimAdd_same hℱ hI hW hRW.1.1 ha,
      hRW.1.2.2.2.2.1 ha]
  · rintro _ ⟨W, hW, a, ha, rfl⟩
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    obtain ⟨a', ha', hsum⟩ := hRW.1.2.2.2.2.2 a ha
    refine ⟨directLimClass ρ I ℱ W a', directLimClass_mem hW ha', ?_⟩
    rw [directLimAdd_same hℱ hI hW ha ha', hsum, directLimClass_zero_eq hℱ hI hW hU]
  · intro X Y hX hY
    obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
    rw [directLimMul_same hℱ hI hW ha hc]
    exact directLimClass_mem hW ((hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)).2.1.2.1 ha hc)
  · intro X Y Z hX hY hZ
    obtain ⟨W, hW, a, ha, c, hc, d, hd, rfl, rfl, rfl⟩ := exists_common_rep₃ hℱ hI hX hY hZ
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimMul_same hℱ hI hW ha hc, directLimMul_same hℱ hI hW (hRW.2.1.2.1 ha hc) hd,
      directLimMul_same hℱ hI hW hc hd, directLimMul_same hℱ hI hW ha (hRW.2.1.2.1 hc hd),
      hRW.2.1.2.2.1 ha hc hd]
  · rintro _ ⟨W, hW, a, ha, rfl⟩
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimClass_one_eq hℱ hI hU hW, directLimMul_same hℱ hI hW hRW.2.1.1 ha,
      hRW.2.1.2.2.2.1 ha]
  · rintro _ ⟨W, hW, a, ha, rfl⟩
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimClass_one_eq hℱ hI hU hW, directLimMul_same hℱ hI hW ha hRW.2.1.1,
      hRW.2.1.2.2.2.2 ha]
  · intro X Y Z hX hY hZ
    obtain ⟨W, hW, a, ha, c, hc, d, hd, rfl, rfl, rfl⟩ := exists_common_rep₃ hℱ hI hX hY hZ
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimAdd_same hℱ hI hW hc hd, directLimMul_same hℱ hI hW ha (hRW.1.2.1 hc hd),
      directLimMul_same hℱ hI hW ha hc, directLimMul_same hℱ hI hW ha hd,
      directLimAdd_same hℱ hI hW (hRW.2.1.2.1 ha hc) (hRW.2.1.2.1 ha hd),
      hRW.2.2.1 ha hc hd]
  · intro X Y Z hX hY hZ
    obtain ⟨W, hW, a, ha, c, hc, d, hd, rfl, rfl, rfl⟩ := exists_common_rep₃ hℱ hI hX hY hZ
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimAdd_same hℱ hI hW ha hc, directLimMul_same hℱ hI hW (hRW.1.2.1 ha hc) hd,
      directLimMul_same hℱ hI hW ha hd, directLimMul_same hℱ hI hW hc hd,
      directLimAdd_same hℱ hI hW (hRW.2.1.2.1 ha hd) (hRW.2.1.2.1 hc hd),
      hRW.2.2.2 ha hc hd]

/-- Specialization of `directLim_isRing` to an explicit-carrier sheaf of rings. -/
theorem IsSheafOfRings.directLim_isRing
    (hℱ : IsSheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U : Set α} (hU : U ∈ I) :
    IsRing (directLimCarrier ρ I ℱ)
      (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
      (directLimClass ρ I ℱ U (zeroStr U)) (directLimClass ρ I ℱ U (oneStr U)) :=
  Papers.arxiv_2104_09366.directLim_isRing hℱ.isPresheafOfRings hI hU

/-- When every section ring `ℱ W` (`W ∈ I`) is commutative, the direct limit over `I` is a
commutative carrier-set ring. -/
theorem directLim_isCommRing
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    (hcomm : ∀ ⦃W : Set α⦄, W ∈ I → IsCommRing (ℱ W) (addStr W) (mulStr W) (zeroStr W) (oneStr W))
    {U : Set α} (hU : U ∈ I) :
    IsCommRing (directLimCarrier ρ I ℱ)
      (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
      (directLimClass ρ I ℱ U (zeroStr U)) (directLimClass ρ I ℱ U (oneStr U)) := by
  refine ⟨directLim_isRing hℱ hI hU, fun X Y hX hY ↦ ?_⟩
  obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
  rw [directLimMul_same hℱ hI hW ha hc, directLimMul_same hℱ hI hW hc ha, (hcomm hW).2 ha hc]

end DirectLimOpsAPI

/-! ### Canonical cocone maps and universal property -/

/-- Canonical map sending a section `x ∈ ℱ U` (`U ∈ I`) to its equivalence class `⌊U, x⌋` in the
direct limit. -/
def canonicalFun {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (U : Set α) (x : β) : Set (Set α × β) :=
  directLimClass ρ I ℱ U x

/-- Definitional unfolding of `canonicalFun`. -/
theorem canonicalFun_def {α : Type u} {β : Type v}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (U : Set α) (x : β) :
    canonicalFun ρ I ℱ U x = directLimClass ρ I ℱ U x :=
  rfl

/-- Induced map out of `directLimCarrier ρ I ℱ` associated to a compatible cocone `ψ`, choosing a
representative `(U, x)` of each nonempty class `C ∈ directLimCarrier ρ I ℱ` and returning `ψ U x`
(defaulting to `dflt` outside `directLimCarrier ρ I ℱ`). -/
noncomputable def directLimDesc {α : Type u} {β : Type v} {γ : Type w}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (ψ : Set α → β → γ) (dflt : γ) (C : Set (Set α × β)) : γ :=
  @dite γ (C ∈ directLimCarrier ρ I ℱ ∧ C.Nonempty) (Classical.propDecidable _)
    (fun h ↦
      let r := h.2.some
      ψ r.1 r.2)
    (fun _ ↦ dflt)

/-- Definitional unfolding of `directLimDesc`. -/
theorem directLimDesc_def {α : Type u} {β : Type v} {γ : Type w}
    (ρ : Set α → Set α → β → β) (I : Set (Set α)) (ℱ : Set α → Set β)
    (ψ : Set α → β → γ) (dflt : γ) (C : Set (Set α × β)) :
    directLimDesc ρ I ℱ ψ dflt C =
      @dite γ (C ∈ directLimCarrier ρ I ℱ ∧ C.Nonempty) (Classical.propDecidable _)
        (fun h ↦
          let r := h.2.some
          ψ r.1 r.2)
        (fun _ ↦ dflt) :=
  rfl

section UniversalPropertyAPI

variable {α : Type u} {β : Type v} {γ : Type w}
  {S : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}
  {I : Set (Set α)}

/-- For every `U ∈ I` and `V ∈ I`, `canonicalFun ρ I ℱ U` is a carrier-set ring homomorphism from
`ℱ U` into the direct limit over `I`. -/
theorem canonicalFun_isRingHom
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} (hU : U ∈ I) (hV : V ∈ I) :
    IsRingHom (canonicalFun ρ I ℱ U)
      (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
      (directLimCarrier ρ I ℱ) (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
      (directLimClass ρ I ℱ V (zeroStr V)) (directLimClass ρ I ℱ V (oneStr V)) :=
  ⟨hℱ.isRing_of_isOpen (hI.isOpen_of_mem hU),
    directLim_isRing hℱ hI hV,
    fun _ hx ↦ directLimClass_mem hU hx,
    fun _ _ hx hy ↦ (directLimAdd_same hℱ hI hU hx hy).symm,
    directLimClass_zero_eq hℱ hI hU hV,
    fun _ _ hx hy ↦ (directLimMul_same hℱ hI hU hx hy).symm,
    directLimClass_one_eq hℱ hI hU hV⟩

/-- The canonical maps `canonicalFun` form a compatible cocone with the restriction maps `ρ`. -/
theorem canonicalFun_comp_res
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {U V : Set α} {x : β}
    (hU : U ∈ I) (hV : V ∈ I) (hVU : V ⊆ U) (hx : x ∈ ℱ U) :
    (canonicalFun ρ I ℱ V ∘ ρ U V) x = canonicalFun ρ I ℱ U x :=
  directLimClass_res_eq hℱ hI hU hV hVU hx

/-- On any equivalence class `directLimClass ρ I ℱ U x` (`U ∈ I`, `x ∈ ℱ U`), `directLimDesc`
evaluates to `ψ U x` whenever `ψ` commutes with restrictions on `I`. -/
theorem directLimDesc_class
    {ψ : Set α → β → γ} (dflt : γ)
    (hcompat : ∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (ψ V ∘ ρ U V) x = ψ U x)
    {U : Set α} {x : β} (hU : U ∈ I) (hx : x ∈ ℱ U) :
    directLimDesc ρ I ℱ ψ dflt (directLimClass ρ I ℱ U x) = ψ U x := by
  classical
  have hcond : directLimClass ρ I ℱ U x ∈ directLimCarrier ρ I ℱ ∧
      (directLimClass ρ I ℱ U x).Nonempty :=
    ⟨directLimClass_mem hU hx, directLimClass_nonempty hU hx⟩
  rw [directLimDesc_def, dite_eq_left_of_eq_true (eq_true hcond)]
  set r := hcond.2.some
  have hr : directLimRel ρ I ℱ (U, x) r := hcond.2.some_mem
  rcases hr with ⟨⟨_, hrI⟩, ⟨_, hrs⟩, W, hWI, hWsub, heq⟩
  calc ψ r.1 r.2
      = (ψ W ∘ ρ r.1 W) r.2 := (hcompat hrI hWI (fun a ha ↦ (hWsub ha).2) hrs).symm
    _ = (ψ W ∘ ρ U W) x := by simp only [Function.comp_apply, heq]
    _ = ψ U x := hcompat hU hWI (fun a ha ↦ (hWsub ha).1) hx

/-- `directLimDesc` is an extensional carrier map into `A` taking default value `dflt` outside
`directLimCarrier ρ I ℱ`. -/
theorem directLimDesc_isExtMap
    {A : Set γ} {addA mulA : γ → γ → γ} {zeroA oneA : γ}
    {ψ : Set α → β → γ} (dflt : γ)
    (hψ : ∀ ⦃U : Set α⦄, U ∈ I →
      IsRingHom (ψ U) (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        A addA mulA zeroA oneA)
    (hcompat : ∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (ψ V ∘ ρ U V) x = ψ U x) :
    IsExtMap (directLimDesc ρ I ℱ ψ dflt) (directLimCarrier ρ I ℱ) A dflt := by
  refine ⟨?_, fun C hC ↦ ?_⟩
  · rintro _ ⟨U, hU, x, hx, rfl⟩
    rw [directLimDesc_class dflt hcompat hU hx]
    exact (hψ hU).2.2.1 hx
  · classical
    have hnot : ¬ (C ∈ directLimCarrier ρ I ℱ ∧ C.Nonempty) := fun h ↦ hC h.1
    rw [directLimDesc_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- `directLimDesc` is a carrier-set ring homomorphism from the direct limit into `A`. -/
theorem directLimDesc_isRingHom
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {A : Set γ} {addA mulA : γ → γ → γ} {zeroA oneA : γ}
    (hA : IsRing A addA mulA zeroA oneA)
    {ψ : Set α → β → γ} (dflt : γ)
    (hψ : ∀ ⦃U : Set α⦄, U ∈ I →
      IsRingHom (ψ U) (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        A addA mulA zeroA oneA)
    (hcompat : ∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (ψ V ∘ ρ U V) x = ψ U x)
    {V : Set α} (hV : V ∈ I) :
    IsRingHom (directLimDesc ρ I ℱ ψ dflt)
      (directLimCarrier ρ I ℱ) (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
      (directLimClass ρ I ℱ V (zeroStr V)) (directLimClass ρ I ℱ V (oneStr V))
      A addA mulA zeroA oneA := by
  have hVo := hI.isOpen_of_mem hV
  refine ⟨directLim_isRing hℱ hI hV, hA,
    (directLimDesc_isExtMap dflt hψ hcompat).1, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimAdd_same hℱ hI hW ha hc,
      directLimDesc_class dflt hcompat hW (hRW.1.2.1 ha hc),
      directLimDesc_class dflt hcompat hW ha,
      directLimDesc_class dflt hcompat hW hc,
      (hψ hW).2.2.2.1 ha hc]
  · rw [directLimDesc_class dflt hcompat hV (hℱ.isRing_of_isOpen hVo).1.1,
      (hψ hV).2.2.2.2.1]
  · intro X Y hX hY
    obtain ⟨W, hW, a, ha, c, hc, rfl, rfl⟩ := exists_common_rep₂ hℱ hI hX hY
    have hRW := hℱ.isRing_of_isOpen (hI.isOpen_of_mem hW)
    rw [directLimMul_same hℱ hI hW ha hc,
      directLimDesc_class dflt hcompat hW (hRW.2.1.2.1 ha hc),
      directLimDesc_class dflt hcompat hW ha,
      directLimDesc_class dflt hcompat hW hc,
      (hψ hW).2.2.2.2.2.1 ha hc]
  · rw [directLimDesc_class dflt hcompat hV (hℱ.isRing_of_isOpen hVo).2.1.1,
      (hψ hV).2.2.2.2.2.2]

/-- Universal property of the direct limit of a presheaf of rings (with carrier-extensionality
`IsExtMap`): for every ring `A` and compatible family of ring homomorphisms `ψ U : ℱ U → A`
(`U ∈ I`), there exists a unique extensional ring homomorphism `u` from the direct limit to `A`
factoring every `ψ U` through `canonicalFun ρ I ℱ U`. -/
theorem directLim_universal_property
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {A : Set γ} {addA mulA : γ → γ → γ} {zeroA oneA : γ}
    (hA : IsRing A addA mulA zeroA oneA)
    {ψ : Set α → β → γ}
    (hψ : ∀ ⦃U : Set α⦄, U ∈ I →
      IsRingHom (ψ U) (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        A addA mulA zeroA oneA)
    (hcompat : ∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (ψ V ∘ ρ U V) x = ψ U x)
    {V : Set α} (hV : V ∈ I) (dflt : γ) :
    ∃! u : Set (Set α × β) → γ,
      IsExtMap u (directLimCarrier ρ I ℱ) A dflt ∧
        IsRingHom u (directLimCarrier ρ I ℱ)
          (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
          (directLimClass ρ I ℱ V (zeroStr V)) (directLimClass ρ I ℱ V (oneStr V))
          A addA mulA zeroA oneA ∧
        ∀ U ∈ I, ∀ x ∈ ℱ U, (u ∘ canonicalFun ρ I ℱ U) x = ψ U x := by
  refine ⟨directLimDesc ρ I ℱ ψ dflt,
    ⟨directLimDesc_isExtMap dflt hψ hcompat,
      directLimDesc_isRingHom hℱ hI hA dflt hψ hcompat hV,
      fun U hU x hx ↦ directLimDesc_class dflt hcompat hU hx⟩, ?_⟩
  rintro u' ⟨hu'_ext, _, hu'_fac⟩
  refine (hu'_ext.ext_iff (directLimDesc_isExtMap dflt hψ hcompat)).mpr ?_
  rintro _ ⟨U, hU, x, hx, rfl⟩
  rw [directLimDesc_class dflt hcompat hU hx]
  exact hu'_fac U hU x hx

/-- Carrier-wise universal property of the direct limit of a presheaf of rings: there exists a
carrier-set ring homomorphism `u` from the direct limit to `A` factoring every `ψ U` through
`canonicalFun ρ I ℱ U`, and any other `IsRingHom` with this factorization agrees with `u` on all
elements of `directLimCarrier ρ I ℱ`. -/
theorem directLim_universal_property_exists_unique_on
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    (hI : IsDirectedOpenFamily isOpen I)
    {A : Set γ} {addA mulA : γ → γ → γ} {zeroA oneA : γ}
    (hA : IsRing A addA mulA zeroA oneA)
    {ψ : Set α → β → γ}
    (hψ : ∀ ⦃U : Set α⦄, U ∈ I →
      IsRingHom (ψ U) (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
        A addA mulA zeroA oneA)
    (hcompat : ∀ ⦃U V : Set α⦄ ⦃x : β⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (ψ V ∘ ρ U V) x = ψ U x)
    {V : Set α} (hV : V ∈ I) :
    ∃ u : Set (Set α × β) → γ,
      (IsRingHom u (directLimCarrier ρ I ℱ)
          (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
          (directLimClass ρ I ℱ V (zeroStr V)) (directLimClass ρ I ℱ V (oneStr V))
          A addA mulA zeroA oneA ∧
        ∀ U ∈ I, ∀ x ∈ ℱ U, (u ∘ canonicalFun ρ I ℱ U) x = ψ U x) ∧
      ∀ u' : Set (Set α × β) → γ,
        IsRingHom u' (directLimCarrier ρ I ℱ)
          (directLimAdd ρ addStr I ℱ) (directLimMul ρ mulStr I ℱ)
          (directLimClass ρ I ℱ V (zeroStr V)) (directLimClass ρ I ℱ V (oneStr V))
          A addA mulA zeroA oneA →
        (∀ U ∈ I, ∀ x ∈ ℱ U, (u' ∘ canonicalFun ρ I ℱ U) x = ψ U x) →
        ∀ C ∈ directLimCarrier ρ I ℱ, u' C = u C := by
  refine ⟨directLimDesc ρ I ℱ ψ zeroA,
    ⟨directLimDesc_isRingHom hℱ hI hA zeroA hψ hcompat hV,
      fun U hU x hx ↦ directLimDesc_class zeroA hcompat hU hx⟩, ?_⟩
  rintro u' _ hu'_fac _ ⟨U, hU, x, hx, rfl⟩
  rw [directLimDesc_class zeroA hcompat hU hx]
  exact hu'_fac U hU x hx

end UniversalPropertyAPI

/-! ### Concrete benchmark witnesses and sanity checks -/

section SanityChecks

/-- The direct limit of the constant `Quaternion ℝ` sheaf over `{{()}}` is ring-isomorphic via
`canonicalFun` to the non-commutative ring `Quaternion ℝ`. -/
theorem directLim_singleton_quaternion_isRingIso :
    let ℱ : Set Unit → Set (Quaternion ℝ) :=
      fun U ↦ if U = ∅ then {(0 : Quaternion ℝ)} else Set.univ
    let ρ : Set Unit → Set Unit → Quaternion ℝ → Quaternion ℝ :=
      fun U V x ↦ if V = ∅ then 0 else if U = V then x else 0
    let I : Set (Set Unit) := {{()}}
    IsRingIso (canonicalFun ρ I ℱ {()})
      (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1
      (directLimCarrier ρ I ℱ) (directLimAdd ρ (fun _ x y ↦ x + y) I ℱ)
      (directLimMul ρ (fun _ x y ↦ x * y) I ℱ)
      (directLimClass ρ I ℱ {()} 0) (directLimClass ρ I ℱ {()} 1) := by
  intro ℱ ρ I
  have hne : ({()} : Set Unit) ≠ ∅ := Set.singleton_ne_empty ()
  have hℱ := isSheafOfRings_singleton_quaternion.1.isPresheafOfRings
  have hI : IsDirectedOpenFamily (fun U : Set Unit ↦ U = ∅ ∨ U = {()}) I := by
    refine ⟨?_, ?_⟩
    · rintro U rfl; exact Or.inr rfl
    · rintro U V rfl rfl; exact ⟨{()}, rfl, Set.subset_inter Set.Subset.rfl Set.Subset.rfl⟩
  have hFU : ℱ {()} = Set.univ := by simp [ℱ, hne]
  have hone : (if ({()} : Set Unit) = ∅ then (0 : Quaternion ℝ) else 1) = 1 := by simp [hne]
  have hhom : IsRingHom (canonicalFun ρ I ℱ {()})
      (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1
      (directLimCarrier ρ I ℱ) (directLimAdd ρ (fun _ x y ↦ x + y) I ℱ)
      (directLimMul ρ (fun _ x y ↦ x * y) I ℱ)
      (directLimClass ρ I ℱ {()} 0) (directLimClass ρ I ℱ {()} 1) := by
    have h := canonicalFun_isRingHom hℱ hI (rfl : ({()} : Set Unit) ∈ I)
      (rfl : ({()} : Set Unit) ∈ I)
    change IsRingHom (canonicalFun ρ I ℱ {()}) (ℱ {()}) (· + ·) (· * ·) 0
      (if ({()} : Set Unit) = ∅ then 0 else 1)
      (directLimCarrier ρ I ℱ) (directLimAdd ρ (fun _ x y ↦ x + y) I ℱ)
      (directLimMul ρ (fun _ x y ↦ x * y) I ℱ)
      (directLimClass ρ I ℱ {()} 0)
      (directLimClass ρ I ℱ {()} (if ({()} : Set Unit) = ∅ then 0 else 1)) at h
    rwa [hFU, hone] at h
  have hψ : ∀ ⦃U : Set Unit⦄, U ∈ I →
      IsRingHom _root_.id (ℱ U) (· + ·) (· * ·) 0
        (if U = ∅ then (0 : Quaternion ℝ) else 1)
        (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1 := by
    rintro U rfl; rw [hFU, hone]; exact IsRingHom.id (isRing_univ (Quaternion ℝ))
  have hcompat : ∀ ⦃U V : Set Unit⦄ ⦃x : Quaternion ℝ⦄,
      U ∈ I → V ∈ I → V ⊆ U → x ∈ ℱ U → (_root_.id ∘ ρ U V) x = _root_.id x := by
    rintro U V x rfl rfl _ _; simp [ρ, hne]
  have hdesc : IsRingHom (directLimDesc ρ I ℱ (fun _ ↦ _root_.id) 0)
      (directLimCarrier ρ I ℱ) (directLimAdd ρ (fun _ x y ↦ x + y) I ℱ)
      (directLimMul ρ (fun _ x y ↦ x * y) I ℱ)
      (directLimClass ρ I ℱ {()} 0) (directLimClass ρ I ℱ {()} 1)
      (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1 := by
    have hd := directLimDesc_isRingHom hℱ hI (isRing_univ (Quaternion ℝ)) 0 hψ hcompat
      (rfl : ({()} : Set Unit) ∈ I)
    change IsRingHom (directLimDesc ρ I ℱ (fun _ ↦ _root_.id) 0)
      (directLimCarrier ρ I ℱ) (directLimAdd ρ (fun _ x y ↦ x + y) I ℱ)
      (directLimMul ρ (fun _ x y ↦ x * y) I ℱ)
      (directLimClass ρ I ℱ {()} 0)
      (directLimClass ρ I ℱ {()} (if ({()} : Set Unit) = ∅ then 0 else 1))
      (Set.univ : Set (Quaternion ℝ)) (· + ·) (· * ·) 0 1 at hd
    rwa [hone] at hd
  refine ⟨hhom, directLimDesc ρ I ℱ (fun _ ↦ _root_.id) 0, hdesc, ?_, ?_⟩
  · intro x hx
    have hxF : x ∈ ℱ {()} := by rwa [hFU]
    exact directLimDesc_class (I := I) (ℱ := ℱ) (ρ := ρ) 0 hcompat
      (rfl : ({()} : Set Unit) ∈ I) hxF
  · rintro _ ⟨U, rfl, x, hx, rfl⟩
    rw [directLimDesc_class (I := I) (ℱ := ℱ) (ρ := ρ) 0 hcompat
      (rfl : ({()} : Set Unit) ∈ I) hx]
    rfl

/-- Negative sanity check: two disjoint nonempty singletons `{{false}, {true}}` without `∅` fail
`IsDirectedOpenFamily`. -/
theorem not_isDirectedOpenFamily_disjoint_singletons :
    ¬ IsDirectedOpenFamily (fun _ : Set Bool ↦ True) {{false}, {true}} := by
  intro hI
  obtain ⟨W, hW, hsub⟩ := hI.exists_subset_inter (Or.inl rfl) (Or.inr rfl)
  rcases hW with rfl | rfl
  · have hmem := (hsub rfl).2; simp at hmem
  · have hmem := (hsub rfl).1; simp at hmem

end SanityChecks

end Papers.arxiv_2104_09366
