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

public import Papers.arxiv_2104_09366.RingedSpaceAndStalk
public import Papers.arxiv_2104_09366.StructureSheaf

/-!
# Locally Ringed Spaces, Stalks of Structure Sheaves, and Morphisms

Explicit-carrier locally ringed spaces, open-subspace restrictions, the canonical ring isomorphism
between the stalk of `sheafSpec` at a prime ideal `𝔭` and the localization `R_𝔭`, proof that
`Spec R` is a locally ringed space, and morphisms and isomorphisms of locally ringed spaces from
Section 3 (*Locally Ringed Spaces*) of Bordg, Paulson, and Li (`arXiv:2104.09366v3`).

## Main declarations

- `IsLocallyRingedSpace`, `isLocallyRingedSpace_iff_forall_mem`, `indSheaf_isLocallyRingedSpace`:
  locally ringed spaces on explicit carriers and stability under restriction to open subsets.
- `stalkToLocalRingAt`, `stalkToLocalRingAt_isRingIso`,
  `stalk_at_prime_is_iso_to_local_ring_at_prime`, `stalkAtPrimeRingEquivLocalRingAt`,
  `stalkAtPrimeRingEquivAtPrime`, `spec_isLocallyRingedSpace`: canonical stalk-to-localization ring
  isomorphism for `sheafSpec` and proof that `(specCarrier, isZariskiOpen, sheafSpec)` is a locally
  ringed space.
- `IsLocallyRingedSpaceHom`, `IsLocallyRingedSpaceIso`, `isLocallyRingedSpaceIso_iff_exists_inv`,
  `isLocallyRingedSpaceIso_iff_isRingedSpaceIso`, `indSheaf_self_isLocallyRingedSpaceIso`:
  morphisms and isomorphisms of locally ringed spaces and their categorical inverse equivalence.
- `spec_int_isLocallyRingedSpace`, `isLocallyRingedSpace_singleton_quaternion`: concrete commutative
  (`Spec ℤ`) and non-commutative (`Quaternion ℝ`) locally ringed space witnesses.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`:
  - `locale locally_ringed_space` (lines 1061–1069): `IsLocallyRingedSpace`.
  - `\label{prop:keyprop}` and `lemma stalk_at_prime_is_iso_to_local_ring_at_prime`
    (lines 1073–1100): `stalkToLocalRingAt`, `stalkToLocalRingAt_isRingIso`,
    `stalk_at_prime_is_iso_to_local_ring_at_prime`.
  - `lemma spec_is_locally_ringed_space` (lines 1112–1123): `spec_isLocallyRingedSpace`.
  - `locale morphism_locally_ringed_spaces` (lines 1165–1177): `IsLocallyRingedSpaceHom`.
  - Remark and `locale iso_locally_ringed_spaces` (lines 1179–1189): `IsLocallyRingedSpaceIso`,
    `isLocallyRingedSpaceIso_iff_exists_inv`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w z u₁ v₁

/-! ### 1. Locally ringed spaces and open restrictions -/

/-- Explicit-carrier locally ringed space `(X, isOpen, 𝒪X, ...)`: a ringed space whose stalk at
every point `x` represented over any open neighborhood `U` of `x` is a carrier-set local ring. -/
def IsLocallyRingedSpace {α : Type u} {β : Type v} (X : Set α) (isOpen : Set α → Prop)
    (𝒪X : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β) : Prop :=
  IsRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
    ∀ ⦃x : α⦄ ⦃U : Set α⦄, x ∈ U → isOpen U →
      IsLocalCarrierRing (stalkCarrier isOpen ρ 𝒪X x)
        (stalkAdd isOpen ρ addStr 𝒪X x) (stalkMul isOpen ρ mulStr 𝒪X x)
        (stalkZero isOpen ρ zeroStr 𝒪X x U) (stalkOne isOpen ρ oneStr 𝒪X x U)

/-- Definitional unfolding of `IsLocallyRingedSpace`. -/
theorem isLocallyRingedSpace_def {α : Type u} {β : Type v} (X : Set α) (isOpen : Set α → Prop)
    (𝒪X : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β) :
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr =
      (IsRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ ⦃x : α⦄ ⦃U : Set α⦄, x ∈ U → isOpen U →
          IsLocalCarrierRing (stalkCarrier isOpen ρ 𝒪X x)
            (stalkAdd isOpen ρ addStr 𝒪X x) (stalkMul isOpen ρ mulStr 𝒪X x)
            (stalkZero isOpen ρ zeroStr 𝒪X x U) (stalkOne isOpen ρ oneStr 𝒪X x U)) := rfl

/-- Logical characterization of `IsLocallyRingedSpace`. -/
@[simp, grind =]
theorem isLocallyRingedSpace_iff {α : Type u} {β : Type v} (X : Set α) (isOpen : Set α → Prop)
    (𝒪X : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β) :
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ↔
      IsRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ ⦃x : α⦄ ⦃U : Set α⦄, x ∈ U → isOpen U →
          IsLocalCarrierRing (stalkCarrier isOpen ρ 𝒪X x)
            (stalkAdd isOpen ρ addStr 𝒪X x) (stalkMul isOpen ρ mulStr 𝒪X x)
            (stalkZero isOpen ρ zeroStr 𝒪X x U) (stalkOne isOpen ρ oneStr 𝒪X x U) := Iff.rfl

section LocallyRingedSpaceAPI

variable {α : Type u} {β : Type v} {X : Set α} {isOpen : Set α → Prop}
  {𝒪X : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}

/-- Underlying `IsRingedSpace` of an `IsLocallyRingedSpace`. -/
theorem IsLocallyRingedSpace.isRingedSpace
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr) :
    IsRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr := h.1

/-- Underlying `IsSheafOfRings` of an `IsLocallyRingedSpace`. -/
theorem IsLocallyRingedSpace.isSheafOfRings
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr) :
    IsSheafOfRings X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr := h.1.isSheafOfRings

/-- Underlying `IsPresheafOfRings` of an `IsLocallyRingedSpace`. -/
theorem IsLocallyRingedSpace.isPresheafOfRings
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr) :
    IsPresheafOfRings X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr := h.1.isPresheafOfRings

/-- Underlying `IsTopSpace` of an `IsLocallyRingedSpace`. -/
theorem IsLocallyRingedSpace.isTopSpace
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr) :
    IsTopSpace X isOpen := h.1.isTopSpace

/-- Every stalk of an `IsLocallyRingedSpace` over any open neighborhood `U` of `x` is local. -/
theorem IsLocallyRingedSpace.stalk_isLocalCarrierRing
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U : Set α} (hxU : x ∈ U) (hU : isOpen U) :
    IsLocalCarrierRing (stalkCarrier isOpen ρ 𝒪X x)
      (stalkAdd isOpen ρ addStr 𝒪X x) (stalkMul isOpen ρ mulStr 𝒪X x)
      (stalkZero isOpen ρ zeroStr 𝒪X x U) (stalkOne isOpen ρ oneStr 𝒪X x U) :=
  h.2 hxU hU

/-- Characterization of `IsLocallyRingedSpace` quantifying over points `x ∈ X` with ambient
neighborhood `X`. -/
theorem isLocallyRingedSpace_iff_forall_mem :
    IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ↔
      IsRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr ∧
        ∀ x ∈ X, IsLocalCarrierRing (stalkCarrier isOpen ρ 𝒪X x)
          (stalkAdd isOpen ρ addStr 𝒪X x) (stalkMul isOpen ρ mulStr 𝒪X x)
          (stalkZero isOpen ρ zeroStr 𝒪X x X) (stalkOne isOpen ρ oneStr 𝒪X x X) := by
  refine ⟨fun h ↦ ⟨h.1, fun x hx ↦ h.2 hx h.isTopSpace.isOpen_carrier⟩, ?_⟩
  rintro ⟨hR, hloc⟩
  refine ⟨hR, fun x U hxU hU ↦ ?_⟩
  have hxX : x ∈ X := hR.isTopSpace.subset_carrier hU hxU
  have hUX : U ∈ openNhds isOpen x := ⟨hU, hxU⟩
  have hXX : X ∈ openNhds isOpen x := ⟨hR.isTopSpace.isOpen_carrier, hxX⟩
  rw [stalkZero_eq hR.isPresheafOfRings hUX hXX, stalkOne_eq hR.isPresheafOfRings hUX hXX]
  exact hloc x hxX

/-- Restricting a locally ringed space `(X, 𝒪X)` to an open subset `U₀` yields a locally ringed
space on `(U₀, indIsOpen X isOpen U₀, indSheaf 𝒪X U₀)`. -/
theorem indSheaf_isLocallyRingedSpace
    (h : IsLocallyRingedSpace X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr)
    {U₀ : Set α} (hU₀ : isOpen U₀) :
    IsLocallyRingedSpace U₀ (indIsOpen X isOpen U₀) (indSheaf 𝒪X U₀) (indRingMorphisms ρ U₀) b
      (indAddStr addStr U₀) (indMulStr mulStr U₀)
      (indZeroStr zeroStr U₀) (indOneStr oneStr U₀) := by
  refine ⟨indSheaf_isRingedSpace h.isRingedSpace hU₀, fun x V₀ hxV₀ hV₀ ↦ ?_⟩
  have hV₀s := (indIsOpen_iff_of_isOpen h.isTopSpace hU₀).mp hV₀
  have hxU₀ : x ∈ U₀ := hV₀s.1 hxV₀
  have hiso := indSheafStalkToStalk_isRingIso h.isPresheafOfRings hU₀ hxU₀
    ⟨hV₀, hxV₀⟩ ⟨hV₀s.2, hxV₀⟩
  exact isLocalCarrierRing_of_isRingIso (h.stalk_isLocalCarrierRing hxV₀ hV₀s.2) hiso

end LocallyRingedSpaceAPI

/-! ### 2. Stalk of `sheafSpec` at a prime ideal and `spec_isLocallyRingedSpace` -/

/-- Canonical evaluation map from the stalk of `sheafSpec` at `𝔭` to `localRingAtCarrier` at `𝔭`,
sending a germ `[(W, s)]` over an open neighborhood `W` of `𝔭` to `s 𝔭`, and `∅` off the stalk. -/
noncomputable def stalkToLocalRingAt {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (𝔭 : Set α) : Set (Set (Set α) × (Set α → Set (α × α))) → Set (α × α) :=
  directLimDesc (sheafSpecMorphisms R add mul zero one)
    (openNhds (isZariskiOpen R add mul zero one) 𝔭)
    (sheafSpec R add mul zero one) (fun _ s ↦ s 𝔭) ∅

/-- Definitional unfolding of `stalkToLocalRingAt`. -/
theorem stalkToLocalRingAt_def {α : Type u} (R : Set α) (add mul : α → α → α) (zero one : α)
    (𝔭 : Set α) :
    stalkToLocalRingAt R add mul zero one 𝔭 =
      directLimDesc (sheafSpecMorphisms R add mul zero one)
        (openNhds (isZariskiOpen R add mul zero one) 𝔭)
        (sheafSpec R add mul zero one) (fun _ s ↦ s 𝔭) ∅ := rfl

section KeyProposition

variable {α : Type u} {R : Set α} {add mul : α → α → α} {zero one : α}

private lemma stalkToLocalRingAt_compat (R : Set α) (add mul : α → α → α) (zero one : α)
    (𝔭 : Set α) :
    ∀ ⦃W₁ W₂ : Set (Set α)⦄ ⦃s : Set α → Set (α × α)⦄,
      W₁ ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭 →
      W₂ ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭 →
      W₂ ⊆ W₁ → s ∈ sheafSpec R add mul zero one W₁ →
      ((fun _ (t : Set α → Set (α × α)) ↦ t 𝔭) W₂ ∘
        sheafSpecMorphisms R add mul zero one W₁ W₂) s = s 𝔭 := by
  intro W₁ W₂ s _ hW₂ _ hs
  simp only [Function.comp_apply, sheafSpecMorphisms_of_mem hs, restrictSection_of_mem hW₂.2]

/-- On any germ `[(W, s)]` in the stalk of `sheafSpec` at `𝔭`, `stalkToLocalRingAt` evaluates to
`s 𝔭`. -/
theorem stalkToLocalRingAt_class {𝔭 : Set α} {W : Set (Set α)} {s : Set α → Set (α × α)}
    (hW : W ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭)
    (hs : s ∈ sheafSpec R add mul zero one W) :
    stalkToLocalRingAt R add mul zero one 𝔭
        (stalkClass (isZariskiOpen R add mul zero one)
          (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭 W s) =
      s 𝔭 :=
  directLimDesc_class (ψ := fun _ (t : Set α → Set (α × α)) ↦ t 𝔭) ∅
    (stalkToLocalRingAt_compat R add mul zero one 𝔭) hW hs

private lemma evalAtPrime_isRingHom (hR : IsCommRing R add mul zero one) {𝔭 : Set α}
    (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {W : Set (Set α)}
    (hW : W ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭) :
    IsRingHom (fun s : Set α → Set (α × α) ↦ s 𝔭)
      (sheafSpec R add mul zero one W)
      (addSheafSpec R add mul zero W) (mulSheafSpec R add mul zero W)
      (zeroSheafSpec R add mul zero one W) (oneSheafSpec R add mul zero one W)
      (localRingAtCarrier R 𝔭 add mul zero)
      (localRingAtAdd R 𝔭 add mul zero) (localRingAtMul R 𝔭 add mul zero)
      (localRingAtZero R 𝔭 add mul zero one) (localRingAtOne R 𝔭 add mul zero one) := by
  refine ⟨sheafSpec_isRing hR hW.1, (localRingAt_isCommRing h𝔭).1,
    fun s hs ↦ hs.1.1 𝔭 hW.2,
    fun s₁ s₂ _ _ ↦ addSheafSpec_of_mem hW.2,
    zeroSheafSpec_of_mem hW.2,
    fun s₁ s₂ _ _ ↦ mulSheafSpec_of_mem hW.2,
    oneSheafSpec_of_mem hW.2⟩

/-- `stalkToLocalRingAt` is a carrier-set ring homomorphism from the stalk of `sheafSpec` at `𝔭`
to the local ring `localRingAtCarrier R 𝔭 add mul zero`. -/
theorem stalkToLocalRingAt_isRingHom (hR : IsCommRing R add mul zero one) {𝔭 : Set α}
    (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {V : Set (Set α)}
    (hV : V ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭) :
    IsRingHom (stalkToLocalRingAt R add mul zero one 𝔭)
      (stalkCarrier (isZariskiOpen R add mul zero one)
        (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭)
      (stalkAdd (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (addSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
      (stalkMul (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (mulSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
      (stalkZero (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (zeroSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
      (stalkOne (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (oneSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
      (localRingAtCarrier R 𝔭 add mul zero)
      (localRingAtAdd R 𝔭 add mul zero) (localRingAtMul R 𝔭 add mul zero)
      (localRingAtZero R 𝔭 add mul zero one) (localRingAtOne R 𝔭 add mul zero one) :=
  directLimDesc_isRingHom (sheafSpec_isPresheafOfRings hR)
    (openNhds_isDirectedOpenFamily (zariski_isTopSpace R add mul zero one) 𝔭)
    (localRingAt_isCommRing h𝔭).1 ∅
    (fun _ hW ↦ evalAtPrime_isRingHom hR h𝔭 hW)
    (stalkToLocalRingAt_compat R add mul zero one 𝔭) hV

/-- For every prime ideal `𝔭 ∈ specCarrier R add mul zero one` and open neighborhood `V` of `𝔭`,
`stalkToLocalRingAt` is a carrier-set ring isomorphism from the stalk `(sheafSpec)_𝔭` onto the
local ring `R_𝔭`. -/
theorem stalkToLocalRingAt_isRingIso (hR : IsCommRing R add mul zero one) {𝔭 : Set α}
    (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) (h𝔭V : 𝔭 ∈ V) :
    IsRingIso (stalkToLocalRingAt R add mul zero one 𝔭)
      (stalkCarrier (isZariskiOpen R add mul zero one)
        (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭)
      (stalkAdd (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (addSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
      (stalkMul (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (mulSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
      (stalkZero (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (zeroSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
      (stalkOne (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
        (oneSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
      (localRingAtCarrier R 𝔭 add mul zero)
      (localRingAtAdd R 𝔭 add mul zero) (localRingAtMul R 𝔭 add mul zero)
      (localRingAtZero R 𝔭 add mul zero one) (localRingAtOne R 𝔭 add mul zero one) := by
  have hZ := zariski_isTopSpace R add mul zero one
  have hℱ := sheafSpec_isPresheafOfRings hR
  have hhom := stalkToLocalRingAt_isRingHom hR h𝔭 ⟨hV, h𝔭V⟩
  refine isRingIso_iff_bijOn.mpr ⟨hhom, hhom.2.2.1, fun C₁ hC₁ C₂ hC₂ heq ↦ ?_, fun X hX ↦ ?_⟩
  · rw [mem_stalkCarrier_iff] at hC₁ hC₂
    rcases hC₁ with ⟨W₁, hW₁, s₁, hs₁, rfl⟩
    rcases hC₂ with ⟨W₂, hW₂, s₂, hs₂, rfl⟩
    rw [stalkToLocalRingAt_class hW₁ hs₁, stalkToLocalRingAt_class hW₂ hs₂] at heq
    obtain ⟨U₁, hU₁, hU₁W₁, h𝔭U₁, r₁, hr₁, f₁, hf₁, hfrac₁⟩ := hs₁.2 𝔭 hW₁.2
    obtain ⟨U₂, hU₂, hU₂W₂, h𝔭U₂, r₂, hr₂, f₂, hf₂, hfrac₂⟩ := hs₂.2 𝔭 hW₂.2
    have hs₁𝔭 := (hfrac₁ 𝔭 h𝔭U₁).2
    have hs₂𝔭 := (hfrac₂ 𝔭 h𝔭U₂).2
    rw [hs₁𝔭, hs₂𝔭] at heq
    have h𝔭_pr : IsPrimeIdeal R 𝔭 add mul zero one := h𝔭
    obtain ⟨_, _, t, ht, htz⟩ := (locFrac_eq_iff hR h𝔭_pr.isSubmonoid_diff
      hr₁ ⟨hf₁, (hfrac₁ 𝔭 h𝔭U₁).1⟩ hr₂ ⟨hf₂, (hfrac₂ 𝔭 h𝔭U₂).1⟩).mp heq
    let Dt := basicOpenCarrier R add mul zero one t
    let W := (U₁ ∩ U₂) ∩ Dt
    have hWo : isZariskiOpen R add mul zero one W :=
      hZ.isOpen_inter (hZ.isOpen_inter hU₁ hU₂) (isZariskiOpen_basicOpenCarrier hR ht.1)
    have hW_nhd : W ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭 :=
      ⟨hWo, ⟨h𝔭U₁, h𝔭U₂⟩, h𝔭_pr, ht.2⟩
    have hW_sub : W ⊆ W₁ ∩ W₂ :=
      fun _ h𝔮 ↦ ⟨hU₁W₁ h𝔮.1.1, hU₂W₂ h𝔮.1.2⟩
    refine (stalkClass_eq_iff hℱ hW₁ hs₁ hW₂ hs₂).mpr ⟨W, hW_nhd, hW_sub, ?_⟩
    rw [sheafSpecMorphisms_of_mem hs₁, sheafSpecMorphisms_of_mem hs₂]
    have hres₁ := (hℱ.isRingHom_res hW₁.1 hWo fun _ h𝔮 ↦ hU₁W₁ h𝔮.1.1).2.2.1 hs₁
    have hres₂ := (hℱ.isRingHom_res hW₂.1 hWo fun _ h𝔮 ↦ hU₂W₂ h𝔮.1.2).2.2.1 hs₂
    rw [sheafSpecMorphisms_of_mem hs₁] at hres₁
    rw [sheafSpecMorphisms_of_mem hs₂] at hres₂
    refine (piExtSection.ext hres₁.1 hres₂.1).mpr fun 𝔮 h𝔮W ↦ ?_
    rw [restrictSection_of_mem h𝔮W, restrictSection_of_mem h𝔮W,
      (hfrac₁ 𝔮 h𝔮W.1.1).2, (hfrac₂ 𝔮 h𝔮W.1.2).2]
    have h𝔮_pr : IsPrimeIdeal R 𝔮 add mul zero one := h𝔮W.2.1
    exact (locFrac_eq_iff hR h𝔮_pr.isSubmonoid_diff
      hr₁ ⟨hf₁, (hfrac₁ 𝔮 h𝔮W.1.1).1⟩ hr₂ ⟨hf₂, (hfrac₂ 𝔮 h𝔮W.1.2).1⟩).mpr
      ⟨⟨hr₁, hf₁, (hfrac₁ 𝔮 h𝔮W.1.1).1⟩, ⟨hr₂, hf₂, (hfrac₂ 𝔮 h𝔮W.1.2).1⟩, t,
        ⟨ht.1, h𝔮W.2.2⟩, htz⟩
  · rcases hX with ⟨r, hr, f, hf, rfl⟩
    let Df := basicOpenCarrier R add mul zero one f
    have hDf_nhd : Df ∈ openNhds (isZariskiOpen R add mul zero one) 𝔭 :=
      ⟨isZariskiOpen_basicOpenCarrier hR hf.1, h𝔭, hf.2⟩
    have hs_mem := constFracSection_basicOpenCarrier_mem_sheafSpec hR hr hf.1
    refine ⟨stalkClass (isZariskiOpen R add mul zero one)
        (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭
        Df (constFracSection R add mul zero Df r f),
      stalkClass_mem hDf_nhd hs_mem, ?_⟩
    rw [stalkToLocalRingAt_class hDf_nhd hs_mem, constFracSection_of_mem hDf_nhd.2]
    rfl

/-- For every prime ideal `𝔭 ∈ specCarrier R add mul zero one` and Zariski open neighborhood `V` of
`𝔭`, there exists a carrier-set ring isomorphism between the stalk `(sheafSpec)_𝔭` and `R_𝔭`. -/
theorem stalk_at_prime_is_iso_to_local_ring_at_prime (hR : IsCommRing R add mul zero one)
    {𝔭 : Set α} (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) (h𝔭V : 𝔭 ∈ V) :
    ∃ φ : Set (Set (Set α) × (Set α → Set (α × α))) → Set (α × α),
      IsRingIso φ
        (stalkCarrier (isZariskiOpen R add mul zero one)
          (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭)
        (stalkAdd (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
          (addSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
        (stalkMul (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
          (mulSheafSpec R add mul zero) (sheafSpec R add mul zero one) 𝔭)
        (stalkZero (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
          (zeroSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
        (stalkOne (isZariskiOpen R add mul zero one) (sheafSpecMorphisms R add mul zero one)
          (oneSheafSpec R add mul zero one) (sheafSpec R add mul zero one) 𝔭 V)
        (localRingAtCarrier R 𝔭 add mul zero)
        (localRingAtAdd R 𝔭 add mul zero) (localRingAtMul R 𝔭 add mul zero)
        (localRingAtZero R 𝔭 add mul zero one) (localRingAtOne R 𝔭 add mul zero one) :=
  ⟨stalkToLocalRingAt R add mul zero one 𝔭, stalkToLocalRingAt_isRingIso hR h𝔭 hV h𝔭V⟩

/-- Canonical bundled `RingEquiv` between the stalk `↥(stalkCarrier ... 𝔭)` of `sheafSpec` at `𝔭`
and `↥(localRingAtCarrier R 𝔭 add mul zero)`. -/
noncomputable def stalkAtPrimeRingEquivLocalRingAt (hR : IsCommRing R add mul zero one)
    {𝔭 : Set α} (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) (h𝔭V : 𝔭 ∈ V) :
    @RingEquiv
      ↥(stalkCarrier (isZariskiOpen R add mul zero one)
        (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭)
      ↥(localRingAtCarrier R 𝔭 add mul zero)
      (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toMul
      (localRingAt_isCommRing h𝔭).1.toRing.toMul
      (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toAdd
      (localRingAt_isCommRing h𝔭).1.toRing.toAdd :=
  (stalkToLocalRingAt_isRingIso hR h𝔭 hV h𝔭V).toRingEquiv

/-- Canonical bundled `RingEquiv` between the stalk `↥(stalkCarrier ... 𝔭)` of `sheafSpec` at `𝔭`
and Mathlib's `Localization.AtPrime h𝔭.2.1.toIdeal`. -/
noncomputable def stalkAtPrimeRingEquivAtPrime (hR : IsCommRing R add mul zero one)
    {𝔭 : Set α} (h𝔭 : 𝔭 ∈ specCarrier R add mul zero one) {V : Set (Set α)}
    (hV : isZariskiOpen R add mul zero one V) (h𝔭V : 𝔭 ∈ V) :
    @RingEquiv
      ↥(stalkCarrier (isZariskiOpen R add mul zero one)
        (sheafSpecMorphisms R add mul zero one) (sheafSpec R add mul zero one) 𝔭)
      (@Localization.AtPrime ↥R h𝔭.1.toCommRing.toCommSemiring h𝔭.2.1.toIdeal
        ((isPrimeIdeal_iff_isPrime h𝔭.1).mp h𝔭).2)
      (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toMul
      (@localizationCommRing ↥R h𝔭.1.toCommRing
        (@Ideal.primeCompl ↥R h𝔭.1.toCommRing.toSemiring h𝔭.2.1.toIdeal
          ((isPrimeIdeal_iff_isPrime h𝔭.1).mp h𝔭).2)).toMul
      (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toAdd
      (@localizationCommRing ↥R h𝔭.1.toCommRing
        (@Ideal.primeCompl ↥R h𝔭.1.toCommRing.toSemiring h𝔭.2.1.toIdeal
          ((isPrimeIdeal_iff_isPrime h𝔭.1).mp h𝔭).2)).toAdd :=
  @RingEquiv.trans _ _ _
    (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toMul
    (localRingAt_isCommRing h𝔭).1.toRing.toMul
    (stalk_isRing (sheafSpec_isPresheafOfRings hR) ⟨hV, h𝔭V⟩).toRing.toAdd
    (localRingAt_isCommRing h𝔭).1.toRing.toAdd
    (@localizationCommRing ↥R h𝔭.1.toCommRing
      (@Ideal.primeCompl ↥R h𝔭.1.toCommRing.toSemiring h𝔭.2.1.toIdeal
        ((isPrimeIdeal_iff_isPrime h𝔭.1).mp h𝔭).2)).toMul
    (@localizationCommRing ↥R h𝔭.1.toCommRing
      (@Ideal.primeCompl ↥R h𝔭.1.toCommRing.toSemiring h𝔭.2.1.toIdeal
        ((isPrimeIdeal_iff_isPrime h𝔭.1).mp h𝔭).2)).toAdd
    (stalkAtPrimeRingEquivLocalRingAt hR h𝔭 hV h𝔭V)
    (localRingAtEquivAtPrime h𝔭)

/-- For every carrier-set commutative ring `(R, add, mul, zero, one)`, the prime spectrum
`(specCarrier R ..., isZariskiOpen R ..., sheafSpec R ..., ...)` is a locally ringed space. -/
theorem spec_isLocallyRingedSpace (hR : IsCommRing R add mul zero one) :
    IsLocallyRingedSpace (specCarrier R add mul zero one) (isZariskiOpen R add mul zero one)
      (sheafSpec R add mul zero one) (sheafSpecMorphisms R add mul zero one) sheafSpecBot
      (addSheafSpec R add mul zero) (mulSheafSpec R add mul zero)
      (zeroSheafSpec R add mul zero one) (oneSheafSpec R add mul zero one) := by
  refine ⟨sheafSpec_isSheaf hR, fun 𝔭 V h𝔭V hV ↦ ?_⟩
  have h𝔭 : 𝔭 ∈ specCarrier R add mul zero one :=
    (zariski_isTopSpace R add mul zero one).subset_carrier hV h𝔭V
  exact isLocalCarrierRing_of_isRingIso (localRingAt_isLocalCarrierRing h𝔭)
    (stalkToLocalRingAt_isRingIso hR h𝔭 hV h𝔭V)

end KeyProposition

/-! ### 3. Morphisms and isomorphisms of locally ringed spaces -/

/-- Morphism `(f, φf)` of locally ringed spaces from `(X, 𝒪X)` to `(Y, 𝒪Y)`: a morphism of ringed
spaces between locally ringed spaces such that the induced stalk map `φ_{f, x} : 𝒪_{Y, f x} →
𝒪_{X, x}` is a local ring homomorphism for every `x ∈ X` and open neighborhood `V` of `f x`. -/
def IsLocallyRingedSpaceHom {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
    (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β)
    (Y : Set γ) (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ)
    (addY mulY : Set γ → δ → δ → δ) (zeroY oneY : Set γ → δ)
    (f : α → γ) (φf : Set γ → δ → β) : Prop :=
  IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
    IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
    ∀ ⦃x : α⦄ ⦃V : Set γ⦄, x ∈ X → isOpenY V → f x ∈ V →
      IsLocalCarrierRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
        (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
        (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
        (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
        (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
        (stalkMul isOpenX ρX mulX 𝒪X x)
        (stalkZero isOpenX ρX zeroX 𝒪X x (preimageIn X f V))
        (stalkOne isOpenX ρX oneX 𝒪X x (preimageIn X f V))

/-- Isomorphism `(f, φf)` of locally ringed spaces: a morphism of locally ringed spaces such that
`f` is a homeomorphism and `φf` is an isomorphism of sheaves of rings. -/
def IsLocallyRingedSpaceIso {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
    (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β)
    (Y : Set γ) (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ)
    (addY mulY : Set γ → δ → δ → δ) (zeroY oneY : Set γ → δ)
    (f : α → γ) (φf : Set γ → δ → β) : Prop :=
  IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
    IsHomeomorphism X isOpenX Y isOpenY f ∧
    IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f) bX
      (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf

section LocallyRingedSpaceMorphismsDefs

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
  (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
  (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β)
  (Y : Set γ) (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ)
  (addY mulY : Set γ → δ → δ → δ) (zeroY oneY : Set γ → δ)
  (f : α → γ) (φf : Set γ → δ → β)

/-- Definitional unfolding of `IsLocallyRingedSpaceHom`. -/
theorem isLocallyRingedSpaceHom_def :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf =
      (IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
        IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
        IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        ∀ ⦃x : α⦄ ⦃V : Set γ⦄, x ∈ X → isOpenY V → f x ∈ V →
          IsLocalCarrierRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
            (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
            (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
            (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
            (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
            (stalkMul isOpenX ρX mulX 𝒪X x)
            (stalkZero isOpenX ρX zeroX 𝒪X x (preimageIn X f V))
            (stalkOne isOpenX ρX oneX 𝒪X x (preimageIn X f V))) := rfl

/-- Logical characterization of `IsLocallyRingedSpaceHom`. -/
@[simp, grind =]
theorem isLocallyRingedSpaceHom_iff :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
        IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
        IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        ∀ ⦃x : α⦄ ⦃V : Set γ⦄, x ∈ X → isOpenY V → f x ∈ V →
          IsLocalCarrierRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
            (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
            (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
            (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
            (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
            (stalkMul isOpenX ρX mulX 𝒪X x)
            (stalkZero isOpenX ρX zeroX 𝒪X x (preimageIn X f V))
            (stalkOne isOpenX ρX oneX 𝒪X x (preimageIn X f V)) := Iff.rfl

/-- Definitional unfolding of `IsLocallyRingedSpaceIso`. -/
theorem isLocallyRingedSpaceIso_def :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf =
      (IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        IsHomeomorphism X isOpenX Y isOpenY f ∧
        IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
          (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f) bX
          (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf) :=
  rfl

/-- Logical characterization of `IsLocallyRingedSpaceIso`. -/
@[simp, grind =]
theorem isLocallyRingedSpaceIso_iff :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        IsHomeomorphism X isOpenX Y isOpenY f ∧
        IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
          (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f) bX
          (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf :=
  Iff.rfl

end LocallyRingedSpaceMorphismsDefs

private lemma isLocalCarrierRingHom_congr {α : Type u} {β : Type v} {f f' : α → β}
    {A : Set α} {addA mulA : α → α → α} {zeroA oneA : α}
    {B : Set β} {addB mulB : β → β → β} {zeroB oneB : β}
    (h : IsLocalCarrierRingHom f A addA mulA zeroA oneA B addB mulB zeroB oneB)
    (heq : ∀ a ∈ A, f' a = f a) :
    IsLocalCarrierRingHom f' A addA mulA zeroA oneA B addB mulB zeroB oneB := by
  refine ⟨h.1, h.2.1, h.2.2.1.congr heq, fun 𝔪A 𝔪B h𝔪A h𝔪B ↦ ?_⟩
  have hset : {a ∈ A | f' a ∈ 𝔪B} = {a ∈ A | f a ∈ 𝔪B} := by
    ext a
    exact ⟨fun ha ↦ ⟨ha.1, heq a ha.1 ▸ ha.2⟩, fun ha ↦ ⟨ha.1, (heq a ha.1).symm ▸ ha.2⟩⟩
  rw [hset]
  exact h.2.2.2 h𝔪A h𝔪B

section LocallyRingedSpaceMorphismsAPI

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {ε : Type u₁} {ζ : Type v₁}
  {X : Set α} {isOpenX : Set α → Prop} {𝒪X : Set α → Set β} {ρX : Set α → Set α → β → β} {bX : β}
  {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
  {Y : Set γ} {isOpenY : Set γ → Prop} {𝒪Y : Set γ → Set δ} {ρY : Set γ → Set γ → δ → δ} {bY : δ}
  {addY mulY : Set γ → δ → δ → δ} {zeroY oneY : Set γ → δ}
  {Z : Set ε} {isOpenZ : Set ε → Prop} {𝒪Z : Set ε → Set ζ} {ρZ : Set ε → Set ε → ζ → ζ} {bZ : ζ}
  {addZ mulZ : Set ε → ζ → ζ → ζ} {zeroZ oneZ : Set ε → ζ}
  {f : α → γ} {φf : Set γ → δ → β} {g : γ → ε} {φg : Set ε → ζ → δ}

/-- Source `IsLocallyRingedSpace` projection from `IsLocallyRingedSpaceHom`. -/
theorem IsLocallyRingedSpaceHom.source
    (h : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := h.1

/-- Target `IsLocallyRingedSpace` projection from `IsLocallyRingedSpaceHom`. -/
theorem IsLocallyRingedSpaceHom.target
    (h : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY := h.2.1

/-- Underlying `IsRingedSpaceHom` projection from `IsLocallyRingedSpaceHom`. -/
theorem IsLocallyRingedSpaceHom.isRingedSpaceHom
    (h : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf := h.2.2.1

/-- For any open neighborhoods `V ∈ openNhds isOpenY (f x)` and `U ∈ openNhds isOpenX x` at `x ∈ X`,
the induced stalk map of an `IsLocallyRingedSpaceHom` is a local ring homomorphism. -/
theorem IsLocallyRingedSpaceHom.inducedStalk_isLocalCarrierRingHom
    (h : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} (hx : x ∈ X) {V : Set γ} (hV : V ∈ openNhds isOpenY (f x))
    {U : Set α} (hU : U ∈ openNhds isOpenX x) :
    IsLocalCarrierRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
      (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
      (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
      (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
      (stalkMul isOpenX ρX mulX 𝒪X x) (stalkZero isOpenX ρX zeroX 𝒪X x U)
      (stalkOne isOpenX ρX oneX 𝒪X x U) := by
  have hpre : preimageIn X f V ∈ openNhds isOpenX x :=
    ⟨h.isRingedSpaceHom.isContinuousMap.isOpen_preimageIn hV.1, hx, hV.2⟩
  rw [← stalkZero_eq h.source.isPresheafOfRings hpre hU,
    ← stalkOne_eq h.source.isPresheafOfRings hpre hU]
  exact h.2.2.2 hx hV.1 hV.2

/-- Characterization of `IsLocallyRingedSpaceHom` checking stalk locality at ambient neighborhoods
`Y` and `X`. -/
theorem isLocallyRingedSpaceHom_iff_carrier_nhds :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
        IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
        IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        ∀ x ∈ X,
          IsLocalCarrierRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
            (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
            (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) Y)
            (stalkOne isOpenY ρY oneY 𝒪Y (f x) Y)
            (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
            (stalkMul isOpenX ρX mulX 𝒪X x) (stalkZero isOpenX ρX zeroX 𝒪X x X)
            (stalkOne isOpenX ρX oneX 𝒪X x X) := by
  refine ⟨fun h ↦ ⟨h.source, h.target, h.isRingedSpaceHom, fun x hx ↦
    h.inducedStalk_isLocalCarrierRingHom hx
      ⟨h.target.isTopSpace.isOpen_carrier, h.isRingedSpaceHom.isContinuousMap.mapsTo hx⟩
      ⟨h.source.isTopSpace.isOpen_carrier, hx⟩⟩, ?_⟩
  rintro ⟨hX, hY, hf, hloc⟩
  refine ⟨hX, hY, hf, fun x V hx hVo hfxV ↦ ?_⟩
  have hVN : V ∈ openNhds isOpenY (f x) := ⟨hVo, hfxV⟩
  have hYN : Y ∈ openNhds isOpenY (f x) :=
    ⟨hY.isTopSpace.isOpen_carrier, hf.isContinuousMap.mapsTo hx⟩
  have hpreN : preimageIn X f V ∈ openNhds isOpenX x :=
    ⟨hf.isContinuousMap.isOpen_preimageIn hVo, hx, hfxV⟩
  have hXN : X ∈ openNhds isOpenX x := ⟨hX.isTopSpace.isOpen_carrier, hx⟩
  rw [stalkZero_eq hY.isPresheafOfRings hVN hYN, stalkOne_eq hY.isPresheafOfRings hVN hYN,
    stalkZero_eq hX.isPresheafOfRings hpreN hXN, stalkOne_eq hX.isPresheafOfRings hpreN hXN]
  exact hloc x hx

/-- Congruence for `IsLocallyRingedSpaceHom` when `(f', φf')` agrees with `(f, φf)` on `X` and
open-set sections of `𝒪Y`. -/
theorem IsLocallyRingedSpaceHom.congr
    (h : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {f' : α → γ} {φf' : Set γ → δ → β}
    (hf : ∀ x ∈ X, f' x = f x) (hφ : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ s ∈ 𝒪Y V, φf' V s = φf V s) :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f' φf' := by
  refine isLocallyRingedSpaceHom_iff_carrier_nhds.mpr ⟨h.source, h.target,
    h.isRingedSpaceHom.congr hf hφ, fun x hx ↦ ?_⟩
  have hfx := hf x hx
  have hloc := (isLocallyRingedSpaceHom_iff_carrier_nhds.mp h).2.2.2 x hx
  have hcongr := isLocalCarrierRingHom_congr hloc fun C hC ↦
    inducedStalkMorphism_congr h.isRingedSpaceHom hf hφ hx hC
  rwa [← hfx] at hcongr

/-- Identity morphism `(_root_.id, fun _ ↦ _root_.id)` on a locally ringed space. -/
theorem IsLocallyRingedSpaceHom.id
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) := by
  refine isLocallyRingedSpaceHom_iff_carrier_nhds.mpr ⟨hX, hX, IsRingedSpaceHom.id hX.isRingedSpace,
    fun x hx ↦ ?_⟩
  have hlocX := hX.stalk_isLocalCarrierRing hx hX.isTopSpace.isOpen_carrier
  exact isLocalCarrierRingHom_congr (IsLocalCarrierRingHom.id hlocX) fun C hC ↦
    inducedStalkMorphism_id hX.isRingedSpace hx hC

/-- Composition of morphisms of locally ringed spaces `(g ∘ f, compRingedSheafHom Y g φf φg)`. -/
theorem IsLocallyRingedSpaceHom.comp
    (hg : IsLocallyRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ g φg)
    (hf : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ (g ∘ f) (compRingedSheafHom Y g φf φg) := by
  refine isLocallyRingedSpaceHom_iff_carrier_nhds.mpr
    ⟨hf.source, hg.target, hg.isRingedSpaceHom.comp hf.isRingedSpaceHom, fun x hx ↦ ?_⟩
  have hfx := hf.isRingedSpaceHom.isContinuousMap.mapsTo hx
  have hg_loc := (isLocallyRingedSpaceHom_iff_carrier_nhds.mp hg).2.2.2 (f x) hfx
  have hf_loc := (isLocallyRingedSpaceHom_iff_carrier_nhds.mp hf).2.2.2 x hx
  exact isLocalCarrierRingHom_congr (hf_loc.comp hg_loc) fun C hC ↦
    (inducedStalkMorphism_comp hg.isRingedSpaceHom hf.isRingedSpaceHom hx hC).symm

/-- Canonical open-inclusion morphism from `(U, indIsOpen X isOpenX U, indSheaf 𝒪X U)` into a
locally ringed space `(X, isOpenX, 𝒪X)`. -/
theorem IsLocallyRingedSpaceHom.openInclusion {U : Set α}
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) (hU : isOpenX U) :
    IsLocallyRingedSpaceHom U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U)
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun V ↦ ρX V (U ∩ V)) := by
  have hind := indSheaf_isLocallyRingedSpace hX hU
  have hrh := IsRingedSpaceHom.openInclusion hX.isRingedSpace hU
  refine isLocallyRingedSpaceHom_iff_carrier_nhds.mpr ⟨hind, hX, hrh, fun x hxU ↦ ?_⟩
  have hxX := hX.isTopSpace.subset_carrier hU hxU
  have hUN : U ∈ openNhds (indIsOpen X isOpenX U) x := ⟨hind.isTopSpace.isOpen_carrier, hxU⟩
  have hXN : X ∈ openNhds isOpenX x := ⟨hX.isTopSpace.isOpen_carrier, hxX⟩
  have hiso := indSheafStalkToStalk_isRingIso hX.isPresheafOfRings hU hxU hUN hXN
  have hsymm : IsRingIso (inducedStalkMorphism U (indIsOpen X isOpenX U) (indSheaf 𝒪X U)
      (indRingMorphisms ρX U) isOpenX 𝒪X ρX _root_.id (fun V ↦ ρX V (U ∩ V)) x)
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x)
      (stalkMul isOpenX ρX mulX 𝒪X x) (stalkZero isOpenX ρX zeroX 𝒪X x X)
      (stalkOne isOpenX ρX oneX 𝒪X x X)
      (stalkCarrier (indIsOpen X isOpenX U) (indRingMorphisms ρX U) (indSheaf 𝒪X U) x)
      (stalkAdd (indIsOpen X isOpenX U) (indRingMorphisms ρX U) (indAddStr addX U)
        (indSheaf 𝒪X U) x)
      (stalkMul (indIsOpen X isOpenX U) (indRingMorphisms ρX U) (indMulStr mulX U)
        (indSheaf 𝒪X U) x)
      (stalkZero (indIsOpen X isOpenX U) (indRingMorphisms ρX U) (indZeroStr zeroX U)
        (indSheaf 𝒪X U) x U)
      (stalkOne (indIsOpen X isOpenX U) (indRingMorphisms ρX U) (indOneStr oneX U)
        (indSheaf 𝒪X U) x U) := by
    refine IsRingIso.symm_of_inv hiso.1 (inducedStalkMorphism_isRingHom hrh hxU hXN hUN)
      (fun C hC ↦ ?_) (fun D hD ↦ ?_)
    · rw [mem_stalkCarrier_iff] at hC
      rcases hC with ⟨W, hW, s, hs, rfl⟩
      have hWs := (indIsOpen_iff_of_isOpen hX.isTopSpace hU).mp hW.1
      have hs' : s ∈ 𝒪X W := by rwa [indSheaf_def, Set.inter_eq_right.mpr hWs.1] at hs
      rw [indSheafStalkToStalk_class hX.isPresheafOfRings hU hW hs]
      change inducedStalkMorphism U (indIsOpen X isOpenX U) (indSheaf 𝒪X U)
        (indRingMorphisms ρX U) isOpenX 𝒪X ρX _root_.id (fun V ↦ ρX V (U ∩ V)) x
        (stalkClass isOpenX ρX 𝒪X (_root_.id x) W s) = _
      rw [inducedStalkMorphism_class hrh hxU ⟨hWs.2, hW.2⟩ hs',
        preimageIn_id_of_subset hWs.1, Set.inter_eq_right.mpr hWs.1,
        hX.isPresheafOfRings.res_id hWs.2 hs']
    · rw [mem_stalkCarrier_iff] at hD
      rcases hD with ⟨V, hV, t, ht, rfl⟩
      change indSheafStalkToStalk X isOpenX 𝒪X ρX U x
        (inducedStalkMorphism U (indIsOpen X isOpenX U) (indSheaf 𝒪X U)
          (indRingMorphisms ρX U) isOpenX 𝒪X ρX _root_.id (fun W ↦ ρX W (U ∩ W)) x
          (stalkClass isOpenX ρX 𝒪X (_root_.id x) V t)) = _
      rw [inducedStalkMorphism_class hrh hxU hV ht]
      have hpre : preimageIn U _root_.id V = U ∩ V := by
        ext y; exact ⟨fun hy ↦ ⟨hy.1, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2⟩⟩
      rw [hpre]
      have hUV_nhd : U ∩ V ∈ openNhds (indIsOpen X isOpenX U) x :=
        ⟨(indIsOpen_iff_of_isOpen hX.isTopSpace hU).mpr
          ⟨Set.inter_subset_left, hX.isTopSpace.isOpen_inter hU hV.1⟩, hxU, hV.2⟩
      have ht_ind : ρX V (U ∩ V) t ∈ indSheaf 𝒪X U (U ∩ V) := by
        rw [indSheaf_def, Set.inter_eq_right.mpr Set.inter_subset_left]
        exact hX.isPresheafOfRings.res_mem hV.1 (hX.isTopSpace.isOpen_inter hU hV.1)
          Set.inter_subset_right ht
      rw [indSheafStalkToStalk_class hX.isPresheafOfRings hU hUV_nhd ht_ind]
      exact stalkClass_res_eq hX.isPresheafOfRings hV
        ⟨hX.isTopSpace.isOpen_inter hU hV.1, hxU, hV.2⟩ Set.inter_subset_right ht
  exact hsymm.isLocalCarrierRingHom
    (hind.stalk_isLocalCarrierRing hxU hind.isTopSpace.isOpen_carrier)

/-- Underlying `IsLocallyRingedSpaceHom` projection from `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isLocallyRingedSpaceHom
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf := h.1

/-- Underlying `IsHomeomorphism` projection from `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isHomeomorphism
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsHomeomorphism X isOpenX Y isOpenY f := h.2.1

/-- Underlying `IsSheafIso` projection from `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isSheafIso
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f) bX
      (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf := h.2.2

/-- Underlying `IsRingedSpaceIso` projection from `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.isRingedSpaceIso
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf :=
  ⟨h.1.isRingedSpaceHom, h.2.1, h.2.2⟩

/-- Any `IsRingedSpaceIso` between locally ringed spaces automatically induces local homomorphisms
on stalks and is therefore an `IsLocallyRingedSpaceIso`. -/
theorem isLocallyRingedSpaceIso_of_isRingedSpaceIso
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    (hY : IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY)
    (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf := by
  refine ⟨isLocallyRingedSpaceHom_iff_carrier_nhds.mpr ⟨hX, hY, h.isRingedSpaceHom, fun x hx ↦ ?_⟩,
    h.isHomeomorphism, h.isSheafIso⟩
  have hYN : Y ∈ openNhds isOpenY (f x) :=
    ⟨hY.isTopSpace.isOpen_carrier, h.isRingedSpaceHom.isContinuousMap.mapsTo hx⟩
  have hXN : X ∈ openNhds isOpenX x := ⟨hX.isTopSpace.isOpen_carrier, hx⟩
  exact (h.inducedStalkMorphism_isRingIso hx hYN hXN).isLocalCarrierRingHom
    (hX.stalk_isLocalCarrierRing hx hX.isTopSpace.isOpen_carrier)

/-- Between locally ringed spaces, `IsLocallyRingedSpaceIso` is equivalent to `IsRingedSpaceIso`. -/
theorem isLocallyRingedSpaceIso_iff_isRingedSpaceIso
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    (hY : IsLocallyRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf :=
  ⟨fun h ↦ h.isRingedSpaceIso, isLocallyRingedSpaceIso_of_isRingedSpaceIso hX hY⟩

/-- Congruence for `IsLocallyRingedSpaceIso` on carrier points and open-set sections. -/
theorem IsLocallyRingedSpaceIso.congr
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {f' : α → γ} {φf' : Set γ → δ → β}
    (hf : ∀ x ∈ X, f' x = f x) (hφ : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ s ∈ 𝒪Y V, φf' V s = φf V s) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f' φf' := by
  obtain ⟨fInv, ψ, hg, hleft, hright, hcomp_X, hcomp_Y⟩ := h.isRingedSpaceIso.exists_inv
  refine isLocallyRingedSpaceIso_of_isRingedSpaceIso h.1.source h.1.target
    (isRingedSpaceIso_iff_exists_inv.mpr ⟨h.1.isRingedSpaceHom.congr hf hφ, fInv, ψ, hg,
      fun x hx ↦ by rw [hf x hx]; exact hleft x hx,
      fun y hy ↦ by rw [hf (fInv y) (hg.isContinuousMap.mapsTo hy)]; exact hright y hy,
      fun U hU s hs ↦ ?_, fun V hV t ht ↦ ?_⟩)
  · simp only [compRingedSheafHom_apply]
    rw [hφ (hg.isContinuousMap.isOpen_preimageIn hU) (ψ U s)
      ((hg.isSheafHom.isPresheafHom.isRingHom hU).2.2.1 hs)]
    exact hcomp_X hU s hs
  · simp only [compRingedSheafHom_apply, preimageIn_congr hf, hφ hV t ht]
    exact hcomp_Y hV t ht

/-- Identity isomorphism `(_root_.id, fun _ ↦ _root_.id)` on a locally ringed space. -/
theorem IsLocallyRingedSpaceIso.id
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) :=
  isLocallyRingedSpaceIso_of_isRingedSpaceIso hX hX (IsRingedSpaceIso.id hX.isRingedSpace)

/-- Composition of isomorphisms of locally ringed spaces. -/
theorem IsLocallyRingedSpaceIso.comp
    (hg : IsLocallyRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ g φg)
    (hf : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ (g ∘ f) (compRingedSheafHom Y g φf φg) :=
  isLocallyRingedSpaceIso_of_isRingedSpaceIso hf.1.source hg.1.target
    (hg.isRingedSpaceIso.comp hf.isRingedSpaceIso)

/-- A morphism `(f, φf)` between locally ringed spaces is an `IsLocallyRingedSpaceIso` (that is, `f`
is a homeomorphism and `φf` is an isomorphism of sheaves of rings) if and only if it admits a
two-sided inverse morphism `(fInv, ψ)` in the category of locally ringed spaces. -/
theorem isLocallyRingedSpaceIso_iff_exists_inv :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        ∃ (fInv : γ → α) (ψ : Set α → β → δ),
          IsLocallyRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
            X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ ∧
          (∀ x ∈ X, fInv (f x) = x) ∧ (∀ y ∈ Y, f (fInv y) = y) ∧
          (∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s) ∧
          (∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨fInv, ψ, hinv_iso, hleft, hright, hcomp_X, hcomp_Y⟩ := h.isRingedSpaceIso.exists_symm
    exact ⟨h.1, fInv, ψ,
      (isLocallyRingedSpaceIso_of_isRingedSpaceIso h.1.target h.1.source hinv_iso).1,
      hleft, hright, hcomp_X, hcomp_Y⟩
  · rintro ⟨hf_hom, fInv, ψ, hg_hom, hleft, hright, hcomp_X, hcomp_Y⟩
    exact isLocallyRingedSpaceIso_of_isRingedSpaceIso hf_hom.source hf_hom.target
      (isRingedSpaceIso_iff_exists_inv.mpr
        ⟨hf_hom.isRingedSpaceHom, fInv, ψ, hg_hom.isRingedSpaceHom,
          hleft, hright, hcomp_X, hcomp_Y⟩)

/-- Any two-sided inverse to a locally ringed space morphism is an `IsLocallyRingedSpaceIso`. -/
theorem IsLocallyRingedSpaceIso.symm_of_inv {fInv : γ → α} {ψ : Set α → β → δ}
    (hf : IsLocallyRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    (hg : IsLocallyRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ)
    (hleft : ∀ x ∈ X, fInv (f x) = x) (hright : ∀ y ∈ Y, f (fInv y) = y)
    (hcomp_X : ∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s)
    (hcomp_Y : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) :
    IsLocallyRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ :=
  isLocallyRingedSpaceIso_iff_exists_inv.mpr ⟨hg, f, φf, hf, hright, hleft, hcomp_Y, hcomp_X⟩

/-- Every `IsLocallyRingedSpaceIso` admits a reverse `IsLocallyRingedSpaceIso` two-sided inverse. -/
theorem IsLocallyRingedSpaceIso.exists_symm
    (h : IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    ∃ (fInv : γ → α) (ψ : Set α → β → δ),
      IsLocallyRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
        X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ ∧
      (∀ x ∈ X, fInv (f x) = x) ∧ (∀ y ∈ Y, f (fInv y) = y) ∧
      (∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s) ∧
      (∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) := by
  obtain ⟨_, fInv, ψ, hg, hleft, hright, hcomp_X, hcomp_Y⟩ :=
    isLocallyRingedSpaceIso_iff_exists_inv.mp h
  exact ⟨fInv, ψ, IsLocallyRingedSpaceIso.symm_of_inv h.1 hg hleft hright hcomp_X hcomp_Y,
    hleft, hright, hcomp_X, hcomp_Y⟩

/-- `(_root_.id, fun _ ↦ _root_.id)` is an `IsLocallyRingedSpaceIso` between `(X, isOpenX, 𝒪X)` and
`(X, indIsOpen X isOpenX X, indSheaf 𝒪X X)` in both directions. -/
theorem indSheaf_self_isLocallyRingedSpaceIso
    (hX : IsLocallyRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsLocallyRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        X (indIsOpen X isOpenX X) (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX
        (indAddStr addX X) (indMulStr mulX X) (indZeroStr zeroX X) (indOneStr oneX X)
        _root_.id (fun _ ↦ _root_.id) ∧
      IsLocallyRingedSpaceIso X (indIsOpen X isOpenX X) (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX
        (indAddStr addX X) (indMulStr mulX X) (indZeroStr zeroX X) (indOneStr oneX X)
        X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) := by
  have hind := indSheaf_isLocallyRingedSpace hX hX.isTopSpace.isOpen_carrier
  have hiso := indSheaf_self_isRingedSpaceIso hX.isRingedSpace
  exact ⟨isLocallyRingedSpaceIso_of_isRingedSpaceIso hX hind hiso.1,
    isLocallyRingedSpaceIso_of_isRingedSpaceIso hind hX hiso.2⟩

end LocallyRingedSpaceMorphismsAPI

/-! ### 4. Concrete commutative and non-commutative locally ringed space witnesses -/

section Benchmarks

/-- Concrete commutative witness: `Spec ℤ` on `(Set.univ : Set ℤ)` is a locally ringed space. -/
theorem spec_int_isLocallyRingedSpace :
    IsLocallyRingedSpace
      (specCarrier (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (isZariskiOpen (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (sheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (sheafSpecMorphisms (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1) sheafSpecBot
      (addSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0)
      (mulSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0)
      (zeroSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1)
      (oneSheafSpec (Set.univ : Set ℤ) (· + ·) (· * ·) 0 1) :=
  spec_isLocallyRingedSpace (isCommRing_univ ℤ)

/-- Concrete non-commutative witness: the constant sheaf of `Quaternion ℝ` on `{()}` is a locally
ringed space whose section and stalk rings are non-commutative division local rings. -/
theorem isLocallyRingedSpace_singleton_quaternion :
    IsLocallyRingedSpace ({()} : Set Unit) (fun U ↦ U = ∅ ∨ U = {()})
      (fun U ↦ if U = ∅ then {(0 : Quaternion ℝ)} else Set.univ)
      (fun U V x ↦ if V = ∅ then 0 else if U = V then x else 0)
      (0 : Quaternion ℝ)
      (fun _ x y ↦ x + y) (fun _ x y ↦ x * y) (fun _ ↦ 0)
      (fun U ↦ if U = ∅ then 0 else 1) ∧
      ∃ x y : Quaternion ℝ, x * y ≠ y * x := by
  refine ⟨isLocallyRingedSpace_iff_forall_mem.mpr
    ⟨isSheafOfRings_singleton_quaternion.1, fun x hx ↦ ?_⟩,
    isSheafOfRings_singleton_quaternion.2⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have hI : openNhds (fun U : Set Unit ↦ U = ∅ ∨ U = {()}) () = {{()}} := by
    ext U
    simp only [mem_openNhds_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hU, hxU⟩ ↦ hU.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(), hxU⟩),
      fun h ↦ ⟨Or.inr h, h.symm ▸ rfl⟩⟩
  have hne : ({()} : Set Unit) ≠ ∅ := Set.singleton_ne_empty ()
  have hone : (if ({()} : Set Unit) = ∅ then (0 : Quaternion ℝ) else 1) = 1 := by simp [hne]
  have hiso := directLim_singleton_quaternion_isRingIso
  obtain ⟨hhom, ψ, hψ_hom, hleft, hright⟩ := hiso
  have hsymm := IsRingIso.symm_of_inv hhom hψ_hom hleft hright
  rw [stalkCarrier_def, stalkAdd_def, stalkMul_def, stalkZero_def, stalkOne_def,
    stalkClass_def, stalkClass_def, hI, hone]
  exact isLocalCarrierRing_of_isRingIso isLocalCarrierRing_quaternion_real.1 hsymm

end Benchmarks

end Papers.arxiv_2104_09366
