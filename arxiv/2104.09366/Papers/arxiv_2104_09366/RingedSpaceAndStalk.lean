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

public import Papers.arxiv_2104_09366.DirectLimit

/-!
# Ringed Spaces, Stalks of Presheaves of Rings, and Induced Stalk Morphisms

Explicit-carrier ringed spaces, morphisms and isomorphisms of ringed spaces, stalks of presheaves
of (not necessarily commutative) rings, open-subspace invariance of stalks, and induced stalk ring
homomorphisms from Section 3 of Bordg, Paulson, and Li (`arXiv:2104.09366v3`).

## Main declarations

- `IsRingedSpace`, `indSheaf_isRingedSpace`, `IsRingedSpaceHom`, `compRingedSheafHom`,
  `IsRingedSpaceHom.openInclusion`, `IsRingedSpaceIso`, `indSheaf_self_isRingedSpaceIso`,
  `isRingedSpaceIso_iff_exists_inv`: ringed spaces, morphisms, isomorphisms, and inverses.
- `openNhds`, `stalkCarrier`, `stalkClass`, `stalkAdd`, `stalkMul`, `stalkZero`, `stalkOne`,
  `stalkGerm`, `stalk_isRing`, `stalk_isCommRing`, `indSheafStalkToStalk_isRingIso`: stalks of
  presheaves of rings and invariance under open restriction.
- `inducedStalkMorphism`, `stalkToImDirectLim`, `imDirectLimToStalk`,
  `inducedStalkMorphism_isRingHom`, `IsRingedSpaceIso.inducedStalkMorphism_isRingIso`: induced
  stalk morphisms, two-step direct-limit factorization, functoriality, and stalk isomorphisms.

## Source correspondence

- `article.tex`, `\label{sec:schemes}`: lines 807–836
  (`ringed_space`, `morphism_ringed_spaces`), 951–982 (`stalk`), 1128–1161 (`ind_mor_btw_stalks`),
  and 1179–1189 (`iso_locally_ringed_spaces` ringed-space components).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u v w z u₁ v₁

/-! ### 1. Ringed spaces, morphisms, and isomorphisms -/

/-- Explicit-carrier ringed space `(X, isOpen, 𝒪X, ...)`, defined as a sheaf of rings on `X`. -/
def IsRingedSpace {α : Type u} {β : Type v} (X : Set α) (isOpen : Set α → Prop)
    (𝒪X : Set α → Set β) (ρ : Set α → Set α → β → β) (b : β)
    (addStr mulStr : Set α → β → β → β) (zeroStr oneStr : Set α → β) : Prop :=
  IsSheafOfRings X isOpen 𝒪X ρ b addStr mulStr zeroStr oneStr

/-- Morphism `(f, φf)` of ringed spaces from `(X, 𝒪X)` to `(Y, 𝒪Y)`. -/
def IsRingedSpaceHom {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
    (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β)
    (Y : Set γ) (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ)
    (addY mulY : Set γ → δ → δ → δ) (zeroY oneY : Set γ → δ)
    (f : α → γ) (φf : Set γ → δ → β) : Prop :=
  IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
    IsRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
    IsContinuousMap X isOpenX Y isOpenY f ∧
    IsSheafHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f)
      bX (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf

/-- Isomorphism `(f, φf)` of ringed spaces: a morphism with `IsHomeomorphism f` and `IsSheafIso`. -/
def IsRingedSpaceIso {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
    (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β)
    (Y : Set γ) (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ)
    (addY mulY : Set γ → δ → δ → δ) (zeroY oneY : Set γ → δ)
    (f : α → γ) (φf : Set γ → δ → β) : Prop :=
  IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
    IsHomeomorphism X isOpenX Y isOpenY f ∧
    IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f)
      bX (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf

/-- Sheaf-component composition `W ↦ φf (preimageIn Y g W) ∘ φg W` for ringed-space morphisms. -/
def compRingedSheafHom {γ : Type w} {δ : Type z} {ε : Type u₁} {ζ : Type v₁} {β : Type v}
    (Y : Set γ) (g : γ → ε) (φf : Set γ → δ → β) (φg : Set ε → ζ → δ) (W : Set ε) : ζ → β :=
  φf (preimageIn Y g W) ∘ φg W

section RingedSpaceDefs
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {ε : Type u₁} {ζ : Type v₁}
  (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β) (bX : β)
  (addX mulX : Set α → β → β → β) (zeroX oneX : Set α → β) (Y : Set γ) (isOpenY : Set γ → Prop)
  (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ) (bY : δ) (addY mulY : Set γ → δ → δ → δ)
  (zeroY oneY : Set γ → δ) (f : α → γ) (φf : Set γ → δ → β)
/-- Definitional unfolding of `IsRingedSpace`. -/
theorem isRingedSpace_def : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX =
    IsSheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := rfl
/-- Logical characterization of `IsRingedSpace`. -/
@[simp, grind =] theorem isRingedSpace_iff :
    IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ↔
      IsSheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := Iff.rfl
/-- Definitional unfolding of `IsRingedSpaceHom`. -/
theorem isRingedSpaceHom_def :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf =
      (IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
        IsRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
        IsContinuousMap X isOpenX Y isOpenY f ∧
        IsSheafHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f)
          (imSheafMorphisms ρX X f) bX (imAddStr addX X f) (imMulStr mulX X f)
          (imZeroStr zeroX X f) (imOneStr oneX X f) φf) := rfl
/-- Logical characterization of `IsRingedSpaceHom`. -/
@[simp, grind =] theorem isRingedSpaceHom_iff :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX ∧
        IsRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY ∧
        IsContinuousMap X isOpenX Y isOpenY f ∧
        IsSheafHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f)
          (imSheafMorphisms ρX X f) bX (imAddStr addX X f) (imMulStr mulX X f)
          (imZeroStr zeroX X f) (imOneStr oneX X f) φf := Iff.rfl
/-- Definitional unfolding of `IsRingedSpaceIso`. -/
theorem isRingedSpaceIso_def :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf =
      (IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        IsHomeomorphism X isOpenX Y isOpenY f ∧
        IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f)
          (imSheafMorphisms ρX X f) bX (imAddStr addX X f) (imMulStr mulX X f)
          (imZeroStr zeroX X f) (imOneStr oneX X f) φf) := rfl
/-- Logical characterization of `IsRingedSpaceIso`. -/
@[simp, grind =] theorem isRingedSpaceIso_iff :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        IsHomeomorphism X isOpenX Y isOpenY f ∧
        IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f)
          (imSheafMorphisms ρX X f) bX (imAddStr addX X f) (imMulStr mulX X f)
          (imZeroStr zeroX X f) (imOneStr oneX X f) φf := Iff.rfl
/-- Definitional unfolding of `compRingedSheafHom`. -/
theorem compRingedSheafHom_def (g : γ → ε) (φg : Set ε → ζ → δ) (W : Set ε) :
    compRingedSheafHom Y g φf φg W = φf (preimageIn Y g W) ∘ φg W := rfl
/-- Pointwise evaluation of `compRingedSheafHom`. -/
@[simp, grind =] theorem compRingedSheafHom_apply (g : γ → ε) (φg : Set ε → ζ → δ)
    (W : Set ε) (s : ζ) : compRingedSheafHom Y g φf φg W s = φf (preimageIn Y g W) (φg W s) := rfl
end RingedSpaceDefs

private lemma preimageIn_preimageIn_of_left_inv {α : Type u} {γ : Type w}
    {X U : Set α} {isOpenX : Set α → Prop} {Y : Set γ} {f : α → γ} {fInv : γ → α}
    (hX : IsTopSpace X isOpenX) (hf : Set.MapsTo f X Y) (hleft : ∀ x ∈ X, fInv (f x) = x)
    (hU : isOpenX U) : preimageIn X f (preimageIn Y fInv U) = U := by
  ext x; exact ⟨fun ⟨hx, _, hfx⟩ ↦ hleft x hx ▸ hfx, fun hxU ↦
    ⟨hX.subset_carrier hU hxU, hf (hX.subset_carrier hU hxU),
      (hleft x (hX.subset_carrier hU hxU)).symm ▸ hxU⟩⟩

section RingedSpaceAPI
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {ε : Type u₁} {ζ : Type v₁}
  {X : Set α} {isOpenX : Set α → Prop} {𝒪X : Set α → Set β} {ρX : Set α → Set α → β → β} {bX : β}
  {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
  {Y : Set γ} {isOpenY : Set γ → Prop} {𝒪Y : Set γ → Set δ} {ρY : Set γ → Set γ → δ → δ} {bY : δ}
  {addY mulY : Set γ → δ → δ → δ} {zeroY oneY : Set γ → δ}
  {Z : Set ε} {isOpenZ : Set ε → Prop} {𝒪Z : Set ε → Set ζ} {ρZ : Set ε → Set ε → ζ → ζ} {bZ : ζ}
  {addZ mulZ : Set ε → ζ → ζ → ζ} {zeroZ oneZ : Set ε → ζ}
  {f : α → γ} {φf : Set γ → δ → β} {g : γ → ε} {φg : Set ε → ζ → δ}

/-- Underlying `IsSheafOfRings` of an `IsRingedSpace`. -/
theorem IsRingedSpace.isSheafOfRings (h : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsSheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := h
/-- Underlying `IsPresheafOfRings` of an `IsRingedSpace`. -/
theorem IsRingedSpace.isPresheafOfRings
    (h : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsPresheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := h.isSheafOfRings.isPresheafOfRings
/-- Underlying `IsTopSpace X isOpenX` of an `IsRingedSpace`. -/
theorem IsRingedSpace.isTopSpace (h : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsTopSpace X isOpenX := h.isSheafOfRings.isTopSpace
/-- Restricting a ringed space to an open subset `U` yields a ringed space on `U`. -/
theorem indSheaf_isRingedSpace (h : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    {U : Set α} (hU : isOpenX U) :
    IsRingedSpace U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U) :=
  indSheaf_isSheaf h.isSheafOfRings hU

/-- Source `IsRingedSpace` projection from `IsRingedSpaceHom`. -/
theorem IsRingedSpaceHom.source (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX := h.1
/-- Target `IsRingedSpace` projection from `IsRingedSpaceHom`. -/
theorem IsRingedSpaceHom.target (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpace Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY := h.2.1
/-- Underlying `IsContinuousMap` projection from `IsRingedSpaceHom`. -/
theorem IsRingedSpaceHom.isContinuousMap
    (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) : IsContinuousMap X isOpenX Y isOpenY f :=
  h.2.2.1
/-- Underlying `IsSheafHom` projection from `IsRingedSpaceHom`. -/
theorem IsRingedSpaceHom.isSheafHom (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsSheafHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f)
      bX (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf :=
  h.2.2.2

/-- Congruence for `IsRingedSpaceHom` on carrier points and open-set sections. -/
theorem IsRingedSpaceHom.congr (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) {f' : α → γ} {φf' : Set γ → δ → β}
    (hf : ∀ x ∈ X, f' x = f x) (hφ : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ s ∈ 𝒪Y V, φf' V s = φf V s) :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f' φf' := by
  have hp : ∀ V : Set γ, preimageIn X f' V = preimageIn X f V := fun _ ↦ preimageIn_congr hf
  have hc : imSheaf 𝒪X X f' = imSheaf 𝒪X X f := funext fun V ↦ by rw [imSheaf_def, imSheaf_def, hp]
  have hr : imSheafMorphisms ρX X f' = imSheafMorphisms ρX X f :=
    funext₂ fun U V ↦ by rw [imSheafMorphisms_def, imSheafMorphisms_def, hp U, hp V]
  have ha : imAddStr addX X f' = imAddStr addX X f :=
    funext fun V ↦ by rw [imAddStr_def, imAddStr_def, hp V]
  have hm : imMulStr mulX X f' = imMulStr mulX X f :=
    funext fun V ↦ by rw [imMulStr_def, imMulStr_def, hp V]
  have hz : imZeroStr zeroX X f' = imZeroStr zeroX X f :=
    funext fun V ↦ by rw [imZeroStr_def, imZeroStr_def, hp V]
  have ho : imOneStr oneX X f' = imOneStr oneX X f :=
    funext fun V ↦ by rw [imOneStr_def, imOneStr_def, hp V]
  refine ⟨h.source, h.target, h.isContinuousMap.congr (fun x hx ↦ (hf x hx).symm), ?_⟩
  rw [hc, hr, ha, hm, hz, ho]; exact h.isSheafHom.congr hφ

/-- Identity morphism `(_root_.id, fun _ ↦ _root_.id)` on a ringed space. -/
theorem IsRingedSpaceHom.id (hX : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) :=
  ⟨hX, hX, IsContinuousMap.id hX.isTopSpace, (imSheaf_id_isSheafIso hX.isSheafOfRings).isSheafHom⟩

/-- Composition of morphisms of ringed spaces `(g ∘ f, compRingedSheafHom Y g φf φg)`. -/
theorem IsRingedSpaceHom.comp
    (hg : IsRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ g φg)
    (hf : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ (g ∘ f) (compRingedSheafHom Y g φf φg) := by
  have hgf := hg.isContinuousMap.comp hf.isContinuousMap
  refine ⟨hf.source, hg.target, hgf, hg.target.isSheafOfRings,
    imSheaf_isSheaf hf.source.isSheafOfRings hgf, hg.target.isPresheafOfRings,
    imSheaf_isPresheafOfRings hf.source.isPresheafOfRings hgf, fun W hW ↦ ?_, ?_⟩
  · rw [compRingedSheafHom_def, imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def,
      imOneStr_def, preimageIn_comp hf.isContinuousMap.mapsTo g W]
    exact (hf.isSheafHom.isPresheafHom.isRingHom
      (hg.isContinuousMap.isOpen_preimageIn hW)).comp (hg.isSheafHom.isPresheafHom.isRingHom hW)
  · intro W W' s hW hW' hsub hs
    have hφgs := (hg.isSheafHom.isPresheafHom.isRingHom hW).2.2.1 hs
    rw [compRingedSheafHom_apply, compRingedSheafHom_apply, imSheafMorphisms_def,
      preimageIn_comp hf.isContinuousMap.mapsTo g W, preimageIn_comp hf.isContinuousMap.mapsTo g W']
    change imSheafMorphisms ρX X f (preimageIn Y g W) (preimageIn Y g W')
        (φf (preimageIn Y g W) (φg W s)) = _
    rw [hf.isSheafHom.isPresheafHom.comm (hg.isContinuousMap.isOpen_preimageIn hW)
      (hg.isContinuousMap.isOpen_preimageIn hW') (preimageIn_mono hsub) hφgs]
    change φf (preimageIn Y g W') (imSheafMorphisms ρY Y g W W' (φg W s)) = _
    rw [hg.isSheafHom.isPresheafHom.comm hW hW' hsub hs]

/-- Canonical open-inclusion morphism from `(U, indIsOpen X isOpenX U, indSheaf 𝒪X U)` into `X`. -/
theorem IsRingedSpaceHom.openInclusion {U : Set α}
    (hX : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) (hU : isOpenX U) :
    IsRingedSpaceHom U (indIsOpen X isOpenX U) (indSheaf 𝒪X U) (indRingMorphisms ρX U) bX
      (indAddStr addX U) (indMulStr mulX U) (indZeroStr zeroX U) (indOneStr oneX U)
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun V ↦ ρX V (U ∩ V)) := by
  have hTX := hX.isTopSpace
  have hinc := IsContinuousMap.inclusion hTX (hTX.subset_carrier hU)
  have hind := indSheaf_isRingedSpace hX hU
  have hpre : ∀ V : Set α, U ∩ preimageIn U _root_.id V = U ∩ V := fun V ↦ by
    ext x; exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hx.1, hx.2⟩⟩
  refine ⟨hind, hX, hinc, hX.isSheafOfRings, imSheaf_isSheaf hind.isSheafOfRings hinc,
    hX.isPresheafOfRings, imSheaf_isPresheafOfRings hind.isPresheafOfRings hinc,
    fun V hV ↦ ?_, fun V W s hV hW hWV hs ↦ ?_⟩
  · rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def,
      indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def, hpre V]
    exact hX.isPresheafOfRings.isRingHom_res hV (hTX.isOpen_inter hU hV) Set.inter_subset_right
  · dsimp only; rw [imSheafMorphisms_def, indRingMorphisms_def, hpre V, hpre W,
      ← hX.isPresheafOfRings.res_comp hV (hTX.isOpen_inter hU hV) (hTX.isOpen_inter hU hW)
        Set.inter_subset_right (Set.inter_subset_inter_right U hWV) hs,
      ← hX.isPresheafOfRings.res_comp hV hW (hTX.isOpen_inter hU hW) hWV Set.inter_subset_right hs]

/-- Underlying `IsRingedSpaceHom` projection from `IsRingedSpaceIso`. -/
theorem IsRingedSpaceIso.isRingedSpaceHom (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX
    zeroX oneX Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf := h.1
/-- Underlying `IsHomeomorphism` projection from `IsRingedSpaceIso`. -/
theorem IsRingedSpaceIso.isHomeomorphism (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX
    zeroX oneX Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) : IsHomeomorphism X isOpenX Y isOpenY f
  := h.2.1
/-- Underlying `IsSheafIso` projection from `IsRingedSpaceIso`. -/
theorem IsRingedSpaceIso.isSheafIso (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsSheafIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY (imSheaf 𝒪X X f) (imSheafMorphisms ρX X f)
      bX (imAddStr addX X f) (imMulStr mulX X f) (imZeroStr zeroX X f) (imOneStr oneX X f) φf :=
  h.2.2

/-- Identity isomorphism `(_root_.id, fun _ ↦ _root_.id)` on a ringed space. -/
theorem IsRingedSpaceIso.id (hX : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) :=
  ⟨IsRingedSpaceHom.id hX, IsHomeomorphism.id hX.isTopSpace,
    imSheaf_id_isSheafIso hX.isSheafOfRings⟩

/-- Composition of isomorphisms of ringed spaces. -/
theorem IsRingedSpaceIso.comp
    (hg : IsRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ g φg)
    (hf : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ (g ∘ f) (compRingedSheafHom Y g φf φg) := by
  have hc := IsRingedSpaceHom.comp hg.isRingedSpaceHom hf.isRingedSpaceHom
  refine ⟨hc, hg.isHomeomorphism.comp hf.isHomeomorphism,
    isSheafIso_iff_forall_isRingIso.mpr ⟨hc.isSheafHom, fun W hW ↦ ?_⟩⟩
  rw [compRingedSheafHom_def, imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def,
    preimageIn_comp hf.isRingedSpaceHom.isContinuousMap.mapsTo g W]
  exact ((isSheafIso_iff_forall_isRingIso.mp hf.isSheafIso).2
    (hg.isRingedSpaceHom.isContinuousMap.isOpen_preimageIn hW)).comp
    ((isSheafIso_iff_forall_isRingIso.mp hg.isSheafIso).2 hW)

/-- Every `IsRingedSpaceIso` `(f, φf)` admits a categorical two-sided inverse morphism. -/
theorem IsRingedSpaceIso.exists_inv (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    ∃ (fInv : γ → α) (ψ : Set α → β → δ),
      IsRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
        X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ ∧
      (∀ x ∈ X, fInv (f x) = x) ∧ (∀ y ∈ Y, f (fInv y) = y) ∧
      (∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s) ∧
      (∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) := by
  rcases h.isHomeomorphism.2 with ⟨fInv, hg_cont, hleft, hright⟩
  rcases h.isSheafIso.isPresheafIso.2 with ⟨ψ₀, hψ_hom, hψ_inv⟩
  let ψ : Set α → β → δ := fun U ↦ ψ₀ (preimageIn Y fInv U)
  have hfgU : ∀ {U : Set α}, isOpenX U → preimageIn X f (preimageIn Y fInv U) = U := fun hU ↦
    preimageIn_preimageIn_of_left_inv h.1.source.isTopSpace h.1.isContinuousMap.mapsTo hleft hU
  have hgfV : ∀ {V : Set γ}, isOpenY V → preimageIn Y fInv (preimageIn X f V) = V := fun hV ↦
    preimageIn_preimageIn_of_left_inv h.1.target.isTopSpace hg_cont.mapsTo hright hV
  refine ⟨fInv, ψ, ⟨h.1.target, h.1.source, hg_cont, h.1.source.isSheafOfRings,
    imSheaf_isSheaf h.1.target.isSheafOfRings hg_cont, h.1.source.isPresheafOfRings,
    imSheaf_isPresheafOfRings h.1.target.isPresheafOfRings hg_cont, fun U hU ↦ ?_,
    fun U U' s hU hU' hsub hs ↦ ?_⟩, hleft, hright, fun U hU s hs ↦ ?_, fun V hV t ht ↦ ?_⟩
  · have hrh := hψ_hom.isRingHom (hg_cont.isOpen_preimageIn hU)
    rwa [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hfgU hU] at hrh
  · have hs' : s ∈ imSheaf 𝒪X X f (preimageIn Y fInv U) := by rwa [imSheaf_def, hfgU hU]
    have hc := hψ_hom.comm (hg_cont.isOpen_preimageIn hU) (hg_cont.isOpen_preimageIn hU')
      (preimageIn_mono hsub) hs'
    rw [imSheafMorphisms_def, hfgU hU, hfgU hU'] at hc; dsimp only [ψ]; rwa [imSheafMorphisms_def]
  · have hs' : s ∈ imSheaf 𝒪X X f (preimageIn Y fInv U) := by rwa [imSheaf_def, hfgU hU]
    exact (hψ_inv (hg_cont.isOpen_preimageIn hU)).1 s hs'
  · change ψ₀ (preimageIn Y fInv (preimageIn X f V)) (φf V t) = t
    rw [hgfV hV]; exact (hψ_inv hV).2 t ht

/-- A morphism of ringed spaces is an `IsRingedSpaceIso` iff it admits a two-sided inverse. -/
theorem isRingedSpaceIso_iff_exists_inv :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ↔
      IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
          Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf ∧
        ∃ (fInv : γ → α) (ψ : Set α → β → δ),
          IsRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
            X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ ∧
          (∀ x ∈ X, fInv (f x) = x) ∧ (∀ y ∈ Y, f (fInv y) = y) ∧
          (∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s) ∧
          (∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) := by
  refine ⟨fun h ↦ ⟨h.isRingedSpaceHom, h.exists_inv⟩, ?_⟩
  rintro ⟨hf_hom, fInv, ψ, hg_hom, hleft, hright, hcomp_X, hcomp_Y⟩
  have hgfV : ∀ {V : Set γ}, isOpenY V → preimageIn Y fInv (preimageIn X f V) = V := fun hV ↦
    preimageIn_preimageIn_of_left_inv hf_hom.target.isTopSpace hg_hom.isContinuousMap.mapsTo
      hright hV
  refine ⟨hf_hom, ⟨hf_hom.isContinuousMap, fInv, hg_hom.isContinuousMap, hleft, hright⟩,
    isSheafIso_iff_forall_isRingIso.mpr ⟨hf_hom.isSheafHom, fun V hV ↦ ?_⟩⟩
  have hpreV := hf_hom.isContinuousMap.isOpen_preimageIn hV
  have hrh := hg_hom.isSheafHom.isPresheafHom.isRingHom hpreV
  rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hgfV hV] at hrh
  refine ⟨hf_hom.isSheafHom.isPresheafHom.isRingHom hV, ψ (preimageIn X f V), hrh,
    hcomp_Y hV, fun s hs ↦ ?_⟩
  have hc := hcomp_X hpreV s hs; rwa [compRingedSheafHom_apply, hgfV hV] at hc

/-- Any two-sided categorical inverse to a ringed-space morphism is itself an `IsRingedSpaceIso`. -/
theorem IsRingedSpaceIso.symm_of_inv {fInv : γ → α} {ψ : Set α → β → δ}
    (hf : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    (hg : IsRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ)
    (hleft : ∀ x ∈ X, fInv (f x) = x) (hright : ∀ y ∈ Y, f (fInv y) = y)
    (hcomp_X : ∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s)
    (hcomp_Y : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) :
    IsRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ :=
  isRingedSpaceIso_iff_exists_inv.mpr ⟨hg, f, φf, hf, hright, hleft, hcomp_Y, hcomp_X⟩

/-- Every `IsRingedSpaceIso` admits a reverse `IsRingedSpaceIso` as a two-sided inverse. -/
theorem IsRingedSpaceIso.exists_symm (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) :
    ∃ (fInv : γ → α) (ψ : Set α → β → δ),
      IsRingedSpaceIso Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
        X isOpenX 𝒪X ρX bX addX mulX zeroX oneX fInv ψ ∧
      (∀ x ∈ X, fInv (f x) = x) ∧ (∀ y ∈ Y, f (fInv y) = y) ∧
      (∀ ⦃U : Set α⦄, isOpenX U → ∀ s ∈ 𝒪X U, compRingedSheafHom Y fInv φf ψ U s = s) ∧
      (∀ ⦃V : Set γ⦄, isOpenY V → ∀ t ∈ 𝒪Y V, compRingedSheafHom X f ψ φf V t = t) := by
  obtain ⟨fInv, ψ, hg, hleft, hright, hcomp_X, hcomp_Y⟩ := h.exists_inv
  exact ⟨fInv, ψ, IsRingedSpaceIso.symm_of_inv h.isRingedSpaceHom hg hleft hright hcomp_X hcomp_Y,
    hleft, hright, hcomp_X, hcomp_Y⟩

/-- `(_root_.id, fun _ ↦ _root_.id)` is an `IsRingedSpaceIso` between `(X, isOpenX, 𝒪X)` and
`(X, indIsOpen X isOpenX X, indSheaf 𝒪X X)` in both directions. -/
theorem indSheaf_self_isRingedSpaceIso
    (hX : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX) :
    IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
        X (indIsOpen X isOpenX X) (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX
        (indAddStr addX X) (indMulStr mulX X) (indZeroStr zeroX X) (indOneStr oneX X)
        _root_.id (fun _ ↦ _root_.id) ∧
      IsRingedSpaceIso X (indIsOpen X isOpenX X) (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX
        (indAddStr addX X) (indMulStr mulX X) (indZeroStr zeroX X) (indOneStr oneX X)
        X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) := by
  have hTX := hX.isTopSpace
  have hind := indSheaf_isRingedSpace hX hTX.isOpen_carrier
  rw [indIsOpen_self_eq hTX] at hind ⊢
  have hSU : ∀ {U : Set α}, isOpenX U → X ∩ U = U := fun hU ↦
    Set.inter_eq_right.mpr (hTX.subset_carrier hU)
  have hpreU : ∀ {U : Set α}, isOpenX U → preimageIn X _root_.id U = U := fun hU ↦
    preimageIn_id_of_subset (hTX.subset_carrier hU)
  have h₁ : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      X isOpenX (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX (indAddStr addX X) (indMulStr mulX X)
      (indZeroStr zeroX X) (indOneStr oneX X) _root_.id (fun _ ↦ _root_.id) := by
    refine ⟨hX, hind, IsContinuousMap.id hTX, hind.isSheafOfRings,
      imSheaf_isSheaf hX.isSheafOfRings (IsContinuousMap.id hTX), hind.isPresheafOfRings,
      imSheaf_isPresheafOfRings hX.isPresheafOfRings (IsContinuousMap.id hTX), fun U hU ↦ ?_,
      fun U V x hU hV _ _ ↦ ?_⟩
    · rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def,
        imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def, hSU hU, hpreU hU]
      exact IsRingHom.id (hX.isPresheafOfRings.isRing_of_isOpen hU)
    · rw [indRingMorphisms_def, imSheafMorphisms_def, hSU hU, hSU hV, hpreU hU, hpreU hV]; rfl
  have h₂ : IsRingedSpaceHom X isOpenX (indSheaf 𝒪X X) (indRingMorphisms ρX X) bX
      (indAddStr addX X) (indMulStr mulX X) (indZeroStr zeroX X) (indOneStr oneX X)
      X isOpenX 𝒪X ρX bX addX mulX zeroX oneX _root_.id (fun _ ↦ _root_.id) := by
    have ho := IsRingedSpaceHom.openInclusion hX hTX.isOpen_carrier
    rw [indIsOpen_self_eq hTX] at ho
    exact ho.congr (fun _ _ ↦ rfl) fun V hV s hs ↦ by
      rw [hSU hV, hX.isPresheafOfRings.res_id hV hs]; rfl
  exact ⟨IsRingedSpaceIso.symm_of_inv h₂ h₁ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
    IsRingedSpaceIso.symm_of_inv h₁ h₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)⟩
end RingedSpaceAPI

/-! ### 2. Stalks of a presheaf of rings -/

/-- Family of open neighborhoods `{U | isOpen U ∧ x ∈ U}` of a point `x`. -/
def openNhds {α : Type u} (isOpen : Set α → Prop) (x : α) : Set (Set α) :=
  {U : Set α | isOpen U ∧ x ∈ U}
/-- Definitional unfolding of `openNhds`. -/
theorem openNhds_def {α : Type u} (isOpen : Set α → Prop) (x : α) :
    openNhds isOpen x = {U : Set α | isOpen U ∧ x ∈ U} := rfl
/-- Membership characterization for `openNhds`. -/
@[simp, grind =] theorem mem_openNhds_iff {α : Type u} {isOpen : Set α → Prop} {x : α} {U : Set α} :
    U ∈ openNhds isOpen x ↔ isOpen U ∧ x ∈ U := Iff.rfl
/-- The ambient carrier `S` of `(S, isOpen)` is an open neighborhood of every `x ∈ S`. -/
theorem mem_openNhds_carrier {α : Type u} {S : Set α} {isOpen : Set α → Prop} {x : α}
    (hS : IsTopSpace S isOpen) (hx : x ∈ S) : S ∈ openNhds isOpen x := ⟨hS.isOpen_carrier, hx⟩
/-- For any `IsTopSpace S isOpen`, `openNhds isOpen x` is a downward-directed open family. -/
theorem openNhds_isDirectedOpenFamily {α : Type u} {S : Set α} {isOpen : Set α → Prop}
    (hS : IsTopSpace S isOpen) (x : α) : IsDirectedOpenFamily isOpen (openNhds isOpen x) :=
  ⟨fun _ hU ↦ hU.1, fun _ _ hU hV ↦ ⟨_, ⟨hS.isOpen_inter hU.1 hV.1, hU.2, hV.2⟩, Set.Subset.rfl⟩⟩

/-- Carrier of the stalk `ℱ_x` at `x`, defined as the direct limit over `openNhds isOpen x`. -/
def stalkCarrier {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
    (ℱ : Set α → Set β) (x : α) : Set (Set (Set α × β)) := directLimCarrier ρ (openNhds isOpen x) ℱ
/-- Equivalence class (germ) `[(U, s)]` of a section `s ∈ ℱ U` in the stalk at `x`. -/
def stalkClass {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
    (ℱ : Set α → Set β) (x : α) (U : Set α) (s : β) : Set (Set α × β) :=
  directLimClass ρ (openNhds isOpen x) ℱ U s
/-- Addition operation on the stalk `ℱ_x`. -/
noncomputable def stalkAdd {α : Type u} {β : Type v} (isOpen : Set α → Prop)
    (ρ : Set α → Set α → β → β) (addStr : Set α → β → β → β) (ℱ : Set α → Set β) (x : α) :
    Set (Set α × β) → Set (Set α × β) → Set (Set α × β) :=
  directLimAdd ρ addStr (openNhds isOpen x) ℱ
/-- Multiplication operation on the stalk `ℱ_x`. -/
noncomputable def stalkMul {α : Type u} {β : Type v} (isOpen : Set α → Prop)
    (ρ : Set α → Set α → β → β) (mulStr : Set α → β → β → β) (ℱ : Set α → Set β) (x : α) :
    Set (Set α × β) → Set (Set α × β) → Set (Set α × β) :=
  directLimMul ρ mulStr (openNhds isOpen x) ℱ
/-- Additive identity of the stalk `ℱ_x` represented over an open neighborhood `V`. -/
def stalkZero {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
    (zeroStr : Set α → β) (ℱ : Set α → Set β) (x : α) (V : Set α) : Set (Set α × β) :=
  stalkClass isOpen ρ ℱ x V (zeroStr V)
/-- Multiplicative identity of the stalk `ℱ_x` represented over an open neighborhood `V`. -/
def stalkOne {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
    (oneStr : Set α → β) (ℱ : Set α → Set β) (x : α) (V : Set α) : Set (Set α × β) :=
  stalkClass isOpen ρ ℱ x V (oneStr V)
/-- Canonical germ map `ℱ U → ℱ_x` sending a section over `U` to its stalk equivalence class. -/
def stalkGerm {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
    (ℱ : Set α → Set β) (x : α) (U : Set α) : β → Set (Set α × β) :=
  canonicalFun ρ (openNhds isOpen x) ℱ U
/-- Canonical map from the stalk of the open-subspace restriction `(ℱ|_{U₀})_x` to `ℱ_x`. -/
noncomputable def indSheafStalkToStalk {α : Type u} {β : Type v} (S : Set α) (isOpen : Set α → Prop)
    (ℱ : Set α → Set β) (ρ : Set α → Set α → β → β) (U₀ : Set α) (x : α) :
    Set (Set α × β) → Set (Set α × β) :=
  directLimDesc (indRingMorphisms ρ U₀) (openNhds (indIsOpen S isOpen U₀) x) (indSheaf ℱ U₀)
    (stalkClass isOpen ρ ℱ x) ∅

section StalkDefs
variable {α : Type u} {β : Type v} (isOpen : Set α → Prop) (ρ : Set α → Set α → β → β)
  (ℱ : Set α → Set β) (x : α)
/-- Definitional unfolding of `stalkCarrier`. -/
theorem stalkCarrier_def : stalkCarrier isOpen ρ ℱ x = directLimCarrier ρ (openNhds isOpen x) ℱ :=
  rfl
/-- Definitional unfolding of `stalkClass`. -/
theorem stalkClass_def (U : Set α) (s : β) :
    stalkClass isOpen ρ ℱ x U s = directLimClass ρ (openNhds isOpen x) ℱ U s := rfl
/-- Definitional unfolding of `stalkAdd`. -/
theorem stalkAdd_def (addStr : Set α → β → β → β) :
    stalkAdd isOpen ρ addStr ℱ x = directLimAdd ρ addStr (openNhds isOpen x) ℱ := rfl
/-- Definitional unfolding of `stalkMul`. -/
theorem stalkMul_def (mulStr : Set α → β → β → β) :
    stalkMul isOpen ρ mulStr ℱ x = directLimMul ρ mulStr (openNhds isOpen x) ℱ := rfl
/-- Definitional unfolding of `stalkZero`. -/
theorem stalkZero_def (zeroStr : Set α → β) (V : Set α) :
    stalkZero isOpen ρ zeroStr ℱ x V = stalkClass isOpen ρ ℱ x V (zeroStr V) := rfl
/-- Definitional unfolding of `stalkOne`. -/
theorem stalkOne_def (oneStr : Set α → β) (V : Set α) :
    stalkOne isOpen ρ oneStr ℱ x V = stalkClass isOpen ρ ℱ x V (oneStr V) := rfl
/-- Definitional unfolding of `stalkGerm`. -/
theorem stalkGerm_def (U : Set α) :
    stalkGerm isOpen ρ ℱ x U = canonicalFun ρ (openNhds isOpen x) ℱ U := rfl
/-- Pointwise evaluation of `stalkGerm`. -/
@[simp, grind =] theorem stalkGerm_apply (U : Set α) (s : β) :
    stalkGerm isOpen ρ ℱ x U s = stalkClass isOpen ρ ℱ x U s := rfl
/-- Definitional unfolding of `indSheafStalkToStalk`. -/
theorem indSheafStalkToStalk_def (S U₀ : Set α) :
    indSheafStalkToStalk S isOpen ℱ ρ U₀ x =
      directLimDesc (indRingMorphisms ρ U₀) (openNhds (indIsOpen S isOpen U₀) x) (indSheaf ℱ U₀)
        (stalkClass isOpen ρ ℱ x) ∅ := rfl
end StalkDefs

/-- Membership characterization for `stalkCarrier`. -/
@[simp, grind =] theorem mem_stalkCarrier_iff {α : Type u} {β : Type v} {isOpen : Set α → Prop}
    {ρ : Set α → Set α → β → β} {ℱ : Set α → Set β} {x : α} {C : Set (Set α × β)} :
    C ∈ stalkCarrier isOpen ρ ℱ x ↔
      ∃ U ∈ openNhds isOpen x, ∃ s ∈ ℱ U, C = stalkClass isOpen ρ ℱ x U s := Iff.rfl
/-- Every section `s ∈ ℱ U` over `U ∈ openNhds isOpen x` defines an element of `stalkCarrier`. -/
theorem stalkClass_mem {α : Type u} {β : Type v} {isOpen : Set α → Prop}
    {ρ : Set α → Set α → β → β} {ℱ : Set α → Set β} {x : α} {U : Set α} {s : β}
    (hU : U ∈ openNhds isOpen x) (hs : s ∈ ℱ U) :
    stalkClass isOpen ρ ℱ x U s ∈ stalkCarrier isOpen ρ ℱ x := directLimClass_mem hU hs

section StalkAPI
variable {α : Type u} {β : Type v} {S : Set α} {isOpen : Set α → Prop}
  {ℱ : Set α → Set β} {ρ : Set α → Set α → β → β} {b : β}
  {addStr mulStr : Set α → β → β → β} {zeroStr oneStr : Set α → β}

/-- Two germs in `stalkCarrier` are equal iff they agree on some open neighborhood `W ⊆ U ∩ V`. -/
theorem stalkClass_eq_iff (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U V : Set α} {s t : β} (hU : U ∈ openNhds isOpen x) (hs : s ∈ ℱ U)
    (hV : V ∈ openNhds isOpen x) (ht : t ∈ ℱ V) :
    stalkClass isOpen ρ ℱ x U s = stalkClass isOpen ρ ℱ x V t ↔
      ∃ W ∈ openNhds isOpen x, W ⊆ U ∩ V ∧ ρ U W s = ρ V W t :=
  directLimClass_eq_iff hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hU hs hV ht
/-- Restricting a section `s ∈ ℱ U` to `V ⊆ U` in `openNhds isOpen x` preserves its germ. -/
theorem stalkClass_res_eq (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U V : Set α} {s : β} (hU : U ∈ openNhds isOpen x) (hV : V ∈ openNhds isOpen x)
    (hVU : V ⊆ U) (hs : s ∈ ℱ U) :
    stalkClass isOpen ρ ℱ x V (ρ U V s) = stalkClass isOpen ρ ℱ x U s :=
  directLimClass_res_eq hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hU hV hVU hs
/-- Evaluation of `stalkAdd` on two germs over the same open neighborhood `W` of `x`. -/
theorem stalkAdd_same (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {W : Set α} {s t : β} (hW : W ∈ openNhds isOpen x) (hs : s ∈ ℱ W) (ht : t ∈ ℱ W) :
    stalkAdd isOpen ρ addStr ℱ x (stalkClass isOpen ρ ℱ x W s) (stalkClass isOpen ρ ℱ x W t) =
      stalkClass isOpen ρ ℱ x W (addStr W s t) :=
  directLimAdd_same hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hW hs ht
/-- Evaluation of `stalkMul` on two germs over the same open neighborhood `W` of `x`. -/
theorem stalkMul_same (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {W : Set α} {s t : β} (hW : W ∈ openNhds isOpen x) (hs : s ∈ ℱ W) (ht : t ∈ ℱ W) :
    stalkMul isOpen ρ mulStr ℱ x (stalkClass isOpen ρ ℱ x W s) (stalkClass isOpen ρ ℱ x W t) =
      stalkClass isOpen ρ ℱ x W (mulStr W s t) :=
  directLimMul_same hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hW hs ht
/-- Independence of `stalkZero` from the choice of `U, V ∈ openNhds isOpen x`. -/
theorem stalkZero_eq (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U V : Set α} (hU : U ∈ openNhds isOpen x) (hV : V ∈ openNhds isOpen x) :
    stalkZero isOpen ρ zeroStr ℱ x U = stalkZero isOpen ρ zeroStr ℱ x V :=
  directLimClass_zero_eq hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hU hV
/-- Independence of `stalkOne` from the choice of `U, V ∈ openNhds isOpen x`. -/
theorem stalkOne_eq (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U V : Set α} (hU : U ∈ openNhds isOpen x) (hV : V ∈ openNhds isOpen x) :
    stalkOne isOpen ρ oneStr ℱ x U = stalkOne isOpen ρ oneStr ℱ x V :=
  directLimClass_one_eq hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hU hV
/-- For any presheaf of rings `ℱ` and `V ∈ openNhds isOpen x`, the stalk `ℱ_x` is a ring. -/
theorem stalk_isRing (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {V : Set α} (hV : V ∈ openNhds isOpen x) :
    IsRing (stalkCarrier isOpen ρ ℱ x) (stalkAdd isOpen ρ addStr ℱ x) (stalkMul isOpen ρ mulStr ℱ x)
      (stalkZero isOpen ρ zeroStr ℱ x V) (stalkOne isOpen ρ oneStr ℱ x V) :=
  directLim_isRing hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hV
/-- When sections over open neighborhoods of `x` are commutative rings, `ℱ_x` is commutative. -/
theorem stalk_isCommRing (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} (hcomm : ∀ ⦃W : Set α⦄, W ∈ openNhds isOpen x →
      IsCommRing (ℱ W) (addStr W) (mulStr W) (zeroStr W) (oneStr W))
    {V : Set α} (hV : V ∈ openNhds isOpen x) :
    IsCommRing (stalkCarrier isOpen ρ ℱ x) (stalkAdd isOpen ρ addStr ℱ x)
      (stalkMul isOpen ρ mulStr ℱ x) (stalkZero isOpen ρ zeroStr ℱ x V)
      (stalkOne isOpen ρ oneStr ℱ x V) :=
  directLim_isCommRing hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hcomm hV
/-- The canonical germ map `stalkGerm` is a carrier-set ring homomorphism `ℱ U → ℱ_x`. -/
theorem stalkGerm_isRingHom (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {x : α} {U V : Set α} (hU : U ∈ openNhds isOpen x) (hV : V ∈ openNhds isOpen x) :
    IsRingHom (stalkGerm isOpen ρ ℱ x U) (ℱ U) (addStr U) (mulStr U) (zeroStr U) (oneStr U)
      (stalkCarrier isOpen ρ ℱ x) (stalkAdd isOpen ρ addStr ℱ x) (stalkMul isOpen ρ mulStr ℱ x)
      (stalkZero isOpen ρ zeroStr ℱ x V) (stalkOne isOpen ρ oneStr ℱ x V) :=
  canonicalFun_isRingHom hℱ (openNhds_isDirectedOpenFamily hℱ.isTopSpace x) hU hV

private lemma indSheafStalkToStalk_compat
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U₀ : Set α} (hU₀ : isOpen U₀) {x : α} :
    ∀ ⦃W W' : Set α⦄ ⦃s : β⦄, W ∈ openNhds (indIsOpen S isOpen U₀) x →
      W' ∈ openNhds (indIsOpen S isOpen U₀) x → W' ⊆ W → s ∈ indSheaf ℱ U₀ W →
      (stalkClass isOpen ρ ℱ x W' ∘ indRingMorphisms ρ U₀ W W') s =
        stalkClass isOpen ρ ℱ x W s := by
  intro W W' s hW hW' hsub hs
  have hWs := (indIsOpen_iff_of_isOpen hℱ.isTopSpace hU₀).mp hW.1
  have hW's := (indIsOpen_iff_of_isOpen hℱ.isTopSpace hU₀).mp hW'.1
  rw [indSheaf_def, Set.inter_eq_right.mpr hWs.1] at hs
  simp only [Function.comp_apply, indRingMorphisms_def, Set.inter_eq_right.mpr hWs.1,
    Set.inter_eq_right.mpr hW's.1]
  exact stalkClass_res_eq hℱ ⟨hWs.2, hW.2⟩ ⟨hW's.2, hW'.2⟩ hsub hs

/-- On a germ `[(W, s)]` in `(ℱ|_{U₀})_x`, `indSheafStalkToStalk` yields `[(W, s)]` in `ℱ_x`. -/
theorem indSheafStalkToStalk_class
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U₀ W : Set α} {x : α} {s : β} (hU₀ : isOpen U₀)
    (hW : W ∈ openNhds (indIsOpen S isOpen U₀) x) (hs : s ∈ indSheaf ℱ U₀ W) :
    indSheafStalkToStalk S isOpen ℱ ρ U₀ x
        (stalkClass (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indSheaf ℱ U₀) x W s) =
      stalkClass isOpen ρ ℱ x W s :=
  directLimDesc_class (ψ := stalkClass isOpen ρ ℱ x) ∅ (indSheafStalkToStalk_compat hℱ hU₀) hW hs

/-- Stalk invariance under restriction to an open neighborhood `U₀` (`isOpen U₀`, `x ∈ U₀`). -/
theorem indSheafStalkToStalk_isRingIso
    (hℱ : IsPresheafOfRings S isOpen ℱ ρ b addStr mulStr zeroStr oneStr)
    {U₀ V₀ V : Set α} {x : α} (hU₀ : isOpen U₀) (hxU₀ : x ∈ U₀)
    (hV₀ : V₀ ∈ openNhds (indIsOpen S isOpen U₀) x) (hV : V ∈ openNhds isOpen x) :
    IsRingIso (indSheafStalkToStalk S isOpen ℱ ρ U₀ x)
      (stalkCarrier (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indSheaf ℱ U₀) x)
      (stalkAdd (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indAddStr addStr U₀)
        (indSheaf ℱ U₀) x)
      (stalkMul (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indMulStr mulStr U₀)
        (indSheaf ℱ U₀) x)
      (stalkZero (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indZeroStr zeroStr U₀)
        (indSheaf ℱ U₀) x V₀)
      (stalkOne (indIsOpen S isOpen U₀) (indRingMorphisms ρ U₀) (indOneStr oneStr U₀)
        (indSheaf ℱ U₀) x V₀)
      (stalkCarrier isOpen ρ ℱ x) (stalkAdd isOpen ρ addStr ℱ x) (stalkMul isOpen ρ mulStr ℱ x)
      (stalkZero isOpen ρ zeroStr ℱ x V) (stalkOne isOpen ρ oneStr ℱ x V) := by
  have hS := hℱ.isTopSpace; have hind := indSheaf_isPresheafOfRings hℱ hU₀
  have hψ : ∀ ⦃W : Set α⦄, W ∈ openNhds (indIsOpen S isOpen U₀) x →
      IsRingHom (stalkClass isOpen ρ ℱ x W) (indSheaf ℱ U₀ W) (indAddStr addStr U₀ W)
        (indMulStr mulStr U₀ W) (indZeroStr zeroStr U₀ W) (indOneStr oneStr U₀ W)
        (stalkCarrier isOpen ρ ℱ x) (stalkAdd isOpen ρ addStr ℱ x) (stalkMul isOpen ρ mulStr ℱ x)
        (stalkZero isOpen ρ zeroStr ℱ x V) (stalkOne isOpen ρ oneStr ℱ x V) := fun W hW ↦ by
    have hWs := (indIsOpen_iff_of_isOpen hS hU₀).mp hW.1
    rw [indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def,
      Set.inter_eq_right.mpr hWs.1]
    exact stalkGerm_isRingHom hℱ ⟨hWs.2, hW.2⟩ hV
  have hhom := directLimDesc_isRingHom hind (openNhds_isDirectedOpenFamily hind.isTopSpace x)
    (stalk_isRing hℱ hV) ∅ hψ (indSheafStalkToStalk_compat hℱ hU₀) hV₀
  refine isRingIso_iff_bijOn.mpr ⟨hhom, hhom.2.2.1, fun C₁ hC₁ C₂ hC₂ heq ↦ ?_, fun C hC ↦ ?_⟩
  · rw [mem_stalkCarrier_iff] at hC₁ hC₂
    rcases hC₁ with ⟨W₁, hW₁, s₁, hs₁, rfl⟩; rcases hC₂ with ⟨W₂, hW₂, s₂, hs₂, rfl⟩
    rw [indSheafStalkToStalk_class hℱ hU₀ hW₁ hs₁,
      indSheafStalkToStalk_class hℱ hU₀ hW₂ hs₂] at heq
    have hW₁s := (indIsOpen_iff_of_isOpen hS hU₀).mp hW₁.1
    have hW₂s := (indIsOpen_iff_of_isOpen hS hU₀).mp hW₂.1
    have hs₁' : s₁ ∈ ℱ W₁ := by rwa [indSheaf_def, Set.inter_eq_right.mpr hW₁s.1] at hs₁
    have hs₂' : s₂ ∈ ℱ W₂ := by rwa [indSheaf_def, Set.inter_eq_right.mpr hW₂s.1] at hs₂
    obtain ⟨Z, hZ, hZsub, hres⟩ :=
      (stalkClass_eq_iff hℱ ⟨hW₁s.2, hW₁.2⟩ hs₁' ⟨hW₂s.2, hW₂.2⟩ hs₂').mp heq
    have hZU₀ : Z ⊆ U₀ := (Set.subset_inter_iff.mp hZsub).1.trans hW₁s.1
    refine (stalkClass_eq_iff hind hW₁ hs₁ hW₂ hs₂).mpr
      ⟨Z, ⟨(indIsOpen_iff_of_isOpen hS hU₀).mpr ⟨hZU₀, hZ.1⟩, hZ.2⟩, hZsub, ?_⟩
    rwa [indRingMorphisms_def, indRingMorphisms_def, Set.inter_eq_right.mpr hW₁s.1,
      Set.inter_eq_right.mpr hW₂s.1, Set.inter_eq_right.mpr hZU₀]
  · rw [mem_stalkCarrier_iff] at hC; rcases hC with ⟨U, hU, s, hs, rfl⟩
    have hWo := hS.isOpen_inter hU₀ hU.1
    have hW₀ : U₀ ∩ U ∈ openNhds (indIsOpen S isOpen U₀) x :=
      ⟨(indIsOpen_iff_of_isOpen hS hU₀).mpr ⟨Set.inter_subset_left, hWo⟩, hxU₀, hU.2⟩
    have ht : ρ U (U₀ ∩ U) s ∈ indSheaf ℱ U₀ (U₀ ∩ U) := by
      rw [indSheaf_def, Set.inter_eq_right.mpr Set.inter_subset_left]
      exact hℱ.res_mem hU.1 hWo Set.inter_subset_right hs
    exact ⟨_, stalkClass_mem hW₀ ht, (indSheafStalkToStalk_class hℱ hU₀ hW₀ ht).trans
      (stalkClass_res_eq hℱ hU ⟨hWo, hxU₀, hU.2⟩ Set.inter_subset_right hs)⟩
end StalkAPI

/-! ### 3. Induced morphism between stalks -/

/-- Induced morphism `φ_{f, x} : 𝒪_{Y, f x} → 𝒪_{X, x}` between stalks associated to `(f, φf)`. -/
noncomputable def inducedStalkMorphism {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β)
    (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ)
    (f : α → γ) (φf : Set γ → δ → β) (x : α) (C : Set (Set γ × δ)) : Set (Set α × β) :=
  @dite (Set (Set α × β)) (C ∈ stalkCarrier isOpenY ρY 𝒪Y (f x) ∧ C.Nonempty)
    (Classical.propDecidable _)
    (fun h ↦ let r := h.2.some; stalkClass isOpenX ρX 𝒪X x (preimageIn X f r.1) (φf r.1 r.2))
    (fun _ ↦ ∅)
/-- First factor `𝒪_{Y, f x} → colim_I (f_* 𝒪X)` of `inducedStalkMorphism`. -/
noncomputable def stalkToImDirectLim {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
    (X : Set α) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β)
    (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ)
    (f : α → γ) (φf : Set γ → δ → β) (x : α) : Set (Set γ × δ) → Set (Set γ × β) :=
  directLimDesc ρY (openNhds isOpenY (f x)) 𝒪Y
    (fun V s ↦ directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x))
      (imSheaf 𝒪X X f) V (φf V s)) ∅
/-- Second factor `colim_I (f_* 𝒪X) → 𝒪_{X, x}` of `inducedStalkMorphism`. -/
noncomputable def imDirectLimToStalk {α : Type u} {β : Type v} {γ : Type w}
    (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β)
    (isOpenY : Set γ → Prop) (f : α → γ) (x : α) : Set (Set γ × β) → Set (Set α × β) :=
  directLimDesc (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f)
    (fun V t ↦ stalkClass isOpenX ρX 𝒪X x (preimageIn X f V) t) ∅

section InducedStalkDefs
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z}
  (X : Set α) (isOpenX : Set α → Prop) (𝒪X : Set α → Set β) (ρX : Set α → Set α → β → β)
  (isOpenY : Set γ → Prop) (𝒪Y : Set γ → Set δ) (ρY : Set γ → Set γ → δ → δ)
  (f : α → γ) (φf : Set γ → δ → β) (x : α)
/-- Definitional unfolding of `inducedStalkMorphism`. -/
theorem inducedStalkMorphism_def (C : Set (Set γ × δ)) :
    inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x C =
      @dite (Set (Set α × β)) (C ∈ stalkCarrier isOpenY ρY 𝒪Y (f x) ∧ C.Nonempty)
        (Classical.propDecidable _)
        (fun h ↦ let r := h.2.some; stalkClass isOpenX ρX 𝒪X x (preimageIn X f r.1) (φf r.1 r.2))
        (fun _ ↦ ∅) := rfl
/-- Definitional unfolding of `stalkToImDirectLim`. -/
theorem stalkToImDirectLim_def : stalkToImDirectLim X 𝒪X ρX isOpenY 𝒪Y ρY f φf x =
    directLimDesc ρY (openNhds isOpenY (f x)) 𝒪Y
      (fun V s ↦ directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x))
        (imSheaf 𝒪X X f) V (φf V s)) ∅ := rfl
/-- Definitional unfolding of `imDirectLimToStalk`. -/
theorem imDirectLimToStalk_def : imDirectLimToStalk X isOpenX 𝒪X ρX isOpenY f x =
    directLimDesc (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f)
      (fun V t ↦ stalkClass isOpenX ρX 𝒪X x (preimageIn X f V) t) ∅ := rfl
end InducedStalkDefs

section InducedStalkAPI
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type z} {ε : Type u₁} {ζ : Type v₁}
  {X : Set α} {isOpenX : Set α → Prop} {𝒪X : Set α → Set β} {ρX : Set α → Set α → β → β} {bX : β}
  {addX mulX : Set α → β → β → β} {zeroX oneX : Set α → β}
  {Y : Set γ} {isOpenY : Set γ → Prop} {𝒪Y : Set γ → Set δ} {ρY : Set γ → Set γ → δ → δ} {bY : δ}
  {addY mulY : Set γ → δ → δ → δ} {zeroY oneY : Set γ → δ}
  {Z : Set ε} {isOpenZ : Set ε → Prop} {𝒪Z : Set ε → Set ζ} {ρZ : Set ε → Set ε → ζ → ζ} {bZ : ζ}
  {addZ mulZ : Set ε → ζ → ζ → ζ} {zeroZ oneZ : Set ε → ζ}
  {f : α → γ} {φf : Set γ → δ → β} {g : γ → ε} {φg : Set ε → ζ → δ}

private lemma imDirectLimToStalk_compat
    (hX : IsPresheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    (hf : IsContinuousMap X isOpenX Y isOpenY f) {x : α} (hx : x ∈ X) :
    ∀ ⦃V₁ V₂ : Set γ⦄ ⦃t : β⦄, V₁ ∈ openNhds isOpenY (f x) → V₂ ∈ openNhds isOpenY (f x) →
      V₂ ⊆ V₁ → t ∈ imSheaf 𝒪X X f V₁ →
      ((fun V s ↦ stalkClass isOpenX ρX 𝒪X x (preimageIn X f V) s) V₂ ∘
        imSheafMorphisms ρX X f V₁ V₂) t = stalkClass isOpenX ρX 𝒪X x (preimageIn X f V₁) t := by
  intro V₁ V₂ t hV₁ hV₂ hsub ht; simp only [Function.comp_apply, imSheafMorphisms_def]
  exact stalkClass_res_eq hX ⟨hf.isOpen_preimageIn hV₁.1, hx, hV₁.2⟩
    ⟨hf.isOpen_preimageIn hV₂.1, hx, hV₂.2⟩ (preimageIn_mono hsub) ht

/-- Evaluation of `imDirectLimToStalk` on `[(V, t)]` in `colim_I (f_* 𝒪X)`. -/
theorem imDirectLimToStalk_class (hX : IsPresheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    (hf : IsContinuousMap X isOpenX Y isOpenY f) {x : α} (hx : x ∈ X)
    {V : Set γ} {t : β} (hV : V ∈ openNhds isOpenY (f x)) (ht : t ∈ imSheaf 𝒪X X f V) :
    imDirectLimToStalk X isOpenX 𝒪X ρX isOpenY f x
        (directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) V t) =
      stalkClass isOpenX ρX 𝒪X x (preimageIn X f V) t :=
  directLimDesc_class (ψ := fun W s ↦ stalkClass isOpenX ρX 𝒪X x (preimageIn X f W) s) ∅
    (imDirectLimToStalk_compat hX hf hx) hV ht

/-- `imDirectLimToStalk : colim_I (f_* 𝒪X) → 𝒪_{X, x}` is a ring homomorphism. -/
theorem imDirectLimToStalk_isRingHom
    (hX : IsPresheafOfRings X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    (hf : IsContinuousMap X isOpenX Y isOpenY f) {x : α} (hx : x ∈ X)
    {V : Set γ} (hV : V ∈ openNhds isOpenY (f x)) {U : Set α} (hU : U ∈ openNhds isOpenX x) :
    IsRingHom (imDirectLimToStalk X isOpenX 𝒪X ρX isOpenY f x)
      (directLimCarrier (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimAdd (imSheafMorphisms ρX X f) (imAddStr addX X f)
        (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimMul (imSheafMorphisms ρX X f) (imMulStr mulX X f)
        (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) V
        (imZeroStr zeroX X f V))
      (directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) V
        (imOneStr oneX X f V))
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x) (stalkMul isOpenX ρX mulX 𝒪X x)
      (stalkZero isOpenX ρX zeroX 𝒪X x U) (stalkOne isOpenX ρX oneX 𝒪X x U) :=
  directLimDesc_isRingHom (imSheaf_isPresheafOfRings hX hf)
    (openNhds_isDirectedOpenFamily hf.isTopSpace_target (f x)) (stalk_isRing hX hU) ∅
    (fun W hW ↦ stalkGerm_isRingHom (U := preimageIn X f W) hX ⟨hf.isOpen_preimageIn hW.1, hx, hW.2⟩
      hU) (imDirectLimToStalk_compat hX hf hx) hV

/-- Representative-independent evaluation of `inducedStalkMorphism` on a germ `[(V, s)]`. -/
theorem inducedStalkMorphism_class (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} (hx : x ∈ X) {V : Set γ} {s : δ} (hV : V ∈ openNhds isOpenY (f x)) (hs : s ∈ 𝒪Y V) :
    inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x
        (stalkClass isOpenY ρY 𝒪Y (f x) V s) =
      stalkClass isOpenX ρX 𝒪X x (preimageIn X f V) (φf V s) :=
  directLimDesc_class (ψ := fun W t ↦ stalkClass isOpenX ρX 𝒪X x (preimageIn X f W) (φf W t)) ∅
    (fun V₁ V₂ t hV₁ hV₂ hsub ht ↦ by
      simp only [Function.comp_apply]
      rw [← h.isSheafHom.isPresheafHom.comm hV₁.1 hV₂.1 hsub ht, imSheafMorphisms_def]
      exact stalkClass_res_eq h.source.isPresheafOfRings
        ⟨h.isContinuousMap.isOpen_preimageIn hV₁.1, hx, hV₁.2⟩
        ⟨h.isContinuousMap.isOpen_preimageIn hV₂.1, hx, hV₂.2⟩ (preimageIn_mono hsub)
        ((h.isSheafHom.isPresheafHom.isRingHom hV₁.1).2.2.1 ht)) hV hs

private lemma stalkToImDirectLim_compat (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX
    zeroX oneX Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) (x : α) :
    ∀ ⦃V₁ V₂ : Set γ⦄ ⦃s : δ⦄, V₁ ∈ openNhds isOpenY (f x) → V₂ ∈ openNhds isOpenY (f x) →
      V₂ ⊆ V₁ → s ∈ 𝒪Y V₁ →
      ((fun V t ↦ directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x))
          (imSheaf 𝒪X X f) V (φf V t)) V₂ ∘ ρY V₁ V₂) s =
        directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x))
          (imSheaf 𝒪X X f) V₁ (φf V₁ s) := by
  intro V₁ V₂ s hV₁ hV₂ hsub hs; simp only [Function.comp_apply]
  rw [← h.isSheafHom.isPresheafHom.comm hV₁.1 hV₂.1 hsub hs]
  exact directLimClass_res_eq
    (imSheaf_isPresheafOfRings h.source.isPresheafOfRings h.isContinuousMap)
    (openNhds_isDirectedOpenFamily h.target.isTopSpace (f x)) hV₁ hV₂ hsub
    ((h.isSheafHom.isPresheafHom.isRingHom hV₁.1).2.2.1 hs)

/-- Evaluation of `stalkToImDirectLim` on a germ `[(V, s)]` in `𝒪_{Y, f x}`. -/
theorem stalkToImDirectLim_class (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} {V : Set γ} {s : δ} (hV : V ∈ openNhds isOpenY (f x)) (hs : s ∈ 𝒪Y V) :
    stalkToImDirectLim X 𝒪X ρX isOpenY 𝒪Y ρY f φf x (stalkClass isOpenY ρY 𝒪Y (f x) V s) =
      directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x))
        (imSheaf 𝒪X X f) V (φf V s) :=
  directLimDesc_class (ψ := fun W t ↦ directLimClass (imSheafMorphisms ρX X f)
    (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) W (φf W t)) ∅ (stalkToImDirectLim_compat h x) hV hs

/-- `stalkToImDirectLim : 𝒪_{Y, f x} → colim_I (f_* 𝒪X)` is a ring homomorphism. -/
theorem stalkToImDirectLim_isRingHom (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) {x : α} {V : Set γ}
    (hV : V ∈ openNhds isOpenY (f x)) :
    IsRingHom (stalkToImDirectLim X 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
      (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
      (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
      (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
      (directLimCarrier (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimAdd (imSheafMorphisms ρX X f) (imAddStr addX X f)
        (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimMul (imSheafMorphisms ρX X f) (imMulStr mulX X f)
        (openNhds isOpenY (f x)) (imSheaf 𝒪X X f))
      (directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) V
        (imZeroStr zeroX X f V))
      (directLimClass (imSheafMorphisms ρX X f) (openNhds isOpenY (f x)) (imSheaf 𝒪X X f) V
        (imOneStr oneX X f V)) := by
  have him := imSheaf_isPresheafOfRings h.source.isPresheafOfRings h.isContinuousMap
  have hIY := openNhds_isDirectedOpenFamily h.target.isTopSpace (f x)
  exact directLimDesc_isRingHom h.target.isPresheafOfRings hIY (directLim_isRing him hIY hV) ∅
    (fun W hW ↦ (canonicalFun_isRingHom him hIY hW hV).comp
      (h.isSheafHom.isPresheafHom.isRingHom hW.1)) (stalkToImDirectLim_compat h x) hV

/-- Two-step factorization of `inducedStalkMorphism` on `stalkCarrier isOpenY ρY 𝒪Y (f x)`. -/
theorem imDirectLimToStalk_comp_stalkToImDirectLim
    (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} (hx : x ∈ X) {C : Set (Set γ × δ)} (hC : C ∈ stalkCarrier isOpenY ρY 𝒪Y (f x)) :
    imDirectLimToStalk X isOpenX 𝒪X ρX isOpenY f x
        (stalkToImDirectLim X 𝒪X ρX isOpenY 𝒪Y ρY f φf x C) =
      inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x C := by
  rw [mem_stalkCarrier_iff] at hC; rcases hC with ⟨V, hV, s, hs, rfl⟩
  rw [stalkToImDirectLim_class h hV hs, imDirectLimToStalk_class h.source.isPresheafOfRings
    h.isContinuousMap hx hV ((h.isSheafHom.isPresheafHom.isRingHom hV.1).2.2.1 hs),
    inducedStalkMorphism_class h hx hV hs]

/-- `inducedStalkMorphism` is a carrier-set ring homomorphism `𝒪_{Y, f x} → 𝒪_{X, x}`. -/
theorem inducedStalkMorphism_isRingHom (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) {x : α} (hx : x ∈ X)
    {V : Set γ} (hV : V ∈ openNhds isOpenY (f x)) {U : Set α} (hU : U ∈ openNhds isOpenX x) :
    IsRingHom (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
      (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
      (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
      (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x) (stalkMul isOpenX ρX mulX 𝒪X x)
      (stalkZero isOpenX ρX zeroX 𝒪X x U) (stalkOne isOpenX ρX oneX 𝒪X x U) :=
  ((imDirectLimToStalk_isRingHom h.source.isPresheafOfRings h.isContinuousMap hx hV hU).comp
    (stalkToImDirectLim_isRingHom h hV)).congr
    fun _ hC ↦ (imDirectLimToStalk_comp_stalkToImDirectLim h hx hC).symm

/-- Congruence for `inducedStalkMorphism` when `(f', φf')` agrees with `(f, φf)` on `X` and `𝒪Y`. -/
theorem inducedStalkMorphism_congr (h : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
    Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf) {f' : α → γ} {φf' : Set γ → δ → β}
    (hf : ∀ z ∈ X, f' z = f z) (hφ : ∀ ⦃V : Set γ⦄, isOpenY V → ∀ s ∈ 𝒪Y V, φf' V s = φf V s)
    {x : α} (hx : x ∈ X) {C : Set (Set γ × δ)} (hC : C ∈ stalkCarrier isOpenY ρY 𝒪Y (f x)) :
    inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f' φf' x C =
      inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x C := by
  rw [mem_stalkCarrier_iff] at hC; rcases hC with ⟨V, hV, s, hs, rfl⟩
  have hfx := hf x hx
  have hC' : stalkClass isOpenY ρY 𝒪Y (f x) V s = stalkClass isOpenY ρY 𝒪Y (f' x) V s := by rw [hfx]
  rw [hC', inducedStalkMorphism_class (h.congr hf hφ) hx (hfx ▸ hV) hs, ← hC',
    inducedStalkMorphism_class h hx hV hs, preimageIn_congr hf, hφ hV.1 s hs]

/-- Identity functoriality of `inducedStalkMorphism` on `stalkCarrier`. -/
theorem inducedStalkMorphism_id (hX : IsRingedSpace X isOpenX 𝒪X ρX bX addX mulX zeroX oneX)
    {x : α} (hx : x ∈ X) {C : Set (Set α × β)} (hC : C ∈ stalkCarrier isOpenX ρX 𝒪X x) :
    inducedStalkMorphism X isOpenX 𝒪X ρX isOpenX 𝒪X ρX _root_.id (fun _ ↦ _root_.id) x C = C := by
  rw [mem_stalkCarrier_iff] at hC; rcases hC with ⟨U, hU, s, hs, rfl⟩
  have hU_id : U ∈ openNhds isOpenX (_root_.id x) := hU
  change inducedStalkMorphism X isOpenX 𝒪X ρX isOpenX 𝒪X ρX _root_.id (fun _ ↦ _root_.id) x
    (stalkClass isOpenX ρX 𝒪X (_root_.id x) U s) = stalkClass isOpenX ρX 𝒪X x U s
  rw [inducedStalkMorphism_class (IsRingedSpaceHom.id hX) hx hU_id hs,
    preimageIn_id_of_subset (hX.isTopSpace.subset_carrier hU.1)]; rfl

/-- Composition functoriality of `inducedStalkMorphism` on `stalkCarrier`. -/
theorem inducedStalkMorphism_comp
    (hg : IsRingedSpaceHom Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY
      Z isOpenZ 𝒪Z ρZ bZ addZ mulZ zeroZ oneZ g φg)
    (hf : IsRingedSpaceHom X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} (hx : x ∈ X) {C : Set (Set ε × ζ)} (hC : C ∈ stalkCarrier isOpenZ ρZ 𝒪Z (g (f x))) :
    inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x
        (inducedStalkMorphism Y isOpenY 𝒪Y ρY isOpenZ 𝒪Z ρZ g φg (f x) C) =
      inducedStalkMorphism X isOpenX 𝒪X ρX isOpenZ 𝒪Z ρZ
        (g ∘ f) (compRingedSheafHom Y g φf φg) x C := by
  rw [mem_stalkCarrier_iff] at hC; rcases hC with ⟨W, hW, s, hs, rfl⟩
  have hfx := hf.isContinuousMap.mapsTo hx
  have hWY : preimageIn Y g W ∈ openNhds isOpenY (f x) :=
    ⟨hg.isContinuousMap.isOpen_preimageIn hW.1, hfx, hW.2⟩
  have hW_gf : W ∈ openNhds isOpenZ ((g ∘ f) x) := hW
  rw [inducedStalkMorphism_class hg hfx hW hs,
    inducedStalkMorphism_class hf hx hWY ((hg.isSheafHom.isPresheafHom.isRingHom hW.1).2.2.1 hs)]
  change _ = inducedStalkMorphism X isOpenX 𝒪X ρX isOpenZ 𝒪Z ρZ (g ∘ f)
    (compRingedSheafHom Y g φf φg) x (stalkClass isOpenZ ρZ 𝒪Z ((g ∘ f) x) W s)
  rw [inducedStalkMorphism_class (hg.comp hf) hx hW_gf hs,
    preimageIn_comp hf.isContinuousMap.mapsTo g W, compRingedSheafHom_apply]

/-- Every `IsRingedSpaceIso` induces a carrier-set ring isomorphism on stalks at each `x ∈ X`. -/
theorem IsRingedSpaceIso.inducedStalkMorphism_isRingIso
    (h : IsRingedSpaceIso X isOpenX 𝒪X ρX bX addX mulX zeroX oneX
      Y isOpenY 𝒪Y ρY bY addY mulY zeroY oneY f φf)
    {x : α} (hx : x ∈ X) {V : Set γ} (hV : V ∈ openNhds isOpenY (f x))
    {U : Set α} (hU : U ∈ openNhds isOpenX x) :
    IsRingIso (inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x)
      (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
      (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
      (stalkOne isOpenY ρY oneY 𝒪Y (f x) V)
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x) (stalkMul isOpenX ρX mulX 𝒪X x)
      (stalkZero isOpenX ρX zeroX 𝒪X x U) (stalkOne isOpenX ρX oneX 𝒪X x U) := by
  obtain ⟨fInv, ψ, hg, hleft, hright, hcomp_X, hcomp_Y⟩ := h.exists_inv
  have hfx := h.1.isContinuousMap.mapsTo hx; have hgfx := hleft x hx
  have hξ : IsRingHom (inducedStalkMorphism Y isOpenY 𝒪Y ρY isOpenX 𝒪X ρX fInv ψ (f x))
      (stalkCarrier isOpenX ρX 𝒪X x) (stalkAdd isOpenX ρX addX 𝒪X x) (stalkMul isOpenX ρX mulX 𝒪X x)
      (stalkZero isOpenX ρX zeroX 𝒪X x U) (stalkOne isOpenX ρX oneX 𝒪X x U)
      (stalkCarrier isOpenY ρY 𝒪Y (f x)) (stalkAdd isOpenY ρY addY 𝒪Y (f x))
      (stalkMul isOpenY ρY mulY 𝒪Y (f x)) (stalkZero isOpenY ρY zeroY 𝒪Y (f x) V)
      (stalkOne isOpenY ρY oneY 𝒪Y (f x) V) := by
    have hrh := inducedStalkMorphism_isRingHom hg hfx (hgfx.symm ▸ hU) hV; rwa [hgfx] at hrh
  refine ⟨inducedStalkMorphism_isRingHom h.1 hx hV hU,
    inducedStalkMorphism Y isOpenY 𝒪Y ρY isOpenX 𝒪X ρX fInv ψ (f x), hξ,
    fun C hC ↦ ?_, fun D hD ↦ ?_⟩
  · have hC' : C ∈ stalkCarrier isOpenY ρY 𝒪Y (f (fInv (f x))) := by rwa [hright (f x) hfx]
    have hinner :
        inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf x C =
          inducedStalkMorphism X isOpenX 𝒪X ρX isOpenY 𝒪Y ρY f φf (fInv (f x)) C := by rw [hgfx]
    rw [hinner]
    exact (inducedStalkMorphism_comp h.1 hg hfx hC').trans
      ((inducedStalkMorphism_congr (IsRingedSpaceHom.id h.1.target) hright hcomp_Y hfx hC).trans
        (inducedStalkMorphism_id h.1.target hfx hC))
  · have hD' : D ∈ stalkCarrier isOpenX ρX 𝒪X (fInv (f x)) := by rwa [hgfx]
    exact (inducedStalkMorphism_comp hg h.1 hx hD').trans
      ((inducedStalkMorphism_congr (IsRingedSpaceHom.id h.1.source) hleft hcomp_X hx hD).trans
        (inducedStalkMorphism_id h.1.source hx hD))
end InducedStalkAPI

end Papers.arxiv_2104_09366
