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

public import Mathlib.AlgebraicGeometry.Restrict
public import Papers.arxiv_2104_09366.LocallyRingedSpace
public import Papers.arxiv_2104_09366.MathlibSheafBridge

/-!
# Canonical Mathlib Stalk, `LocallyRingedSpace`, and Open-Subscheme Bridges

This module connects the explicit-carrier direct-limit stalks, locally ringed spaces, morphisms,
isomorphisms, and induced open subspaces from Anthony Bordg, Lawrence Paulson, and Wenda Li
(`arXiv:2104.09366v3`) to Mathlib's `TopCat.Presheaf.stalk`,
`AlgebraicGeometry.LocallyRingedSpace`, and `AlgebraicGeometry.Scheme.Opens.toScheme`.

## Main declarations

- `mathlibGermMap`, `explicitStalkToMathlibStalk`, `explicitStalkToMathlibStalk_class`,
  `explicitStalkToMathlibStalk_isRingIso`, `mathlibStalkRingEquiv`: canonical ring isomorphism
  between `stalkCarrier` of `mathlibSheafCarrier F` at `x` and `(F.presheaf.stalk x : Type u)`.
- `mathlibLocallyRingedSpace_isLocallyRingedSpace`, `lrsPreimageOpen`, `mathlibLRSSheafHom`,
  `mathlibLRSHom_isRingedSpaceHom`, `mathlibLRSHom_isLocallyRingedSpaceHom`,
  `mathlibLRSIso_isLocallyRingedSpaceIso`: functorial carrier-set bridge for Mathlib locally ringed
  spaces, morphisms, and isomorphisms.
- `indSheaf_openSubscheme_isLocallyRingedSpaceIso`: explicit `IsLocallyRingedSpaceIso` between the
  induced open subspace `(U.1, indIsOpen ..., indSheaf ...)` and `U.toScheme`.

## Source correspondence

- Complements Section 3 (*Locally Ringed Spaces*) of `arXiv:2104.09366v3`
  (`article.tex`, `\label{sec:schemes}`, lines 1061–1190).
-/

@[expose] public section

namespace Papers.arxiv_2104_09366

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

private lemma sigma_opens_ext {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X)
    {U₁ U₂ : Opens X} (hU : U₁ = U₂)
    {a₁ : F.obj.obj (op U₁)} {a₂ : F.obj.obj (op U₂)}
    (ha : F.obj.map (CategoryTheory.eqToHom hU.symm).op a₁ = a₂) :
    (⟨U₁, a₁⟩ : MathlibSheafSection F) = ⟨U₂, a₂⟩ := by
  subst hU
  have hid : F.obj.map (CategoryTheory.eqToHom (rfl : U₁ = U₁)).op a₁ = a₁ := by
    change F.obj.map (𝟙 (op U₁)) a₁ = a₁
    simp
  rw [← ha, hid]

/-! ### 1. Stalk isomorphism between `stalkCarrier` and `TopCat.Presheaf.stalk` -/

section StalkBridge

/-- Family of germ maps `mathlibSheafCarrier F U → F.presheaf.stalk x` over open neighborhoods `U`
of `x`. -/
noncomputable def mathlibGermMap {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    (U : Set X) (s : MathlibSheafSection F) : (F.presheaf.stalk x : Type u) :=
  @dite (F.presheaf.stalk x : Type u)
    (s.1.1 = U ∧ x ∈ U) (Classical.propDecidable _)
    (fun h ↦ F.presheaf.germ s.1 x (show x ∈ s.1.1 by rw [h.1]; exact h.2) s.2)
    (fun _ ↦ 0)

private lemma mathlibGermMap_eq {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    {U : Opens X} (hxU : x ∈ U) (a : F.obj.obj (op U)) :
    mathlibGermMap F x U.1 ⟨U, a⟩ = F.presheaf.germ U x hxU a := by
  have hcond : (⟨U, a⟩ : MathlibSheafSection F).1.1 = U.1 ∧ x ∈ U.1 := ⟨rfl, hxU⟩
  dsimp only [mathlibGermMap]
  exact dite_eq_left_of_eq_true (eq_true hcond)

private lemma mathlibGermMap_isRingHom {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    {U : Set X} (hU : U ∈ openNhds IsOpen x) :
    IsRingHom (mathlibGermMap F x U)
      (mathlibSheafCarrier F U) (mathlibSheafAdd F U) (mathlibSheafMul F U)
      (mathlibSheafZero F U) (mathlibSheafOne F U)
      (Set.univ : Set (F.presheaf.stalk x : Type u)) (· + ·) (· * ·) 0 1 := by
  let Uo : Opens X := ⟨U, hU.1⟩
  have hxUo : x ∈ Uo := hU.2
  refine ⟨mathlibSheaf_isRing F hU.1, isRing_univ (F.presheaf.stalk x : Type u),
    fun _ _ ↦ Set.mem_univ _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    subst hU₁; subst hU₂
    change mathlibGermMap F x Uo.1 (mathlibSheafAdd F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
      mathlibGermMap F x Uo.1 ⟨Uo, a₁⟩ + mathlibGermMap F x Uo.1 ⟨Uo, a₂⟩
    rw [mathlibSheaf_add_eq, mathlibGermMap_eq F x hxUo, mathlibGermMap_eq F x hxUo,
      mathlibGermMap_eq F x hxUo, map_add]
  · change mathlibGermMap F x Uo.1 (mathlibSheafZero F Uo.1) = 0
    rw [mathlibSheaf_zero_eq, mathlibGermMap_eq F x hxUo, map_zero]
  · rintro ⟨U₁, a₁⟩ ⟨U₂, a₂⟩ ha₁ ha₂
    have hU₁ : U₁ = Uo := Opens.ext ha₁
    have hU₂ : U₂ = Uo := Opens.ext ha₂
    subst hU₁; subst hU₂
    change mathlibGermMap F x Uo.1 (mathlibSheafMul F Uo.1 ⟨Uo, a₁⟩ ⟨Uo, a₂⟩) =
      mathlibGermMap F x Uo.1 ⟨Uo, a₁⟩ * mathlibGermMap F x Uo.1 ⟨Uo, a₂⟩
    rw [mathlibSheaf_mul_eq, mathlibGermMap_eq F x hxUo, mathlibGermMap_eq F x hxUo,
      mathlibGermMap_eq F x hxUo, map_mul]
  · change mathlibGermMap F x Uo.1 (mathlibSheafOne F Uo.1) = 1
    rw [mathlibSheaf_one_eq, mathlibGermMap_eq F x hxUo, map_one]

private lemma mathlibGermMap_compat {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X) :
    ∀ ⦃U V : Set X⦄ ⦃s : MathlibSheafSection F⦄,
      U ∈ openNhds IsOpen x → V ∈ openNhds IsOpen x →
      V ⊆ U → s ∈ mathlibSheafCarrier F U →
      (mathlibGermMap F x V ∘ mathlibSheafRes F U V) s = mathlibGermMap F x U s := by
  rintro U V ⟨U₁, a₁⟩ hU hV hVU hs
  let Uo : Opens X := ⟨U, hU.1⟩
  let Vo : Opens X := ⟨V, hV.1⟩
  have hU₁ : U₁ = Uo := Opens.ext hs
  subst hU₁
  have hVUo : Vo ≤ Uo := hVU
  simp only [Function.comp_apply]
  change mathlibGermMap F x Vo.1 (mathlibSheafRes F Uo.1 Vo.1 ⟨Uo, a₁⟩) =
    mathlibGermMap F x Uo.1 ⟨Uo, a₁⟩
  rw [mathlibSheaf_res_eq F hVUo, mathlibGermMap_eq F x hV.2, mathlibGermMap_eq F x hU.2]
  exact F.presheaf.germ_res_apply (CategoryTheory.homOfLE hVUo) x hV.2 a₁

/-- Canonical comparison map from the explicit direct-limit stalk
`stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x` to Mathlib's stalk
`(F.presheaf.stalk x : Type u)`, induced via `directLimDesc` by the germ homomorphisms. -/
noncomputable def explicitStalkToMathlibStalk {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X) :
    Set (Set X × MathlibSheafSection F) → (F.presheaf.stalk x : Type u) :=
  directLimDesc (mathlibSheafRes F) (openNhds IsOpen x) (mathlibSheafCarrier F)
    (mathlibGermMap F x) 0

/-- On any equivalence class `stalkClass ... ⟨U, a⟩` (`x ∈ U`), `explicitStalkToMathlibStalk`
evaluates to `F.presheaf.germ U x hxU a`. -/
theorem explicitStalkToMathlibStalk_class {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    {U : Opens X} (hxU : x ∈ U) (a : F.obj.obj (op U)) :
    explicitStalkToMathlibStalk F x
      (stalkClass IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x U.1 ⟨U, a⟩) =
      F.presheaf.germ U x hxU a := by
  have hUN : U.1 ∈ openNhds IsOpen x := ⟨U.2, hxU⟩
  have hs : (⟨U, a⟩ : MathlibSheafSection F) ∈ mathlibSheafCarrier F U.1 := rfl
  rw [explicitStalkToMathlibStalk, stalkClass_def,
    directLimDesc_class (ψ := mathlibGermMap F x) 0 (mathlibGermMap_compat F x) hUN hs,
    mathlibGermMap_eq F x hxU a]

/-- `explicitStalkToMathlibStalk F x` is a carrier-set ring isomorphism (`IsRingIso`) between the
explicit stalk `stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x` and
`(Set.univ : Set (F.presheaf.stalk x : Type u))`. -/
theorem explicitStalkToMathlibStalk_isRingIso {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X)
    {V : Set X} (hV : V ∈ openNhds IsOpen x) :
    IsRingIso (explicitStalkToMathlibStalk F x)
      (stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x)
      (stalkAdd IsOpen (mathlibSheafRes F) (mathlibSheafAdd F) (mathlibSheafCarrier F) x)
      (stalkMul IsOpen (mathlibSheafRes F) (mathlibSheafMul F) (mathlibSheafCarrier F) x)
      (stalkZero IsOpen (mathlibSheafRes F) (mathlibSheafZero F) (mathlibSheafCarrier F) x V)
      (stalkOne IsOpen (mathlibSheafRes F) (mathlibSheafOne F) (mathlibSheafCarrier F) x V)
      (Set.univ : Set (F.presheaf.stalk x : Type u)) (· + ·) (· * ·) 0 1 := by
  have hℱ := mathlibSheaf_isPresheafOfRings F
  have hI := openNhds_isDirectedOpenFamily (isTopSpace_univ X) x
  have hhom : IsRingHom (explicitStalkToMathlibStalk F x)
      (stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x)
      (stalkAdd IsOpen (mathlibSheafRes F) (mathlibSheafAdd F) (mathlibSheafCarrier F) x)
      (stalkMul IsOpen (mathlibSheafRes F) (mathlibSheafMul F) (mathlibSheafCarrier F) x)
      (stalkZero IsOpen (mathlibSheafRes F) (mathlibSheafZero F) (mathlibSheafCarrier F) x V)
      (stalkOne IsOpen (mathlibSheafRes F) (mathlibSheafOne F) (mathlibSheafCarrier F) x V)
      (Set.univ : Set (F.presheaf.stalk x : Type u)) (· + ·) (· * ·) 0 1 := by
    rw [explicitStalkToMathlibStalk, stalkCarrier_def, stalkAdd_def, stalkMul_def,
      stalkZero_def, stalkOne_def, stalkClass_def, stalkClass_def]
    exact directLimDesc_isRingHom hℱ hI (isRing_univ (F.presheaf.stalk x : Type u)) 0
      (fun _ hU ↦ mathlibGermMap_isRingHom F x hU) (mathlibGermMap_compat F x) hV
  refine isRingIso_iff_bijOn.mpr ⟨hhom, hhom.2.2.1, fun C₁ hC₁ C₂ hC₂ heq ↦ ?_, fun g _ ↦ ?_⟩
  · rw [mem_stalkCarrier_iff] at hC₁ hC₂
    rcases hC₁ with ⟨U₁, hU₁, ⟨U₁o, a₁⟩, hs₁, rfl⟩
    rcases hC₂ with ⟨U₂, hU₂, ⟨U₂o, a₂⟩, hs₂, rfl⟩
    have h₁ : U₁o = ⟨U₁, hU₁.1⟩ := Opens.ext hs₁
    have h₂ : U₂o = ⟨U₂, hU₂.1⟩ := Opens.ext hs₂
    subst h₁; subst h₂
    have hx₁ : x ∈ (⟨U₁, hU₁.1⟩ : Opens X) := hU₁.2
    have hx₂ : x ∈ (⟨U₂, hU₂.1⟩ : Opens X) := hU₂.2
    change explicitStalkToMathlibStalk F x
        (stalkClass IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x
          (⟨U₁, hU₁.1⟩ : Opens X).1 ⟨⟨U₁, hU₁.1⟩, a₁⟩) =
      explicitStalkToMathlibStalk F x
        (stalkClass IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x
          (⟨U₂, hU₂.1⟩ : Opens X).1 ⟨⟨U₂, hU₂.1⟩, a₂⟩) at heq
    rw [explicitStalkToMathlibStalk_class F x hx₁ a₁,
      explicitStalkToMathlibStalk_class F x hx₂ a₂] at heq
    obtain ⟨Wo, hxW, i₁, i₂, hmap⟩ := F.presheaf.germ_eq x hx₁ hx₂ a₁ a₂ heq
    have hWN : Wo.1 ∈ openNhds IsOpen x := ⟨Wo.2, hxW⟩
    have hsub : Wo.1 ⊆ U₁ ∩ U₂ := fun y hy ↦ ⟨i₁.le hy, i₂.le hy⟩
    refine (stalkClass_eq_iff hℱ hU₁ hs₁ hU₂ hs₂).mpr ⟨Wo.1, hWN, hsub, ?_⟩
    change mathlibSheafRes F (⟨U₁, hU₁.1⟩ : Opens X).1 Wo.1 ⟨⟨U₁, hU₁.1⟩, a₁⟩ =
      mathlibSheafRes F (⟨U₂, hU₂.1⟩ : Opens X).1 Wo.1 ⟨⟨U₂, hU₂.1⟩, a₂⟩
    rw [mathlibSheaf_res_eq F i₁.le a₁, mathlibSheaf_res_eq F i₂.le a₂]
    have hi₁ : CategoryTheory.homOfLE i₁.le = i₁ := Subsingleton.elim _ _
    have hi₂ : CategoryTheory.homOfLE i₂.le = i₂ := Subsingleton.elim _ _
    rw [hi₁, hi₂, hmap]
  · obtain ⟨Uo, hxU, a, rfl⟩ := F.presheaf.exists_germ_eq g
    refine ⟨stalkClass IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x Uo.1 ⟨Uo, a⟩,
      stalkClass_mem ⟨Uo.2, hxU⟩ (rfl : (⟨Uo, a⟩ : MathlibSheafSection F).1.1 = Uo.1),
      explicitStalkToMathlibStalk_class F x hxU a⟩

/-- Bundled `RingEquiv` between the explicit stalk
`↥(stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x)` and Mathlib's
`(F.presheaf.stalk x : Type u)`. -/
noncomputable def mathlibStalkRingEquiv {X : TopCat.{u}}
    (F : TopCat.Sheaf CommRingCat.{u} X) (x : X) :
    @RingEquiv ↥(stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x)
      (F.presheaf.stalk x : Type u)
      (stalk_isRing (mathlibSheaf_isPresheafOfRings F)
        ⟨isOpen_univ, Set.mem_univ x⟩).toRing.toMul _
      (stalk_isRing (mathlibSheaf_isPresheafOfRings F)
        ⟨isOpen_univ, Set.mem_univ x⟩).toRing.toAdd _ :=
  let hIso := explicitStalkToMathlibStalk_isRingIso F x
    (V := Set.univ) ⟨isOpen_univ, Set.mem_univ x⟩
  @RingEquiv.mk ↥(stalkCarrier IsOpen (mathlibSheafRes F) (mathlibSheafCarrier F) x)
    (F.presheaf.stalk x : Type u)
    (stalk_isRing (mathlibSheaf_isPresheafOfRings F)
      ⟨isOpen_univ, Set.mem_univ x⟩).toRing.toMul _
    (stalk_isRing (mathlibSheaf_isPresheafOfRings F)
      ⟨isOpen_univ, Set.mem_univ x⟩).toRing.toAdd _
    ((isRingIso_iff_bijOn.mp hIso).2.equiv.trans (Equiv.Set.univ (F.presheaf.stalk x : Type u)))
    (fun c₁ c₂ ↦ hIso.1.2.2.2.2.2.1 c₁.2 c₂.2)
    (fun c₁ c₂ ↦ hIso.1.2.2.2.1 c₁.2 c₂.2)

end StalkBridge

/-! ### 2. Mathlib `LocallyRingedSpace` and morphism/isomorphism bridges -/

section LocallyRingedSpaceBridge

private lemma preimageIn_univ_eq {α β : Type u} (g : α → β) (V : Set β) :
    preimageIn (Set.univ : Set α) g V = g ⁻¹' V := by
  ext x; simp [mem_preimageIn_iff]

/-- Every Mathlib `X : AlgebraicGeometry.LocallyRingedSpace.{u}` gives rise to an explicit-carrier
`IsLocallyRingedSpace` on `(Set.univ : Set X.toTopCat)` via `mathlibSheafCarrier X.sheaf`. -/
theorem mathlibLocallyRingedSpace_isLocallyRingedSpace
    (X : AlgebraicGeometry.LocallyRingedSpace.{u}) :
    IsLocallyRingedSpace (Set.univ : Set X.toTopCat) IsOpen
      (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf) (mathlibSheafBot X.sheaf)
      (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf) := by
  refine isLocallyRingedSpace_iff_forall_mem.mpr ⟨mathlibSheaf_isSheafOfRings X.sheaf,
    fun x _ ↦ ?_⟩
  have hIso := explicitStalkToMathlibStalk_isRingIso X.sheaf x
    (V := Set.univ) ⟨isOpen_univ, Set.mem_univ x⟩
  have hLocUniv :
      IsLocalCarrierRing
        (Set.univ : Set (X.sheaf.presheaf.stalk x : Type u)) (· + ·) (· * ·) 0 1 := by
    let Sx : Type u := (X.sheaf.presheaf.stalk x : Type u)
    refine isLocalCarrierRing_iff_isLocalRing.mpr ⟨isRing_univ Sx, ?_⟩
    have eUniv : @RingEquiv ↥(Set.univ : Set Sx) Sx
        (isRing_univ Sx).toRing.toMul _ (isRing_univ Sx).toRing.toAdd _ :=
      @RingEquiv.mk ↥(Set.univ : Set Sx) Sx
        (isRing_univ Sx).toRing.toMul _ (isRing_univ Sx).toRing.toAdd _
        (Equiv.Set.univ Sx) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have helper : ∀ {A B : Type u} [Ring A] [Ring B] (φ : A ≃+* B) [IsLocalRing B],
        IsLocalRing A := fun φ _ ↦ φ.symm.isLocalRing
    exact @helper ↥(Set.univ : Set Sx) Sx (isRing_univ Sx).toRing _ eUniv (X.isLocalRing x)
  exact isLocalCarrierRing_of_isRingIso hLocUniv hIso

/-- Explicit-carrier preimage open `preimageIn (Set.univ : Set X.toTopCat) f.toHom.base V` bundled
as an element of `Opens X.toTopCat`. -/
def lrsPreimageOpen {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) {V : Set Y.toTopCat} (hV : IsOpen V) : Opens X.toTopCat :=
  ⟨preimageIn (Set.univ : Set X.toTopCat) f.toHom.base V, by
    rw [preimageIn_univ_eq]; exact hV.preimage f.toHom.base.hom.continuous⟩

/-- Equality in `Opens X.toTopCat` between `lrsPreimageOpen f Vo.2` and
`(Opens.map f.toHom.base).obj Vo`. -/
theorem lrsPreimageOpen_eq_map {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) (Vo : Opens Y.toTopCat) :
    lrsPreimageOpen f Vo.2 = (Opens.map f.toHom.base).obj Vo := by
  ext x
  change x ∈ preimageIn (Set.univ : Set X.toTopCat) f.toHom.base Vo.1 ↔ f.toHom.base x ∈ Vo
  rw [preimageIn_univ_eq]
  rfl

/-- Component ring morphism in `CommRingCat.{u}` from `Y.sheaf.obj.obj (op Vo)` to
`X.sheaf.obj.obj (op (lrsPreimageOpen f Vo.2))` induced by `f : X ⟶ Y`. -/
noncomputable def lrsAppHom {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) (Vo : Opens Y.toTopCat) :
    Y.sheaf.obj.obj (op Vo) ⟶ X.sheaf.obj.obj (op (lrsPreimageOpen f Vo.2)) :=
  CategoryTheory.eqToHom (rfl : Y.sheaf.obj.obj (op Vo) = Y.presheaf.obj (op Vo)) ≫
    f.toHom.c.app (op Vo) ≫
    X.sheaf.obj.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map f Vo)).op

/-- Explicit-carrier sheaf morphism induced by a morphism `f : X ⟶ Y` of Mathlib locally ringed
spaces. -/
noncomputable def mathlibLRSSheafHom {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) (V : Set Y.toTopCat) (s : MathlibSheafSection Y.sheaf) :
    MathlibSheafSection X.sheaf :=
  @dite (MathlibSheafSection X.sheaf) (s.1.1 = V ∧ IsOpen V) (Classical.propDecidable _)
    (fun h ↦
      let Vo : Opens Y.toTopCat := ⟨V, h.2⟩
      let hEq : s.1 = Vo := Opens.ext h.1
      let aV : Y.sheaf.obj.obj (op Vo) :=
        Y.sheaf.obj.map (CategoryTheory.eqToHom hEq.symm).op s.2
      ⟨lrsPreimageOpen f h.2, lrsAppHom f Vo aV⟩)
    (fun _ ↦ mathlibSheafBot X.sheaf)

private lemma mathlibLRSSheafHom_eq {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) (Vo : Opens Y.toTopCat) (a : Y.sheaf.obj.obj (op Vo)) :
    mathlibLRSSheafHom f Vo.1 ⟨Vo, a⟩ =
      ⟨lrsPreimageOpen f Vo.2, lrsAppHom f Vo a⟩ := by
  have hcond : (⟨Vo, a⟩ : MathlibSheafSection Y.sheaf).1.1 = Vo.1 ∧ IsOpen Vo.1 :=
    ⟨rfl, Vo.2⟩
  dsimp only [mathlibLRSSheafHom]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  congr 1
  have hid : Y.sheaf.obj.map (CategoryTheory.eqToHom (rfl : Vo = Vo)).op a = a := by
    change Y.sheaf.obj.map (𝟙 (op Vo)) a = a; simp
  rw [hid]

/-- Every morphism `f : X ⟶ Y` of Mathlib locally ringed spaces induces an explicit-carrier
`IsRingedSpaceHom`. -/
theorem mathlibLRSHom_isRingedSpaceHom {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) :
    IsRingedSpaceHom
      (Set.univ : Set X.toTopCat) IsOpen (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf)
      (mathlibSheafBot X.sheaf) (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set Y.toTopCat) IsOpen (mathlibSheafCarrier Y.sheaf) (mathlibSheafRes Y.sheaf)
      (mathlibSheafBot Y.sheaf) (mathlibSheafAdd Y.sheaf) (mathlibSheafMul Y.sheaf)
      (mathlibSheafZero Y.sheaf) (mathlibSheafOne Y.sheaf)
      f.toHom.base (mathlibLRSSheafHom f) := by
  have hX := (mathlibLocallyRingedSpace_isLocallyRingedSpace X).isRingedSpace
  have hY := (mathlibLocallyRingedSpace_isLocallyRingedSpace Y).isRingedSpace
  have hf_cont : IsContinuousMap (Set.univ : Set X.toTopCat) IsOpen
      (Set.univ : Set Y.toTopCat) IsOpen f.toHom.base :=
    ⟨isTopSpace_univ X.toTopCat, isTopSpace_univ Y.toTopCat, fun _ _ ↦ Set.mem_univ _,
      fun V hV ↦ by rw [preimageIn_univ_eq]; exact hV.preimage f.toHom.base.hom.continuous⟩
  refine ⟨hX, hY, hf_cont, hY.isSheafOfRings, imSheaf_isSheaf hX.isSheafOfRings hf_cont,
    hY.isPresheafOfRings, imSheaf_isPresheafOfRings hX.isPresheafOfRings hf_cont,
    fun V hV ↦ ?_, fun V₁ V₂ s hV₁ hV₂ hsub hs ↦ ?_⟩
  · let Vo : Opens Y.toTopCat := ⟨V, hV⟩
    let Uo : Opens X.toTopCat := lrsPreimageOpen f hV
    rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def]
    refine ⟨mathlibSheaf_isRing Y.sheaf hV,
      mathlibSheaf_isRing X.sheaf Uo.2, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨V', a⟩ ha
      have hV' : V' = Vo := Opens.ext ha
      subst hV'
      change (mathlibLRSSheafHom f Vo.1 ⟨Vo, a⟩).1.1 = Uo.1
      rw [mathlibLRSSheafHom_eq f Vo a]
    · rintro ⟨V₁', a₁⟩ ⟨V₂', a₂⟩ ha₁ ha₂
      have h₁ : V₁' = Vo := Opens.ext ha₁
      have h₂ : V₂' = Vo := Opens.ext ha₂
      subst h₁; subst h₂
      change mathlibLRSSheafHom f Vo.1 (mathlibSheafAdd Y.sheaf Vo.1 ⟨Vo, a₁⟩ ⟨Vo, a₂⟩) =
        mathlibSheafAdd X.sheaf (lrsPreimageOpen f Vo.2).1 (mathlibLRSSheafHom f Vo.1 ⟨Vo, a₁⟩)
          (mathlibLRSSheafHom f Vo.1 ⟨Vo, a₂⟩)
      rw [mathlibSheaf_add_eq, mathlibLRSSheafHom_eq f Vo (a₁ + a₂),
        mathlibLRSSheafHom_eq f Vo a₁, mathlibLRSSheafHom_eq f Vo a₂,
        mathlibSheaf_add_eq, map_add]
    · change mathlibLRSSheafHom f Vo.1 (mathlibSheafZero Y.sheaf Vo.1) =
        mathlibSheafZero X.sheaf (lrsPreimageOpen f Vo.2).1
      rw [mathlibSheaf_zero_eq, mathlibLRSSheafHom_eq f Vo 0,
        mathlibSheaf_zero_eq, map_zero]
    · rintro ⟨V₁', a₁⟩ ⟨V₂', a₂⟩ ha₁ ha₂
      have h₁ : V₁' = Vo := Opens.ext ha₁
      have h₂ : V₂' = Vo := Opens.ext ha₂
      subst h₁; subst h₂
      change mathlibLRSSheafHom f Vo.1 (mathlibSheafMul Y.sheaf Vo.1 ⟨Vo, a₁⟩ ⟨Vo, a₂⟩) =
        mathlibSheafMul X.sheaf (lrsPreimageOpen f Vo.2).1 (mathlibLRSSheafHom f Vo.1 ⟨Vo, a₁⟩)
          (mathlibLRSSheafHom f Vo.1 ⟨Vo, a₂⟩)
      rw [mathlibSheaf_mul_eq, mathlibLRSSheafHom_eq f Vo (a₁ * a₂),
        mathlibLRSSheafHom_eq f Vo a₁, mathlibLRSSheafHom_eq f Vo a₂,
        mathlibSheaf_mul_eq, map_mul]
    · change mathlibLRSSheafHom f Vo.1 (mathlibSheafOne Y.sheaf Vo.1) =
        mathlibSheafOne X.sheaf (lrsPreimageOpen f Vo.2).1
      rw [mathlibSheaf_one_eq, mathlibLRSSheafHom_eq f Vo 1,
        mathlibSheaf_one_eq, map_one]
  · rcases s with ⟨V₁', a⟩
    let V₁o : Opens Y.toTopCat := ⟨V₁, hV₁⟩
    let V₂o : Opens Y.toTopCat := ⟨V₂, hV₂⟩
    have h₁ : V₁' = V₁o := Opens.ext hs
    subst h₁
    have hV₂₁ : V₂o ≤ V₁o := hsub
    let U₁o : Opens X.toTopCat := lrsPreimageOpen f hV₁
    let U₂o : Opens X.toTopCat := lrsPreimageOpen f hV₂
    have hU₂₁ : U₂o ≤ U₁o := preimageIn_mono hsub
    rw [imSheafMorphisms_def]
    change mathlibSheafRes X.sheaf U₁o.1 U₂o.1 (mathlibLRSSheafHom f V₁o.1 ⟨V₁o, a⟩) =
      mathlibLRSSheafHom f V₂o.1 (mathlibSheafRes Y.sheaf V₁o.1 V₂o.1 ⟨V₁o, a⟩)
    rw [mathlibSheaf_res_eq Y.sheaf hV₂₁ a,
      mathlibLRSSheafHom_eq f V₂o (Y.sheaf.obj.map (CategoryTheory.homOfLE hV₂₁).op a),
      mathlibLRSSheafHom_eq f V₁o a,
      mathlibSheaf_res_eq X.sheaf hU₂₁]
    congr 1
    have hm : lrsAppHom f V₁o ≫ X.sheaf.obj.map (CategoryTheory.homOfLE hU₂₁).op =
        Y.sheaf.obj.map (CategoryTheory.homOfLE hV₂₁).op ≫ lrsAppHom f V₂o := by
      dsimp only [lrsAppHom]
      rw [CategoryTheory.eqToHom_refl, Category.id_comp,
        CategoryTheory.eqToHom_refl, Category.id_comp]
      change (f.toHom.c.app (op V₁o) ≫
          X.presheaf.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map f V₁o)).op) ≫
          X.presheaf.map (CategoryTheory.homOfLE hU₂₁).op =
        Y.presheaf.map (CategoryTheory.homOfLE hV₂₁).op ≫
          f.toHom.c.app (op V₂o) ≫
          X.presheaf.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map f V₂o)).op
      rw [Category.assoc, ← Category.assoc (Y.presheaf.map _),
        f.toHom.c.naturality (CategoryTheory.homOfLE hV₂₁).op]
      change f.toHom.c.app (op V₁o) ≫
          X.presheaf.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map f V₁o)).op ≫
          X.presheaf.map (CategoryTheory.homOfLE hU₂₁).op =
        (f.toHom.c.app (op V₁o) ≫
          X.presheaf.map ((Opens.map f.toHom.base).map (CategoryTheory.homOfLE hV₂₁)).op) ≫
          X.presheaf.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map f V₂o)).op
      rw [Category.assoc, ← X.presheaf.map_comp, ← X.presheaf.map_comp]
      congr 2
    exact ConcreteCategory.congr_hom hm a

/-- Every morphism `f : X ⟶ Y` of Mathlib locally ringed spaces induces an explicit-carrier
`IsLocallyRingedSpaceHom`. -/
theorem mathlibLRSHom_isLocallyRingedSpaceHom {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (f : X ⟶ Y) :
    IsLocallyRingedSpaceHom
      (Set.univ : Set X.toTopCat) IsOpen (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf)
      (mathlibSheafBot X.sheaf) (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set Y.toTopCat) IsOpen (mathlibSheafCarrier Y.sheaf) (mathlibSheafRes Y.sheaf)
      (mathlibSheafBot Y.sheaf) (mathlibSheafAdd Y.sheaf) (mathlibSheafMul Y.sheaf)
      (mathlibSheafZero Y.sheaf) (mathlibSheafOne Y.sheaf)
      f.toHom.base (mathlibLRSSheafHom f) := by
  have hX := mathlibLocallyRingedSpace_isLocallyRingedSpace X
  have hY := mathlibLocallyRingedSpace_isLocallyRingedSpace Y
  have hrh := mathlibLRSHom_isRingedSpaceHom f
  refine isLocallyRingedSpaceHom_iff_carrier_nhds.mpr ⟨hX, hY, hrh, fun x hx ↦ ?_⟩
  have hYN : (Set.univ : Set Y.toTopCat) ∈ openNhds IsOpen (f.toHom.base x) :=
    ⟨isOpen_univ, Set.mem_univ _⟩
  have hXN : (Set.univ : Set X.toTopCat) ∈ openNhds IsOpen x := ⟨isOpen_univ, hx⟩
  have hStalkHom := inducedStalkMorphism_isRingHom hrh hx hYN hXN
  have hLocY := hY.stalk_isLocalCarrierRing (Set.mem_univ (f.toHom.base x)) isOpen_univ
  have hLocX := hX.stalk_isLocalCarrierRing hx isOpen_univ
  refine isLocalCarrierRingHom_iff_isLocalHom.mpr
    ⟨hStalkHom.1, hStalkHom.2.1, (isLocalCarrierRing_iff_isLocalRing.mp hLocY).2,
      (isLocalCarrierRing_iff_isLocalRing.mp hLocX).2, hStalkHom, ?_⟩
  let eY := mathlibStalkRingEquiv Y.sheaf (f.toHom.base x)
  let eX := mathlibStalkRingEquiv X.sheaf x
  let gBundled := hStalkHom.toRingHom
  have hcomm : ∀ c : ↥(stalkCarrier IsOpen (mathlibSheafRes Y.sheaf)
      (mathlibSheafCarrier Y.sheaf) (f.toHom.base x)),
      @DFunLike.coe _ _ (fun _ ↦ (X.sheaf.presheaf.stalk x : Type u))
        (@EquivLike.toFunLike _ _ _
          (@RingEquiv.instEquivLike _ _
            hStalkHom.2.1.toRing.toMul _
            hStalkHom.2.1.toRing.toAdd _))
        eX (gBundled c) =
      (f.stalkMap x).hom
        (@DFunLike.coe _ _ (fun _ ↦ (Y.sheaf.presheaf.stalk (f.toHom.base x) : Type u))
          (@EquivLike.toFunLike _ _ _
            (@RingEquiv.instEquivLike _ _
              hStalkHom.1.toRing.toMul _
              hStalkHom.1.toRing.toAdd _))
          eY c) := by
    rintro ⟨C, hC⟩
    rw [mem_stalkCarrier_iff] at hC
    rcases hC with ⟨V, hV, ⟨Vo', a⟩, hs, rfl⟩
    let Vo : Opens Y.toTopCat := ⟨V, hV.1⟩
    have hVo' : Vo' = Vo := Opens.ext hs
    subst hVo'
    have hfxV : f.toHom.base x ∈ Vo := hV.2
    let Uo : Opens X.toTopCat := lrsPreimageOpen f hV.1
    have hxUo : x ∈ Uo := ⟨hx, hV.2⟩
    have hUo : Uo = (Opens.map f.toHom.base).obj Vo := lrsPreimageOpen_eq_map f Vo
    have hLHS : @DFunLike.coe _ _ (fun _ ↦ (X.sheaf.presheaf.stalk x : Type u))
        (@EquivLike.toFunLike _ _ _
          (@RingEquiv.instEquivLike _ _
            hStalkHom.2.1.toRing.toMul _
            hStalkHom.2.1.toRing.toAdd _))
        eX (gBundled ⟨stalkClass IsOpen (mathlibSheafRes Y.sheaf) (mathlibSheafCarrier Y.sheaf)
          (f.toHom.base x) V ⟨Vo, a⟩, hC⟩) =
        X.presheaf.germ Uo x hxUo (lrsAppHom f Vo a) := by
      change explicitStalkToMathlibStalk X.sheaf x
          (inducedStalkMorphism (Set.univ : Set X.toTopCat) IsOpen (mathlibSheafCarrier X.sheaf)
            (mathlibSheafRes X.sheaf) IsOpen (mathlibSheafCarrier Y.sheaf)
            (mathlibSheafRes Y.sheaf) f.toHom.base (mathlibLRSSheafHom f) x
            (stalkClass IsOpen (mathlibSheafRes Y.sheaf) (mathlibSheafCarrier Y.sheaf)
              (f.toHom.base x) Vo.1 ⟨Vo, a⟩)) =
        X.sheaf.presheaf.germ Uo x hxUo (lrsAppHom f Vo a)
      rw [inducedStalkMorphism_class hrh hx hV hs, mathlibLRSSheafHom_eq f Vo a]
      exact explicitStalkToMathlibStalk_class X.sheaf x hxUo (lrsAppHom f Vo a)
    have hRHS : (f.stalkMap x).hom
        (@DFunLike.coe _ _ (fun _ ↦ (Y.sheaf.presheaf.stalk (f.toHom.base x) : Type u))
          (@EquivLike.toFunLike _ _ _
            (@RingEquiv.instEquivLike _ _
              hStalkHom.1.toRing.toMul _
              hStalkHom.1.toRing.toAdd _))
          eY ⟨stalkClass IsOpen (mathlibSheafRes Y.sheaf) (mathlibSheafCarrier Y.sheaf)
            (f.toHom.base x) V ⟨Vo, a⟩, hC⟩) =
        (f.stalkMap x).hom (Y.presheaf.germ Vo (f.toHom.base x) hfxV a) :=
      congrArg (f.stalkMap x).hom
        (explicitStalkToMathlibStalk_class Y.sheaf (f.toHom.base x) hfxV a)
    rw [hLHS, hRHS]
    have hst := PresheafedSpace.stalkMap_germ_apply f.toHom Vo x hfxV a
    have hlrs : lrsAppHom f Vo a =
        X.presheaf.map (CategoryTheory.eqToHom hUo).op (f.toHom.c.app (op Vo) a) := rfl
    rw [hlrs]
    have hres := X.presheaf.germ_res_apply (CategoryTheory.eqToHom hUo) x hxUo
      (f.toHom.c.app (op Vo) a)
    exact hres.trans hst.symm
  have helperLocal : ∀ {A B A' B' : Type u} [Ring A] [Ring B] [Ring A'] [Ring B']
      (φ : A →+* B) (eA : A ≃+* A') (eB : B ≃+* B') (ψ : A' →+* B') [IsLocalHom ψ]
      (h : ∀ a : A, eB (φ a) = ψ (eA a)), IsLocalHom φ := by
    intro A B A' B' _ _ _ _ φ eA eB ψ _ h
    refine ⟨fun a ha ↦ ?_⟩
    have huB : IsUnit (eB (φ a)) := ha.map eB.toRingHom
    rw [h a] at huB
    have huA : IsUnit (eA a) := isUnit_of_map_unit ψ (eA a) huB
    simpa using huA.map eA.symm.toRingHom
  exact @helperLocal
    ↥(stalkCarrier IsOpen (mathlibSheafRes Y.sheaf) (mathlibSheafCarrier Y.sheaf) (f.toHom.base x))
    ↥(stalkCarrier IsOpen (mathlibSheafRes X.sheaf) (mathlibSheafCarrier X.sheaf) x)
    (Y.sheaf.presheaf.stalk (f.toHom.base x) : Type u)
    (X.sheaf.presheaf.stalk x : Type u)
    hStalkHom.1.toRing hStalkHom.2.1.toRing _ _
    gBundled eY eX (f.stalkMap x).hom (f.prop x) hcomm

private lemma lrsIso_comp_sheafHom_id {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (e : X ≅ Y) {U : Set X.toTopCat} (hU : IsOpen U)
    {s : MathlibSheafSection X.sheaf} (hs : s ∈ mathlibSheafCarrier X.sheaf U) :
    compRingedSheafHom (Set.univ : Set Y.toTopCat) e.inv.toHom.base
      (mathlibLRSSheafHom e.hom) (mathlibLRSSheafHom e.inv) U s = s := by
  have hbase_left : ∀ x : X.toTopCat, e.inv.toHom.base (e.hom.toHom.base x) = x := fun x ↦ by
    have h := congrArg LocallyRingedSpace.Hom.toHom e.hom_inv_id
    have hb := congrArg PresheafedSpace.Hom.base h
    exact ConcreteCategory.congr_hom hb x
  rcases s with ⟨U', a⟩
  let Uo : Opens X.toTopCat := ⟨U, hU⟩
  have hU' : U' = Uo := Opens.ext hs
  subst hU'
  let Vo : Opens Y.toTopCat := lrsPreimageOpen e.inv hU
  let Wo : Opens X.toTopCat := lrsPreimageOpen e.hom Vo.2
  have hWo : Wo = Uo := by
    ext x
    change x ∈ preimageIn (Set.univ : Set X.toTopCat) e.hom.toHom.base Vo.1 ↔ x ∈ U
    simp [Vo, lrsPreimageOpen, mem_preimageIn_iff, hbase_left x]
  have hVo_map : Vo = (Opens.map e.inv.toHom.base).obj Uo := lrsPreimageOpen_eq_map e.inv Uo
  rw [compRingedSheafHom_apply]
  change mathlibLRSSheafHom e.hom Vo.1 (mathlibLRSSheafHom e.inv Uo.1 ⟨Uo, a⟩) = ⟨Uo, a⟩
  rw [mathlibLRSSheafHom_eq e.inv Uo a, mathlibLRSSheafHom_eq e.hom Vo]
  refine sigma_opens_ext X.sheaf hWo ?_
  have heq_hom : e.hom.toHom ≫ e.inv.toHom = 𝟙 X.toPresheafedSpace :=
    congrArg LocallyRingedSpace.Hom.toHom e.hom_inv_id
  let a₀ : X.presheaf.obj (op Uo) := a
  have hnat : e.hom.toHom.c.app (op Vo)
      (Y.presheaf.map (CategoryTheory.eqToHom hVo_map).op (e.inv.toHom.c.app (op Uo) a₀)) =
      X.presheaf.map ((Opens.map e.hom.toHom.base).map (CategoryTheory.eqToHom hVo_map)).op
        (e.hom.toHom.c.app (op ((Opens.map e.inv.toHom.base).obj Uo))
          (e.inv.toHom.c.app (op Uo) a₀)) :=
    ConcreteCategory.congr_hom
      (e.hom.toHom.c.naturality (CategoryTheory.eqToHom hVo_map).op)
      (e.inv.toHom.c.app (op Uo) a₀)
  have hpf : op Uo =
      op ((Opens.map e.hom.toHom.base).obj ((Opens.map e.inv.toHom.base).obj Uo)) :=
    congrArg op (Opens.ext (Set.ext fun x ↦ by
      change x ∈ Uo ↔ e.inv.toHom.base (e.hom.toHom.base x) ∈ Uo
      rw [hbase_left x]))
  have hcongr₀ := ConcreteCategory.congr_hom (PresheafedSpace.congr_app heq_hom (op Uo)) a₀
  have hcongr : e.hom.toHom.c.app (op ((Opens.map e.inv.toHom.base).obj Uo))
      (e.inv.toHom.c.app (op Uo) a₀) =
      X.presheaf.map (CategoryTheory.eqToHom hpf) a₀ := by
    refine Eq.trans hcongr₀ ?_
    change X.presheaf.map (_ : op Uo ⟶
        op ((Opens.map e.hom.toHom.base).obj ((Opens.map e.inv.toHom.base).obj Uo))) a₀ =
      X.presheaf.map (CategoryTheory.eqToHom hpf) a₀
    congr 2
  change X.presheaf.map (CategoryTheory.eqToHom hWo.symm).op
    (X.presheaf.map (CategoryTheory.eqToHom (lrsPreimageOpen_eq_map e.hom Vo)).op
      (e.hom.toHom.c.app (op Vo)
        (Y.presheaf.map (CategoryTheory.eqToHom hVo_map).op
          (e.inv.toHom.c.app (op Uo) a₀)))) = a₀
  rw [hnat, hcongr, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply]
  trans X.presheaf.map (𝟙 (op Uo)) a₀
  · congr 2
  · simp

/-- Every categorical isomorphism `e : X ≅ Y` of Mathlib locally ringed spaces induces an
explicit-carrier `IsLocallyRingedSpaceIso`. -/
theorem mathlibLRSIso_isLocallyRingedSpaceIso {X Y : AlgebraicGeometry.LocallyRingedSpace.{u}}
    (e : X ≅ Y) :
    IsLocallyRingedSpaceIso
      (Set.univ : Set X.toTopCat) IsOpen (mathlibSheafCarrier X.sheaf) (mathlibSheafRes X.sheaf)
      (mathlibSheafBot X.sheaf) (mathlibSheafAdd X.sheaf) (mathlibSheafMul X.sheaf)
      (mathlibSheafZero X.sheaf) (mathlibSheafOne X.sheaf)
      (Set.univ : Set Y.toTopCat) IsOpen (mathlibSheafCarrier Y.sheaf) (mathlibSheafRes Y.sheaf)
      (mathlibSheafBot Y.sheaf) (mathlibSheafAdd Y.sheaf) (mathlibSheafMul Y.sheaf)
      (mathlibSheafZero Y.sheaf) (mathlibSheafOne Y.sheaf)
      e.hom.toHom.base (mathlibLRSSheafHom e.hom) := by
  have hX := mathlibLocallyRingedSpace_isLocallyRingedSpace X
  have hY := mathlibLocallyRingedSpace_isLocallyRingedSpace Y
  have hhom := mathlibLRSHom_isRingedSpaceHom e.hom
  have hinv := mathlibLRSHom_isRingedSpaceHom e.inv
  have hbase_left : ∀ x : X.toTopCat, e.inv.toHom.base (e.hom.toHom.base x) = x := fun x ↦ by
    have h := congrArg LocallyRingedSpace.Hom.toHom e.hom_inv_id
    have hb := congrArg PresheafedSpace.Hom.base h
    exact ConcreteCategory.congr_hom hb x
  have hbase_right : ∀ y : Y.toTopCat, e.hom.toHom.base (e.inv.toHom.base y) = y := fun y ↦ by
    have h := congrArg LocallyRingedSpace.Hom.toHom e.inv_hom_id
    have hb := congrArg PresheafedSpace.Hom.base h
    exact ConcreteCategory.congr_hom hb y
  exact isLocallyRingedSpaceIso_of_isRingedSpaceIso hX hY
    (isRingedSpaceIso_iff_exists_inv.mpr ⟨hhom, e.inv.toHom.base, mathlibLRSSheafHom e.inv, hinv,
      fun x _ ↦ hbase_left x, fun y _ ↦ hbase_right y,
      fun _ hU _ hs ↦ lrsIso_comp_sheafHom_id e hU hs,
      fun _ hV _ ht ↦ lrsIso_comp_sheafHom_id e.symm hV ht⟩)

end LocallyRingedSpaceBridge

/-! ### 3. Induced open subspace vs. Mathlib `Scheme.Opens.toScheme` -/

section OpenSubschemeBridge

/-- For any open subscheme `U : X.Opens` containing a point `x₀ ∈ U`, the explicit induced locally
ringed space `(U.1, indIsOpen ..., indSheaf ...)` is isomorphic via `IsLocallyRingedSpaceIso` to
the explicit-carrier representation of `U.toScheme.toLocallyRingedSpace`. -/
theorem indSheaf_openSubscheme_isLocallyRingedSpaceIso
    {X : AlgebraicGeometry.Scheme.{u}} (U : X.Opens) {x₀ : X} (hx₀ : x₀ ∈ U) :
    let ULRS : AlgebraicGeometry.LocallyRingedSpace.{u} := U.toScheme.toLocallyRingedSpace
    let XLRS : AlgebraicGeometry.LocallyRingedSpace.{u} := X.toLocallyRingedSpace
    let f : XLRS.toTopCat → ULRS.toTopCat := fun x ↦
      @dite ULRS.toTopCat (x ∈ U.1) (Classical.propDecidable _)
        (fun hx ↦ (⟨x, hx⟩ : ↥U)) (fun _ ↦ (⟨x₀, hx₀⟩ : ↥U))
    ∃ φf : Set ULRS.toTopCat → MathlibSheafSection ULRS.sheaf →
        MathlibSheafSection XLRS.sheaf,
      IsLocallyRingedSpaceIso
        U.1 (indIsOpen (Set.univ : Set XLRS.toTopCat) IsOpen U.1)
        (indSheaf (mathlibSheafCarrier XLRS.sheaf) U.1)
        (indRingMorphisms (mathlibSheafRes XLRS.sheaf) U.1)
        (mathlibSheafBot XLRS.sheaf)
        (indAddStr (mathlibSheafAdd XLRS.sheaf) U.1)
        (indMulStr (mathlibSheafMul XLRS.sheaf) U.1)
        (indZeroStr (mathlibSheafZero XLRS.sheaf) U.1)
        (indOneStr (mathlibSheafOne XLRS.sheaf) U.1)
        (Set.univ : Set ULRS.toTopCat) IsOpen
        (mathlibSheafCarrier ULRS.sheaf) (mathlibSheafRes ULRS.sheaf)
        (mathlibSheafBot ULRS.sheaf)
        (mathlibSheafAdd ULRS.sheaf) (mathlibSheafMul ULRS.sheaf)
        (mathlibSheafZero ULRS.sheaf) (mathlibSheafOne ULRS.sheaf)
        f φf := by
  intro ULRS XLRS f
  have hX := mathlibLocallyRingedSpace_isLocallyRingedSpace XLRS
  have hind := indSheaf_isLocallyRingedSpace hX U.2
  have hUt := mathlibLocallyRingedSpace_isLocallyRingedSpace ULRS
  have hf_mem : ∀ {x : XLRS.toTopCat} (hx : x ∈ U.1), f x = (⟨x, hx⟩ : ↥U) := fun hx ↦
    dite_eq_left_of_eq_true (eq_true hx)
  let g : ULRS.toTopCat → XLRS.toTopCat := Subtype.val
  have hpre_f : ∀ (W : Set ULRS.toTopCat), preimageIn U.1 f W = g '' W := fun W ↦ by
    ext x; constructor
    · rintro ⟨hxU, hxW⟩
      rw [hf_mem hxU] at hxW
      exact ⟨(⟨x, hxU⟩ : ↥U), hxW, rfl⟩
    · rintro ⟨⟨x, hxU⟩, hxW, rfl⟩
      exact ⟨hxU, by rw [hf_mem hxU]; exact hxW⟩
  have hpre_g : ∀ (Z : Set XLRS.toTopCat),
      preimageIn (Set.univ : Set ULRS.toTopCat) g Z = g ⁻¹' Z :=
    preimageIn_univ_eq g
  have hf_cont : IsContinuousMap U.1 (indIsOpen (Set.univ : Set XLRS.toTopCat) IsOpen U.1)
      (Set.univ : Set ULRS.toTopCat) IsOpen f := by
    refine ⟨hind.isTopSpace, hUt.isTopSpace, fun _ _ ↦ Set.mem_univ _, fun W hW ↦ ?_⟩
    rw [hpre_f W]
    exact (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mpr
      ⟨by rintro _ ⟨y, _, rfl⟩; exact y.2, U.isOpenEmbedding.isOpenMap W hW⟩
  have hg_cont : IsContinuousMap (Set.univ : Set ULRS.toTopCat) IsOpen
      U.1 (indIsOpen (Set.univ : Set XLRS.toTopCat) IsOpen U.1) g := by
    refine ⟨hUt.isTopSpace, hind.isTopSpace, fun y _ ↦ y.2, fun Z hZ ↦ ?_⟩
    obtain ⟨_, hZo⟩ := (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mp hZ
    rw [hpre_g Z]
    exact hZo.preimage continuous_subtype_val
  let subOpenToX : ∀ {W : Set ULRS.toTopCat}, IsOpen W → Opens XLRS.toTopCat := fun {W} hW ↦
    ⟨U.1 ∩ preimageIn U.1 f W,
      U.2.inter (by rw [hpre_f W]; exact U.isOpenEmbedding.isOpenMap W hW)⟩
  have hsubOpenToX_eq : ∀ (Wo : Opens ULRS.toTopCat),
      subOpenToX Wo.2 = U.ι ''ᵁ Wo := by
    intro Wo
    ext z
    have hsub : preimageIn U.1 f Wo.1 ⊆ U.1 := fun _ hx ↦ hx.1
    change z ∈ U.1 ∩ preimageIn U.1 f Wo.1 ↔ z ∈ g '' Wo.1
    rw [Set.inter_eq_right.mpr hsub, hpre_f Wo.1]
  let castUX : ∀ (Wo : Opens ULRS.toTopCat),
      ULRS.sheaf.obj.obj (op Wo) ⟶ XLRS.sheaf.obj.obj (op (subOpenToX Wo.2)) := fun Wo ↦
    CategoryTheory.eqToHom
      (rfl : ULRS.sheaf.obj.obj (op Wo) = XLRS.sheaf.obj.obj (op (U.ι ''ᵁ Wo))) ≫
      XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hsubOpenToX_eq Wo)).op
  let φf : Set ULRS.toTopCat → MathlibSheafSection ULRS.sheaf → MathlibSheafSection XLRS.sheaf :=
    fun W s ↦
      @dite (MathlibSheafSection XLRS.sheaf) (s.1.1 = W ∧ IsOpen W)
        (Classical.propDecidable _)
        (fun h ↦
          let Wo : Opens ULRS.toTopCat := ⟨W, h.2⟩
          let hEq : s.1 = Wo := Opens.ext h.1
          let aW : ULRS.sheaf.obj.obj (op Wo) :=
            ULRS.sheaf.obj.map (CategoryTheory.eqToHom hEq.symm).op s.2
          ⟨subOpenToX h.2, castUX Wo aW⟩)
        (fun _ ↦ mathlibSheafBot XLRS.sheaf)
  let xOpenToSub : ∀ {Z : Set XLRS.toTopCat}, IsOpen Z → Opens ULRS.toTopCat := fun {Z} hZo ↦
    ⟨preimageIn (Set.univ : Set ULRS.toTopCat) g Z,
      by rw [hpre_g Z]; exact hZo.preimage continuous_subtype_val⟩
  have hxOpenToSub_eq : ∀ {Z : Set XLRS.toTopCat} (hZU : Z ⊆ U.1) (hZo : IsOpen Z),
      U.ι ''ᵁ xOpenToSub hZo = (⟨Z, hZo⟩ : Opens XLRS.toTopCat) := by
    intro Z hZU hZo
    ext z
    change z ∈ g '' preimageIn (Set.univ : Set ULRS.toTopCat) g Z ↔ z ∈ Z
    rw [hpre_g Z]
    exact ⟨by rintro ⟨⟨y, _⟩, hyZ, rfl⟩; exact hyZ, fun hz ↦ ⟨(⟨z, hZU hz⟩ : ↥U), hz, rfl⟩⟩
  let castXU : ∀ {Z : Set XLRS.toTopCat}, Z ⊆ U.1 → ∀ (hZo : IsOpen Z),
      XLRS.sheaf.obj.obj (op ⟨Z, hZo⟩) ⟶ ULRS.sheaf.obj.obj (op (xOpenToSub hZo)) :=
    fun hZU hZo ↦
      XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hxOpenToSub_eq hZU hZo)).op ≫
        CategoryTheory.eqToHom
          (rfl : XLRS.sheaf.obj.obj (op (U.ι ''ᵁ xOpenToSub hZo)) =
            ULRS.sheaf.obj.obj (op (xOpenToSub hZo)))
  let ψ : Set XLRS.toTopCat → MathlibSheafSection XLRS.sheaf → MathlibSheafSection ULRS.sheaf :=
    fun Z s ↦
      @dite (MathlibSheafSection ULRS.sheaf)
        (s.1.1 = U.1 ∩ Z ∧ Z ⊆ U.1 ∧ IsOpen Z)
        (Classical.propDecidable _)
        (fun h ↦
          let Zo : Opens XLRS.toTopCat := ⟨Z, h.2.2⟩
          let hEq : s.1 = Zo := Opens.ext (h.1.trans (Set.inter_eq_right.mpr h.2.1))
          let aZ : XLRS.sheaf.obj.obj (op Zo) :=
            XLRS.sheaf.obj.map (CategoryTheory.eqToHom hEq.symm).op s.2
          ⟨xOpenToSub h.2.2, castXU h.2.1 h.2.2 aZ⟩)
        (fun _ ↦ mathlibSheafBot ULRS.sheaf)
  have hφ_eq : ∀ (Wo : Opens ULRS.toTopCat) (a : ULRS.sheaf.obj.obj (op Wo)),
      φf Wo.1 ⟨Wo, a⟩ = ⟨subOpenToX Wo.2, castUX Wo a⟩ := by
    intro Wo a
    have hcond : (⟨Wo, a⟩ : MathlibSheafSection ULRS.sheaf).1.1 = Wo.1 ∧ IsOpen Wo.1 := ⟨rfl, Wo.2⟩
    dsimp only [φf]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    congr 1
    have hid : ULRS.sheaf.obj.map (CategoryTheory.eqToHom (rfl : Wo = Wo)).op a = a := by
      change ULRS.sheaf.obj.map (𝟙 (op Wo)) a = a; simp
    rw [hid]
  have hψ_eq : ∀ {Z : Set XLRS.toTopCat} (hZU : Z ⊆ U.1) (hZo : IsOpen Z)
      (a : XLRS.sheaf.obj.obj (op ⟨Z, hZo⟩)),
      ψ Z ⟨⟨Z, hZo⟩, a⟩ = ⟨xOpenToSub hZo, castXU hZU hZo a⟩ := by
    intro Z hZU hZo a
    have hcond : (⟨⟨Z, hZo⟩, a⟩ : MathlibSheafSection XLRS.sheaf).1.1 = U.1 ∩ Z ∧
        Z ⊆ U.1 ∧ IsOpen Z := ⟨(Set.inter_eq_right.mpr hZU).symm, hZU, hZo⟩
    dsimp only [ψ]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    congr 1
    have hid : XLRS.sheaf.obj.map
        (CategoryTheory.eqToHom (rfl : (⟨Z, hZo⟩ : Opens XLRS.toTopCat) = ⟨Z, hZo⟩)).op a = a := by
      change XLRS.sheaf.obj.map (𝟙 (op ⟨Z, hZo⟩)) a = a; simp
    rw [hid]
  have hf_rh : IsRingedSpaceHom
      U.1 (indIsOpen (Set.univ : Set XLRS.toTopCat) IsOpen U.1)
      (indSheaf (mathlibSheafCarrier XLRS.sheaf) U.1)
      (indRingMorphisms (mathlibSheafRes XLRS.sheaf) U.1) (mathlibSheafBot XLRS.sheaf)
      (indAddStr (mathlibSheafAdd XLRS.sheaf) U.1) (indMulStr (mathlibSheafMul XLRS.sheaf) U.1)
      (indZeroStr (mathlibSheafZero XLRS.sheaf) U.1) (indOneStr (mathlibSheafOne XLRS.sheaf) U.1)
      (Set.univ : Set ULRS.toTopCat) IsOpen
      (mathlibSheafCarrier ULRS.sheaf) (mathlibSheafRes ULRS.sheaf)
      (mathlibSheafBot ULRS.sheaf)
      (mathlibSheafAdd ULRS.sheaf) (mathlibSheafMul ULRS.sheaf)
      (mathlibSheafZero ULRS.sheaf) (mathlibSheafOne ULRS.sheaf)
      f φf := by
    refine ⟨hind.isRingedSpace, hUt.isRingedSpace, hf_cont, hUt.isSheafOfRings,
      imSheaf_isSheaf hind.isSheafOfRings hf_cont, hUt.isPresheafOfRings,
      imSheaf_isPresheafOfRings hind.isPresheafOfRings hf_cont,
      fun W hW ↦ ?_, fun W₁ W₂ s hW₁ hW₂ hsub hs ↦ ?_⟩
    · let Wo : Opens ULRS.toTopCat := ⟨W, hW⟩
      let Zo : Opens XLRS.toTopCat := subOpenToX hW
      rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def,
        indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def]
      refine ⟨mathlibSheaf_isRing ULRS.sheaf hW,
        mathlibSheaf_isRing XLRS.sheaf Zo.2, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨W', a⟩ ha
        have hW' : W' = Wo := Opens.ext ha
        subst hW'
        change (φf Wo.1 ⟨Wo, a⟩).1.1 = Zo.1
        rw [hφ_eq Wo a]
      · rintro ⟨W₁', a₁⟩ ⟨W₂', a₂⟩ ha₁ ha₂
        have h₁ : W₁' = Wo := Opens.ext ha₁
        have h₂ : W₂' = Wo := Opens.ext ha₂
        subst h₁; subst h₂
        change φf Wo.1 (mathlibSheafAdd ULRS.sheaf Wo.1 ⟨Wo, a₁⟩ ⟨Wo, a₂⟩) =
          mathlibSheafAdd XLRS.sheaf (subOpenToX Wo.2).1 (φf Wo.1 ⟨Wo, a₁⟩) (φf Wo.1 ⟨Wo, a₂⟩)
        rw [mathlibSheaf_add_eq, hφ_eq Wo (a₁ + a₂), hφ_eq Wo a₁, hφ_eq Wo a₂,
          mathlibSheaf_add_eq, map_add]
      · change φf Wo.1 (mathlibSheafZero ULRS.sheaf Wo.1) =
          mathlibSheafZero XLRS.sheaf (subOpenToX Wo.2).1
        rw [mathlibSheaf_zero_eq, hφ_eq Wo 0, mathlibSheaf_zero_eq, map_zero]
      · rintro ⟨W₁', a₁⟩ ⟨W₂', a₂⟩ ha₁ ha₂
        have h₁ : W₁' = Wo := Opens.ext ha₁
        have h₂ : W₂' = Wo := Opens.ext ha₂
        subst h₁; subst h₂
        change φf Wo.1 (mathlibSheafMul ULRS.sheaf Wo.1 ⟨Wo, a₁⟩ ⟨Wo, a₂⟩) =
          mathlibSheafMul XLRS.sheaf (subOpenToX Wo.2).1 (φf Wo.1 ⟨Wo, a₁⟩) (φf Wo.1 ⟨Wo, a₂⟩)
        rw [mathlibSheaf_mul_eq, hφ_eq Wo (a₁ * a₂), hφ_eq Wo a₁, hφ_eq Wo a₂,
          mathlibSheaf_mul_eq, map_mul]
      · change φf Wo.1 (mathlibSheafOne ULRS.sheaf Wo.1) =
          mathlibSheafOne XLRS.sheaf (subOpenToX Wo.2).1
        rw [mathlibSheaf_one_eq, hφ_eq Wo 1, mathlibSheaf_one_eq, map_one]
    · rcases s with ⟨W₁', a⟩
      let W₁o : Opens ULRS.toTopCat := ⟨W₁, hW₁⟩
      let W₂o : Opens ULRS.toTopCat := ⟨W₂, hW₂⟩
      have h₁ : W₁' = W₁o := Opens.ext hs
      subst h₁
      have hW₂₁ : W₂o ≤ W₁o := hsub
      let Z₁o : Opens XLRS.toTopCat := subOpenToX hW₁
      let Z₂o : Opens XLRS.toTopCat := subOpenToX hW₂
      have hZ₂₁ : Z₂o ≤ Z₁o := Set.inter_subset_inter_right U.1 (preimageIn_mono hsub)
      rw [imSheafMorphisms_def, indRingMorphisms_def]
      change mathlibSheafRes XLRS.sheaf Z₁o.1 Z₂o.1 (φf W₁o.1 ⟨W₁o, a⟩) =
        φf W₂o.1 (mathlibSheafRes ULRS.sheaf W₁o.1 W₂o.1 ⟨W₁o, a⟩)
      rw [mathlibSheaf_res_eq ULRS.sheaf hW₂₁ a,
        hφ_eq W₂o (ULRS.sheaf.obj.map (CategoryTheory.homOfLE hW₂₁).op a),
        hφ_eq W₁o a, mathlibSheaf_res_eq XLRS.sheaf hZ₂₁]
      congr 1
      let a' : XLRS.sheaf.obj.obj (op (U.ι ''ᵁ W₁o)) := a
      let iW : (W₂o : U.toScheme.Opens) ⟶ (W₁o : U.toScheme.Opens) :=
        CategoryTheory.homOfLE hW₂₁
      change XLRS.sheaf.obj.map (CategoryTheory.homOfLE hZ₂₁).op
          (XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hsubOpenToX_eq W₁o)).op a') =
        XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hsubOpenToX_eq W₂o)).op
          (XLRS.sheaf.obj.map (U.ι.opensFunctor.map iW).op a')
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      congr 2
  have hg_rh : IsRingedSpaceHom
      (Set.univ : Set ULRS.toTopCat) IsOpen
      (mathlibSheafCarrier ULRS.sheaf) (mathlibSheafRes ULRS.sheaf)
      (mathlibSheafBot ULRS.sheaf)
      (mathlibSheafAdd ULRS.sheaf) (mathlibSheafMul ULRS.sheaf)
      (mathlibSheafZero ULRS.sheaf) (mathlibSheafOne ULRS.sheaf)
      U.1 (indIsOpen (Set.univ : Set XLRS.toTopCat) IsOpen U.1)
      (indSheaf (mathlibSheafCarrier XLRS.sheaf) U.1)
      (indRingMorphisms (mathlibSheafRes XLRS.sheaf) U.1) (mathlibSheafBot XLRS.sheaf)
      (indAddStr (mathlibSheafAdd XLRS.sheaf) U.1) (indMulStr (mathlibSheafMul XLRS.sheaf) U.1)
      (indZeroStr (mathlibSheafZero XLRS.sheaf) U.1) (indOneStr (mathlibSheafOne XLRS.sheaf) U.1)
      g ψ := by
    refine ⟨hUt.isRingedSpace, hind.isRingedSpace, hg_cont, hind.isSheafOfRings,
      imSheaf_isSheaf hUt.isSheafOfRings hg_cont, hind.isPresheafOfRings,
      imSheaf_isPresheafOfRings hUt.isPresheafOfRings hg_cont,
      fun Z hZ ↦ ?_, fun Z₁ Z₂ s hZ₁ hZ₂ hsub hs ↦ ?_⟩
    · obtain ⟨hZU, hZo⟩ := (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mp hZ
      have hUZ : U.1 ∩ Z = Z := Set.inter_eq_right.mpr hZU
      let Zo : Opens XLRS.toTopCat := ⟨Z, hZo⟩
      let Wo : Opens ULRS.toTopCat := xOpenToSub hZo
      rw [imSheaf_def, imAddStr_def, imMulStr_def, imZeroStr_def, imOneStr_def,
        indSheaf_def, indAddStr_def, indMulStr_def, indZeroStr_def, indOneStr_def, hUZ]
      refine ⟨mathlibSheaf_isRing XLRS.sheaf hZo,
        mathlibSheaf_isRing ULRS.sheaf Wo.2, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨Z', a⟩ ha
        have hZ' : Z' = Zo := Opens.ext ha
        subst hZ'
        change (ψ Zo.1 ⟨Zo, a⟩).1.1 = Wo.1
        rw [hψ_eq hZU hZo a]
      · rintro ⟨Z₁', a₁⟩ ⟨Z₂', a₂⟩ ha₁ ha₂
        have h₁ : Z₁' = Zo := Opens.ext ha₁
        have h₂ : Z₂' = Zo := Opens.ext ha₂
        subst h₁; subst h₂
        change ψ Zo.1 (mathlibSheafAdd XLRS.sheaf Zo.1 ⟨Zo, a₁⟩ ⟨Zo, a₂⟩) =
          mathlibSheafAdd ULRS.sheaf (xOpenToSub hZo).1 (ψ Zo.1 ⟨Zo, a₁⟩) (ψ Zo.1 ⟨Zo, a₂⟩)
        rw [mathlibSheaf_add_eq, hψ_eq hZU hZo (a₁ + a₂), hψ_eq hZU hZo a₁, hψ_eq hZU hZo a₂,
          mathlibSheaf_add_eq, map_add]
      · change ψ Zo.1 (mathlibSheafZero XLRS.sheaf Zo.1) =
          mathlibSheafZero ULRS.sheaf (xOpenToSub hZo).1
        rw [mathlibSheaf_zero_eq, hψ_eq hZU hZo 0, mathlibSheaf_zero_eq, map_zero]
      · rintro ⟨Z₁', a₁⟩ ⟨Z₂', a₂⟩ ha₁ ha₂
        have h₁ : Z₁' = Zo := Opens.ext ha₁
        have h₂ : Z₂' = Zo := Opens.ext ha₂
        subst h₁; subst h₂
        change ψ Zo.1 (mathlibSheafMul XLRS.sheaf Zo.1 ⟨Zo, a₁⟩ ⟨Zo, a₂⟩) =
          mathlibSheafMul ULRS.sheaf (xOpenToSub hZo).1 (ψ Zo.1 ⟨Zo, a₁⟩) (ψ Zo.1 ⟨Zo, a₂⟩)
        rw [mathlibSheaf_mul_eq, hψ_eq hZU hZo (a₁ * a₂), hψ_eq hZU hZo a₁, hψ_eq hZU hZo a₂,
          mathlibSheaf_mul_eq, map_mul]
      · change ψ Zo.1 (mathlibSheafOne XLRS.sheaf Zo.1) =
          mathlibSheafOne ULRS.sheaf (xOpenToSub hZo).1
        rw [mathlibSheaf_one_eq, hψ_eq hZU hZo 1, mathlibSheaf_one_eq, map_one]
    · obtain ⟨hZ₁U, hZ₁o⟩ := (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mp hZ₁
      obtain ⟨hZ₂U, hZ₂o⟩ := (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mp hZ₂
      rw [indSheaf_def, Set.inter_eq_right.mpr hZ₁U] at hs
      rcases s with ⟨Z₁', a⟩
      let Z₁o : Opens XLRS.toTopCat := ⟨Z₁, hZ₁o⟩
      let Z₂o : Opens XLRS.toTopCat := ⟨Z₂, hZ₂o⟩
      have h₁ : Z₁' = Z₁o := Opens.ext hs
      subst h₁
      let W₁o : Opens ULRS.toTopCat := xOpenToSub hZ₁o
      let W₂o : Opens ULRS.toTopCat := xOpenToSub hZ₂o
      have hW₂₁ : W₂o ≤ W₁o := preimageIn_mono hsub
      have hZ₂₁ : Z₂o ≤ Z₁o := hsub
      rw [imSheafMorphisms_def, indRingMorphisms_def, Set.inter_eq_right.mpr hZ₁U,
        Set.inter_eq_right.mpr hZ₂U]
      change mathlibSheafRes ULRS.sheaf W₁o.1 W₂o.1 (ψ Z₁o.1 ⟨Z₁o, a⟩) =
        ψ Z₂o.1 (mathlibSheafRes XLRS.sheaf Z₁o.1 Z₂o.1 ⟨Z₁o, a⟩)
      rw [mathlibSheaf_res_eq XLRS.sheaf hZ₂₁ a,
        hψ_eq hZ₂U hZ₂o (XLRS.sheaf.obj.map (CategoryTheory.homOfLE hZ₂₁).op a),
        hψ_eq hZ₁U hZ₁o a, mathlibSheaf_res_eq ULRS.sheaf hW₂₁]
      congr 1
      have hm : ULRS.sheaf.obj.map (CategoryTheory.homOfLE hW₂₁).op (castXU hZ₁U hZ₁o a) =
          castXU hZ₂U hZ₂o (XLRS.sheaf.obj.map (CategoryTheory.homOfLE hZ₂₁).op a) := by
        let iW : (W₂o : U.toScheme.Opens) ⟶ (W₁o : U.toScheme.Opens) :=
          CategoryTheory.homOfLE hW₂₁
        change XLRS.sheaf.obj.map (U.ι.opensFunctor.map iW).op
            (XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hxOpenToSub_eq hZ₁U hZ₁o)).op a) =
          XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hxOpenToSub_eq hZ₂U hZ₂o)).op
            (XLRS.sheaf.obj.map (CategoryTheory.homOfLE hZ₂₁).op a)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 2
      exact hm
  refine ⟨φf, isLocallyRingedSpaceIso_of_isRingedSpaceIso hind hUt
    (isRingedSpaceIso_iff_exists_inv.mpr ⟨hf_rh, g, ψ, hg_rh,
      fun x hxU ↦ by change (f x).1 = x; rw [hf_mem hxU],
      fun y _ ↦ by apply Subtype.ext; change (f y.1).1 = y.1; rw [hf_mem y.2],
      fun Z hZ s hs ↦ ?_, fun W hW t ht ↦ ?_⟩)⟩
  · obtain ⟨hZU, hZo⟩ := (indIsOpen_iff_of_isOpen (isTopSpace_univ XLRS.toTopCat) U.2).mp hZ
    rw [indSheaf_def, Set.inter_eq_right.mpr hZU] at hs
    rcases s with ⟨Z', a⟩
    let Zo : Opens XLRS.toTopCat := ⟨Z, hZo⟩
    have hZ' : Z' = Zo := Opens.ext hs
    subst hZ'
    rw [compRingedSheafHom_apply, hψ_eq hZU hZo a, hφ_eq (xOpenToSub hZo)]
    have hZeq : (subOpenToX (xOpenToSub hZo).2).1 = Z := by
      change U.1 ∩ preimageIn U.1 f (preimageIn (Set.univ : Set ULRS.toTopCat) g Z) = Z
      rw [hpre_g Z, hpre_f]
      ext z
      refine ⟨?_, fun hz ↦ ⟨hZU hz, (⟨z, hZU hz⟩ : ↥U), hz, rfl⟩⟩
      rintro ⟨_, y, hyZ, rfl⟩
      exact hyZ
    have hZopen : subOpenToX (xOpenToSub hZo).2 = Zo := Opens.ext hZeq
    refine sigma_opens_ext XLRS.sheaf hZopen ?_
    change XLRS.sheaf.obj.map (CategoryTheory.eqToHom hZopen.symm).op
      (XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hsubOpenToX_eq (xOpenToSub hZo))).op
        (XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hxOpenToSub_eq hZU hZo)).op a)) = a
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    trans XLRS.sheaf.obj.map (𝟙 (op Zo)) a
    · congr 2
    · simp
  · rcases t with ⟨W', b⟩
    let Wo : Opens ULRS.toTopCat := ⟨W, hW⟩
    have hW' : W' = Wo := Opens.ext ht
    subst hW'
    have hpre_sub : (subOpenToX Wo.2).1 ⊆ U.1 := Set.inter_subset_left
    have hpre_W_sub : preimageIn U.1 f W ⊆ U.1 := fun _ hx ↦ hx.1
    have hpre_eq : (subOpenToX Wo.2).1 = preimageIn U.1 f W :=
      Set.inter_eq_right.mpr hpre_W_sub
    rw [compRingedSheafHom_apply, hφ_eq Wo b, ← hpre_eq]
    change ψ (subOpenToX Wo.2).1
      ⟨⟨(subOpenToX Wo.2).1, (subOpenToX Wo.2).2⟩, castUX Wo b⟩ = ⟨Wo, b⟩
    rw [hψ_eq hpre_sub (subOpenToX Wo.2).2]
    have hWeq : (xOpenToSub (subOpenToX Wo.2).2).1 = Wo.1 := by
      change preimageIn (Set.univ : Set ULRS.toTopCat) g (U.1 ∩ preimageIn U.1 f Wo.1) = Wo.1
      rw [hpre_g, Set.inter_eq_right.mpr hpre_W_sub, hpre_f,
        Set.preimage_image_eq Wo.1 Subtype.val_injective]
    have hWopen : xOpenToSub (subOpenToX Wo.2).2 = Wo := Opens.ext hWeq
    refine sigma_opens_ext ULRS.sheaf hWopen ?_
    let b' : XLRS.sheaf.obj.obj (op (U.ι ''ᵁ Wo)) := b
    let iW : (Wo : U.toScheme.Opens) ⟶ (xOpenToSub (subOpenToX Wo.2).2 : U.toScheme.Opens) :=
      CategoryTheory.eqToHom hWopen.symm
    change XLRS.sheaf.obj.map (U.ι.opensFunctor.map iW).op
      (XLRS.sheaf.obj.map
        (CategoryTheory.eqToHom (hxOpenToSub_eq hpre_sub (subOpenToX Wo.2).2)).op
        (XLRS.sheaf.obj.map (CategoryTheory.eqToHom (hsubOpenToX_eq Wo)).op b')) = b'
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    trans XLRS.sheaf.obj.map (𝟙 (op (U.ι ''ᵁ Wo))) b'
    · congr 2
    · simp

end OpenSubschemeBridge

end Papers.arxiv_2104_09366
