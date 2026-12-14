/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Papers.bonilla_nadal_2021.LCCC
public import Papers.bonilla_nadal_2021.MLTT
public import Papers.bonilla_nadal_2021.SyntacticLCC

/-!
# Interpretations of Extensional Martin-Löf Type Theory in LCCCs

This module formalizes Chapter 5, §5.4 of Bonilla Nadal (2021) and Seely (1984) on
interpretations of a democratic extensional CwF `M` in any bundled locally Cartesian closed
category `C : LCCC`.

## Main definitions and results

* `Papers.bonilla_nadal_2021.Interp`: interpretation of `M : DemExtCwF B` in `C : LCCC`
  (Definitions 5.4.1–5.4.2).
* `Papers.bonilla_nadal_2021.InterpCat`, `Papers.bonilla_nadal_2021.MLHom`: category of
  interpretations (Definition 5.4.4; isomorphisms are natural isomorphisms) and theory morphisms
  (Definition 5.4.5).
* Soundness of interpretations in any LCCC `C` (Proposition 5.4.1):
  `Interp.sound_congr`, `Interp.term_section`, `Interp.unit_eta_sound`, `Interp.id_diag_iso`,
  `Interp.reflection_sound`, and `Interp.pi_lam_sound`.
* `Papers.bonilla_nadal_2021.canonicalInterp`: canonical interpretation of `M` in `cmLCCC M`
  (Definition 5.4.3).
* `Papers.bonilla_nadal_2021.prop542`: universal property of `canonicalInterp M`
  (Proposition 5.4.2).
* `Papers.bonilla_nadal_2021.prop543Equiv`, `Papers.bonilla_nadal_2021.prop543EquivNatural`,
  `Papers.bonilla_nadal_2021.prop543EquivNaturalInv`, `Papers.bonilla_nadal_2021.prop543ML`:
  categorical equivalence `InterpCat M C ≌ LCCFunCat (cmLCCC M) C`, natural in `C`
  (Proposition 5.4.3 and Remark 5.4.6).

## References

* P. Bonilla Nadal, *Dependent Typing through Closed Cartesian Categories*, Master's Thesis,
  Universidad Autónoma de Madrid, 2021, Chapter 5, §5.4.
* R. A. G. Seely, *Locally cartesian closed categories and type theory*,
  Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48.
-/

public section

universe w₁ w₂ v u v' u' v'' u'' w₁' w₂'

namespace Papers.bonilla_nadal_2021

open CategoryTheory CategoryTheory.Limits

/-! ### General transport lemmas for `IsDepProd` -/

section IsDepProdHelpers

/-- Two dependent products of the same object `A` along `f` are uniquely isomorphic in `Over X`
and their isomorphism commutes with the evaluation maps. -/
lemma isDepProd_unique_iso {C : Type u} [Category.{v} C] {Y X : C} (f : Y ⟶ X)
    [ChosenPullbacksAlong f] {A : Over Y} {P₁ P₂ : Over X}
    {ev₁ : (ChosenPullbacksAlong.pullback f).obj P₁ ⟶ A}
    {ev₂ : (ChosenPullbacksAlong.pullback f).obj P₂ ⟶ A}
    (h₁ : IsDepProd f A P₁ ev₁) (h₂ : IsDepProd f A P₂ ev₂) :
    ∃ e : P₁ ≅ P₂,
      (ChosenPullbacksAlong.pullback f).map e.hom ≫ ev₂ = ev₁ ∧
      (ChosenPullbacksAlong.pullback f).map e.inv ≫ ev₁ = ev₂ := by
  obtain ⟨g₁₂, hg₁₂, _⟩ := h₂ P₁ ev₁
  obtain ⟨g₂₁, hg₂₁, _⟩ := h₁ P₂ ev₂
  have h1 : g₁₂ ≫ g₂₁ = 𝟙 P₁ := (h₁ P₁ ev₁).unique
    (by rw [CategoryTheory.Functor.map_comp, Category.assoc, hg₂₁, hg₁₂])
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  have h2 : g₂₁ ≫ g₁₂ = 𝟙 P₂ := (h₂ P₂ ev₂).unique
    (by rw [CategoryTheory.Functor.map_comp, Category.assoc, hg₁₂, hg₂₁])
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  exact ⟨⟨g₁₂, g₂₁, h1, h2⟩, hg₁₂, hg₂₁⟩

/-- `IsDepProd` transfers along slice isomorphisms `eA : A₁ ≅ A₂` and `eP : P₁ ≅ P₂`. -/
lemma isDepProd_of_iso {C : Type u} [Category.{v} C] {Y X : C} (f : Y ⟶ X)
    [ChosenPullbacksAlong f] {A₁ A₂ : Over Y} {P₁ P₂ : Over X}
    {ev₁ : (ChosenPullbacksAlong.pullback f).obj P₁ ⟶ A₁}
    {ev₂ : (ChosenPullbacksAlong.pullback f).obj P₂ ⟶ A₂}
    (h : IsDepProd f A₁ P₁ ev₁) (eA : A₁ ≅ A₂) (eP : P₁ ≅ P₂)
    (hev : (ChosenPullbacksAlong.pullback f).map eP.hom ≫ ev₂ = ev₁ ≫ eA.hom) :
    IsDepProd f A₂ P₂ ev₂ := by
  intro Z u
  obtain ⟨g₀, hg₀, huniq₀⟩ := h Z (u ≫ eA.inv)
  refine ⟨g₀ ≫ eP.hom, ?_, ?_⟩
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hev, ← Category.assoc, hg₀,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro g hg
    have hev' : (ChosenPullbacksAlong.pullback f).map eP.inv ≫ ev₁ = ev₂ ≫ eA.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← hev, ← Category.assoc,
        ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hg' : g ≫ eP.inv = g₀ :=
      huniq₀ (g ≫ eP.inv) (by dsimp only; rw [CategoryTheory.Functor.map_comp, Category.assoc,
        hev', ← Category.assoc, hg])
    rw [← hg', Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Natural isomorphism `pullback f ⋙ Over.map e.hom ≅ pullback f'` for `e : Y ≅ Y'` with
`e.hom ≫ f' = f`. -/
@[expose] def pullbackDomIso {C : Type u} [Category.{v} C] {Y Y' X : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) :
    ChosenPullbacksAlong.pullback f ⋙ Over.map e.hom ≅ ChosenPullbacksAlong.pullback f' :=
  have he' : e.inv ≫ f = f' := by rw [← he, Iso.inv_hom_id_assoc]
  NatIso.ofComponents (fun Z ↦
    have hc₁ : ChosenPullbacksAlong.fst Z.hom f ≫ Z.hom =
        (ChosenPullbacksAlong.snd Z.hom f ≫ e.hom) ≫ f' := by
      rw [Category.assoc, he]; exact ChosenPullbacksAlong.condition
    have hc₂ : ChosenPullbacksAlong.fst Z.hom f' ≫ Z.hom =
        (ChosenPullbacksAlong.snd Z.hom f' ≫ e.inv) ≫ f := by
      rw [Category.assoc, he']; exact ChosenPullbacksAlong.condition
    Over.isoMk
      { hom := ChosenPullbacksAlong.lift (ChosenPullbacksAlong.fst Z.hom f)
          (ChosenPullbacksAlong.snd Z.hom f ≫ e.hom) hc₁
        inv := ChosenPullbacksAlong.lift (ChosenPullbacksAlong.fst Z.hom f')
          (ChosenPullbacksAlong.snd Z.hom f' ≫ e.inv) hc₂
        hom_inv_id := ChosenPullbacksAlong.hom_ext Z.hom f
          (by rw [Category.assoc, ChosenPullbacksAlong.lift_fst _ _ hc₂,
            ChosenPullbacksAlong.lift_fst _ _ hc₁, Category.id_comp])
          (by rw [Category.assoc, ChosenPullbacksAlong.lift_snd _ _ hc₂, ← Category.assoc,
            ChosenPullbacksAlong.lift_snd _ _ hc₁, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, Category.id_comp])
        inv_hom_id := ChosenPullbacksAlong.hom_ext Z.hom f'
          (by rw [Category.assoc, ChosenPullbacksAlong.lift_fst _ _ hc₁,
            ChosenPullbacksAlong.lift_fst _ _ hc₂, Category.id_comp])
          (by rw [Category.assoc, ChosenPullbacksAlong.lift_snd _ _ hc₁, ← Category.assoc,
            ChosenPullbacksAlong.lift_snd _ _ hc₂, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, Category.id_comp]) }
      (ChosenPullbacksAlong.lift_snd _ _ hc₁))
    (fun {Z₁ Z₂} g ↦ Over.OverMorphism.ext (ChosenPullbacksAlong.hom_ext Z₂.hom f'
      (by
        simp only [Functor.comp_obj, Functor.comp_map, Over.comp_left, Over.map_map_left,
          Over.isoMk_hom_left, Category.assoc]
        have hf₁ : ((ChosenPullbacksAlong.pullback f).map g).left ≫
            ChosenPullbacksAlong.fst Z₂.hom f = ChosenPullbacksAlong.fst Z₁.hom f ≫ g.left :=
          congrArg CommaMorphism.left ((ChosenPullbacksAlong.mapPullbackAdj f).counit.naturality g)
        have hf₂ : ((ChosenPullbacksAlong.pullback f').map g).left ≫
            ChosenPullbacksAlong.fst Z₂.hom f' = ChosenPullbacksAlong.fst Z₁.hom f' ≫ g.left :=
          congrArg CommaMorphism.left ((ChosenPullbacksAlong.mapPullbackAdj f').counit.naturality g)
        rw [ChosenPullbacksAlong.lift_fst _ _ _, hf₁, hf₂, ← Category.assoc,
          ChosenPullbacksAlong.lift_fst _ _ _])
      (by
        simp only [Functor.comp_obj, Functor.comp_map, Over.comp_left, Over.map_map_left,
          Over.isoMk_hom_left, Category.assoc]
        have hs₁ : ((ChosenPullbacksAlong.pullback f).map g).left ≫
            ChosenPullbacksAlong.snd Z₂.hom f = ChosenPullbacksAlong.snd Z₁.hom f :=
          Over.w ((ChosenPullbacksAlong.pullback f).map g)
        have hs₂ : ((ChosenPullbacksAlong.pullback f').map g).left ≫
            ChosenPullbacksAlong.snd Z₂.hom f' = ChosenPullbacksAlong.snd Z₁.hom f' :=
          Over.w ((ChosenPullbacksAlong.pullback f').map g)
        rw [ChosenPullbacksAlong.lift_snd _ _ _, ← Category.assoc, hs₁, hs₂,
          ChosenPullbacksAlong.lift_snd _ _ _])))

/-- First projection of `(pullbackDomIso f f' e he).inv.app Z`. -/
lemma pullbackDomIso_inv_left_fst {C : Type u} [Category.{v} C] {Y Y' X : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) (Z : Over X) :
    ((pullbackDomIso f f' e he).inv.app Z).left ≫ ChosenPullbacksAlong.fst Z.hom f =
      ChosenPullbacksAlong.fst Z.hom f' := by
  simp only [pullbackDomIso, NatIso.ofComponents_inv_app, Over.isoMk_inv_left]
  exact ChosenPullbacksAlong.lift_fst _ _ _

/-- Second projection of `(pullbackDomIso f f' e he).inv.app Z`. -/
lemma pullbackDomIso_inv_left_snd {C : Type u} [Category.{v} C] {Y Y' X : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) (Z : Over X) :
    ((pullbackDomIso f f' e he).inv.app Z).left ≫ ChosenPullbacksAlong.snd Z.hom f =
      ChosenPullbacksAlong.snd Z.hom f' ≫ e.inv := by
  simp only [pullbackDomIso, NatIso.ofComponents_inv_app, Over.isoMk_inv_left]
  exact ChosenPullbacksAlong.lift_snd _ _ _

/-- `IsDepProd` transfers along a domain isomorphism `e : Y ≅ Y'` with `e.hom ≫ f' = f`. -/
lemma isDepProd_of_dom_iso {C : Type u} [Category.{v} C] {Y Y' X : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong f']
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) {A : Over Y} {P : Over X}
    {ev : (ChosenPullbacksAlong.pullback f).obj P ⟶ A} (h : IsDepProd f A P ev) :
    IsDepProd f' ((Over.map e.hom).obj A) P
      ((pullbackDomIso f f' e he).inv.app P ≫ (Over.map e.hom).map ev) := by
  intro Z u
  let u' : (ChosenPullbacksAlong.pullback f).obj Z ⟶ A :=
    Over.homMk (((pullbackDomIso f f' e he).hom.app Z).left ≫ u.left) (by
      have hw := Over.w ((pullbackDomIso f f' e he).hom.app Z)
      dsimp only [Functor.comp_obj, Over.map_obj_hom] at hw
      have huw : u.left ≫ A.hom ≫ e.hom = ((ChosenPullbacksAlong.pullback f').obj Z).hom := Over.w u
      exact (cancel_mono e.hom).mp (by rw [Category.assoc, Category.assoc, huw, hw]))
  obtain ⟨g₀, hg₀, huniq₀⟩ := h Z u'
  have hu : (Over.map e.hom).map u' = (pullbackDomIso f f' e he).hom.app Z ≫ u :=
    Over.OverMorphism.ext rfl
  refine ⟨g₀, ?_, fun g hg ↦ huniq₀ g (Over.OverMorphism.ext ?_)⟩
  · dsimp only
    have hnat := (pullbackDomIso f f' e he).inv.naturality g₀
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, ← CategoryTheory.Functor.map_comp, hg₀, hu,
      Iso.inv_hom_id_app_assoc]
  · have hnat := (pullbackDomIso f f' e he).hom.naturality g
    dsimp only [Functor.comp_map] at hnat
    have hmap : (Over.map e.hom).map ((ChosenPullbacksAlong.pullback f).map g ≫ ev) =
        (Over.map e.hom).map u' := by
      rw [CategoryTheory.Functor.map_comp, hu, ← hg, ← Category.assoc, ← hnat, Category.assoc,
        Iso.hom_inv_id_app_assoc]
    simpa only [Over.map_map_left] using congrArg CommaMorphism.left hmap

/-- Compatibility of `postPullbackIso` with `pullbackDomIso` for a functor `F` that preserves
finite limits. -/
lemma postPullbackIso_pullbackDomIso {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] [ChosenPullbacks C] [ChosenPullbacks D]
    (F : C ⥤ D) [PreservesFiniteLimits F] {Y Y' X : C} (f : Y ⟶ X) (f' : Y' ⟶ X)
    (e : Y ≅ Y') (he : e.hom ≫ f' = f) (Z : Over X) :
    ((pullbackDomIso (F.map f) (F.map f') (F.mapIso e)
        (by dsimp only [Functor.mapIso_hom]; rw [← F.map_comp, he])).inv.app
        ((Over.post F).obj Z)).left ≫
      ((postPullbackIso F f).inv.app Z).left =
    ((postPullbackIso F f').inv.app Z).left ≫
      F.map ((pullbackDomIso f f' e he).inv.app Z).left := by
  have heF : (F.mapIso e).hom ≫ F.map f' = F.map f := by
    dsimp only [Functor.mapIso_hom]; rw [← F.map_comp, he]
  have hD1 := pullbackDomIso_inv_left_fst (F.map f) (F.map f') (F.mapIso e) heF
    ((Over.post F).obj Z)
  have hD2 := pullbackDomIso_inv_left_snd (F.map f) (F.map f') (F.mapIso e) heF
    ((Over.post F).obj Z)
  dsimp only [Over.post, Over.mk_hom] at hD1 hD2
  have hleft :
      (((pullbackDomIso (F.map f) (F.map f') (F.mapIso e) heF).inv.app
          ((Over.post F).obj Z)).left ≫ ((postPullbackIso F f).inv.app Z).left) ≫
        F.map (ChosenPullbacksAlong.fst Z.hom f) =
      (((postPullbackIso F f').inv.app Z).left ≫
          F.map ((pullbackDomIso f f' e he).inv.app Z).left) ≫
        F.map (ChosenPullbacksAlong.fst Z.hom f) := by
    dsimp only [postPullbackIso, NatIso.ofComponents_inv_app, Over.post]
    rw [Category.assoc, postPullbackObjIso_inv_left_fst, hD1, Category.assoc, ← F.map_comp,
      pullbackDomIso_inv_left_fst, postPullbackObjIso_inv_left_fst]
  have hL : IsLimit (PullbackCone.mk
      (F.map (ChosenPullbacksAlong.fst Z.hom f)) (F.map (ChosenPullbacksAlong.snd Z.hom f))
      (by rw [← F.map_comp, ← F.map_comp, ChosenPullbacksAlong.condition])) :=
    isLimitPullbackConeMapOfIsLimit F ChosenPullbacksAlong.condition
      (ChosenPullbacksAlong.isLimitPullbackCone Z.hom f)
  apply hL.hom_ext; rintro (_ | _ | _)
  · dsimp only [PullbackCone.mk]; rw [← Category.assoc, ← Category.assoc, hleft]
  · exact hleft
  · dsimp only [PullbackCone.mk, postPullbackIso, NatIso.ofComponents_inv_app, Over.post]
    rw [Category.assoc, postPullbackObjIso_inv_left_snd, hD2, Category.assoc, ← F.map_comp,
      pullbackDomIso_inv_left_snd, F.map_comp, ← Category.assoc, postPullbackObjIso_inv_left_snd]
    rfl

end IsDepProdHelpers

/-! ### Canonical syntactic squares in `ClosedObj M` -/

section SyntacticSquares

variable {Base : Type u} [Category.{v} Base] (M : DemExtCwF.{w₁, w₂, v, u} Base)

/-- The closed unit type `1` as an object of `ClosedObj M`. -/
abbrev unitObj : ClosedObj M := ⟨M.unitTy M.cwf.emptyCtx⟩

/-- `unitObj M` is terminal in `ClosedObj M` (Proposition 5.3.1). -/
@[expose] def unitObjIsTerminal : IsTerminal (unitObj M) :=
  (fiberUnitCone M M.cwf.emptyCtx).isLimit

/-- Section morphism `a ⟶ ⟨Σ a B⟩` in `ClosedObj M` for an open term `t : Tm (1.a) B`. -/
@[expose] def secMorph {a : ClosedObj M} (B : PMObj M a)
    (t : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) :
    a ⟶ (⟨M.sigmaTy a.ty B.ty⟩ : ClosedObj M) :=
  M.ofExtHom (M.cwf.secSub t ≫ (M.sigmaCtxIso a.ty B.ty).inv)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- `secMorph` is a section of `seelyPsiProj M a B`. -/
lemma secMorph_comp_proj {a : ClosedObj M} (B : PMObj M a)
    (t : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) :
    secMorph M B t ≫ seelyPsiProj M a B = 𝟙 a :=
  M.toExtHom_injective (by
    rw [fiberCat_comp_eq, fiberCat_id_eq, M.toExtHom_fiberComp, M.toExtHom_fiberId]
    dsimp only [secMorph]
    rw [M.toExtHom_ofExtHom, toExtHom_seelyPsiProj, Category.assoc, Iso.inv_hom_id_assoc]
    exact M.cwf.secSub_proj t)

/-- Top morphism `⟨Σ a (B[f])⟩ ⟶ ⟨Σ b B⟩` of the syntactic substitution display square. -/
@[expose] def substMap {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    (⟨M.sigmaTy a.ty (M.cwf.substTy B.ty (M.toExtHom f))⟩ : ClosedObj M) ⟶
      ⟨M.sigmaTy b.ty B.ty⟩ :=
  M.ofExtHom
    ((M.sigmaCtxIso a.ty (M.cwf.substTy B.ty (M.toExtHom f))).hom ≫
      M.cwf.liftSub (M.toExtHom f) B.ty ≫ (M.sigmaCtxIso b.ty B.ty).inv)
    (M.cwf.isTerminalEmptyCtx.hom_ext _ _)

/-- Commutativity of the syntactic substitution display square in `ClosedObj M`. -/
lemma substMap_comm {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    substMap M f B ≫ seelyPsiProj M b B =
      seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩ ≫ f :=
  M.toExtHom_injective (by
    dsimp only [fiberCat_comp_eq, substMap]
    rw [M.toExtHom_fiberComp, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
      toExtHom_seelyPsiProj, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      M.cwf.liftSub_proj, Category.assoc])

/-- The syntactic substitution display square is a pullback in `ClosedObj M`. -/
theorem substDisplay_isPullback {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b) :
    IsPullback (substMap M f B) (seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩)
      (seelyPsiProj M b B) f :=
  (IsPullback.of_isLimit (ChosenPullbacksAlong.isLimitPullbackCone (seelyPsiProj M b B) f)).of_iso'
    ((Over.forget a).mapIso (seelyPsiPullbackObjIso M f B)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      simp only [Over.forget_map, Functor.mapIso_hom, Iso.refl_hom, Category.comp_id]
      exact seelyPsiPullbackObjIso_hom_left_fst M f B)
    (by
      simp only [Over.forget_map, Functor.mapIso_hom, Iso.refl_hom, Category.comp_id]
      exact seelyPsiPullbackObjIso_hom_left_snd M f B)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])

/-- Total object `Σ x:a. Σ y:a. I(x, y)` of the identity type on `a : ClosedObj M`. -/
abbrev idTotObj (a : ClosedObj M) : ClosedObj M := pbObj M (𝟙 a) (𝟙 a)

/-- First projection `idTotObj M a ⟶ a` of the identity type total object. -/
abbrev idP1 (a : ClosedObj M) : idTotObj M a ⟶ a := pbFst M (𝟙 a) (𝟙 a)

/-- Second projection `idTotObj M a ⟶ a` of the identity type total object. -/
abbrev idP2 (a : ClosedObj M) : idTotObj M a ⟶ a := pbSnd M (𝟙 a) (𝟙 a)

/-- The identity type total object forms the kernel pair of `𝟙 a` in `ClosedObj M`. -/
theorem idTot_isPullback (a : ClosedObj M) :
    IsPullback (idP1 M a) (idP2 M a) (𝟙 a) (𝟙 a) :=
  IsPullback.of_isLimit (pbIsLimit M (𝟙 a) (𝟙 a))

/-- Equality of `π ≫ f` and `π ≫ g` over `Σ z:c. I(f z, g z)` by reflection in `M`. -/
lemma eq_of_idFamily_proj {c a : ClosedObj M} (f g : c ⟶ a) :
    seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ f =
      seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ g := by
  let I : M.cwf.Ty (M.cwf.extObj M.cwf.emptyCtx c.ty) := M.idTy (M.app f) (M.app g)
  let p := M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx c.ty) I
  have href : M.cwf.substTm (M.app f) p = M.cwf.substTm (M.app g) p :=
    M.reflect (M.cwf.castTm (M.idTy_subst (M.app f) (M.app g) p)
      (M.cwf.var (M.cwf.extObj M.cwf.emptyCtx c.ty) I))
  apply M.toExtHom_injective
  rw [fiberCat_comp_eq, fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_fiberComp,
    toExtHom_seelyPsiProj, Category.assoc, Category.assoc]
  congr 1
  exact ext_hom_emptyCtx M
    ((M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx a.ty) p (M.toExtHom f)).trans
      ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
        (var_toExtHom_heq M f) p).trans
        ((heq_of_eq href).trans
          ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
            (var_toExtHom_heq M g) p).symm.trans
            (M.substTm_comp_heq (M.cwf.var M.cwf.emptyCtx a.ty) p (M.toExtHom g)).symm))))

/-- Morphism `Σ z:c. I(f z, g z) ⟶ idTotObj M a` that classifies `f g : c ⟶ a`. -/
@[expose] def idClassify {c a : ClosedObj M} (f g : c ⟶ a) :
    (⟨M.sigmaTy c.ty (M.idTy (M.app f) (M.app g))⟩ : ClosedObj M) ⟶ idTotObj M a :=
  pbLift M (seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ f)
    (seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ g)
    (by rw [Category.comp_id, Category.comp_id]; exact eq_of_idFamily_proj M f g)

/-! ### Syntactic dependent product `Π_B D` and its universal property -/

/-- Family `D` transported to context `(1.a).B` via `(M.sigmaCtxIso a.ty B.ty).inv`. -/
abbrev synPiDomTy (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    M.cwf.Ty (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) :=
  M.cwf.substTy D.ty (M.sigmaCtxIso a.ty B.ty).inv

/-- Dependent product family `Π_B D` in `PMObj M a`. -/
abbrev synPiTy (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    PMObj M a :=
  ⟨M.piTy B.ty (synPiDomTy M a B D)⟩

/-- Dependent product slice object `Over.mk (seelyPsiProj M a (synPiTy M a B D)) : Over a`. -/
abbrev synPiObj (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    Over a :=
  Over.mk (seelyPsiProj M a (synPiTy M a B D))

/-- Pullback of `synPiTy M a B D` along `seelyPsiProj M a B` in `PMObj M ⟨Σ a B⟩`. -/
abbrev synPiPullbackTy (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    PMObj M ⟨M.sigmaTy a.ty B.ty⟩ :=
  ⟨M.cwf.substTy (synPiTy M a B D).ty (M.toExtHom (seelyPsiProj M a B))⟩

/-- Heterogeneous congruence for `M.eval` across equal domain types and heterogeneously equal
codomain, function, and argument. -/
lemma eval_heq_of_heq {Γ : Base} {A₁ A₂ : M.cwf.Ty Γ}
    {B₁ : M.cwf.Ty (M.cwf.extObj Γ A₁)} {B₂ : M.cwf.Ty (M.cwf.extObj Γ A₂)}
    (hA : A₁ = A₂) (hB : HEq B₁ B₂)
    {f₁ : M.cwf.Tm Γ (M.piTy A₁ B₁)} {f₂ : M.cwf.Tm Γ (M.piTy A₂ B₂)} (hf : HEq f₁ f₂)
    {a₁ : M.cwf.Tm Γ A₁} {a₂ : M.cwf.Tm Γ A₂} (ha : HEq a₁ a₂) :
    HEq (M.eval f₁ a₁) (M.eval f₂ a₂) := by
  subst hA; cases eq_of_heq hB; cases eq_of_heq hf; cases eq_of_heq ha; rfl

/-- Heterogeneous congruence for `M.cwf.substTy` across `eqToHom` on extended contexts. -/
lemma substTy_eqToHom_heq {Θ Δ : Base} {A₁ A₂ : M.cwf.Ty Θ} (hA : A₁ = A₂)
    (T : M.cwf.Ty Δ) {σ₁ : M.cwf.extObj Θ A₁ ⟶ Δ} {σ₂ : M.cwf.extObj Θ A₂ ⟶ Δ}
    (hσ : eqToHom (congrArg (M.cwf.extObj Θ) hA).symm ≫ σ₁ = σ₂) :
    HEq (M.cwf.substTy T σ₁) (M.cwf.substTy T σ₂) := by
  subst hA; simp only [eqToHom_refl, Category.id_comp] at hσ; subst hσ; rfl

/-- `secSub (var Γ A) ≫ liftSub (proj Γ A) A = 𝟙 (Γ.A)`. -/
lemma secSub_var_comp_liftSub_proj {Γ : Base} (A : M.cwf.Ty Γ) :
    M.cwf.secSub (M.cwf.var Γ A) ≫ M.cwf.liftSub (M.cwf.proj Γ A) A =
      𝟙 (M.cwf.extObj Γ A) := by
  rw [M.secSub_comp_liftSub]
  refine M.cwf.ext_hom (by rw [M.cwf.proj_cons, Category.id_comp]) ?_
  exact (M.var_cons_heq _ _).trans (M.substTm_id_heq (M.cwf.var Γ A)).symm

/-- Fiber morphism `(Π_B D)[π_B] ⟶ D` in `PMObj M ⟨Σ a B⟩` given by `M.eval`. -/
@[expose] def synPiEvalFib (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    synPiPullbackTy M a B D ⟶ D :=
  let Γ := M.cwf.extObj M.cwf.emptyCtx a.ty
  let Γ₁ := M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty)
  let σ := M.sigmaCtxIso a.ty B.ty
  let f := seelyPsiProj M a B
  let p := M.cwf.proj Γ₁ (synPiPullbackTy M a B D).ty
  have hφ : M.cwf.substTy (synPiPullbackTy M a B D).ty p =
      M.piTy (M.cwf.substTy B.ty (p ≫ M.toExtHom f))
        (M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub (p ≫ M.toExtHom f) B.ty)) := by
    rw [← M.cwf.substTy_comp, M.piTy_subst]
  have hb : M.cwf.substTy (M.cwf.substTy B.ty (M.cwf.proj Γ B.ty)) (p ≫ σ.hom) =
      M.cwf.substTy B.ty (p ≫ M.toExtHom f) := by
    rw [← M.cwf.substTy_comp, Category.assoc, ← toExtHom_seelyPsiProj]
  let b := M.cwf.castTm hb (M.cwf.substTm (M.cwf.var Γ B.ty) (p ≫ σ.hom))
  have hsec : M.cwf.secSub b ≫ M.cwf.liftSub (p ≫ M.toExtHom f) B.ty = p ≫ σ.hom := by
    rw [M.secSub_comp_liftSub]
    exact M.cwf.ext_hom (by rw [M.cwf.proj_cons, Category.assoc, toExtHom_seelyPsiProj])
      ((M.var_cons_heq _ b).trans (M.cwf.heq_castTm hb _).symm)
  M.lam (M.cwf.castTm (by
    rw [← M.cwf.substTy_comp, hsec, ← M.cwf.substTy_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])
    (M.eval (M.cwf.castTm hφ (M.cwf.var Γ₁ (synPiPullbackTy M a B D).ty)) b))

/-- Syntactic evaluation morphism `⟨Σ (Σ a B) ((Π_B D)[π_B])⟩ ⟶ ⟨Σ (Σ a B) D⟩` in
`ClosedObj M`. -/
@[expose] def synPiEval (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    (⟨M.sigmaTy (M.sigmaTy a.ty B.ty) (synPiPullbackTy M a B D).ty⟩ : ClosedObj M) ⟶
      ⟨M.sigmaTy (M.sigmaTy a.ty B.ty) D.ty⟩ :=
  ((seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).map (synPiEvalFib M a B D)).left

/-- `synPiEval` commutes with the display projections over `⟨Σ a B⟩`. -/
lemma synPiEval_comm (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    synPiEval M a B D ≫ seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ D =
      seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ (synPiPullbackTy M a B D) :=
  Over.w ((seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).map (synPiEvalFib M a B D))

/-- Slice evaluation morphism `(pullback π_B).obj (synPiObj a B D) ⟶ (seelyPsi _).obj D`. -/
@[expose] def synPiEvalOver (a : ClosedObj M) (B : PMObj M a)
    (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    (ChosenPullbacksAlong.pullback (seelyPsiProj M a B)).obj (synPiObj M a B D) ⟶
      (seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).obj D :=
  (seelyPsiPullbackObjIso M (seelyPsiProj M a B) (synPiTy M a B D)).inv ≫
    (seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).map (synPiEvalFib M a B D)

/-- Two composed `liftSub` maps with `eqToHom` equal one `liftSub` map for the composite
substitution. -/
lemma eqToHom_comp_liftSub_comp {Θ Δ Γ : Base} {A : M.cwf.Ty Γ} (δ : Θ ⟶ Δ) (γ : Δ ⟶ Γ)
    {A' : M.cwf.Ty Θ} (hA : M.cwf.substTy (M.cwf.substTy A γ) δ = A')
    {σ : Θ ⟶ Γ} (hσ : δ ≫ γ = σ) (hA' : A' = M.cwf.substTy A σ) :
    eqToHom (congrArg (M.cwf.extObj Θ) (hA.trans hA')).symm ≫
        M.cwf.liftSub δ (M.cwf.substTy A γ) ≫ M.cwf.liftSub γ A =
      M.cwf.liftSub σ A := by
  refine M.cwf.ext_hom ?_ ?_
  · rw [Category.assoc, Category.assoc, M.cwf.liftSub_proj, ← Category.assoc (M.cwf.liftSub δ _),
      M.cwf.liftSub_proj, ← Category.assoc, ← Category.assoc,
      M.eqToHom_extObj_proj (hA.trans hA').symm, Category.assoc, hσ, M.cwf.liftSub_proj]
  · exact (M.substTm_heq_of_eq (M.cwf.var Γ A) (Category.assoc _ _ _).symm).trans
      (((M.substTm_comp_heq (M.cwf.var Γ A) _ (M.cwf.liftSub γ A)).trans
        ((M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
          (M.liftSub_var_heq γ A) _).trans
          ((M.substTm_comp_heq (M.cwf.var Δ (M.cwf.substTy A γ)) _ _).trans
            ((M.heq_substTm_of_heq
              ((M.cwf.substTy_comp _ _ _).symm.trans
                ((congrArg (M.cwf.substTy (M.cwf.substTy A γ)) (M.cwf.liftSub_proj δ _)).trans
                  (M.cwf.substTy_comp _ _ _)))
              (M.liftSub_var_heq δ (M.cwf.substTy A γ)) _).trans
              (M.eqToHom_extObj_var (hA.trans hA').symm))))).trans
        (M.liftSub_var_heq σ A).symm)

/-- Substitution of `M.app (synPiEvalFib a B D)` along `τ` equals `M.eval` on the substituted
variables. -/
lemma substTm_app_synPiEvalFib_eval (a : ClosedObj M) (B : PMObj M a)
    (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) {Θ : Base}
    (τ : Θ ⟶ M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty))
      (synPiPullbackTy M a B D).ty)
    {A₂ : M.cwf.Ty Θ} {B₂ : M.cwf.Ty (M.cwf.extObj Θ A₂)}
    {f₂ : M.cwf.Tm Θ (M.piTy A₂ B₂)} {a₂ : M.cwf.Tm Θ A₂}
    (hA : M.cwf.substTy B.ty (τ ≫ M.cwf.proj _ _ ≫ M.toExtHom (seelyPsiProj M a B)) = A₂)
    (hB : HEq (M.cwf.substTy (synPiDomTy M a B D)
        (M.cwf.liftSub τ (M.cwf.substTy B.ty (M.cwf.proj _ _ ≫ M.toExtHom (seelyPsiProj M a B))) ≫
          M.cwf.liftSub (M.cwf.proj _ _ ≫ M.toExtHom (seelyPsiProj M a B)) B.ty)) B₂)
    (hf : HEq (M.cwf.substTm (M.cwf.var _ (synPiPullbackTy M a B D).ty) τ) f₂)
    (ha : HEq (M.cwf.substTm (M.cwf.var _ B.ty)
        (τ ≫ M.cwf.proj _ _ ≫ (M.sigmaCtxIso a.ty B.ty).hom)) a₂) :
    HEq (M.cwf.substTm (M.app (synPiEvalFib M a B D)) τ) (M.eval f₂ a₂) := by
  let Γ := M.cwf.extObj M.cwf.emptyCtx a.ty
  let Γ₁ := M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty)
  let σ := M.sigmaCtxIso a.ty B.ty; let f := seelyPsiProj M a B
  let p := M.cwf.proj Γ₁ (synPiPullbackTy M a B D).ty
  have hφ : M.cwf.substTy (synPiPullbackTy M a B D).ty p =
      M.piTy (M.cwf.substTy B.ty (p ≫ M.toExtHom f))
        (M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub (p ≫ M.toExtHom f) B.ty)) := by
    rw [← M.cwf.substTy_comp, M.piTy_subst]
  let φ := M.cwf.castTm hφ (M.cwf.var Γ₁ (synPiPullbackTy M a B D).ty)
  have hb : M.cwf.substTy (M.cwf.substTy B.ty (M.cwf.proj Γ B.ty)) (p ≫ σ.hom) =
      M.cwf.substTy B.ty (p ≫ M.toExtHom f) := by
    rw [← M.cwf.substTy_comp, Category.assoc, ← toExtHom_seelyPsiProj]
  let b := M.cwf.castTm hb (M.cwf.substTm (M.cwf.var Γ B.ty) (p ≫ σ.hom))
  have h0 : HEq (M.cwf.substTm (M.app (synPiEvalFib M a B D)) τ)
      (M.cwf.substTm (M.eval φ b) τ) := by
    dsimp only [synPiEvalFib]; rw [M.app_lam]
    exact M.heq_substTm_of_heq (by
      rw [← M.cwf.substTy_comp, M.secSub_comp_liftSub]
      have hsec : M.cwf.cons (p ≫ M.toExtHom f) b = p ≫ σ.hom :=
        M.cwf.ext_hom (by rw [M.cwf.proj_cons, Category.assoc, toExtHom_seelyPsiProj])
          ((M.var_cons_heq _ b).trans (M.cwf.heq_castTm hb _).symm)
      rw [hsec, ← M.cwf.substTy_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (M.cwf.heq_castTm _ (M.eval φ b)).symm τ
  exact h0.trans ((M.eval_subst_heq φ b τ).symm.trans (eval_heq_of_heq M
    (by rw [← M.cwf.substTy_comp]; exact hA)
    ((heq_of_eq (M.cwf.substTy_comp _ _ _).symm).trans hB)
    ((M.cwf.heq_castTm _ _).symm.trans
      ((M.heq_substTm_of_heq hφ.symm (M.cwf.heq_castTm hφ _).symm τ).trans hf))
    ((M.heq_substTm_of_heq hb.symm (M.cwf.heq_castTm hb _).symm τ).trans
      ((M.substTm_comp_heq (M.cwf.var Γ B.ty) τ (p ≫ σ.hom)).symm.trans ha))))

/-- Evaluation of `synPiEvalFib` on a substituted `Π`-term `t` yields `M.app t`. -/
lemma substTm_app_synPiEvalFib_heq (a : ClosedObj M) (B : PMObj M a)
    (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) {Θ : Base}
    (γ : Θ ⟶ M.cwf.extObj M.cwf.emptyCtx a.ty)
    (t : M.cwf.Tm Θ (M.cwf.substTy (synPiTy M a B D).ty γ)) :
    let Θ' := M.cwf.extObj Θ (M.cwf.substTy B.ty γ)
    let pΘ := M.cwf.proj Θ (M.cwf.substTy B.ty γ)
    let α : Θ' ⟶ M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty) :=
      M.cwf.liftSub γ B.ty ≫ (M.sigmaCtxIso a.ty B.ty).inv
    have hα : M.cwf.substTy (synPiPullbackTy M a B D).ty α =
        M.cwf.substTy (M.cwf.substTy (synPiTy M a B D).ty γ) pΘ := by
      rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, toExtHom_seelyPsiProj,
        Iso.inv_hom_id_assoc, M.cwf.liftSub_proj]
    let τ := M.cwf.cons α (M.cwf.castTm hα.symm (M.cwf.substTm t pΘ))
    HEq (M.cwf.substTm (M.app (synPiEvalFib M a B D)) τ)
      (M.app (M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ) t)) := by
  intro Θ' pΘ α hα τ
  let p := M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty))
    (synPiPullbackTy M a B D).ty
  have hτp : τ ≫ p = α := M.cwf.proj_cons _ _
  have hτf : τ ≫ p ≫ M.toExtHom (seelyPsiProj M a B) = pΘ ≫ γ := by
    rw [← Category.assoc, hτp]; dsimp only [α]
    rw [Category.assoc, toExtHom_seelyPsiProj, Iso.inv_hom_id_assoc, M.cwf.liftSub_proj]
  have hτσ : τ ≫ p ≫ (M.sigmaCtxIso a.ty B.ty).hom = M.cwf.liftSub γ B.ty := by
    rw [← Category.assoc, hτp]; dsimp only [α]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let t' := M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ) t
  let t'' := M.cwf.castTm (M.piTy_subst _ _ pΘ) (M.cwf.substTm t' pΘ)
  have h1 := eqToHom_comp_liftSub_comp M τ (p ≫ M.toExtHom (seelyPsiProj M a B))
    (A := B.ty) rfl hτf (by rw [← M.cwf.substTy_comp, hτf])
  have h2 := eqToHom_comp_liftSub_comp M pΘ γ (A := B.ty) rfl rfl (M.cwf.substTy_comp _ _ _).symm
  have hB : HEq (M.cwf.substTy (synPiDomTy M a B D)
        (M.cwf.liftSub τ (M.cwf.substTy B.ty (p ≫ M.toExtHom (seelyPsiProj M a B))) ≫
          M.cwf.liftSub (p ≫ M.toExtHom (seelyPsiProj M a B)) B.ty))
      (M.cwf.substTy (M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub γ B.ty))
        (M.cwf.liftSub pΘ (M.cwf.substTy B.ty γ))) :=
    (substTy_eqToHom_heq M (by rw [← M.cwf.substTy_comp, hτf]) _ h1).trans
      ((substTy_eqToHom_heq M (M.cwf.substTy_comp B.ty pΘ γ).symm _ h2).symm.trans
        (heq_of_eq (M.cwf.substTy_comp _ _ _)))
  have hEval : HEq (M.eval t'' (M.cwf.var Θ (M.cwf.substTy B.ty γ))) (M.app t') := by
    dsimp only [DemExtCwF.eval, DemExtCwF.app, t'']; rw [M.pi_app_subst]
    exact (M.substTm_comp_heq (M.app t') (M.cwf.secSub (M.cwf.var Θ (M.cwf.substTy B.ty γ)))
        (M.cwf.liftSub pΘ (M.cwf.substTy B.ty γ))).symm.trans
      ((M.substTm_heq_of_eq (M.app t') (secSub_var_comp_liftSub_proj M _)).trans
        (M.substTm_id_heq (M.app t')))
  exact (substTm_app_synPiEvalFib_eval M a B D τ (by rw [hτf, M.cwf.substTy_comp]) hB
    ((M.var_cons_heq α _).trans ((M.cwf.heq_castTm hα.symm _).symm.trans
      ((M.heq_substTm_of_heq (M.piTy_subst B.ty (synPiDomTy M a B D) γ)
        (M.cwf.heq_castTm _ t) pΘ).trans (M.cwf.heq_castTm _ _))))
    ((M.substTm_heq_of_eq (M.cwf.var _ B.ty) hτσ).trans (M.liftSub_var_heq γ B.ty))).trans hEval

/-- Context isomorphism `1.((pullback π_B).obj Z).left ≅ (1.Z.left).(B[toExtHom Z.hom])`. -/
@[expose] def pbPullbackCtxIso (a : ClosedObj M) (B : PMObj M a) (Z : Over a) :
    M.cwf.extObj M.cwf.emptyCtx
        (ChosenPullbacksAlong.pullbackObj Z.hom (seelyPsiProj M a B)).ty ≅
      M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx Z.left.ty)
        (M.cwf.substTy B.ty (M.toExtHom Z.hom)) :=
  let f := seelyPsiProj M a B
  let γ := M.toExtHom Z.hom
  let σ := M.sigmaCtxIso a.ty B.ty
  let B' : PMObj M Z.left := ⟨M.cwf.substTy B.ty γ⟩
  let γ₁ := M.toExtHom (ChosenPullbacksAlong.fst Z.hom f)
  let γ₂ := M.toExtHom (ChosenPullbacksAlong.snd Z.hom f) ≫ σ.hom
  have hγ : γ₂ ≫ M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty = γ₁ ≫ γ := by
    have hsq := congrArg M.toExtHom (ChosenPullbacksAlong.condition (f := Z.hom) (g := f))
    simpa [f, γ, γ₁, γ₂, toExtHom_seelyPsiProj, Category.assoc] using hsq.symm
  have hB : M.cwf.substTy (M.cwf.substTy B.ty (M.cwf.proj _ B.ty)) γ₂ =
      M.cwf.substTy B'.ty γ₁ := by
    rw [← M.cwf.substTy_comp, hγ, M.cwf.substTy_comp]
  let homMap := M.cwf.cons γ₁ (M.cwf.castTm hB (M.cwf.substTm (M.cwf.var _ B.ty) γ₂))
  have hcomm : seelyPsiProj M Z.left B' ≫ Z.hom = substMap M Z.hom B ≫ f :=
    (substMap_comm M Z.hom B).symm
  let invLift : (⟨M.sigmaTy Z.left.ty B'.ty⟩ : ClosedObj M) ⟶
      ChosenPullbacksAlong.pullbackObj Z.hom f :=
    ChosenPullbacksAlong.lift (seelyPsiProj M Z.left B') (substMap M Z.hom B) hcomm
  let invMap := (M.sigmaCtxIso Z.left.ty B'.ty).inv ≫ M.toExtHom invLift
  { hom := homMap
    inv := invMap
    hom_inv_id := by
      have h1 : homMap ≫ invMap = M.toExtHom (M.ofExtHom (homMap ≫
          (M.sigmaCtxIso Z.left.ty B'.ty).inv) (M.cwf.isTerminalEmptyCtx.hom_ext _ _) ≫ invLift) :=
        by rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, Category.assoc]
      rw [h1, ← M.toExtHom_fiberId, ← fiberCat_id_eq]; congr 1
      apply ChosenPullbacksAlong.hom_ext Z.hom f
      · rw [Category.assoc, ChosenPullbacksAlong.lift_fst _ _ hcomm, Category.id_comp]
        apply M.toExtHom_injective
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
          Category.assoc, Iso.inv_hom_id_assoc]
        exact M.cwf.proj_cons _ _
      · rw [Category.assoc, ChosenPullbacksAlong.lift_snd _ _ hcomm, Category.id_comp]
        apply M.toExtHom_injective
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, ← cancel_mono σ.hom]; dsimp only [substMap]
        rw [M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, Category.assoc, Category.assoc,
          Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact M.cwf.ext_hom
          (by rw [Category.assoc, M.cwf.liftSub_proj, ← Category.assoc, M.cwf.proj_cons, hγ])
          ((M.substTm_comp_heq (M.cwf.var _ B.ty) homMap (M.cwf.liftSub γ B.ty)).trans
            ((M.heq_substTm_of_heq
              (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
              (M.liftSub_var_heq γ B.ty) homMap).trans
              ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm hB _).symm)))
    inv_hom_id := by
      have h1 : invMap ≫ γ₁ = M.cwf.proj _ B'.ty := by
        dsimp only [invMap, γ₁]
        rw [Category.assoc, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq,
          ChosenPullbacksAlong.lift_fst _ _ hcomm, toExtHom_seelyPsiProj, Iso.inv_hom_id_assoc]
      have h2 : invMap ≫ γ₂ = M.cwf.liftSub γ B.ty := by
        dsimp only [invMap, γ₂]
        rw [Category.assoc, ← Category.assoc (M.toExtHom invLift), ← M.toExtHom_fiberComp,
          ← fiberCat_comp_eq, ChosenPullbacksAlong.lift_snd _ _ hcomm]; dsimp only [substMap]
        rw [M.toExtHom_ofExtHom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Iso.inv_hom_id_assoc]
      exact M.cwf.ext_hom (by rw [Category.assoc, M.cwf.proj_cons, h1, Category.id_comp])
        (((M.substTm_comp_heq (M.cwf.var _ B'.ty) invMap homMap).trans
          ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.cwf.proj_cons]; exact hB.symm)
            ((M.var_cons_heq γ₁ _).trans (M.cwf.heq_castTm hB _).symm) invMap).trans
            ((M.substTm_comp_heq (M.cwf.var _ B.ty) invMap γ₂).symm.trans
              ((M.substTm_heq_of_eq (M.cwf.var _ B.ty) h2).trans
                (M.liftSub_var_heq γ B.ty))))).trans
          (M.substTm_id_heq (M.cwf.var _ B'.ty)).symm) }

/-- First projection of `(pbPullbackCtxIso M a B Z).inv`. -/
lemma pbPullbackCtxIso_inv_fst (a : ClosedObj M) (B : PMObj M a) (Z : Over a) :
    (pbPullbackCtxIso M a B Z).inv ≫
      M.toExtHom (ChosenPullbacksAlong.fst Z.hom (seelyPsiProj M a B)) =
      M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx Z.left.ty)
        (M.cwf.substTy B.ty (M.toExtHom Z.hom)) := by
  dsimp only [pbPullbackCtxIso]
  rw [Category.assoc, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq,
    ChosenPullbacksAlong.lift_fst _ _ (substMap_comm M Z.hom B).symm, toExtHom_seelyPsiProj,
    Iso.inv_hom_id_assoc]

/-- Second projection of `(pbPullbackCtxIso M a B Z).inv`. -/
lemma pbPullbackCtxIso_inv_snd (a : ClosedObj M) (B : PMObj M a) (Z : Over a) :
    (pbPullbackCtxIso M a B Z).inv ≫
      M.toExtHom (ChosenPullbacksAlong.snd Z.hom (seelyPsiProj M a B)) =
      M.cwf.liftSub (M.toExtHom Z.hom) B.ty ≫ (M.sigmaCtxIso a.ty B.ty).inv := by
  dsimp only [pbPullbackCtxIso]
  rw [Category.assoc, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq,
    ChosenPullbacksAlong.lift_snd _ _ (substMap_comm M Z.hom B).symm]
  dsimp only [substMap]; rw [M.toExtHom_ofExtHom, Iso.inv_hom_id_assoc]

/-- Universal property of the syntactic dependent product `(synPiObj a B D, synPiEvalOver a B D)`
in `ClosedObj M`. -/
theorem synPi_isDepProd (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩) :
    IsDepProd (seelyPsiProj M a B)
      ((seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).obj D)
      (synPiObj M a B D)
      (synPiEvalOver M a B D) := by
  intro Z u
  let f := seelyPsiProj M a B; let P := synPiTy M a B D; let P' := synPiPullbackTy M a B D
  let γ := M.toExtHom Z.hom; let σ := M.sigmaCtxIso a.ty B.ty
  let σP := M.sigmaCtxIso a.ty P.ty; let σD := M.sigmaCtxIso (M.sigmaTy a.ty B.ty) D.ty
  let σP' := M.sigmaCtxIso (M.sigmaTy a.ty B.ty) P'.ty
  let Θ' := M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx Z.left.ty) (M.cwf.substTy B.ty γ)
  let pΘ := M.cwf.proj (M.cwf.extObj M.cwf.emptyCtx Z.left.ty) (M.cwf.substTy B.ty γ)
  let α : Θ' ⟶ M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty) := M.cwf.liftSub γ B.ty ≫ σ.inv
  let uL : ChosenPullbacksAlong.pullbackObj Z.hom f ⟶ ⟨M.sigmaTy (M.sigmaTy a.ty B.ty) D.ty⟩ :=
    u.left
  have huL_w : uL ≫ seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ D = ChosenPullbacksAlong.snd Z.hom f :=
    Over.w u
  have hu_proj : (pbPullbackCtxIso M a B Z).inv ≫ M.toExtHom uL ≫ σD.hom ≫ M.cwf.proj _ D.ty =
      α := by
    rw [← toExtHom_seelyPsiProj, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, huL_w]
    exact pbPullbackCtxIso_inv_snd M a B Z
  have hDty : M.cwf.substTy (M.cwf.substTy D.ty (M.cwf.proj _ D.ty))
      ((pbPullbackCtxIso M a B Z).inv ≫ M.toExtHom uL ≫ σD.hom) =
      M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub γ B.ty) := by
    rw [← M.cwf.substTy_comp, Category.assoc, Category.assoc, hu_proj, ← M.cwf.substTy_comp]
  let tu : M.cwf.Tm Θ' (M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub γ B.ty)) :=
    M.cwf.castTm hDty (M.cwf.substTm (M.cwf.var _ D.ty)
      ((pbPullbackCtxIso M a B Z).inv ≫ M.toExtHom uL ≫ σD.hom))
  let tg : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx Z.left.ty) (M.cwf.substTy P.ty γ) :=
    M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ).symm (M.lam tu)
  let g₀ : Z ⟶ synPiObj M a B D :=
    Over.homMk (M.ofExtHom (M.cwf.cons γ tg ≫ σP.inv) (M.cwf.isTerminalEmptyCtx.hom_ext _ _))
      (M.toExtHom_injective (by
        dsimp only [synPiObj, Over.mk_hom]
        rw [fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_ofExtHom, toExtHom_seelyPsiProj,
          Category.assoc, Iso.inv_hom_id_assoc, M.cwf.proj_cons]))
  have hchar : ∀ (g : Z ⟶ synPiObj M a B D),
      (ChosenPullbacksAlong.pullback f).map g ≫ synPiEvalOver M a B D = u ↔
      M.app (M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ)
        (M.cwf.castTm (by
          have hgw : g.left ≫ seelyPsiProj M a P = Z.hom := Over.w g
          rw [← M.cwf.substTy_comp, Category.assoc, ← toExtHom_seelyPsiProj,
            ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, hgw])
          (M.cwf.substTm (M.cwf.var _ P.ty) (M.toExtHom g.left ≫ σP.hom)))) = tu := by
    intro g
    have hgw : g.left ≫ seelyPsiProj M a P = Z.hom := Over.w g
    have hg_proj : (M.toExtHom g.left ≫ σP.hom) ≫ M.cwf.proj _ P.ty = γ := by
      rw [Category.assoc, ← toExtHom_seelyPsiProj, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, hgw]
    have hPty : M.cwf.substTy (M.cwf.substTy P.ty (M.cwf.proj _ P.ty))
        (M.toExtHom g.left ≫ σP.hom) = M.cwf.substTy P.ty γ := by
      rw [← M.cwf.substTy_comp, hg_proj]
    let t := M.cwf.castTm hPty (M.cwf.substTm (M.cwf.var _ P.ty) (M.toExtHom g.left ≫ σP.hom))
    have hα : M.cwf.substTy P'.ty α = M.cwf.substTy (M.cwf.substTy P.ty γ) pΘ := by
      rw [← M.cwf.substTy_comp, ← M.cwf.substTy_comp, Category.assoc, toExtHom_seelyPsiProj,
        Iso.inv_hom_id_assoc, M.cwf.liftSub_proj]
    let τ := M.cwf.cons α (M.cwf.castTm hα.symm (M.cwf.substTm t pΘ))
    let μ := (pbPullbackCtxIso M a B Z).inv ≫
      M.toExtHom (((ChosenPullbacksAlong.pullback f).map g).left ≫
        (seelyPsiPullbackObjIso M f P).inv.left) ≫ σP'.hom
    have hτ : μ = τ := by
      have hfst : ((ChosenPullbacksAlong.pullback f).map g).left ≫
          (seelyPsiPullbackObjIso M f P).inv.left ≫ substMap M f P =
          ChosenPullbacksAlong.fst Z.hom f ≫ g.left := by
        have h1 : (seelyPsiPullbackObjIso M f P).inv.left ≫ substMap M f P =
            ChosenPullbacksAlong.fst (seelyPsiProj M a P) f := by
          dsimp only [substMap]
          rw [← seelyPsiPullbackObjIso_hom_left_fst M f P, ← Category.assoc,
            Over.inv_left_hom_left, Category.id_comp]
        rw [h1]
        exact congrArg CommaMorphism.left
          ((ChosenPullbacksAlong.mapPullbackAdj f).counit.naturality g)
      have hsnd : ((ChosenPullbacksAlong.pullback f).map g).left ≫
          (seelyPsiPullbackObjIso M f P).inv.left ≫ seelyPsiProj M _ P' =
          ChosenPullbacksAlong.snd Z.hom f := by
        have h2 : (seelyPsiPullbackObjIso M f P).inv.left ≫ seelyPsiProj M _ P' =
            ChosenPullbacksAlong.snd (seelyPsiProj M a P) f :=
          Over.w (seelyPsiPullbackObjIso M f P).inv
        rw [h2]; exact Over.w ((ChosenPullbacksAlong.pullback f).map g)
      refine M.cwf.ext_hom ?_ ?_
      · dsimp only [μ]
        rw [Category.assoc, Category.assoc, ← toExtHom_seelyPsiProj, ← M.toExtHom_fiberComp,
          ← fiberCat_comp_eq, Category.assoc, hsnd, M.cwf.proj_cons]
        exact pbPullbackCtxIso_inv_snd M a B Z
      · have hlhs : μ ≫ M.cwf.liftSub (M.toExtHom f) P.ty = pΘ ≫ M.toExtHom g.left ≫ σP.hom := by
          have hsub : σP'.hom ≫ M.cwf.liftSub (M.toExtHom f) P.ty =
              M.toExtHom (substMap M f P) ≫ σP.hom := by
            dsimp only [substMap]
            rw [M.toExtHom_ofExtHom, Category.assoc, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]
          dsimp only [μ]
          rw [Category.assoc, Category.assoc, hsub, ← Category.assoc (M.toExtHom _),
            ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, Category.assoc, hfst,
            fiberCat_comp_eq, M.toExtHom_fiberComp, ← Category.assoc, ← Category.assoc,
            pbPullbackCtxIso_inv_fst M a B Z, Category.assoc]
        have h1 := (M.substTm_comp_heq (M.cwf.var _ P.ty) μ
            (M.cwf.liftSub (M.toExtHom f) P.ty)).symm.trans
          ((M.substTm_heq_of_eq (M.cwf.var _ P.ty) hlhs).trans
            (M.substTm_comp_heq (M.cwf.var _ P.ty) pΘ (M.toExtHom g.left ≫ σP.hom)))
        have h2 := M.heq_substTm_of_heq
          (by rw [← M.cwf.substTy_comp, M.cwf.liftSub_proj, M.cwf.substTy_comp])
          (M.liftSub_var_heq (M.toExtHom f) P.ty) μ
        exact h2.symm.trans (h1.trans
          ((M.heq_substTm_of_heq hPty (M.cwf.heq_castTm hPty _) pΘ).trans
            ((M.cwf.heq_castTm hα.symm _).trans (M.var_cons_heq α _).symm)))
    have hcomp_ctx : (pbPullbackCtxIso M a B Z).inv ≫
        M.toExtHom (((ChosenPullbacksAlong.pullback f).map g ≫ synPiEvalOver M a B D).left) ≫
          σD.hom =
        τ ≫ M.toExtHom (synPiEvalFib M a B D) := by
      rw [← hτ]
      dsimp only [μ, synPiEvalOver, seelyPsi, σD, σP', P', synPiPullbackTy, f, P, synPiTy]
      simp only [Over.comp_left, Over.homMk_left, fiberCat_comp_eq, M.toExtHom_fiberComp,
        M.toExtHom_ofExtHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    constructor
    · intro hgu
      apply eq_of_heq
      have hL := (substTm_app_synPiEvalFib_heq M a B D γ t).symm.trans
        ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
          (var_toExtHom_heq M (synPiEvalFib M a B D)).symm τ).trans
          ((M.substTm_comp_heq (M.cwf.var _ D.ty) τ (M.toExtHom (synPiEvalFib M a B D))).symm.trans
            (M.substTm_heq_of_eq (M.cwf.var _ D.ty) hcomp_ctx.symm)))
      exact hL.trans ((M.substTm_heq_of_eq (M.cwf.var _ D.ty)
        (by rw [hgu]; rfl)).trans (M.cwf.heq_castTm hDty _))
    · intro hEq
      have hctx : (pbPullbackCtxIso M a B Z).inv ≫
          M.toExtHom (((ChosenPullbacksAlong.pullback f).map g ≫ synPiEvalOver M a B D).left) ≫
            σD.hom =
          (pbPullbackCtxIso M a B Z).inv ≫ M.toExtHom uL ≫ σD.hom := by
        rw [hcomp_ctx]
        refine M.cwf.ext_hom
          (by rw [Category.assoc, M.toExtHom_proj, M.cwf.proj_cons, Category.assoc,
            Category.assoc, hu_proj]) ?_
        have hL := (M.substTm_comp_heq (M.cwf.var _ D.ty) τ
            (M.toExtHom (synPiEvalFib M a B D))).trans
          ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
            (var_toExtHom_heq M (synPiEvalFib M a B D)) τ).trans
            (substTm_app_synPiEvalFib_heq M a B D γ t))
        exact hL.trans ((heq_of_eq hEq).trans (M.cwf.heq_castTm hDty _).symm)
      exact Over.OverMorphism.ext (M.toExtHom_injective
        ((cancel_mono σD.hom).mp ((cancel_epi (pbPullbackCtxIso M a B Z).inv).mp hctx)))
  have hg0 : M.toExtHom g₀.left ≫ σP.hom = M.cwf.cons γ tg := by
    simp only [g₀, Over.homMk_left, M.toExtHom_ofExtHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  refine ⟨g₀, ?_, ?_⟩
  · refine (hchar g₀).mpr ?_
    have htm : M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ)
        (M.cwf.castTm (by
          have hgw : g₀.left ≫ seelyPsiProj M a P = Z.hom := Over.w g₀
          rw [← M.cwf.substTy_comp, Category.assoc, ← toExtHom_seelyPsiProj,
            ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, hgw])
          (M.cwf.substTm (M.cwf.var _ P.ty) (M.toExtHom g₀.left ≫ σP.hom))) = M.lam tu :=
      eq_of_heq ((M.cwf.heq_castTm _ _).symm.trans ((M.cwf.heq_castTm _ _).symm.trans
        ((M.substTm_heq_of_eq (M.cwf.var _ P.ty) hg0).trans
          ((M.var_cons_heq γ tg).trans (M.cwf.heq_castTm _ _).symm))))
    rw [htm, M.app_lam]
  · intro g hg
    have hEq := (hchar g).mp hg
    apply Over.OverMorphism.ext; apply M.toExtHom_injective; rw [← cancel_mono σP.hom, hg0]
    have hgw : g.left ≫ seelyPsiProj M a P = Z.hom := Over.w g
    have hg_proj : (M.toExtHom g.left ≫ σP.hom) ≫ M.cwf.proj _ P.ty = γ := by
      rw [Category.assoc, ← toExtHom_seelyPsiProj, ← M.toExtHom_fiberComp, ← fiberCat_comp_eq, hgw]
    refine M.cwf.ext_hom (by rw [hg_proj, M.cwf.proj_cons]) ?_
    have hlam : M.cwf.castTm (M.piTy_subst B.ty (synPiDomTy M a B D) γ)
        (M.cwf.castTm (by rw [← M.cwf.substTy_comp, hg_proj])
          (M.cwf.substTm (M.cwf.var _ P.ty) (M.toExtHom g.left ≫ σP.hom))) = M.lam tu := by
      rw [← M.lam_app (M.cwf.castTm _ _), hEq]
    exact (M.cwf.heq_castTm _ _).trans ((M.cwf.heq_castTm _ _).trans
      ((heq_of_eq hlam).trans ((M.cwf.heq_castTm _ (M.lam tu)).trans (M.var_cons_heq γ tg).symm)))

end SyntacticSquares

/-! ### Definitions 5.4.1–5.4.2 & 5.4.4–5.4.5: Interpretations and `InterpCat` -/

/-- Definitions 5.4.1–5.4.2: an interpretation of a democratic extensional CwF `M` in a locally
Cartesian closed category `C`. Dependent sum `Σ` projections (`seelyPsiProj`) compose directly via
`toFunctor.map_comp`, so this structure needs no extra `sigma` preservation field. -/
structure Interp {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (C : LCCC.{v', u'}) where
  /-- Underlying functor from closed types and function terms to objects and morphisms in `C`. -/
  toFunctor : ClosedObj M ⥤ C.Obj
  /-- The unit type `1` maps to a terminal object in `C`. -/
  unit_terminal : Nonempty (IsTerminal (toFunctor.obj (unitObj M)))
  /-- Substitution of a type family `B` along `f : a ⟶ b` maps to a pullback square in `C`. -/
  subst_pb : ∀ {a b : ClosedObj M} (f : a ⟶ b) (B : PMObj M b),
    IsPullback (toFunctor.map (substMap M f B))
      (toFunctor.map (seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩))
      (toFunctor.map (seelyPsiProj M b B)) (toFunctor.map f)
  /-- The identity type `Σ x:a. Σ y:a. I(x, y)` maps to the kernel pair of `𝟙 (toFunctor.obj a)`. -/
  id_diag : ∀ a : ClosedObj M,
    IsPullback (toFunctor.map (idP1 M a)) (toFunctor.map (idP2 M a))
      (𝟙 (toFunctor.obj a)) (𝟙 (toFunctor.obj a))
  /-- Dependent product `Π_B D` with syntactic evaluation maps to a dependent product in `C`. -/
  pi_dprod : ∀ (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩),
    IsDepProd (toFunctor.map (seelyPsiProj M a B))
      (Over.mk (toFunctor.map (seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ D)))
      (Over.mk (toFunctor.map (seelyPsiProj M a (synPiTy M a B D))))
      (Over.homMk ((subst_pb (seelyPsiProj M a B) (synPiTy M a B D)).lift
          (ChosenPullbacksAlong.fst (toFunctor.map (seelyPsiProj M a (synPiTy M a B D)))
            (toFunctor.map (seelyPsiProj M a B)))
          (ChosenPullbacksAlong.snd (toFunctor.map (seelyPsiProj M a (synPiTy M a B D)))
            (toFunctor.map (seelyPsiProj M a B)))
          ChosenPullbacksAlong.condition ≫ toFunctor.map (synPiEval M a B D))
        (by
          dsimp only [Over.mk_hom]; rw [Category.assoc, ← toFunctor.map_comp, synPiEval_comm]
          exact (subst_pb (seelyPsiProj M a B) (synPiTy M a B D)).lift_snd _ _ _))

/-- Category of interpretations of `M` in `C` (Definition 5.4.4). -/
abbrev InterpCat {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (C : LCCC.{v', u'}) := Interp M C

/-- Definition 5.4.5: an interpretation `M → M'` between two democratic extensional CwFs is an
interpretation of `M` in the syntactic LCCC `cmLCCC M'`. -/
abbrev MLHom {Base : Type u} [Category.{v} Base] {Base' : Type u'} [Category.{v'} Base']
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (M' : DemExtCwF.{w₁', w₂', v', u'} Base') :=
  Interp M (cmLCCC M')

namespace Interp

variable {Base : Type u} [Category.{v} Base] {M : DemExtCwF.{w₁, w₂, v, u} Base}
variable {C : LCCC.{v', u'}}

/-- Action of an interpretation `I` on closed types `a : ClosedObj M`. -/
abbrev obj (I : Interp M C) (a : ClosedObj M) : C.Obj := I.toFunctor.obj a

/-- Action of an interpretation `I` on function terms `f : a ⟶ b`. -/
abbrev arr (I : Interp M C) {a b : ClosedObj M} (f : a ⟶ b) : I.obj a ⟶ I.obj b := I.toFunctor.map f

/-- Extensionality for `Interp M C`: two interpretations with the same `toFunctor` are equal. -/
theorem ext {I J : Interp M C} (h : I.toFunctor = J.toFunctor) : I = J := by
  cases I; cases J; cases h; rfl

/-- Category structure on `Interp M C` with natural transformations as morphisms. -/
instance instCategory : Category.{max w₁ v'} (Interp M C) where
  Hom I J := I.toFunctor ⟶ J.toFunctor
  id I := 𝟙 I.toFunctor
  comp α β := α ≫ β

/-- Extensionality for morphisms in `InterpCat M C`. -/
@[ext] theorem hom_ext {I J : Interp M C} {α β : I ⟶ J}
    (h : ∀ a : ClosedObj M, α.app a = β.app a) : α = β := NatTrans.ext (funext h)

/-- Componentwise identity in `InterpCat M C`. -/
@[simp] theorem id_app (I : Interp M C) (a : ClosedObj M) : (𝟙 I : I ⟶ I).app a = 𝟙 (I.obj a) := rfl

/-- Componentwise composition in `InterpCat M C`. -/
@[simp] theorem comp_app {I J K : Interp M C} (α : I ⟶ J) (β : J ⟶ K) (a : ClosedObj M) :
    (α ≫ β).app a = α.app a ≫ β.app a := rfl

/-- Lift a natural isomorphism `I.toFunctor ≅ J.toFunctor` to an isomorphism in `InterpCat M C`. -/
@[expose] def isoMk {I J : Interp M C} (e : I.toFunctor ≅ J.toFunctor) : I ≅ J :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- Chosen terminal-object witness for `I.obj (unitObj M)`. -/
@[expose] noncomputable def isTerminalUnit (I : Interp M C) : IsTerminal (I.obj (unitObj M)) :=
  Classical.choice I.unit_terminal

/-- Interpretation of a type family `B : PMObj M a` as an object of `Over (I.obj a)`
(Definition 5.4.1). -/
abbrev fam (I : Interp M C) (a : ClosedObj M) (B : PMObj M a) : Over (I.obj a) :=
  Over.mk (I.arr (seelyPsiProj M a B))

/-- Interpretation of an open term `t : Tm (1.a) B` as a section `I.obj a ⟶ (I.fam a B).left`
(Definition 5.4.1). -/
abbrev tm (I : Interp M C) {a : ClosedObj M} (B : PMObj M a)
    (t : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) : I.obj a ⟶ (I.fam a B).left :=
  I.arr (secMorph M B t)

/-! ### Proposition 5.4.1: Soundness of interpretations in any LCCC -/

/-- Proposition 5.4.1 (congruence): equal terms in `M` have equal interpretations in `C`. -/
theorem sound_congr (I : Interp M C) {a b : ClosedObj M} {f g : a ⟶ b} (h : f = g) :
    I.arr f = I.arr g := congrArg I.toFunctor.map h

/-- Proposition 5.4.1 (terms as sections): `I.tm B t` is a section of `I.fam a B`. -/
theorem term_section (I : Interp M C) {a : ClosedObj M} (B : PMObj M a)
    (t : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) :
    I.tm B t ≫ (I.fam a B).hom = 𝟙 (I.obj a) := by
  dsimp only [Over.mk_hom]; rw [← I.toFunctor.map_comp, secMorph_comp_proj, I.toFunctor.map_id]

/-- Proposition 5.4.1 (`1`-η soundness): any two morphisms into `I.obj (unitObj M)` agree. -/
theorem unit_eta_sound (I : Interp M C) {X : C.Obj} (g₁ g₂ : X ⟶ I.obj (unitObj M)) : g₁ = g₂ :=
  I.isTerminalUnit.hom_ext g₁ g₂

/-- Proposition 5.4.1 (`I`-diagonal soundness): `I.arr (idP1 a) = I.arr (idP2 a)` and this
projection is an isomorphism `I.obj (idTotObj a) ≅ I.obj a` inverse to the diagonal. -/
theorem id_diag_iso (I : Interp M C) (a : ClosedObj M) :
    I.arr (idP1 M a) = I.arr (idP2 M a) ∧
      ∃ δ : I.obj a ⟶ I.obj (idTotObj M a),
        δ ≫ I.arr (idP1 M a) = 𝟙 (I.obj a) ∧
        δ ≫ I.arr (idP2 M a) = 𝟙 (I.obj a) ∧
        I.arr (idP1 M a) ≫ δ = 𝟙 (I.obj (idTotObj M a)) := by
  have hpb := I.id_diag a
  have h12 : I.arr (idP1 M a) = I.arr (idP2 M a) := by
    have hw := hpb.w
    rwa [Category.comp_id, Category.comp_id] at hw
  let δ : I.obj a ⟶ I.obj (idTotObj M a) := hpb.lift (𝟙 (I.obj a)) (𝟙 (I.obj a)) rfl
  exact ⟨h12, δ, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, hpb.hom_ext
    (by rw [Category.assoc, hpb.lift_fst, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, hpb.lift_snd, Category.comp_id, Category.id_comp, h12])⟩

/-- Proposition 5.4.1 (reflection soundness): if `I.fam c ⟨I(f, g)⟩` admits a section `s` in `C`,
then `I.arr f = I.arr g`. -/
theorem reflection_sound (I : Interp M C) {c a : ClosedObj M} (f g : c ⟶ a)
    (s : I.obj c ⟶ (I.fam c ⟨M.idTy (M.app f) (M.app g)⟩).left)
    (hs : s ≫ (I.fam c ⟨M.idTy (M.app f) (M.app g)⟩).hom = 𝟙 (I.obj c)) :
    I.arr f = I.arr g := by
  have h1 : idClassify M f g ≫ idP1 M a = seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ f :=
    pbLift_fst M _ _ _
  have h2 : idClassify M f g ≫ idP2 M a = seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩ ≫ g :=
    pbLift_snd M _ _ _
  dsimp only [Over.mk_hom, Over.mk_left] at hs s
  calc I.arr f = (s ≫ I.arr (seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩)) ≫ I.arr f := by
        rw [hs, Category.id_comp]
    _ = s ≫ I.arr (idClassify M f g) ≫ I.arr (idP2 M a) := by
        have h12 : I.toFunctor.map (idP1 M a) = I.toFunctor.map (idP2 M a) := (I.id_diag_iso a).1
        rw [Category.assoc, ← I.toFunctor.map_comp, ← h1, I.toFunctor.map_comp, h12]
    _ = (s ≫ I.arr (seelyPsiProj M c ⟨M.idTy (M.app f) (M.app g)⟩)) ≫ I.arr g := by
        rw [← I.toFunctor.map_comp, h2, I.toFunctor.map_comp, Category.assoc]
    _ = I.arr g := by rw [hs, Category.id_comp]

/-- Proposition 5.4.1 (`Π`-λ soundness): the interpretation `I.tm (synPiTy a B D) (M.lam body)`
of a syntactic λ-abstraction is the unique transpose section in `Over (I.obj a)` whose pullback
along `I.arr (seelyPsiProj a B)` composed with the interpreted evaluation equals the interpreted
body section. -/
theorem pi_lam_sound (I : Interp M C) (a : ClosedObj M) (B : PMObj M a)
    (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩)
    (body : M.cwf.Tm (M.cwf.extObj (M.cwf.extObj M.cwf.emptyCtx a.ty) B.ty) (synPiDomTy M a B D)) :
    let f := seelyPsiProj M a B; let P := synPiTy M a B D
    let ev : (ChosenPullbacksAlong.pullback (I.arr f)).obj (I.fam a P) ⟶
        I.fam ⟨M.sigmaTy a.ty B.ty⟩ D :=
      Over.homMk ((I.subst_pb f P).lift
          (ChosenPullbacksAlong.fst (I.arr (seelyPsiProj M a P)) (I.arr f))
          (ChosenPullbacksAlong.snd (I.arr (seelyPsiProj M a P)) (I.arr f))
          ChosenPullbacksAlong.condition ≫ I.arr (synPiEval M a B D))
        (by
          dsimp only [Over.mk_hom]; rw [Category.assoc, ← I.toFunctor.map_comp, synPiEval_comm]
          exact (I.subst_pb f P).lift_snd _ _ _)
    let lamSec : Over.mk (𝟙 (I.obj a)) ⟶ I.fam a P :=
      Over.homMk (I.tm P (M.lam body)) (I.term_section P (M.lam body))
    let bodyTm : M.cwf.Tm (M.cwf.extObj M.cwf.emptyCtx (M.sigmaTy a.ty B.ty)) D.ty :=
      M.cwf.castTm (by rw [← M.cwf.substTy_comp, Iso.hom_inv_id, M.cwf.substTy_id])
        (M.cwf.substTm body (M.sigmaCtxIso a.ty B.ty).hom)
    let bodySec : (ChosenPullbacksAlong.pullback (I.arr f)).obj (Over.mk (𝟙 (I.obj a))) ⟶
        I.fam ⟨M.sigmaTy a.ty B.ty⟩ D :=
      Over.homMk (ChosenPullbacksAlong.snd (𝟙 (I.obj a)) (I.arr f) ≫ I.tm D bodyTm)
        (by rw [Category.assoc, I.term_section D bodyTm, Category.comp_id])
    (ChosenPullbacksAlong.pullback (I.arr f)).map lamSec ≫ ev = bodySec ∧
      ∀ k : Over.mk (𝟙 (I.obj a)) ⟶ I.fam a P,
        (ChosenPullbacksAlong.pullback (I.arr f)).map k ≫ ev = bodySec → k = lamSec := by
  intro f P ev lamSec bodyTm bodySec
  have heq : (ChosenPullbacksAlong.pullback (I.arr f)).map lamSec ≫ ev = bodySec := by
    let P' := synPiPullbackTy M a B D
    let lamLift : (⟨M.sigmaTy a.ty B.ty⟩ : ClosedObj M) ⟶
        ⟨M.sigmaTy (M.sigmaTy a.ty B.ty) P'.ty⟩ :=
      secMorph M P' (M.cwf.substTm (M.lam body) (M.toExtHom f))
    have hcomm : lamLift ≫ substMap M f P = f ≫ secMorph M P (M.lam body) := by
      apply M.toExtHom_injective
      rw [fiberCat_comp_eq, fiberCat_comp_eq, M.toExtHom_fiberComp, M.toExtHom_fiberComp]
      dsimp only [lamLift, secMorph, substMap, P', synPiPullbackTy, P, synPiTy, f]
      rw [M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, M.toExtHom_ofExtHom, Category.assoc,
        Iso.inv_hom_id_assoc, ← Category.assoc (M.cwf.secSub _), M.secSub_comp_liftSub,
        ← Category.assoc (M.toExtHom (seelyPsiProj M a B))]
      congr 1
      exact M.cwf.ext_hom
        (by rw [M.cwf.proj_cons, Category.assoc, M.cwf.secSub_proj, Category.comp_id])
        ((M.var_cons_heq _ _).trans
          ((M.heq_substTm_of_heq
            (by rw [← M.cwf.substTy_comp, M.cwf.secSub_proj, M.cwf.substTy_id])
            (M.secSub_var_heq (M.lam body)).symm (M.toExtHom (seelyPsiProj M a B))).trans
            (M.substTm_comp_heq (M.cwf.var _ _) (M.toExtHom (seelyPsiProj M a B))
              (M.cwf.secSub (M.lam body))).symm))
    have hbeta : lamLift ≫ synPiEval M a B D = secMorph M D bodyTm := by
      apply M.toExtHom_injective
      rw [fiberCat_comp_eq, M.toExtHom_fiberComp]
      simp only [lamLift, synPiEval, seelyPsi, Over.homMk_left, secMorph, M.toExtHom_ofExtHom,
        Category.assoc]
      dsimp only [P', synPiPullbackTy, P, synPiTy, f]
      rw [Iso.inv_hom_id_assoc, ← Category.assoc]
      congr 1
      let σ := M.sigmaCtxIso a.ty B.ty
      let s := M.cwf.secSub (M.cwf.substTm (M.lam body) (M.toExtHom f))
      refine M.cwf.ext_hom
        (by rw [Category.assoc, M.toExtHom_proj, M.cwf.secSub_proj, M.cwf.secSub_proj]) ?_
      have hsp : s ≫ M.cwf.proj _ P'.ty = 𝟙 _ := M.cwf.secSub_proj _
      have hsf : s ≫ M.cwf.proj _ P'.ty ≫ M.toExtHom f = M.toExtHom f := by
        rw [← Category.assoc, hsp, Category.id_comp]
      have hsσ : s ≫ M.cwf.proj _ P'.ty ≫ σ.hom = σ.hom := by
        rw [← Category.assoc, hsp, Category.id_comp]
      have hB : HEq (M.cwf.substTy (synPiDomTy M a B D)
            (M.cwf.liftSub s (M.cwf.substTy B.ty (M.cwf.proj _ P'.ty ≫ M.toExtHom f)) ≫
              M.cwf.liftSub (M.cwf.proj _ P'.ty ≫ M.toExtHom f) B.ty))
          (M.cwf.substTy (synPiDomTy M a B D) (M.cwf.liftSub (M.toExtHom f) B.ty)) :=
        substTy_eqToHom_heq M (by rw [← M.cwf.substTy_comp, hsf]) (synPiDomTy M a B D)
          (eqToHom_comp_liftSub_comp M s (M.cwf.proj _ P'.ty ≫ M.toExtHom f) rfl hsf
            (by rw [← M.cwf.substTy_comp, hsf]))
      let bσ := M.cwf.castTm (by rw [← M.cwf.substTy_comp, ← toExtHom_seelyPsiProj])
        (M.cwf.substTm (M.cwf.var _ B.ty) σ.hom)
      have hApp : HEq (M.cwf.substTm (M.app (synPiEvalFib M a B D)) s)
          (M.eval (M.lam (M.cwf.substTm body (M.cwf.liftSub (M.toExtHom f) B.ty))) bσ) :=
        substTm_app_synPiEvalFib_eval M a B D s (by rw [hsf]) hB
          (by
            rw [← M.lam_subst body (M.toExtHom f)]
            exact (M.secSub_var_heq _).trans (M.cwf.heq_castTm _ _))
          ((M.substTm_heq_of_eq (M.cwf.var _ B.ty) hsσ).trans (M.cwf.heq_castTm _ _))
      have hsec_σ : M.cwf.secSub bσ ≫ M.cwf.liftSub (M.toExtHom f) B.ty = σ.hom := by
        rw [M.secSub_comp_liftSub]
        exact M.cwf.ext_hom (by rw [M.cwf.proj_cons, toExtHom_seelyPsiProj])
          ((M.var_cons_heq _ _).trans (M.cwf.heq_castTm _ _).symm)
      have hR : HEq (M.eval (M.lam (M.cwf.substTm body (M.cwf.liftSub (M.toExtHom f) B.ty))) bσ)
          (M.cwf.substTm (M.cwf.var _ D.ty) (M.cwf.secSub bodyTm)) := by
        rw [M.eval_lam]
        exact (M.substTm_comp_heq body _ (M.cwf.liftSub (M.toExtHom f) B.ty)).symm.trans
          ((M.substTm_heq_of_eq body hsec_σ).trans
            ((M.cwf.heq_castTm _ _).trans (M.secSub_var_heq bodyTm).symm))
      exact ((M.substTm_comp_heq (M.cwf.var _ D.ty) s (M.toExtHom (synPiEvalFib M a B D))).trans
        ((M.heq_substTm_of_heq (by rw [← M.cwf.substTy_comp, M.toExtHom_proj])
          (var_toExtHom_heq M (synPiEvalFib M a B D)) s).trans (hApp.trans hR)))
    apply Over.OverMorphism.ext; simp only [Over.comp_left, Over.homMk_left, ev, bodySec]
    have hpb := I.subst_pb f P
    have hl : ((ChosenPullbacksAlong.pullback (I.arr f)).map lamSec).left ≫
        hpb.lift (ChosenPullbacksAlong.fst (I.arr (seelyPsiProj M a P)) (I.arr f))
          (ChosenPullbacksAlong.snd (I.arr (seelyPsiProj M a P)) (I.arr f))
          ChosenPullbacksAlong.condition =
        ChosenPullbacksAlong.snd (𝟙 (I.obj a)) (I.arr f) ≫ I.arr lamLift := by
      refine hpb.hom_ext ?_ ?_
      · rw [Category.assoc, hpb.lift_fst, Category.assoc, ← I.toFunctor.map_comp, hcomm,
          I.toFunctor.map_comp]
        have hnat : ((ChosenPullbacksAlong.pullback (I.arr f)).map lamSec).left ≫
            ChosenPullbacksAlong.fst (I.arr (seelyPsiProj M a P)) (I.arr f) =
            ChosenPullbacksAlong.fst (𝟙 (I.obj a)) (I.arr f) ≫ lamSec.left :=
          congrArg CommaMorphism.left
            ((ChosenPullbacksAlong.mapPullbackAdj (I.arr f)).counit.naturality lamSec)
        have hcond := ChosenPullbacksAlong.condition (f := 𝟙 (I.obj a)) (g := I.arr f)
        rw [Category.comp_id] at hcond; rw [hnat, hcond, Category.assoc]; rfl
      · rw [Category.assoc, hpb.lift_snd, Category.assoc, ← I.toFunctor.map_comp,
          secMorph_comp_proj, I.toFunctor.map_id, Category.comp_id]
        exact Over.w ((ChosenPullbacksAlong.pullback (I.arr f)).map lamSec)
    rw [← Category.assoc, hl, Category.assoc, ← I.toFunctor.map_comp, hbeta]
  exact ⟨heq, fun k hk ↦ (I.pi_dprod a B D (Over.mk (𝟙 (I.obj a))) bodySec).unique hk heq⟩

/-! ### Finite-limit and dependent-product preservation for any interpretation -/

/-- Every interpretation sends the syntactic pullback `pbObj M f g` to a pullback in `C`. -/
theorem preservesPullback (I : Interp M C) {a c b : ClosedObj M} (f : a ⟶ b) (g : c ⟶ b) :
    IsPullback (I.arr (pbFst M f g)) (I.arr (pbSnd M f g)) (I.arr f) (I.arr g) := by
  let B := seelyPhiObj M b (Over.mk g)
  let e : Over.mk g ≅ Over.mk (seelyPsiProj M b B) := (seelyUnitIso M b).app (Over.mk g)
  have he_inv : e.inv.left ≫ g = seelyPsiProj M b B := Over.w e.inv
  let eObj : (⟨M.sigmaTy b.ty B.ty⟩ : ClosedObj M) ≅ c := (Over.forget b).mapIso e.symm
  have h1 : IsPullback (pbFst M f g) (pbSnd M f g) f g :=
    IsPullback.of_isLimit (pbIsLimit M f g)
  have h2 : IsPullback (seelyPsiProj M a ⟨M.cwf.substTy B.ty (M.toExtHom f)⟩)
      (substMap M f B ≫ eObj.hom) f g :=
    (substDisplay_isPullback M f B).flip.of_iso (Iso.refl _) (Iso.refl _) eObj (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact he_inv.symm)
  let i := h2.isoIsPullback _ _ h1
  exact (I.subst_pb f B).flip.of_iso (I.toFunctor.mapIso i) (Iso.refl _)
    (I.toFunctor.mapIso eObj) (Iso.refl _)
    (by
      simp only [Functor.mapIso_hom, Iso.refl_hom, Category.comp_id, ← I.toFunctor.map_comp]
      rw [h2.isoIsPullback_hom_fst _ _ h1])
    (by
      simp only [Functor.mapIso_hom, ← I.toFunctor.map_comp]; rw [h2.isoIsPullback_hom_snd _ _ h1])
    (by simp)
    (by simp only [eObj, Over.forget_map, Functor.mapIso_hom, Iso.symm_hom, Iso.refl_hom,
      Category.comp_id, ← I.toFunctor.map_comp, he_inv])

/-- Every interpretation functor `I.toFunctor : ClosedObj M ⥤ C.Obj` preserves all finite limits. -/
theorem preservesFiniteLimits (I : Interp M C) : PreservesFiniteLimits I.toFunctor := by
  have : PreservesLimit (Functor.empty.{0} (ClosedObj M)) I.toFunctor :=
    preservesLimit_of_preserves_limit_cone (fiberUnitCone M M.cwf.emptyCtx).isLimit
      ((isLimitMapConeEmptyConeEquiv I.toFunctor (unitObj M)).symm I.isTerminalUnit)
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) I.toFunctor :=
    preservesLimitsOfShape_pempty_of_preservesTerminal I.toFunctor
  have : PreservesLimitsOfShape WalkingCospan I.toFunctor :=
    Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ ↦
      ⟨pbObj M f g, pbFst M f g, pbSnd M f g, IsPullback.of_isLimit (pbIsLimit M f g),
        I.preservesPullback f g⟩
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks I.toFunctor

/-- Equality between the pullback-lift evaluation in `Interp.pi_dprod` and the
`postPullbackIso` evaluation. -/
lemma interpPiEval_eq_postPullback (F : ClosedObj M ⥤ C.Obj) [PreservesFiniteLimits F]
    (a : ClosedObj M) (B : PMObj M a) (D : PMObj M ⟨M.sigmaTy a.ty B.ty⟩)
    (hpb : IsPullback
      (F.map (substMap M (seelyPsiProj M a B) (synPiTy M a B D)))
      (F.map (seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ (synPiPullbackTy M a B D)))
      (F.map (seelyPsiProj M a (synPiTy M a B D)))
      (F.map (seelyPsiProj M a B))) :
    (Over.homMk
      (hpb.lift
        (ChosenPullbacksAlong.fst (F.map (seelyPsiProj M a (synPiTy M a B D)))
          (F.map (seelyPsiProj M a B)))
        (ChosenPullbacksAlong.snd (F.map (seelyPsiProj M a (synPiTy M a B D)))
          (F.map (seelyPsiProj M a B)))
        ChosenPullbacksAlong.condition ≫ F.map (synPiEval M a B D))
      (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, ← F.map_comp, synPiEval_comm]
        exact hpb.lift_snd _ _ _) :
      (ChosenPullbacksAlong.pullback (F.map (seelyPsiProj M a B))).obj
          (Over.mk (F.map (seelyPsiProj M a (synPiTy M a B D)))) ⟶
        Over.mk (F.map (seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ D))) =
    (postPullbackIso F (seelyPsiProj M a B)).inv.app (synPiObj M a B D) ≫
      (Over.post F).map (synPiEvalOver M a B D) := by
  let f := seelyPsiProj M a B; let P := synPiTy M a B D
  have hbase : hpb.lift (ChosenPullbacksAlong.fst (F.map (seelyPsiProj M a P)) (F.map f))
      (ChosenPullbacksAlong.snd (F.map (seelyPsiProj M a P)) (F.map f))
      ChosenPullbacksAlong.condition =
      ((postPullbackIso F f).inv.app (synPiObj M a B D)).left ≫
        F.map (seelyPsiPullbackObjIso M f P).inv.left := hpb.hom_ext
    (by
      rw [hpb.lift_fst, Category.assoc, ← F.map_comp]
      have h1 : (seelyPsiPullbackObjIso M f P).inv.left ≫ substMap M f P =
          ChosenPullbacksAlong.fst (seelyPsiProj M a P) f := by
        dsimp only [substMap]
        rw [← seelyPsiPullbackObjIso_hom_left_fst M f P, ← Category.assoc,
          Over.inv_left_hom_left, Category.id_comp]
      rw [h1]; exact (postPullbackObjIso_inv_left_fst F f (synPiObj M a B D)).symm)
    (by
      rw [hpb.lift_snd, Category.assoc, ← F.map_comp]
      have h2 : (seelyPsiPullbackObjIso M f P).inv.left ≫
          seelyPsiProj M ⟨M.sigmaTy a.ty B.ty⟩ (synPiPullbackTy M a B D) =
          ChosenPullbacksAlong.snd (seelyPsiProj M a P) f :=
        Over.w (seelyPsiPullbackObjIso M f P).inv
      rw [h2]; exact (postPullbackObjIso_inv_left_snd F f (synPiObj M a B D)).symm)
  apply Over.OverMorphism.ext
  change hpb.lift _ _ _ ≫ F.map (synPiEval M a B D) =
    ((postPullbackIso F f).inv.app (synPiObj M a B D)).left ≫
      F.map ((seelyPsiPullbackObjIso M f P).inv.left ≫ synPiEval M a B D)
  rw [F.map_comp, ← Category.assoc, hbase]

/-- Every interpretation functor `I.toFunctor : ClosedObj M ⥤ C.Obj` preserves all dependent
products. -/
theorem preservesDepProd (I : Interp M C) :
    @PreservesDepProd (ClosedObj M) _ C.Obj _ _ _ I.toFunctor I.preservesFiniteLimits := by
  have : PreservesFiniteLimits I.toFunctor := I.preservesFiniteLimits
  intro y x f A P ev hdp
  let B := seelyPhiObj M x (Over.mk f)
  let eYOver : Over.mk f ≅ Over.mk (seelyPsiProj M x B) := (seelyUnitIso M x).app (Over.mk f)
  let eY : y ≅ (⟨M.sigmaTy x.ty B.ty⟩ : ClosedObj M) := (Over.forget x).mapIso eYOver
  have heY : eY.hom ≫ seelyPsiProj M x B = f := Over.w eYOver.hom
  let A' : Over (⟨M.sigmaTy x.ty B.ty⟩ : ClosedObj M) := (Over.map eY.hom).obj A
  let D := seelyPhiObj M ⟨M.sigmaTy x.ty B.ty⟩ A'
  let eA : A' ≅ (seelyPsi M ⟨M.sigmaTy x.ty B.ty⟩).obj D :=
    (seelyUnitIso M ⟨M.sigmaTy x.ty B.ty⟩).app A'
  let ev₁ : (ChosenPullbacksAlong.pullback (seelyPsiProj M x B)).obj P ⟶
      (seelyPsi M ⟨M.sigmaTy x.ty B.ty⟩).obj D :=
    (pullbackDomIso f (seelyPsiProj M x B) eY heY).inv.app P ≫ (Over.map eY.hom).map ev ≫ eA.hom
  have hdp₁ : IsDepProd (seelyPsiProj M x B) ((seelyPsi M ⟨M.sigmaTy x.ty B.ty⟩).obj D) P ev₁ :=
    isDepProd_of_iso (seelyPsiProj M x B) (isDepProd_of_dom_iso f (seelyPsiProj M x B) eY heY hdp)
      eA (Iso.refl P) (by simp [ev₁])
  obtain ⟨eP, heP, _⟩ := isDepProd_unique_iso (seelyPsiProj M x B) (synPi_isDepProd M x B D) hdp₁
  have hIpi : IsDepProd (I.toFunctor.map (seelyPsiProj M x B))
      ((Over.post I.toFunctor).obj ((seelyPsi M ⟨M.sigmaTy x.ty B.ty⟩).obj D))
      ((Over.post I.toFunctor).obj (synPiObj M x B D))
      ((postPullbackIso I.toFunctor (seelyPsiProj M x B)).inv.app (synPiObj M x B D) ≫
        (Over.post I.toFunctor).map (synPiEvalOver M x B D)) := by
    rw [← interpPiEval_eq_postPullback I.toFunctor x B D (I.subst_pb (seelyPsiProj M x B) _)]
    exact I.pi_dprod x B D
  have hIP : IsDepProd (I.toFunctor.map (seelyPsiProj M x B)) ((Over.post I.toFunctor).obj A')
      ((Over.post I.toFunctor).obj P)
      ((postPullbackIso I.toFunctor (seelyPsiProj M x B)).inv.app P ≫ (Over.post I.toFunctor).map
        ((pullbackDomIso f (seelyPsiProj M x B) eY heY).inv.app P ≫ (Over.map eY.hom).map ev)) := by
    refine isDepProd_of_iso (I.toFunctor.map (seelyPsiProj M x B)) hIpi
      ((Over.post I.toFunctor).mapIso eA.symm) ((Over.post I.toFunctor).mapIso eP) ?_
    have hnat := (postPullbackIso I.toFunctor (seelyPsiProj M x B)).inv.naturality eP.hom
    dsimp only [Functor.comp_map, Functor.mapIso_hom] at hnat ⊢
    rw [← Category.assoc, hnat, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← heP]
    dsimp only [ev₁]
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
      Category.comp_id]
  have heY_inv : eY.inv ≫ f = seelyPsiProj M x B := Over.w eYOver.inv
  have heY' : (I.toFunctor.mapIso eY.symm).hom ≫ I.toFunctor.map f =
      I.toFunctor.map (seelyPsiProj M x B) := by
    dsimp only [Functor.mapIso_hom, Iso.symm_hom]; rw [← I.toFunctor.map_comp, heY_inv]
  have hfinal := isDepProd_of_dom_iso (I.toFunctor.map (seelyPsiProj M x B)) (I.toFunctor.map f)
    (I.toFunctor.mapIso eY.symm) heY' hIP
  let eA' : (Over.map (I.toFunctor.mapIso eY.symm).hom).obj ((Over.post I.toFunctor).obj A') ≅
      (Over.post I.toFunctor).obj A :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ I.toFunctor.map A.hom = I.toFunctor.map (A.hom ≫ eY.hom) ≫ I.toFunctor.map eY.inv
      rw [Category.id_comp, ← I.toFunctor.map_comp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
  refine isDepProd_of_iso (I.toFunctor.map f) hfinal eA' (Iso.refl _) ?_
  apply Over.OverMorphism.ext; dsimp only [eA']
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Over.comp_left, Over.map_map_left,
    Over.post_map, Over.homMk_left, Over.isoMk_hom_left, Iso.refl_hom, Category.comp_id,
    Category.assoc]
  have hdom := postPullbackIso_pullbackDomIso I.toFunctor (seelyPsiProj M x B) f eY.symm heY_inv P
  rw [← Category.assoc, hdom, Category.assoc, ← I.toFunctor.map_comp]; congr 2
  have hinv : ((pullbackDomIso (seelyPsiProj M x B) f eY.symm heY_inv).inv.app P).left ≫
      ((pullbackDomIso f (seelyPsiProj M x B) eY heY).inv.app P).left = 𝟙 _ :=
    ChosenPullbacksAlong.hom_ext P.hom f
      (by rw [Category.assoc, pullbackDomIso_inv_left_fst, pullbackDomIso_inv_left_fst,
        Category.id_comp])
      (by rw [Category.assoc, pullbackDomIso_inv_left_snd, ← Category.assoc,
        pullbackDomIso_inv_left_snd, Category.assoc, Iso.symm_inv, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp])
  rw [← Category.assoc, hinv, Category.id_comp]

/-- Remark 5.4.4: an interpretation `I : Interp M C` induces an LCCC functor `cmLCCC M ⟶ C`. -/
@[expose] def toLCCFun (I : Interp M C) : LCCFun (cmLCCC M) C :=
  ⟨I.toFunctor, I.preservesFiniteLimits, I.preservesDepProd⟩

/-- Every LCCC functor `F : LCCFun (cmLCCC M) C` induces an interpretation of `M` in `C`. -/
@[expose] def ofLCCFun (F : LCCFun (cmLCCC M) C) : Interp M C where
  toFunctor := F.toFunctor
  unit_terminal := ⟨(unitObjIsTerminal M).isTerminalObj F.toFunctor⟩
  subst_pb f B := (substDisplay_isPullback M f B).map F.toFunctor
  id_diag a := by
    have h := (idTot_isPullback M a).map (F.toFunctor : ClosedObj M ⥤ C.Obj)
    have hid : F.toFunctor.map (𝟙 a) = 𝟙 (F.toFunctor.obj a) := F.toFunctor.map_id a
    rwa [hid] at h
  pi_dprod a B D := by
    rw [@interpPiEval_eq_postPullback _ _ M C (F.toFunctor : ClosedObj M ⥤ C.Obj)
      F.preservesFiniteLimits a B D
      ((substDisplay_isPullback M (seelyPsiProj M a B) (synPiTy M a B D)).map F.toFunctor)]
    exact F.preservesDepProd (seelyPsiProj M a B)
      ((seelyPsi M ⟨M.sigmaTy a.ty B.ty⟩).obj D)
      (synPiObj M a B D) (synPiEvalOver M a B D) (synPi_isDepProd M a B D)

/-- `toLCCFun` is left inverse to `ofLCCFun`. -/
@[simp] theorem toLCCFun_ofLCCFun (F : LCCFun (cmLCCC M) C) : (ofLCCFun F).toLCCFun = F := by
  cases F; rfl

/-- `ofLCCFun` is left inverse to `toLCCFun`. -/
@[simp] theorem ofLCCFun_toLCCFun (I : Interp M C) : ofLCCFun I.toLCCFun = I := by cases I; rfl

/-- Postcomposition of an interpretation `I : Interp M C` with an LCCC functor `G : LCCFun C D`. -/
@[expose] noncomputable def postcomp (I : Interp M C) {D : LCCC.{v'', u''}} (G : LCCFun C D) :
    Interp M D :=
  ofLCCFun (I.toLCCFun.comp G)

/-- Postcomposition functor `InterpCat M C ⥤ InterpCat M D` induced by `G : LCCFun C D`. -/
@[expose] noncomputable def postcompFunctor {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) {C : LCCC.{v', u'}} {D : LCCC.{v'', u''}}
    (G : LCCFun C D) : InterpCat M C ⥤ InterpCat M D where
  obj I := I.postcomp G
  map α := Functor.whiskerRight α G.toFunctor
  map_id _ := Functor.whiskerRight_id G.toFunctor
  map_comp _ _ := Functor.whiskerRight_comp _ _ G.toFunctor

end Interp

/-! ### Definition 5.4.3: Canonical interpretation `canonicalInterp M` -/

/-- Definition 5.4.3: canonical interpretation of `M` in its syntactic LCCC `cmLCCC M`. -/
@[expose] noncomputable def canonicalInterp {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) : Interp M (cmLCCC M) :=
  Interp.ofLCCFun (LCCFun.id (cmLCCC M))

/-- The LCCC functor induced by `canonicalInterp M` is `LCCFun.id (cmLCCC M)`. -/
@[simp] theorem canonicalInterp_toLCCFun {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) : (canonicalInterp M).toLCCFun = LCCFun.id (cmLCCC M) :=
  Interp.toLCCFun_ofLCCFun (LCCFun.id (cmLCCC M))

/-- Postcomposition of `canonicalInterp M` with `F : LCCFun (cmLCCC M) C` equals
`Interp.ofLCCFun F`. -/
@[simp] theorem canonicalInterp_postcomp {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) {C : LCCC.{v', u'}} (F : LCCFun (cmLCCC M) C) :
    (canonicalInterp M).postcomp F = Interp.ofLCCFun F :=
  Interp.ext (Functor.id_comp F.toFunctor)

/-! ### Propositions 5.4.2 & 5.4.3 and Remark 5.4.6 -/

/-- Proposition 5.4.2: every interpretation `I : Interp M C` factors uniquely through
`canonicalInterp M` via an LCCC functor `F : LCCFun (cmLCCC M) C`. -/
theorem prop542 {Base : Type u} [Category.{v} Base] {M : DemExtCwF.{w₁, w₂, v, u} Base}
    {C : LCCC.{v', u'}} (I : Interp M C) :
    ∃! F : LCCFun (cmLCCC M) C, (canonicalInterp M).postcomp F = I :=
  ⟨I.toLCCFun, by dsimp only; rw [canonicalInterp_postcomp, Interp.ofLCCFun_toLCCFun],
    fun F hF ↦ by
      dsimp only at hF; rw [canonicalInterp_postcomp] at hF; rw [← hF, Interp.toLCCFun_ofLCCFun]⟩

/-- Forward functor `InterpCat M C ⥤ LCCFunCat (cmLCCC M) C` of Proposition 5.4.3. -/
@[expose] noncomputable def prop543ToLCCFun {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (C : LCCC.{v', u'}) :
    InterpCat M C ⥤ LCCFunCat (cmLCCC M) C :=
  { obj := fun I ↦ I.toLCCFun, map := fun α ↦ α }

/-- Inverse functor `LCCFunCat (cmLCCC M) C ⥤ InterpCat M C` of Proposition 5.4.3. -/
@[expose] noncomputable def prop543OfLCCFun {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (C : LCCC.{v', u'}) :
    LCCFunCat (cmLCCC M) C ⥤ InterpCat M C :=
  { obj := fun F ↦ Interp.ofLCCFun F, map := fun α ↦ α }

/-- Proposition 5.4.3 (1): categorical equivalence `InterpCat M C ≌ LCCFunCat (cmLCCC M) C`. -/
@[expose] noncomputable def prop543Equiv {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (C : LCCC.{v', u'}) :
    InterpCat M C ≌ LCCFunCat (cmLCCC M) C where
  functor := prop543ToLCCFun M C
  inverse := prop543OfLCCFun M C
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext a; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext a; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by ext a; exact Category.id_comp _

/-- Remark 5.4.6: forward naturality of `prop543Equiv M` with respect to `G : LCCFun C D`. -/
@[expose] noncomputable def prop543EquivNatural {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) {C : LCCC.{v', u'}} {D : LCCC.{v'', u''}}
    (G : LCCFun C D) :
    (prop543Equiv M C).functor ⋙ LCCFun.postcompFunctor (cmLCCC M) G ≅
      Interp.postcompFunctor M G ⋙ (prop543Equiv M D).functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext a; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Remark 5.4.6: inverse naturality of `prop543Equiv M` with respect to `G : LCCFun C D`. -/
@[expose] noncomputable def prop543EquivNaturalInv {Base : Type u} [Category.{v} Base]
    (M : DemExtCwF.{w₁, w₂, v, u} Base) {C : LCCC.{v', u'}} {D : LCCC.{v'', u''}}
    (G : LCCFun C D) :
    (prop543Equiv M C).inverse ⋙ Interp.postcompFunctor M G ≅
      LCCFun.postcompFunctor (cmLCCC M) G ⋙ (prop543Equiv M D).inverse :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext a; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Proposition 5.4.3 (2): categorical equivalence
`InterpCat M (cmLCCC M') ≌ LCCFunCat (cmLCCC M) (cmLCCC M')`. -/
@[expose] noncomputable def prop543ML {Base : Type u} [Category.{v} Base]
    {Base' : Type u'} [Category.{v'} Base']
    (M : DemExtCwF.{w₁, w₂, v, u} Base) (M' : DemExtCwF.{w₁', w₂', v', u'} Base') :
    InterpCat M (cmLCCC M') ≌ LCCFunCat (cmLCCC M) (cmLCCC M') :=
  prop543Equiv M (cmLCCC M')

end Papers.bonilla_nadal_2021
