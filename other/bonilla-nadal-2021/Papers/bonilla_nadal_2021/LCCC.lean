/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import PaperLib.CategoryTheory.FiberedCategory.BeckChevalley

/-!
# Locally Cartesian Closed Categories, Indexed Categories, and Hyperdoctrines

This module defines locally Cartesian closed categories (`LCCC`), LCCC functors (`LCCFun`),
LCCC equivalences (`LCCEquiv`), pseudo-indexed categories (`IndexedCategory`),
categorical hyperdoctrines (`CatHyperdoctrine`), and Frobenius reciprocity helpers.
All definitions build directly on Mathlib `CategoryTheory` and `PaperLib`.

## Main definitions

- `Papers.bonilla_nadal_2021.LCCC`: bundled locally Cartesian closed category over Mathlib.
- `Papers.bonilla_nadal_2021.IsDepProd` and `Papers.bonilla_nadal_2021.PreservesDepProd`:
  universal property and preservation of dependent products along morphisms.
- `Papers.bonilla_nadal_2021.LCCFun`, `Papers.bonilla_nadal_2021.LCCFunCat`,
  `Papers.bonilla_nadal_2021.LCCEquiv`: LCCC functors, their functor category, and LCCC
  equivalences.
- `Papers.bonilla_nadal_2021.IndexedCategory`, `Papers.bonilla_nadal_2021.selfIndexed`,
  `Papers.bonilla_nadal_2021.CatHyperdoctrine`: pseudo-indexed categories, self-indexing,
  and CCC-fibered hyperdoctrines (Definition 5.2.5).
- `Papers.bonilla_nadal_2021.frobeniusIso` and `Papers.bonilla_nadal_2021.expComparisonIso`:
  Frobenius reciprocity helpers over `Mathlib.CategoryTheory.Monoidal.Closed.Functor`.

## References

- P. Bonilla Nadal, *Dependent Typing through Closed Cartesian Categories*, Master's Thesis,
  Universidad Autónoma de Madrid, 2021, Chapter 5, §5.2.
- R. A. G. Seely, *Locally cartesian closed categories and type theory*,
  Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48.
-/

public section

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v' u'

namespace Papers.bonilla_nadal_2021

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed

/-! ## Locally Cartesian Closed Categories -/

/-- A bundled locally Cartesian closed category (Definition 5.2.2).
It packages a Mathlib category with finite limits, chosen pullbacks, and pushforward
right adjoints along every morphism. -/
structure LCCC : Type (max (u + 1) (v + 1)) where
  /-- Underlying type of objects. -/
  Obj : Type u
  /-- Category structure on `Obj`. -/
  cat : Category.{v} Obj
  /-- Existence of all finite limits in `Obj`. -/
  hasFiniteLimits : HasFiniteLimits Obj
  /-- Functorial choice of pullbacks in `Obj`. -/
  chosenPullbacks : ChosenPullbacks Obj
  /-- Pushforward right adjoint along every morphism in `Obj`. -/
  expMorph : ∀ ⦃Y X : Obj⦄ (f : Y ⟶ X), ExponentiableMorphism f

namespace LCCC

/-- Category instance on the objects of an `LCCC`. -/
instance instCategory (C : LCCC.{v, u}) : Category.{v} C.Obj := C.cat

/-- Finite-limit instance on an `LCCC`. -/
instance instHasFiniteLimits (C : LCCC.{v, u}) : HasFiniteLimits C.Obj := C.hasFiniteLimits

/-- Chosen-pullback instance on an `LCCC`. -/
instance instChosenPullbacks (C : LCCC.{v, u}) : ChosenPullbacks C.Obj := C.chosenPullbacks

/-- Exponentiable-morphism instance on every morphism of an `LCCC`. -/
instance instExponentiableMorphism (C : LCCC.{v, u}) {Y X : C.Obj} (f : Y ⟶ X) :
    ExponentiableMorphism f :=
  C.expMorph f

/-- Every bundled `LCCC` satisfies PaperLib's `IsLocallyCartesianClosed` predicate. -/
theorem isLocallyCartesianClosed (C : LCCC.{v, u}) :
    PaperLib.CategoryTheory.IsLocallyCartesianClosed C.Obj :=
  PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mpr
    (fun _ _ f ↦ ExponentiableMorphism.isExponentiable f)

/-- Construct a bundled `LCCC` from a category with finite limits, chosen pullbacks,
and PaperLib's `IsLocallyCartesianClosed` predicate. -/
@[expose]
noncomputable def ofIsLocallyCartesianClosed (Obj : Type u) [Category.{v} Obj]
    [HasFiniteLimits Obj] [ChosenPullbacks Obj]
    (h : PaperLib.CategoryTheory.IsLocallyCartesianClosed Obj) : LCCC.{v, u} where
  Obj := Obj
  cat := inferInstance
  hasFiniteLimits := inferInstance
  chosenPullbacks := inferInstance
  expMorph _ _ f :=
    have : (ChosenPullbacksAlong.pullback f).IsLeftAdjoint :=
      PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mp h f
    { pushforward := (ChosenPullbacksAlong.pullback f).rightAdjoint
      pullbackPushforwardAdj := Adjunction.ofIsLeftAdjoint (ChosenPullbacksAlong.pullback f) }

/-- Cartesian monoidal structure on the slice `Over X` from chosen pullbacks. -/
@[expose, instance_reducible]
def overCartesianMonoidal (C : LCCC.{v, u}) (X : C.Obj) : CartesianMonoidalCategory (Over X) :=
  ChosenPullbacksAlong.cartesianMonoidalCategoryOver X

/-- Cartesian closed structure on the slice `Over X` via PaperLib's `monoidalClosedOver`. -/
@[expose, instance_reducible]
noncomputable def overMonoidalClosed (C : LCCC.{v, u}) (X : C.Obj) :
    @MonoidalClosed (Over X) _ (C.overCartesianMonoidal X).toMonoidalCategory :=
  @PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver C.Obj _ _ X
    (fun {_} p ↦ C.expMorph p)

/-- Chosen pullback functor `Over X ⥤ Over Y` along a morphism `f : Y ⟶ X`. -/
abbrev pullback (C : LCCC.{v, u}) {Y X : C.Obj} (f : Y ⟶ X) : Over X ⥤ Over Y :=
  ChosenPullbacksAlong.pullback f

/-- Dependent product functor `Over Y ⥤ Over X` along a morphism `f : Y ⟶ X`. -/
abbrev pushforward (C : LCCC.{v, u}) {Y X : C.Obj} (f : Y ⟶ X) : Over Y ⥤ Over X :=
  ExponentiableMorphism.pushforward f

/-- Slice adjoint triple `Over.map f ⊣ pullback f ⊣ pushforward f` along `f`. -/
abbrev sliceAdjointTriple (C : LCCC.{v, u}) {Y X : C.Obj} (f : Y ⟶ X) :
    Adjunction.Triple (Over.map f) (C.pullback f) (C.pushforward f) :=
  PaperLib.CategoryTheory.ChosenPullbacksAlong.sliceAdjointTriple f

end LCCC

/-! ## Beck–Chevalley for Chosen Pullbacks -/

/-- Beck–Chevalley natural isomorphism for `ChosenPullbacksAlong.pullback`, obtained from
PaperLib's `Over.beckChevalleyNatIso` via `ChosenPullbacksAlong.pullbackIsoOverPullback`. -/
@[expose]
noncomputable def chosenBeckChevalleyNatIso {C : Type u} [Category.{v} C]
    {W X Y Z : C} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    [ChosenPullbacksAlong t] [ChosenPullbacksAlong b] (h : IsPullback t l r b) :
    ChosenPullbacksAlong.pullback t ⋙ Over.map l ≅
      Over.map r ⋙ ChosenPullbacksAlong.pullback b :=
  Functor.isoWhiskerRight (ChosenPullbacksAlong.pullbackIsoOverPullback t) (Over.map l) ≪≫
    PaperLib.CategoryTheory.Over.beckChevalleyNatIso h ≪≫
    Functor.isoWhiskerLeft (Over.map r) (ChosenPullbacksAlong.pullbackIsoOverPullback b).symm

/-! ## Dependent Products and Preservation under Functors -/

section DepProd

/-- Universal property of a dependent product `(P, ev)` of `A : Over Y` along `f : Y ⟶ X`.
Every morphism `(pullback f).obj Z ⟶ A` factors uniquely through `ev` along a map `Z ⟶ P`. -/
@[expose]
def IsDepProd {C : Type u} [Category.{v} C] {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f]
    (A : Over Y) (P : Over X) (ev : (ChosenPullbacksAlong.pullback f).obj P ⟶ A) : Prop :=
  ∀ (Z : Over X) (u : (ChosenPullbacksAlong.pullback f).obj Z ⟶ A),
    ∃! (g : Z ⟶ P), (ChosenPullbacksAlong.pullback f).map g ≫ ev = u

/-- The pushforward object `(pushforward f).obj A` with evaluation `(ev f).app A`
satisfies `IsDepProd`. -/
theorem isDepProd_pushforward {C : Type u} [Category.{v} C] {Y X : C} (f : Y ⟶ X)
    [ChosenPullbacksAlong f] [ExponentiableMorphism f] (A : Over Y) :
    IsDepProd f A ((ExponentiableMorphism.pushforward f).obj A)
      ((ExponentiableMorphism.ev f).app A) := by
  intro Z u
  refine ⟨ExponentiableMorphism.pushforwardCurry u, ?_, ?_⟩
  · simp [ExponentiableMorphism.pushforwardCurry, ExponentiableMorphism.ev_def,
      ← Adjunction.homEquiv_counit]
  · intro g hg
    apply ((ExponentiableMorphism.pullbackPushforwardAdj f).homEquiv Z A).symm.injective
    simpa [ExponentiableMorphism.pushforwardCurry, ExponentiableMorphism.ev_def,
      Adjunction.homEquiv_counit] using hg

/-- Componentwise comparison isomorphism between `Over.post F` after `pullback f` and
`pullback (F.map f)` after `Over.post F` for a finite-limit-preserving functor `F`. -/
@[expose]
noncomputable def postPullbackObjIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)] :
    ∀ Z : Over X,
      (Over.post F).obj ((ChosenPullbacksAlong.pullback f).obj Z) ≅
        (ChosenPullbacksAlong.pullback (F.map f)).obj ((Over.post F).obj Z)
  | ⟨_, ⟨⟨⟩⟩, h⟩ =>
    Over.isoMk
      (IsLimit.conePointUniqueUpToIso
        (isLimitPullbackConeMapOfIsLimit F ChosenPullbacksAlong.condition
          (ChosenPullbacksAlong.isLimitPullbackCone h f))
        (ChosenPullbacksAlong.isLimitPullbackCone (F.map h) (F.map f)))
      (by
        have hcomp := IsLimit.conePointUniqueUpToIso_hom_comp
          (isLimitPullbackConeMapOfIsLimit F ChosenPullbacksAlong.condition
            (ChosenPullbacksAlong.isLimitPullbackCone h f))
          (ChosenPullbacksAlong.isLimitPullbackCone (F.map h) (F.map f))
          WalkingCospan.right
        exact hcomp)

/-- Composing `(postPullbackObjIso F f Z).hom.left` with `fst` recovers `F.map (fst Z.hom f)`. -/
@[reassoc (attr := simp)]
theorem postPullbackObjIso_hom_left_fst {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)]
    (Z : Over X) :
    (postPullbackObjIso F f Z).hom.left ≫ ChosenPullbacksAlong.fst (F.map Z.hom) (F.map f) =
      F.map (ChosenPullbacksAlong.fst Z.hom f) := by
  rcases Z with ⟨_, ⟨⟨⟩⟩, h⟩
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitPullbackConeMapOfIsLimit F ChosenPullbacksAlong.condition
      (ChosenPullbacksAlong.isLimitPullbackCone h f))
    (ChosenPullbacksAlong.isLimitPullbackCone (F.map h) (F.map f))
    WalkingCospan.left

/-- Composing `(postPullbackObjIso F f Z).hom.left` with `snd` recovers `F.map (snd Z.hom f)`. -/
@[reassoc]
theorem postPullbackObjIso_hom_left_snd {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)]
    (Z : Over X) :
    (postPullbackObjIso F f Z).hom.left ≫ ChosenPullbacksAlong.snd (F.map Z.hom) (F.map f) =
      F.map (ChosenPullbacksAlong.snd Z.hom f) := by
  rcases Z with ⟨_, ⟨⟨⟩⟩, h⟩
  exact Over.w (postPullbackObjIso F f (Over.mk h)).hom

/-- Composing `(postPullbackObjIso F f Z).inv.left` with `F.map (fst Z.hom f)` recovers `fst`. -/
@[reassoc (attr := simp)]
theorem postPullbackObjIso_inv_left_fst {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)]
    (Z : Over X) :
    (postPullbackObjIso F f Z).inv.left ≫ F.map (ChosenPullbacksAlong.fst Z.hom f) =
      ChosenPullbacksAlong.fst (F.map Z.hom) (F.map f) := by
  rw [← postPullbackObjIso_hom_left_fst F f Z, ← Category.assoc,
    Over.inv_left_hom_left, Category.id_comp]

/-- Composing `(postPullbackObjIso F f Z).inv.left` with `F.map (snd Z.hom f)` recovers `snd`. -/
@[reassoc (attr := simp)]
theorem postPullbackObjIso_inv_left_snd {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)]
    (Z : Over X) :
    (postPullbackObjIso F f Z).inv.left ≫ F.map (ChosenPullbacksAlong.snd Z.hom f) =
      ChosenPullbacksAlong.snd (F.map Z.hom) (F.map f) := by
  rcases Z with ⟨_, ⟨⟨⟩⟩, h⟩
  exact Over.w (postPullbackObjIso F f (Over.mk h)).inv

/-- Natural comparison isomorphism `pullback f ⋙ Over.post F ≅ Over.post F ⋙ pullback (F.map f)`
for a finite-limit-preserving functor `F`. -/
@[expose]
noncomputable def postPullbackIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X) [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)] :
    ChosenPullbacksAlong.pullback f ⋙ Over.post F ≅
      Over.post F ⋙ ChosenPullbacksAlong.pullback (F.map f) :=
  NatIso.ofComponents (postPullbackObjIso F f) fun {Z₁ Z₂} g ↦ by
    rcases Z₁ with ⟨_, ⟨⟨⟩⟩, h₁⟩
    rcases Z₂ with ⟨_, ⟨⟨⟩⟩, h₂⟩
    ext
    apply ChosenPullbacksAlong.hom_ext (F.map h₂) (F.map f)
    · simp only [Functor.comp_obj, Functor.comp_map, Over.comp_left, Over.post_map,
        Over.homMk_left, Category.assoc]
      have hobj₂ := postPullbackObjIso_hom_left_fst F f (Over.mk h₂)
      have hobj₁ := postPullbackObjIso_hom_left_fst F f (Over.mk h₁)
      dsimp only [Over.mk_hom] at hobj₁ hobj₂
      change F.map ((ChosenPullbacksAlong.pullback f).map g).left ≫
          (postPullbackObjIso F f (Over.mk h₂)).hom.left ≫
          ChosenPullbacksAlong.fst (F.map h₂) (F.map f) =
        (postPullbackObjIso F f (Over.mk h₁)).hom.left ≫
          ((ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g)).left ≫
          ChosenPullbacksAlong.fst (F.map h₂) (F.map f)
      rw [hobj₂, ← F.map_comp]
      have hfst : ((ChosenPullbacksAlong.pullback f).map g).left ≫
          ChosenPullbacksAlong.fst h₂ f = ChosenPullbacksAlong.fst h₁ f ≫ g.left :=
        congrArg CommaMorphism.left ((ChosenPullbacksAlong.mapPullbackAdj f).counit.naturality g)
      have hfst' : ((ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g)).left ≫
          ChosenPullbacksAlong.fst (F.map h₂) (F.map f) =
          ChosenPullbacksAlong.fst (F.map h₁) (F.map f) ≫ F.map g.left :=
        congrArg CommaMorphism.left
          ((ChosenPullbacksAlong.mapPullbackAdj (F.map f)).counit.naturality
            ((Over.post F).map g))
      rw [hfst, F.map_comp, hfst', ← Category.assoc, hobj₁]
    · simp only [Functor.comp_obj, Functor.comp_map, Over.comp_left, Over.post_map,
        Over.homMk_left, Category.assoc]
      have hobj₂ := postPullbackObjIso_hom_left_snd F f (Over.mk h₂)
      have hobj₁ := postPullbackObjIso_hom_left_snd F f (Over.mk h₁)
      dsimp only [Over.mk_hom] at hobj₁ hobj₂
      change F.map ((ChosenPullbacksAlong.pullback f).map g).left ≫
          (postPullbackObjIso F f (Over.mk h₂)).hom.left ≫
          ChosenPullbacksAlong.snd (F.map h₂) (F.map f) =
        (postPullbackObjIso F f (Over.mk h₁)).hom.left ≫
          ((ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g)).left ≫
          ChosenPullbacksAlong.snd (F.map h₂) (F.map f)
      rw [hobj₂, ← F.map_comp]
      have hsnd : ((ChosenPullbacksAlong.pullback f).map g).left ≫
          ChosenPullbacksAlong.snd h₂ f = ChosenPullbacksAlong.snd h₁ f :=
        Over.w ((ChosenPullbacksAlong.pullback f).map g)
      have hsnd' : ((ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g)).left ≫
          ChosenPullbacksAlong.snd (F.map h₂) (F.map f) =
          ChosenPullbacksAlong.snd (F.map h₁) (F.map f) :=
        Over.w ((ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g))
      rw [hsnd, hsnd', hobj₁]

/-- The underlying morphism of `(postPullbackIso (𝟭 C) f).inv.app Z` is `𝟙 _`. -/
theorem postPullbackIso_id_inv_app_left {C : Type u} [Category.{v} C] [ChosenPullbacks C]
    {Y X : C} (f : Y ⟶ X) (Z : Over X) :
    ((postPullbackIso (𝟭 C) f).inv.app Z).left = 𝟙 _ := by
  rcases Z with ⟨_, ⟨⟨⟩⟩, h⟩
  apply ChosenPullbacksAlong.hom_ext h f
  · rw [Category.id_comp]
    exact postPullbackObjIso_inv_left_fst (𝟭 C) f (Over.mk h)
  · rw [Category.id_comp]
    exact postPullbackObjIso_inv_left_snd (𝟭 C) f (Over.mk h)

/-- Functoriality of `(postPullbackIso _ f).inv` under functor composition `F ⋙ G`. -/
theorem postPullbackIso_comp_inv_app {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    [ChosenPullbacks C] [ChosenPullbacks D] [ChosenPullbacks E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {Y X : C} (f : Y ⟶ X) (Z : Over X) :
    (postPullbackIso (F ⋙ G) f).inv.app Z =
      (postPullbackIso G (F.map f)).inv.app ((Over.post F).obj Z) ≫
        (Over.post G).map ((postPullbackIso F f).inv.app Z) := by
  rcases Z with ⟨_, ⟨⟨⟩⟩, h⟩
  ext
  have h1 : ((postPullbackIso (F ⋙ G) f).inv.app (Over.mk h)).left ≫
      G.map (F.map (ChosenPullbacksAlong.fst h f)) =
      ChosenPullbacksAlong.fst (G.map (F.map h)) (G.map (F.map f)) :=
    postPullbackObjIso_inv_left_fst (F ⋙ G) f (Over.mk h)
  have h2 : ((postPullbackIso (F ⋙ G) f).inv.app (Over.mk h)).left ≫
      G.map (F.map (ChosenPullbacksAlong.snd h f)) =
      ChosenPullbacksAlong.snd (G.map (F.map h)) (G.map (F.map f)) :=
    postPullbackObjIso_inv_left_snd (F ⋙ G) f (Over.mk h)
  have hL : IsLimit (PullbackCone.mk
      (G.map (F.map (ChosenPullbacksAlong.fst h f)))
      (G.map (F.map (ChosenPullbacksAlong.snd h f)))
      (by rw [← G.map_comp, ← G.map_comp, ← F.map_comp, ← F.map_comp,
        ChosenPullbacksAlong.condition])) :=
    isLimitPullbackConeMapOfIsLimit G
      (by rw [← F.map_comp, ← F.map_comp, ChosenPullbacksAlong.condition])
      (isLimitPullbackConeMapOfIsLimit F ChosenPullbacksAlong.condition
        (ChosenPullbacksAlong.isLimitPullbackCone h f))
  apply hL.hom_ext
  rintro (_ | _ | _)
  · dsimp [PullbackCone.mk]
    have hF1 := postPullbackObjIso_inv_left_fst F f (Over.mk h)
    have hG1 := postPullbackObjIso_inv_left_fst G (F.map f) (Over.mk (F.map h))
    dsimp only [Over.mk_hom] at hF1 hG1
    change ((postPullbackIso (F ⋙ G) f).inv.app (Over.mk h)).left ≫
        G.map (F.map (ChosenPullbacksAlong.fst h f)) ≫ G.map (F.map h) =
      ((postPullbackObjIso G (F.map f) (Over.mk (F.map h))).inv.left ≫
        G.map (postPullbackObjIso F f (Over.mk h)).inv.left) ≫
        G.map (F.map (ChosenPullbacksAlong.fst h f)) ≫ G.map (F.map h)
    rw [← Category.assoc, h1, Category.assoc, ← G.map_comp_assoc, hF1, ← Category.assoc, hG1]
  · dsimp [PullbackCone.mk]
    have hF1 := postPullbackObjIso_inv_left_fst F f (Over.mk h)
    have hG1 := postPullbackObjIso_inv_left_fst G (F.map f) (Over.mk (F.map h))
    dsimp only [Over.mk_hom] at hF1 hG1
    change ((postPullbackIso (F ⋙ G) f).inv.app (Over.mk h)).left ≫
        G.map (F.map (ChosenPullbacksAlong.fst h f)) =
      ((postPullbackObjIso G (F.map f) (Over.mk (F.map h))).inv.left ≫
        G.map (postPullbackObjIso F f (Over.mk h)).inv.left) ≫
        G.map (F.map (ChosenPullbacksAlong.fst h f))
    rw [h1, Category.assoc, ← G.map_comp, hF1, hG1]
  · dsimp [PullbackCone.mk]
    have hF2 := postPullbackObjIso_inv_left_snd F f (Over.mk h)
    have hG2 := postPullbackObjIso_inv_left_snd G (F.map f) (Over.mk (F.map h))
    dsimp only [Over.mk_hom] at hF2 hG2
    change ((postPullbackIso (F ⋙ G) f).inv.app (Over.mk h)).left ≫
        G.map (F.map (ChosenPullbacksAlong.snd h f)) =
      ((postPullbackObjIso G (F.map f) (Over.mk (F.map h))).inv.left ≫
        G.map (postPullbackObjIso F f (Over.mk h)).inv.left) ≫
        G.map (F.map (ChosenPullbacksAlong.snd h f))
    rw [h2, Category.assoc, ← G.map_comp, hF2, hG2]

/-- A finite-limit-preserving functor `F : C ⥤ D` preserves dependent products if `Over.post F`
maps every dependent product `(P, ev)` along `f` to a dependent product along `F.map f`. -/
@[expose]
def PreservesDepProd {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ChosenPullbacks C] [ChosenPullbacks D]
    (F : C ⥤ D) [PreservesFiniteLimits F] : Prop :=
  ∀ ⦃Y X : C⦄ (f : Y ⟶ X) (A : Over Y) (P : Over X)
    (ev : (ChosenPullbacksAlong.pullback f).obj P ⟶ A),
    IsDepProd f A P ev →
      IsDepProd (F.map f) ((Over.post F).obj A) ((Over.post F).obj P)
        ((postPullbackIso F f).inv.app P ≫ (Over.post F).map ev)

/-- Canonical pushforward comparison morphism
`pushforward f ⋙ Over.post F ⟶ Over.post F ⋙ pushforward (F.map f)`
for a finite-limit-preserving functor `F` between categories with pushforwards. -/
@[expose]
noncomputable def pushforwardComparison {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesFiniteLimits F]
    {Y X : C} (f : Y ⟶ X)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong (F.map f)]
    [ExponentiableMorphism f] [ExponentiableMorphism (F.map f)] :
    ExponentiableMorphism.pushforward f ⋙ Over.post F ⟶
      Over.post F ⋙ ExponentiableMorphism.pushforward (F.map f) :=
  mateEquiv (ExponentiableMorphism.pullbackPushforwardAdj f)
    (ExponentiableMorphism.pullbackPushforwardAdj (F.map f))
    (postPullbackIso F f).inv

/-- If `F` preserves dependent products, then `pushforwardComparison F f` is an isomorphism. -/
theorem isIso_pushforwardComparison_of_preservesDepProd
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ChosenPullbacks C] [ChosenPullbacks D]
    [∀ ⦃Y X : C⦄ (f : Y ⟶ X), ExponentiableMorphism f]
    [∀ ⦃Y X : D⦄ (f : Y ⟶ X), ExponentiableMorphism f]
    (F : C ⥤ D) [PreservesFiniteLimits F] (hF : PreservesDepProd F)
    {Y X : C} (f : Y ⟶ X) :
    IsIso (pushforwardComparison F f) := by
  have hApp : ∀ A : Over Y, IsIso ((pushforwardComparison F f).app A) := by
    intro A
    have hdp := hF f A ((ExponentiableMorphism.pushforward f).obj A)
      ((ExponentiableMorphism.ev f).app A) (isDepProd_pushforward f A)
    obtain ⟨invHom, hinv, _⟩ := hdp
      ((ExponentiableMorphism.pushforward (F.map f)).obj ((Over.post F).obj A))
      ((ExponentiableMorphism.ev (F.map f)).app ((Over.post F).obj A))
    have hcomp :
        (ChosenPullbacksAlong.pullback (F.map f)).map ((pushforwardComparison F f).app A) ≫
          (ExponentiableMorphism.ev (F.map f)).app ((Over.post F).obj A) =
        (postPullbackIso F f).inv.app ((ExponentiableMorphism.pushforward f).obj A) ≫
          (Over.post F).map ((ExponentiableMorphism.ev f).app A) := by
      simp [pushforwardComparison, ExponentiableMorphism.ev_def]
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · exact (hdp ((Over.post F).obj ((ExponentiableMorphism.pushforward f).obj A))
        ((postPullbackIso F f).inv.app ((ExponentiableMorphism.pushforward f).obj A) ≫
          (Over.post F).map ((ExponentiableMorphism.ev f).app A))).unique
        (by rw [Functor.map_comp, Category.assoc, hinv, hcomp])
        (by simp)
    · have hdp2 := isDepProd_pushforward (F.map f) ((Over.post F).obj A)
      exact (hdp2 ((ExponentiableMorphism.pushforward (F.map f)).obj ((Over.post F).obj A))
        ((ExponentiableMorphism.ev (F.map f)).app ((Over.post F).obj A))).unique
        (by rw [Functor.map_comp, Category.assoc, hcomp, hinv])
        (by simp)
  exact NatIso.isIso_of_isIso_app (pushforwardComparison F f)

/-- The identity functor preserves dependent products. -/
theorem preservesDepProd_id {C : Type u} [Category.{v} C] [ChosenPullbacks C] :
    PreservesDepProd (𝟭 C) := by
  intro Y X f A P ev hdp Z u
  have heq : (postPullbackIso (𝟭 C) f).inv.app P ≫ (Over.post (𝟭 C)).map ev = ev := by
    ext
    simp [postPullbackIso_id_inv_app_left]
  rw [heq]
  exact hdp Z u

/-- The composite of two dependent-product-preserving functors preserves dependent products. -/
theorem preservesDepProd_comp {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    [ChosenPullbacks C] [ChosenPullbacks D] [ChosenPullbacks E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (hF : PreservesDepProd F) (hG : PreservesDepProd G) :
    PreservesDepProd (F ⋙ G) := by
  intro Y X f A P ev hdp
  have h1 := hF f A P ev hdp
  have h2 := hG (F.map f) ((Over.post F).obj A) ((Over.post F).obj P)
    ((postPullbackIso F f).inv.app P ≫ (Over.post F).map ev) h1
  have heq :
      (postPullbackIso G (F.map f)).inv.app ((Over.post F).obj P) ≫
          (Over.post G).map ((postPullbackIso F f).inv.app P ≫ (Over.post F).map ev) =
        (postPullbackIso (F ⋙ G) f).inv.app P ≫ (Over.post (F ⋙ G)).map ev := by
    rw [Functor.map_comp, ← Category.assoc, ← postPullbackIso_comp_inv_app]
    rfl
  rw [heq] at h2
  exact h2

/-- Every equivalence functor preserves dependent products. -/
theorem preservesDepProd_of_isEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [ChosenPullbacks C] [ChosenPullbacks D]
    (F : C ⥤ D) [F.IsEquivalence] : PreservesDepProd F := by
  intro Y X f A P ev hdp Z' u
  let e : C ≌ D := F.asEquivalence
  let eX : Over X ≌ Over (F.obj X) := Over.postEquiv X e
  let Z : Over X := eX.inverse.obj Z'
  let isoZ : (Over.post F).obj Z ≅ Z' := eX.counitIso.app Z'
  let uPre : (ChosenPullbacksAlong.pullback f).obj Z ⟶ A :=
    (Over.post F).preimage
      ((postPullbackIso F f).hom.app Z ≫ (ChosenPullbacksAlong.pullback (F.map f)).map isoZ.hom ≫ u)
  obtain ⟨g₀, hg₀, huniq₀⟩ := hdp Z uPre
  refine ⟨isoZ.inv ≫ (Over.post F).map g₀, ?_, ?_⟩
  · dsimp only
    have hnat :
        (ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g₀) ≫
          (postPullbackIso F f).inv.app P =
        (postPullbackIso F f).inv.app Z ≫
          (Over.post F).map ((ChosenPullbacksAlong.pullback f).map g₀) :=
      (postPullbackIso F f).inv.naturality g₀
    rw [Functor.map_comp, Category.assoc, ← Category.assoc _ ((postPullbackIso F f).inv.app P),
      hnat, Category.assoc, ← Functor.map_comp, hg₀]
    dsimp only [uPre]
    rw [Functor.map_preimage, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · intro g hg
    let g' : Z ⟶ P := (Over.post F).preimage (isoZ.hom ≫ g)
    have hg' : (ChosenPullbacksAlong.pullback f).map g' ≫ ev = uPre := by
      apply (Over.post F).map_injective
      dsimp only [uPre]
      rw [Functor.map_preimage, Functor.map_comp]
      have hnat :
          (Over.post F).map ((ChosenPullbacksAlong.pullback f).map g') ≫
            (postPullbackIso F f).hom.app P =
          (postPullbackIso F f).hom.app Z ≫
            (ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g') :=
        (postPullbackIso F f).hom.naturality g'
      calc
        (Over.post F).map ((ChosenPullbacksAlong.pullback f).map g') ≫ (Over.post F).map ev
            = (postPullbackIso F f).hom.app Z ≫
                (ChosenPullbacksAlong.pullback (F.map f)).map ((Over.post F).map g') ≫
                (postPullbackIso F f).inv.app P ≫ (Over.post F).map ev := by
          rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app_assoc]
        _ = (postPullbackIso F f).hom.app Z ≫
              (ChosenPullbacksAlong.pullback (F.map f)).map isoZ.hom ≫
              (ChosenPullbacksAlong.pullback (F.map f)).map g ≫
              (postPullbackIso F f).inv.app P ≫ (Over.post F).map ev := by
          dsimp only [g']
          rw [Functor.map_preimage, Functor.map_comp, Category.assoc]
        _ = (postPullbackIso F f).hom.app Z ≫
              (ChosenPullbacksAlong.pullback (F.map f)).map isoZ.hom ≫ u := by
          rw [hg]
    have heq : g' = g₀ := huniq₀ g' hg'
    calc
      g = isoZ.inv ≫ isoZ.hom ≫ g := by rw [Iso.inv_hom_id_assoc]
      _ = isoZ.inv ≫ (Over.post F).map g' := by
        dsimp only [g']
        rw [Functor.map_preimage]
      _ = isoZ.inv ≫ (Over.post F).map g₀ := by rw [heq]

end DepProd

/-! ## LCCC Functors and LCCC Equivalences -/

/-- An LCCC functor (Definition 5.2.3) between locally Cartesian closed categories `C` and `D`
is a functor `C.Obj ⥤ D.Obj` that preserves finite limits and dependent products. -/
structure LCCFun (C : LCCC.{v₁, u₁}) (D : LCCC.{v₂, u₂}) where
  /-- Underlying functor between the base categories. -/
  toFunctor : C.Obj ⥤ D.Obj
  /-- Preservation of all finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits toFunctor
  /-- Preservation of dependent products along every morphism. -/
  preservesDepProd : @PreservesDepProd C.Obj _ D.Obj _ _ _ toFunctor preservesFiniteLimits

namespace LCCFun

/-- Finite-limit preservation instance for the underlying functor of an `LCCFun`. -/
instance instPreservesFiniteLimits {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (F : LCCFun C D) :
    PreservesFiniteLimits F.toFunctor :=
  F.preservesFiniteLimits

/-- Natural isomorphism `pushforward f ⋙ Over.post F ≅ Over.post F ⋙ pushforward (F.map f)`
for an LCCC functor `F`. -/
@[expose]
noncomputable def pushforwardIso {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (F : LCCFun C D)
    {Y X : C.Obj} (f : Y ⟶ X) :
    C.pushforward f ⋙ Over.post F.toFunctor ≅
      Over.post F.toFunctor ⋙ D.pushforward (F.toFunctor.map f) :=
  have : IsIso (pushforwardComparison F.toFunctor f) :=
    isIso_pushforwardComparison_of_preservesDepProd F.toFunctor F.preservesDepProd f
  asIso (pushforwardComparison F.toFunctor f)

/-- Identity LCCC functor on `C`. -/
@[expose]
def id (C : LCCC.{v, u}) : LCCFun C C where
  toFunctor := 𝟭 C.Obj
  preservesFiniteLimits := inferInstance
  preservesDepProd := preservesDepProd_id

/-- Composite of two LCCC functors. -/
@[expose]
def comp {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} {E : LCCC.{v₃, u₃}}
    (F : LCCFun C D) (G : LCCFun D E) : LCCFun C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  preservesFiniteLimits := inferInstance
  preservesDepProd := preservesDepProd_comp F.toFunctor G.toFunctor
    F.preservesDepProd G.preservesDepProd

/-- Construct an LCCC functor from any equivalence functor `F : C.Obj ⥤ D.Obj`. -/
@[expose]
def ofIsEquivalence {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}}
    (F : C.Obj ⥤ D.Obj) [F.IsEquivalence] : LCCFun C D where
  toFunctor := F
  preservesFiniteLimits := inferInstance
  preservesDepProd := preservesDepProd_of_isEquivalence F

/-- Construct an LCCC functor from a Mathlib equivalence `C.Obj ≌ D.Obj`. -/
@[expose]
def ofEquivalence {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}}
    (e : C.Obj ≌ D.Obj) : LCCFun C D :=
  ofIsEquivalence e.functor

/-- Category structure on `LCCFun C D` with natural transformations as morphisms. -/
instance instCategory (C : LCCC.{v₁, u₁}) (D : LCCC.{v₂, u₂}) :
    Category.{max u₁ v₂} (LCCFun C D) where
  Hom F G := F.toFunctor ⟶ G.toFunctor
  id F := 𝟙 F.toFunctor
  comp α β := α ≫ β

/-- Extensionality for morphisms in `LCCFun C D`. -/
@[ext]
theorem hom_ext {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} {F G : LCCFun C D}
    {α β : F ⟶ G} (h : ∀ X : C.Obj, α.app X = β.app X) : α = β :=
  NatTrans.ext (funext h)

/-- Componentwise identity in `LCCFun C D`. -/
@[simp]
theorem id_app {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (F : LCCFun C D) (X : C.Obj) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.toFunctor.obj X) :=
  rfl

/-- Componentwise composition in `LCCFun C D`. -/
@[simp]
theorem comp_app {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} {F G H : LCCFun C D}
    (α : F ⟶ G) (β : G ⟶ H) (X : C.Obj) :
    (α ≫ β).app X = α.app X ≫ β.app X :=
  rfl

/-- Forgetful functor from `LCCFun C D` to `C.Obj ⥤ D.Obj`. -/
@[expose]
def forget (C : LCCC.{v₁, u₁}) (D : LCCC.{v₂, u₂}) : LCCFun C D ⥤ (C.Obj ⥤ D.Obj) where
  obj F := F.toFunctor
  map α := α

/-- Lift a natural isomorphism `F.toFunctor ≅ G.toFunctor` to an isomorphism in `LCCFun C D`. -/
@[expose]
def isoMk {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} {F G : LCCFun C D}
    (e : F.toFunctor ≅ G.toFunctor) : F ≅ G where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Precomposition functor `LCCFun D E ⥤ LCCFun C E` induced by `F : LCCFun C D`. -/
@[expose]
def precompFunctor {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}}
    (F : LCCFun C D) (E : LCCC.{v₃, u₃}) : LCCFun D E ⥤ LCCFun C E where
  obj G := F.comp G
  map α := Functor.whiskerLeft F.toFunctor α
  map_id _ := Functor.whiskerLeft_id F.toFunctor
  map_comp _ _ := Functor.whiskerLeft_comp F.toFunctor _ _

/-- Postcomposition functor `LCCFun C D ⥤ LCCFun C E` induced by `G : LCCFun D E`. -/
@[expose]
def postcompFunctor (C : LCCC.{v₁, u₁}) {D : LCCC.{v₂, u₂}} {E : LCCC.{v₃, u₃}}
    (G : LCCFun D E) : LCCFun C D ⥤ LCCFun C E where
  obj F := F.comp G
  map α := Functor.whiskerRight α G.toFunctor
  map_id _ := Functor.whiskerRight_id G.toFunctor
  map_comp _ _ := Functor.whiskerRight_comp _ _ G.toFunctor

end LCCFun

/-- Category of LCCC functors and natural transformations from `C` to `D`. -/
abbrev LCCFunCat (C : LCCC.{v₁, u₁}) (D : LCCC.{v₂, u₂}) := LCCFun C D

/-- Equivalence between two locally Cartesian closed categories `C` and `D`. -/
structure LCCEquiv (C : LCCC.{v₁, u₁}) (D : LCCC.{v₂, u₂}) where
  /-- Forward LCCC functor from `C` to `D`. -/
  functor : LCCFun C D
  /-- Inverse LCCC functor from `D` to `C`. -/
  inverse : LCCFun D C
  /-- Natural isomorphism from `𝟭 C.Obj` to `functor ⋙ inverse`. -/
  unitIso : 𝟭 C.Obj ≅ functor.toFunctor ⋙ inverse.toFunctor
  /-- Natural isomorphism from `inverse ⋙ functor` to `𝟭 D.Obj`. -/
  counitIso : inverse.toFunctor ⋙ functor.toFunctor ≅ 𝟭 D.Obj
  /-- Triangle identity connecting `unitIso` and `counitIso`. -/
  functor_unitIso_comp :
    ∀ X : C.Obj,
      functor.toFunctor.map (unitIso.hom.app X) ≫
        counitIso.hom.app (functor.toFunctor.obj X) =
      𝟙 (functor.toFunctor.obj X) := by
    cat_disch

namespace LCCEquiv

/-- Underlying Mathlib categorical equivalence `C.Obj ≌ D.Obj`. -/
@[expose]
def toEquivalence {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (e : LCCEquiv C D) :
    C.Obj ≌ D.Obj where
  functor := e.functor.toFunctor
  inverse := e.inverse.toFunctor
  unitIso := e.unitIso
  counitIso := e.counitIso
  functor_unitIso_comp := e.functor_unitIso_comp

/-- Promote any Mathlib categorical equivalence `C.Obj ≌ D.Obj` to an `LCCEquiv C D`. -/
@[expose]
def ofEquivalence {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (e : C.Obj ≌ D.Obj) :
    LCCEquiv C D where
  functor := LCCFun.ofEquivalence e
  inverse := LCCFun.ofEquivalence e.symm
  unitIso := e.unitIso
  counitIso := e.counitIso
  functor_unitIso_comp := e.functor_unitIso_comp

/-- Reflexive LCCC equivalence on `C`. -/
@[expose]
def refl (C : LCCC.{v, u}) : LCCEquiv C C :=
  ofEquivalence CategoryTheory.Equivalence.refl

/-- Inverse of an LCCC equivalence. -/
@[expose]
def symm {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} (e : LCCEquiv C D) : LCCEquiv D C :=
  ofEquivalence e.toEquivalence.symm

/-- Composite of two LCCC equivalences. -/
@[expose]
def trans {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}} {E : LCCC.{v₃, u₃}}
    (e₁ : LCCEquiv C D) (e₂ : LCCEquiv D E) : LCCEquiv C E :=
  ofEquivalence (e₁.toEquivalence.trans e₂.toEquivalence)

/-- An LCCC equivalence `C ≃ D` induces an equivalence of LCCC functor categories
`LCCFunCat D E ≌ LCCFunCat C E` by precomposition. -/
@[expose]
def precompEquiv {C : LCCC.{v₁, u₁}} {D : LCCC.{v₂, u₂}}
    (e : LCCEquiv C D) (E : LCCC.{v₃, u₃}) :
    LCCFunCat D E ≌ LCCFunCat C E where
  functor := LCCFun.precompFunctor e.functor E
  inverse := LCCFun.precompFunctor e.inverse E
  unitIso := NatIso.ofComponents
    (fun G ↦ LCCFun.isoMk
      (NatIso.ofComponents (fun X ↦ G.toFunctor.mapIso (e.counitIso.symm.app X))
        (fun f ↦ by
          dsimp [LCCFun.precompFunctor, LCCFun.comp]
          rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
          exact congrArg G.toFunctor.map (e.counitIso.inv.naturality f))))
    (fun {G₁ G₂} α ↦ LCCFun.hom_ext fun X ↦ (α.naturality (e.counitIso.inv.app X)).symm)
  counitIso := NatIso.ofComponents
    (fun F ↦ LCCFun.isoMk
      (NatIso.ofComponents (fun X ↦ F.toFunctor.mapIso (e.unitIso.symm.app X))
        (fun f ↦ by
          dsimp [LCCFun.precompFunctor, LCCFun.comp]
          rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
          exact congrArg F.toFunctor.map (e.unitIso.inv.naturality f))))
    (fun {F₁ F₂} α ↦ LCCFun.hom_ext fun X ↦ (α.naturality (e.unitIso.inv.app X)).symm)
  functor_unitIso_comp G := LCCFun.hom_ext fun X ↦ by
    change G.toFunctor.map (e.counitIso.inv.app (e.functor.toFunctor.obj X)) ≫
        G.toFunctor.map (e.functor.toFunctor.map (e.unitIso.inv.app X)) =
      𝟙 (G.toFunctor.obj (e.functor.toFunctor.obj X))
    have hc : e.counitIso.inv.app (e.functor.toFunctor.obj X) ≫
        e.functor.toFunctor.map (e.unitIso.inv.app X) = 𝟙 _ :=
      e.toEquivalence.counitInv_functor_comp X
    rw [← G.toFunctor.map_comp, hc, G.toFunctor.map_id]
    rfl

end LCCEquiv

/-! ## Pseudo-Indexed Categories and Categorical Hyperdoctrines -/

/-- A pseudo `C`-indexed category (Definition 5.2.4) over a Mathlib category `C`.
Each object `a : C` has a fiber category `fib a`, and each morphism `f : a ⟶ b`
has a contravariant reindexing functor `reindex f : fib b ⥤ fib a`. -/
structure IndexedCategory (C : Type u) [Category.{v} C] :
    Type (max u v (u' + 1) (v' + 1)) where
  /-- Fiber object type over each `a : C`. -/
  fib : C → Type u'
  /-- Mathlib category structure on each fiber `fib a`. -/
  cat : ∀ a : C, Category.{v'} (fib a)
  /-- Reindexing functor `f^* : fib b ⥤ fib a` for each morphism `f : a ⟶ b`. -/
  reindex : ∀ ⦃a b : C⦄, (a ⟶ b) → (fib b ⥤ fib a)
  /-- Identity coherence isomorphism `(𝟙 a)^* ≅ 𝟭 (fib a)`. -/
  idIso : ∀ a : C, reindex (𝟙 a) ≅ 𝟭 (fib a)
  /-- Composition coherence isomorphism `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
  compIso : ∀ ⦃a b c : C⦄ (f : a ⟶ b) (g : b ⟶ c),
    reindex (f ≫ g) ≅ reindex g ⋙ reindex f

namespace IndexedCategory

/-- Category instance on each fiber `P.fib a` of an indexed category `P`. -/
instance instCategoryFib {C : Type u} [Category.{v} C]
    (P : IndexedCategory.{v, u, v', u'} C) (a : C) : Category.{v'} (P.fib a) :=
  P.cat a

end IndexedCategory

/-- Self-indexing of a category `C` with chosen pullbacks (Remark 5.2.2).
The fiber over `a : C` is `Over a`, and reindexing along `f` is `ChosenPullbacksAlong.pullback f`.
-/
@[expose]
def selfIndexed (C : Type u) [Category.{v} C] [ChosenPullbacks C] :
    IndexedCategory.{v, u, v, max u v} C where
  fib a := Over a
  cat _ := inferInstance
  reindex _ _ f := ChosenPullbacksAlong.pullback f
  idIso a := ChosenPullbacksAlong.pullbackId a
  compIso _ _ _ f g := ChosenPullbacksAlong.pullbackComp f g

/-- A categorical hyperdoctrine over `C` (Definition 5.2.5, distinct from PaperLib's posetal
`Hyperdoctrine`): a `C`-indexed category with Cartesian closed fibers, exponential-preserving
reindexing, adjoint triples `Σ_f ⊣ f^* ⊣ Π_f`, and Beck–Chevalley natural isomorphisms. -/
structure CatHyperdoctrine {C : Type u} [Category.{v} C]
    (P : IndexedCategory.{v, u, v', u'} C) where
  /-- Cartesian monoidal structure on each fiber `P.fib a`. -/
  cartesian : ∀ a : C, CartesianMonoidalCategory (P.fib a)
  /-- Cartesian closed structure on each fiber `P.fib a`. -/
  closed : ∀ a : C, @MonoidalClosed (P.fib a) _ (cartesian a).toMonoidalCategory
  /-- Preservation of binary products by every reindexing functor `P.reindex f`. -/
  preservesBinProd : ∀ ⦃a b : C⦄ (f : a ⟶ b),
    PreservesLimitsOfShape (Discrete WalkingPair) (P.reindex f)
  /-- Preservation of exponentials by every reindexing functor `P.reindex f`. -/
  preservesExp : ∀ ⦃a b : C⦄ (f : a ⟶ b),
    @MonoidalClosedFunctor _ _ _ _ (cartesian b) (cartesian a) (P.reindex f)
      (closed b) (closed a) (preservesBinProd f)
  /-- Left adjoint functor `Σ_f : P.fib a ⥤ P.fib b` for each morphism `f : a ⟶ b`. -/
  sigma : ∀ ⦃a b : C⦄, (a ⟶ b) → (P.fib a ⥤ P.fib b)
  /-- Adjunction `Σ_f ⊣ f^*`. -/
  sigmaAdj : ∀ ⦃a b : C⦄ (f : a ⟶ b), sigma f ⊣ P.reindex f
  /-- Right adjoint functor `Π_f : P.fib a ⥤ P.fib b` for each morphism `f : a ⟶ b`. -/
  pi : ∀ ⦃a b : C⦄, (a ⟶ b) → (P.fib a ⥤ P.fib b)
  /-- Adjunction `f^* ⊣ Π_f`. -/
  piAdj : ∀ ⦃a b : C⦄ (f : a ⟶ b), P.reindex f ⊣ pi f
  /-- Beck–Chevalley natural isomorphism `t^* ⋙ Σ_l ≅ Σ_r ⋙ b^*` for every pullback square. -/
  beck : ∀ ⦃W X Y Z : C⦄ {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z},
    IsPullback t l r b → (P.reindex t ⋙ sigma l ≅ sigma r ⋙ P.reindex b)

namespace CatHyperdoctrine

/-- Adjoint triple `Σ_f ⊣ f^* ⊣ Π_f` of a categorical hyperdoctrine `H` along `f`. -/
@[expose]
def adjointTriple {C : Type u} [Category.{v} C] {P : IndexedCategory.{v, u, v', u'} C}
    (H : CatHyperdoctrine P) {a b : C} (f : a ⟶ b) :
    Adjunction.Triple (H.sigma f) (P.reindex f) (H.pi f) where
  adj₁ := H.sigmaAdj f
  adj₂ := H.piAdj f

end CatHyperdoctrine

/-! ## Frobenius Reciprocity Helpers -/

section Frobenius

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
variable [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
variable [MonoidalClosed C] [MonoidalClosed D]

/-- Frobenius reciprocity equivalence: for an adjunction `h : L ⊣ F` between Cartesian closed
categories, `frobeniusMorphism F h A` is an isomorphism if and only if `expComparison F A`
is an isomorphism. -/
theorem frobeniusIffExpComparison {L : D ⥤ C} {F : C ⥤ D} (h : L ⊣ F)
    [PreservesLimitsOfShape (Discrete WalkingPair) F] (A : C) :
    IsIso (frobeniusMorphism F h A) ↔ IsIso (expComparison F A) :=
  ⟨fun _ ↦ expComparison_iso_of_frobeniusMorphism_iso F h A,
    fun _ ↦ frobeniusMorphism_iso_of_expComparison_iso F h A⟩

/-- A right adjoint `F` with `h : L ⊣ F` between Cartesian closed categories preserves
exponentials if and only if every `frobeniusMorphism F h A` is an isomorphism. -/
theorem frobeniusIffMonoidalClosedFunctor {L : D ⥤ C} {F : C ⥤ D} (h : L ⊣ F)
    [PreservesLimitsOfShape (Discrete WalkingPair) F] :
    (∀ A : C, IsIso (frobeniusMorphism F h A)) ↔ MonoidalClosedFunctor F :=
  ⟨fun hf ↦ ⟨fun A ↦ (frobeniusIffExpComparison h A).mp (hf A)⟩,
    fun _ A ↦ (frobeniusIffExpComparison h A).mpr inferInstance⟩

/-- If every `frobeniusMorphism F h A` is an isomorphism for `h : L ⊣ F`, then `F` is a
`MonoidalClosedFunctor`. -/
theorem rightAdjointPreservesExponentials {L : D ⥤ C} {F : C ⥤ D} (h : L ⊣ F)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (hf : ∀ A : C, IsIso (frobeniusMorphism F h A)) :
    MonoidalClosedFunctor F :=
  (frobeniusIffMonoidalClosedFunctor h).mp hf

/-- Natural Frobenius isomorphism `tensorLeft (F.obj A) ⋙ L ≅ L ⋙ tensorLeft A`
from an invertible Frobenius morphism. -/
@[expose]
noncomputable def frobeniusIso {L : D ⥤ C} {F : C ⥤ D} (h : L ⊣ F) (A : C)
    [IsIso (frobeniusMorphism F h A)] :
    tensorLeft (F.obj A) ⋙ L ≅ L ⋙ tensorLeft A :=
  asIso (frobeniusMorphism F h A)

/-- Natural exponential comparison isomorphism `ihom A ⋙ F ≅ F ⋙ ihom (F.obj A)`
for a `MonoidalClosedFunctor F`. -/
@[expose]
noncomputable def expComparisonIso (F : C ⥤ D)
    [PreservesLimitsOfShape (Discrete WalkingPair) F] [MonoidalClosedFunctor F] (A : C) :
    ihom A ⋙ F ≅ F ⋙ ihom (F.obj A) :=
  asIso (expComparison F A)

end Frobenius

section SliceFrobenius

/-- In any category with chosen pullbacks, the Frobenius morphism for
`Over.map f ⊣ ChosenPullbacksAlong.pullback f` is a natural isomorphism. -/
theorem isIso_frobeniusMorphism_pullback {C : Type u} [Category.{v} C] [ChosenPullbacks C]
    {Y X : C} (f : Y ⟶ X) (A : Over X) :
    @IsIso _ _ _ _
      (@frobeniusMorphism (Over X) _ (Over Y) _
        (ChosenPullbacksAlong.cartesianMonoidalCategoryOver X)
        (ChosenPullbacksAlong.cartesianMonoidalCategoryOver Y)
        (ChosenPullbacksAlong.pullback f) (Over.map f)
        (ChosenPullbacksAlong.mapPullbackAdj f) A) := by
  let _ : CartesianMonoidalCategory (Over X) :=
    ChosenPullbacksAlong.cartesianMonoidalCategoryOver X
  let _ : CartesianMonoidalCategory (Over Y) :=
    ChosenPullbacksAlong.cartesianMonoidalCategoryOver Y
  have hApp : ∀ B : Over Y,
      IsIso ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
        (ChosenPullbacksAlong.mapPullbackAdj f) A).app B) := by
    intro B
    rcases A with ⟨_, ⟨⟨⟩⟩, hA⟩
    rcases B with ⟨_, ⟨⟨⟩⟩, hB⟩
    let P₁ : Over X := (Over.map f).obj ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA) ⊗
      Over.mk hB)
    let P₂ : Over X := Over.mk hA ⊗ (Over.map f).obj (Over.mk hB)
    let innerLift : P₂.left ⟶ ChosenPullbacksAlong.pullbackObj hA f :=
      ChosenPullbacksAlong.lift
        (ChosenPullbacksAlong.fst hA (hB ≫ f))
        (ChosenPullbacksAlong.snd hA (hB ≫ f) ≫ hB)
        (by rw [Category.assoc, ChosenPullbacksAlong.condition])
    let invLeft : P₂.left ⟶ P₁.left :=
      ChosenPullbacksAlong.lift innerLift (ChosenPullbacksAlong.snd hA (hB ≫ f))
        (ChosenPullbacksAlong.lift_snd _ _ _)
    have hInvLeftFst : invLeft ≫
        ChosenPullbacksAlong.fst ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB =
        innerLift :=
      ChosenPullbacksAlong.lift_fst _ _ _
    have hInvLeftSnd : invLeft ≫
        ChosenPullbacksAlong.snd ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB =
        ChosenPullbacksAlong.snd hA (hB ≫ f) :=
      ChosenPullbacksAlong.lift_snd _ _ _
    let invHom : P₂ ⟶ P₁ := Over.homMk invLeft (by
      change invLeft ≫
          (ChosenPullbacksAlong.snd ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB ≫
            hB) ≫ f =
        ChosenPullbacksAlong.snd hA (hB ≫ f) ≫ hB ≫ f
      rw [Category.assoc, ← Category.assoc invLeft, hInvLeftSnd])
    have hFst : ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
        (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
        ChosenPullbacksAlong.fst hA (hB ≫ f) =
        ChosenPullbacksAlong.fst ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB ≫
          ChosenPullbacksAlong.fst hA f := by
      simp only [frobeniusMorphism, NatTrans.comp_app, Functor.whiskerLeft_app,
        curriedTensor_map_app, CartesianMonoidalCategory.prodComparisonNatTrans_app,
        Over.comp_left, Category.assoc]
      have hwh := ChosenPullbacksAlong.Over.whiskerRight_left_fst
        (R := (Over.map f).obj (Over.mk hB))
        ((ChosenPullbacksAlong.mapPullbackAdj f).counit.app (Over.mk hA))
      dsimp only [Over.map_obj_hom, Over.mk_hom, Functor.id_obj] at hwh
      rw [hwh, ← Category.assoc]
      have h1 := congrArg CommaMorphism.left
        (CartesianMonoidalCategory.prodComparison_fst (Over.map f)
          ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)) (Over.mk hB))
      simpa [ChosenPullbacksAlong.Over.fst_eq_fst', ChosenPullbacksAlong.fst'_left] using
        congrArg (· ≫ ChosenPullbacksAlong.fst hA f) h1
    have hSnd : ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
        (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
        ChosenPullbacksAlong.snd hA (hB ≫ f) =
        ChosenPullbacksAlong.snd ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB := by
      simp only [frobeniusMorphism, NatTrans.comp_app, Functor.whiskerLeft_app,
        curriedTensor_map_app, CartesianMonoidalCategory.prodComparisonNatTrans_app,
        Over.comp_left, Category.assoc]
      have hwh := ChosenPullbacksAlong.Over.whiskerRight_left_snd
        (R := (Over.map f).obj (Over.mk hB))
        ((ChosenPullbacksAlong.mapPullbackAdj f).counit.app (Over.mk hA))
      dsimp only [Over.map_obj_hom, Over.mk_hom, Functor.id_obj] at hwh
      rw [hwh]
      have h2 := congrArg CommaMorphism.left
        (CartesianMonoidalCategory.prodComparison_snd (Over.map f)
          ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)) (Over.mk hB))
      simpa [ChosenPullbacksAlong.Over.snd_eq_snd', ChosenPullbacksAlong.snd'_left] using h2
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · ext
      apply ChosenPullbacksAlong.hom_ext
        ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB
      · apply ChosenPullbacksAlong.hom_ext hA f
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          change ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
              (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
              invLeft ≫
              ChosenPullbacksAlong.fst ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB ≫
              ChosenPullbacksAlong.fst hA f = _
          rw [← Category.assoc invLeft, hInvLeftFst]
          change _ ≫ innerLift ≫ ChosenPullbacksAlong.fst hA f = _
          have hif : innerLift ≫ ChosenPullbacksAlong.fst hA f =
              ChosenPullbacksAlong.fst hA (hB ≫ f) :=
            ChosenPullbacksAlong.lift_fst _ _ _
          rw [hif, hFst]
        · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
          change ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
              (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
              invLeft ≫
              ChosenPullbacksAlong.fst ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB ≫
              ChosenPullbacksAlong.snd hA f = _
          rw [← Category.assoc invLeft, hInvLeftFst]
          change _ ≫ innerLift ≫ ChosenPullbacksAlong.snd hA f = _
          have his : innerLift ≫ ChosenPullbacksAlong.snd hA f =
              ChosenPullbacksAlong.snd hA (hB ≫ f) ≫ hB :=
            ChosenPullbacksAlong.lift_snd _ _ _
          rw [his, ← Category.assoc, hSnd]
          exact ChosenPullbacksAlong.condition.symm
      · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        change ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
            (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
            invLeft ≫
            ChosenPullbacksAlong.snd ((ChosenPullbacksAlong.pullback f).obj (Over.mk hA)).hom hB = _
        rw [hInvLeftSnd, hSnd]
    · ext
      apply ChosenPullbacksAlong.hom_ext hA (hB ≫ f)
      · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        change invLeft ≫ ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
            (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
            ChosenPullbacksAlong.fst hA (hB ≫ f) = _
        rw [hFst, ← Category.assoc, hInvLeftFst]
        exact ChosenPullbacksAlong.lift_fst _ _ _
      · simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp]
        change invLeft ≫ ((frobeniusMorphism (ChosenPullbacksAlong.pullback f)
            (ChosenPullbacksAlong.mapPullbackAdj f) (Over.mk hA)).app (Over.mk hB)).left ≫
            ChosenPullbacksAlong.snd hA (hB ≫ f) = _
        rw [hSnd, hInvLeftSnd]
  exact NatIso.isIso_of_isIso_app
    (frobeniusMorphism (ChosenPullbacksAlong.pullback f)
      (ChosenPullbacksAlong.mapPullbackAdj f) A)

/-- In any `LCCC`, every pullback functor `C.pullback f` is a `MonoidalClosedFunctor`
(preserves slice exponentials). -/
theorem monoidalClosedFunctor_pullback (C : LCCC.{v, u}) {Y X : C.Obj} (f : Y ⟶ X) :
    have : PreservesLimitsOfShape (Discrete WalkingPair) (C.pullback f) :=
      have : PreservesLimitsOfSize.{0, 0} (C.pullback f) :=
        (ChosenPullbacksAlong.mapPullbackAdj f).rightAdjoint_preservesLimits
      inferInstance
    @MonoidalClosedFunctor (Over X) _ (Over Y) _
      (C.overCartesianMonoidal X) (C.overCartesianMonoidal Y)
      (C.pullback f) (C.overMonoidalClosed X) (C.overMonoidalClosed Y) _ := by
  let _ : CartesianMonoidalCategory (Over X) := C.overCartesianMonoidal X
  let _ : CartesianMonoidalCategory (Over Y) := C.overCartesianMonoidal Y
  let _ : MonoidalClosed (Over X) := C.overMonoidalClosed X
  let _ : MonoidalClosed (Over Y) := C.overMonoidalClosed Y
  have : PreservesLimitsOfSize.{0, 0} (C.pullback f) :=
    (ChosenPullbacksAlong.mapPullbackAdj f).rightAdjoint_preservesLimits
  exact rightAdjointPreservesExponentials (ChosenPullbacksAlong.mapPullbackAdj f)
    (fun A ↦ isIso_frobeniusMorphism_pullback f A)

end SliceFrobenius

end Papers.bonilla_nadal_2021
