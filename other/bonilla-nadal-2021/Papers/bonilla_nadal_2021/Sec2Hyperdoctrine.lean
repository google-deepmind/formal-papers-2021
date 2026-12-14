/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
public import Papers.bonilla_nadal_2021.LCCC

/-!
# Section 5.2: Reflective Subcategories, Slices, and the Hyperdoctrine Characterization

This module formalizes the Section 5.2 results of Chapter 5 of Pedro Bonilla Nadal,
*Dependent Typing through Closed Cartesian Categories* (UAM, 2021), on top of Mathlib
`CategoryTheory` and `PaperLib`:

- Proposition 5.2.1: limit creation, limit preservation, limit reflection, and colimit
  existence for reflective subcategories.
- Theorem 5.2.2 (Freyd Prop. 1.31 / Day's theorem): a reflector preserves binary products
  if and only if the essential image is an exponential ideal.
- Corollary 5.2.2.1: `Over.forget b` creates, preserves, and reflects colimits, creates and
  preserves connected limits (in particular pullbacks and equalizers), and preserves and
  reflects monomorphisms.
- Proposition 5.2.2: `Over.forget b ⊣ Over.star b`, `Over.forget b ⊣ toOver b`, and the
  iterated slice equivalence `Over (Over.mk f) ≌ Over a`.
- Proposition 5.2.3 (Freyd Prop. 1.34): in a Cartesian closed category with chosen pullbacks,
  `toOver b ⊣ Over.sections b` (and `Over.star b ⊣ Over.sections b`), plus the converse
  `a^b := R (toOver b a)`.
- Definition 5.2.6 (`IndexedEquivalence` and hyperdoctrine transport) and Theorem 5.2.1
  (`thm521_lcc_iff_hyperdoctrine`: local Cartesian closure holds if and only if self-indexing
  forms a categorical hyperdoctrine).

## References

- P. Bonilla Nadal, *Dependent Typing through Closed Cartesian Categories*, Master's Thesis,
  Universidad Autónoma de Madrid, 2021, Chapter 5, §5.2.
- R. A. G. Seely, *Locally cartesian closed categories and type theory*,
  Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48.
-/

public section

universe w w' v u v₁ u₁ v₂ u₂ v₃ u₃ v'

namespace Papers.bonilla_nadal_2021

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalClosed

/-! ## Proposition 5.2.1: Limits and Colimits in Reflective Subcategories -/

section Prop521

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (i : D ⥤ C) [Reflective i]

/-- Proposition 5.2.1 (limit creation): a reflective inclusion `i : D ⥤ C` creates limits. -/
@[expose, instance_reducible]
noncomputable def prop521CreatesLimits : CreatesLimitsOfSize.{w', w} i :=
  monadicCreatesLimits.{w', w} i

/-- Proposition 5.2.1 (limit lifting): if `F ⋙ i` has a limit in `C`, then `F` has a limit
in `D`. -/
theorem prop521_hasLimit {J : Type w} [Category.{w'} J] (F : J ⥤ D) [HasLimit (F ⋙ i)] :
    HasLimit F :=
  hasLimit_of_reflective F i

/-- Proposition 5.2.1 (limits of shape `J`): if `C` has limits of shape `J`, then `D` has
limits of shape `J`. -/
theorem prop521_hasLimitsOfShape (i : D ⥤ C) [Reflective i]
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J D :=
  hasLimitsOfShape_of_reflective i

/-- Proposition 5.2.1 (all limits): if `C` has limits of size `(w', w)`, then `D` has limits
of size `(w', w)`. -/
theorem prop521_hasLimits (i : D ⥤ C) [Reflective i] [HasLimitsOfSize.{w', w} C] :
    HasLimitsOfSize.{w', w} D :=
  hasLimits_of_reflective i

/-- Proposition 5.2.1 (limit preservation): a reflective inclusion `i : D ⥤ C` preserves
limits. -/
theorem prop521_preservesLimits : PreservesLimitsOfSize.{w', w} i :=
  (reflectorAdjunction i).rightAdjoint_preservesLimits

/-- Proposition 5.2.1 (limit reflection): a reflective inclusion `i : D ⥤ C` reflects limits. -/
theorem prop521_reflectsLimits : ReflectsLimitsOfSize.{w', w} i :=
  let _ : CreatesLimitsOfSize.{w', w} i := prop521CreatesLimits.{w, w'} i
  inferInstance

/-- Proposition 5.2.1 (colimits of shape `J`): if `C` has colimits of shape `J`, then `D` has
colimits of shape `J`. -/
theorem prop521_hasColimitsOfShape (i : D ⥤ C) [Reflective i]
    (J : Type w) [Category.{w'} J] [HasColimitsOfShape J C] :
    HasColimitsOfShape J D :=
  hasColimitsOfShape_of_reflective i

/-- Proposition 5.2.1 (all colimits): if `C` has colimits of size `(w', w)`, then `D` has
colimits of size `(w', w)`. -/
theorem prop521_hasColimits (i : D ⥤ C) [Reflective i] [HasColimitsOfSize.{w', w} C] :
    HasColimitsOfSize.{w', w} D :=
  hasColimits_of_reflective i

/-- Proposition 5.2.1 (reflector colimits): the reflector `reflector i` preserves colimits. -/
theorem prop521_reflector_preservesColimits :
    PreservesColimitsOfSize.{w', w} (reflector i) :=
  (reflectorAdjunction i).leftAdjoint_preservesColimits

end Prop521

/-! ## Theorem 5.2.2 (Freyd Prop. 1.31 / Day's Theorem) -/

section Thm522

variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v} D]
variable (i : D ⥤ C) [Reflective i]
variable [CartesianMonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

/-- Theorem 5.2.2 (Freyd Prop. 1.31 / Day's theorem): in a Cartesian closed category `C`,
a reflector `reflector i` preserves binary products if and only if `i` is an exponential ideal. -/
theorem thm522_preservesBinaryProducts_iff_exponentialIdeal
    [CartesianMonoidalCategory D] :
    PreservesLimitsOfShape (Discrete WalkingPair) (reflector i) ↔ ExponentialIdeal i :=
  ⟨fun _ ↦ exponentialIdeal_of_preservesBinaryProducts i,
    fun _ ↦ preservesBinaryProducts_of_exponentialIdeal i⟩

/-- Theorem 5.2.2 (explicit exponential form): `reflector i` preserves binary products if and
only if `(ihom a).obj (i.obj b)` lies in the essential image of `i` for all `b : D` and `a : C`. -/
theorem thm522_preservesBinaryProducts_iff_forall_essImage
    [CartesianMonoidalCategory D] :
    PreservesLimitsOfShape (Discrete WalkingPair) (reflector i) ↔
      ∀ (b : D) (a : C), i.essImage ((ihom a).obj (i.obj b)) := by
  rw [thm522_preservesBinaryProducts_iff_exponentialIdeal i]
  exact ⟨fun _ b a ↦ ExponentialIdeal.exp_closed (i.obj_mem_essImage b) a,
    fun h ↦ ExponentialIdeal.mk' i h⟩

/-- Theorem 5.2.2 (finite products): if a reflective subcategory `i` is an exponential ideal,
then `reflector i` preserves all finite products. -/
theorem thm522_preservesFiniteProducts_of_exponentialIdeal
    [CartesianMonoidalCategory D] [ExponentialIdeal i] :
    PreservesFiniteProducts (reflector i) :=
  PreservesFiniteProducts.of_exponentialIdeal i

/-- Theorem 5.2.2 (Cartesian closure of reflective exponential ideals): if `i : D ⥤ C` is
reflective and an exponential ideal, then `D` is Cartesian closed. -/
@[expose, instance_reducible]
noncomputable def thm522CartesianClosedOfReflective
    [CartesianMonoidalCategory D] [ExponentialIdeal i] : MonoidalClosed D :=
  cartesianClosedOfReflective i

end Thm522

/-! ## Corollary 5.2.2.1: Properties of `Over.forget b` -/

section Cor5221

variable {C : Type u} [Category.{v} C] (b : C)

/-- Corollary 5.2.2.1 (colimit creation): `Over.forget b : Over b ⥤ C` creates all colimits. -/
@[expose, instance_reducible]
noncomputable def cor5221CreatesColimits : CreatesColimitsOfSize.{w', w} (Over.forget b) :=
  Over.createsColimitsOfSize

/-- Corollary 5.2.2.1 (colimit preservation): if `C` has colimits of shape `J`, then
`Over.forget b` preserves colimits of shape `J`. -/
theorem cor5221_preservesColimitsOfShape (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (Over.forget b) :=
  inferInstance

/-- Corollary 5.2.2.1 (colimit reflection): `Over.forget b` reflects all colimits. -/
theorem cor5221_reflectsColimits : ReflectsColimitsOfSize.{w', w} (Over.forget b) :=
  inferInstance

/-- Corollary 5.2.2.1 (connected limit creation): `Over.forget b` creates every connected
limit. -/
@[expose, instance_reducible]
noncomputable def cor5221CreatesConnectedLimits (J : Type w) [Category.{w'} J] [IsConnected J] :
    CreatesLimitsOfShape J (Over.forget b) :=
  Over.createsLimitsOfShapeForgetOfIsConnected

/-- Corollary 5.2.2.1 (connected limit preservation): `Over.forget b` preserves every connected
limit. -/
theorem cor5221_preservesConnectedLimits (J : Type w) [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J (Over.forget b) :=
  Over.preservesLimitsOfShape_forget_of_isConnected

/-- Corollary 5.2.2.1 (pullback creation): `Over.forget b` creates pullbacks. -/
@[expose, instance_reducible]
noncomputable def cor5221CreatesPullbacks :
    CreatesLimitsOfShape WalkingCospan (Over.forget b) :=
  cor5221CreatesConnectedLimits b WalkingCospan

/-- Corollary 5.2.2.1 (pullback preservation): `Over.forget b` preserves pullbacks. -/
theorem cor5221_preservesPullbacks : PreservesLimitsOfShape WalkingCospan (Over.forget b) :=
  cor5221_preservesConnectedLimits b WalkingCospan

/-- Corollary 5.2.2.1 (equalizer creation): `Over.forget b` creates equalizers. -/
@[expose, instance_reducible]
noncomputable def cor5221CreatesEqualizers :
    CreatesLimitsOfShape WalkingParallelPair (Over.forget b) :=
  cor5221CreatesConnectedLimits b WalkingParallelPair

/-- Corollary 5.2.2.1 (equalizer preservation): `Over.forget b` preserves equalizers. -/
theorem cor5221_preservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair (Over.forget b) :=
  cor5221_preservesConnectedLimits b WalkingParallelPair

/-- Corollary 5.2.2.1 (monomorphisms): a morphism `u` in `Over b` is a monomorphism if and
only if its underlying morphism `u.left` in `C` is a monomorphism. -/
theorem cor5221_mono_iff {X Y : Over b} (u : X ⟶ Y) : Mono u ↔ Mono u.left := by
  constructor
  · intro _
    constructor
    intro Z g₁ g₂ hg
    have hw : g₁ ≫ X.hom = g₂ ≫ X.hom := by
      rw [← Over.w u, ← Category.assoc, hg, Category.assoc]
    let Z' : Over b := Over.mk (g₁ ≫ X.hom)
    let f₁ : Z' ⟶ X := Over.homMk g₁ rfl
    let f₂ : Z' ⟶ X := Over.homMk g₂ hw.symm
    have hcomp : f₁ ≫ u = f₂ ≫ u := by
      ext
      exact hg
    exact congrArg CommaMorphism.left (cancel_mono u |>.mp hcomp)
  · intro _
    exact (Over.forget b).mono_of_mono_map (f := u) (by simpa using ‹Mono u.left›)

end Cor5221

/-! ## Proposition 5.2.2: `Over.forget b ⊣ Over.star b` and Iterated Slices -/

section Prop522

variable {C : Type u} [Category.{v} C]

/-- Proposition 5.2.2 (`Over.forget b ⊣ Over.star b`): in a category with binary products,
`Over.star b` is right adjoint to `Over.forget b`. -/
@[expose]
noncomputable def prop522ForgetAdjStar [HasBinaryProducts C] (b : C) :
    Over.forget b ⊣ Over.star b :=
  Over.forgetAdjStar b

/-- Proposition 5.2.2 (computable variant): in a Cartesian monoidal category `C`,
`toOver b` is right adjoint to `Over.forget b`. -/
@[expose]
def prop522ForgetAdjToOver [CartesianMonoidalCategory C] (b : C) :
    Over.forget b ⊣ toOver b :=
  forgetAdjToOver b

/-- Natural isomorphism `Over.star b ≅ toOver b` between the two right adjoints of
`Over.forget b`. -/
@[expose]
noncomputable def starIsoToOver [HasBinaryProducts C] [CartesianMonoidalCategory C] (b : C) :
    Over.star b ≅ toOver b :=
  (Over.forgetAdjStar b).rightAdjointUniq (forgetAdjToOver b)

/-- Proposition 5.2.2 (iterated slice equivalence): for every morphism `f : a ⟶ b`,
the iterated slice `Over (Over.mk f)` is equivalent to `Over a`. -/
@[expose]
def prop522IteratedSliceEquiv {a b : C} (f : a ⟶ b) : Over (Over.mk f) ≌ Over a :=
  (Over.mk f).iteratedSliceEquiv

/-- Proposition 5.2.2 (pullback identification): under the iterated slice equivalence,
`toOver (Over.mk f)` identifies with `ChosenPullbacksAlong.pullback f`. -/
@[expose]
def prop522ToOverIteratedSliceIsoPullback [ChosenPullbacks C] {a b : C} (f : a ⟶ b) :
    @toOver (Over b) _ (ChosenPullbacksAlong.cartesianMonoidalCategoryOver b) (Over.mk f) ⋙
        (Over.mk f).iteratedSliceForward ≅
      ChosenPullbacksAlong.pullback f :=
  toOverIteratedSliceForwardIsoPullback f

end Prop522

/-! ## Proposition 5.2.3 (Freyd Prop. 1.34) and Converse -/

section Prop523

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Proposition 5.2.3 (Freyd Prop. 1.34): if `b : C` is a `Closed` object and pullbacks along
`curryRightUnitorHom b` exist, then `toOver b` has right adjoint `Over.sections b`. -/
@[expose]
def prop523ToOverSectionsAdj (b : C) [Closed b]
    [ChosenPullbacksAlong (curryRightUnitorHom b)] :
    toOver b ⊣ Over.sections b :=
  Over.toOverSectionsAdj b

/-- Proposition 5.2.3 (`Over.star b` form): when `C` also has binary products,
`Over.star b` has right adjoint `Over.sections b`. -/
@[expose]
noncomputable def prop523StarSectionsAdj [HasBinaryProducts C] (b : C) [Closed b]
    [ChosenPullbacksAlong (curryRightUnitorHom b)] :
    Over.star b ⊣ Over.sections b :=
  (Over.toOverSectionsAdj b).ofNatIsoLeft (starIsoToOver b).symm

/-- Converse of Proposition 5.2.3: if `toOver b` has a right adjoint `R : Over b ⥤ C`,
then `b` is a `Closed` object with internal hom `a ↦ R.obj ((toOver b).obj a)`. -/
@[expose, instance_reducible]
def closedOfToOverRightAdjoint (b : C) (R : Over b ⥤ C) (h : toOver b ⊣ R) : Closed b where
  rightAdj := toOver b ⋙ R
  adj := by
    have hcomp : toOver b ⋙ Over.forget b ⊣ toOver b ⋙ R :=
      h.comp (forgetAdjToOver b)
    have hEq : tensorRight b = toOver b ⋙ Over.forget b := rfl
    exact hcomp.ofNatIsoLeft (eqToIso hEq.symm ≪≫ (BraidedCategory.tensorLeftIsoTensorRight b).symm)

/-- Evaluating the internal hom of `closedOfToOverRightAdjoint` on `a : C` yields
`R.obj ((toOver b).obj a)` (Seely's `a^b := Π_b (×_b a)`). -/
@[simp]
theorem closedOfToOverRightAdjoint_obj (b : C) (R : Over b ⥤ C) (h : toOver b ⊣ R) (a : C) :
    (closedOfToOverRightAdjoint b R h).rightAdj.obj a = R.obj ((toOver b).obj a) :=
  rfl

/-- If `toOver b` has a right adjoint for every `b : C`, then `C` is Cartesian closed. -/
@[expose, instance_reducible]
noncomputable def monoidalClosedOfForallToOverLeftAdjoint
    (h : ∀ b : C, (toOver b).IsLeftAdjoint) : MonoidalClosed C where
  closed b :=
    have : (toOver b).IsLeftAdjoint := h b
    closedOfToOverRightAdjoint b (toOver b).rightAdjoint (Adjunction.ofIsLeftAdjoint (toOver b))

/-- Proposition 5.2.3 (characterization of a closed object): in a Cartesian monoidal category
with chosen pullbacks, `b` is `Closed` if and only if `toOver b` is a left adjoint. -/
theorem prop523_closed_iff_isLeftAdjoint_toOver [ChosenPullbacks C] (b : C) :
    Nonempty (Closed b) ↔ (toOver b).IsLeftAdjoint := by
  constructor
  · rintro ⟨instClosed⟩
    exact (Over.toOverSectionsAdj b).isLeftAdjoint
  · intro h
    exact ⟨closedOfToOverRightAdjoint b (toOver b).rightAdjoint
      (Adjunction.ofIsLeftAdjoint (toOver b))⟩

/-- Proposition 5.2.3 (characterization of Cartesian closure): a Cartesian monoidal category
with chosen pullbacks is Cartesian closed if and only if every `toOver b` is a left adjoint. -/
theorem prop523_monoidalClosed_iff_forall_isLeftAdjoint_toOver [ChosenPullbacks C] :
    Nonempty (MonoidalClosed C) ↔ ∀ b : C, (toOver b).IsLeftAdjoint := by
  constructor
  · rintro ⟨instMC⟩ b
    exact (prop523_closed_iff_isLeftAdjoint_toOver b).mp ⟨instMC.closed b⟩
  · intro h
    exact ⟨monoidalClosedOfForallToOverLeftAdjoint h⟩

end Prop523

/-! ## Closure of `MonoidalClosedFunctor` under Composition and Natural Isomorphism -/

section MonoidalClosedFunctorHelpers

/-- The composite of two `MonoidalClosedFunctor`s is a `MonoidalClosedFunctor`. -/
theorem monoidalClosedFunctor_comp {A : Type u₁} [Category.{v} A]
    {B : Type u₂} [Category.{v} B] {C : Type u₃} [Category.{v} C]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B] [CartesianMonoidalCategory C]
    [MonoidalClosed A] [MonoidalClosed B] [MonoidalClosed C]
    (F : A ⥤ B) (G : B ⥤ C)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) G]
    [MonoidalClosedFunctor F] [MonoidalClosedFunctor G] :
    MonoidalClosedFunctor (F ⋙ G) where
  comparison_iso X := by
    have hApp : ∀ Y : A, IsIso ((expComparison (F ⋙ G) X).app Y) := by
      intro Y
      have heq : (expComparison (F ⋙ G) X).app Y =
          G.map ((expComparison F X).app Y) ≫ (expComparison G (F.obj X)).app (F.obj Y) := by
        apply uncurry_injective
        rw [uncurry_expComparison, uncurry_natural_left, uncurry_expComparison]
        have hnat : G.obj (F.obj X) ◁ G.map ((expComparison F X).app Y) ≫
            inv (CartesianMonoidalCategory.prodComparison G (F.obj X)
              ((ihom (F.obj X)).obj (F.obj Y))) =
            inv (CartesianMonoidalCategory.prodComparison G (F.obj X) (F.obj ((ihom X).obj Y))) ≫
              G.map (F.obj X ◁ (expComparison F X).app Y) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
          exact (CartesianMonoidalCategory.prodComparison_natural_whiskerLeft G
            ((expComparison F X).app Y)).symm
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← Category.assoc, hnat, Category.assoc, ← G.map_comp, expComparison_ev,
          G.map_comp, ← Category.assoc]
        congr 1
        symm
        apply IsIso.eq_inv_of_inv_hom_id
        rw [Category.assoc, CartesianMonoidalCategory.prodComparison_comp, ← G.map_comp_assoc,
          IsIso.inv_hom_id, G.map_id, Category.id_comp, IsIso.inv_hom_id]
      rw [heq]
      infer_instance
    exact NatIso.isIso_of_isIso_app (expComparison (F ⋙ G) X)

/-- `MonoidalClosedFunctor` transfers along a natural isomorphism of functors. -/
theorem monoidalClosedFunctor_of_natIso {A : Type u₁} [Category.{v} A]
    {B : Type u₂} [Category.{v} B]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B]
    [MonoidalClosed A] [MonoidalClosed B]
    {F G : A ⥤ B} (α : F ≅ G)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) G]
    [MonoidalClosedFunctor F] :
    MonoidalClosedFunctor G where
  comparison_iso X := by
    have hApp : ∀ Y : A, IsIso ((expComparison G X).app Y) := by
      intro Y
      have heq : (expComparison G X).app Y =
          α.inv.app ((ihom X).obj Y) ≫ (expComparison F X).app Y ≫
            (ihom (F.obj X)).map (α.hom.app Y) ≫
            (MonoidalClosed.pre (α.inv.app X)).app (G.obj Y) := by
        apply uncurry_injective
        rw [uncurry_expComparison, uncurry_natural_left, uncurry_natural_left,
          uncurry_natural_left, uncurry_pre]
        rw [whisker_exchange_assoc, whisker_exchange_assoc]
        have hevNat := (ihom.ev (F.obj X)).naturality (α.hom.app Y)
        dsimp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.comp_map,
          curriedTensor_obj_map, Functor.id_obj, Functor.id_map] at hevNat
        rw [hevNat, ← Category.assoc (F.obj X ◁ (expComparison F X).app Y), expComparison_ev]
        have hnat : G.obj X ◁ α.inv.app ((ihom X).obj Y) ≫
            (α.inv.app X ▷ F.obj ((ihom X).obj Y)) ≫
            inv (CartesianMonoidalCategory.prodComparison F X ((ihom X).obj Y)) =
            inv (CartesianMonoidalCategory.prodComparison G X ((ihom X).obj Y)) ≫
              α.inv.app (X ⊗ (ihom X).obj Y) := by
          rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
          apply CartesianMonoidalCategory.hom_ext <;> simp
        simp only [← Category.assoc]
        rw [Category.assoc (G.obj X ◁ α.inv.app ((ihom X).obj Y)), hnat]
        simp only [Category.assoc]
        congr 1
        simp
      have : IsIso ((MonoidalClosed.pre (α.inv.app X)).app (G.obj Y)) :=
        ⟨⟨(MonoidalClosed.pre (α.hom.app X)).app (G.obj Y),
          by
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
              uncurry_pre, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app, id_whiskerRight,
              Category.id_comp, uncurry_id_eq_ev],
          by
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
              uncurry_pre, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app, id_whiskerRight,
              Category.id_comp, uncurry_id_eq_ev]⟩⟩
      rw [heq]
      infer_instance
    exact NatIso.isIso_of_isIso_app (expComparison G X)

/-- Every equivalence functor between Cartesian closed categories is a `MonoidalClosedFunctor`. -/
theorem monoidalClosedFunctor_of_isEquivalence {A : Type u₁} [Category.{v} A]
    {B : Type u₂} [Category.{v} B]
    [CartesianMonoidalCategory A] [CartesianMonoidalCategory B]
    [MonoidalClosed A] [MonoidalClosed B]
    (E : A ⥤ B) [E.IsEquivalence] :
    MonoidalClosedFunctor E :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts E E.asEquivalence.symm.toAdjunction

end MonoidalClosedFunctorHelpers

/-! ## Definition 5.2.6: Equivalence of Indexed Categories and Hyperdoctrine Transport -/

section IndexedEquiv

/-- Equivalence of `C`-indexed categories (Definition 5.2.6): a family of fiberwise
equivalences `fiberEquiv a : P.fib a ≌ Q.fib a` commuting with reindexing up to natural
isomorphism. -/
structure IndexedEquivalence {C : Type u} [Category.{v} C]
    (P : IndexedCategory.{v, u, v₁, u₁} C) (Q : IndexedCategory.{v, u, v₂, u₂} C) where
  /-- Fiber equivalence `P.fib a ≌ Q.fib a` over each `a : C`. -/
  fiberEquiv : ∀ a : C, P.fib a ≌ Q.fib a
  /-- Natural commutation isomorphism `P.reindex f ⋙ E_a ≅ E_b ⋙ Q.reindex f`. -/
  reindexIso : ∀ ⦃a b : C⦄ (f : a ⟶ b),
    P.reindex f ⋙ (fiberEquiv a).functor ≅ (fiberEquiv b).functor ⋙ Q.reindex f

namespace IndexedEquivalence

/-- Reflexive indexed equivalence on `P`. -/
@[expose]
def refl {C : Type u} [Category.{v} C] (P : IndexedCategory.{v, u, v₁, u₁} C) :
    IndexedEquivalence P P where
  fiberEquiv _ := CategoryTheory.Equivalence.refl
  reindexIso _ _ _ := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

/-- Inverse of an indexed equivalence. -/
@[expose]
def symm {C : Type u} [Category.{v} C]
    {P : IndexedCategory.{v, u, v₁, u₁} C} {Q : IndexedCategory.{v, u, v₂, u₂} C}
    (e : IndexedEquivalence P Q) : IndexedEquivalence Q P where
  fiberEquiv a := (e.fiberEquiv a).symm
  reindexIso a b f :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (e.fiberEquiv b).counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (e.fiberEquiv b).inverse
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (e.reindexIso f).symm _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (P.reindex f) (e.fiberEquiv a).unitIso.symm ≪≫
          Functor.rightUnitor _)

/-- Composite of two indexed equivalences. -/
@[expose]
def trans {C : Type u} [Category.{v} C]
    {P : IndexedCategory.{v, u, v₁, u₁} C}
    {Q : IndexedCategory.{v, u, v₂, u₂} C}
    {R : IndexedCategory.{v, u, v₃, u₃} C}
    (e₁ : IndexedEquivalence P Q) (e₂ : IndexedEquivalence Q R) :
    IndexedEquivalence P R where
  fiberEquiv a := (e₁.fiberEquiv a).trans (e₂.fiberEquiv a)
  reindexIso _ b f :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (e₁.reindexIso f) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (e₁.fiberEquiv b).functor (e₂.reindexIso f) ≪≫
      (Functor.associator _ _ _).symm

/-- Induced natural isomorphism `(fiberEquiv b).inverse ⋙ P.reindex f ⋙ (fiberEquiv a).functor
≅ Q.reindex f`. -/
@[expose]
def conjReindexIso {C : Type u} [Category.{v} C]
    {P : IndexedCategory.{v, u, v₁, u₁} C} {Q : IndexedCategory.{v, u, v₂, u₂} C}
    (e : IndexedEquivalence P Q) {a b : C} (f : a ⟶ b) :
    (e.fiberEquiv b).inverse ⋙ P.reindex f ⋙ (e.fiberEquiv a).functor ≅ Q.reindex f :=
  Functor.isoWhiskerLeft (e.fiberEquiv b).inverse (e.reindexIso f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e.fiberEquiv b).counitIso (Q.reindex f) ≪≫
    Functor.leftUnitor (Q.reindex f)

end IndexedEquivalence

/-- Transport a `CartesianMonoidalCategory` structure across an equivalence `e : A ≌ B`. -/
@[expose, instance_reducible]
noncomputable def cartesianMonoidalOfEquiv {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (e : A ≌ B) [CartesianMonoidalCategory A] :
    CartesianMonoidalCategory B :=
  let _ : Reflective e.inverse := Reflective.mk e.functor e.toAdjunction
  have : HasFiniteProducts B := ⟨fun _ ↦ hasLimitsOfShape_of_reflective e.inverse⟩
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- Transport a categorical hyperdoctrine along an `IndexedEquivalence` (Definition 5.2.6). -/
@[expose]
noncomputable def catHyperdoctrineOfIndexedEquiv {C : Type u} [Category.{v} C]
    {P : IndexedCategory.{v, u, v', u₁} C} {Q : IndexedCategory.{v, u, v', u₂} C}
    (e : IndexedEquivalence P Q) (H : CatHyperdoctrine P) : CatHyperdoctrine Q := by
  let cartQ : ∀ a : C, CartesianMonoidalCategory (Q.fib a) := fun a ↦
    @cartesianMonoidalOfEquiv (P.fib a) _ (Q.fib a) _ (e.fiberEquiv a) (H.cartesian a)
  let closedQ : ∀ a : C, @MonoidalClosed (Q.fib a) _ (cartQ a).toMonoidalCategory := fun a ↦
    @cartesianClosedOfEquiv (P.fib a) _ (H.cartesian a) (Q.fib a) _ (cartQ a)
      (e.fiberEquiv a) (H.closed a)
  let sigmaQ : ∀ ⦃a b : C⦄, (a ⟶ b) → (Q.fib a ⥤ Q.fib b) := fun a b f ↦
    (e.fiberEquiv a).inverse ⋙ H.sigma f ⋙ (e.fiberEquiv b).functor
  let sigmaAdjQ : ∀ ⦃a b : C⦄ (f : a ⟶ b), sigmaQ f ⊣ Q.reindex f := fun a b f ↦
    ((e.fiberEquiv a).symm.toAdjunction.comp
      ((H.sigmaAdj f).comp (e.fiberEquiv b).toAdjunction)).ofNatIsoRight
      (Functor.associator _ _ _ ≪≫ e.conjReindexIso f)
  let piQ : ∀ ⦃a b : C⦄, (a ⟶ b) → (Q.fib a ⥤ Q.fib b) := fun a b f ↦
    (e.fiberEquiv a).inverse ⋙ H.pi f ⋙ (e.fiberEquiv b).functor
  let piAdjQ : ∀ ⦃a b : C⦄ (f : a ⟶ b), Q.reindex f ⊣ piQ f := fun a b f ↦
    (((e.fiberEquiv b).symm.toAdjunction.comp
      ((H.piAdj f).comp (e.fiberEquiv a).toAdjunction)).ofNatIsoLeft
      (e.conjReindexIso f)).ofNatIsoRight (Functor.associator _ _ _)
  let presBinQ : ∀ ⦃a b : C⦄ (f : a ⟶ b),
      PreservesLimitsOfShape (Discrete WalkingPair) (Q.reindex f) := fun a b f ↦
    have : PreservesLimitsOfSize.{0, 0} (Q.reindex f) := (sigmaAdjQ f).rightAdjoint_preservesLimits
    inferInstance
  refine
    { cartesian := cartQ
      closed := closedQ
      preservesBinProd := presBinQ
      preservesExp := fun a b f ↦ ?_
      sigma := sigmaQ
      sigmaAdj := sigmaAdjQ
      pi := piQ
      piAdj := piAdjQ
      beck := fun W X Y Z t l r b h ↦ ?_ }
  · let _ : CartesianMonoidalCategory (P.fib a) := H.cartesian a
    let _ : CartesianMonoidalCategory (P.fib b) := H.cartesian b
    let _ : MonoidalClosed (P.fib a) := H.closed a
    let _ : MonoidalClosed (P.fib b) := H.closed b
    let _ : CartesianMonoidalCategory (Q.fib a) := cartQ a
    let _ : CartesianMonoidalCategory (Q.fib b) := cartQ b
    let _ : MonoidalClosed (Q.fib a) := closedQ a
    let _ : MonoidalClosed (Q.fib b) := closedQ b
    have _ : PreservesLimitsOfShape (Discrete WalkingPair) (P.reindex f) := H.preservesBinProd f
    have _ : MonoidalClosedFunctor (P.reindex f) := H.preservesExp f
    have _ : MonoidalClosedFunctor (e.fiberEquiv a).functor :=
      monoidalClosedFunctor_of_isEquivalence (e.fiberEquiv a).functor
    have _ : MonoidalClosedFunctor (e.fiberEquiv b).inverse :=
      monoidalClosedFunctor_of_isEquivalence (e.fiberEquiv b).inverse
    have _ : MonoidalClosedFunctor (P.reindex f ⋙ (e.fiberEquiv a).functor) :=
      monoidalClosedFunctor_comp (P.reindex f) (e.fiberEquiv a).functor
    have _ : MonoidalClosedFunctor
        ((e.fiberEquiv b).inverse ⋙ P.reindex f ⋙ (e.fiberEquiv a).functor) :=
      monoidalClosedFunctor_comp (e.fiberEquiv b).inverse
        (P.reindex f ⋙ (e.fiberEquiv a).functor)
    exact monoidalClosedFunctor_of_natIso (e.conjReindexIso f)
  · refine
      Functor.isoWhiskerRight (e.conjReindexIso t).symm (sigmaQ l) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (e.fiberEquiv X).inverse
          (Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (P.reindex t)
              ((Functor.associator _ _ _).symm ≪≫
                Functor.isoWhiskerRight (e.fiberEquiv W).unitIso.symm _ ≪≫
                Functor.leftUnitor _) ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (H.beck h) (e.fiberEquiv Y).functor ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (H.sigma r) (e.reindexIso b) ≪≫
            (Functor.associator _ _ _).symm) ≪≫
        (Functor.associator _ _ _).symm

end IndexedEquiv

/-! ## Theorem 5.2.1: Locally Cartesian Closed Categories ↔ Self-Indexed Hyperdoctrines -/

section Thm521

/-- Forward direction of Theorem 5.2.1: every bundled `LCCC` induces a `CatHyperdoctrine`
on its self-indexing `selfIndexed C.Obj`. -/
@[expose]
noncomputable def selfHyperdoctrine (C : LCCC.{v, u}) :
    CatHyperdoctrine (selfIndexed C.Obj) where
  cartesian a := C.overCartesianMonoidal a
  closed a := C.overMonoidalClosed a
  preservesBinProd _ _ f :=
    have : PreservesLimitsOfSize.{0, 0} ((selfIndexed C.Obj).reindex f) :=
      (ChosenPullbacksAlong.mapPullbackAdj f).rightAdjoint_preservesLimits
    inferInstance
  preservesExp _ _ f := monoidalClosedFunctor_pullback C f
  sigma _ _ f := Over.map f
  sigmaAdj _ _ f := ChosenPullbacksAlong.mapPullbackAdj f
  pi _ _ f := C.pushforward f
  piAdj _ _ f := ExponentiableMorphism.pullbackPushforwardAdj f
  beck _ _ _ _ _ _ _ _ h := chosenBeckChevalleyNatIso h

/-- Forward direction of Theorem 5.2.1 without finite-limits bundling: any category `C`
with chosen pullbacks satisfying `IsLocallyCartesianClosed C` has a `CatHyperdoctrine`
on `selfIndexed C`. -/
@[expose]
noncomputable def selfHyperdoctrineOfIsLCC {C : Type u} [Category.{v} C] [ChosenPullbacks C]
    (h : PaperLib.CategoryTheory.IsLocallyCartesianClosed C) :
    CatHyperdoctrine (selfIndexed C) := by
  have hexp : ∀ ⦃Y X : C⦄ (f : Y ⟶ X), ExponentiableMorphism f := fun Y X f ↦
    have : (ChosenPullbacksAlong.pullback f).IsLeftAdjoint :=
      PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mp h f
    { pushforward := (ChosenPullbacksAlong.pullback f).rightAdjoint
      pullbackPushforwardAdj := Adjunction.ofIsLeftAdjoint (ChosenPullbacksAlong.pullback f) }
  exact
    { cartesian := fun a ↦ ChosenPullbacksAlong.cartesianMonoidalCategoryOver a
      closed := fun a ↦
        @PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver C _ _ a
          (fun {_} p ↦ hexp p)
      preservesBinProd := fun _ _ f ↦
        have : PreservesLimitsOfSize.{0, 0} ((selfIndexed C).reindex f) :=
          (ChosenPullbacksAlong.mapPullbackAdj f).rightAdjoint_preservesLimits
        inferInstance
      preservesExp := fun a b f ↦ by
        let _ : CartesianMonoidalCategory (Over b) :=
          ChosenPullbacksAlong.cartesianMonoidalCategoryOver b
        let _ : CartesianMonoidalCategory (Over a) :=
          ChosenPullbacksAlong.cartesianMonoidalCategoryOver a
        let _ : MonoidalClosed (Over b) :=
          @PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver C _ _ b
            (fun {_} p ↦ hexp p)
        let _ : MonoidalClosed (Over a) :=
          @PaperLib.CategoryTheory.ChosenPullbacksAlong.monoidalClosedOver C _ _ a
            (fun {_} p ↦ hexp p)
        have : PreservesLimitsOfSize.{0, 0} (ChosenPullbacksAlong.pullback f) :=
          (ChosenPullbacksAlong.mapPullbackAdj f).rightAdjoint_preservesLimits
        exact rightAdjointPreservesExponentials (ChosenPullbacksAlong.mapPullbackAdj f)
          (fun A ↦ isIso_frobeniusMorphism_pullback f A)
      sigma := fun _ _ f ↦ Over.map f
      sigmaAdj := fun _ _ f ↦ ChosenPullbacksAlong.mapPullbackAdj f
      pi := fun _ _ f ↦ (hexp f).pushforward
      piAdj := fun _ _ f ↦ (hexp f).pullbackPushforwardAdj
      beck := fun _ _ _ _ _ _ _ _ hpb ↦ chosenBeckChevalleyNatIso hpb }

/-- Theorem 5.2.1: a category `C` with chosen pullbacks is locally Cartesian closed
(`IsLocallyCartesianClosed C`) if and only if its self-indexing `selfIndexed C` admits
a `CatHyperdoctrine` structure. -/
theorem thm521_lcc_iff_hyperdoctrine (C : Type u) [Category.{v} C] [ChosenPullbacks C] :
    PaperLib.CategoryTheory.IsLocallyCartesianClosed C ↔
      Nonempty (CatHyperdoctrine (selfIndexed C)) := by
  constructor
  · intro h
    exact ⟨selfHyperdoctrineOfIsLCC h⟩
  · rintro ⟨H⟩
    exact PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mpr
      (fun _ _ f ↦ (H.piAdj f).isLeftAdjoint)

/-- Theorem 5.2.1 (slice-CCC form): every slice `Over X` is Cartesian closed if and only if
`selfIndexed C` admits a `CatHyperdoctrine` structure. -/
theorem thm521_forall_monoidalClosed_over_iff_hyperdoctrine
    (C : Type u) [Category.{v} C] [ChosenPullbacks C] :
    (∀ X : C, Nonempty (@MonoidalClosed (Over X) _
      (ChosenPullbacksAlong.cartesianMonoidalCategoryOver X).toMonoidalCategory)) ↔
      Nonempty (CatHyperdoctrine (selfIndexed C)) := by
  rw [← PaperLib.CategoryTheory.isLocallyCartesianClosed_iff_forall_nonempty_monoidalClosed_over]
  exact thm521_lcc_iff_hyperdoctrine C

end Thm521

end Papers.bonilla_nadal_2021
