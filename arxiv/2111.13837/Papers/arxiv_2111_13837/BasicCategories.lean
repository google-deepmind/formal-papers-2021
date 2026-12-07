module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Granda, Miguel Flores, "Category
   theory with examples in probability theory", arXiv:2111.13837,
   https://arxiv.org/abs/2111.13837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Logic.Small.Defs
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.Order.Fin.Basic

import Mathlib.Logic.Small.Basic

/-!
# Basic Categories, Functors, Natural Transformations, and Monads

Formalization of the foundational category-theoretic definitions, examples, and laws from Chapter 3
(`Capitulos/03Categorias.tex`) of Gabriel Granda and Miguel Flores, *Category theory with examples
in probability theory* (`arXiv:2111.13837v2`), realized directly on canonical `Mathlib` and
`PaperLib` carriers inside `namespace Papers.arxiv_2111_13837`.

In `Mathlib`, categorical composition `f ≫ g` is written in diagrammatic order (corresponding to
`g ∘ f` in the source thesis), `𝟙 A` denotes the identity morphism `1_A`, and `Cᵒᵖ` denotes the
opposite category.

## Main declarations

- **Category laws & classical examples**:
  `Papers.arxiv_2111_13837.category_laws`, `Papers.arxiv_2111_13837.uniqueFinOneHom`,
  `Papers.arxiv_2111_13837.finOne_hom_eq_id`,
  `Papers.arxiv_2111_13837.uniqueFinTwoZeroOneHom`,
  `Papers.arxiv_2111_13837.isEmpty_finTwo_one_zero_hom`,
  `Papers.arxiv_2111_13837.uniqueFinTwoDiagHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeZeroOneHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeOneTwoHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeZeroTwoHom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_one_zero_hom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_two_one_hom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_two_zero_hom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeDiagHom`,
  `Papers.arxiv_2111_13837.finThree_comp_zero_one_two`,
  `Papers.arxiv_2111_13837.types_category_laws`,
  `Papers.arxiv_2111_13837.preorder_category_laws`,
  `Papers.arxiv_2111_13837.preorder_homPreorder_le_iff`,
  `Papers.arxiv_2111_13837.preorderHomPreorderEquiv`,
  `Papers.arxiv_2111_13837.measCat_category_laws`.
- **Isomorphisms & opposite categories**:
  `Papers.arxiv_2111_13837.isIso_iff_exists_inv`,
  `Papers.arxiv_2111_13837.inv_unique_of_comp`,
  `Papers.arxiv_2111_13837.existsUnique_inv_of_isIso`,
  `Papers.arxiv_2111_13837.isomorphic_iff_exists_isIso`,
  `Papers.arxiv_2111_13837.opposite_laws`,
  `Papers.arxiv_2111_13837.opposite_triangle_comm_iff`.
- **Subcategories & `Set₁`**:
  `Papers.arxiv_2111_13837.fullSubcategory_inclusion_laws`,
  `Papers.arxiv_2111_13837.wideSubcategory_inclusion_laws`,
  `Papers.arxiv_2111_13837.injectiveMorphismProp`,
  `Papers.arxiv_2111_13837.injectiveMorphismProp_def`,
  `Papers.arxiv_2111_13837.injectiveMorphismProp_iff`,
  `Papers.arxiv_2111_13837.instIsMultiplicativeInjectiveMorphismProp`,
  `Papers.arxiv_2111_13837.Set₁`, `Papers.arxiv_2111_13837.set₁_forget_faithful`,
  `Papers.arxiv_2111_13837.set₁_forget_not_full`.
- **Size, `Cat`, and initial/terminal objects in `Set`**:
  `Papers.arxiv_2111_13837.small_hom_of_small_arrows`,
  `Papers.arxiv_2111_13837.smallCategory_is_locally_small`,
  `Papers.arxiv_2111_13837.types_is_large_and_locally_small`,
  `Papers.arxiv_2111_13837.cat_category_laws`,
  `Papers.arxiv_2111_13837.setIsInitialPEmpty`,
  `Papers.arxiv_2111_13837.set_initial_iff_isEmpty`,
  `Papers.arxiv_2111_13837.setIsTerminalPUnit`,
  `Papers.arxiv_2111_13837.setIsTerminalEquivUnique`,
  `Papers.arxiv_2111_13837.set_terminal_iff_unique`,
  `Papers.arxiv_2111_13837.set_terminal_from_eq`.
- **Functors & preorders**:
  `Papers.arxiv_2111_13837.functor_laws`,
  `Papers.arxiv_2111_13837.contravariantFunctor_laws`,
  `Papers.arxiv_2111_13837.functorOfContravariant`,
  `Papers.arxiv_2111_13837.functor_comp_and_id_laws`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor_def`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor_obj`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor_map`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor_symm_apply_apply`.
- **Natural transformations, whiskering, and monad laws**:
  `Papers.arxiv_2111_13837.natTrans_naturality_laws`,
  `Papers.arxiv_2111_13837.functorCategory_vcomp_and_id`,
  `Papers.arxiv_2111_13837.whiskering_app_laws`,
  `Papers.arxiv_2111_13837.monad_natTrans_diagrams`,
  `Papers.arxiv_2111_13837.monad_component_diagrams_iff`,
  `Papers.arxiv_2111_13837.giryMonad_natTrans_diagrams`.

## Source correspondence

Corresponds to `Capitulos/03Categorias.tex` (excluding probability-
measure categories `CPS`, `CMS`, `χ` and Giry monad construction, which live in companion modules):

- Definition `\label{def:categoria}` (lines 10–36): `CategoryTheory.Category`,
  `Papers.arxiv_2111_13837.category_laws`.
- Example 1, items 1–3 (lines 40–73, categories **1**, **2**, **3**):
  `Papers.arxiv_2111_13837.uniqueFinOneHom`, `Papers.arxiv_2111_13837.finOne_hom_eq_id`,
  `Papers.arxiv_2111_13837.uniqueFinTwoZeroOneHom`,
  `Papers.arxiv_2111_13837.isEmpty_finTwo_one_zero_hom`,
  `Papers.arxiv_2111_13837.uniqueFinTwoDiagHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeZeroOneHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeOneTwoHom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeZeroTwoHom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_one_zero_hom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_two_one_hom`,
  `Papers.arxiv_2111_13837.isEmpty_finThree_two_zero_hom`,
  `Papers.arxiv_2111_13837.uniqueFinThreeDiagHom`,
  `Papers.arxiv_2111_13837.finThree_comp_zero_one_two`.
- Example 1, items 4–5 & Example 2 (lines 75–96, **Set**, **Pre**, **Meas**):
  `Papers.arxiv_2111_13837.types_category_laws`,
  `Papers.arxiv_2111_13837.preorder_category_laws`,
  `Papers.arxiv_2111_13837.preorder_homPreorder_le_iff`,
  `Papers.arxiv_2111_13837.preorderHomPreorderEquiv`,
  `Papers.arxiv_2111_13837.measCat_category_laws`.
- Definition & Observation on isomorphisms (lines 492–501):
  `CategoryTheory.IsIso`, `Papers.arxiv_2111_13837.isIso_iff_exists_inv`,
  `Papers.arxiv_2111_13837.inv_unique_of_comp`,
  `Papers.arxiv_2111_13837.existsUnique_inv_of_isIso`,
  `Papers.arxiv_2111_13837.isomorphic_iff_exists_isIso`.
- Definition & Observation on opposite categories (lines 524–575):
  `Papers.arxiv_2111_13837.opposite_laws`,
  `Papers.arxiv_2111_13837.opposite_triangle_comm_iff`.
- Definition `\label{def:subcat}` & Observation on **Set**₁ (lines 577–594):
  `CategoryTheory.ObjectProperty.FullSubcategory`, `CategoryTheory.WideSubcategory`,
  `Papers.arxiv_2111_13837.fullSubcategory_inclusion_laws`,
  `Papers.arxiv_2111_13837.wideSubcategory_inclusion_laws`,
  `Papers.arxiv_2111_13837.injectiveMorphismProp`, `Papers.arxiv_2111_13837.Set₁`,
  `Papers.arxiv_2111_13837.set₁_forget_faithful`,
  `Papers.arxiv_2111_13837.set₁_forget_not_full`.
- Small/locally small categories, **Cat**, **LCat**, & size of **Set** (lines 602–629):
  `CategoryTheory.SmallCategory`, `CategoryTheory.Cat`,
  `Papers.arxiv_2111_13837.small_hom_of_small_arrows`,
  `Papers.arxiv_2111_13837.smallCategory_is_locally_small`,
  `Papers.arxiv_2111_13837.types_is_large_and_locally_small`,
  `Papers.arxiv_2111_13837.cat_category_laws`.
- Initial & terminal objects in **Set** (lines 633–644):
  `Papers.arxiv_2111_13837.setIsInitialPEmpty`,
  `Papers.arxiv_2111_13837.set_initial_iff_isEmpty`,
  `Papers.arxiv_2111_13837.setIsTerminalPUnit`,
  `Papers.arxiv_2111_13837.setIsTerminalEquivUnique`,
  `Papers.arxiv_2111_13837.set_terminal_iff_unique`,
  `Papers.arxiv_2111_13837.set_terminal_from_eq`.
- Functors, composition, identity, & preorders (lines 650–715):
  `Papers.arxiv_2111_13837.functor_laws`,
  `Papers.arxiv_2111_13837.contravariantFunctor_laws`,
  `Papers.arxiv_2111_13837.functorOfContravariant`,
  `Papers.arxiv_2111_13837.functor_comp_and_id_laws`,
  `Papers.arxiv_2111_13837.preorderOrderHomEquivFunctor`.
- Natural transformations, vertical composition, & functor category (lines 888–932):
  `CategoryTheory.NatTrans`, `Papers.arxiv_2111_13837.natTrans_naturality_laws`,
  `Papers.arxiv_2111_13837.functorCategory_vcomp_and_id`.
- Whiskering & monad diagrams (lines 1200–1293):
  `Papers.arxiv_2111_13837.whiskering_app_laws`,
  `Papers.arxiv_2111_13837.monad_natTrans_diagrams`,
  `Papers.arxiv_2111_13837.monad_component_diagrams_iff`,
  `Papers.arxiv_2111_13837.giryMonad_natTrans_diagrams`.

## Source typographical notes

Minor typographical slips in `Capitulos/03Categorias.tex` (not substantive mathematical errors)
are resolved quietly: line 33 writes $g \circ 1_A = g$ instead of $1_A \circ g = g$ for
$g : C \to A$; line 665 writes $F(g \circ f) = F(g) \circ F(F)$ instead of $F(f)$; line 1206
writes $K : \mathcal{E} \to \mathcal{D}$ where the composites $F \circ K$ and $G \circ K$ require
$K : \mathcal{E} \to \mathcal{C}$.
-/

@[expose] public section

universe w v v₁ v₂ u u₁ u₂

namespace Papers.arxiv_2111_13837

open CategoryTheory

/-! ### 1. Category Laws (`def:categoria`) -/

/-- In any category `C` (`CategoryTheory.Category`), composition satisfies associativity and left
and right identity laws (`Category.assoc`, `Category.id_comp`, `Category.comp_id`). In diagrammatic
order, `f ≫ g` corresponds to `g ∘ f`. -/
theorem category_laws (C : Type u) [Category.{v} C] :
    (∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z), (f ≫ g) ≫ h = f ≫ (g ≫ h)) ∧
      (∀ {A B : C} (f : A ⟶ B), 𝟙 A ≫ f = f) ∧
      (∀ {C' A : C} (g : C' ⟶ A), g ≫ 𝟙 A = g) :=
  ⟨Category.assoc, Category.id_comp, Category.comp_id⟩

/-! ### 2. Finite Preorder Categories 1, 2, 3 -/

/-- In the category **1** (`Preorder.smallCategory (Fin 1)`), there is a unique morphism between
any two objects `a b : Fin 1`. -/
@[instance_reducible]
def uniqueFinOneHom (a b : Fin 1) : Unique (a ⟶ b) where
  default := homOfLE (Subsingleton.elim a b).le
  uniq f := Subsingleton.elim f _

/-- Every morphism in the category **1** (`Fin 1`) equals `eqToHom` of the unique object equality,
and every endomorphism on `0 : Fin 1` is `𝟙 0`. -/
theorem finOne_hom_eq_id {a b : Fin 1} (f : a ⟶ b) :
    f = eqToHom (Subsingleton.elim a b) := by
  have h : a = b := Subsingleton.elim a b
  subst h
  exact Subsingleton.elim f (𝟙 a)

/-- In the category **2** (`Preorder.smallCategory (Fin 2)`), there is a unique morphism `0 ⟶ 1`. -/
@[instance_reducible]
def uniqueFinTwoZeroOneHom : Unique ((0 : Fin 2) ⟶ 1) where
  default := homOfLE (by decide)
  uniq f := Subsingleton.elim f _

/-- In the category **2** (`Fin 2`), there are no morphisms from `1` to `0`. -/
theorem isEmpty_finTwo_one_zero_hom : IsEmpty ((1 : Fin 2) ⟶ 0) :=
  ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩

/-- In the category **2** (`Fin 2`), each object `a` has a unique endomorphism, namely `𝟙 a`. -/
@[instance_reducible]
def uniqueFinTwoDiagHom (a : Fin 2) : Unique (a ⟶ a) where
  default := 𝟙 a
  uniq f := Subsingleton.elim f _

/-- In the category **3** (`Preorder.smallCategory (Fin 3)`), there is a unique morphism `0 ⟶ 1`. -/
@[instance_reducible]
def uniqueFinThreeZeroOneHom : Unique ((0 : Fin 3) ⟶ 1) where
  default := homOfLE (by decide)
  uniq f := Subsingleton.elim f _

/-- In the category **3** (`Preorder.smallCategory (Fin 3)`), there is a unique morphism `1 ⟶ 2`. -/
@[instance_reducible]
def uniqueFinThreeOneTwoHom : Unique ((1 : Fin 3) ⟶ 2) where
  default := homOfLE (by decide)
  uniq f := Subsingleton.elim f _

/-- In the category **3** (`Preorder.smallCategory (Fin 3)`), there is a unique morphism `0 ⟶ 2`. -/
@[instance_reducible]
def uniqueFinThreeZeroTwoHom : Unique ((0 : Fin 3) ⟶ 2) where
  default := homOfLE (by decide)
  uniq f := Subsingleton.elim f _

/-- In the category **3** (`Fin 3`), there are no reverse morphisms `1 ⟶ 0`. -/
theorem isEmpty_finThree_one_zero_hom : IsEmpty ((1 : Fin 3) ⟶ 0) :=
  ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩

/-- In the category **3** (`Fin 3`), there are no reverse morphisms `2 ⟶ 1`. -/
theorem isEmpty_finThree_two_one_hom : IsEmpty ((2 : Fin 3) ⟶ 1) :=
  ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩

/-- In the category **3** (`Fin 3`), there are no reverse morphisms `2 ⟶ 0`. -/
theorem isEmpty_finThree_two_zero_hom : IsEmpty ((2 : Fin 3) ⟶ 0) :=
  ⟨fun f ↦ absurd (leOfHom f) (by decide)⟩

/-- In the category **3** (`Fin 3`), each object `a` has a unique endomorphism, namely `𝟙 a`. -/
@[instance_reducible]
def uniqueFinThreeDiagHom (a : Fin 3) : Unique (a ⟶ a) where
  default := 𝟙 a
  uniq f := Subsingleton.elim f _

/-- In the category **3** (`Fin 3`), composing `0 ⟶ 1` and `1 ⟶ 2` yields the unique arrow
`0 ⟶ 2`. -/
theorem finThree_comp_zero_one_two :
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2) =
      homOfLE (by decide : (0 : Fin 3) ≤ 2) :=
  rfl

/-! ### 3. Categories Set, Preorders, and Meas -/

/-- In the category **Set** (`Type u`), morphisms correspond bijectively to functions (`TypeCat`),
with identity given by `id` and categorical composition given by function composition. -/
theorem types_category_laws :
    (∀ X : Type u, (𝟙 X : X → X) = id) ∧
      (∀ {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X), (f ≫ g) x = g (f x)) ∧
      (∀ X Y : Type u, Function.Bijective (fun f : X ⟶ Y ↦ (f : X → Y))) :=
  ⟨types_id, fun f g x ↦ types_comp_apply f g x,
    fun X Y ↦ (TypeCat.homEquiv (X := X) (Y := Y)).bijective⟩

/-- Every preorder `(X, ≤)` induces a thin small category (`Preorder.smallCategory X`) in which
a unique morphism `x ⟶ y` exists if and only if `x ≤ y`, with reflexivity giving identities and
transitivity giving composition. -/
theorem preorder_category_laws (X : Type u) [Preorder X] :
    (∀ x y : X, (Nonempty (x ⟶ y) ↔ x ≤ y) ∧ Subsingleton (x ⟶ y)) ∧
      (∀ x : X, homOfLE (le_refl x) = 𝟙 x) ∧
      (∀ {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z),
        homOfLE hxy ≫ homOfLE hyz = homOfLE (hxy.trans hyz)) :=
  ⟨fun x y ↦ ⟨⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩, Preorder.subsingleton_hom x y⟩,
    fun x ↦ homOfLE_refl (le_refl x), fun hxy hyz ↦ homOfLE_comp hxy hyz⟩

/-- Arrow-reachability preorder on the objects of a category `C`, where `x ≤ y` iff there exists
a morphism `x.as ⟶ y.as`. -/
structure HomPreorder (C : Type u) : Type u where
  /-- Construct an element of `HomPreorder C` from an object of `C`. -/
  of ::
  /-- The underlying object of `C`. -/
  as : C

instance (C : Type u) [Category.{v} C] : Preorder (HomPreorder C) where
  le x y := Nonempty (x.as ⟶ y.as)
  le_refl x := ⟨𝟙 x.as⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.some ≫ h₂.some⟩

/-- Order isomorphism between `HomPreorder X` and `X` for any preordered type `X`. -/
def HomPreorder.orderIsoSelf (X : Type u) [Preorder X] : HomPreorder X ≃o X where
  toFun x := x.as
  invFun x := HomPreorder.of x
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ ⟨homOfLE h⟩, fun ⟨f⟩ ↦ leOfHom f⟩

/-- For any preordered type `X`, the arrow-reachability preorder `HomPreorder X` preserves the
order relation `HomPreorder.of x ≤ HomPreorder.of y ↔ x ≤ y`. -/
theorem preorder_homPreorder_le_iff (X : Type u) [Preorder X] (x y : X) :
    HomPreorder.of x ≤ HomPreorder.of y ↔ x ≤ y :=
  ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩

/-- Any preordered type `X` regarded as a category is categorically equivalent to its
arrow-reachability preorder `HomPreorder X`. -/
def preorderHomPreorderEquiv (X : Type u) [Preorder X] : HomPreorder X ≌ X :=
  (HomPreorder.orderIsoSelf X).equivalence

/-- Definitional formula for `preorderHomPreorderEquiv`. -/
theorem preorderHomPreorderEquiv_def (X : Type u) [Preorder X] :
    preorderHomPreorderEquiv X = (HomPreorder.orderIsoSelf X).equivalence :=
  rfl

/-- Evaluation of the forward functor of `preorderHomPreorderEquiv X`. -/
@[simp, grind =]
theorem preorderHomPreorderEquiv_functor_obj (X : Type u) [Preorder X]
    (x : HomPreorder X) :
    (preorderHomPreorderEquiv X).functor.obj x = x.as :=
  rfl

/-- Evaluation of the inverse functor of `preorderHomPreorderEquiv X`. -/
@[simp, grind =]
theorem preorderHomPreorderEquiv_inverse_obj (X : Type u) [Preorder X] (x : X) :
    (preorderHomPreorderEquiv X).inverse.obj x = HomPreorder.of x :=
  rfl

/-- In the category **Meas** (`MeasCat` from `Mathlib.MeasureTheory.Category.MeasCat`), objects
are measurable spaces, morphisms `X ⟶ Y` are measurable functions `X → Y`, identities are `id`,
and composition is ordinary function composition. -/
theorem measCat_category_laws :
    (∀ {X Y : MeasCat.{u}} (f : X ⟶ Y), Measurable (f : X → Y)) ∧
      (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y),
        Measurable f → ∃ φ : MeasCat.of X ⟶ MeasCat.of Y, (φ : X → Y) = f) ∧
      (∀ X : MeasCat.{u}, ((𝟙 X : X ⟶ X) : X → X) = id) ∧
      (∀ {X Y Z : MeasCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
        ((f ≫ g : X ⟶ Z) : X → Z) = (g : Y → Z) ∘ (f : X → Y)) :=
  ⟨fun f ↦ f.2, fun f hf ↦ ⟨⟨f, hf⟩, rfl⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ### 4. Isomorphisms and Uniqueness of Inverse -/

/-- A morphism `f : A ⟶ B` satisfies `IsIso f` if and only if there exists a two-sided inverse
`g : B ⟶ A` with `f ≫ g = 𝟙 A` and `g ≫ f = 𝟙 B`. -/
theorem isIso_iff_exists_inv {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    IsIso f ↔ ∃ g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B :=
  ⟨fun h ↦ h.out, fun ⟨g, hg₁, hg₂⟩ ↦ ⟨⟨g, hg₁, hg₂⟩⟩⟩

/-- Uniqueness of categorical inverses: any two two-sided inverses `g₁, g₂ : B ⟶ A` of a morphism
`f : A ⟶ B` are equal (`inv_eq_of_hom_inv_id`). -/
theorem inv_unique_of_comp {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B)
    {g₁ g₂ : B ⟶ A} (hg₁ : f ≫ g₁ = 𝟙 A ∧ g₁ ≫ f = 𝟙 B)
    (hg₂ : f ≫ g₂ = 𝟙 A ∧ g₂ ≫ f = 𝟙 B) : g₁ = g₂ := by
  have hIso : IsIso f := ⟨⟨g₁, hg₁.1, hg₁.2⟩⟩
  calc
    g₁ = inv f := (IsIso.inv_eq_of_hom_inv_id hg₁.1).symm
    _ = g₂ := IsIso.inv_eq_of_hom_inv_id hg₂.1

/-- An isomorphism `f : A ⟶ B` (`[IsIso f]`) admits a unique two-sided inverse `B ⟶ A`. -/
theorem existsUnique_inv_of_isIso {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) [IsIso f] :
    ∃! g : B ⟶ A, f ≫ g = 𝟙 A ∧ g ≫ f = 𝟙 B :=
  ⟨inv f, ⟨IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩, fun _ hg ↦
    (IsIso.inv_eq_of_hom_inv_id hg.1).symm⟩

/-- Two objects `A, B : C` are isomorphic (`Nonempty (A ≅ B)`) if and only if there exists an
invertible morphism `f : A ⟶ B`. -/
theorem isomorphic_iff_exists_isIso {C : Type u} [Category.{v} C] (A B : C) :
    Nonempty (A ≅ B) ↔ ∃ f : A ⟶ B, IsIso f :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom, e.isIso_hom⟩, fun ⟨f, _⟩ ↦ ⟨asIso f⟩⟩

/-! ### 5. Opposite Categories -/

/-- In the opposite category `Cᵒᵖ`, composition reverses order (`(g ≫ f).op = f.op ≫ g.op`) and
identities coincide with those of `C` (`𝟙 (Opposite.op A) = (𝟙 A).op`). -/
theorem opposite_laws (C : Type u) [Category.{v} C] :
    (∀ {A B E : C} (g : A ⟶ B) (f : B ⟶ E), (g ≫ f).op = f.op ≫ g.op) ∧
      (∀ A : C, 𝟙 (Opposite.op A) = (𝟙 A).op) :=
  ⟨fun g f ↦ op_comp (f := g) (g := f), fun A ↦ (op_id (X := A)).symm⟩

/-- A triangle `f ≫ g = h` commutes in `C` if and only if the dual triangle `g.op ≫ f.op = h.op`
commutes in `Cᵒᵖ`. -/
theorem opposite_triangle_comm_iff {C : Type u} [Category.{v} C] {A B E : C}
    (f : A ⟶ B) (g : B ⟶ E) (h : A ⟶ E) :
    f ≫ g = h ↔ g.op ≫ f.op = h.op := by
  rw [← op_comp]
  exact ⟨fun w ↦ congrArg Quiver.Hom.op w, fun w ↦ Quiver.Hom.op_inj w⟩

/-! ### 6. Subcategories, Full Subcategories, and `Set₁` -/

/-- For a full subcategory `P.FullSubcategory` (`P : ObjectProperty C`), the inclusion functor
`P.ι : P.FullSubcategory ⥤ C` is full and faithful (so hom-sets coincide bijectively), and
`P.FullSubcategory` is closed under identities and composition. -/
theorem fullSubcategory_inclusion_laws {C : Type u} [Category.{v} C] (P : ObjectProperty C) :
    P.ι.Full ∧ P.ι.Faithful ∧
      (∀ X Y : P.FullSubcategory,
        Function.Bijective (P.ι.map : (X ⟶ Y) → (P.ι.obj X ⟶ P.ι.obj Y))) :=
  ⟨inferInstance, inferInstance, fun X Y ↦ (P.fullyFaithfulι.homEquiv (X := X) (Y := Y)).bijective⟩

/-- For a multiplicative morphism property `W : MorphismProperty C`, `WideSubcategory W` forms a
category closed under identities and composition whose inclusion `wideSubcategoryInclusion W` into
`C` is faithful. -/
theorem wideSubcategory_inclusion_laws {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) [W.IsMultiplicative] :
    (wideSubcategoryInclusion W).Faithful ∧
      (∀ X : WideSubcategory W, W ((wideSubcategoryInclusion W).map (𝟙 X))) ∧
      (∀ {X Y Z : WideSubcategory W} (f : X ⟶ Y) (g : Y ⟶ Z),
        W ((wideSubcategoryInclusion W).map (f ≫ g))) := by
  refine ⟨inferInstance, fun X ↦ ?_, fun f g ↦ ?_⟩
  · rw [wideSubcategoryInclusion.map, WideSubcategory.id_def]
    exact W.id_mem X.obj
  · rw [wideSubcategoryInclusion.map, WideSubcategory.comp_def]
    exact W.comp_mem _ _ f.property g.property

/-- Morphism property on `Type u` selecting injective functions. -/
def injectiveMorphismProp : MorphismProperty (Type u) :=
  fun X Y f ↦ Function.Injective (f : X → Y)

/-- Definitional formula for `injectiveMorphismProp`. -/
theorem injectiveMorphismProp_def :
    (injectiveMorphismProp : MorphismProperty (Type u)) =
      (fun X Y (f : X ⟶ Y) ↦ Function.Injective (f : X → Y)) :=
  rfl

/-- Characterization of morphisms satisfying `injectiveMorphismProp`. -/
@[simp, grind =]
theorem injectiveMorphismProp_iff {X Y : Type u} (f : X ⟶ Y) :
    injectiveMorphismProp f ↔ Function.Injective f :=
  Iff.rfl

/-- Identity functions are injective and injective functions are closed under composition, so
`injectiveMorphismProp` is multiplicative. -/
instance instIsMultiplicativeInjectiveMorphismProp :
    (injectiveMorphismProp : MorphismProperty (Type u)).IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hg.comp hf

/-- The category `Set₁` of types and injective functions, realized as the wide subcategory
`WideSubcategory injectiveMorphismProp` of `Type u`. -/
abbrev Set₁ : Type (u + 1) :=
  WideSubcategory (injectiveMorphismProp : MorphismProperty (Type u))

/-- The forgetful functor from `Set₁` to `Type u` is faithful. -/
theorem set₁_forget_faithful :
    (wideSubcategoryInclusion (injectiveMorphismProp : MorphismProperty (Type u))).Faithful :=
  inferInstance

/-- The forgetful functor from `Set₁` to `Type u` is not full, witnessed by the constant map
`ULift Bool → ULift Bool`. -/
theorem set₁_forget_not_full :
    ¬ (wideSubcategoryInclusion (injectiveMorphismProp : MorphismProperty (Type u))).Full := by
  intro hFull
  let bSet : Set₁.{u} := ⟨ULift.{u} Bool⟩
  let constTrue : bSet.obj ⟶ bSet.obj := ↾fun _ : ULift.{u} Bool ↦ ULift.up true
  obtain ⟨f, hf⟩ := hFull.map_surjective constTrue
  have hInj : Function.Injective f.hom := f.2
  have hEq : f.hom (ULift.up true) = f.hom (ULift.up false) := by
    have h1 : f.hom (ULift.up true) = ULift.up true :=
      congrArg (fun φ : bSet.obj ⟶ bSet.obj ↦ φ (ULift.up true)) hf
    have h2 : f.hom (ULift.up false) = ULift.up true :=
      congrArg (fun φ : bSet.obj ⟶ bSet.obj ↦ φ (ULift.up false)) hf
    exact h1.trans h2.symm
  exact absurd (congrArg ULift.down (hInj hEq)) (by decide)

/-! ### 7. Small, Locally Small Categories, `Cat`, and Size of `Set` -/

/-- If the total collection of arrows of `C` is `u`-small, then `C` is locally `u`-small: every
hom-type `A ⟶ B` is `u`-small. -/
theorem small_hom_of_small_arrows {C : Type w} [Category.{v} C]
    (h : Small.{u} (Σ A B : C, A ⟶ B)) (A B : C) : Small.{u} (A ⟶ B) :=
  small_of_injective (f := fun f : A ⟶ B ↦ (⟨A, B, f⟩ : Σ X Y : C, X ⟶ Y)) fun _ _ hEq ↦ by
    cases hEq
    rfl

/-- Every small category (`SmallCategory C`) is locally `u`-small (`Small.{u} (A ⟶ B)`). -/
theorem smallCategory_is_locally_small (C : Type u) [SmallCategory C] (A B : C) :
    Small.{u} (A ⟶ B) :=
  small_self (A ⟶ B)

/-- The category **Set** (`Type u`) is large (`¬ Small.{u} (Type u)` and its total arrow type is
not `u`-small), yet locally `u`-small (`∀ X Y : Type u, Small.{u} (X ⟶ Y)`). -/
theorem types_is_large_and_locally_small :
    ¬ Small.{u} (Type u) ∧
      ¬ Small.{u} (Σ X Y : Type u, X ⟶ Y) ∧
      (∀ X Y : Type u, Small.{u} (X ⟶ Y)) := by
  refine ⟨not_small_type.{u, u}, ?_, fun X Y ↦ small_self (X ⟶ Y)⟩
  intro hSmall
  have hTypes : Small.{u} (Type u) :=
    small_of_injective (f := fun X : Type u ↦ (⟨X, X, 𝟙 X⟩ : Σ A B : Type u, A ⟶ B))
      fun X Y hEq ↦ by
        cases hEq
        rfl
  exact not_small_type.{u, u} hTypes

/-- In `Cat.{v, u}`, morphisms are functors between categories with identities `𝟭 C` and
composition `F ⋙ G`; setting `v = u` gives the category **Cat** of `u`-small categories, while
`Cat.{u, u + 1}` models locally `u`-small categories (**LCat**). -/
theorem cat_category_laws :
    (∀ C : Cat.{v, u}, (𝟙 C : C ⟶ C).toFunctor = 𝟭 C) ∧
      (∀ {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E),
        (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor) ∧
      (∀ C D : Cat.{u, u}, Nonempty ((C ⟶ D) ≃ (C ⥤ D))) :=
  ⟨fun C ↦ Cat.Hom.id_toFunctor (C := C), fun F G ↦ Cat.Hom.comp_toFunctor F G,
    fun C D ↦ ⟨Cat.Hom.equivFunctor C D⟩⟩

/-! ### 8. Initial and Terminal Objects in `Set` -/

/-- The empty type `PEmpty : Type u` is an initial object in **Set** (`Type u`). -/
noncomputable def setIsInitialPEmpty : Limits.IsInitial (PEmpty : Type u) :=
  Limits.Types.isInitialPEmpty

/-- Definitional formula for `setIsInitialPEmpty`. -/
theorem setIsInitialPEmpty_def :
    (setIsInitialPEmpty : Limits.IsInitial (PEmpty : Type u)) = Limits.Types.isInitialPEmpty :=
  rfl

/-- Every morphism out of `PEmpty : Type u` equals the canonical morphism from
`setIsInitialPEmpty`. -/
theorem setIsInitialPEmpty_to_eq {A : Type u} (f : (PEmpty : Type u) ⟶ A) :
    f = setIsInitialPEmpty.to A :=
  setIsInitialPEmpty.hom_ext f (setIsInitialPEmpty.to A)

/-- An object `X : Type u` is initial in **Set** (`Type u`) if and only if it is empty. -/
theorem set_initial_iff_isEmpty (X : Type u) : Nonempty (Limits.IsInitial X) ↔ IsEmpty X :=
  Limits.Types.initial_iff_empty X

/-- The singleton type `PUnit : Type u` is a terminal object in **Set** (`Type u`). -/
def setIsTerminalPUnit : Limits.IsTerminal (PUnit : Type u) :=
  Limits.Types.isTerminalPUnit

/-- Definitional formula for `setIsTerminalPUnit`. -/
theorem setIsTerminalPUnit_def :
    (setIsTerminalPUnit : Limits.IsTerminal (PUnit : Type u)) = Limits.Types.isTerminalPUnit :=
  rfl

/-- Evaluation of the unique morphism into `PUnit` at any element. -/
@[simp, grind =]
theorem setIsTerminalPUnit_from_apply {A : Type u} (x : A) :
    setIsTerminalPUnit.from A x = PUnit.unit :=
  rfl

/-- An object `X : Type u` is terminal in **Set** (`Type u`) if and only if it has a unique
element (`Unique X`), given canonically by `Limits.Types.isTerminalEquivUnique`. -/
def setIsTerminalEquivUnique (X : Type u) : Limits.IsTerminal X ≃ Unique X :=
  Limits.Types.isTerminalEquivUnique X

/-- Definitional formula for `setIsTerminalEquivUnique`. -/
theorem setIsTerminalEquivUnique_def (X : Type u) :
    setIsTerminalEquivUnique X = Limits.Types.isTerminalEquivUnique X :=
  rfl

/-- Forward application of `setIsTerminalEquivUnique`. -/
@[simp, grind =]
theorem setIsTerminalEquivUnique_apply (X : Type u) (h : Limits.IsTerminal X) :
    setIsTerminalEquivUnique X h = Limits.Types.isTerminalEquivUnique X h :=
  rfl

/-- An object `X : Type u` admits a `Limits.IsTerminal X` witness if and only if `X` is a
singleton (`Nonempty (Unique X)`). -/
theorem set_terminal_iff_unique (X : Type u) :
    Nonempty (Limits.IsTerminal X) ↔ Nonempty (Unique X) :=
  (setIsTerminalEquivUnique X).nonempty_congr

/-- Every morphism into `PUnit : Type u` is the constant map to `PUnit.unit`. -/
theorem set_terminal_from_eq {A : Type u} (f : A ⟶ (PUnit : Type u)) (x : A) :
    f x = PUnit.unit :=
  Subsingleton.elim (f x) PUnit.unit

/-! ### 9. Functors, Composition, Identity, and Preorder Bijection -/

/-- Every covariant functor `F : C ⥤ D` preserves composition (`F.map (f ≫ g) = F.map f ≫ F.map g`)
and identities (`F.map (𝟙 A) = 𝟙 (F.obj A)`). -/
theorem functor_laws {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    (∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), F.map (f ≫ g) = F.map f ≫ F.map g) ∧
      (∀ A : C, F.map (𝟙 A) = 𝟙 (F.obj A)) :=
  ⟨fun f g ↦ F.map_comp f g, F.map_id⟩

/-- Every contravariant functor `F : Cᵒᵖ ⥤ D` reverses composition
(`F.map (f ≫ g).op = F.map g.op ≫ F.map f.op`) and preserves identities. -/
theorem contravariantFunctor_laws {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : Cᵒᵖ ⥤ D) :
    (∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E),
        F.map (f ≫ g).op = F.map g.op ≫ F.map f.op) ∧
      (∀ A : C, F.map (𝟙 A).op = 𝟙 (F.obj (Opposite.op A))) :=
  ⟨fun f g ↦ by rw [op_comp, F.map_comp], fun A ↦ by rw [op_id, F.map_id]⟩

/-- Construct a contravariant functor `Cᵒᵖ ⥤ D` from object and arrow assignments that reverse
composition and preserve identity morphisms. -/
def functorOfContravariant {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (obj : C → D)
    (map : ∀ {A B : C}, (A ⟶ B) → (obj B ⟶ obj A))
    (map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A))
    (map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f) :
    Cᵒᵖ ⥤ D where
  obj A := obj A.unop
  map f := map f.unop
  map_id A := map_id A.unop
  map_comp f g := map_comp g.unop f.unop

/-- Definitional formula for `functorOfContravariant`. -/
theorem functorOfContravariant_def {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (obj : C → D) (map : ∀ {A B : C}, (A ⟶ B) → (obj B ⟶ obj A))
    (map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A))
    (map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f) :
    functorOfContravariant obj map map_id map_comp =
      { obj := fun A ↦ obj A.unop
        map := fun f ↦ map f.unop
        map_id := fun A ↦ map_id A.unop
        map_comp := fun f g ↦ map_comp g.unop f.unop } :=
  rfl

/-- Object action of `functorOfContravariant`. -/
@[simp, grind =]
theorem functorOfContravariant_obj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (obj : C → D) (map : ∀ {A B : C}, (A ⟶ B) → (obj B ⟶ obj A))
    (map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A))
    (map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f)
    (A : Cᵒᵖ) :
    (functorOfContravariant obj map map_id map_comp).obj A = obj A.unop :=
  rfl

/-- Morphism action of `functorOfContravariant` on `f.op`. -/
@[simp, grind =]
theorem functorOfContravariant_map_op {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (obj : C → D) (map : ∀ {A B : C}, (A ⟶ B) → (obj B ⟶ obj A))
    (map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A))
    (map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f)
    {A B : C} (f : A ⟶ B) :
    (functorOfContravariant obj map map_id map_comp).map f.op = map f :=
  rfl

/-- Action of functor composition `F ⋙ G` and identity functor `𝟭 C` on objects and morphisms. -/
theorem functor_comp_and_id_laws {C : Type u₁} [Category.{v₁} C]
    {B : Type u₂} [Category.{v₂} B] {D : Type w} [Category* D]
    (F : C ⥤ B) (G : B ⥤ D) :
    (∀ A : C, (F ⋙ G).obj A = G.obj (F.obj A)) ∧
      (∀ {A A' : C} (f : A ⟶ A'), (F ⋙ G).map f = G.map (F.map f)) ∧
      (∀ A : C, (𝟭 C).obj A = A) ∧
      (∀ {A A' : C} (f : A ⟶ A'), (𝟭 C).map f = f) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection `(A →o B) ≃ (A ⥤ B)` between monotone functions and covariant functors
between preorder categories `(A B : Type u) [Preorder A] [Preorder B]`. -/
def preorderOrderHomEquivFunctor (A B : Type u) [Preorder A] [Preorder B] :
    (A →o B) ≃ (A ⥤ B) :=
  OrderHom.equivFunctor

/-- Definitional formula for `preorderOrderHomEquivFunctor`. -/
theorem preorderOrderHomEquivFunctor_def (A B : Type u) [Preorder A] [Preorder B] :
    preorderOrderHomEquivFunctor A B = OrderHom.equivFunctor :=
  rfl

/-- Object evaluation of the functor corresponding to a monotone map `f : A →o B`. -/
@[simp, grind =]
theorem preorderOrderHomEquivFunctor_obj {A B : Type u} [Preorder A] [Preorder B]
    (f : A →o B) (a : A) :
    (preorderOrderHomEquivFunctor A B f).obj a = f a :=
  rfl

/-- Morphism evaluation of the functor corresponding to a monotone map `f : A →o B`. -/
@[simp, grind =]
theorem preorderOrderHomEquivFunctor_map {A B : Type u} [Preorder A] [Preorder B]
    (f : A →o B) {a a' : A} (h : a ⟶ a') :
    (preorderOrderHomEquivFunctor A B f).map h = homOfLE (f.monotone (leOfHom h)) :=
  rfl

/-- Pointwise evaluation of the monotone map corresponding to a functor `F : A ⥤ B` between
preorders. -/
@[simp, grind =]
theorem preorderOrderHomEquivFunctor_symm_apply_apply {A B : Type u} [Preorder A] [Preorder B]
    (F : A ⥤ B) (a : A) :
    (preorderOrderHomEquivFunctor A B).symm F a = F.obj a :=
  rfl

/-! ### 10. Natural Transformations, Functor Category, Whiskering, and Monads -/

/-- Naturality condition for a natural transformation `α : F ⟶ G`: for each `f : A ⟶ B`, the
naturality square `F.map f ≫ α.app B = α.app A ≫ G.map f` commutes, giving a unique diagonal
morphism `F.obj A ⟶ G.obj B`. -/
theorem natTrans_naturality_laws {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G) {A B : C} (f : A ⟶ B) :
    F.map f ≫ α.app B = α.app A ≫ G.map f :=
  α.naturality f

/-- Vertical composition `NatTrans.vcomp`, identity natural transformation `NatTrans.id`, and the
category axioms of the functor category `C ⥤ D`. -/
theorem functorCategory_vcomp_and_id {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] :
    (∀ {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (A : C),
        (NatTrans.vcomp α β).app A = α.app A ≫ β.app A) ∧
      (∀ {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H), NatTrans.vcomp α β = α ≫ β) ∧
      (∀ (F : C ⥤ D) (A : C), (NatTrans.id F).app A = 𝟙 (F.obj A)) ∧
      (∀ F : C ⥤ D, NatTrans.id F = 𝟙 F) ∧
      (∀ {F G : C ⥤ D} (α : F ⟶ G), 𝟙 F ≫ α = α ∧ α ≫ 𝟙 G = α) :=
  ⟨fun α β A ↦ NatTrans.vcomp_app α β A, fun α β ↦ NatTrans.vcomp_eq_comp α β,
    fun F A ↦ NatTrans.id_app' F A, fun _ ↦ rfl, fun α ↦ ⟨Category.id_comp α, Category.comp_id α⟩⟩

/-- Component formulas for left and right whiskering of a natural transformation `η : F ⟶ G`:
`(whiskerRight η H).app A = H.map (η.app A)` and `(whiskerLeft K η).app A = η.app (K.obj A)`. -/
theorem whiskering_app_laws {C' : Type w} [Category* C']
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u} [Category.{v} E]
    (K : C' ⥤ C) {F G : C ⥤ D} (η : F ⟶ G) (H : D ⥤ E) :
    (∀ A : C, (Functor.whiskerRight η H).app A = H.map (η.app A)) ∧
      (∀ A' : C', (Functor.whiskerLeft K η).app A' = η.app (K.obj A')) :=
  ⟨fun A ↦ Functor.whiskerRight_app η H A, fun A' ↦ Functor.whiskerLeft_app K η A'⟩

/-- Every `CategoryTheory.Monad C` satisfies the three natural-transformation coherence diagrams
(left unit, right unit, and associativity) expressed via `whiskerLeft` and `whiskerRight`. -/
theorem monad_natTrans_diagrams {C : Type u} [Category.{v} C] (T : Monad C) :
    (Functor.whiskerLeft T.toFunctor T.η ≫ T.μ = 𝟙 T.toFunctor) ∧
      (Functor.whiskerRight T.η T.toFunctor ≫ T.μ = 𝟙 T.toFunctor) ∧
      (Functor.whiskerRight T.μ T.toFunctor ≫ T.μ =
        Functor.whiskerLeft T.toFunctor T.μ ≫ T.μ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext A
    exact T.left_unit A
  · ext A
    exact T.right_unit A
  · ext A
    exact T.assoc A

/-- Equivalence between the functor-level monad diagrams and their componentwise equations
`left_unit`, `right_unit`, and `assoc` at every object `A : C`. -/
theorem monad_component_diagrams_iff {C : Type u} [Category.{v} C] (T : Monad C) :
    ((Functor.whiskerLeft T.toFunctor T.η ≫ T.μ = 𝟙 T.toFunctor) ↔
        ∀ A : C, T.η.app (T.obj A) ≫ T.μ.app A = 𝟙 (T.obj A)) ∧
      ((Functor.whiskerRight T.η T.toFunctor ≫ T.μ = 𝟙 T.toFunctor) ↔
        ∀ A : C, T.map (T.η.app A) ≫ T.μ.app A = 𝟙 (T.obj A)) ∧
      ((Functor.whiskerRight T.μ T.toFunctor ≫ T.μ =
          Functor.whiskerLeft T.toFunctor T.μ ≫ T.μ) ↔
        ∀ A : C, T.map (T.μ.app A) ≫ T.μ.app A = T.μ.app (T.obj A) ≫ T.μ.app A) :=
  ⟨⟨fun h A ↦ congrArg (fun τ : T.toFunctor ⟶ T.toFunctor ↦ τ.app A) h,
      fun h ↦ by ext A; exact h A⟩,
    ⟨fun h A ↦ congrArg (fun τ : T.toFunctor ⟶ T.toFunctor ↦ τ.app A) h,
      fun h ↦ by ext A; exact h A⟩,
    ⟨fun h A ↦ congrArg (fun τ : (T.toFunctor ⋙ T.toFunctor) ⋙ T.toFunctor ⟶ T.toFunctor ↦
        τ.app A) h,
      fun h ↦ by ext A; exact h A⟩⟩

/-- Concrete non-trivial witness: the Giry monad `MeasCat.Giry` on `MeasCat`
satisfies the three natural-transformation monad coherence diagrams. -/
theorem giryMonad_natTrans_diagrams :
    (Functor.whiskerLeft MeasCat.Giry.{u}.toFunctor
        MeasCat.Giry.{u}.η ≫ MeasCat.Giry.{u}.μ =
      𝟙 MeasCat.Giry.{u}.toFunctor) ∧
      (Functor.whiskerRight MeasCat.Giry.{u}.η
          MeasCat.Giry.{u}.toFunctor ≫ MeasCat.Giry.{u}.μ =
        𝟙 MeasCat.Giry.{u}.toFunctor) ∧
      (Functor.whiskerRight MeasCat.Giry.{u}.μ
          MeasCat.Giry.{u}.toFunctor ≫ MeasCat.Giry.{u}.μ =
        Functor.whiskerLeft MeasCat.Giry.{u}.toFunctor
          MeasCat.Giry.{u}.μ ≫ MeasCat.Giry.{u}.μ) :=
  monad_natTrans_diagrams MeasCat.Giry.{u}

end Papers.arxiv_2111_13837
