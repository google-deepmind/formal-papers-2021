module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Papers.arxiv_2107_14581.Causality
public import Papers.arxiv_2107_14581.HOPT
public import Papers.arxiv_2107_14581.Toolbox
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# The Emergence of `*`-Autonomy in Higher Order Process Theories

Lean 4 formalization (under standard Lean axioms) of Section 5 ("The emergence of `*`-autonomy",
Theorems 6–8), Appendix H ("Adjoint dynamics and double duals"), Appendix I ("Lifting isomorphism
with double dual"), and Erratum 4 (Theorem 8's `[I ⇒ (I ⇒ A)]` typographical error refuted on
`(Type, ⊤)` and repaired to `[(A ⇒ I) ⇒ I]`) of Matt Wilson and Giulio Chiribella, *Causality in
Higher Order Process Theories* (`arXiv:2107.14581v2`).

## Main declarations

- `Papers.arxiv_2107_14581.preIso`, `Papers.arxiv_2107_14581.unitIhomIso`,
  `Papers.arxiv_2107_14581.ihom_map_eq_compManip`,
  `Papers.arxiv_2107_14581.pre_app_eq_compManip`: unit-hom isomorphism `X ≅ (𝟙_ C ⟶[C] X)`,
  contravariant internal-hom isomorphism, and `compManip`/`staticState` decompositions.
- `Papers.arxiv_2107_14581.liftingMap_eq_of_doubleDualMap`,
  `Papers.arxiv_2107_14581.liftingMap_eq_compManip`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_of_isDoubleDualEquiv`,
  `Papers.arxiv_2107_14581.doubleDualMap_eq_of_liftingMap_unit`,
  `Papers.arxiv_2107_14581.doubleDualMap_eq_compManip_unit`,
  `Papers.arxiv_2107_14581.isDoubleDualEquiv_of_hasAdjointDynamics_unit`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_unit_iff_isDoubleDualEquiv_obj`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_forall_iff_unit`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_unit_iff_isDoubleDualEquiv`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_forall_iff_isDoubleDualEquiv`,
  `Papers.arxiv_2107_14581.hasAdjointDynamics_forall_iff_isStarAutonomous`: Theorem 6 and
  Appendix H equivalences between adjoint dynamics and double-dual equivalence.
- `Papers.arxiv_2107_14581.isDoubleDualEquiv_dual`, `Papers.arxiv_2107_14581.mMap`,
  `Papers.arxiv_2107_14581.mIso`, `Papers.arxiv_2107_14581.doubleDualMap_ihom_eq`,
  `Papers.arxiv_2107_14581.preservesDoubleDualEquiv_ihom_of_tensor`: Theorem 7 and Appendix I
  lifting of canonical double-dual equivalence from `⊗` to `⟶[C]`.
- `Papers.arxiv_2107_14581.unitDoubleIhomMap`, `Papers.arxiv_2107_14581.type_isTightCSMC_top`,
  `Papers.arxiv_2107_14581.type_isDoubleDualEquiv_iff`,
  `Papers.arxiv_2107_14581.type_preservesDoubleDualEquiv_tensor`,
  `Papers.arxiv_2107_14581.type_not_isStarAutonomous`,
  `Papers.arxiv_2107_14581.theorem8_literal_counterexample`,
  `Papers.arxiv_2107_14581.isDoubleDualEquiv_of_iso`,
  `Papers.arxiv_2107_14581.isDoubleDualEquiv_of_generatedByHOPT`,
  `Papers.arxiv_2107_14581.isStarAutonomous_of_isEssentiallyTightCSMC`,
  `Papers.arxiv_2107_14581.isStarAutonomous_of_isTightCSMC`: Erratum 4 counterexample on
  `(Type, ⊤)` and sharp repaired Theorem 8.

## Source correspondence

- Section 5 (Theorems 6–8), Appendix H (`figs/adjoint_2.tikz`, `figs/adjoint_3_a.tikz`,
  `figs/adjoint_4.tikz`, `figs/adjoint5_a.tikz`), and Appendix I (`figs/can4.tikz`,
  `figs/can7.tikz`, `figs/can8.tikz`, `figs/can5_a.tikz`, `figs/can2a.tikz`,
  `figs/can2b_a.tikz`).

## Formalization Notes

- **Erratum 4 (Theorem 8 codomain typo)**: In Section 5, Theorem 8 writes the first-order
  hypothesis as invertibility of `d_A : A → [I ⇒ (I ⇒ A)]` instead of `d_A : A → [(A ⇒ I) ⇒ I]`
  (whereas the Introduction and Section 5 prose state equivalence to `(A ⇒ I) ⇒ I`). The canonical
  morphism `unitDoubleIhomMap A : A ⟶ (𝟙_ C ⟶[C] (𝟙_ C ⟶[C] A))` is an isomorphism in *every*
  closed symmetric monoidal category. On `(Type, ⊤)`, tightness holds, `unitDoubleIhomMap A` is an
  isomorphism for all `A`, and `⊗` preserves `IsDoubleDualEquiv` (`Nonempty (Unique X)`), yet
  `Type` is not `*`-autonomous (`theorem8_literal_counterexample`). Replacing the base hypothesis
  with `IsDoubleDualEquiv A` yields `isStarAutonomous_of_isTightCSMC` and
  `isStarAutonomous_of_isEssentiallyTightCSMC`.
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory SymmetricCategory

universe v u

/-! ### Unit-Hom Isomorphism and Manipulation Supermap Decompositions -/

section PreIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Contravariant functoriality of `MonoidalClosed.pre` on isomorphisms. -/
def preIso {X Y : C} (e : X ≅ Y) (Z : C) : (Y ⟶[C] Z) ≅ (X ⟶[C] Z) where
  hom := (MonoidalClosed.pre e.hom).app Z
  inv := (MonoidalClosed.pre e.inv).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]

@[simp]
theorem preIso_hom {X Y : C} (e : X ≅ Y) (Z : C) :
    (preIso e Z).hom = (MonoidalClosed.pre e.hom).app Z := by rfl

@[simp]
theorem preIso_inv {X Y : C} (e : X ≅ Y) (Z : C) :
    (preIso e Z).inv = (MonoidalClosed.pre e.inv).app Z := by rfl

private lemma isIso_pre_app {X Y : C} (f : X ⟶ Y) [IsIso f] (Z : C) :
    IsIso ((MonoidalClosed.pre f).app Z) :=
  (preIso (asIso f) Z).isIso_hom

end PreIso

section UnitIhomAndManipBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

@[reassoc]
private lemma whiskerRight_ihom_map_comp_csmcEps (X : C) {Y Z : C} (g : Y ⟶ Z) :
    ((ihom X).map g ▷ X) ≫ csmcEps X Z = csmcEps X Y ≫ g := by
  have hnat := (ihom.ev X).naturality g
  dsimp at hnat
  rw [csmcEps_def, csmcEps_def, braiding_naturality_left_assoc, hnat, Category.assoc]

@[reassoc]
private lemma whiskerRight_pre_app_comp_csmcEps {W X : C} (f : W ⟶ X) (Z : C) :
    ((MonoidalClosed.pre f).app Z ▷ W) ≫ csmcEps W Z = ((X ⟶[C] Z) ◁ f) ≫ csmcEps X Z := by
  rw [csmcEps_def, csmcEps_def, braiding_naturality_left_assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev, ← braiding_naturality_right_assoc]

@[reassoc]
private lemma whiskerRight_staticCurryIso_inv_comp_csmcEps (X Y Z : C) :
    (((staticCurryIso X Y Z).inv ▷ X) ▷ Y) ≫ (csmcEps X (Y ⟶[C] Z) ▷ Y) ≫ csmcEps Y Z =
      (α_ ((X ⊗ Y) ⟶[C] Z) X Y).hom ≫ csmcEps (X ⊗ Y) Z := by
  have hspec :
      (csmcEps X (Y ⟶[C] Z) ▷ Y) ≫ csmcEps Y Z =
        (α_ (X ⟶[C] (Y ⟶[C] Z)) X Y).hom ≫ (staticCurry X Y Z ▷ (X ⊗ Y)) ≫
          csmcEps (X ⊗ Y) Z := by
    rw [← Iso.cancel_iso_inv_left (α_ (X ⟶[C] (Y ⟶[C] Z)) X Y), Iso.inv_hom_id_assoc,
      staticCurry_spec]
  rw [hspec, associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← staticCurryIso_hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Post-composition `(ihom X).map g` expressed via the sequential composition supermap `compManip`
and the static state `staticState g` of `HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem ihom_map_eq_compManip (X : C) {Y Z : C} (g : Y ⟶ Z) :
    (ihom X).map g =
      (λ_ (X ⟶[C] Y)).inv ≫
        ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState g ▷ (X ⟶[C] Y)) ≫
        (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip X Y Z := by
  let H := HigherOrderProcessTheory.ofMonoidalClosed (C := C)
  have heps : ∀ U V : C, csmcEps U V = H.eps U V := fun U V ↦ csmcEps_def U V
  apply csmcEps_completelyInjective
  rw [whiskerRight_ihom_map_comp_csmcEps, heps X Z]
  change csmcEps X Y ≫ g =
    (((λ_ (H.ihomObj X Y)).inv ≫ (H.staticState g ▷ H.ihomObj X Y) ≫ H.compManip X Y Z) ▷ X) ≫
      H.eps X Z
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, H.compManip_spec,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, H.staticState_spec,
    leftUnitor_naturality_assoc, ← heps X Y]
  have hcoh :
      ((λ_ (H.ihomObj X Y)).inv ▷ X) ≫ (α_ (𝟙_ C) (H.ihomObj X Y) X).hom ≫
        (λ_ (H.ihomObj X Y ⊗ X)).hom = 𝟙 (H.ihomObj X Y ⊗ X) := by
    monoidal_coherence
  rw [reassoc_of% hcoh]
  rfl

/-- Pre-composition `(MonoidalClosed.pre f).app Z` expressed via the sequential composition
supermap `compManip` and the static state `staticState f` of
`HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem pre_app_eq_compManip {W X : C} (f : W ⟶ X) (Z : C) :
    (MonoidalClosed.pre f).app Z =
      (ρ_ (X ⟶[C] Z)).inv ≫
        ((X ⟶[C] Z) ◁ (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState f) ≫
        (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip W X Z := by
  let H := HigherOrderProcessTheory.ofMonoidalClosed (C := C)
  have heps : ∀ U V : C, csmcEps U V = H.eps U V := fun U V ↦ csmcEps_def U V
  apply csmcEps_completelyInjective
  rw [whiskerRight_pre_app_comp_csmcEps, heps W Z]
  change ((X ⟶[C] Z) ◁ f) ≫ csmcEps X Z =
    (((ρ_ (H.ihomObj X Z)).inv ≫ (H.ihomObj X Z ◁ H.staticState f) ≫ H.compManip W X Z) ▷ W) ≫
      H.eps W Z
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, H.compManip_spec,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, H.staticState_spec,
    whiskerLeft_comp_assoc, ← heps X Z]
  have hcoh :
      ((ρ_ (H.ihomObj X Z)).inv ▷ W) ≫ (α_ (H.ihomObj X Z) (𝟙_ C) W).hom ≫
        (H.ihomObj X Z ◁ (λ_ W).hom) = 𝟙 (H.ihomObj X Z ⊗ W) := by
    monoidal_coherence
  rw [reassoc_of% hcoh]
  rfl

private lemma csmcCurry_rightUnitor_eq_eta (X : C) :
    csmcCurry (ρ_ X).hom = (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).eta X := by
  apply csmcEps_completelyInjective
  rw [whiskerRight_csmcCurry_comp_csmcEps, csmcEps_def]
  exact ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).whiskerRight_eta_comp_eps X).symm

/-- Canonical unit-hom isomorphism `X ≅ (𝟙_ C ⟶[C] X)` between dynamic objects and unit-input
internal hom objects in a closed symmetric monoidal category. -/
def unitIhomIso (X : C) : X ≅ (𝟙_ C ⟶[C] X) where
  hom := csmcCurry (ρ_ X).hom
  inv := (ρ_ (𝟙_ C ⟶[C] X)).inv ≫ csmcEps (𝟙_ C) X
  hom_inv_id := by
    rw [csmcCurry_rightUnitor_eq_eta, csmcEps_def]
    exact (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).eta_comp_unitInsertion X
  inv_hom_id := by
    rw [csmcCurry_rightUnitor_eq_eta, csmcEps_def]
    exact (Category.assoc _ _ _).trans
      ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).unitInsertion_comp_eta X)

@[simp]
theorem unitIhomIso_hom (X : C) :
    (unitIhomIso X).hom = csmcCurry (ρ_ X).hom := by rfl

@[simp]
theorem unitIhomIso_inv (X : C) :
    (unitIhomIso X).inv = (ρ_ (𝟙_ C ⟶[C] X)).inv ≫ csmcEps (𝟙_ C) X := by rfl

/-- `(unitIhomIso X).hom` agrees with `eta X` of `HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem unitIhomIso_hom_eq_eta (X : C) :
    (unitIhomIso X).hom = (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).eta X :=
  csmcCurry_rightUnitor_eq_eta X

end UnitIhomAndManipBridge

/-! ### Section 5 (Theorem 6) and Appendix H: Adjoint Dynamics and Double Duals

Diagrammatic decompositions matching `figs/adjoint_2.tikz`, `figs/adjoint_3_a.tikz`,
`figs/adjoint_4.tikz`, and `figs/adjoint5_a.tikz`. -/

section Theorem6AndAppendixH

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

private lemma liftingDecomp_doubleInsert (A B : C) :
    ((((ihom A).map (TauCeti.doubleDualMap B) ≫
          staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C) ≫
          (MonoidalClosed.pre (β_ (B ⟶[C] 𝟙_ C) A).hom).app (𝟙_ C) ≫
          (staticCurryIso (B ⟶[C] 𝟙_ C) A (𝟙_ C)).inv) ▷ (B ⟶[C] 𝟙_ C)) ▷ A) ≫
      (csmcEps (B ⟶[C] 𝟙_ C) (A ⟶[C] 𝟙_ C) ▷ A) ≫ csmcEps A (𝟙_ C) =
      liftingRhs A B := by
  rw [liftingRhs_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whiskerRight_staticCurryIso_inv_comp_csmcEps]
  rw [← comp_whiskerRight_assoc, associator_naturality_left_assoc,
    whiskerRight_pre_app_comp_csmcEps]
  rw [← comp_whiskerRight, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    comp_whiskerRight_assoc, staticCurry_spec]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    whiskerRight_ihom_map_comp_csmcEps, comp_whiskerRight_assoc, doubleDualMap_csmcEps]

private lemma doubleDualDecomp_insert (B : C) :
    (((unitIhomIso B).hom ≫ liftingMap (𝟙_ C) B ≫
        (ihom (B ⟶[C] 𝟙_ C)).map (unitIhomIso (𝟙_ C)).inv) ▷
        (B ⟶[C] 𝟙_ C)) ≫ csmcEps (B ⟶[C] 𝟙_ C) (𝟙_ C) =
      (β_ B (B ⟶[C] 𝟙_ C)).hom ≫ csmcEps B (𝟙_ C) := by
  simp only [comp_whiskerRight_assoc, whiskerRight_ihom_map_comp_csmcEps, unitIhomIso_inv]
  rw [← Category.assoc (csmcEps (B ⟶[C] 𝟙_ C) (𝟙_ C ⟶[C] 𝟙_ C)),
    rightUnitor_inv_naturality (csmcEps (B ⟶[C] 𝟙_ C) (𝟙_ C ⟶[C] 𝟙_ C))]
  slice_lhs 2 3 => rw [rightUnitor_inv_naturality]
  slice_lhs 1 2 => rw [rightUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [liftingMap_spec (𝟙_ C) B, liftingRhs_def, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    unitIhomIso_hom, whiskerRight_csmcCurry_comp_csmcEps]
  have hcoh :
      (ρ_ (B ⊗ (B ⟶[C] 𝟙_ C))).inv ≫
        (α_ B (B ⟶[C] 𝟙_ C) (𝟙_ C)).hom ≫
        (B ◁ (β_ (B ⟶[C] 𝟙_ C) (𝟙_ C)).hom) ≫
        (α_ B (𝟙_ C) (B ⟶[C] 𝟙_ C)).inv ≫
        ((ρ_ B).hom ▷ (B ⟶[C] 𝟙_ C)) =
        𝟙 (B ⊗ (B ⟶[C] 𝟙_ C)) := by
    rw [braiding_tensorUnit_right]
    monoidal_coherence
  rw [reassoc_of% hcoh]

/-- Explicit decomposition of `liftingMap A B` into post-composition with `TauCeti.doubleDualMap B`,
`staticCurry`, pre-composition with the symmetry braiding, and `(staticCurryIso ...).inv`. -/
theorem liftingMap_eq_of_doubleDualMap (A B : C) :
    liftingMap A B =
      (ihom A).map (TauCeti.doubleDualMap B) ≫
        staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C) ≫
        (MonoidalClosed.pre (β_ (B ⟶[C] 𝟙_ C) A).hom).app (𝟙_ C) ≫
        (staticCurryIso (B ⟶[C] 𝟙_ C) A (𝟙_ C)).inv :=
  (existsUnique_liftingMap A B).unique (liftingMap_spec A B) (liftingDecomp_doubleInsert A B)

/-- `compManip` / `staticState` decomposition of `liftingMap A B` in
`HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem liftingMap_eq_compManip (A B : C) :
    liftingMap A B =
      ((λ_ (A ⟶[C] B)).inv ≫
          ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState
            (TauCeti.doubleDualMap B) ▷ (A ⟶[C] B)) ≫
          (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip
            A B ((B ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) ≫
        staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C) ≫
        ((ρ_ ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C)).inv ≫
          (((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C) ◁
            (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState
              (β_ (B ⟶[C] 𝟙_ C) A).hom) ≫
          (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip
            ((B ⟶[C] 𝟙_ C) ⊗ A) (A ⊗ (B ⟶[C] 𝟙_ C)) (𝟙_ C)) ≫
        (staticCurryIso (B ⟶[C] 𝟙_ C) A (𝟙_ C)).inv := by
  rw [liftingMap_eq_of_doubleDualMap A B, ihom_map_eq_compManip A (TauCeti.doubleDualMap B),
    pre_app_eq_compManip (β_ (B ⟶[C] 𝟙_ C) A).hom (𝟙_ C)]
  rfl

/-- If `B` is canonically equivalent to its double dual, then `C` has adjoint dynamics between `A`
and `B` for every object `A`. -/
theorem hasAdjointDynamics_of_isDoubleDualEquiv {A B : C} (hB : IsDoubleDualEquiv B) :
    HasAdjointDynamics A B := by
  have _ : IsIso (TauCeti.doubleDualMap B) := (isDoubleDualEquiv_iff B).mp hB
  have _ : IsIso ((MonoidalClosed.pre (β_ (B ⟶[C] 𝟙_ C) A).hom).app (𝟙_ C)) :=
    isIso_pre_app _ _
  rw [hasAdjointDynamics_iff, liftingMap_eq_of_doubleDualMap A B]
  infer_instance

/-- Explicit decomposition of `TauCeti.doubleDualMap B` via `(unitIhomIso B).hom`,
`liftingMap (𝟙_ C) B`, and post-composition with `(unitIhomIso (𝟙_ C)).inv`. -/
theorem doubleDualMap_eq_of_liftingMap_unit (B : C) :
    TauCeti.doubleDualMap B =
      (unitIhomIso B).hom ≫
        liftingMap (𝟙_ C) B ≫
        (ihom (B ⟶[C] 𝟙_ C)).map (unitIhomIso (𝟙_ C)).inv :=
  (existsUnique_doubleDualMap B).unique (doubleDualMap_csmcEps B) (doubleDualDecomp_insert B)

/-- `compManip` / `staticState` decomposition of `TauCeti.doubleDualMap B` via `eta B` and
`liftingMap (𝟙_ C) B` in `HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem doubleDualMap_eq_compManip_unit (B : C) :
    TauCeti.doubleDualMap B =
      (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).eta B ≫
        liftingMap (𝟙_ C) B ≫
        ((λ_ ((B ⟶[C] 𝟙_ C) ⟶[C] (𝟙_ C ⟶[C] 𝟙_ C))).inv ≫
          ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState
            (unitIhomIso (𝟙_ C)).inv ▷ ((B ⟶[C] 𝟙_ C) ⟶[C] (𝟙_ C ⟶[C] 𝟙_ C))) ≫
          (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip
            (B ⟶[C] 𝟙_ C) (𝟙_ C ⟶[C] 𝟙_ C) (𝟙_ C)) := by
  rw [doubleDualMap_eq_of_liftingMap_unit B, unitIhomIso_hom_eq_eta B,
    ihom_map_eq_compManip (B ⟶[C] 𝟙_ C) (unitIhomIso (𝟙_ C)).inv]
  rfl

/-- If `C` has adjoint dynamics between `𝟙_ C` and `B`, then `B` is canonically equivalent to its
double dual. -/
theorem isDoubleDualEquiv_of_hasAdjointDynamics_unit {B : C}
    (hB : HasAdjointDynamics (𝟙_ C) B) : IsDoubleDualEquiv B := by
  have _ : IsIso (liftingMap (𝟙_ C) B) := (hasAdjointDynamics_iff (𝟙_ C) B).mp hB
  rw [isDoubleDualEquiv_iff, doubleDualMap_eq_of_liftingMap_unit B]
  infer_instance

/-- Objectwise equivalence: `C` has adjoint dynamics between `𝟙_ C` and `B` if and only if `B` is
canonically equivalent to its double dual. -/
theorem hasAdjointDynamics_unit_iff_isDoubleDualEquiv_obj (B : C) :
    HasAdjointDynamics (𝟙_ C) B ↔ IsDoubleDualEquiv B :=
  ⟨isDoubleDualEquiv_of_hasAdjointDynamics_unit, hasAdjointDynamics_of_isDoubleDualEquiv⟩

/-- Equivalence between `IsStarAutonomous C` and universal `IsDoubleDualEquiv`. -/
theorem isStarAutonomous_iff_forall_isDoubleDualEquiv :
    IsStarAutonomous C ↔ ∀ B : C, IsDoubleDualEquiv B := by
  simp only [isStarAutonomous_iff, isDoubleDualEquiv_iff]

/-- Having adjoint dynamics between all pairs `(A, B)` is equivalent to having adjoint dynamics
between `𝟙_ C` and `B` for every object `B`. -/
theorem hasAdjointDynamics_forall_iff_unit :
    (∀ A B : C, HasAdjointDynamics A B) ↔ (∀ B : C, HasAdjointDynamics (𝟙_ C) B) :=
  ⟨fun h B ↦ h (𝟙_ C) B, fun h _ B ↦
    hasAdjointDynamics_of_isDoubleDualEquiv
      (isDoubleDualEquiv_of_hasAdjointDynamics_unit (h B))⟩

/-- Having adjoint dynamics between `𝟙_ C` and `B` for all `B` is equivalent to every object `B`
being canonically equivalent to its double dual. -/
theorem hasAdjointDynamics_unit_iff_isDoubleDualEquiv :
    (∀ B : C, HasAdjointDynamics (𝟙_ C) B) ↔ (∀ B : C, IsDoubleDualEquiv B) :=
  forall_congr' hasAdjointDynamics_unit_iff_isDoubleDualEquiv_obj

/-- Having adjoint dynamics between all pairs `(A, B)` is equivalent to every object `B` being
canonically equivalent to its double dual. -/
theorem hasAdjointDynamics_forall_iff_isDoubleDualEquiv :
    (∀ A B : C, HasAdjointDynamics A B) ↔ (∀ B : C, IsDoubleDualEquiv B) :=
  hasAdjointDynamics_forall_iff_unit.trans hasAdjointDynamics_unit_iff_isDoubleDualEquiv

/-- Having adjoint dynamics between all pairs `(A, B)` is equivalent to `C` being
`*`-autonomous with global dualising object `𝟙_ C`. -/
theorem hasAdjointDynamics_forall_iff_isStarAutonomous :
    (∀ A B : C, HasAdjointDynamics A B) ↔ IsStarAutonomous C :=
  hasAdjointDynamics_forall_iff_isDoubleDualEquiv.trans
    isStarAutonomous_iff_forall_isDoubleDualEquiv.symm

end Theorem6AndAppendixH

/-! ### Section 5 (Theorem 7) and Appendix I: Lifting Canonical Isomorphisms

Diagrammatic factorizations matching `figs/can4.tikz`, `figs/can7.tikz`, `figs/can8.tikz`,
`figs/can5_a.tikz`, `figs/can2a.tikz`, and `figs/can2b_a.tikz`. -/

section Theorem7AndAppendixI

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- If `B` is canonically equivalent to its double dual, then its dual `B ⟶[C] 𝟙_ C` is also
canonically equivalent to its double dual. -/
theorem isDoubleDualEquiv_dual {B : C} (hB : IsDoubleDualEquiv B) :
    IsDoubleDualEquiv (B ⟶[C] 𝟙_ C) := by
  have _ : IsIso (TauCeti.doubleDualMap B) := (isDoubleDualEquiv_iff B).mp hB
  rw [isDoubleDualEquiv_iff]
  have hEq :
      TauCeti.doubleDualMap (B ⟶[C] 𝟙_ C) =
        (MonoidalClosed.pre (inv (TauCeti.doubleDualMap B))).app (𝟙_ C) := by
    have hcomp := (preIso (asIso (TauCeti.doubleDualMap B)) (𝟙_ C)).hom_inv_id
    rw [preIso_hom, preIso_inv, asIso_hom, asIso_inv] at hcomp
    rw [← Category.comp_id (TauCeti.doubleDualMap (B ⟶[C] 𝟙_ C)), ← hcomp, ← Category.assoc,
      TauCeti.doubleDualMap_comp_pre_doubleDualMap B, Category.id_comp]
  rw [hEq]
  exact isIso_pre_app (inv (TauCeti.doubleDualMap B)) (𝟙_ C)

/-- Canonical auxiliary morphism `m_{AB} : (A ⟶[C] B) ⟶ ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C)` built
from post-composition with `TauCeti.doubleDualMap B` followed by `staticCurry`. -/
def mMap (A B : C) : (A ⟶[C] B) ⟶ ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C) :=
  (ihom A).map (TauCeti.doubleDualMap B) ≫ staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C)

/-- Definition of `mMap`. -/
theorem mMap_def (A B : C) :
    mMap A B = (ihom A).map (TauCeti.doubleDualMap B) ≫ staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C) := by
  rfl

/-- `compManip` / `staticState` decomposition of `mMap A B` in
`HigherOrderProcessTheory.ofMonoidalClosed`. -/
theorem mMap_eq_compManip (A B : C) :
    mMap A B =
      (λ_ (A ⟶[C] B)).inv ≫
        ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticState
          (TauCeti.doubleDualMap B) ▷ (A ⟶[C] B)) ≫
        (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).compManip
          A B ((B ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) ≫
        staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C) := by
  rw [mMap_def, ihom_map_eq_compManip]
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- Canonical isomorphism `(A ⟶[C] B) ≅ ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C)` induced by `mMap A B`
when `B` is canonically equivalent to its double dual. -/
noncomputable def mIso (A B : C) (hB : IsDoubleDualEquiv B) :
    (A ⟶[C] B) ≅ ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C) :=
  let _ : IsIso (TauCeti.doubleDualMap B) := (isDoubleDualEquiv_iff B).mp hB
  { hom := mMap A B
    inv := (staticCurryIso A (B ⟶[C] 𝟙_ C) (𝟙_ C)).inv ≫
      (ihom A).map (inv (TauCeti.doubleDualMap B))
    hom_inv_id := by
      rw [mMap_def, Category.assoc, ← Category.assoc (staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C)),
        ← staticCurryIso_hom, Iso.hom_inv_id, Category.id_comp, ← CategoryTheory.Functor.map_comp,
        IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    inv_hom_id := by
      rw [mMap_def, Category.assoc, ← Category.assoc ((ihom A).map _),
        ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← staticCurryIso_hom, Iso.inv_hom_id] }

@[simp]
theorem mIso_hom (A B : C) (hB : IsDoubleDualEquiv B) :
    (mIso A B hB).hom = mMap A B := by rfl

/-- Formula for `(mIso A B hB).inv` when `TauCeti.doubleDualMap B` is invertible. -/
theorem mIso_inv_eq (A B : C) (hB : IsDoubleDualEquiv B) [IsIso (TauCeti.doubleDualMap B)] :
    (mIso A B hB).inv =
      (staticCurryIso A (B ⟶[C] 𝟙_ C) (𝟙_ C)).inv ≫
        (ihom A).map (inv (TauCeti.doubleDualMap B)) := by
  let rhs := (staticCurryIso A (B ⟶[C] 𝟙_ C) (𝟙_ C)).inv ≫
    (ihom A).map (inv (TauCeti.doubleDualMap B))
  change (mIso A B hB).inv = rhs
  rw [← Category.id_comp rhs, ← (mIso A B hB).inv_hom_id_assoc rhs, mIso_hom, mMap_def]
  dsimp [rhs]
  rw [Category.assoc, ← Category.assoc (staticCurry A (B ⟶[C] 𝟙_ C) (𝟙_ C)),
    ← staticCurryIso_hom, Iso.hom_inv_id, Category.id_comp, Category.id_comp,
    ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Factorization of `TauCeti.doubleDualMap (A ⟶[C] B)` through `mMap A B`,
`TauCeti.doubleDualMap ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C)`, and double pre-composition by
`(mIso A B hB).inv`. -/
theorem doubleDualMap_ihom_eq (A B : C) (hB : IsDoubleDualEquiv B) :
    TauCeti.doubleDualMap (A ⟶[C] B) =
      mMap A B ≫
        TauCeti.doubleDualMap ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C) ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre (mIso A B hB).inv).app (𝟙_ C))).app (𝟙_ C) := by
  have hnat := TauCeti.doubleDualMap_naturality (mMap A B)
  have hcancel :
      (MonoidalClosed.pre ((MonoidalClosed.pre (mMap A B)).app (𝟙_ C))).app (𝟙_ C) ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre (mIso A B hB).inv).app (𝟙_ C))).app (𝟙_ C) =
        𝟙 (((A ⟶[C] B) ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) := by
    rw [← mIso_hom A B hB]
    exact (preIso (preIso (mIso A B hB) (𝟙_ C)) (𝟙_ C)).hom_inv_id
  rw [← Category.comp_id (TauCeti.doubleDualMap (A ⟶[C] B)), ← hcancel, ← Category.assoc,
    ← hnat, Category.assoc]

/-- Lifting canonical isomorphisms: if the tensor product `⊗` preserves equivalence with double
duals, then the internal hom `⟶[C]` also preserves equivalence with double duals. -/
theorem preservesDoubleDualEquiv_ihom_of_tensor
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y)) :
    PreservesDoubleDualEquiv (fun X Y : C ↦ X ⟶[C] Y) := by
  rw [preservesDoubleDualEquiv_iff] at hTensor ⊢
  intro A B hA hB
  have hDualB : IsDoubleDualEquiv (B ⟶[C] 𝟙_ C) := isDoubleDualEquiv_dual hB
  have hTens : IsDoubleDualEquiv (A ⊗ (B ⟶[C] 𝟙_ C)) := hTensor A (B ⟶[C] 𝟙_ C) hA hDualB
  have hMid : IsDoubleDualEquiv ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C) := isDoubleDualEquiv_dual hTens
  have _ : IsIso (TauCeti.doubleDualMap ((A ⊗ (B ⟶[C] 𝟙_ C)) ⟶[C] 𝟙_ C)) :=
    (isDoubleDualEquiv_iff _).mp hMid
  have _ : IsIso (mMap A B) := by
    rw [← mIso_hom A B hB]
    infer_instance
  have _ : IsIso ((MonoidalClosed.pre (mIso A B hB).inv).app (𝟙_ C)) :=
    isIso_pre_app _ _
  have _ : IsIso
      ((MonoidalClosed.pre ((MonoidalClosed.pre (mIso A B hB).inv).app (𝟙_ C))).app (𝟙_ C)) :=
    isIso_pre_app _ _
  rw [isDoubleDualEquiv_iff, doubleDualMap_ihom_eq A B hB]
  infer_instance

end Theorem7AndAppendixI

/-! ### Section 5 (Theorem 8) and Erratum 4: Tight HOPTs and Counterexample on `(Type, ⊤)` -/

section Theorem8AndErratum4

section GeneralCSMC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Canonical double-unit-insertion morphism `A ⟶ (𝟙_ C ⟶[C] (𝟙_ C ⟶[C] A))` corresponding to the
codomain `I ⟶[C] (I ⟶[C] A)` in a closed symmetric monoidal category. -/
def unitDoubleIhomMap (A : C) : A ⟶ (𝟙_ C ⟶[C] (𝟙_ C ⟶[C] A)) :=
  (unitIhomIso A).hom ≫ (unitIhomIso (𝟙_ C ⟶[C] A)).hom

/-- Definition of `unitDoubleIhomMap`. -/
theorem unitDoubleIhomMap_def (A : C) :
    unitDoubleIhomMap A = (unitIhomIso A).hom ≫ (unitIhomIso (𝟙_ C ⟶[C] A)).hom := by rfl

/-- `unitDoubleIhomMap A` agrees with applying `(ihom (𝟙_ C)).map (unitIhomIso A).hom` after
`(unitIhomIso A).hom`. -/
theorem unitDoubleIhomMap_eq_ihom_map (A : C) :
    unitDoubleIhomMap A = (unitIhomIso A).hom ≫ (ihom (𝟙_ C)).map (unitIhomIso A).hom := by
  apply csmcEps_completelyInjective
  simp only [unitDoubleIhomMap_def, unitIhomIso_hom, comp_whiskerRight_assoc,
    whiskerRight_csmcCurry_comp_csmcEps, whiskerRight_ihom_map_comp_csmcEps,
    whiskerRight_csmcCurry_comp_csmcEps_assoc, rightUnitor_naturality]

/-- In *every* closed symmetric monoidal category, `unitDoubleIhomMap A` is an isomorphism. -/
instance isIso_unitDoubleIhomMap (A : C) : IsIso (unitDoubleIhomMap A) := by
  rw [unitDoubleIhomMap_def]
  infer_instance

omit [SymmetricCategory C] in
/-- Every closed monoidal category is strictly tight over its top object property `⊤`. -/
theorem isTightCSMC_top : IsTightCSMC (⊤ : ObjectProperty C) := by
  rw [isTightCSMC_iff]
  exact ⟨{ prop_unit := trivial, prop_tensor := fun _ _ _ _ ↦ trivial },
    fun _ ↦ GeneratedByHOPT.base trivial⟩

/-- Equivalence with the double dual is invariant under isomorphism of objects. -/
theorem isDoubleDualEquiv_of_iso {X Y : C} (e : X ≅ Y) (hY : IsDoubleDualEquiv Y) :
    IsDoubleDualEquiv X := by
  have _ : IsIso (TauCeti.doubleDualMap Y) := (isDoubleDualEquiv_iff Y).mp hY
  rw [isDoubleDualEquiv_iff]
  have hnat := TauCeti.doubleDualMap_naturality e.hom
  have hcancel :
      (MonoidalClosed.pre ((MonoidalClosed.pre e.hom).app (𝟙_ C))).app (𝟙_ C) ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre e.inv).app (𝟙_ C))).app (𝟙_ C) =
        𝟙 ((X ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C) :=
    (preIso (preIso e (𝟙_ C)) (𝟙_ C)).hom_inv_id
  have hEq :
      TauCeti.doubleDualMap X =
        e.hom ≫ TauCeti.doubleDualMap Y ≫
          (MonoidalClosed.pre ((MonoidalClosed.pre e.inv).app (𝟙_ C))).app (𝟙_ C) := by
    rw [← Category.assoc, hnat, Category.assoc, hcancel, Category.comp_id]
  have _ : IsIso ((MonoidalClosed.pre e.inv).app (𝟙_ C)) := isIso_pre_app _ _
  have _ : IsIso
      ((MonoidalClosed.pre ((MonoidalClosed.pre e.inv).app (𝟙_ C))).app (𝟙_ C)) :=
    isIso_pre_app _ _
  rw [hEq]
  infer_instance

/-- Every object generated from `P` via `⊗` and `⟶[C]` is canonically equivalent to its double
dual whenever all base objects in `P` satisfy `IsDoubleDualEquiv` and `⊗` preserves
`IsDoubleDualEquiv`. -/
theorem isDoubleDualEquiv_of_generatedByHOPT {P : ObjectProperty C}
    (hBase : ∀ A : C, P A → IsDoubleDualEquiv A)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y))
    {X : C} (hX : GeneratedByHOPT P X) : IsDoubleDualEquiv X := by
  have hIhom := preservesDoubleDualEquiv_ihom_of_tensor hTensor
  induction hX with
  | base hA => exact hBase _ hA
  | tensor _ _ ihA ihB => exact (preservesDoubleDualEquiv_iff _).mp hTensor _ _ ihA ihB
  | ihom _ _ ihA ihB => exact (preservesDoubleDualEquiv_iff _).mp hIhom _ _ ihA ihB

/-- Essential-closure lifting of `*`-autonomy: if `(C, P)` is an essentially tight closed symmetric
monoidal category, every object in `P` is canonically equivalent to its double dual, and `⊗`
preserves `IsDoubleDualEquiv`, then `C` is `*`-autonomous. -/
theorem isStarAutonomous_of_isEssentiallyTightCSMC {P : ObjectProperty C}
    (hTight : IsEssentiallyTightCSMC P)
    (hBase : ∀ A : C, P A → IsDoubleDualEquiv A)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y)) :
    IsStarAutonomous C := by
  obtain ⟨_, hGen⟩ := (isEssentiallyTightCSMC_iff P).mp hTight
  rw [isStarAutonomous_iff]
  intro X
  obtain ⟨Y, hY, ⟨e⟩⟩ := hGen X
  exact (isDoubleDualEquiv_iff X).mp
    (isDoubleDualEquiv_of_iso e (isDoubleDualEquiv_of_generatedByHOPT hBase hTensor hY))

/-- Lifting `*`-autonomy from a generating first-order subtheory: if `(C, P)` is a tight closed
symmetric monoidal category, every first-order object `A` in `P` is canonically equivalent to its
double dual `(A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C`, and `⊗` preserves `IsDoubleDualEquiv`, then `C` is
`*`-autonomous with global dualising object `𝟙_ C`. -/
theorem isStarAutonomous_of_isTightCSMC {P : ObjectProperty C}
    (hTight : IsTightCSMC P)
    (hBase : ∀ A : C, P A → IsDoubleDualEquiv A)
    (hTensor : PreservesDoubleDualEquiv (fun X Y : C ↦ X ⊗ Y)) :
    IsStarAutonomous C :=
  isStarAutonomous_of_isEssentiallyTightCSMC hTight.isEssentiallyTightCSMC hBase hTensor

end GeneralCSMC

section TypeCounterexample

@[instance_reducible]
private def typeDualUnique (Z : Type u) : Unique (Z ⟶[Type u] 𝟙_ (Type u)) where
  default := ↾fun _ ↦ PUnit.unit
  uniq := by
    change ∀ f : Z ⟶ PUnit.{u + 1}, f = ↾fun _ ↦ PUnit.unit
    intro f
    ext

/-- `(Type u, ⊤)` is a tight closed symmetric monoidal category. -/
theorem type_isTightCSMC_top : IsTightCSMC (⊤ : ObjectProperty (Type u)) :=
  isTightCSMC_top

/-- In `Type u`, an object `X` is canonically equivalent to its double dual if and only if `X`
has a unique element (`Nonempty (Unique X)`). -/
theorem type_isDoubleDualEquiv_iff (X : Type u) :
    IsDoubleDualEquiv X ↔ Nonempty (Unique X) := by
  let _ : Unique ((X ⟶[Type u] 𝟙_ (Type u)) ⟶[Type u] 𝟙_ (Type u)) :=
    typeDualUnique (X ⟶[Type u] 𝟙_ (Type u))
  rw [isDoubleDualEquiv_iff, CategoryTheory.isIso_iff_bijective]
  constructor
  · intro hbij
    exact ⟨(Equiv.ofBijective _ hbij).unique⟩
  · rintro ⟨uX⟩
    exact ⟨fun a b _ ↦ (uX.uniq a).trans (uX.uniq b).symm,
      fun y ↦ ⟨uX.default, Subsingleton.elim _ y⟩⟩

/-- On `Type u`, the Cartesian monoidal product `⊗` preserves canonical equivalence with the
double dual. -/
theorem type_preservesDoubleDualEquiv_tensor :
    PreservesDoubleDualEquiv (fun X Y : Type u ↦ X ⊗ Y) := by
  rw [preservesDoubleDualEquiv_iff]
  intro X Y hX hY
  obtain ⟨uX⟩ := (type_isDoubleDualEquiv_iff X).mp hX
  obtain ⟨uY⟩ := (type_isDoubleDualEquiv_iff Y).mp hY
  rw [type_isDoubleDualEquiv_iff]
  exact ⟨{ default := (uX.default, uY.default)
           uniq := fun ⟨x, y⟩ ↦ Prod.ext (uX.uniq x) (uY.uniq y) }⟩

/-- `Type u` is not `*`-autonomous with dualising object `𝟙_ (Type u)`. -/
theorem type_not_isStarAutonomous : ¬ IsStarAutonomous (Type u) := by
  intro hStar
  have hBool : IsDoubleDualEquiv (ULift.{u} Bool) :=
    (isDoubleDualEquiv_iff _).mpr ((isStarAutonomous_iff (Type u)).mp hStar (ULift.{u} Bool))
  obtain ⟨uBool⟩ := (type_isDoubleDualEquiv_iff (ULift.{u} Bool)).mp hBool
  have htf : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (uBool.uniq _).trans (uBool.uniq _).symm
  cases ULift.up.inj htf

/-- Counterexample on `(Type, ⊤)`: tightness holds, `unitDoubleIhomMap A` is an isomorphism for
every `A : Type`, and `⊗` on `Type` preserves `IsDoubleDualEquiv`, yet `Type` is not
`*`-autonomous. -/
theorem theorem8_literal_counterexample :
    IsTightCSMC (⊤ : ObjectProperty Type) ∧
      (∀ A : Type, (⊤ : ObjectProperty Type) A → IsIso (unitDoubleIhomMap A)) ∧
      PreservesDoubleDualEquiv (fun X Y : Type ↦ X ⊗ Y) ∧
      ¬ IsStarAutonomous Type :=
  ⟨type_isTightCSMC_top, fun A _ ↦ isIso_unitDoubleIhomMap A,
    type_preservesDoubleDualEquiv_tensor, type_not_isStarAutonomous⟩

end TypeCounterexample

end Theorem8AndErratum4

end Papers.arxiv_2107_14581
