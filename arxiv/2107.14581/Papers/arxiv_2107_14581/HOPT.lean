module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.Data.ZMod.Defs

/-!
# Higher Order Process Theories and Closed Symmetric Monoidal Categories

Lean 4 formalization (under standard Lean axioms, without `sorry`) of Section 2.2 ("Four axioms
for higher order process theories"), Appendix A ("Well behaviour of sequential and parallel
composition supermaps"), and Appendix B ("Equivalence between higher order process theories and
closed monoidal categories") of Matt Wilson and Giulio Chiribella, *Causality in Higher Order
Process Theories* (`arXiv:2107.14581v2`, https://arxiv.org/abs/2107.14581).

## Main declarations

- `Papers.arxiv_2107_14581.HigherOrderProcessTheory`: structure equipping a symmetric monoidal
  category `C` with internal-hom objects `ihomObj`, insertion morphisms `eps`, static
  representations `staticState`, sequential and parallel composition supermaps `compManip` and
  `parManip`, and unit-insertion isomorphisms `unitInsertionIso` with inverse `eta`.
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.insertMap`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.staticStateEquiv`: dynamic insertion action
  `E^C_{A,B}` and bijection between dynamic morphisms `A ⟶ B` and static states
  `𝟙_ C ⟶ H.ihomObj A B`.
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.ext`: extensionality showing that two
  higher-order process theory structures on `C` with equal `ihomObj` and `HEq` `eps` are equal.
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.staticState_comp`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.staticState_tensor`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.compManip_assoc`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.compManip3`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.compManip_id_right`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.compManip_id_left`: well-behaviour
  of sequential and parallel composition supermaps on static states, associativity, 3-fold
  sequential composition, and unitality.
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.homMap`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.homMap_id`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.homMap_comp`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.isIso_homMap`: bifunctoriality and
  isomorphism preservation of `ihomObj`.
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.partialInsert`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.curry`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.toMonoidalClosed`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.ofMonoidalClosed`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.ofMonoidalClosed_toMonoidalClosed`,
  `Papers.arxiv_2107_14581.hopt_iff_monoidalClosed`: partial insertion, currying, round-trip
  equivalence between higher-order process theories and monoidal closed structures on symmetric
  monoidal categories.
- `Papers.arxiv_2107_14581.typeHOPT`,
  `Papers.arxiv_2107_14581.zmod2ActionHOPT`: concrete non-trivial instantiations on `Type` and
  `Action Type (Multiplicative (ZMod 2))`.

## Source correspondence

- Section 2.2 (Axioms 1–4 and HOPT definition): `HigherOrderProcessTheory`, `insertMap`,
  `staticStateEquiv` (`figs/eval_straight`, `figs/eval_new_2`, `figs/comp_pair`,
  `figs/sigmaevalnew`, `figs/parplace2new_a`, `figs/identity_notation`, `figs/eval_well_point`).
- Appendix A: `staticState_comp` (`figs/appendix_s`), `staticState_tensor` (`figs/appendix_p`),
  `compManip_assoc`, `compManip3` (`figs/spider_appendix_1`, `figs/spider_appendix_3`,
  `figs/spider_appedix_4`), `compManip_id_right` and `compManip_id_left` (`figs/unit_proof`,
  `figs/unit_proof_2`), `homMap`, `homMap_id`, `homMap_comp`, `isIso_homMap`
  (`figs/appendix_bifunctor`, `figs/appendix_bifunctor_2`).
- Appendix B: `partialInsert` (`figs/delta_define`), `partialInsert_spec` (`figs/thetadefined_2_a`),
  `curry` (`figs/thetaproved`), `toMonoidalClosed`, `ofMonoidalClosed`,
  `ofMonoidalClosed_toMonoidalClosed`, `hopt_iff_monoidalClosed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_14581

universe v u

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

/-- A higher-order process theory (HOPT) on a symmetric monoidal category `C`, formalizing the four
operational axioms of Wilson and Chiribella (`arXiv:2107.14581v2`, Section 2.2):
1. Static process representation `staticState` (`A ⟶ B` to `𝟙_ C ⟶ ihomObj A B`),
2. Completely injective insertion `eps : (ihomObj A B ⊗ A) ⟶ B`,
3. Sequential and parallel composition supermaps `compManip` and `parManip`,
4. Unit insertion isomorphism `(ρ_ (ihomObj (𝟙_ C) A)).inv ≫ eps (𝟙_ C) A` with inverse `eta`. -/
structure HigherOrderProcessTheory (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] where
  /-- Higher-order object representing processes from `A` to `B`. -/
  ihomObj : C → C → C
  /-- Insertion (evaluation) morphism applying a static process to an input wire. -/
  eps (A B : C) : (ihomObj A B ⊗ A) ⟶ B
  /-- Static state representation of a process `f : A ⟶ B`. -/
  staticState {A B : C} (f : A ⟶ B) : 𝟙_ C ⟶ ihomObj A B
  /-- Inserting the static state of `f` recovers `f` up to the left unitor. -/
  staticState_spec {A B : C} (f : A ⟶ B) :
    (staticState f ▷ A) ≫ eps A B = (λ_ A).hom ≫ f
  /-- Uniqueness of the static state representing `f`. -/
  staticState_unique {A B : C} (f : A ⟶ B) (g : 𝟙_ C ⟶ ihomObj A B)
    (hg : (g ▷ A) ≫ eps A B = (λ_ A).hom ≫ f) : g = staticState f
  /-- Complete injectivity of the insertion morphism `eps A B`. -/
  eps_completelyInjective {C' A B : C} (g h : C' ⟶ ihomObj A B) :
    (g ▷ A) ≫ eps A B = (h ▷ A) ≫ eps A B → g = h
  /-- Sequential composition supermap on static process objects. -/
  compManip (A B C' : C) : (ihomObj B C' ⊗ ihomObj A B) ⟶ ihomObj A C'
  /-- Compatibility of `compManip` with insertion `eps`. -/
  compManip_spec (A B C' : C) :
    (compManip A B C' ▷ A) ≫ eps A C' =
      (α_ (ihomObj B C') (ihomObj A B) A).hom ≫ (ihomObj B C' ◁ eps A B) ≫ eps B C'
  /-- Parallel composition supermap on static process objects. -/
  parManip (A A' B B' : C) :
    (ihomObj A A' ⊗ ihomObj B B') ⟶ ihomObj (A ⊗ B) (A' ⊗ B')
  /-- Compatibility of `parManip` with insertion `eps`. -/
  parManip_spec (A A' B B' : C) :
    (parManip A A' B B' ▷ (A ⊗ B)) ≫ eps (A ⊗ B) (A' ⊗ B') =
      tensorμ (ihomObj A A') (ihomObj B B') A B ≫ (eps A A' ⊗ₘ eps B B')
  /-- Inverse to unit insertion, sending `A` to `ihomObj (𝟙_ C) A`. -/
  eta (A : C) : A ⟶ ihomObj (𝟙_ C) A
  /-- Left inverse identity for `eta` and unit insertion. -/
  eta_comp_unitInsertion (A : C) :
    eta A ≫ (ρ_ (ihomObj (𝟙_ C) A)).inv ≫ eps (𝟙_ C) A = 𝟙 A
  /-- Right inverse identity for unit insertion and `eta`. -/
  unitInsertion_comp_eta (A : C) :
    (ρ_ (ihomObj (𝟙_ C) A)).inv ≫ eps (𝟙_ C) A ≫ eta A = 𝟙 (ihomObj (𝟙_ C) A)
  /-- Unit insertion `(ρ_ (ihomObj (𝟙_ C) A)).inv ≫ eps (𝟙_ C) A` is an isomorphism. -/
  unitInsertionIso (A : C) :
    IsIso ((ρ_ (ihomObj (𝟙_ C) A)).inv ≫ eps (𝟙_ C) A) :=
    ⟨⟨eta A, by simpa only [Category.assoc] using unitInsertion_comp_eta A,
      eta_comp_unitInsertion A⟩⟩

attribute [instance] HigherOrderProcessTheory.unitInsertionIso
attribute [reassoc (attr := simp)] HigherOrderProcessTheory.staticState_spec
attribute [reassoc (attr := simp)] HigherOrderProcessTheory.compManip_spec
attribute [reassoc] HigherOrderProcessTheory.parManip_spec
attribute [reassoc (attr := simp)] HigherOrderProcessTheory.eta_comp_unitInsertion
attribute [reassoc (attr := simp)] HigherOrderProcessTheory.unitInsertion_comp_eta

namespace HigherOrderProcessTheory

section AxiomsAndAppendixA

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Two higher-order process theory structures on `C` with the same internal-hom object map and
heterogeneously equal insertion morphisms are equal. -/
@[ext]
theorem ext {H₁ H₂ : HigherOrderProcessTheory C}
    (h_ihom : H₁.ihomObj = H₂.ihomObj) (h_eps : H₁.eps ≍ H₂.eps) : H₁ = H₂ := by
  cases H₁ with
  | mk ihom₁ eps₁ static₁ spec₁ uniq₁ inj₁ comp₁ comp_spec₁ par₁ par_spec₁ eta₁
      eta_u₁ u_eta₁ iso₁ =>
    cases H₂ with
    | mk ihom₂ eps₂ static₂ spec₂ uniq₂ inj₂ comp₂ comp_spec₂ par₂ par_spec₂ eta₂
        eta_u₂ u_eta₂ iso₂ =>
      dsimp only at h_ihom h_eps
      subst h_ihom
      obtain rfl : eps₁ = eps₂ := eq_of_heq h_eps
      have h_static : @static₁ = @static₂ := by
        funext A B f
        exact inj₁ _ _ (by rw [spec₁, spec₂])
      have h_comp : comp₁ = comp₂ := by
        funext A B C'
        exact inj₁ _ _ (by rw [comp_spec₁, comp_spec₂])
      have h_par : par₁ = par₂ := by
        funext A A' B B'
        exact inj₁ _ _ (by rw [par_spec₁, par_spec₂])
      have h_eta : eta₁ = eta₂ := by
        funext A
        calc eta₁ A
          _ = eta₁ A ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = eta₁ A ≫ ((ρ_ (ihom₁ (𝟙_ C) A)).inv ≫ eps₁ (𝟙_ C) A ≫ eta₂ A) := by
              rw [u_eta₂]
          _ = (eta₁ A ≫ (ρ_ (ihom₁ (𝟙_ C) A)).inv ≫ eps₁ (𝟙_ C) A) ≫ eta₂ A := by
              simp only [Category.assoc]
          _ = 𝟙 A ≫ eta₂ A := by rw [eta_u₁]
          _ = eta₂ A := Category.id_comp _
      subst h_static h_comp h_par h_eta
      rfl

/-- Dynamic insertion map `E^C_{A,B}` sending a static-output process `g : C' ⟶ H.ihomObj A B`
to `(g ▷ A) ≫ H.eps A B : (C' ⊗ A) ⟶ B`. -/
def insertMap (H : HigherOrderProcessTheory C) (C' A B : C)
    (g : C' ⟶ H.ihomObj A B) : (C' ⊗ A) ⟶ B :=
  (g ▷ A) ≫ H.eps A B

/-- Defining formula for `H.insertMap`. -/
@[simp]
theorem insertMap_apply (H : HigherOrderProcessTheory C) (C' A B : C)
    (g : C' ⟶ H.ihomObj A B) :
    H.insertMap C' A B g = (g ▷ A) ≫ H.eps A B := by
  rfl

/-- Complete injectivity stated as injectivity of `H.insertMap C' A B` for every `C'`. -/
theorem insertMap_injective (H : HigherOrderProcessTheory C) (C' A B : C) :
    Function.Injective (H.insertMap C' A B) :=
  fun g h hgh ↦ H.eps_completelyInjective g h hgh

/-- Bijective correspondence between dynamic processes `A ⟶ B` and static states
`𝟙_ C ⟶ H.ihomObj A B` implied by Axioms 1 and 2 (Section 2.2). -/
def staticStateEquiv (H : HigherOrderProcessTheory C) (A B : C) :
    (A ⟶ B) ≃ (𝟙_ C ⟶ H.ihomObj A B) where
  toFun f := H.staticState f
  invFun s := (λ_ A).inv ≫ (s ▷ A) ≫ H.eps A B
  left_inv f := by simp
  right_inv s := (H.staticState_unique ((λ_ A).inv ≫ (s ▷ A) ≫ H.eps A B) s (by simp)).symm

/-- `H.staticStateEquiv` acts in the forward direction via `H.staticState`. -/
@[simp]
theorem staticStateEquiv_apply (H : HigherOrderProcessTheory C) {A B : C} (f : A ⟶ B) :
    H.staticStateEquiv A B f = H.staticState f := by
  rfl

/-- `H.staticStateEquiv.symm` inserts a static state against `A` via `(λ_ A).inv`. -/
@[simp]
theorem staticStateEquiv_symm_apply (H : HigherOrderProcessTheory C) {A B : C}
    (s : 𝟙_ C ⟶ H.ihomObj A B) :
    (H.staticStateEquiv A B).symm s = (λ_ A).inv ≫ (s ▷ A) ≫ H.eps A B := by
  rfl

/-- Inserting `H.eta A` with the tensor unit recovers the right unitor `(ρ_ A).hom`. -/
@[reassoc]
lemma whiskerRight_eta_comp_eps (H : HigherOrderProcessTheory C) (A : C) :
    (H.eta A ▷ 𝟙_ C) ≫ H.eps (𝟙_ C) A = (ρ_ A).hom := by
  rw [← cancel_epi (ρ_ A).inv, ← rightUnitor_inv_naturality_assoc, H.eta_comp_unitInsertion,
    Iso.inv_hom_id]

/-- Sequential composition supermap `compManip` implements composition of static states. -/
theorem staticState_comp (H : HigherOrderProcessTheory C) {A B C' : C}
    (f : A ⟶ B) (g : B ⟶ C') :
    (H.staticState g ⊗ₘ H.staticState f) ≫ H.compManip A B C' =
      (λ_ (𝟙_ C)).hom ≫ H.staticState (f ≫ g) := by
  apply H.eps_completelyInjective
  rw [comp_whiskerRight_assoc, H.compManip_spec, tensorHom_def, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, H.staticState_spec,
    whiskerLeft_comp_assoc, triangle_assoc, ← comp_whiskerRight_assoc, rightUnitor_naturality,
    comp_whiskerRight_assoc, ← whisker_exchange_assoc, H.staticState_spec,
    leftUnitor_naturality_assoc, ← unitors_equal, comp_whiskerRight_assoc, H.staticState_spec]

/-- Parallel composition supermap `parManip` implements tensor product of static states. -/
theorem staticState_tensor (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (f : A ⟶ A') (g : B ⟶ B') :
    (H.staticState f ⊗ₘ H.staticState g) ≫ H.parManip A A' B B' =
      (λ_ (𝟙_ C)).hom ≫ H.staticState (f ⊗ₘ g) := by
  apply H.eps_completelyInjective
  rw [comp_whiskerRight_assoc, H.parManip_spec, tensorμ_natural_left_assoc]
  slice_lhs 2 3 =>
    rw [tensorHom_comp_tensorHom, H.staticState_spec, H.staticState_spec,
      ← tensorHom_comp_tensorHom]
  have hunit :
      tensorμ (𝟙_ C) (𝟙_ C) A B ≫ ((λ_ A).hom ⊗ₘ (λ_ B).hom) =
        ((λ_ (𝟙_ C)).hom ▷ (A ⊗ B)) ≫ (λ_ (A ⊗ B)).hom := by
    rw [tensor_left_unitality, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  rw [← Category.assoc _ (_ ⊗ₘ _) (f ⊗ₘ g), hunit, Category.assoc, comp_whiskerRight_assoc,
    H.staticState_spec]

/-- Associativity of the sequential composition supermap `compManip`. -/
@[reassoc]
theorem compManip_assoc (H : HigherOrderProcessTheory C) (A B C' D : C) :
    (H.compManip B C' D ▷ H.ihomObj A B) ≫ H.compManip A B D =
      (α_ (H.ihomObj C' D) (H.ihomObj B C') (H.ihomObj A B)).hom ≫
        (H.ihomObj C' D ◁ H.compManip A B C') ≫ H.compManip A C' D := by
  apply H.eps_completelyInjective
  simp only [comp_whiskerRight_assoc, H.compManip_spec]
  rw [associator_naturality_left_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, H.compManip_spec, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  slice_lhs 2 3 => rw [← whisker_exchange]
  simp only [Category.assoc, H.compManip_spec]
  rw [tensor_whiskerLeft_assoc, Iso.inv_hom_id_assoc, pentagon_assoc]

/-- Three-input sequential composition supermap `compManip3` (`figs/spider_appedix_4`), equal to
the right-associated parenthesization up to the monoidal associator by `compManip_assoc`. -/
def compManip3 (H : HigherOrderProcessTheory C) (A B C' D : C) :
    ((H.ihomObj C' D ⊗ H.ihomObj B C') ⊗ H.ihomObj A B) ⟶ H.ihomObj A D :=
  (H.compManip B C' D ▷ H.ihomObj A B) ≫ H.compManip A B D

/-- `H.compManip3` agrees with the right-associated parenthesization up to `α_`. -/
theorem compManip3_eq_rightAssoc (H : HigherOrderProcessTheory C) (A B C' D : C) :
    H.compManip3 A B C' D =
      (α_ (H.ihomObj C' D) (H.ihomObj B C') (H.ihomObj A B)).hom ≫
        (H.ihomObj C' D ◁ H.compManip A B C') ≫ H.compManip A C' D :=
  H.compManip_assoc A B C' D

/-- Right unitality of `compManip` with respect to the static identity state
`H.staticState (𝟙 A)`. -/
@[reassoc (attr := simp)]
theorem compManip_id_right (H : HigherOrderProcessTheory C) (A B : C) :
    (ρ_ (H.ihomObj A B)).inv ≫ (H.ihomObj A B ◁ H.staticState (𝟙 A)) ≫
      H.compManip A A B = 𝟙 (H.ihomObj A B) := by
  apply H.eps_completelyInjective
  simp only [comp_whiskerRight_assoc, H.compManip_spec, id_whiskerRight]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, H.staticState_spec,
    Category.comp_id, triangle_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Left unitality of `compManip` with respect to the static identity state
`H.staticState (𝟙 B)`. -/
@[reassoc (attr := simp)]
theorem compManip_id_left (H : HigherOrderProcessTheory C) (A B : C) :
    (λ_ (H.ihomObj A B)).inv ≫ (H.staticState (𝟙 B) ▷ H.ihomObj A B) ≫
      H.compManip A B B = 𝟙 (H.ihomObj A B) := by
  apply H.eps_completelyInjective
  simp only [comp_whiskerRight_assoc, H.compManip_spec, id_whiskerRight]
  rw [associator_naturality_left_assoc]
  slice_lhs 3 4 => rw [← whisker_exchange]
  simp only [Category.assoc, H.staticState_spec, Category.comp_id]
  rw [leftUnitor_naturality, leftUnitor_tensor_hom''_assoc, tensorHom_id,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Bifunctorial action of `H.ihomObj` on a contravariant morphism `f : A' ⟶ A` and a covariant
morphism `g : B ⟶ B'`. -/
def homMap (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (f : A' ⟶ A) (g : B ⟶ B') : H.ihomObj A B ⟶ H.ihomObj A' B' :=
  (λ_ (H.ihomObj A B)).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A B)).inv ≫
    ((H.staticState g ▷ H.ihomObj A B) ⊗ₘ H.staticState f) ≫
    (H.compManip A B B' ▷ H.ihomObj A' A) ≫ H.compManip A' A B'

/-- Defining formula for `H.homMap`. -/
theorem homMap_def (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (f : A' ⟶ A) (g : B ⟶ B') :
    H.homMap f g =
      (λ_ (H.ihomObj A B)).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A B)).inv ≫
        ((H.staticState g ▷ H.ihomObj A B) ⊗ₘ H.staticState f) ≫
        (H.compManip A B B' ▷ H.ihomObj A' A) ≫ H.compManip A' A B' := by
  rfl

/-- Interaction between `H.homMap` and the insertion morphism `H.eps`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_homMap_comp_eps (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (f : A' ⟶ A) (g : B ⟶ B') :
    (H.homMap f g ▷ A') ≫ H.eps A' B' = (H.ihomObj A B ◁ f) ≫ H.eps A B ≫ g := by
  rw [homMap_def]
  simp only [comp_whiskerRight_assoc, H.compManip_spec, tensorHom_def]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, H.staticState_spec,
    whiskerLeft_comp_assoc, triangle_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [rightUnitor_naturality, Iso.inv_hom_id_assoc, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, H.compManip_spec, associator_naturality_left_assoc,
    ← whisker_exchange_assoc (H.staticState g) (H.eps A B), H.staticState_spec,
    leftUnitor_naturality_assoc, ← whisker_exchange_assoc, leftUnitor_tensor_hom''_assoc,
    tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- `H.homMap` preserves identity morphisms. -/
@[simp]
theorem homMap_id (H : HigherOrderProcessTheory C) (A B : C) :
    H.homMap (𝟙 A) (𝟙 B) = 𝟙 (H.ihomObj A B) := by
  apply H.eps_completelyInjective
  simp

/-- `H.homMap` is contravariant in the first argument and covariant in the second argument. -/
@[reassoc (attr := simp)]
theorem homMap_comp (H : HigherOrderProcessTheory C) {A A' A'' B B' B'' : C}
    (f : A' ⟶ A) (f' : A'' ⟶ A') (g : B ⟶ B') (g' : B' ⟶ B'') :
    H.homMap f g ≫ H.homMap f' g' = H.homMap (f' ≫ f) (g ≫ g') := by
  apply H.eps_completelyInjective
  simp only [comp_whiskerRight_assoc, whiskerRight_homMap_comp_eps]
  slice_lhs 1 2 => rw [← whisker_exchange]
  simp

/-- Action of `H.ihomObj` on isomorphisms. -/
def homMapIso (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (e₁ : A' ≅ A) (e₂ : B ≅ B') : H.ihomObj A B ≅ H.ihomObj A' B' where
  hom := H.homMap e₁.hom e₂.hom
  inv := H.homMap e₁.inv e₂.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
theorem homMapIso_hom (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (e₁ : A' ≅ A) (e₂ : B ≅ B') :
    (H.homMapIso e₁ e₂).hom = H.homMap e₁.hom e₂.hom := by
  rfl

@[simp]
theorem homMapIso_inv (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (e₁ : A' ≅ A) (e₂ : B ≅ B') :
    (H.homMapIso e₁ e₂).inv = H.homMap e₁.inv e₂.inv := by
  rfl

/-- `H.homMap f g` is an isomorphism whenever `f` and `g` are isomorphisms. -/
instance isIso_homMap (H : HigherOrderProcessTheory C) {A A' B B' : C}
    (f : A' ⟶ A) (g : B ⟶ B') [IsIso f] [IsIso g] : IsIso (H.homMap f g) :=
  (H.homMapIso (asIso f) (asIso g)).isIso_hom

end AxiomsAndAppendixA

section AppendixB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Partial insertion morphism `Δ` taking a static process in `H.ihomObj (C' ⊗ A) B` and an
input in `C'` to a static process in `H.ihomObj A B`. -/
def partialInsert (H : HigherOrderProcessTheory C) (C' A B : C) :
    (H.ihomObj (C' ⊗ A) B ⊗ C') ⟶ H.ihomObj A B :=
  (H.ihomObj (C' ⊗ A) B ◁
    ((ρ_ C').inv ≫ (H.eta C' ⊗ₘ H.staticState (𝟙 A)) ≫
      H.parManip (𝟙_ C) C' A A ≫ H.homMap (λ_ A).inv (𝟙 (C' ⊗ A)))) ≫
    H.compManip A (C' ⊗ A) B

/-- Defining formula for `H.partialInsert`. -/
theorem partialInsert_def (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.partialInsert C' A B =
      (H.ihomObj (C' ⊗ A) B ◁
        ((ρ_ C').inv ≫ (H.eta C' ⊗ₘ H.staticState (𝟙 A)) ≫
          H.parManip (𝟙_ C) C' A A ≫ H.homMap (λ_ A).inv (𝟙 (C' ⊗ A)))) ≫
        H.compManip A (C' ⊗ A) B := by
  rfl

private lemma partialInsert_aux (H : HigherOrderProcessTheory C) (C' A : C) :
    (((ρ_ C').inv ≫ (H.eta C' ⊗ₘ H.staticState (𝟙 A)) ≫
      H.parManip (𝟙_ C) C' A A ≫ H.homMap (λ_ A).inv (𝟙 (C' ⊗ A))) ▷ A) ≫
      H.eps A (C' ⊗ A) = 𝟙 (C' ⊗ A) := by
  simp only [comp_whiskerRight_assoc, whiskerRight_homMap_comp_eps, Category.comp_id]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, H.parManip_spec,
    tensorμ_natural_left_assoc]
  slice_lhs 4 5 =>
    rw [tensorHom_comp_tensorHom, whiskerRight_eta_comp_eps, H.staticState_spec,
      Category.comp_id]
  have hbr : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp only [tensorμ, hbr, id_whiskerRight, whiskerLeft_id, Category.id_comp, tensorHom_def]
  monoidal_coherence

/-- Compatibility of `H.partialInsert` with insertion `H.eps`. -/
@[reassoc (attr := simp)]
theorem partialInsert_spec (H : HigherOrderProcessTheory C) (C' A B : C) :
    (H.partialInsert C' A B ▷ A) ≫ H.eps A B =
      (α_ (H.ihomObj (C' ⊗ A) B) C' A).hom ≫ H.eps (C' ⊗ A) B := by
  rw [partialInsert_def, comp_whiskerRight_assoc, H.compManip_spec,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, partialInsert_aux,
    whiskerLeft_id, Category.id_comp]

/-- Currying a morphism `f : (C' ⊗ A) ⟶ B` into `C' ⟶ H.ihomObj A B`. -/
def curry (H : HigherOrderProcessTheory C) {C' A B : C} (f : (C' ⊗ A) ⟶ B) :
    C' ⟶ H.ihomObj A B :=
  (λ_ C').inv ≫ (H.staticState f ▷ C') ≫ H.partialInsert C' A B

/-- Defining formula for `H.curry`. -/
theorem curry_def (H : HigherOrderProcessTheory C) {C' A B : C} (f : (C' ⊗ A) ⟶ B) :
    H.curry f = (λ_ C').inv ≫ (H.staticState f ▷ C') ≫ H.partialInsert C' A B := by
  rfl

/-- Universal property equation for `H.curry`: inserting `H.curry f` recovers `f`. -/
@[reassoc (attr := simp)]
theorem curry_spec (H : HigherOrderProcessTheory C) {C' A B : C} (f : (C' ⊗ A) ⟶ B) :
    (H.curry f ▷ A) ≫ H.eps A B = f := by
  rw [curry_def]
  simp only [comp_whiskerRight_assoc, partialInsert_spec]
  rw [associator_naturality_left_assoc, H.staticState_spec, leftUnitor_tensor_hom''_assoc,
    tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Uniqueness of currying in a higher-order process theory. -/
theorem curry_unique (H : HigherOrderProcessTheory C) {C' A B : C}
    (f : (C' ⊗ A) ⟶ B) (g : C' ⟶ H.ihomObj A B)
    (hg : (g ▷ A) ≫ H.eps A B = f) : g = H.curry f :=
  H.eps_completelyInjective g (H.curry f) (hg.trans (H.curry_spec f).symm)

/-- Currying an inserted morphism `(g ▷ A) ≫ H.eps A B` recovers `g`. -/
@[simp]
lemma curry_whiskerRight_eps (H : HigherOrderProcessTheory C) {C' A B : C}
    (g : C' ⟶ H.ihomObj A B) : H.curry ((g ▷ A) ≫ H.eps A B) = g :=
  (H.curry_unique _ g rfl).symm

/-- Closed monoidal structure on `C` induced by a higher-order process theory `H`. -/
@[expose, instance_reducible]
def toMonoidalClosed (H : HigherOrderProcessTheory C) : MonoidalClosed C where
  closed X :=
    let rightAdj : C ⥤ C :=
      { obj := fun Y ↦ H.ihomObj X Y
        map := fun g ↦ H.homMap (𝟙 X) g
        map_id := fun Y ↦ H.homMap_id X Y
        map_comp := fun g h ↦ by rw [H.homMap_comp, Category.id_comp] }
    { rightAdj := rightAdj
      adj := Adjunction.mk' (G := rightAdj)
        { homEquiv := fun Y Z ↦
            { toFun := fun f ↦ H.curry ((β_ Y X).hom ≫ f)
              invFun := fun g ↦ (β_ X Y).hom ≫ (g ▷ X) ≫ H.eps X Z
              left_inv := fun f ↦ by
                dsimp
                rw [H.curry_spec, ← Category.assoc, symmetry, Category.id_comp]
              right_inv := fun g ↦ by
                dsimp
                rw [← Category.assoc, symmetry, Category.id_comp, curry_whiskerRight_eps] }
          unit :=
            { app := fun Y ↦ H.curry (β_ Y X).hom
              naturality := fun {Y Y'} f ↦ by
                apply H.eps_completelyInjective
                dsimp
                rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc,
                  whiskerRight_homMap_comp_eps, whiskerLeft_id, Category.id_comp,
                  H.curry_spec_assoc, H.curry_spec]
                exact braiding_naturality_left f X }
          counit :=
            { app := fun Z ↦ (β_ X (H.ihomObj X Z)).hom ≫ H.eps X Z
              naturality := fun {Z Z'} g ↦ by
                dsimp
                rw [braiding_naturality_right_assoc, whiskerRight_homMap_comp_eps,
                  whiskerLeft_id, Category.id_comp, Category.assoc] }
          homEquiv_unit := fun {Y Z f} ↦ by
            apply H.eps_completelyInjective
            dsimp
            rw [comp_whiskerRight_assoc, whiskerRight_homMap_comp_eps, whiskerLeft_id,
              Category.id_comp, H.curry_spec_assoc, H.curry_spec]
          homEquiv_counit := fun {Y Z g} ↦ by
            dsimp [Equiv.symm]
            rw [braiding_naturality_right_assoc] } }

/-- The internal hom object of `H.toMonoidalClosed` is definitionally `H.ihomObj`. -/
@[simp]
theorem toMonoidalClosed_ihom_obj (H : HigherOrderProcessTheory C) (A B : C) :
    (@ihom C _ _ A (H.toMonoidalClosed.closed A)).obj B = H.ihomObj A B := by
  rfl

/-- The evaluation morphism of `H.toMonoidalClosed` is `(β_ A (H.ihomObj A B)).hom ≫ H.eps A B`. -/
@[simp]
theorem toMonoidalClosed_eps (H : HigherOrderProcessTheory C) (A B : C) :
    (@ihom.ev C _ _ A (H.toMonoidalClosed.closed A)).app B =
      (β_ A (H.ihomObj A B)).hom ≫ H.eps A B := by
  rfl

/-- Higher-order process theory structure on `C` induced by a monoidal closed structure. -/
@[expose]
def ofMonoidalClosed [MonoidalClosed C] : HigherOrderProcessTheory C where
  ihomObj A B := A ⟶[C] B
  eps A B := (β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B
  staticState f := MonoidalClosed.curry' f
  staticState_spec f := by
    rw [braiding_naturality_left_assoc, MonoidalClosed.whiskerLeft_curry'_ihom_ev_app,
      braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]
  staticState_unique f g hg := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.curry', MonoidalClosed.uncurry_curry,
      ← cancel_epi (β_ (𝟙_ C) _).hom, ← braiding_naturality_left_assoc, hg,
      braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc]
  eps_completelyInjective g h hgh := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq,
      ← cancel_epi (β_ _ _).hom, ← braiding_naturality_left_assoc,
      ← braiding_naturality_left_assoc, hgh]
  compManip A B C' :=
    MonoidalClosed.curry
      ((β_ A ((B ⟶[C] C') ⊗ (A ⟶[C] B))).hom ≫
        (α_ (B ⟶[C] C') (A ⟶[C] B) A).hom ≫
        ((B ⟶[C] C') ◁ ((β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B)) ≫
        (β_ (B ⟶[C] C') B).hom ≫ (ihom.ev B).app C')
  compManip_spec A B C' := by
    rw [braiding_naturality_left_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      ← Category.assoc, symmetry, Category.id_comp]
  parManip A A' B B' :=
    MonoidalClosed.curry
      ((β_ (A ⊗ B) ((A ⟶[C] A') ⊗ (B ⟶[C] B'))).hom ≫
        tensorμ (A ⟶[C] A') (B ⟶[C] B') A B ≫
        (((β_ (A ⟶[C] A') A).hom ≫ (ihom.ev A).app A') ⊗ₘ
          ((β_ (B ⟶[C] B') B).hom ≫ (ihom.ev B).app B')))
  parManip_spec A A' B B' := by
    rw [braiding_naturality_left_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      ← Category.assoc, symmetry, Category.id_comp]
  eta A := MonoidalClosed.curry (λ_ A).hom
  eta_comp_unitInsertion A := by
    rw [braiding_tensorUnit_right]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, leftUnitor_inv_naturality_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, Iso.inv_hom_id]
  unitInsertion_comp_eta A := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_id_eq_ev, braiding_tensorUnit_right]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    dsimp
    slice_lhs 2 3 => rw [leftUnitor_naturality]
    have hcoh :
        𝟙_ C ◁ (λ_ (𝟙_ C ⟶[C] A)).inv ≫ (λ_ (𝟙_ C ⊗ (𝟙_ C ⟶[C] A))).hom = 𝟙 _ := by
      monoidal_coherence
    rw [← Category.assoc, hcoh, Category.id_comp]

/-- The internal hom object of `ofMonoidalClosed` is definitionally `A ⟶[C] B`. -/
@[simp]
theorem ofMonoidalClosed_ihom_obj [MonoidalClosed C] (A B : C) :
    (ofMonoidalClosed (C := C)).ihomObj A B = (A ⟶[C] B) := by
  rfl

/-- The insertion morphism of `ofMonoidalClosed` is `(β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B`. -/
@[simp]
theorem ofMonoidalClosed_eps [MonoidalClosed C] (A B : C) :
    (ofMonoidalClosed (C := C)).eps A B = (β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B := by
  rfl

/-- The static state map of `ofMonoidalClosed` is `MonoidalClosed.curry'`. -/
theorem ofMonoidalClosed_staticState [MonoidalClosed C] {A B : C} (f : A ⟶ B) :
    (ofMonoidalClosed (C := C)).staticState f = MonoidalClosed.curry' f := by
  rfl

/-- Round-trip identity: converting a higher-order process theory `H` to a monoidal closed
category and back recovers `H` identically. -/
@[simp]
theorem ofMonoidalClosed_toMonoidalClosed (H : HigherOrderProcessTheory C) :
    @HigherOrderProcessTheory.ofMonoidalClosed C _ _ _ H.toMonoidalClosed = H := by
  ext
  · rfl
  · refine heq_of_eq (funext fun A ↦ funext fun B ↦ ?_)
    change (β_ (H.ihomObj A B) A).hom ≫ (β_ A (H.ihomObj A B)).hom ≫ H.eps A B = H.eps A B
    rw [← Category.assoc, symmetry, Category.id_comp]

/-- Reverse round-trip on internal hom objects: converting a monoidal closed category to a HOPT
and back preserves internal hom objects definitionally. -/
theorem toMonoidalClosed_ofMonoidalClosed_ihom_obj [MonoidalClosed C] (A B : C) :
    (@ihom C _ _ A
      ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).toMonoidalClosed.closed A)).obj B =
      (A ⟶[C] B) := by
  rfl

/-- Reverse round-trip on evaluation morphisms: converting a monoidal closed category to a HOPT
and back recovers the evaluation morphism `(ihom.ev A).app B`. -/
theorem toMonoidalClosed_ofMonoidalClosed_ev [MonoidalClosed C] (A B : C) :
    (@ihom.ev C _ _ A
      ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).toMonoidalClosed.closed A)).app B =
      (ihom.ev A).app B := by
  change (β_ A (A ⟶[C] B)).hom ≫ (β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B = (ihom.ev A).app B
  rw [← Category.assoc, symmetry, Category.id_comp]

end AppendixB

end HigherOrderProcessTheory

/-- Equivalence between the existence of a higher-order process theory structure and a monoidal
closed structure on a symmetric monoidal category `C` (Theorem 1, "HOPTs = CSMCs"). -/
theorem hopt_iff_monoidalClosed (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    Nonempty (HigherOrderProcessTheory C) ↔ Nonempty (MonoidalClosed C) :=
  ⟨fun ⟨H⟩ ↦ ⟨H.toMonoidalClosed⟩, fun ⟨_⟩ ↦ ⟨HigherOrderProcessTheory.ofMonoidalClosed⟩⟩

section ConcreteInstantiations

/-- Canonical higher-order process theory structure on `Type u`. -/
noncomputable def typeHOPT : HigherOrderProcessTheory (Type u) :=
  HigherOrderProcessTheory.ofMonoidalClosed

/-- Concrete evaluation witness on `typeHOPT` for Boolean negation. -/
theorem typeHOPT_bool_eval :
    typeHOPT.eps Bool Bool (typeHOPT.staticState (↾Bool.not) PUnit.unit, true) = false := by
  have h := congrArg (fun f ↦ f (PUnit.unit, true)) (typeHOPT.staticState_spec (↾Bool.not))
  change typeHOPT.eps Bool Bool (typeHOPT.staticState (↾Bool.not) PUnit.unit, true) =
    Bool.not true at h
  exact h

/-- Non-triviality of `typeHOPT`: the static states of Boolean negation and the identity map on
`Bool` are distinct. -/
theorem typeHOPT_staticState_ne :
    typeHOPT.staticState (↾Bool.not) ≠ typeHOPT.staticState (𝟙 Bool) := by
  intro h
  have htrue : Bool.not true = (𝟙 Bool : Bool ⟶ Bool) true := by
    have h1 := congrArg (fun f ↦ f (PUnit.unit, true)) (typeHOPT.staticState_spec (↾Bool.not))
    have h2 := congrArg (fun f ↦ f (PUnit.unit, true)) (typeHOPT.staticState_spec (𝟙 Bool))
    rw [h] at h1
    change typeHOPT.eps Bool Bool (typeHOPT.staticState (𝟙 Bool) PUnit.unit, true) =
      Bool.not true at h1
    change typeHOPT.eps Bool Bool (typeHOPT.staticState (𝟙 Bool) PUnit.unit, true) =
      (𝟙 Bool : Bool ⟶ Bool) true at h2
    exact h1.symm.trans h2
  contradiction

/-- Canonical monoidal closed structure on `Action (Type u) G` for a group `G`, transported from
the functor category `SingleObj G ⥤ Type u`. -/
@[instance_reducible]
noncomputable def actionMonoidalClosed (G : Type u) [Group G] :
    MonoidalClosed (Action (Type u) G) :=
  MonoidalClosed.ofEquiv (Action.functorCategoryEquivalence (Type u) G).functor
    (Action.functorCategoryEquivalence (Type u) G).toAdjunction

/-- Higher-order process theory structure on `Action (Type u) G` for a group `G`. -/
noncomputable def actionHOPT (G : Type u) [Group G] :
    HigherOrderProcessTheory (Action (Type u) G) :=
  let _ : MonoidalClosed (Action (Type u) G) := actionMonoidalClosed G
  HigherOrderProcessTheory.ofMonoidalClosed

/-- Concrete higher-order process theory on the symmetric monoidal category of `ZMod 2`-sets
`Action Type (Multiplicative (ZMod 2))`. -/
noncomputable def zmod2ActionHOPT :
    HigherOrderProcessTheory (Action Type (Multiplicative (ZMod 2))) :=
  actionHOPT (Multiplicative (ZMod 2))

/-- Equivariant swap automorphism on the regular `ZMod 2`-set. -/
def zmod2RegularSwap :
    Action.leftRegular (Multiplicative (ZMod 2)) ⟶
      Action.leftRegular (Multiplicative (ZMod 2)) where
  hom := ↾fun (x : Multiplicative (ZMod 2)) ↦ x * Multiplicative.ofAdd (1 : ZMod 2)
  comm g := by
    ext x
    exact mul_assoc (g : Multiplicative (ZMod 2)) x (Multiplicative.ofAdd (1 : ZMod 2))

/-- Non-triviality of `zmod2ActionHOPT`: the static representations of the identity and the swap
automorphism on the regular `ZMod 2`-set are distinct states. -/
theorem zmod2ActionHOPT_staticState_ne :
    zmod2ActionHOPT.staticState (𝟙 (Action.leftRegular (Multiplicative (ZMod 2)))) ≠
      zmod2ActionHOPT.staticState zmod2RegularSwap := by
  intro h
  have hinj :
      𝟙 (Action.leftRegular (Multiplicative (ZMod 2))) = zmod2RegularSwap := by
    rw [← cancel_epi (λ_ (Action.leftRegular (Multiplicative (ZMod 2)))).hom,
      ← zmod2ActionHOPT.staticState_spec, h, zmod2ActionHOPT.staticState_spec]
  have h0 := congrArg
    (fun m : Action.leftRegular (Multiplicative (ZMod 2)) ⟶
        Action.leftRegular (Multiplicative (ZMod 2)) ↦
      Multiplicative.toAdd
        ((m.hom : Multiplicative (ZMod 2) → Multiplicative (ZMod 2))
          (Multiplicative.ofAdd (0 : ZMod 2))))
    hinj
  change (0 : ZMod 2) = 1 at h0
  exact absurd h0 (by decide)

/-- Sequential composition supermap on the static swap state squares to the static identity. -/
theorem zmod2ActionHOPT_swap_sq :
    (zmod2ActionHOPT.staticState zmod2RegularSwap ⊗ₘ
        zmod2ActionHOPT.staticState zmod2RegularSwap) ≫
      zmod2ActionHOPT.compManip
        (Action.leftRegular (Multiplicative (ZMod 2)))
        (Action.leftRegular (Multiplicative (ZMod 2)))
        (Action.leftRegular (Multiplicative (ZMod 2))) =
      (λ_ (𝟙_ (Action Type (Multiplicative (ZMod 2))))).hom ≫
        zmod2ActionHOPT.staticState (𝟙 (Action.leftRegular (Multiplicative (ZMod 2)))) := by
  rw [zmod2ActionHOPT.staticState_comp]
  congr 2
  ext (x : Multiplicative (ZMod 2))
  change (x * Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = x
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  rw [mul_assoc, hsq, mul_one]

end ConcreteInstantiations

end Papers.arxiv_2107_14581
