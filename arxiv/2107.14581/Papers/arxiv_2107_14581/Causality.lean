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
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Causality and Determinism in Higher Order Process Theories

This module formalizes Section 4.1 ("Causality and determinism") and Appendix D ("Enough effects
entails injective dualisation") of Wilson and Chiribella, *Causality in Higher Order Process
Theories* (`arXiv:2107.14581v2`), modelling higher order process theories (HOPTs) as closed
symmetric monoidal categories and their canonical dualising morphisms via `TauCeti.doubleDualMap`.

## Main declarations

* `Papers.arxiv_2107_14581.HasEnoughEffectsObj`,
  `Papers.arxiv_2107_14581.HasEnoughEffects`: separation of states by effects.
* `Papers.arxiv_2107_14581.HasInjectiveDualisation`: injectivity of post-composition
  with `TauCeti.doubleDualMap A` on states `𝟙_ C ⟶ A`.
* `Papers.arxiv_2107_14581.IsStarAutonomous`: invertibility of `TauCeti.doubleDualMap A`
  for every object `A`.
* `Papers.arxiv_2107_14581.IsDeterministic`: uniqueness of scalars `𝟙_ C ⟶ 𝟙_ C`.
* `Papers.arxiv_2107_14581.IsCausalObj`,
  `Papers.arxiv_2107_14581.IsCausalCategory`: uniqueness of effects `A ⟶ 𝟙_ C`.
* `Papers.arxiv_2107_14581.HasEnoughStates`: separation of processes by states.
* `Papers.arxiv_2107_14581.HasNoCorrelationsWithSingleState`: product factorization of
  joint states with single-state objects.
* `Papers.arxiv_2107_14581.IsDeterministic.of_isCausalCategory`,
  `Papers.arxiv_2107_14581.isDeterministic_of_monoidalSubcategory_causal`: determinism
  from causality of the whole category or of a monoidal subcategory.
* `Papers.arxiv_2107_14581.injectiveDualisation_of_hasEnoughEffects`,
  `Papers.arxiv_2107_14581.hasInjectiveDualisation_of_hasEnoughEffects`: Appendix D.
* `Papers.arxiv_2107_14581.SubsingletonTypeCat`,
  `Papers.arxiv_2107_14581.theorem2_counterexample`,
  `Papers.arxiv_2107_14581.isCausalCategory_iff_subsingleton_hom`,
  `Papers.arxiv_2107_14581.isCausalCategory_iff_unique_hom_of_isStarAutonomous`:
  refutation and sharp repairs of Theorem 2.
* `Papers.arxiv_2107_14581.DiscreteZObj`,
  `Papers.arxiv_2107_14581.discreteZ_isStarAutonomous`,
  `Papers.arxiv_2107_14581.discreteZ_hasNoCorrelationsWithSingleState`,
  `Papers.arxiv_2107_14581.discreteZ_subsingleton_hom`,
  `Papers.arxiv_2107_14581.discreteZ_not_isCausalCategory`,
  `Papers.arxiv_2107_14581.enoughStates_causal_counterexample`,
  `Papers.arxiv_2107_14581.subsingleton_effect_of_hasEnoughStates`,
  `Papers.arxiv_2107_14581.isCausalObj_of_hasEnoughStates`:
  refutation and sharp repairs of the Section 4.1 enough-states causality claim.

## Source correspondence

* Section 2.2 / Section 3 (`d_A`, enough effects, injective dualisation, `*`-autonomy) and
  Appendix D (`arXiv:2107.14581v2`).
* Section 4.1: determinism, causal objects and categories, monoidal subcategory remark, Theorem 2,
  and the enough-states causality proposition (`arXiv:2107.14581v2`).

## Formalization Notes

1. **Theorem 2 (injective dualisation and triviality)**: The source asserts that a HOPT with
   injective dualisation is causal if and only if `Nonempty (Unique (A ⟶ B))` for all `A, B`.
   In `SubsingletonTypeCat` (the full subcategory of `Type` on subsingleton types), enough effects,
   injective dualisation, and causality all hold, yet `SubsingletonTypeCat.of PUnit` has no
   morphisms to `SubsingletonTypeCat.of PEmpty`. Moreover, `∀ A B, Subsingleton (A ⟶ B)` alone
   does not imply `IsCausalCategory C` without `∀ A, Nonempty (A ⟶ 𝟙_ C)`, as shown by
   `DiscreteZObj`. Under `HasInjectiveDualisation C`, `IsCausalCategory C` is equivalent to
   `(∀ A, Nonempty (A ⟶ 𝟙_ C)) ∧ ∀ A B, Subsingleton (A ⟶ B)`, while under the stronger
   hypothesis `IsStarAutonomous C`, `IsCausalCategory C ↔ ∀ A B, Nonempty (Unique (A ⟶ B))` holds.
2. **Section 4.1 enough-states proposition**: The source asserts that in a deterministic HOPT, any
   object `A` with enough states is causal (`IsCausalObj A`). The proof establishes uniqueness of
   effects (`Subsingleton (A ⟶ 𝟙_ C)`), not existence (`Nonempty (A ⟶ 𝟙_ C)`). In `DiscreteZObj`
   (which is deterministic, `*`-autonomous, and has no correlations with single-state objects),
   `⟨1⟩` has enough states vacuously while `⟨1⟩ ⟶ 𝟙_ DiscreteZObj` is empty. Adding
   `Nonempty (A ⟶ 𝟙_ C)` yields `IsCausalObj A`.
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

universe v u

section ObjectPredicates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object `A` has *enough effects* if parallel states `ρ, σ : 𝟙_ C ⟶ A` agreeing on all
effects `e : A ⟶ 𝟙_ C` are equal. -/
def HasEnoughEffectsObj (A : C) : Prop :=
  ∀ ρ σ : 𝟙_ C ⟶ A, (∀ e : A ⟶ 𝟙_ C, ρ ≫ e = σ ≫ e) → ρ = σ

/-- Definition of `HasEnoughEffectsObj`. -/
theorem hasEnoughEffectsObj_def (A : C) :
    HasEnoughEffectsObj A = ∀ ρ σ : 𝟙_ C ⟶ A, (∀ e : A ⟶ 𝟙_ C, ρ ≫ e = σ ≫ e) → ρ = σ := by
  rfl

/-- Characterization of `HasEnoughEffectsObj`. -/
@[simp]
theorem hasEnoughEffectsObj_iff (A : C) :
    HasEnoughEffectsObj A ↔ ∀ ρ σ : 𝟙_ C ⟶ A, (∀ e : A ⟶ 𝟙_ C, ρ ≫ e = σ ≫ e) → ρ = σ :=
  Iff.rfl

/-- An object `A` in a monoidal category `C` is *causal* if it admits a unique effect
`A ⟶ 𝟙_ C`. -/
def IsCausalObj (A : C) : Prop :=
  Nonempty (Unique (A ⟶ 𝟙_ C))

/-- Definition of `IsCausalObj`. -/
theorem isCausalObj_def (A : C) :
    IsCausalObj A = Nonempty (Unique (A ⟶ 𝟙_ C)) := by
  rfl

/-- Characterization of `IsCausalObj`. -/
@[simp]
theorem isCausalObj_iff (A : C) :
    IsCausalObj A ↔ Nonempty (Unique (A ⟶ 𝟙_ C)) :=
  Iff.rfl

/-- An object `A` has *enough states* if parallel morphisms `f, g : A ⟶ X` agreeing on all states
`ρ : 𝟙_ C ⟶ A` are equal. -/
def HasEnoughStates (A : C) : Prop :=
  ∀ (X : C) (f g : A ⟶ X), (∀ ρ : 𝟙_ C ⟶ A, ρ ≫ f = ρ ≫ g) → f = g

/-- Definition of `HasEnoughStates`. -/
theorem hasEnoughStates_def (A : C) :
    HasEnoughStates A = ∀ (X : C) (f g : A ⟶ X), (∀ ρ : 𝟙_ C ⟶ A, ρ ≫ f = ρ ≫ g) → f = g := by
  rfl

/-- Characterization of `HasEnoughStates`. -/
@[simp]
theorem hasEnoughStates_iff (A : C) :
    HasEnoughStates A ↔ ∀ (X : C) (f g : A ⟶ X), (∀ ρ : 𝟙_ C ⟶ A, ρ ≫ f = ρ ≫ g) → f = g :=
  Iff.rfl

end ObjectPredicates

section CategoryPredicates

/-- A monoidal category `C` has *enough effects* if every object `A : C` has enough effects. -/
def HasEnoughEffects (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∀ A : C, HasEnoughEffectsObj A

/-- Definition of `HasEnoughEffects`. -/
theorem hasEnoughEffects_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    HasEnoughEffects C = ∀ A : C, HasEnoughEffectsObj A := by
  rfl

/-- Characterization of `HasEnoughEffects`. -/
@[simp]
theorem hasEnoughEffects_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    HasEnoughEffects C ↔ ∀ A : C, HasEnoughEffectsObj A :=
  Iff.rfl

/-- A closed symmetric monoidal category `C` has *injective dualisation* if for every object `A`,
post-composition with `TauCeti.doubleDualMap A` is injective on states `𝟙_ C ⟶ A`. -/
def HasInjectiveDualisation (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] : Prop :=
  ∀ A : C, Function.Injective (fun ρ : 𝟙_ C ⟶ A ↦ ρ ≫ TauCeti.doubleDualMap A)

/-- Definition of `HasInjectiveDualisation`. -/
theorem hasInjectiveDualisation_def (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] :
    HasInjectiveDualisation C =
      ∀ A : C, Function.Injective (fun ρ : 𝟙_ C ⟶ A ↦ ρ ≫ TauCeti.doubleDualMap A) := by
  rfl

/-- Characterization of `HasInjectiveDualisation`. -/
@[simp]
theorem hasInjectiveDualisation_iff (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] :
    HasInjectiveDualisation C ↔
      ∀ A : C, Function.Injective (fun ρ : 𝟙_ C ⟶ A ↦ ρ ≫ TauCeti.doubleDualMap A) :=
  Iff.rfl

/-- A closed symmetric monoidal category `C` is `*`-autonomous (with global dualising object `𝟙_ C`)
if `TauCeti.doubleDualMap A` is an isomorphism for every object `A : C`. -/
def IsStarAutonomous (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] : Prop :=
  ∀ A : C, IsIso (TauCeti.doubleDualMap A)

/-- Definition of `IsStarAutonomous`. -/
theorem isStarAutonomous_def (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] :
    IsStarAutonomous C = ∀ A : C, IsIso (TauCeti.doubleDualMap A) := by
  rfl

/-- Characterization of `IsStarAutonomous`. -/
@[simp]
theorem isStarAutonomous_iff (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] :
    IsStarAutonomous C ↔ ∀ A : C, IsIso (TauCeti.doubleDualMap A) :=
  Iff.rfl

/-- A monoidal category `C` is *deterministic* if it has a unique scalar `𝟙_ C ⟶ 𝟙_ C`. -/
def IsDeterministic (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  Nonempty (Unique (𝟙_ C ⟶ 𝟙_ C))

/-- Definition of `IsDeterministic`. -/
theorem isDeterministic_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    IsDeterministic C = Nonempty (Unique (𝟙_ C ⟶ 𝟙_ C)) := by
  rfl

/-- Characterization of `IsDeterministic`. -/
@[simp]
theorem isDeterministic_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    IsDeterministic C ↔ Nonempty (Unique (𝟙_ C ⟶ 𝟙_ C)) :=
  Iff.rfl

/-- A monoidal category `C` is *causal* if every object `A : C` is causal. -/
def IsCausalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∀ A : C, IsCausalObj A

/-- Definition of `IsCausalCategory`. -/
theorem isCausalCategory_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    IsCausalCategory C = ∀ A : C, IsCausalObj A := by
  rfl

/-- Characterization of `IsCausalCategory`. -/
@[simp]
theorem isCausalCategory_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    IsCausalCategory C ↔ ∀ A : C, IsCausalObj A :=
  Iff.rfl

/-- A monoidal category `C` has *no correlations with single-state objects* if every joint state
`ρ : 𝟙_ C ⟶ X ⊗ Y` with `Y` single-state factors through `(λ_ (𝟙_ C)).inv` and a product
`ρ' ⊗ₘ π`. -/
def HasNoCorrelationsWithSingleState (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∀ (X Y : C), Nonempty (Unique (𝟙_ C ⟶ Y)) →
    ∀ ρ : 𝟙_ C ⟶ X ⊗ Y, ∃ (ρ' : 𝟙_ C ⟶ X) (π : 𝟙_ C ⟶ Y), ρ = (λ_ (𝟙_ C)).inv ≫ (ρ' ⊗ₘ π)

/-- Definition of `HasNoCorrelationsWithSingleState`. -/
theorem hasNoCorrelationsWithSingleState_def (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    HasNoCorrelationsWithSingleState C =
      ∀ (X Y : C), Nonempty (Unique (𝟙_ C ⟶ Y)) →
        ∀ ρ : 𝟙_ C ⟶ X ⊗ Y, ∃ (ρ' : 𝟙_ C ⟶ X) (π : 𝟙_ C ⟶ Y), ρ = (λ_ (𝟙_ C)).inv ≫ (ρ' ⊗ₘ π) := by
  rfl

/-- Characterization of `HasNoCorrelationsWithSingleState`. -/
@[simp]
theorem hasNoCorrelationsWithSingleState_iff (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    HasNoCorrelationsWithSingleState C ↔
      ∀ (X Y : C), Nonempty (Unique (𝟙_ C ⟶ Y)) →
        ∀ ρ : 𝟙_ C ⟶ X ⊗ Y, ∃ (ρ' : 𝟙_ C ⟶ X) (π : 𝟙_ C ⟶ Y), ρ = (λ_ (𝟙_ C)).inv ≫ (ρ' ⊗ₘ π) :=
  Iff.rfl

/-- Every causal monoidal category is deterministic. -/
theorem IsDeterministic.of_isCausalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (h : IsCausalCategory C) : IsDeterministic C :=
  h (𝟙_ C)

/-- If a monoidal subcategory `P` consists of causal objects, then the ambient monoidal category `C`
is deterministic. -/
theorem isDeterministic_of_monoidalSubcategory_causal {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]
    (hP : ∀ A, P A → IsCausalObj A) : IsDeterministic C :=
  hP (𝟙_ C) P.prop_unit

/-- Every `*`-autonomous closed symmetric monoidal category has injective dualisation. -/
theorem hasInjectiveDualisation_of_isStarAutonomous {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hSA : IsStarAutonomous C) : HasInjectiveDualisation C := by
  intro A ρ σ h
  have hIso : IsIso (TauCeti.doubleDualMap A) := hSA A
  exact (cancel_mono (TauCeti.doubleDualMap A)).mp h

end CategoryPredicates

section AppendixD

private theorem eval_doubleDual_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] {A : C} (τ : 𝟙_ C ⟶ A) (e : A ⟶ 𝟙_ C) :
    (curry ((ρ_ A).hom ≫ e) ⊗ₘ (τ ≫ TauCeti.doubleDualMap A)) ≫
        (ihom.ev (A ⟶[C] 𝟙_ C)).app (𝟙_ C) =
      (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom ≫ (τ ≫ e) := by
  let eHat : 𝟙_ C ⟶ (A ⟶[C] 𝟙_ C) := curry ((ρ_ A).hom ≫ e)
  calc
    (eHat ⊗ₘ (τ ≫ TauCeti.doubleDualMap A)) ≫ (ihom.ev (A ⟶[C] 𝟙_ C)).app (𝟙_ C)
      = (eHat ⊗ₘ τ) ≫ (A ⟶[C] 𝟙_ C) ◁ TauCeti.doubleDualMap A ≫
          (ihom.ev (A ⟶[C] 𝟙_ C)).app (𝟙_ C) := by
        rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    _ = (eHat ⊗ₘ τ) ≫ (β_ (A ⟶[C] 𝟙_ C) A).hom ≫ (ihom.ev A).app (𝟙_ C) := by
        rw [TauCeti.whiskerLeft_doubleDualMap_comp_ev]
    _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (τ ⊗ₘ eHat) ≫ (ihom.ev A).app (𝟙_ C) := by
        rw [← Category.assoc, braiding_naturality, Category.assoc]
    _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (τ ▷ 𝟙_ C) ≫ A ◁ eHat ≫ (ihom.ev A).app (𝟙_ C) := by
        rw [tensorHom_def, Category.assoc]
    _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (τ ▷ 𝟙_ C) ≫ (ρ_ A).hom ≫ e := by
        rw [← uncurry_eq, uncurry_curry]
    _ = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom ≫ (τ ≫ e) := by
        rw [rightUnitor_naturality_assoc]

/-- **Appendix D**: If an object `A` in a closed symmetric monoidal category has enough effects,
then post-composition with `TauCeti.doubleDualMap A` is injective on states `𝟙_ C ⟶ A`. -/
theorem injectiveDualisation_of_hasEnoughEffects {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] {A : C}
    (hEff : HasEnoughEffectsObj A) :
    Function.Injective (fun ρ : 𝟙_ C ⟶ A ↦ ρ ≫ TauCeti.doubleDualMap A) := by
  intro ρ σ hEq
  dsimp only at hEq
  apply hEff
  intro e
  have hEval : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom ≫ (ρ ≫ e) =
      (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom ≫ (σ ≫ e) := by
    rw [← eval_doubleDual_eq ρ e, ← eval_doubleDual_eq σ e, hEq]
  exact (cancel_epi (ρ_ (𝟙_ C)).hom).mp ((cancel_epi (β_ (𝟙_ C) (𝟙_ C)).hom).mp hEval)

/-- **Appendix D (global)**: A closed symmetric monoidal category with enough effects has
injective dualisation. -/
theorem hasInjectiveDualisation_of_hasEnoughEffects {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hEff : HasEnoughEffects C) : HasInjectiveDualisation C :=
  fun A ↦ injectiveDualisation_of_hasEnoughEffects (hEff A)

end AppendixD

section Theorem2

private def homEquivStateIhom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [MonoidalClosed C] (A B : C) : (A ⟶ B) ≃ (𝟙_ C ⟶ (A ⟶[C] B)) where
  toFun f := curry ((ρ_ A).hom ≫ f)
  invFun g := (ρ_ A).inv ≫ uncurry g
  left_inv f := by simp
  right_inv g := by simp

/-- In a causal closed symmetric monoidal category with injective dualisation, every hom-type
`A ⟶ B` is a subsingleton. -/
theorem subsingleton_hom_of_isCausalCategory {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C]
    (hInj : HasInjectiveDualisation C) (hC : IsCausalCategory C) (A B : C) :
    Subsingleton (A ⟶ B) := by
  have hState : ∀ X : C, Subsingleton (𝟙_ C ⟶ X) := by
    intro X
    obtain ⟨u⟩ := hC (X ⟶[C] 𝟙_ C)
    have hSubDD : Subsingleton (𝟙_ C ⟶ ((X ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)) :=
      @Function.Injective.subsingleton _ _ _
        (homEquivStateIhom (X ⟶[C] 𝟙_ C) (𝟙_ C)).symm.injective (@Unique.instSubsingleton _ u)
    exact ⟨fun ρ σ ↦ hInj X (hSubDD.elim _ _)⟩
  have hSubAB : Subsingleton (𝟙_ C ⟶ (A ⟶[C] B)) := hState (A ⟶[C] B)
  exact (homEquivStateIhom A B).injective.subsingleton

/-- **Theorem 2 (repaired under injective dualisation)**: In a closed symmetric monoidal category
with injective dualisation, causality is equivalent to every object admitting at least one effect
and every hom-type `A ⟶ B` being a subsingleton. -/
theorem isCausalCategory_iff_subsingleton_hom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] (hInj : HasInjectiveDualisation C) :
    IsCausalCategory C ↔ (∀ A : C, Nonempty (A ⟶ 𝟙_ C)) ∧ ∀ A B : C, Subsingleton (A ⟶ B) := by
  constructor
  · intro hC
    exact ⟨fun A ↦ Nonempty.map (fun u ↦ u.default) (hC A),
      subsingleton_hom_of_isCausalCategory hInj hC⟩
  · rintro ⟨hEff, hSub⟩ A
    obtain ⟨e⟩ := hEff A
    exact ⟨@uniqueOfSubsingleton _ (hSub A (𝟙_ C)) e⟩

/-- **Theorem 2 (repaired under injective dualisation and nonempty effects)**: When every object
admits at least one effect and dualisation is injective, causality is equivalent to all
hom-types being subsingletons. -/
theorem isCausalCategory_iff_subsingleton_hom_of_nonempty_effect {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hInj : HasInjectiveDualisation C) (hEff : ∀ A : C, Nonempty (A ⟶ 𝟙_ C)) :
    IsCausalCategory C ↔ ∀ A B : C, Subsingleton (A ⟶ B) := by
  rw [isCausalCategory_iff_subsingleton_hom hInj]
  exact and_iff_right hEff

/-- **Theorem 2 (repaired under `*`-autonomy)**: In a `*`-autonomous closed symmetric monoidal
category, causality is equivalent to every hom-type `A ⟶ B` having a unique morphism. -/
theorem isCausalCategory_iff_unique_hom_of_isStarAutonomous {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (hSA : IsStarAutonomous C) :
    IsCausalCategory C ↔ ∀ A B : C, Nonempty (Unique (A ⟶ B)) := by
  refine ⟨fun hC A B ↦ ?_, fun hU A ↦ hU A (𝟙_ C)⟩
  have hSub : Subsingleton (A ⟶ B) :=
    subsingleton_hom_of_isCausalCategory (hasInjectiveDualisation_of_isStarAutonomous hSA) hC A B
  obtain ⟨eA⟩ := hC A
  obtain ⟨eBDual⟩ := hC (B ⟶[C] 𝟙_ C)
  have hIso : IsIso (TauCeti.doubleDualMap B) := hSA B
  let ρB : 𝟙_ C ⟶ B :=
    homEquivStateIhom (B ⟶[C] 𝟙_ C) (𝟙_ C) eBDual.default ≫ inv (TauCeti.doubleDualMap B)
  exact ⟨@uniqueOfSubsingleton _ hSub (eA.default ≫ ρB)⟩

/-- The object property of `Type` selecting subsingleton types (`PEmpty` and `PUnit`). -/
def subsingletonTypeProperty : ObjectProperty Type :=
  fun X ↦ Subsingleton X

/-- Characterization of `subsingletonTypeProperty`. -/
@[simp]
theorem subsingletonTypeProperty_iff (X : Type) :
    subsingletonTypeProperty X ↔ Subsingleton X :=
  Iff.rfl

/-- `subsingletonTypeProperty` contains `𝟙_ Type` and is closed under tensor products. -/
instance : subsingletonTypeProperty.IsMonoidal where
  prop_unit := inferInstanceAs (Subsingleton PUnit)
  prop_tensor X₁ X₂ h₁ h₂ := @instSubsingletonProd X₁ X₂ h₁ h₂

/-- `subsingletonTypeProperty` is closed under internal homs in `Type`. -/
instance : subsingletonTypeProperty.IsMonoidalClosed where
  prop_ihom X Y _ hY := by
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    let f₁ : 𝟙_ Type ⟶ (X ⟶[Type] Y) := ↾fun (_ : PUnit) ↦ z₁
    let f₂ : 𝟙_ Type ⟶ (X ⟶[Type] Y) := ↾fun (_ : PUnit) ↦ z₂
    have hUnc : uncurry f₁ = uncurry f₂ := by
      ext p
      exact @Subsingleton.elim _ hY _ _
    have hCur := congrArg curry hUnc
    rw [curry_uncurry, curry_uncurry] at hCur
    exact congrArg (fun (h : 𝟙_ Type ⟶ (X ⟶[Type] Y)) ↦ h PUnit.unit) hCur

/-- The full subcategory of `Type` spanned by subsingleton types (`PEmpty` and `PUnit`),
forming a closed symmetric monoidal category via `ObjectProperty.fullMonoidalClosedSubcategory`
and `ObjectProperty.fullSymmetricSubcategory`. -/
abbrev SubsingletonTypeCat : Type 1 :=
  ObjectProperty.FullSubcategory subsingletonTypeProperty

/-- Every object of `SubsingletonTypeCat` has a subsingleton underlying type. -/
instance SubsingletonTypeCat.instSubsingletonObj (X : SubsingletonTypeCat) :
    Subsingleton X.obj :=
  (subsingletonTypeProperty_iff X.obj).mp X.property

/-- Constructs an object of `SubsingletonTypeCat` from a subsingleton type. -/
def SubsingletonTypeCat.of (X : Type) [Subsingleton X] : SubsingletonTypeCat :=
  ⟨X, (subsingletonTypeProperty_iff X).mpr inferInstance⟩

/-- Underlying type of `SubsingletonTypeCat.of X`. -/
@[simp]
theorem SubsingletonTypeCat.of_obj (X : Type) [Subsingleton X] :
    (SubsingletonTypeCat.of X).obj = X := by
  rfl

/-- `SubsingletonTypeCat` has enough effects. -/
theorem subsingletonTypeCat_hasEnoughEffects : HasEnoughEffects SubsingletonTypeCat := by
  intro A ρ σ _
  ext x
  exact Subsingleton.elim (ρ.hom x) (σ.hom x)

/-- `SubsingletonTypeCat` has injective dualisation. -/
theorem subsingletonTypeCat_hasInjectiveDualisation :
    HasInjectiveDualisation SubsingletonTypeCat :=
  hasInjectiveDualisation_of_hasEnoughEffects subsingletonTypeCat_hasEnoughEffects

/-- `SubsingletonTypeCat` is a causal category. -/
theorem subsingletonTypeCat_isCausalCategory : IsCausalCategory SubsingletonTypeCat := by
  intro A
  exact ⟨{
    default := ObjectProperty.homMk (↾fun (_ : A.obj) ↦ (PUnit.unit : 𝟙_ Type))
    uniq := fun f ↦ by ext x; rfl }⟩

/-- There are no morphisms from `SubsingletonTypeCat.of PUnit` to
`SubsingletonTypeCat.of PEmpty`. -/
theorem subsingletonTypeCat_hom_punit_pempty_isEmpty :
    IsEmpty (SubsingletonTypeCat.of PUnit ⟶ SubsingletonTypeCat.of PEmpty) :=
  ⟨fun f ↦ (f.hom PUnit.unit).elim⟩

/-- **Counterexample to Theorem 2 as stated**: `SubsingletonTypeCat` is a closed symmetric
monoidal category with enough effects, injective dualisation, and causality, yet
`SubsingletonTypeCat.of PUnit ⟶ SubsingletonTypeCat.of PEmpty` is empty. -/
theorem theorem2_counterexample :
    HasEnoughEffects SubsingletonTypeCat ∧
      HasInjectiveDualisation SubsingletonTypeCat ∧
      IsCausalCategory SubsingletonTypeCat ∧
      IsEmpty (SubsingletonTypeCat.of PUnit ⟶ SubsingletonTypeCat.of PEmpty) ∧
      ¬ Nonempty (Unique (SubsingletonTypeCat.of PUnit ⟶ SubsingletonTypeCat.of PEmpty)) := by
  refine ⟨subsingletonTypeCat_hasEnoughEffects, subsingletonTypeCat_hasInjectiveDualisation,
    subsingletonTypeCat_isCausalCategory, subsingletonTypeCat_hom_punit_pempty_isEmpty, ?_⟩
  rintro ⟨u⟩
  exact subsingletonTypeCat_hom_punit_pempty_isEmpty.elim u.default

end Theorem2

section EnoughStates

/-- In a deterministic monoidal category, any object with enough states admits at most one
effect `A ⟶ 𝟙_ C`. -/
theorem subsingleton_effect_of_hasEnoughStates {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (hDet : IsDeterministic C) {A : C} (hStates : HasEnoughStates A) :
    Subsingleton (A ⟶ 𝟙_ C) := by
  obtain ⟨u⟩ := hDet
  exact ⟨fun e₁ e₂ ↦ hStates (𝟙_ C) e₁ e₂ (fun ρ ↦ Subsingleton.elim (ρ ≫ e₁) (ρ ≫ e₂))⟩

/-- **Section 4.1 enough-states proposition (repaired)**: In a deterministic monoidal category,
an object `A` with enough states and at least one effect `Nonempty (A ⟶ 𝟙_ C)` is causal. -/
theorem isCausalObj_of_hasEnoughStates {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (hDet : IsDeterministic C) {A : C} (hStates : HasEnoughStates A)
    (hEff : Nonempty (A ⟶ 𝟙_ C)) : IsCausalObj A := by
  obtain ⟨e⟩ := hEff
  exact ⟨@uniqueOfSubsingleton _ (subsingleton_effect_of_hasEnoughStates hDet hStates) e⟩

/-- Objects of the discrete `ℤ`-graded closed symmetric monoidal category, wrapping an integer
grade `val : ℤ`. -/
@[ext]
structure DiscreteZObj : Type where
  /-- The integer grade of the object. -/
  val : ℤ

/-- Discrete category structure on `DiscreteZObj` with morphisms `PLift (m.val = n.val)`. -/
instance : Category.{0} DiscreteZObj where
  Hom m n := PLift (m.val = n.val)
  id m := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- Every hom-type in `DiscreteZObj` has at most one morphism. -/
instance (m n : DiscreteZObj) : Subsingleton (m ⟶ n) :=
  ⟨fun f g ↦ by cases f; cases g; rfl⟩

/-- Monoidal category structure on `DiscreteZObj` given by integer addition with unit `0`. -/
instance : MonoidalCategory DiscreteZObj where
  tensorObj m n := ⟨m.val + n.val⟩
  whiskerLeft m _ _ f := ⟨congrArg (m.val + ·) f.down⟩
  whiskerRight f n := ⟨congrArg (· + n.val) f.down⟩
  tensorHom f g := ⟨congrArg₂ (· + ·) f.down g.down⟩
  tensorUnit := ⟨0⟩
  associator m n k :=
    { hom := ⟨add_assoc m.val n.val k.val⟩
      inv := ⟨(add_assoc m.val n.val k.val).symm⟩ }
  leftUnitor m :=
    { hom := ⟨zero_add m.val⟩
      inv := ⟨(zero_add m.val).symm⟩ }
  rightUnitor m :=
    { hom := ⟨add_zero m.val⟩
      inv := ⟨(add_zero m.val).symm⟩ }

/-- Symmetric monoidal structure on `DiscreteZObj` from commutativity of integer addition. -/
instance : SymmetricCategory DiscreteZObj where
  braiding m n :=
    { hom := ⟨add_comm m.val n.val⟩
      inv := ⟨add_comm n.val m.val⟩ }

/-- Closed monoidal structure on `DiscreteZObj` with internal hom
`(m ⟶[DiscreteZObj] n).val = n - m`. -/
instance : MonoidalClosed DiscreteZObj where
  closed m :=
    { rightAdj :=
        { obj := fun n ↦ ⟨n.val - m.val⟩
          map := fun f ↦ ⟨congrArg (· - m.val) f.down⟩ }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun X Y ↦
            { toFun := fun f ↦ ⟨eq_sub_of_add_eq' f.down⟩
              invFun := fun g ↦ ⟨add_eq_of_eq_sub' g.down⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          homEquiv_naturality_left_symm := fun _ _ ↦ rfl
          homEquiv_naturality_right := fun _ _ ↦ rfl } }

/-- The monoidal unit of `DiscreteZObj` has grade `0`. -/
@[simp]
theorem DiscreteZObj.tensorUnit_val : (𝟙_ DiscreteZObj).val = 0 := by
  rfl

/-- The tensor product of two objects in `DiscreteZObj` adds their grades. -/
@[simp]
theorem DiscreteZObj.tensorObj_val (m n : DiscreteZObj) : (m ⊗ n).val = m.val + n.val := by
  rfl

/-- The internal hom `m ⟶[DiscreteZObj] n` has grade `n.val - m.val`. -/
@[simp]
theorem DiscreteZObj.ihom_val (m n : DiscreteZObj) : (m ⟶[DiscreteZObj] n).val = n.val - m.val := by
  rfl

/-- `DiscreteZObj` is deterministic. -/
theorem discreteZ_isDeterministic : IsDeterministic DiscreteZObj :=
  ⟨{ default := ⟨rfl⟩, uniq := fun f ↦ Subsingleton.elim f ⟨rfl⟩ }⟩

/-- `DiscreteZObj` is `*`-autonomous with global dualising object `𝟙_ DiscreteZObj`. -/
theorem discreteZ_isStarAutonomous : IsStarAutonomous DiscreteZObj := by
  intro m
  refine ⟨⟨⟨sub_sub_cancel 0 m.val⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- `DiscreteZObj` has no correlations with single-state objects. -/
theorem discreteZ_hasNoCorrelationsWithSingleState :
    HasNoCorrelationsWithSingleState DiscreteZObj := by
  intro X Y hY ρ
  obtain ⟨u⟩ := hY
  have hY0 : (0 : ℤ) = Y.val := u.default.down
  have hX : (𝟙_ DiscreteZObj).val = X.val := by simpa [← hY0] using ρ.down
  exact ⟨⟨hX⟩, u.default, Subsingleton.elim _ _⟩

/-- Every object of `DiscreteZObj` has enough states. -/
theorem discreteZ_hasEnoughStates (m : DiscreteZObj) : HasEnoughStates m :=
  fun _ f g _ ↦ Subsingleton.elim f g

/-- The hom-type `(⟨1⟩ : DiscreteZObj) ⟶ (⟨0⟩ : DiscreteZObj)` is empty. -/
theorem discreteZ_hom_one_zero_isEmpty :
    IsEmpty ((⟨1⟩ : DiscreteZObj) ⟶ (⟨0⟩ : DiscreteZObj)) :=
  ⟨fun f ↦ by have h : (1 : ℤ) = 0 := f.down; omega⟩

/-- `(⟨1⟩ : DiscreteZObj)` is not causal. -/
theorem discreteZ_not_isCausalObj_one : ¬ IsCausalObj (⟨1⟩ : DiscreteZObj) := by
  rintro ⟨u⟩
  exact discreteZ_hom_one_zero_isEmpty.elim u.default

/-- Every hom-type in `DiscreteZObj` is a subsingleton. -/
theorem discreteZ_subsingleton_hom (A B : DiscreteZObj) : Subsingleton (A ⟶ B) :=
  inferInstance

/-- `DiscreteZObj` is not a causal category, witnessing that `∀ A B, Subsingleton (A ⟶ B)`
alone does not imply causality even in a `*`-autonomous category without `Nonempty (A ⟶ 𝟙_ C)`. -/
theorem discreteZ_not_isCausalCategory : ¬ IsCausalCategory DiscreteZObj :=
  fun hC ↦ discreteZ_not_isCausalObj_one (hC ⟨1⟩)

/-- **Counterexample to the Section 4.1 enough-states proposition as stated**: `DiscreteZObj` is
deterministic, `*`-autonomous, and has no correlations with single-state objects, and `⟨1⟩` has
enough states, yet `(⟨1⟩ : DiscreteZObj) ⟶ (⟨0⟩ : DiscreteZObj)` is empty so `⟨1⟩` is not causal. -/
theorem enoughStates_causal_counterexample :
    IsDeterministic DiscreteZObj ∧
      IsStarAutonomous DiscreteZObj ∧
      HasNoCorrelationsWithSingleState DiscreteZObj ∧
      HasEnoughStates (⟨1⟩ : DiscreteZObj) ∧
      IsEmpty ((⟨1⟩ : DiscreteZObj) ⟶ (⟨0⟩ : DiscreteZObj)) ∧
      ¬ IsCausalObj (⟨1⟩ : DiscreteZObj) :=
  ⟨discreteZ_isDeterministic, discreteZ_isStarAutonomous,
    discreteZ_hasNoCorrelationsWithSingleState, discreteZ_hasEnoughStates ⟨1⟩,
    discreteZ_hom_one_zero_isEmpty, discreteZ_not_isCausalObj_one⟩

end EnoughStates

end Papers.arxiv_2107_14581
