module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2107_14581.Causality

/-!
# The No-Signalling Tensor Product and `SWAP` Triviality

This module formalizes Section 4.2 ("The no-signalling tensor product"), Section 4.3 ("Tensor
product processes vs bipartite processes"), Appendix G, and the Erratum 3 counterexample and sharp
repaired theorems for the `SWAP` triviality theorem of Wilson and Chiribella, *Causality in Higher
Order Process Theories* (`arXiv:2107.14581v2`).

## Main declarations

* `Papers.arxiv_2107_14581.IsNonSignalling`: non-signalling predicate for a bipartite
  output morphism `m : A ⟶ A' ⊗ X`.
* `Papers.arxiv_2107_14581.sigDotBox`: dynamic evaluation of the static process wire of a
  state `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X` on input `A`.
* `Papers.arxiv_2107_14581.nonSignalling_sigDotBox`: in a deterministic closed symmetric
  monoidal category with no correlations with single-state objects, `sigDotBox f` is
  non-signalling whenever `A` and `A'` are causal.
* `Papers.arxiv_2107_14581.bipartiteDynamic`,
  `Papers.arxiv_2107_14581.bipartite_nonSignalling`: dynamic bipartite process induced by
  a state `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')` and its one-way non-signalling marginals when
  `A, A', B, B'` are causal.
* `Papers.arxiv_2107_14581.parManipCSMC`: the canonical parallel-composition morphism
  `((A ⟶[C] A') ⊗ (B ⟶[C] B')) ⟶ ((A ⊗ B) ⟶[C] (A' ⊗ B'))`.
* `Papers.arxiv_2107_14581.swapTriviality_counterexample`: counterexample in
  `SubsingletonTypeCat` refuting the unguarded `SWAP` triviality claim when `A` and `B` have no
  states.
* `Papers.arxiv_2107_14581.subsingleton_state_of_isIso_parManip_swap`,
  `Papers.arxiv_2107_14581.unique_state_of_isIso_parManip_swap`: sharp repaired theorems
  showing `Subsingleton (𝟙_ C ⟶ A)` when `B` admits a state and unique states when both `A` and
  `B` admit states.

## Source correspondence

* Section 4.2 (``): `IsNonSignalling` (`figs/definition_non_sig.tikz`),
  `sigDotBox` (`figs/sigdotbox.tikz`), `nonSignalling_sigDotBox` (`figs/provenonsig1_a.tikz`,
  `figs/provenonsig2_a.tikz`), and `bipartiteDynamic` / `bipartite_nonSignalling`
  (`figs/beamer_nonsig_A.tikz`, `figs/beamer_nonsig_B.tikz`, `figs/beamer_proof.tikz`).
* Section 4.3 & Appendix G: `parManipCSMC` (`figs/parplace2new_a.tikz`, `figs/tensor.tikz`) and
  the `SWAP` triviality theorem (`figs/trivial1_a.tikz`) in `arXiv:2107.14581v2`.

## Formalization Notes

3. **`SWAP` triviality theorem (Section 4.3 / Appendix G)**: The source asserts that in a
   deterministic HOPT with no correlations with single-state objects, if `A` and `B` are causal
   and `parManipCSMC A B B A : (A ⟶[C] B) ⊗ (B ⟶[C] A) ⟶ (A ⊗ B) ⟶[C] (B ⊗ A)` is an
   isomorphism, then `A` and `B` are single-state objects (`Nonempty (Unique (𝟙_ C ⟶ A))` and
   `Nonempty (Unique (𝟙_ C ⟶ B))`). The diagrammatic proof in Appendix G assumes a state
   `κ : 𝟙_ C ⟶ B` and shows every state `ρ : 𝟙_ C ⟶ A` equals a fixed state `κ' : 𝟙_ C ⟶ A`,
   yielding `Subsingleton (𝟙_ C ⟶ A)` rather than existence of states. In `SubsingletonTypeCat`
   (which is deterministic, causal, and has no correlations with single-state objects), taking
   `A = B = SubsingletonTypeCat.of PEmpty` makes `parManipCSMC A B B A` an isomorphism while
   `𝟙_ SubsingletonTypeCat ⟶ A` is empty. Adding `Nonempty (𝟙_ C ⟶ B)` yields
   `Subsingleton (𝟙_ C ⟶ A)`, and adding both `Nonempty (𝟙_ C ⟶ A)` and `Nonempty (𝟙_ C ⟶ B)`
   yields `Nonempty (Unique (𝟙_ C ⟶ A)) ∧ Nonempty (Unique (𝟙_ C ⟶ B))`.
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory

universe v u

section NonSignallingDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A process `m : A ⟶ A' ⊗ X` is *non-signalling* from `A` to `X` if for every effect
`πA' : A' ⟶ 𝟙_ C`, post-composing `m` with `(πA' ⊗ₘ 𝟙 X) ≫ (λ_ X).hom` factors through an
effect `πA : A ⟶ 𝟙_ C` and a state `ρ : 𝟙_ C ⟶ X`. -/
def IsNonSignalling {A A' X : C} (m : A ⟶ A' ⊗ X) : Prop :=
  ∀ πA' : A' ⟶ 𝟙_ C, ∃ (πA : A ⟶ 𝟙_ C) (ρ : 𝟙_ C ⟶ X),
    m ≫ (πA' ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = πA ≫ ρ

/-- Definition of `IsNonSignalling`. -/
theorem isNonSignalling_def {A A' X : C} (m : A ⟶ A' ⊗ X) :
    IsNonSignalling m =
      ∀ πA' : A' ⟶ 𝟙_ C, ∃ (πA : A ⟶ 𝟙_ C) (ρ : 𝟙_ C ⟶ X),
        m ≫ (πA' ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = πA ≫ ρ := by
  rfl

/-- Characterization of `IsNonSignalling`. -/
@[simp]
theorem isNonSignalling_iff {A A' X : C} (m : A ⟶ A' ⊗ X) :
    IsNonSignalling m ↔
      ∀ πA' : A' ⟶ 𝟙_ C, ∃ (πA : A ⟶ 𝟙_ C) (ρ : 𝟙_ C ⟶ X),
        m ≫ (πA' ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = πA ≫ ρ :=
  Iff.rfl

end NonSignallingDef

section ClosedHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

@[reassoc]
private lemma uncurry'_eq_rightUnitor_inv_comp_uncurry {X Y : C} (g : 𝟙_ C ⟶ (X ⟶[C] Y)) :
    uncurry' g = (ρ_ X).inv ≫ uncurry g := by
  have h := whiskerLeft_curry'_ihom_ev_app (uncurry' g)
  rw [curry'_uncurry'] at h
  rw [uncurry_eq, h, Iso.inv_hom_id_assoc]

private lemma singleState_ihom_unit {A : C} (hA : IsCausalObj A) :
    Nonempty (Unique (𝟙_ C ⟶ (A ⟶[C] 𝟙_ C))) := by
  obtain ⟨uA⟩ := (isCausalObj_iff A).mp hA
  exact ⟨@Equiv.unique _ _ uA (MonoidalClosed.curryHomEquiv' (X := A) (Y := 𝟙_ C)).symm⟩

/-- Given a bipartite state `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X`, `sigDotBox f : A ⟶ A' ⊗ X` evaluates
the static process wire `A ⟶[C] A'` on input `A` while passing `X` through. -/
def sigDotBox {A A' X : C} (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) : A ⟶ A' ⊗ X :=
  (ρ_ A).inv ≫ A ◁ f ≫ (α_ A (A ⟶[C] A') X).inv ≫ (ihom.ev A).app A' ▷ X

/-- Definition of `sigDotBox`. -/
theorem sigDotBox_def {A A' X : C} (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) :
    sigDotBox f =
      (ρ_ A).inv ≫ A ◁ f ≫ (α_ A (A ⟶[C] A') X).inv ≫ (ihom.ev A).app A' ▷ X := by
  rfl

/-- Post-composing the `A'` output of `sigDotBox f` with `g : A' ⟶ A''` corresponds to
post-composing the static process wire of `f` with `(ihom A).map g`. -/
@[reassoc, simp]
theorem sigDotBox_comp_ihom_map {A A' A'' X : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) (g : A' ⟶ A'') :
    sigDotBox (f ≫ ((ihom A).map g ▷ X)) = sigDotBox f ≫ (g ▷ X) := by
  rw [sigDotBox_def, sigDotBox_def, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, ihom.ev_naturality, comp_whiskerRight]
  simp only [Category.assoc]

/-- Post-composing the `X` output of `sigDotBox f` with `g : X ⟶ Y` corresponds to
post-composing the `X` wire of `f` with `g`. -/
@[reassoc, simp]
theorem sigDotBox_comp_whiskerLeft {A A' X Y : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) (g : X ⟶ Y) :
    sigDotBox (f ≫ ((A ⟶[C] A') ◁ g)) = sigDotBox f ≫ (A' ◁ g) := by
  rw [sigDotBox_def, sigDotBox_def, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Functor.id_obj, Category.assoc]

/-- Evaluating `sigDotBox` on a product state `(λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ x)` yields
`(ρ_ A).inv ≫ (uncurry' g ⊗ₘ x)`. -/
@[simp]
theorem sigDotBox_product {A A' X : C}
    (g : 𝟙_ C ⟶ (A ⟶[C] A')) (x : 𝟙_ C ⟶ X) :
    sigDotBox ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ x)) = (ρ_ A).inv ≫ (uncurry' g ⊗ₘ x) := by
  have hUnit : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := unitors_inv_equal
  rw [sigDotBox_def, tensorHom_def' g x]
  simp only [MonoidalCategory.whiskerLeft_comp, Functor.id_obj, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← uncurry_eq,
    associator_inv_naturality_right_assoc, whisker_exchange, hUnit,
    ← rightUnitor_tensor_inv_assoc, ← rightUnitor_inv_naturality_assoc,
    ← uncurry'_eq_rightUnitor_inv_comp_uncurry_assoc, tensorHom_def', whisker_exchange,
    ← rightUnitor_inv_naturality_assoc]

end ClosedHelpers

section SymmetricHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma separate_left_singleState {X Y : C}
    (hNoCorr : HasNoCorrelationsWithSingleState C)
    (hY : Nonempty (Unique (𝟙_ C ⟶ Y))) (f : 𝟙_ C ⟶ Y ⊗ X) :
    ∃ (π : 𝟙_ C ⟶ Y) (ρ : 𝟙_ C ⟶ X), f = (λ_ (𝟙_ C)).inv ≫ (π ⊗ₘ ρ) := by
  obtain ⟨ρ, π, hEq⟩ :=
    (hasNoCorrelationsWithSingleState_iff C).mp hNoCorr X Y hY (f ≫ (β_ Y X).hom)
  refine ⟨π, ρ, ?_⟩
  have hSym : f = (f ≫ (β_ Y X).hom) ≫ (β_ X Y).hom := by simp
  rw [hSym, hEq, Category.assoc, braiding_naturality]
  simp [unitors_inv_equal]

@[reassoc]
private lemma tensorμ_braiding_coherence (A B U V : C) :
    ((α_ A U V).inv ▷ B) ≫ (α_ (A ⊗ U) V B).hom ≫ ((A ⊗ U) ◁ (β_ V B).hom) =
      (α_ A (U ⊗ V) B).hom ≫ (A ◁ (β_ (U ⊗ V) B).hom) ≫
        (α_ A B (U ⊗ V)).inv ≫ tensorμ A B U V := by
  dsimp only [tensorμ]
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding B (U ⊗ V), braiding_tensor_right_inv,
    SymmetricCategory.braiding_swap_eq_inv_braiding B V]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A (α_ B U V).hom (α_ B U V).inv,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc A ((β_ B U).inv ▷ V) ((β_ B U).hom ▷ V),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  monoidal

@[reassoc]
private lemma whiskerRight_sigDotBox_prefix {A B W : C} (f : 𝟙_ C ⟶ W) :
    (ρ_ A).inv ▷ B ≫ (A ◁ f) ▷ B ≫ (α_ A W B).hom ≫
      A ◁ (β_ W B).hom ≫ (α_ A B W).inv =
      (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ f := by
  rw [associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A (f ▷ B) (β_ W B).hom,
    braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right]
  have hUnit : (ρ_ A).inv ▷ B ≫ (α_ A (𝟙_ C) B).hom ≫ A ◁ (β_ (𝟙_ C) B).hom ≫
      (α_ A B (𝟙_ C)).inv ≫ (A ⊗ B) ◁ f = (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ f := by
    rw [braiding_tensorUnit_left]
    monoidal
  simpa only [Category.assoc] using hUnit

@[reassoc]
private lemma tensorμ_braiding_swap_natural (A B U V : C) :
    ((B ⊗ A) ◁ (β_ U V).hom) ≫ tensorμ B A V U =
      ((β_ B A).hom ▷ (U ⊗ V)) ≫ tensorμ A B U V ≫ (β_ (A ⊗ U) (B ⊗ V)).hom := by
  have h1 : ((β_ B A).hom ▷ (U ⊗ V)) ≫ tensorμ A B U V =
      (α_ (B ⊗ A) U V).inv ≫ ((α_ B A U).hom ▷ V) ≫ ((β_ B (A ⊗ U)).hom ▷ V) ≫
        (α_ (A ⊗ U) B V).hom := by
    rw [braiding_tensor_right_hom]
    dsimp only [tensorμ]
    monoidal
  rw [← Category.assoc (((β_ B A).hom ▷ (U ⊗ V))), h1]
  simp only [Category.assoc, braiding_tensor_right_hom (A ⊗ U) B V, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ B (A ⊗ U)).hom ▷ V), ← comp_whiskerRight,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp,
    braiding_tensor_left_hom A U V]
  dsimp only [tensorμ]
  monoidal

end SymmetricHelpers

section Section42

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- **Theorem (Non-signalling processes, Section 4.2)**: in a deterministic closed symmetric
monoidal category with no correlations with single-state objects, if `A` and `A'` are causal, then
for every state `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X`, the induced process `sigDotBox f : A ⟶ A' ⊗ X` is
non-signalling from `A` to `X`. -/
theorem nonSignalling_sigDotBox
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' X : C} (hA : IsCausalObj A) (hA' : IsCausalObj A')
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ X) :
    IsNonSignalling (sigDotBox f) := by
  have hSingle : Nonempty (Unique (𝟙_ C ⟶ (A ⟶[C] 𝟙_ C))) := singleState_ihom_unit hA
  obtain ⟨uDet⟩ := (isDeterministic_iff C).mp hDet
  obtain ⟨uA⟩ := (isCausalObj_iff A).mp hA
  obtain ⟨uA'⟩ := (isCausalObj_iff A').mp hA'
  obtain ⟨π, ρ, hSep⟩ := separate_left_singleState hNoCorr hSingle
    (f ≫ ((ihom A).map uA'.default ▷ X))
  intro πA'
  refine ⟨uA.default, ρ, ?_⟩
  have hScalar : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) :=
    (uDet.uniq _).trans (uDet.uniq _).symm
  rw [uA'.uniq πA', tensorHom_id, ← sigDotBox_comp_ihom_map_assoc, hSep, sigDotBox_product,
    Category.assoc, tensorHom_def, Category.assoc, leftUnitor_naturality,
    ← Category.assoc ((ρ_ A).inv), ← rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc ((ρ_ (𝟙_ C)).inv), hScalar, Category.id_comp, uA.uniq (uncurry' π)]

/-- Dynamic bipartite process `A ⊗ B ⟶ A' ⊗ B'` obtained by inserting the two static process wires
of `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')` into evaluation morphisms on `A` and `B`. -/
def bipartiteDynamic {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) : A ⊗ B ⟶ A' ⊗ B' :=
  (sigDotBox f ▷ B) ≫ (α_ A' (B ⟶[C] B') B).hom ≫
    (A' ◁ ((β_ (B ⟶[C] B') B).hom ≫ (ihom.ev B).app B'))

/-- Definition of `bipartiteDynamic`. -/
theorem bipartiteDynamic_def {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) :
    bipartiteDynamic f =
      (sigDotBox f ▷ B) ≫ (α_ A' (B ⟶[C] B') B).hom ≫
        (A' ◁ ((β_ (B ⟶[C] B') B).hom ≫ (ihom.ev B).app B')) := by
  rfl

/-- Evaluating `bipartiteDynamic` on a product state `(λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h)` yields
`uncurry' g ⊗ₘ uncurry' h`. -/
@[simp]
theorem bipartiteDynamic_product {A A' B B' : C}
    (g : 𝟙_ C ⟶ (A ⟶[C] A')) (h : 𝟙_ C ⟶ (B ⟶[C] B')) :
    bipartiteDynamic ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h)) = uncurry' g ⊗ₘ uncurry' h := by
  rw [bipartiteDynamic_def, sigDotBox_product]
  let evB : B ⊗ (B ⟶[C] B') ⟶ B' := (ihom.ev B).app B'
  change (((ρ_ A).inv ≫ (uncurry' g ⊗ₘ h)) ▷ B) ≫ (α_ A' (B ⟶[C] B') B).hom ≫
      (A' ◁ ((β_ (B ⟶[C] B') B).hom ≫ evB)) =
    uncurry' g ⊗ₘ uncurry' h
  rw [tensorHom_def' (uncurry' g) h, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange (uncurry' g) ((β_ (B ⟶[C] B') B).hom ≫ evB),
    associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A (h ▷ B) ((β_ (B ⟶[C] B') B).hom ≫ evB),
    braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, ← uncurry_eq,
    ← MonoidalCategory.whiskerLeft_comp A (ρ_ B).inv (uncurry h),
    ← uncurry'_eq_rightUnitor_inv_comp_uncurry]
  simp only [Category.assoc]
  rw [← Category.assoc ((ρ_ A).inv ▷ B), ← Category.assoc (((ρ_ A).inv ▷ B) ≫ _),
    Category.assoc ((ρ_ A).inv ▷ B), triangle, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, ← tensorHom_def']

private lemma bipartiteDynamic_comp_discardLeft {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B'))
    (eA' : A' ⟶ 𝟙_ C) (πA : A ⟶ 𝟙_ C) (ρB : 𝟙_ C ⟶ (B ⟶[C] B'))
    (hNS : sigDotBox f ≫ (eA' ⊗ₘ 𝟙 (B ⟶[C] B')) ≫ (λ_ (B ⟶[C] B')).hom = πA ≫ ρB) :
    bipartiteDynamic f ≫ (eA' ⊗ₘ 𝟙 B') = πA ⊗ₘ uncurry' ρB := by
  have hSig : sigDotBox f ≫ (eA' ▷ (B ⟶[C] B')) =
      πA ≫ ρB ≫ (λ_ (B ⟶[C] B')).inv := by
    rw [← tensorHom_id, ← Category.assoc, ← hNS]
    simp
  have hTri : (λ_ (B ⟶[C] B')).inv ▷ B ≫ (α_ (𝟙_ C) (B ⟶[C] B') B).hom =
      (λ_ ((B ⟶[C] B') ⊗ B)).inv := by
    monoidal
  rw [bipartiteDynamic_def, tensorHom_id, Category.assoc, Category.assoc]
  simp only [Functor.id_obj]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hSig,
    comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    ← Category.assoc ((λ_ (B ⟶[C] B')).inv ▷ B), hTri, ← leftUnitor_inv_naturality,
    Category.assoc, braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc,
    ← Category.assoc (B ◁ ρB), ← uncurry_eq, ← uncurry'_eq_rightUnitor_inv_comp_uncurry_assoc,
    leftUnitor_inv_naturality, Iso.hom_inv_id_assoc, ← tensorHom_def]

private theorem bipartiteDynamic_eq_tensorμ {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) :
    bipartiteDynamic f =
      (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ f) ≫
        tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫
        ((ihom.ev A).app A' ⊗ₘ (ihom.ev B).app B') := by
  rw [bipartiteDynamic_def, sigDotBox_def]
  let evA : A ⊗ (A ⟶[C] A') ⟶ A' := (ihom.ev A).app A'
  let evB : B ⊗ (B ⟶[C] B') ⟶ B' := (ihom.ev B).app B'
  change ((ρ_ A).inv ≫ A ◁ f ≫ (α_ A (A ⟶[C] A') (B ⟶[C] B')).inv ≫
      evA ▷ (B ⟶[C] B')) ▷ B ≫ (α_ A' (B ⟶[C] B') B).hom ≫
      (A' ◁ ((β_ (B ⟶[C] B') B).hom ≫ evB)) =
    (ρ_ (A ⊗ B)).inv ≫ ((A ⊗ B) ◁ f) ≫
      tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫ (evA ⊗ₘ evB)
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whisker_exchange, ← tensorHom_def evA evB,
    tensorμ_braiding_coherence_assoc, whiskerRight_sigDotBox_prefix_assoc]

private theorem bipartiteDynamic_braiding {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) :
    bipartiteDynamic (f ≫ (β_ (A ⟶[C] A') (B ⟶[C] B')).hom) =
      (β_ B A).hom ≫ bipartiteDynamic f ≫ (β_ A' B').hom := by
  rw [bipartiteDynamic_eq_tensorμ, bipartiteDynamic_eq_tensorμ]
  simp only [MonoidalCategory.whiskerLeft_comp, Functor.id_obj, Category.assoc]
  rw [braiding_naturality, tensorμ_braiding_swap_natural_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- **Corollary (Bipartite non-signalling channels, Section 4.2)**: in a deterministic closed
symmetric monoidal category with no correlations with single-state objects, if `A, A', B, B'` are
causal, then every state `f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')` induces a bipartite process
`bipartiteDynamic f : A ⊗ B ⟶ A' ⊗ B'` admitting dynamic marginals `fA : A ⟶ A'` and
`fB : B ⟶ B'` satisfying both one-way non-signalling equations. -/
theorem bipartite_nonSignalling
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A A' B B' : C} (hA : IsCausalObj A) (hA' : IsCausalObj A')
    (hB : IsCausalObj B) (hB' : IsCausalObj B')
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) :
    ∃ (fA : A ⟶ A') (fB : B ⟶ B'),
      (∀ (eA : A ⟶ 𝟙_ C) (eA' : A' ⟶ 𝟙_ C),
        bipartiteDynamic f ≫ (eA' ⊗ₘ 𝟙 B') = eA ⊗ₘ fB) ∧
      (∀ (eB : B ⟶ 𝟙_ C) (eB' : B' ⟶ 𝟙_ C),
        bipartiteDynamic f ≫ (𝟙 A' ⊗ₘ eB') = fA ⊗ₘ eB) := by
  obtain ⟨uA⟩ := (isCausalObj_iff A).mp hA
  obtain ⟨uA'⟩ := (isCausalObj_iff A').mp hA'
  obtain ⟨uB⟩ := (isCausalObj_iff B).mp hB
  obtain ⟨uB'⟩ := (isCausalObj_iff B').mp hB'
  obtain ⟨πA, ρB, hLeft⟩ :=
    (isNonSignalling_iff _).mp (nonSignalling_sigDotBox hDet hNoCorr hA hA' f) uA'.default
  let fSwap : 𝟙_ C ⟶ (B ⟶[C] B') ⊗ (A ⟶[C] A') :=
    f ≫ (β_ (A ⟶[C] A') (B ⟶[C] B')).hom
  obtain ⟨πB, ρA, hRight⟩ :=
    (isNonSignalling_iff _).mp (nonSignalling_sigDotBox hDet hNoCorr hB hB' fSwap) uB'.default
  refine ⟨uncurry' ρA, uncurry' ρB, ?_, ?_⟩
  · intro eA eA'
    rw [uA.uniq eA, uA'.uniq eA', ← uA.uniq πA]
    exact bipartiteDynamic_comp_discardLeft f uA'.default πA ρB hLeft
  · intro eB eB'
    rw [uB.uniq eB, uB'.uniq eB', ← uB.uniq πB]
    have hSwap := bipartiteDynamic_comp_discardLeft fSwap uB'.default πB ρA hRight
    have hConj :
        bipartiteDynamic f ≫ (𝟙 A' ⊗ₘ uB'.default) =
          (β_ A B).hom ≫ (bipartiteDynamic fSwap ≫ (uB'.default ⊗ₘ 𝟙 A')) ≫
            (β_ (𝟙_ C) A').hom := by
      have hInv : bipartiteDynamic f =
          (β_ A B).hom ≫ bipartiteDynamic fSwap ≫ (β_ B' A').hom := by
        rw [bipartiteDynamic_braiding f]
        simp
      rw [hInv]
      simp only [Category.assoc, braiding_naturality]
    rw [hConj, hSwap, ← braiding_naturality_assoc]
    simp

end Section42

section Section43AndAppendixG

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Canonical parallel-composition supermap
`((A ⟶[C] A') ⊗ (B ⟶[C] B')) ⟶ ((A ⊗ B) ⟶[C] (A' ⊗ B'))`, defined as the transpose of
braided parallel evaluation. -/
def parManipCSMC (A A' B B' : C) :
    ((A ⟶[C] A') ⊗ (B ⟶[C] B')) ⟶ ((A ⊗ B) ⟶[C] (A' ⊗ B')) :=
  curry (tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫
    ((ihom.ev A).app A' ⊗ₘ (ihom.ev B).app B'))

/-- Definition of `parManipCSMC`. -/
theorem parManipCSMC_def (A A' B B' : C) :
    parManipCSMC A A' B B' =
      curry (tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫
        ((ihom.ev A).app A' ⊗ₘ (ihom.ev B).app B')) := by
  rfl

/-- Uncurrying `parManipCSMC A A' B B'` gives the braided parallel evaluation. -/
@[simp]
theorem uncurry_parManipCSMC (A A' B B' : C) :
    uncurry (parManipCSMC A A' B B') =
      tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫
        ((ihom.ev A).app A' ⊗ₘ (ihom.ev B).app B') :=
  uncurry_curry _

/-- Evaluating `parManipCSMC A A' B B'` on `A ⊗ B` yields the braided parallel evaluation. -/
@[reassoc]
theorem whiskerLeft_parManipCSMC_comp_ev (A A' B B' : C) :
    (A ⊗ B) ◁ parManipCSMC A A' B B' ≫ (ihom.ev (A ⊗ B)).app (A' ⊗ B') =
      tensorμ A B (A ⟶[C] A') (B ⟶[C] B') ≫
        ((ihom.ev A).app A' ⊗ₘ (ihom.ev B).app B') :=
  whiskerLeft_curry_ihom_ev_app _ _ _

/-- Evaluating `f ≫ parManipCSMC A A' B B'` dynamically via `uncurry'` recovers
`bipartiteDynamic f`. -/
@[simp]
theorem uncurry'_comp_parManipCSMC {A A' B B' : C}
    (f : 𝟙_ C ⟶ (A ⟶[C] A') ⊗ (B ⟶[C] B')) :
    uncurry' (f ≫ parManipCSMC A A' B B') = bipartiteDynamic f := by
  rw [uncurry'_eq_rightUnitor_inv_comp_uncurry, uncurry_natural_left, uncurry_parManipCSMC,
    bipartiteDynamic_eq_tensorμ]

/-- Post-composing `parManipCSMC A A' B B'` with `(ihom (A ⊗ B)).map (g ⊗ₘ h)` distributes
factorwise into `(ihom A).map g ⊗ₘ (ihom B).map h`. -/
@[reassoc (attr := simp)]
theorem parManipCSMC_comp_ihom_map {A A' A'' B B' B'' : C}
    (g : A' ⟶ A'') (h : B' ⟶ B'') :
    parManipCSMC A A' B B' ≫ (ihom (A ⊗ B)).map (g ⊗ₘ h) =
      ((ihom A).map g ⊗ₘ (ihom B).map h) ≫ parManipCSMC A A'' B B'' := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_parManipCSMC, uncurry_natural_left, uncurry_parManipCSMC]
  simp only [Category.assoc]
  rw [tensorμ_natural_right_assoc, tensorHom_comp_tensorHom, ← ihom.ev_naturality,
    ← ihom.ev_naturality, ← tensorHom_comp_tensorHom]

/-- `parManipCSMC A A' B B'` sends static product pairs `(λ_ (𝟙_ C)).inv ≫ (curry' fA ⊗ₘ curry' fB)`
to `curry' (fA ⊗ₘ fB)`. -/
@[simp]
theorem curry'_tensorHom_comp_parManipCSMC {A A' B B' : C}
    (fA : A ⟶ A') (fB : B ⟶ B') :
    (λ_ (𝟙_ C)).inv ≫ (curry' fA ⊗ₘ curry' fB) ≫ parManipCSMC A A' B B' =
      curry' (fA ⊗ₘ fB) := by
  apply uncurry'_injective
  rw [← Category.assoc, uncurry'_comp_parManipCSMC, bipartiteDynamic_product, uncurry'_curry',
    uncurry'_curry', uncurry'_curry']

private lemma parManipCSMC_braiding (A A' B B' : C) :
    (β_ (A ⟶[C] A') (B ⟶[C] B')).hom ≫ parManipCSMC B B' A A' =
      parManipCSMC A A' B B' ≫
        (MonoidalClosed.pre (β_ B A).hom).app (A' ⊗ B') ≫
        (ihom (B ⊗ A)).map (β_ A' B').hom := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_parManipCSMC, ← Category.assoc (parManipCSMC A A' B B'),
    uncurry_natural_right, uncurry_pre_app, uncurry_parManipCSMC]
  simp only [Functor.id_obj, Category.assoc]
  rw [braiding_naturality, tensorμ_braiding_swap_natural_assoc]

private lemma isIso_parManipCSMC_swap {A B : C} (hIso : IsIso (parManipCSMC A B B A)) :
    IsIso (parManipCSMC B A A B) := by
  have hEq : parManipCSMC B A A B =
      (β_ (A ⟶[C] B) (B ⟶[C] A)).inv ≫ parManipCSMC A B B A ≫
        (MonoidalClosed.pre (β_ B A).hom).app (B ⊗ A) ≫
        (ihom (B ⊗ A)).map (β_ B A).hom := by
    rw [← parManipCSMC_braiding A B B A, Iso.inv_hom_id_assoc]
  have hPre : IsIso ((MonoidalClosed.pre (β_ B A).hom).app (B ⊗ A)) := by
    refine ⟨(MonoidalClosed.pre (β_ B A).inv).app (B ⊗ A), ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
  rw [hEq]
  infer_instance

private lemma eval_bipartite_discard {A B : C}
    (π : 𝟙_ C ⟶ (A ⟶[C] 𝟙_ C)) (m2 : 𝟙_ C ⟶ (B ⟶[C] A))
    (ρ : 𝟙_ C ⟶ A) (κ : 𝟙_ C ⟶ B) :
    (λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ κ) ≫
      (sigDotBox ((λ_ (𝟙_ C)).inv ≫ (π ⊗ₘ m2)) ▷ B) ≫
      (α_ (𝟙_ C) (B ⟶[C] A) B).hom ≫
      (𝟙_ C ◁ ((β_ (B ⟶[C] A) B).hom ≫ (ihom.ev B).app A)) ≫
      (λ_ A).hom =
      (ρ ≫ uncurry' π) ≫ κ ≫ uncurry' m2 := by
  rw [sigDotBox_product]
  let eA := uncurry' π
  let evB : B ⊗ (B ⟶[C] A) ⟶ A := (ihom.ev B).app A
  change (λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ κ) ≫
      (((ρ_ A).inv ≫ (eA ⊗ₘ m2)) ▷ B) ≫ (α_ (𝟙_ C) (B ⟶[C] A) B).hom ≫
      (𝟙_ C ◁ ((β_ (B ⟶[C] A) B).hom ≫ evB)) ≫ (λ_ A).hom =
    (ρ ≫ eA) ≫ κ ≫ uncurry' m2
  have hUnitL : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := unitors_inv_equal
  rw [tensorHom_def eA m2, tensorHom_def ρ κ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc (ρ_ A).inv κ, whisker_exchange_assoc (eA ▷ 𝟙_ C) κ,
    ← Category.assoc ((ρ_ A).inv ▷ 𝟙_ C), ← comp_whiskerRight, ← rightUnitor_inv_naturality,
    comp_whiskerRight, Category.assoc, ← Category.assoc (ρ ▷ 𝟙_ C), ← comp_whiskerRight,
    hUnitL, ← rightUnitor_inv_naturality_assoc (ρ ≫ eA)]
  simp only [Category.assoc]
  congr 2
  rw [whisker_exchange_assoc (𝟙_ C ◁ m2) κ, associator_naturality_right_assoc,
    MonoidalCategory.whiskerLeft_comp (𝟙_ C) (β_ (B ⟶[C] A) B).hom evB, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) ((B ⟶[C] A) ◁ κ) (β_ (B ⟶[C] A) B).hom,
    braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) (m2 ▷ 𝟙_ C) (β_ (B ⟶[C] A) (𝟙_ C)).hom,
    braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) (𝟙_ C ◁ m2) (κ ▷ (B ⟶[C] A)),
    whisker_exchange κ m2, MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) (B ◁ m2) evB, ← uncurry_eq,
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) (κ ▷ 𝟙_ C) (uncurry m2),
    ← MonoidalCategory.whiskerLeft_comp_assoc (𝟙_ C) (β_ (𝟙_ C) (𝟙_ C)).hom
      ((κ ▷ 𝟙_ C) ≫ uncurry m2),
    leftUnitor_naturality]
  have hUnit : (ρ_ (𝟙_ C)).inv ≫ ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
      (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (κ ▷ 𝟙_ C) ≫ uncurry m2 =
      (ρ_ (𝟙_ C)).inv ≫ (κ ▷ 𝟙_ C) ≫ uncurry m2 := by
    rw [braiding_tensorUnit_left, ← unitors_inv_equal]
    monoidal
  rw [hUnit, ← rightUnitor_inv_naturality_assoc, ← uncurry'_eq_rightUnitor_inv_comp_uncurry]

/-- **Theorem 5 (repaired — subsingleton state space, Section 4.3 / Appendix G)**: in a
deterministic closed symmetric monoidal category with no correlations with single-state objects, if
`A` and `B` are causal, `parManipCSMC A B B A` is an isomorphism, and `B` admits a state
`Nonempty (𝟙_ C ⟶ B)`, then `A` has at most one state (`Subsingleton (𝟙_ C ⟶ A)`). -/
theorem subsingleton_state_of_isIso_parManip_swap
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A B : C} (hA : IsCausalObj A) (hB : IsCausalObj B)
    (hIso : IsIso (parManipCSMC A B B A)) (hStateB : Nonempty (𝟙_ C ⟶ B)) :
    Subsingleton (𝟙_ C ⟶ A) := by
  obtain ⟨uDet⟩ := (isDeterministic_iff C).mp hDet
  obtain ⟨uB⟩ := (isCausalObj_iff B).mp hB
  obtain ⟨κ⟩ := hStateB
  let mHat : 𝟙_ C ⟶ (A ⟶[C] B) ⊗ (B ⟶[C] A) :=
    curry' (β_ A B).hom ≫ inv (parManipCSMC A B B A)
  obtain ⟨π, m2, hSep⟩ := separate_left_singleState hNoCorr (singleState_ihom_unit hA)
    (mHat ≫ ((ihom A).map uB.default ▷ (B ⟶[C] A)))
  refine ⟨fun ρ₁ ρ₂ ↦ ?_⟩
  have hEqFixed : ∀ ρ : 𝟙_ C ⟶ A, ρ = κ ≫ uncurry' m2 := by
    intro ρ
    have hScalB : κ ≫ uB.default = 𝟙 (𝟙_ C) := (uDet.uniq _).trans (uDet.uniq _).symm
    have hStep1 : ρ =
        (λ_ (𝟙_ C)).inv ≫ (ρ ⊗ₘ κ) ≫ (β_ A B).hom ≫ (uB.default ▷ A) ≫ (λ_ A).hom := by
      rw [braiding_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hScalB, id_tensorHom, leftUnitor_naturality,
        braiding_tensorUnit_left_assoc, Iso.inv_hom_id_assoc, ← unitors_inv_equal,
        Iso.inv_hom_id_assoc]
    have hSwap : (β_ A B).hom = bipartiteDynamic mHat := by
      rw [← uncurry'_comp_parManipCSMC mHat]
      simp [mHat]
    have hSig : sigDotBox mHat ≫ (uB.default ▷ (B ⟶[C] A)) =
        sigDotBox ((λ_ (𝟙_ C)).inv ≫ (π ⊗ₘ m2)) := by
      rw [← sigDotBox_comp_ihom_map, hSep]
    let evB : B ⊗ (B ⟶[C] A) ⟶ A := (ihom.ev B).app A
    have hDyn : bipartiteDynamic mHat =
        (sigDotBox mHat ▷ B) ≫ (α_ B (B ⟶[C] A) B).hom ≫
          (B ◁ ((β_ (B ⟶[C] A) B).hom ≫ evB)) :=
      bipartiteDynamic_def mHat
    rw [hStep1, hSwap, hDyn]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      hSig]
    dsimp only [evB]
    rw [eval_bipartite_discard π m2 ρ κ]
    have hScalA : ρ ≫ uncurry' π = 𝟙 (𝟙_ C) := (uDet.uniq _).trans (uDet.uniq _).symm
    rw [hScalA, Category.id_comp]
  exact (hEqFixed ρ₁).trans (hEqFixed ρ₂).symm

/-- **Theorem 5 (repaired — unique states, Section 4.3 / Appendix G)**: in a deterministic closed
symmetric monoidal category with no correlations with single-state objects, if `A` and `B` are
causal, `parManipCSMC A B B A` is an isomorphism, and both `A` and `B` admit states, then both `A`
and `B` are single-state objects. -/
theorem unique_state_of_isIso_parManip_swap
    (hDet : IsDeterministic C) (hNoCorr : HasNoCorrelationsWithSingleState C)
    {A B : C} (hA : IsCausalObj A) (hB : IsCausalObj B)
    (hIso : IsIso (parManipCSMC A B B A))
    (hStateA : Nonempty (𝟙_ C ⟶ A)) (hStateB : Nonempty (𝟙_ C ⟶ B)) :
    Nonempty (Unique (𝟙_ C ⟶ A)) ∧ Nonempty (Unique (𝟙_ C ⟶ B)) := by
  have hSubA : Subsingleton (𝟙_ C ⟶ A) :=
    subsingleton_state_of_isIso_parManip_swap hDet hNoCorr hA hB hIso hStateB
  have hSubB : Subsingleton (𝟙_ C ⟶ B) :=
    subsingleton_state_of_isIso_parManip_swap hDet hNoCorr hB hA
      (isIso_parManipCSMC_swap hIso) hStateA
  obtain ⟨sA⟩ := hStateA
  obtain ⟨sB⟩ := hStateB
  exact ⟨⟨@uniqueOfSubsingleton _ hSubA sA⟩, ⟨@uniqueOfSubsingleton _ hSubB sB⟩⟩

end Section43AndAppendixG

section Counterexample

private lemma subsingletonTypeCat_hasNoCorrelationsWithSingleState :
    HasNoCorrelationsWithSingleState SubsingletonTypeCat := by
  rw [hasNoCorrelationsWithSingleState_iff]
  intro X Y hY ρ
  obtain ⟨uY⟩ := hY
  refine ⟨ObjectProperty.homMk (↾fun (z : (𝟙_ SubsingletonTypeCat).obj) ↦ (ρ.hom z).1),
    uY.default, ?_⟩
  ext z
  exact Subsingleton.elim _ _

private lemma subsingletonTypeCat_isIso_of_nonempty {X Y : SubsingletonTypeCat}
    (x₀ : X.obj) (f : X ⟶ Y) : IsIso f := by
  refine ⟨ObjectProperty.homMk (↾fun (_ : Y.obj) ↦ x₀), ?_, ?_⟩
  · ext x
    exact Subsingleton.elim _ _
  · ext y
    exact Subsingleton.elim _ _

/-- **Erratum 3 counterexample**: in `SubsingletonTypeCat` (which is deterministic, causal, and has
no correlations with single-state objects), taking `A = B = SubsingletonTypeCat.of PEmpty` makes
`parManipCSMC A B B A` an isomorphism while `𝟙_ SubsingletonTypeCat ⟶ A` is empty. -/
theorem swapTriviality_counterexample :
    IsDeterministic SubsingletonTypeCat ∧
      HasNoCorrelationsWithSingleState SubsingletonTypeCat ∧
      IsCausalObj (SubsingletonTypeCat.of PEmpty) ∧
      IsCausalObj (SubsingletonTypeCat.of PEmpty) ∧
      IsIso (parManipCSMC (SubsingletonTypeCat.of PEmpty) (SubsingletonTypeCat.of PEmpty)
        (SubsingletonTypeCat.of PEmpty) (SubsingletonTypeCat.of PEmpty)) ∧
      IsEmpty (𝟙_ SubsingletonTypeCat ⟶ SubsingletonTypeCat.of PEmpty) ∧
      ¬ Nonempty (Unique (𝟙_ SubsingletonTypeCat ⟶ SubsingletonTypeCat.of PEmpty)) := by
  let A := SubsingletonTypeCat.of PEmpty
  have hDet : IsDeterministic SubsingletonTypeCat :=
    IsDeterministic.of_isCausalCategory subsingletonTypeCat_isCausalCategory
  have hNoCorr : HasNoCorrelationsWithSingleState SubsingletonTypeCat :=
    subsingletonTypeCat_hasNoCorrelationsWithSingleState
  have hCausal : IsCausalObj A :=
    (isCausalCategory_iff _).mp subsingletonTypeCat_isCausalCategory A
  have hIso : IsIso (parManipCSMC A A A A) := by
    let sDom : 𝟙_ SubsingletonTypeCat ⟶ (A ⟶[SubsingletonTypeCat] A) ⊗
        (A ⟶[SubsingletonTypeCat] A) :=
      (λ_ (𝟙_ SubsingletonTypeCat)).inv ≫ (curry' (𝟙 A) ⊗ₘ curry' (𝟙 A))
    exact subsingletonTypeCat_isIso_of_nonempty (sDom.hom PUnit.unit) (parManipCSMC A A A A)
  have hEmpty : IsEmpty (𝟙_ SubsingletonTypeCat ⟶ A) :=
    ⟨fun f ↦ (cast (SubsingletonTypeCat.of_obj PEmpty) (f.hom PUnit.unit)).elim⟩
  refine ⟨hDet, hNoCorr, hCausal, hCausal, hIso, hEmpty, ?_⟩
  rintro ⟨u⟩
  exact hEmpty.elim u.default

end Counterexample

end Papers.arxiv_2107_14581
