module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt Wilson and Giulio Chiribella, "Causality in Higher Order Process Theories",
arXiv:2107.14581 (v2), https://arxiv.org/abs/2107.14581 (DOI: 10.4204/EPTCS.343.12; EPTCS 343,
2021, pp. 265-300). Original paper copyright (c) 2021 Matt Wilson and Giulio Chiribella,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory
public import Papers.arxiv_2107_14581.Causality
public import Papers.arxiv_2107_14581.HOPT

/-!
# Tight Higher-Order Process Theories and the String Diagram Toolbox

Lean 4 formalization (under standard Lean axioms) of Section 2.3 ("Tight higher order process
theories"), Section 3 ("String diagram toolbox"), Appendix C ("The existence of canonical
processes of HOPTs"), Appendix E ("Proof that `φ` is an isomorphism"), and the core Section 5
predicates (`IsDoubleDualEquiv`, `HasAdjointDynamics`, `PreservesDoubleDualEquiv`) of Matt Wilson
and Giulio Chiribella, *Causality in Higher Order Process Theories* (`arXiv:2107.14581v2`).

## Main declarations

- `Papers.arxiv_2107_14581.GeneratedByHOPT`, `Papers.arxiv_2107_14581.IsTightCSMC`,
  `Papers.arxiv_2107_14581.IsEssentiallyTightCSMC`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.IsTight`: inductive `⊗`/`⇒` object generation
  and tight higher-order process theories (Section 2.3).
- `Papers.arxiv_2107_14581.HigherOrderProcessTheory.dynamicComb`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.combSupermap`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.combSupermap_eq_rightAssoc`,
  `Papers.arxiv_2107_14581.HigherOrderProcessTheory.combSupermap_eq_curry_dynamicComb`: dynamic
  1-slot combs and their static supermap decompositions (Section 3).
- `Papers.arxiv_2107_14581.CircuitSkeleton`, `Papers.arxiv_2107_14581.GeneralCircuitSkeleton`,
  `Papers.arxiv_2107_14581.dagSkeleton5`: monoidal morphism property of circuit skeletons and the
  5-node DAG skeleton example (Section 3).
- `Papers.arxiv_2107_14581.csmcEps`, `Papers.arxiv_2107_14581.existsUnique_doubleDualMap`,
  `Papers.arxiv_2107_14581.liftingMap`, `Papers.arxiv_2107_14581.existsUnique_liftingMap`,
  `Papers.arxiv_2107_14581.staticCurry`, `Papers.arxiv_2107_14581.existsUnique_staticCurry`,
  `Papers.arxiv_2107_14581.staticCurryIso`, `Papers.arxiv_2107_14581.staticCurrySwap`:
  canonical processes `d_A`, `T_{AB}`, `φ_{C,A,B}` and their uniqueness/isomorphism theorems
  (Section 3 and Appendices C, E).
- `Papers.arxiv_2107_14581.IsDoubleDualEquiv`, `Papers.arxiv_2107_14581.HasAdjointDynamics`,
  `Papers.arxiv_2107_14581.PreservesDoubleDualEquiv`: canonical double-dual equivalence, adjoint
  dynamics, and preservation of double-dual equivalence (Section 5).

## Source correspondence

- Section 2.3: `GeneratedByHOPT`, `IsTightCSMC`, `IsEssentiallyTightCSMC`,
  `HigherOrderProcessTheory.IsTight`.
- Section 3: `dynamicComb` (`figs/evalcomb_a_bold.tikz`), `combSupermap` and
  `combSupermap_eq_rightAssoc` (`figs/sigmafunctor.tikz`), `CircuitSkeleton` and `dagSkeleton5`
  (`figs/causalskeleton_a.tikz`), `doubleDualMap_csmcEps` (`figs/staraut_a.tikz`), `liftingMap`
  (`figs/adjoint_a.tikz`), `staticCurry` (`figs/phidefined_a.tikz`).
- Appendix C: `existsUnique_doubleDualMap`, `existsUnique_liftingMap` (`figs/adjoint_exist_a.tikz`,
  `figs/adjont_exist_b.tikz`, `figs/adjoint_exist_c.tikz`), `existsUnique_staticCurry`.
- Appendix E: `HigherOrderProcessTheory.curryDelta` (`figs/curry_delta_a.tikz`),
  `HigherOrderProcessTheory.staticCurry_comp_curryDelta` (`figs/phi_iso_1_a.tikz`),
  `HigherOrderProcessTheory.curryDelta_comp_staticCurry` (`figs/phi_iso_2_a.tikz`),
  `isIso_staticCurry`, `staticCurrySwap`.

## Formalization Notes

None. (Both the `(C ⊗ A) ⟶[C] B` codomain of Section 3 / `figs/phidefined_a.tikz` and the braided
`(A ⊗ C) ⟶[C] B` codomain of Appendix E are formalized and proved to be isomorphisms.)
-/

public section

namespace Papers.arxiv_2107_14581

open CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory SymmetricCategory

universe v u

/-! ### Section 2.3: Tight Higher-Order Process Theories -/

section TightHOPT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Inductive closure of a first-order object property `P : ObjectProperty C` under the binary
operations `⊗` and `⟶[C]` (`o(C₁) | ⊗_C | ⇒_C` in Section 2.3). -/
inductive GeneratedByHOPT (P : ObjectProperty C) : ObjectProperty C
  | base {A : C} : P A → GeneratedByHOPT P A
  | tensor {A B : C} : GeneratedByHOPT P A → GeneratedByHOPT P B → GeneratedByHOPT P (A ⊗ B)
  | ihom {A B : C} : GeneratedByHOPT P A → GeneratedByHOPT P B → GeneratedByHOPT P (A ⟶[C] B)

/-- `GeneratedByHOPT P` is a monoidal object property whenever `P` is monoidal. -/
instance generatedByHOPT_isMonoidal (P : ObjectProperty C) [P.IsMonoidal] :
    (GeneratedByHOPT P).IsMonoidal where
  prop_unit := GeneratedByHOPT.base P.prop_unit
  prop_tensor _ _ hA hB := GeneratedByHOPT.tensor hA hB

/-- `GeneratedByHOPT P` is closed under internal homs. -/
instance generatedByHOPT_isMonoidalClosed (P : ObjectProperty C) :
    (GeneratedByHOPT P).IsMonoidalClosed where
  prop_ihom _ _ hA hB := GeneratedByHOPT.ihom hA hB

end TightHOPT

section TightPredicates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoidal closed category `C` equipped with `P : ObjectProperty C` is *tight* if `P`
defines a full monoidal subcategory and every object of `C` belongs to `GeneratedByHOPT P`. -/
def IsTightCSMC [MonoidalClosed C] (P : ObjectProperty C) : Prop :=
  P.IsMonoidal ∧ ∀ X : C, GeneratedByHOPT P X

/-- Definition of `IsTightCSMC`. -/
theorem isTightCSMC_def [MonoidalClosed C] (P : ObjectProperty C) :
    IsTightCSMC P = (P.IsMonoidal ∧ ∀ X : C, GeneratedByHOPT P X) := by rfl

@[simp]
theorem isTightCSMC_iff [MonoidalClosed C] (P : ObjectProperty C) :
    IsTightCSMC P ↔ P.IsMonoidal ∧ ∀ X : C, GeneratedByHOPT P X := by rfl

/-- Essential-closure variant of `IsTightCSMC`: `P` is a monoidal object property and every object
of `C` is isomorphic to an object in `GeneratedByHOPT P`. -/
def IsEssentiallyTightCSMC [MonoidalClosed C] (P : ObjectProperty C) : Prop :=
  P.IsMonoidal ∧ ∀ X : C, ∃ Y : C, GeneratedByHOPT P Y ∧ Nonempty (X ≅ Y)

/-- Definition of `IsEssentiallyTightCSMC`. -/
theorem isEssentiallyTightCSMC_def [MonoidalClosed C] (P : ObjectProperty C) :
    IsEssentiallyTightCSMC P =
      (P.IsMonoidal ∧ ∀ X : C, ∃ Y : C, GeneratedByHOPT P Y ∧ Nonempty (X ≅ Y)) := by rfl

@[simp]
theorem isEssentiallyTightCSMC_iff [MonoidalClosed C] (P : ObjectProperty C) :
    IsEssentiallyTightCSMC P ↔
      P.IsMonoidal ∧ ∀ X : C, ∃ Y : C, GeneratedByHOPT P Y ∧ Nonempty (X ≅ Y) := by rfl

/-- Every strictly tight CSMC is essentially tight. -/
theorem IsTightCSMC.isEssentiallyTightCSMC [MonoidalClosed C] {P : ObjectProperty C}
    (h : IsTightCSMC P) : IsEssentiallyTightCSMC P := by
  obtain ⟨hMon, hGen⟩ := (isTightCSMC_iff P).mp h
  exact (isEssentiallyTightCSMC_iff P).mpr ⟨hMon, fun X ↦ ⟨X, hGen X, ⟨Iso.refl X⟩⟩⟩

/-- Tightness of a `HigherOrderProcessTheory` with respect to a first-order object property `P`. -/
def HigherOrderProcessTheory.IsTight [SymmetricCategory C] (H : HigherOrderProcessTheory C)
    (P : ObjectProperty C) : Prop :=
  @IsTightCSMC C _ _ H.toMonoidalClosed P

/-- Definition of `HigherOrderProcessTheory.IsTight`. -/
theorem HigherOrderProcessTheory.isTight_def [SymmetricCategory C] (H : HigherOrderProcessTheory C)
    (P : ObjectProperty C) :
    H.IsTight P = @IsTightCSMC C _ _ H.toMonoidalClosed P := by rfl

@[simp]
theorem HigherOrderProcessTheory.isTight_iff [SymmetricCategory C] (H : HigherOrderProcessTheory C)
    (P : ObjectProperty C) :
    H.IsTight P ↔ @IsTightCSMC C _ _ H.toMonoidalClosed P := by rfl

/-- Section 4.1 remark for tight HOPTs: if `(C, P)` is (essentially) tight and every object in `P`
is causal, then `C` is deterministic. -/
theorem isDeterministic_of_isEssentiallyTightCSMC_causal [MonoidalClosed C]
    {P : ObjectProperty C} (hTight : IsEssentiallyTightCSMC P)
    (hCausal : ∀ A : C, P A → IsCausalObj A) : IsDeterministic C := by
  obtain ⟨hMon, _⟩ := (isEssentiallyTightCSMC_iff P).mp hTight
  exact @isDeterministic_of_monoidalSubcategory_causal C _ _ P hMon hCausal

end TightPredicates

/-! ### Section 3: Combs and Static Comb Supermaps -/

namespace HigherOrderProcessTheory

section Combs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Dynamic 1-slot comb (`figs/evalcomb_a_bold.tikz`) built from pre-processing `f : X ⟶ A ⊗ M`,
an open insertion slot for `A ⟶ A'` with side memory wire `M`, and post-processing
`g : A' ⊗ M ⟶ Y`. -/
def dynamicComb (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) : (H.ihomObj A A' ⊗ X) ⟶ Y :=
  (H.ihomObj A A' ◁ f) ≫ (α_ (H.ihomObj A A') A M).inv ≫ (H.eps A A' ▷ M) ≫ g

/-- Definition of `H.dynamicComb`. -/
theorem dynamicComb_def (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    H.dynamicComb f g =
      (H.ihomObj A A' ◁ f) ≫ (α_ (H.ihomObj A A') A M).inv ≫ (H.eps A A' ▷ M) ≫ g := by rfl

/-- Inserting a static state `H.staticState h` into `H.dynamicComb f g` recovers the sequential
circuit `f ≫ (h ▷ M) ≫ g` (`figs/evalcomb_a_bold.tikz`). -/
@[reassoc]
theorem dynamicComb_staticState (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) (h : A ⟶ A') :
    (λ_ X).inv ≫ (H.staticState h ▷ X) ≫ H.dynamicComb f g = f ≫ (h ▷ M) ≫ g := by
  rw [dynamicComb_def, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, H.staticState_spec,
    comp_whiskerRight_assoc]
  have hcoh : ((λ_ (A ⊗ M)).inv ≫ (α_ (𝟙_ C) A M).inv) ≫ ((λ_ A).hom ▷ M) = 𝟙 (A ⊗ M) := by
    monoidal_coherence
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (fun k ↦ f ≫ k ≫ (h ▷ M) ≫ g) hcoh

/-- Parallel-with-identity static supermap placing `H.staticState (𝟙 M)` alongside `H.ihomObj A A'`
via `H.parManip A A' M M` (bottom subdiagram of `figs/sigmafunctor.tikz`). -/
def whiskerComb (H : HigherOrderProcessTheory C) (A A' M : C) :
    H.ihomObj A A' ⟶ H.ihomObj (A ⊗ M) (A' ⊗ M) :=
  (ρ_ (H.ihomObj A A')).inv ≫ (H.ihomObj A A' ◁ H.staticState (𝟙 M)) ≫ H.parManip A A' M M

/-- Definition of `H.whiskerComb`. -/
theorem whiskerComb_def (H : HigherOrderProcessTheory C) (A A' M : C) :
    H.whiskerComb A A' M =
      (ρ_ (H.ihomObj A A')).inv ≫ (H.ihomObj A A' ◁ H.staticState (𝟙 M)) ≫
        H.parManip A A' M M := by rfl

@[reassoc]
private lemma whiskerComb_spec (H : HigherOrderProcessTheory C) (A A' M : C) :
    (H.whiskerComb A A' M ▷ (A ⊗ M)) ≫ H.eps (A ⊗ M) (A' ⊗ M) =
      (α_ (H.ihomObj A A') A M).inv ≫ (H.eps A A' ▷ M) := by
  rw [whiskerComb_def, comp_whiskerRight_assoc, comp_whiskerRight_assoc, H.parManip_spec,
    ← id_tensorHom (H.ihomObj A A') (H.staticState (𝟙 M)), tensorμ_natural_left_assoc]
  slice_lhs 3 4 =>
    rw [tensorHom_comp_tensorHom, id_whiskerRight, Category.id_comp, H.staticState_spec,
      Category.comp_id]
  simp only [tensorμ, tensorHom_def, Category.assoc]
  rw [braiding_tensorUnit_left]
  simp only [← whisker_exchange]
  have hcoh :
      (ρ_ (H.ihomObj A A')).inv ▷ (A ⊗ M) ≫
        (α_ (H.ihomObj A A') (𝟙_ C) (A ⊗ M)).hom ≫
        (H.ihomObj A A' ◁ (α_ (𝟙_ C) A M).inv) ≫
        (H.ihomObj A A' ◁ (((λ_ A).hom ≫ (ρ_ A).inv) ▷ M)) ≫
        (H.ihomObj A A' ◁ (α_ A (𝟙_ C) M).hom) ≫
        (α_ (H.ihomObj A A') A (𝟙_ C ⊗ M)).inv ≫
        ((H.ihomObj A A' ⊗ A) ◁ (λ_ M).hom) =
      (α_ (H.ihomObj A A') A M).inv := by
    monoidal
  simpa only [Category.assoc] using congrArg (· ≫ H.eps A A' ▷ M) hcoh

/-- Static supermap `s_{f,g}` (`figs/sigmafunctor.tikz`, middle diagram) decomposing a 1-slot comb
into `H.parManip`, `H.staticState (𝟙 M)`, `H.staticState f`, `H.staticState g`, and left-associated
sequential composition supermaps `H.compManip`. -/
def combSupermap (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) : H.ihomObj A A' ⟶ H.ihomObj X Y :=
  (λ_ (H.ihomObj A A')).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A A')).inv ≫
    ((H.staticState g ⊗ₘ H.whiskerComb A A' M) ⊗ₘ H.staticState f) ≫
    (H.compManip (A ⊗ M) (A' ⊗ M) Y ▷ H.ihomObj X (A ⊗ M)) ≫
    H.compManip X (A ⊗ M) Y

/-- Definition of `H.combSupermap`. -/
theorem combSupermap_def (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    H.combSupermap f g =
      (λ_ (H.ihomObj A A')).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A A')).inv ≫
        ((H.staticState g ⊗ₘ H.whiskerComb A A' M) ⊗ₘ H.staticState f) ≫
        (H.compManip (A ⊗ M) (A' ⊗ M) Y ▷ H.ihomObj X (A ⊗ M)) ≫
        H.compManip X (A ⊗ M) Y := by
  rfl

/-- Right-associated sequential-composition identity for `H.combSupermap`
(`figs/sigmafunctor.tikz`, right diagram). -/
theorem combSupermap_eq_rightAssoc (H : HigherOrderProcessTheory C) {X A M A' Y : C}
    (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    H.combSupermap f g =
      (λ_ (H.ihomObj A A')).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A A')).inv ≫
        ((H.staticState g ⊗ₘ H.whiskerComb A A' M) ⊗ₘ H.staticState f) ≫
        (α_ (H.ihomObj (A' ⊗ M) Y) (H.ihomObj (A ⊗ M) (A' ⊗ M)) (H.ihomObj X (A ⊗ M))).hom ≫
        (H.ihomObj (A' ⊗ M) Y ◁ H.compManip X (A ⊗ M) (A' ⊗ M)) ≫
        H.compManip X (A' ⊗ M) Y := by
  rw [combSupermap_def, H.compManip_assoc]

/-- `H.combSupermap f g` factors as `H.whiskerComb A A' M ≫ H.homMap f g`. -/
theorem combSupermap_eq_whiskerComb_comp_homMap (H : HigherOrderProcessTheory C)
    {X A M A' Y : C} (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    H.combSupermap f g = H.whiskerComb A A' M ≫ H.homMap f g := by
  rw [combSupermap_def, homMap_def]
  have h1 :
      (λ_ (H.ihomObj A A')).inv ≫ (ρ_ (𝟙_ C ⊗ H.ihomObj A A')).inv ≫
        (((𝟙_ C ◁ H.whiskerComb A A' M) ≫
          (H.staticState g ▷ H.ihomObj (A ⊗ M) (A' ⊗ M))) ⊗ₘ H.staticState f) =
      H.whiskerComb A A' M ≫
        (λ_ (H.ihomObj (A ⊗ M) (A' ⊗ M))).inv ≫
        (ρ_ (𝟙_ C ⊗ H.ihomObj (A ⊗ M) (A' ⊗ M))).inv ≫
        ((H.staticState g ▷ H.ihomObj (A ⊗ M) (A' ⊗ M)) ⊗ₘ H.staticState f) := by
    rw [tensorHom_def ((𝟙_ C ◁ H.whiskerComb A A' M) ≫
        (H.staticState g ▷ H.ihomObj (A ⊗ M) (A' ⊗ M))) (H.staticState f),
      comp_whiskerRight_assoc, ← rightUnitor_inv_naturality_assoc,
      ← leftUnitor_inv_naturality_assoc]
    simp only [tensorHom_def]
  rw [tensorHom_def' (H.staticState g) (H.whiskerComb A A' M)]
  simpa only [Category.assoc] using congrArg
    (· ≫ (H.compManip (A ⊗ M) (A' ⊗ M) Y ▷ H.ihomObj X (A ⊗ M)) ≫ H.compManip X (A ⊗ M) Y) h1

/-- Inserting `H.combSupermap f g` recovers `H.dynamicComb f g`. -/
@[reassoc]
theorem whiskerRight_combSupermap_comp_eps (H : HigherOrderProcessTheory C)
    {X A M A' Y : C} (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    (H.combSupermap f g ▷ X) ≫ H.eps X Y = H.dynamicComb f g := by
  rw [combSupermap_eq_whiskerComb_comp_homMap, comp_whiskerRight_assoc,
    whiskerRight_homMap_comp_eps, ← whisker_exchange_assoc, whiskerComb_spec_assoc, dynamicComb_def]

/-- The static comb supermap `H.combSupermap f g` is the currying of `H.dynamicComb f g`. -/
theorem combSupermap_eq_curry_dynamicComb (H : HigherOrderProcessTheory C)
    {X A M A' Y : C} (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) :
    H.combSupermap f g = H.curry (H.dynamicComb f g) :=
  H.curry_unique (H.dynamicComb f g) (H.combSupermap f g) (H.whiskerRight_combSupermap_comp_eps f g)

/-- Applying `H.combSupermap f g` to a static state `H.staticState h` produces the static state of
`f ≫ (h ▷ M) ≫ g`. -/
theorem staticState_comp_combSupermap (H : HigherOrderProcessTheory C)
    {X A M A' Y : C} (f : X ⟶ A ⊗ M) (g : A' ⊗ M ⟶ Y) (h : A ⟶ A') :
    H.staticState h ≫ H.combSupermap f g = H.staticState (f ≫ (h ▷ M) ≫ g) := by
  apply H.eps_completelyInjective
  rw [comp_whiskerRight_assoc, whiskerRight_combSupermap_comp_eps, H.staticState_spec]
  rw [← H.dynamicComb_staticState f g h, Iso.hom_inv_id_assoc]

end Combs

end HigherOrderProcessTheory

/-! ### Section 3: Acyclic Causal Structures and Circuit Skeletons -/

section CircuitSkeletons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Canonical insertion morphism `(A ⟶[C] B) ⊗ A ⟶ B` in a closed symmetric monoidal category,
agreeing with `HigherOrderProcessTheory.ofMonoidalClosed.eps A B`. -/
def csmcEps (A B : C) : ((A ⟶[C] B) ⊗ A) ⟶ B :=
  (β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B

/-- Definition of `csmcEps`. -/
theorem csmcEps_def (A B : C) :
    csmcEps A B = (β_ (A ⟶[C] B) A).hom ≫ (ihom.ev A).app B := by
  rfl

/-- Complete injectivity of `csmcEps A B`. -/
theorem csmcEps_completelyInjective {C' A B : C} (g h : C' ⟶ (A ⟶[C] B))
    (hgh : (g ▷ A) ≫ csmcEps A B = (h ▷ A) ≫ csmcEps A B) : g = h :=
  (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).eps_completelyInjective g h hgh

/-- Currying with respect to right-input insertion `csmcEps A B`, matching the process-theoretic
convention `(csmcCurry f ▷ A) ≫ csmcEps A B = f`. -/
def csmcCurry {C' A B : C} (f : (C' ⊗ A) ⟶ B) : C' ⟶ (A ⟶[C] B) :=
  MonoidalClosed.curry ((β_ A C').hom ≫ f)

/-- Definition of `csmcCurry`. -/
theorem csmcCurry_def {C' A B : C} (f : (C' ⊗ A) ⟶ B) :
    csmcCurry f = MonoidalClosed.curry ((β_ A C').hom ≫ f) := by
  rfl

@[reassoc (attr := simp)]
theorem whiskerRight_csmcCurry_comp_csmcEps {C' A B : C} (f : (C' ⊗ A) ⟶ B) :
    (csmcCurry f ▷ A) ≫ csmcEps A B = f := by
  rw [csmcCurry_def, csmcEps_def, braiding_naturality_left_assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc, symmetry, Category.id_comp]

theorem csmcCurry_unique {C' A B : C} (f : (C' ⊗ A) ⟶ B) (g : C' ⟶ (A ⟶[C] B))
    (hg : (g ▷ A) ≫ csmcEps A B = f) : g = csmcCurry f :=
  csmcEps_completelyInjective g (csmcCurry f)
    (hg.trans (whiskerRight_csmcCurry_comp_csmcEps f).symm)

/-- Morphism property of *circuit skeletons* over a first-order object property `P` (Section 3,
Definition 6): symmetric monoidal circuits built solely from insertion morphisms `csmcEps A B` with
`P A` and `P B` together with SMC structural coherence wires. -/
inductive CircuitSkeleton (P : ObjectProperty C) : MorphismProperty C
  | eps {A B : C} : P A → P B → CircuitSkeleton P (csmcEps A B)
  | id (X : C) : CircuitSkeleton P (𝟙 X)
  | comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
      CircuitSkeleton P f → CircuitSkeleton P g → CircuitSkeleton P (f ≫ g)
  | whiskerLeft (X : C) {Y₁ Y₂ : C} {g : Y₁ ⟶ Y₂} :
      CircuitSkeleton P g → CircuitSkeleton P (X ◁ g)
  | whiskerRight {X₁ X₂ : C} {f : X₁ ⟶ X₂} (Y : C) :
      CircuitSkeleton P f → CircuitSkeleton P (f ▷ Y)
  | associator_hom (X Y Z : C) : CircuitSkeleton P (α_ X Y Z).hom
  | associator_inv (X Y Z : C) : CircuitSkeleton P (α_ X Y Z).inv
  | leftUnitor_hom (X : C) : CircuitSkeleton P (λ_ X).hom
  | leftUnitor_inv (X : C) : CircuitSkeleton P (λ_ X).inv
  | rightUnitor_hom (X : C) : CircuitSkeleton P (ρ_ X).hom
  | rightUnitor_inv (X : C) : CircuitSkeleton P (ρ_ X).inv
  | braiding_hom (X Y : C) : CircuitSkeleton P (β_ X Y).hom
  | braiding_inv (X Y : C) : CircuitSkeleton P (β_ X Y).inv

instance circuitSkeleton_containsIdentities (P : ObjectProperty C) :
    (CircuitSkeleton P).ContainsIdentities where
  id_mem := CircuitSkeleton.id

instance circuitSkeleton_isStableUnderComposition (P : ObjectProperty C) :
    (CircuitSkeleton P).IsStableUnderComposition where
  comp_mem _ _ hf hg := CircuitSkeleton.comp hf hg

instance circuitSkeleton_isMultiplicative (P : ObjectProperty C) :
    (CircuitSkeleton P).IsMultiplicative where

instance circuitSkeleton_isMonoidal (P : ObjectProperty C) :
    (CircuitSkeleton P).IsMonoidal where
  whiskerLeft X _ _ _ hg := CircuitSkeleton.whiskerLeft X hg
  whiskerRight _ hg Y := CircuitSkeleton.whiskerRight Y hg

instance circuitSkeleton_isStableUnderAssociator (P : ObjectProperty C) :
    (CircuitSkeleton P).IsStableUnderAssociator where
  associator_hom_mem := CircuitSkeleton.associator_hom
  associator_inv_mem := CircuitSkeleton.associator_inv

instance circuitSkeleton_isStableUnderUnitor (P : ObjectProperty C) :
    (CircuitSkeleton P).IsStableUnderUnitor where
  leftUnitor_hom_mem := CircuitSkeleton.leftUnitor_hom
  leftUnitor_inv_mem := CircuitSkeleton.leftUnitor_inv
  rightUnitor_hom_mem := CircuitSkeleton.rightUnitor_hom
  rightUnitor_inv_mem := CircuitSkeleton.rightUnitor_inv

instance circuitSkeleton_isMonoidalStable (P : ObjectProperty C) :
    (CircuitSkeleton P).IsMonoidalStable where

/-- `CircuitSkeleton P` is a braided-stable monoidal morphism property, so
`WideSubcategory (CircuitSkeleton P)` inherits a canonical `SymmetricCategory` structure. -/
instance circuitSkeleton_isStableUnderBraiding (P : ObjectProperty C) :
    (CircuitSkeleton P).IsStableUnderBraiding where
  braiding_hom_mem := CircuitSkeleton.braiding_hom
  braiding_inv_mem := CircuitSkeleton.braiding_inv

variable (C) in
/-- General (non-tight) circuit skeletons allowing insertions on arbitrary objects of `C`
(Section 3 remark). -/
abbrev GeneralCircuitSkeleton : MorphismProperty C :=
  CircuitSkeleton (⊤ : ObjectProperty C)

/-- Monotonicity of `CircuitSkeleton` in the generating object property `P`. -/
theorem CircuitSkeleton.mono {P Q : ObjectProperty C} (hPQ : ∀ A, P A → Q A)
    {X Y : C} {f : X ⟶ Y} (hf : CircuitSkeleton P f) : CircuitSkeleton Q f := by
  induction hf with
  | eps hA hB => exact CircuitSkeleton.eps (hPQ _ hA) (hPQ _ hB)
  | id X => exact CircuitSkeleton.id X
  | comp _ _ ihf ihg => exact CircuitSkeleton.comp ihf ihg
  | whiskerLeft X _ ih => exact CircuitSkeleton.whiskerLeft X ih
  | whiskerRight Y _ ih => exact CircuitSkeleton.whiskerRight Y ih
  | associator_hom X Y Z => exact CircuitSkeleton.associator_hom X Y Z
  | associator_inv X Y Z => exact CircuitSkeleton.associator_inv X Y Z
  | leftUnitor_hom X => exact CircuitSkeleton.leftUnitor_hom X
  | leftUnitor_inv X => exact CircuitSkeleton.leftUnitor_inv X
  | rightUnitor_hom X => exact CircuitSkeleton.rightUnitor_hom X
  | rightUnitor_inv X => exact CircuitSkeleton.rightUnitor_inv X
  | braiding_hom X Y => exact CircuitSkeleton.braiding_hom X Y
  | braiding_inv X Y => exact CircuitSkeleton.braiding_inv X Y

/-- Five-slot acyclic causal circuit skeleton (`figs/causalskeleton_a.tikz`) routing a base input
`A₀` through slot 1 (`A₀ ⟶ B₁ ⊗ B₂`), parallel branches slot 2 (`B₁ ⟶ B₅`) and slots 3–4
(`B₂ ⟶ B₃ ⟶ B₄`), and merging into slot 5 (`B₅ ⊗ B₄ ⟶ B₆`). -/
def dagSkeleton5 (A₀ B₁ B₂ B₃ B₄ B₅ B₆ : C) :
    (((B₅ ⊗ B₄) ⟶[C] B₆) ⊗
      ((B₁ ⟶[C] B₅) ⊗
        ((B₃ ⟶[C] B₄) ⊗
          ((B₂ ⟶[C] B₃) ⊗ ((A₀ ⟶[C] (B₁ ⊗ B₂)) ⊗ A₀))))) ⟶ B₆ :=
  (((B₅ ⊗ B₄) ⟶[C] B₆) ◁
    ((B₁ ⟶[C] B₅) ◁
      ((B₃ ⟶[C] B₄) ◁ ((B₂ ⟶[C] B₃) ◁ csmcEps A₀ (B₁ ⊗ B₂))))) ≫
  (((B₅ ⊗ B₄) ⟶[C] B₆) ◁
    ((B₁ ⟶[C] B₅) ◁
      ((B₃ ⟶[C] B₄) ◁
        ((B₂ ⟶[C] B₃) ◁ (β_ B₁ B₂).hom ≫
          (α_ (B₂ ⟶[C] B₃) B₂ B₁).inv ≫ (csmcEps B₂ B₃ ▷ B₁))))) ≫
  (((B₅ ⊗ B₄) ⟶[C] B₆) ◁
    ((B₁ ⟶[C] B₅) ◁
      ((α_ (B₃ ⟶[C] B₄) B₃ B₁).inv ≫ (csmcEps B₃ B₄ ▷ B₁) ≫ (β_ B₄ B₁).hom))) ≫
  (((B₅ ⊗ B₄) ⟶[C] B₆) ◁
    ((α_ (B₁ ⟶[C] B₅) B₁ B₄).inv ≫ (csmcEps B₁ B₅ ▷ B₄))) ≫
  csmcEps (B₅ ⊗ B₄) B₆

/-- `dagSkeleton5` belongs to `CircuitSkeleton P` whenever `P` is monoidal and the wire objects
`A₀, B₁, B₂, B₃, B₄, B₅, B₆` belong to `P`. -/
theorem dagSkeleton5_mem_circuitSkeleton (P : ObjectProperty C) [P.IsMonoidal]
    {A₀ B₁ B₂ B₃ B₄ B₅ B₆ : C}
    (hA₀ : P A₀) (hB₁ : P B₁) (hB₂ : P B₂) (hB₃ : P B₃)
    (hB₄ : P B₄) (hB₅ : P B₅) (hB₆ : P B₆) :
    CircuitSkeleton P (dagSkeleton5 A₀ B₁ B₂ B₃ B₄ B₅ B₆) := by
  unfold dagSkeleton5
  refine CircuitSkeleton.comp ?_ (CircuitSkeleton.comp ?_
    (CircuitSkeleton.comp ?_ (CircuitSkeleton.comp ?_ ?_)))
  · exact CircuitSkeleton.whiskerLeft _ (CircuitSkeleton.whiskerLeft _
      (CircuitSkeleton.whiskerLeft _ (CircuitSkeleton.whiskerLeft _
        (CircuitSkeleton.eps hA₀ (P.prop_tensor hB₁ hB₂)))))
  · exact CircuitSkeleton.whiskerLeft _ (CircuitSkeleton.whiskerLeft _
      (CircuitSkeleton.whiskerLeft _
        (CircuitSkeleton.comp
          (CircuitSkeleton.whiskerLeft _ (CircuitSkeleton.braiding_hom B₁ B₂))
          (CircuitSkeleton.comp (CircuitSkeleton.associator_inv _ _ _)
            (CircuitSkeleton.whiskerRight B₁ (CircuitSkeleton.eps hB₂ hB₃))))))
  · exact CircuitSkeleton.whiskerLeft _ (CircuitSkeleton.whiskerLeft _
      (CircuitSkeleton.comp (CircuitSkeleton.associator_inv _ _ _)
        (CircuitSkeleton.comp
          (CircuitSkeleton.whiskerRight B₁ (CircuitSkeleton.eps hB₃ hB₄))
          (CircuitSkeleton.braiding_hom B₄ B₁))))
  · exact CircuitSkeleton.whiskerLeft _
      (CircuitSkeleton.comp (CircuitSkeleton.associator_inv _ _ _)
        (CircuitSkeleton.whiskerRight B₄ (CircuitSkeleton.eps hB₁ hB₅)))
  · exact CircuitSkeleton.eps (P.prop_tensor hB₅ hB₄) hB₆

end CircuitSkeletons

/-! ### Section 3 & Appendices C, E: Canonical Processes `d_A`, `T_{AB}`, and `φ_{C,A,B}` -/

section CanonicalProcesses

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- Defining insertion equation (`figs/staraut_a.tikz`) for the canonical dualising process
`TauCeti.doubleDualMap A : A ⟶ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)`. -/
@[reassoc]
theorem doubleDualMap_csmcEps (A : C) :
    (TauCeti.doubleDualMap A ▷ (A ⟶[C] 𝟙_ C)) ≫ csmcEps (A ⟶[C] 𝟙_ C) (𝟙_ C) =
      (β_ A (A ⟶[C] 𝟙_ C)).hom ≫ csmcEps A (𝟙_ C) := by
  rw [csmcEps_def, csmcEps_def, braiding_naturality_left_assoc,
    TauCeti.whiskerLeft_doubleDualMap_comp_ev]

/-- **Appendix C (Part 1)**: for every object `A`, `TauCeti.doubleDualMap A` is the unique
dualising process satisfying `figs/staraut_a.tikz`. -/
theorem existsUnique_doubleDualMap (A : C) :
    ∃! d : A ⟶ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C),
      (d ▷ (A ⟶[C] 𝟙_ C)) ≫ csmcEps (A ⟶[C] 𝟙_ C) (𝟙_ C) =
        (β_ A (A ⟶[C] 𝟙_ C)).hom ≫ csmcEps A (𝟙_ C) := by
  refine ⟨TauCeti.doubleDualMap A, doubleDualMap_csmcEps A, fun d hd ↦ ?_⟩
  exact csmcEps_completelyInjective d (TauCeti.doubleDualMap A)
    (hd.trans (doubleDualMap_csmcEps A).symm)

/-- Right-hand side of the defining diagram `figs/adjoint_a.tikz` for the lifting process
`T_{AB}`. -/
def liftingRhs (A B : C) : (((A ⟶[C] B) ⊗ (B ⟶[C] 𝟙_ C)) ⊗ A) ⟶ 𝟙_ C :=
  (α_ (A ⟶[C] B) (B ⟶[C] 𝟙_ C) A).hom ≫
    ((A ⟶[C] B) ◁ (β_ (B ⟶[C] 𝟙_ C) A).hom) ≫
    (α_ (A ⟶[C] B) A (B ⟶[C] 𝟙_ C)).inv ≫
    (csmcEps A B ▷ (B ⟶[C] 𝟙_ C)) ≫
    (β_ B (B ⟶[C] 𝟙_ C)).hom ≫ csmcEps B (𝟙_ C)

/-- Definition of `liftingRhs`. -/
theorem liftingRhs_def (A B : C) :
    liftingRhs A B =
      (α_ (A ⟶[C] B) (B ⟶[C] 𝟙_ C) A).hom ≫
        ((A ⟶[C] B) ◁ (β_ (B ⟶[C] 𝟙_ C) A).hom) ≫
        (α_ (A ⟶[C] B) A (B ⟶[C] 𝟙_ C)).inv ≫
        (csmcEps A B ▷ (B ⟶[C] 𝟙_ C)) ≫
        (β_ B (B ⟶[C] 𝟙_ C)).hom ≫ csmcEps B (𝟙_ C) := by rfl

/-- Intermediate singly-curried morphism `L` in Appendix C (`figs/adjoint_exist_a.tikz`). -/
def liftingAux (A B : C) : ((A ⟶[C] B) ⊗ (B ⟶[C] 𝟙_ C)) ⟶ (A ⟶[C] 𝟙_ C) :=
  csmcCurry (liftingRhs A B)

/-- Definition of `liftingAux`. -/
theorem liftingAux_def (A B : C) :
    liftingAux A B = csmcCurry (liftingRhs A B) := by rfl

/-- Canonical lifting process `T_{AB} : (A ⟶[C] B) ⟶ ((B ⟶[C] 𝟙_ C) ⟶[C] (A ⟶[C] 𝟙_ C))`
converting processes on states into processes on effects (Section 3, `figs/adjoint_a.tikz`, and
Appendix C, `figs/adjont_exist_b.tikz`). -/
def liftingMap (A B : C) : (A ⟶[C] B) ⟶ ((B ⟶[C] 𝟙_ C) ⟶[C] (A ⟶[C] 𝟙_ C)) :=
  csmcCurry (liftingAux A B)

/-- Definition of `liftingMap`. -/
theorem liftingMap_def (A B : C) :
    liftingMap A B = csmcCurry (liftingAux A B) := by rfl

/-- Single insertion of `liftingMap A B` yields `liftingAux A B`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_liftingMap_comp_csmcEps (A B : C) :
    (liftingMap A B ▷ (B ⟶[C] 𝟙_ C)) ≫ csmcEps (B ⟶[C] 𝟙_ C) (A ⟶[C] 𝟙_ C) = liftingAux A B :=
  whiskerRight_csmcCurry_comp_csmcEps (liftingAux A B)

/-- Defining double-insertion equation (`figs/adjoint_a.tikz`) for `liftingMap A B`. -/
@[reassoc]
theorem liftingMap_spec (A B : C) :
    ((liftingMap A B ▷ (B ⟶[C] 𝟙_ C)) ▷ A) ≫
        (csmcEps (B ⟶[C] 𝟙_ C) (A ⟶[C] 𝟙_ C) ▷ A) ≫ csmcEps A (𝟙_ C) =
      liftingRhs A B := by
  rw [← comp_whiskerRight_assoc, whiskerRight_liftingMap_comp_csmcEps, liftingAux,
    whiskerRight_csmcCurry_comp_csmcEps]

/-- **Appendix C (Part 2)**: for every pair `(A, B)`, `liftingMap A B` is the unique morphism
satisfying `figs/adjoint_a.tikz`. -/
theorem existsUnique_liftingMap (A B : C) :
    ∃! T : (A ⟶[C] B) ⟶ ((B ⟶[C] 𝟙_ C) ⟶[C] (A ⟶[C] 𝟙_ C)),
      ((T ▷ (B ⟶[C] 𝟙_ C)) ▷ A) ≫
        (csmcEps (B ⟶[C] 𝟙_ C) (A ⟶[C] 𝟙_ C) ▷ A) ≫ csmcEps A (𝟙_ C) =
      liftingRhs A B := by
  refine ⟨liftingMap A B, liftingMap_spec A B, fun T hT ↦ ?_⟩
  have hAux : (T ▷ (B ⟶[C] 𝟙_ C)) ≫ csmcEps (B ⟶[C] 𝟙_ C) (A ⟶[C] 𝟙_ C) = liftingAux A B := by
    apply csmcCurry_unique (liftingRhs A B)
    simpa only [comp_whiskerRight_assoc] using hT
  exact csmcCurry_unique (liftingAux A B) T hAux

/-- Canonical static currying morphism `φ : (C' ⟶[C] (A ⟶[C] B)) ⟶ ((C' ⊗ A) ⟶[C] B)`
(Section 3, `figs/phidefined_a.tikz`, and Appendix C). -/
def staticCurry (C' A B : C) : (C' ⟶[C] (A ⟶[C] B)) ⟶ ((C' ⊗ A) ⟶[C] B) :=
  csmcCurry
    ((α_ (C' ⟶[C] (A ⟶[C] B)) C' A).inv ≫ (csmcEps C' (A ⟶[C] B) ▷ A) ≫ csmcEps A B)

/-- Definition of `staticCurry`. -/
theorem staticCurry_def (C' A B : C) :
    staticCurry C' A B =
      csmcCurry
        ((α_ (C' ⟶[C] (A ⟶[C] B)) C' A).inv ≫ (csmcEps C' (A ⟶[C] B) ▷ A) ≫
          csmcEps A B) := by rfl

/-- Defining insertion equation (`figs/phidefined_a.tikz`) for `staticCurry C' A B`. -/
@[reassoc]
theorem staticCurry_spec (C' A B : C) :
    (staticCurry C' A B ▷ (C' ⊗ A)) ≫ csmcEps (C' ⊗ A) B =
      (α_ (C' ⟶[C] (A ⟶[C] B)) C' A).inv ≫ (csmcEps C' (A ⟶[C] B) ▷ A) ≫ csmcEps A B :=
  whiskerRight_csmcCurry_comp_csmcEps _

/-- **Appendix C (Part 3)**: for every triple `(C', A, B)`, `staticCurry C' A B` is the unique
morphism satisfying `figs/phidefined_a.tikz`. -/
theorem existsUnique_staticCurry (C' A B : C) :
    ∃! φ : (C' ⟶[C] (A ⟶[C] B)) ⟶ ((C' ⊗ A) ⟶[C] B),
      (φ ▷ (C' ⊗ A)) ≫ csmcEps (C' ⊗ A) B =
        (α_ (C' ⟶[C] (A ⟶[C] B)) C' A).inv ≫ (csmcEps C' (A ⟶[C] B) ▷ A) ≫ csmcEps A B :=
  ⟨staticCurry C' A B, staticCurry_spec C' A B, fun φ hφ ↦ csmcCurry_unique _ φ hφ⟩

end CanonicalProcesses

/-! ### Appendix E: Diagrammatic Proof that `φ` is an Isomorphism -/

namespace HigherOrderProcessTheory

section AppendixE

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Static currying morphism `φ` in a `HigherOrderProcessTheory` (`figs/phidefined_a.tikz`). -/
def staticCurry (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.ihomObj C' (H.ihomObj A B) ⟶ H.ihomObj (C' ⊗ A) B :=
  H.curry ((α_ (H.ihomObj C' (H.ihomObj A B)) C' A).inv ≫ (H.eps C' (H.ihomObj A B) ▷ A) ≫
    H.eps A B)

/-- Defining equation for `H.staticCurry`. -/
@[reassoc]
theorem staticCurry_spec (H : HigherOrderProcessTheory C) (C' A B : C) :
    (H.staticCurry C' A B ▷ (C' ⊗ A)) ≫ H.eps (C' ⊗ A) B =
      (α_ (H.ihomObj C' (H.ihomObj A B)) C' A).inv ≫ (H.eps C' (H.ihomObj A B) ▷ A) ≫
        H.eps A B :=
  H.curry_spec _

/-- Curried partial insertion `Δ̄` (`figs/curry_delta_a.tikz` in Appendix E), inverse to
`H.staticCurry`. -/
def curryDelta (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.ihomObj (C' ⊗ A) B ⟶ H.ihomObj C' (H.ihomObj A B) :=
  H.curry (H.partialInsert C' A B)

/-- Defining equation (`figs/curry_delta_a.tikz`) for `H.curryDelta`. -/
@[reassoc (attr := simp)]
theorem curryDelta_spec (H : HigherOrderProcessTheory C) (C' A B : C) :
    (H.curryDelta C' A B ▷ C') ≫ H.eps C' (H.ihomObj A B) = H.partialInsert C' A B :=
  H.curry_spec _

/-- First inverse identity `Δ̄ ≫ φ = 𝟙` of Appendix E (`figs/phi_iso_1_a.tikz`). -/
@[reassoc (attr := simp)]
theorem curryDelta_comp_staticCurry (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.curryDelta C' A B ≫ H.staticCurry C' A B = 𝟙 (H.ihomObj (C' ⊗ A) B) := by
  apply H.eps_completelyInjective
  rw [comp_whiskerRight_assoc, H.staticCurry_spec, id_whiskerRight, Category.id_comp,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, H.curryDelta_spec,
    H.partialInsert_spec, Iso.inv_hom_id_assoc]

/-- Second inverse identity `φ ≫ Δ̄ = 𝟙` of Appendix E (`figs/phi_iso_2_a.tikz`). -/
@[reassoc (attr := simp)]
theorem staticCurry_comp_curryDelta (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.staticCurry C' A B ≫ H.curryDelta C' A B = 𝟙 (H.ihomObj C' (H.ihomObj A B)) := by
  apply H.eps_completelyInjective
  apply H.eps_completelyInjective
  rw [comp_whiskerRight_assoc (H.staticCurry C' A B) (H.curryDelta C' A B) C'
      (H.eps C' (H.ihomObj A B)),
    H.curryDelta_spec, comp_whiskerRight_assoc, H.partialInsert_spec, id_whiskerRight,
    Category.id_comp, associator_naturality_left_assoc, H.staticCurry_spec, Iso.hom_inv_id_assoc]

/-- Isomorphism `H.ihomObj C' (H.ihomObj A B) ≅ H.ihomObj (C' ⊗ A) B` in any `HOPT` (Appendix E). -/
def staticCurryIso (H : HigherOrderProcessTheory C) (C' A B : C) :
    H.ihomObj C' (H.ihomObj A B) ≅ H.ihomObj (C' ⊗ A) B where
  hom := H.staticCurry C' A B
  inv := H.curryDelta C' A B
  hom_inv_id := H.staticCurry_comp_curryDelta C' A B
  inv_hom_id := H.curryDelta_comp_staticCurry C' A B

/-- `H.staticCurry C' A B` is an isomorphism in any `HOPT`. -/
instance isIso_staticCurry (H : HigherOrderProcessTheory C) (C' A B : C) :
    IsIso (H.staticCurry C' A B) :=
  (H.staticCurryIso C' A B).isIso_hom

end AppendixE

end HigherOrderProcessTheory

section StaticCurryCSMC

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- `staticCurry C' A B` agrees with `ofMonoidalClosed.staticCurry C' A B`. -/
theorem staticCurry_eq_ofMonoidalClosed (C' A B : C) :
    staticCurry C' A B =
      (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticCurry C' A B := by
  apply csmcEps_completelyInjective
  exact (staticCurry_spec C' A B).trans
    ((HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticCurry_spec C' A B).symm

/-- Canonical isomorphism `(C' ⟶[C] (A ⟶[C] B)) ≅ ((C' ⊗ A) ⟶[C] B)` implemented by
`staticCurry C' A B`. -/
def staticCurryIso (C' A B : C) : (C' ⟶[C] (A ⟶[C] B)) ≅ ((C' ⊗ A) ⟶[C] B) where
  hom := staticCurry C' A B
  inv := (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).curryDelta C' A B
  hom_inv_id := by
    rw [staticCurry_eq_ofMonoidalClosed]
    exact (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).staticCurry_comp_curryDelta C' A B
  inv_hom_id := by
    rw [staticCurry_eq_ofMonoidalClosed]
    exact (HigherOrderProcessTheory.ofMonoidalClosed (C := C)).curryDelta_comp_staticCurry C' A B

@[simp]
theorem staticCurryIso_hom (C' A B : C) :
    (staticCurryIso C' A B).hom = staticCurry C' A B := by rfl

/-- **Appendix E (CSMC form)**: `staticCurry C' A B` is an isomorphism in every closed symmetric
monoidal category. -/
instance isIso_staticCurry (C' A B : C) : IsIso (staticCurry C' A B) :=
  (staticCurryIso C' A B).isIso_hom

/-- Explicit comparison with Mathlib's `MonoidalClosed.ihomCurryIso`: `staticCurry C' A B` equals
`(ihomCurryIso A C' B).inv` followed by pre-composition with `(β_ C' A).hom`. -/
theorem staticCurry_eq_ihomCurryIso_inv_comp_pre (C' A B : C) :
    staticCurry C' A B =
      (MonoidalClosed.ihomCurryIso A C' B).inv ≫ (MonoidalClosed.pre (β_ C' A).hom).app B := by
  apply MonoidalClosed.uncurry_injective
  rw [staticCurry_def, csmcCurry_def, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq]
  change (β_ (C' ⊗ A) (C' ⟶[C] (A ⟶[C] B))).hom ≫
      (α_ (C' ⟶[C] (A ⟶[C] B)) C' A).inv ≫ (csmcEps C' (A ⟶[C] B) ▷ A) ≫ csmcEps A B =
    ((β_ C' A).hom ▷ (C' ⟶[C] (A ⟶[C] B))) ≫
      MonoidalClosed.uncurry (MonoidalClosed.ihomUncurry A C' B)
  rw [MonoidalClosed.uncurry_ihomUncurry, csmcEps_def, csmcEps_def]
  simp only [comp_whiskerRight, Functor.id_obj, Category.assoc]
  have hev := braiding_naturality_left ((ihom.ev C').app (A ⟶[C] B)) A
  dsimp at hev
  rw [reassoc_of% hev]
  let W := C' ⟶[C] (A ⟶[C] B)
  have hcoh :
      (β_ (C' ⊗ A) W).hom ≫ (α_ W C' A).inv ≫ ((β_ W C').hom ▷ A) ≫ (β_ (C' ⊗ W) A).hom =
      ((β_ C' A).hom ▷ W) ≫ (α_ A C' W).hom := by
    rw [← cancel_mono (β_ A (C' ⊗ W)).hom, braiding_tensor_left_hom C' A W]
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [Iso.hom_inv_id]
    rw [Category.id_comp]
    slice_lhs 4 5 => rw [← comp_whiskerRight, symmetry, id_whiskerRight]
    rw [Category.id_comp]
    slice_lhs 4 5 => rw [symmetry]
    rw [Category.comp_id, braiding_tensor_right_hom A C' W]
    simp only [Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, symmetry, id_whiskerRight, Category.id_comp]
  have hfinal := congrArg (fun k ↦ k ≫ A ◁ (ihom.ev C').app (A ⟶[C] B) ≫ (ihom.ev A).app B) hcoh
  dsimp [W] at hfinal ⊢
  simpa only [Category.assoc] using hfinal

/-- Swapped-factor static currying `(C' ⟶[C] (A ⟶[C] B)) ⟶ ((A ⊗ C') ⟶[C] B)` matching the tensor
order written in Appendix E (`(MonoidalClosed.ihomCurryIso A C' B).inv`). -/
def staticCurrySwap (C' A B : C) : (C' ⟶[C] (A ⟶[C] B)) ⟶ ((A ⊗ C') ⟶[C] B) :=
  (MonoidalClosed.ihomCurryIso A C' B).inv

/-- `staticCurrySwap C' A B` is an isomorphism in every closed symmetric monoidal category. -/
instance isIso_staticCurrySwap (C' A B : C) : IsIso (staticCurrySwap C' A B) := by
  unfold staticCurrySwap
  infer_instance

end StaticCurryCSMC

/-! ### Section 5 Definitions: Double-Dual Equivalence and Adjoint Dynamics -/

section StarAutonomyDefs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]

/-- An object `A` in a closed symmetric monoidal category is *canonically equivalent to its double
dual* if `TauCeti.doubleDualMap A : A ⟶ ((A ⟶[C] 𝟙_ C) ⟶[C] 𝟙_ C)` is an isomorphism
(Section 5, Definition 14). -/
def IsDoubleDualEquiv (A : C) : Prop :=
  IsIso (TauCeti.doubleDualMap A)

/-- Definition of `IsDoubleDualEquiv`. -/
theorem isDoubleDualEquiv_def (A : C) :
    IsDoubleDualEquiv A = IsIso (TauCeti.doubleDualMap A) := by rfl

@[simp]
theorem isDoubleDualEquiv_iff (A : C) :
    IsDoubleDualEquiv A ↔ IsIso (TauCeti.doubleDualMap A) := by rfl

/-- A closed symmetric monoidal category has *adjoint dynamics* between `A` and `B` if
`liftingMap A B : (A ⟶[C] B) ⟶ ((B ⟶[C] 𝟙_ C) ⟶[C] (A ⟶[C] 𝟙_ C))` is an isomorphism
(Section 5, Definition 15). -/
def HasAdjointDynamics (A B : C) : Prop :=
  IsIso (liftingMap A B)

/-- Definition of `HasAdjointDynamics`. -/
theorem hasAdjointDynamics_def (A B : C) :
    HasAdjointDynamics A B = IsIso (liftingMap A B) := by rfl

@[simp]
theorem hasAdjointDynamics_iff (A B : C) :
    HasAdjointDynamics A B ↔ IsIso (liftingMap A B) := by rfl

/-- A binary object operation `op : C → C → C` *preserves equivalence of double duals* if
`op A B` is canonically equivalent to its double dual whenever `A` and `B` are
(Section 5, Definition 16). -/
def PreservesDoubleDualEquiv (op : C → C → C) : Prop :=
  ∀ A B : C, IsDoubleDualEquiv A → IsDoubleDualEquiv B → IsDoubleDualEquiv (op A B)

/-- Definition of `PreservesDoubleDualEquiv`. -/
theorem preservesDoubleDualEquiv_def (op : C → C → C) :
    PreservesDoubleDualEquiv op =
      ∀ A B : C, IsDoubleDualEquiv A → IsDoubleDualEquiv B → IsDoubleDualEquiv (op A B) := by rfl

@[simp]
theorem preservesDoubleDualEquiv_iff (op : C → C → C) :
    PreservesDoubleDualEquiv op ↔
      ∀ A B : C, IsDoubleDualEquiv A → IsDoubleDualEquiv B → IsDoubleDualEquiv (op A B) := by rfl

end StarAutonomyDefs

end Papers.arxiv_2107_14581
