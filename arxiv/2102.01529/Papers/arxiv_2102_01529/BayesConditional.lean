module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Conditional
   Distributions for Quantum Systems", arXiv:2102.01529 (v3), https://arxiv.org/abs/2102.01529,
   DOI: https://doi.org/10.4204/EPTCS.343.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import «Papers».arxiv_2102_01529.QuantumMarkov

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bayes Maps, Conditional Distributions, and Almost-Everywhere Equivalence

This module formalizes Sections 3 and 4 of Arthur J. Parzygnat, *Conditional Distributions for
Quantum Systems* (`arXiv:2102.01529v3`), establishing:

* Categorical definitions of state-preserving morphisms, left/right Bayes maps, and left/right
  Bayesian inverses in a (not necessarily wide or monoidal) subcategory specified by
  `𝒪 : CategoryTheory.ObjectProperty C` and `𝒞 : CategoryTheory.MorphismProperty C`
  (Definition 3.1, Eq. 3.2).
* Marginals and conditional distributions $s|_Y$ and $s|_X$ (Definition 3.3, Eq. 3.4).
* Left and right $p$-almost-everywhere equivalence and a.e. uniqueness of Bayes maps and
  conditionals (Definition 3.5, Eq. 3.6), and characterization on the support of $p$ in
  $\mathbf{FinStoch}$.
* Symmetry of left and right Bayes maps and a.e. equivalence whenever morphisms are
  $*$-preserving, and in particular in any classical Markov category (Section 3 remark).
* Classical Bayes' theorem in $\mathbf{FinStoch}$ via Bayesian inversion (Theorem 3.7) and via
  conditional distributions (Theorem 3.8), pointwise equations (Example 3.9, Eq. 3.10), and a
  concrete non-degenerate `Bool` witness.
* Construction of conditionals from Bayes maps in any quantum Markov category (Theorem 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj
open scoped Papers.arxiv_2102_01529

universe v u

section Categorical

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory.{v} C]
  [QuantumMarkovCategory.{v} C]

/-- Left projection $\pi_X := (\mathrm{id}_X \otimes !_Y) \gg \rho_X : X \otimes Y \to X$
(Definition 3.3). -/
def projX (X Y : C) : X ⊗ Y ⟶ X :=
  (X ◁ ε[Y]) ≫ (ρ_ X).hom

/-- Right projection $\pi_Y := (!_X \otimes \mathrm{id}_Y) \gg \lambda_Y : X \otimes Y \to Y$
(Definition 3.3). -/
def projY (X Y : C) : X ⊗ Y ⟶ Y :=
  (ε[X] ▷ Y) ≫ (λ_ Y).hom

/-- First marginal $p := s \gg \pi_X : I \to X$ of a joint state $s : I \to X \otimes Y$
(Definition 3.3). -/
def marginalX {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ X :=
  s ≫ projX X Y

/-- Second marginal $q := s \gg \pi_Y : I \to Y$ of a joint state $s : I \to X \otimes Y$
(Definition 3.3). -/
def marginalY {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) : 𝟙_ C ⟶ Y :=
  s ≫ projY X Y

/-- An even morphism $f : X \to Y$ is *state-preserving* from $(X, p)$ to $(Y, q)$ iff
$p \gg f = q$ (Definition 3.1). -/
def IsStatePreserving {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) : Prop :=
  p ≫ f = q

omit [SymmetricCategory C] [QuantumMarkovCategory C] in
theorem isStatePreserving_def {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) :
    IsStatePreserving p q f = (p ≫ f = q) :=
  rfl

/-- A *left Bayes map* for $(X, p) \xrightarrow{f} (Y, q)$ is an even morphism
$\overline{f}^L : Y \to X$ satisfying $q \gg \Delta_Y \gg (\overline{f}^L \triangleright Y) =
p \gg \Delta_X \gg (X \triangleleft f)$ (Definition 3.1, Eq. 3.2 left). -/
def IsLeftBayesMap {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fL : Y ⟶ X) : Prop :=
  q ≫ Δ[Y] ≫ (fL ▷ Y) = p ≫ Δ[X] ≫ (X ◁ f)

/-- A *right Bayes map* for $(X, p) \xrightarrow{f} (Y, q)$ is an even morphism
$\overline{f}^R : Y \to X$ satisfying $q \gg \Delta_Y \gg (Y \triangleleft \overline{f}^R) =
p \gg \Delta_X \gg (f \triangleright X)$ (Definition 3.1, Eq. 3.2 right). -/
def IsRightBayesMap {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fR : Y ⟶ X) : Prop :=
  q ≫ Δ[Y] ≫ (Y ◁ fR) = p ≫ Δ[X] ≫ (f ▷ X)

/-- A *left Bayesian inverse* of $(X, p) \xrightarrow{f} (Y, q)$ in a subcategory specified by
`𝒪 : CategoryTheory.ObjectProperty C` and `𝒞 : CategoryTheory.MorphismProperty C`
(Definition 3.1). -/
def IsLeftBayesianInverse (𝒪 : CategoryTheory.ObjectProperty C)
    (𝒞 : CategoryTheory.MorphismProperty C)
    {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fL : Y ⟶ X) : Prop :=
  𝒪 (𝟙_ C) ∧ 𝒪 X ∧ 𝒪 Y ∧ 𝒞 p ∧ 𝒞 q ∧ 𝒞 f ∧ 𝒞 fL ∧ IsLeftBayesMap p q f fL

/-- A *right Bayesian inverse* of $(X, p) \xrightarrow{f} (Y, q)$ in a subcategory specified by
`𝒪 : CategoryTheory.ObjectProperty C` and `𝒞 : CategoryTheory.MorphismProperty C`
(Definition 3.1). -/
def IsRightBayesianInverse (𝒪 : CategoryTheory.ObjectProperty C)
    (𝒞 : CategoryTheory.MorphismProperty C)
    {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fR : Y ⟶ X) : Prop :=
  𝒪 (𝟙_ C) ∧ 𝒪 X ∧ 𝒪 Y ∧ 𝒞 p ∧ 𝒞 q ∧ 𝒞 f ∧ 𝒞 fR ∧ IsRightBayesMap p q f fR

/-- Every left Bayes map enforces state preservation $p \gg f = q$ (Section 3 remark). -/
theorem IsLeftBayesMap.isStatePreserving {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fL : Y ⟶ X} (h : IsLeftBayesMap p q f fL) :
    IsStatePreserving p q f := by
  have h1 := congrArg (fun m => m ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom) h
  have hlhs : (q ≫ Δ[Y] ≫ (fL ▷ Y)) ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom = q := by
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
      QuantumMarkovCategory.discard_natural, ← Category.assoc Δ[Y], counit_comul,
      Iso.inv_hom_id, Category.comp_id]
  have hrhs : (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (ε[X] ▷ Y) ≫ (λ_ Y).hom = p ≫ f := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (X ◁ f), whisker_exchange,
      Category.assoc, ← Category.assoc Δ[X], counit_comul, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  exact hrhs.symm.trans (h1.symm.trans hlhs)

/-- Every right Bayes map enforces state preservation $p \gg f = q$ (Section 3 remark). -/
theorem IsRightBayesMap.isStatePreserving {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fR : Y ⟶ X} (h : IsRightBayesMap p q f fR) :
    IsStatePreserving p q f := by
  have h1 := congrArg (fun m => m ≫ (Y ◁ ε[X]) ≫ (ρ_ Y).hom) h
  have hlhs : (q ≫ Δ[Y] ≫ (Y ◁ fR)) ≫ (Y ◁ ε[X]) ≫ (ρ_ Y).hom = q := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      QuantumMarkovCategory.discard_natural, ← Category.assoc Δ[Y], comul_counit,
      Iso.inv_hom_id, Category.comp_id]
  have hrhs : (p ≫ Δ[X] ≫ (f ▷ X)) ≫ (Y ◁ ε[X]) ≫ (ρ_ Y).hom = p ≫ f := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (f ▷ X), ← whisker_exchange,
      Category.assoc, ← Category.assoc Δ[X], comul_counit, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  exact hrhs.symm.trans (h1.symm.trans hlhs)

/-- Every left Bayes map is automatically state-preserving from $(Y, q)$ to $(X, p)$:
$q \gg \overline{f}^L = p$ (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem IsLeftBayesMap.isStatePreserving_bayesMap {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fL : Y ⟶ X} (h : IsLeftBayesMap p q f fL) :
    IsStatePreserving q p fL := by
  have h1 := congrArg (fun m => m ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom) h
  have hlhs : (q ≫ Δ[Y] ≫ (fL ▷ Y)) ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom = q ≫ fL := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (fL ▷ Y), ← whisker_exchange,
      Category.assoc, ← Category.assoc Δ[Y], comul_counit, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have hrhs : (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (X ◁ ε[Y]) ≫ (ρ_ X).hom = p := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
      QuantumMarkovCategory.discard_natural, ← Category.assoc Δ[X], comul_counit,
      Iso.inv_hom_id, Category.comp_id]
  exact hlhs.symm.trans (h1.trans hrhs)

/-- Every right Bayes map is automatically state-preserving from $(Y, q)$ to $(X, p)$:
$q \gg \overline{f}^R = p$ (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem IsRightBayesMap.isStatePreserving_bayesMap {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fR : Y ⟶ X} (h : IsRightBayesMap p q f fR) :
    IsStatePreserving q p fR := by
  have h1 := congrArg (fun m => m ≫ (ε[Y] ▷ X) ≫ (λ_ X).hom) h
  have hlhs : (q ≫ Δ[Y] ≫ (Y ◁ fR)) ≫ (ε[Y] ▷ X) ≫ (λ_ X).hom = q ≫ fR := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (Y ◁ fR), whisker_exchange,
      Category.assoc, ← Category.assoc Δ[Y], counit_comul, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have hrhs : (p ≫ Δ[X] ≫ (f ▷ X)) ≫ (ε[Y] ▷ X) ≫ (λ_ X).hom = p := by
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
      QuantumMarkovCategory.discard_natural, ← Category.assoc Δ[X], counit_comul,
      Iso.inv_hom_id, Category.comp_id]
  exact hlhs.symm.trans (h1.trans hrhs)

/-- Every left Bayesian inverse is a left Bayes map. -/
theorem IsLeftBayesianInverse.isLeftBayesMap
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fL : Y ⟶ X}
    (h : IsLeftBayesianInverse 𝒪 𝒞 p q f fL) :
    IsLeftBayesMap p q f fL :=
  h.2.2.2.2.2.2.2

/-- Every right Bayesian inverse is a right Bayes map. -/
theorem IsRightBayesianInverse.isRightBayesMap
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fR : Y ⟶ X}
    (h : IsRightBayesianInverse 𝒪 𝒞 p q f fR) :
    IsRightBayesMap p q f fR :=
  h.2.2.2.2.2.2.2

/-- Every left Bayesian inverse enforces state preservation $p \gg f = q$ (Section 3 remark). -/
theorem IsLeftBayesianInverse.isStatePreserving
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fL : Y ⟶ X}
    (h : IsLeftBayesianInverse 𝒪 𝒞 p q f fL) :
    IsStatePreserving p q f :=
  h.isLeftBayesMap.isStatePreserving

/-- Every right Bayesian inverse enforces state preservation $p \gg f = q$ (Section 3 remark). -/
theorem IsRightBayesianInverse.isStatePreserving
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fR : Y ⟶ X}
    (h : IsRightBayesianInverse 𝒪 𝒞 p q f fR) :
    IsStatePreserving p q f :=
  h.isRightBayesMap.isStatePreserving

/-- Every left Bayesian inverse is automatically state-preserving from $(Y, q)$ to $(X, p)$
(Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem IsLeftBayesianInverse.isStatePreserving_bayesMap
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fL : Y ⟶ X}
    (h : IsLeftBayesianInverse 𝒪 𝒞 p q f fL) :
    IsStatePreserving q p fL :=
  h.isLeftBayesMap.isStatePreserving_bayesMap

/-- Every right Bayesian inverse is automatically state-preserving from $(Y, q)$ to $(X, p)$
(Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem IsRightBayesianInverse.isStatePreserving_bayesMap
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fR : Y ⟶ X}
    (h : IsRightBayesianInverse 𝒪 𝒞 p q f fR) :
    IsStatePreserving q p fR :=
  h.isRightBayesMap.isStatePreserving_bayesMap

/-- When copy maps are cocommutative (e.g., in any classical Markov category), left and right
Bayes maps coincide (Section 3 remark). -/
theorem isLeftBayesMap_iff_isRightBayesMap_of_isCommComonObj {X Y : C}
    [IsCommComonObj X] [IsCommComonObj Y]
    (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X) :
    IsLeftBayesMap p q f fB ↔ IsRightBayesMap p q f fB := by
  unfold IsLeftBayesMap IsRightBayesMap
  have hlhs : q ≫ Δ[Y] ≫ (Y ◁ fB) = (q ≫ Δ[Y] ≫ (fB ▷ Y)) ≫ (β_ X Y).hom := by
    calc
      q ≫ Δ[Y] ≫ (Y ◁ fB) = q ≫ (Δ[Y] ≫ (β_ Y Y).hom) ≫ (Y ◁ fB) := by
        rw [IsCommComonObj.comul_comm]
      _ = q ≫ Δ[Y] ≫ ((β_ Y Y).hom ≫ (Y ◁ fB)) := by
        simp only [Category.assoc]
      _ = q ≫ Δ[Y] ≫ ((fB ▷ Y) ≫ (β_ X Y).hom) := by
        congr 1; congr 1; exact (braiding_naturality_left fB Y).symm
      _ = (q ≫ Δ[Y] ≫ (fB ▷ Y)) ≫ (β_ X Y).hom := by
        simp only [Category.assoc]
  have hrhs : p ≫ Δ[X] ≫ (f ▷ X) = (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (β_ X Y).hom := by
    calc
      p ≫ Δ[X] ≫ (f ▷ X) = p ≫ (Δ[X] ≫ (β_ X X).hom) ≫ (f ▷ X) := by
        rw [IsCommComonObj.comul_comm]
      _ = p ≫ Δ[X] ≫ ((β_ X X).hom ≫ (f ▷ X)) := by
        simp only [Category.assoc]
      _ = p ≫ Δ[X] ≫ ((X ◁ f) ≫ (β_ X Y).hom) := by
        congr 1; congr 1; exact (braiding_naturality_right X f).symm
      _ = (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (β_ X Y).hom := by
        simp only [Category.assoc]
  rw [hlhs, hrhs, cancel_mono]

open Z2GradedSymmetricMonoidalCategory QuantumCDCategory in
/-- If all morphisms involved are `*`-preserving, then left and right Bayes maps coincide
(Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftBayesMap_iff_isRightBayesMap_of_isStarPreserving {X Y : C}
    (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X)
    (hp : IsStarPreserving p) (hq : IsStarPreserving q)
    (hf : IsStarPreserving f) (hfB : IsStarPreserving fB) :
    IsLeftBayesMap p q f fB ↔ IsRightBayesMap p q f fB := by
  unfold IsLeftBayesMap IsRightBayesMap
  have hstar_q_lhs :
      compOddEven (starObj (𝟙_ C)) (q ≫ Δ[Y] ≫ (Y ◁ fB)) =
        compOddEven (compEvenOdd (q ≫ Δ[Y] ≫ (fB ▷ Y)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom := by
    calc
      compOddEven (starObj (𝟙_ C)) (q ≫ Δ[Y] ≫ (Y ◁ fB))
          = compOddEven (compOddEven (starObj (𝟙_ C)) q) (Δ[Y] ≫ (Y ◁ fB)) := by
            rw [compOddEven_assoc]
      _ = compOddEven (compEvenOdd q (starObj Y)) (Δ[Y] ≫ (Y ◁ fB)) := by
            rw [← hq]
      _ = compEvenOdd q (compOddEven (starObj Y) (Δ[Y] ≫ (Y ◁ fB))) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd q (compOddEven (compOddEven (starObj Y) Δ[Y]) (Y ◁ fB)) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd q
            (compOddEven (compOddEven (compEvenOdd Δ[Y] (tensorOdd (starObj Y) (starObj Y)))
              (β_ Y Y).hom) (Y ◁ fB)) := by
            rw [← star_comul Y]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y] (tensorOdd (starObj Y) (starObj Y)))
              ((β_ Y Y).hom ≫ (Y ◁ fB))) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y] (tensorOdd (starObj Y) (starObj Y)))
              ((fB ▷ Y) ≫ (β_ X Y).hom)) := by
            rw [← braiding_naturality_left fB Y]
      _ = compEvenOdd q
            (compOddEven (compOddEven (compEvenOdd Δ[Y] (tensorOdd (starObj Y) (starObj Y)))
              (fB ▷ Y)) (β_ X Y).hom) := by
            rw [← compOddEven_assoc]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (compOddEven (tensorOdd (starObj Y) (starObj Y)) (fB ▷ Y))) (β_ X Y).hom) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (compOddEven (tensorOdd (starObj Y) (starObj Y)) (fB ⊗ₘ 𝟙 Y)))
              (β_ X Y).hom) := by
            rw [← tensorHom_id]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (tensorOdd (compOddEven (starObj Y) fB) (compOddEven (starObj Y) (𝟙 Y))))
              (β_ X Y).hom) := by
            rw [compOddEven_tensor]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (tensorOdd (compEvenOdd fB (starObj X)) (compEvenOdd (𝟙 Y) (starObj Y))))
              (β_ X Y).hom) := by
            rw [← hfB, compOddEven_id, id_compEvenOdd]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (compEvenOdd (fB ⊗ₘ 𝟙 Y) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [compEvenOdd_tensor]
      _ = compEvenOdd q
            (compOddEven (compEvenOdd Δ[Y]
              (compEvenOdd (fB ▷ Y) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [tensorHom_id]
      _ = compOddEven (compEvenOdd (q ≫ Δ[Y] ≫ (fB ▷ Y)) (tensorOdd (starObj X) (starObj Y)))
            (β_ X Y).hom := by
            rw [← compEvenOdd_assoc, ← compEvenOdd_compOddEven, ← compEvenOdd_assoc]
  have hstar_p_rhs :
      compOddEven (starObj (𝟙_ C)) (p ≫ Δ[X] ≫ (f ▷ X)) =
        compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom := by
    calc
      compOddEven (starObj (𝟙_ C)) (p ≫ Δ[X] ≫ (f ▷ X))
          = compOddEven (compOddEven (starObj (𝟙_ C)) p) (Δ[X] ≫ (f ▷ X)) := by
            rw [compOddEven_assoc]
      _ = compOddEven (compEvenOdd p (starObj X)) (Δ[X] ≫ (f ▷ X)) := by
            rw [← hp]
      _ = compEvenOdd p (compOddEven (starObj X) (Δ[X] ≫ (f ▷ X))) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd p (compOddEven (compOddEven (starObj X) Δ[X]) (f ▷ X)) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              (β_ X X).hom) (f ▷ X)) := by
            rw [← star_comul X]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              ((β_ X X).hom ≫ (f ▷ X))) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              ((X ◁ f) ≫ (β_ X Y).hom)) := by
            rw [← braiding_naturality_right X f]
      _ = compEvenOdd p
            (compOddEven (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              (X ◁ f)) (β_ X Y).hom) := by
            rw [← compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compOddEven (tensorOdd (starObj X) (starObj X)) (X ◁ f))) (β_ X Y).hom) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compOddEven (tensorOdd (starObj X) (starObj X)) (𝟙 X ⊗ₘ f)))
              (β_ X Y).hom) := by
            rw [← id_tensorHom]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (tensorOdd (compOddEven (starObj X) (𝟙 X)) (compOddEven (starObj X) f)))
              (β_ X Y).hom) := by
            rw [compOddEven_tensor]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (tensorOdd (compEvenOdd (𝟙 X) (starObj X)) (compEvenOdd f (starObj Y))))
              (β_ X Y).hom) := by
            rw [← hf, compOddEven_id, id_compEvenOdd]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compEvenOdd (𝟙 X ⊗ₘ f) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [compEvenOdd_tensor]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compEvenOdd (X ◁ f) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [id_tensorHom]
      _ = compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)))
            (β_ X Y).hom := by
            rw [← compEvenOdd_assoc, ← compEvenOdd_compOddEven, ← compEvenOdd_assoc]
  have cancel_starUnit : ∀ {Z : C} {u v : 𝟙_ C ⟶ Z},
      compOddEven (starObj (𝟙_ C)) u = compOddEven (starObj (𝟙_ C)) v → u = v := by
    intro Z u v huv
    have h := congrArg (compOddOdd (starObj (𝟙_ C))) huv
    rw [← compOddOdd_assoc_left, ← compOddOdd_assoc_left, QuantumCDCategory.star_involutive,
      Category.id_comp, Category.id_comp] at h
    exact h
  constructor
  · intro hL
    apply cancel_starUnit
    rw [hstar_q_lhs, hstar_p_rhs, hL]
  · intro hR
    have heq :
        compOddEven (compEvenOdd (q ≫ Δ[Y] ≫ (fB ▷ Y)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom =
        compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom := by
      rw [← hstar_q_lhs, ← hstar_p_rhs, hR]
    have heq2 :
        compEvenOdd (q ≫ Δ[Y] ≫ (fB ▷ Y)) (tensorOdd (starObj X) (starObj Y)) =
          compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)) := by
      have h := congrArg (fun m => compOddEven m (β_ X Y).inv) heq
      simpa only [compOddEven_assoc, Iso.hom_inv_id, compOddEven_id] using h
    have h := congrArg (fun m => compOddOdd m (tensorOdd (starObj X) (starObj Y))) heq2
    rw [← compOddOdd_assoc_right, ← compOddOdd_assoc_right, tensorOdd_compOddOdd,
      QuantumCDCategory.star_involutive, QuantumCDCategory.star_involutive, id_tensorHom_id,
      Category.comp_id, Category.comp_id] at h
    exact h

/-- When copy maps are cocommutative (e.g., in any classical Markov category), left and right
Bayesian inverses coincide (Section 3 remark). -/
theorem isLeftBayesianInverse_iff_isRightBayesianInverse_of_isCommComonObj
    (𝒪 : CategoryTheory.ObjectProperty C) (𝒞 : CategoryTheory.MorphismProperty C)
    {X Y : C} [IsCommComonObj X] [IsCommComonObj Y]
    (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X) :
    IsLeftBayesianInverse 𝒪 𝒞 p q f fB ↔ IsRightBayesianInverse 𝒪 𝒞 p q f fB := by
  simp only [IsLeftBayesianInverse, IsRightBayesianInverse,
    isLeftBayesMap_iff_isRightBayesMap_of_isCommComonObj]

open Z2GradedSymmetricMonoidalCategory QuantumCDCategory in
/-- If all morphisms involved are `*`-preserving, then left and right Bayesian inverses coincide
(Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftBayesianInverse_iff_isRightBayesianInverse_of_isStarPreserving
    (𝒪 : CategoryTheory.ObjectProperty C) (𝒞 : CategoryTheory.MorphismProperty C)
    {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X)
    (hp : IsStarPreserving p) (hq : IsStarPreserving q)
    (hf : IsStarPreserving f) (hfB : IsStarPreserving fB) :
    IsLeftBayesianInverse 𝒪 𝒞 p q f fB ↔ IsRightBayesianInverse 𝒪 𝒞 p q f fB := by
  simp only [IsLeftBayesianInverse, IsRightBayesianInverse,
    isLeftBayesMap_iff_isRightBayesMap_of_isStarPreserving p q f fB hp hq hf hfB]

/-- A *$Y$-conditional* of a joint state $s : I \to X \otimes Y$ is an even morphism
$s|_Y : Y \to X$ satisfying $q \gg \Delta_Y \gg (s|_Y \triangleright Y) = s$, where
$q = \mathrm{marginalY}(s)$ (Definition 3.3, Eq. 3.4 left). -/
def IsYConditional {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (sY : Y ⟶ X) : Prop :=
  marginalY s ≫ Δ[Y] ≫ (sY ▷ Y) = s

/-- An *$X$-conditional* of a joint state $s : I \to X \otimes Y$ is an even morphism
$s|_X : X \to Y$ satisfying $p \gg \Delta_X \gg (X \triangleleft s|_X) = s$, where
$p = \mathrm{marginalX}(s)$ (Definition 3.3, Eq. 3.4 right). -/
def IsXConditional {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (sX : X ⟶ Y) : Prop :=
  marginalX s ≫ Δ[X] ≫ (X ◁ sX) = s

/-- $f$ is *left $p$-a.e. equivalent* to $g$ iff
$p \gg \Delta_X \gg (f \triangleright X) = p \gg \Delta_X \gg (g \triangleright X)$
(Definition 3.5, Eq. 3.6 left). -/
def IsLeftAEEquiv {X Y : C} (p : 𝟙_ C ⟶ X) (f g : X ⟶ Y) : Prop :=
  p ≫ Δ[X] ≫ (f ▷ X) = p ≫ Δ[X] ≫ (g ▷ X)

/-- $f$ is *right $p$-a.e. equivalent* to $g$ iff
$p \gg \Delta_X \gg (X \triangleleft f) = p \gg \Delta_X \gg (X \triangleleft g)$
(Definition 3.5, Eq. 3.6 right). -/
def IsRightAEEquiv {X Y : C} (p : 𝟙_ C ⟶ X) (f g : X ⟶ Y) : Prop :=
  p ≫ Δ[X] ≫ (X ◁ f) = p ≫ Δ[X] ≫ (X ◁ g)

/-- When $\Delta_X$ is cocommutative, left and right $p$-a.e. equivalence coincide
(Section 3 remark). -/
theorem isLeftAEEquiv_iff_isRightAEEquiv_of_isCommComonObj {X Y : C} [IsCommComonObj X]
    (p : 𝟙_ C ⟶ X) (f g : X ⟶ Y) :
    IsLeftAEEquiv p f g ↔ IsRightAEEquiv p f g := by
  unfold IsLeftAEEquiv IsRightAEEquiv
  have hf : p ≫ Δ[X] ≫ (f ▷ X) = (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (β_ X Y).hom := by
    calc
      p ≫ Δ[X] ≫ (f ▷ X) = p ≫ (Δ[X] ≫ (β_ X X).hom) ≫ (f ▷ X) := by
        rw [IsCommComonObj.comul_comm]
      _ = p ≫ Δ[X] ≫ ((β_ X X).hom ≫ (f ▷ X)) := by
        simp only [Category.assoc]
      _ = p ≫ Δ[X] ≫ ((X ◁ f) ≫ (β_ X Y).hom) := by
        congr 1; congr 1; exact (braiding_naturality_right X f).symm
      _ = (p ≫ Δ[X] ≫ (X ◁ f)) ≫ (β_ X Y).hom := by
        simp only [Category.assoc]
  have hg : p ≫ Δ[X] ≫ (g ▷ X) = (p ≫ Δ[X] ≫ (X ◁ g)) ≫ (β_ X Y).hom := by
    calc
      p ≫ Δ[X] ≫ (g ▷ X) = p ≫ (Δ[X] ≫ (β_ X X).hom) ≫ (g ▷ X) := by
        rw [IsCommComonObj.comul_comm]
      _ = p ≫ Δ[X] ≫ ((β_ X X).hom ≫ (g ▷ X)) := by
        simp only [Category.assoc]
      _ = p ≫ Δ[X] ≫ ((X ◁ g) ≫ (β_ X Y).hom) := by
        congr 1; congr 1; exact (braiding_naturality_right X g).symm
      _ = (p ≫ Δ[X] ≫ (X ◁ g)) ≫ (β_ X Y).hom := by
        simp only [Category.assoc]
  rw [hf, hg, cancel_mono]

open Z2GradedSymmetricMonoidalCategory QuantumCDCategory in
/-- If all morphisms involved are `*`-preserving, then left and right $p$-a.e. equivalence
coincide (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftAEEquiv_iff_isRightAEEquiv_of_isStarPreserving {X Y : C}
    (p : 𝟙_ C ⟶ X) (f g : X ⟶ Y)
    (hp : IsStarPreserving p) (hf : IsStarPreserving f) (hg : IsStarPreserving g) :
    IsLeftAEEquiv p f g ↔ IsRightAEEquiv p f g := by
  unfold IsLeftAEEquiv IsRightAEEquiv
  have star_left_right : ∀ (h : X ⟶ Y), IsStarPreserving h →
      compOddEven (starObj (𝟙_ C)) (p ≫ Δ[X] ≫ (h ▷ X)) =
        compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ h)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom := by
    intro h hh
    calc
      compOddEven (starObj (𝟙_ C)) (p ≫ Δ[X] ≫ (h ▷ X))
          = compOddEven (compOddEven (starObj (𝟙_ C)) p) (Δ[X] ≫ (h ▷ X)) := by
            rw [compOddEven_assoc]
      _ = compOddEven (compEvenOdd p (starObj X)) (Δ[X] ≫ (h ▷ X)) := by
            rw [← hp]
      _ = compEvenOdd p (compOddEven (starObj X) (Δ[X] ≫ (h ▷ X))) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd p (compOddEven (compOddEven (starObj X) Δ[X]) (h ▷ X)) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              (β_ X X).hom) (h ▷ X)) := by
            rw [← star_comul X]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              ((β_ X X).hom ≫ (h ▷ X))) := by
            rw [compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              ((X ◁ h) ≫ (β_ X Y).hom)) := by
            rw [← braiding_naturality_right X h]
      _ = compEvenOdd p
            (compOddEven (compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X)))
              (X ◁ h)) (β_ X Y).hom) := by
            rw [← compOddEven_assoc]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compOddEven (tensorOdd (starObj X) (starObj X)) (X ◁ h))) (β_ X Y).hom) := by
            rw [compEvenOdd_compOddEven]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compOddEven (tensorOdd (starObj X) (starObj X)) (𝟙 X ⊗ₘ h)))
              (β_ X Y).hom) := by
            rw [← id_tensorHom]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (tensorOdd (compOddEven (starObj X) (𝟙 X)) (compOddEven (starObj X) h)))
              (β_ X Y).hom) := by
            rw [compOddEven_tensor]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (tensorOdd (compEvenOdd (𝟙 X) (starObj X)) (compEvenOdd h (starObj Y))))
              (β_ X Y).hom) := by
            rw [← hh, compOddEven_id, id_compEvenOdd]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compEvenOdd (𝟙 X ⊗ₘ h) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [compEvenOdd_tensor]
      _ = compEvenOdd p
            (compOddEven (compEvenOdd Δ[X]
              (compEvenOdd (X ◁ h) (tensorOdd (starObj X) (starObj Y)))) (β_ X Y).hom) := by
            rw [id_tensorHom]
      _ = compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ h)) (tensorOdd (starObj X) (starObj Y)))
            (β_ X Y).hom := by
            rw [← compEvenOdd_assoc, ← compEvenOdd_compOddEven, ← compEvenOdd_assoc]
  have cancel_starUnit : ∀ {Z : C} {u v : 𝟙_ C ⟶ Z},
      compOddEven (starObj (𝟙_ C)) u = compOddEven (starObj (𝟙_ C)) v → u = v := by
    intro Z u v huv
    have h := congrArg (compOddOdd (starObj (𝟙_ C))) huv
    rw [← compOddOdd_assoc_left, ← compOddOdd_assoc_left, QuantumCDCategory.star_involutive,
      Category.id_comp, Category.id_comp] at h
    exact h
  constructor
  · intro hL
    have heq :
        compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom =
        compOddEven (compEvenOdd (p ≫ Δ[X] ≫ (X ◁ g)) (tensorOdd (starObj X) (starObj Y)))
          (β_ X Y).hom := by
      rw [← star_left_right f hf, ← star_left_right g hg, hL]
    have heq2 :
        compEvenOdd (p ≫ Δ[X] ≫ (X ◁ f)) (tensorOdd (starObj X) (starObj Y)) =
          compEvenOdd (p ≫ Δ[X] ≫ (X ◁ g)) (tensorOdd (starObj X) (starObj Y)) := by
      have h := congrArg (fun m => compOddEven m (β_ X Y).inv) heq
      simpa only [compOddEven_assoc, Iso.hom_inv_id, compOddEven_id] using h
    have h := congrArg (fun m => compOddOdd m (tensorOdd (starObj X) (starObj Y))) heq2
    rw [← compOddOdd_assoc_right, ← compOddOdd_assoc_right, tensorOdd_compOddOdd,
      QuantumCDCategory.star_involutive, QuantumCDCategory.star_involutive, id_tensorHom_id,
      Category.comp_id, Category.comp_id] at h
    exact h
  · intro hR
    apply cancel_starUnit
    rw [star_left_right f hf, star_left_right g hg, hR]

theorem IsLeftAEEquiv.refl {X Y : C} (p : 𝟙_ C ⟶ X) (f : X ⟶ Y) : IsLeftAEEquiv p f f :=
  rfl

theorem IsLeftAEEquiv.symm {X Y : C} {p : 𝟙_ C ⟶ X} {f g : X ⟶ Y}
    (h : IsLeftAEEquiv p f g) : IsLeftAEEquiv p g f :=
  Eq.symm h

theorem IsLeftAEEquiv.trans {X Y : C} {p : 𝟙_ C ⟶ X} {f g k : X ⟶ Y}
    (h₁ : IsLeftAEEquiv p f g) (h₂ : IsLeftAEEquiv p g k) : IsLeftAEEquiv p f k :=
  Eq.trans h₁ h₂

theorem IsRightAEEquiv.refl {X Y : C} (p : 𝟙_ C ⟶ X) (f : X ⟶ Y) : IsRightAEEquiv p f f :=
  rfl

theorem IsRightAEEquiv.symm {X Y : C} {p : 𝟙_ C ⟶ X} {f g : X ⟶ Y}
    (h : IsRightAEEquiv p f g) : IsRightAEEquiv p g f :=
  Eq.symm h

theorem IsRightAEEquiv.trans {X Y : C} {p : 𝟙_ C ⟶ X} {f g k : X ⟶ Y}
    (h₁ : IsRightAEEquiv p f g) (h₂ : IsRightAEEquiv p g k) : IsRightAEEquiv p f k :=
  Eq.trans h₁ h₂

/-- Left Bayes maps are left $q$-a.e. unique (Section 3 remark). -/
theorem IsLeftBayesMap.ae_unique {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fL₁ fL₂ : Y ⟶ X}
    (h₁ : IsLeftBayesMap p q f fL₁) (h₂ : IsLeftBayesMap p q f fL₂) :
    IsLeftAEEquiv q fL₁ fL₂ :=
  h₁.trans h₂.symm

/-- Right Bayes maps are right $q$-a.e. unique (Section 3 remark). -/
theorem IsRightBayesMap.ae_unique {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y}
    {f : X ⟶ Y} {fR₁ fR₂ : Y ⟶ X}
    (h₁ : IsRightBayesMap p q f fR₁) (h₂ : IsRightBayesMap p q f fR₂) :
    IsRightAEEquiv q fR₁ fR₂ :=
  h₁.trans h₂.symm

/-- Left Bayesian inverses are left $q$-a.e. unique (Section 3 remark). -/
theorem IsLeftBayesianInverse.ae_unique
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fL₁ fL₂ : Y ⟶ X}
    (h₁ : IsLeftBayesianInverse 𝒪 𝒞 p q f fL₁) (h₂ : IsLeftBayesianInverse 𝒪 𝒞 p q f fL₂) :
    IsLeftAEEquiv q fL₁ fL₂ :=
  h₁.isLeftBayesMap.ae_unique h₂.isLeftBayesMap

/-- Right Bayesian inverses are right $q$-a.e. unique (Section 3 remark). -/
theorem IsRightBayesianInverse.ae_unique
    {𝒪 : CategoryTheory.ObjectProperty C} {𝒞 : CategoryTheory.MorphismProperty C}
    {X Y : C} {p : 𝟙_ C ⟶ X} {q : 𝟙_ C ⟶ Y} {f : X ⟶ Y} {fR₁ fR₂ : Y ⟶ X}
    (h₁ : IsRightBayesianInverse 𝒪 𝒞 p q f fR₁) (h₂ : IsRightBayesianInverse 𝒪 𝒞 p q f fR₂) :
    IsRightAEEquiv q fR₁ fR₂ :=
  h₁.isRightBayesMap.ae_unique h₂.isRightBayesMap

/-- $Y$-conditionals are left $q$-a.e. unique (Section 3 remark). -/
theorem IsYConditional.ae_unique {X Y : C} {s : 𝟙_ C ⟶ X ⊗ Y} {c₁ c₂ : Y ⟶ X}
    (h₁ : IsYConditional s c₁) (h₂ : IsYConditional s c₂) :
    IsLeftAEEquiv (marginalY s) c₁ c₂ :=
  h₁.trans h₂.symm

/-- $X$-conditionals are right $p$-a.e. unique (Section 3 remark). -/
theorem IsXConditional.ae_unique {X Y : C} {s : 𝟙_ C ⟶ X ⊗ Y} {c₁ c₂ : X ⟶ Y}
    (h₁ : IsXConditional s c₁) (h₂ : IsXConditional s c₂) :
    IsRightAEEquiv (marginalX s) c₁ c₂ :=
  h₁.trans h₂.symm

/-! ### Section 4: Constructing Conditionals Using Bayes Maps (Theorem 4.1) -/

attribute [-instance] Comon.instComonObjTensorObj in
theorem copy_projY_projX (X Y : C) :
    Δ[X ⊗ Y] ≫ ((X ⊗ Y) ◁ projY X Y) ≫ (projX X Y ▷ Y) = 𝟙 (X ⊗ Y) := by
  have h1 : ((X ⊗ Y) ◁ projY X Y) ≫ (projX X Y ▷ Y) =
      ((𝟙 X ⊗ₘ ε[Y]) ⊗ₘ (ε[X] ⊗ₘ 𝟙 Y)) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) := by
    rw [← tensorHom_def', projX, projY, id_tensorHom, tensorHom_id, tensorHom_comp_tensorHom]
  have hμ : tensorμ X (𝟙_ C) (𝟙_ C) Y = 𝟙 ((X ⊗ 𝟙_ C) ⊗ (𝟙_ C ⊗ Y)) := by
    dsimp only [tensorμ]
    simp only [braiding_tensorUnit_left]
    monoidal
  have hcomp : (Δ[X] ⊗ₘ Δ[Y]) ≫ ((𝟙 X ⊗ₘ ε[X]) ⊗ₘ (ε[Y] ⊗ₘ 𝟙 Y)) =
      (ρ_ X).inv ⊗ₘ (λ_ Y).inv := by
    rw [tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id, comul_counit, counit_comul]
  rw [QuantumCDCategory.copy_tensor, Category.assoc, h1, ← Category.assoc (tensorμ X X Y Y),
    ← tensorμ_natural, hμ, Category.comp_id, ← Category.assoc (Δ[X] ⊗ₘ Δ[Y]), hcomp,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]

attribute [-instance] Comon.instComonObjTensorObj in
theorem copy_projX_projY (X Y : C) :
    Δ[X ⊗ Y] ≫ (projX X Y ▷ (X ⊗ Y)) ≫ (X ◁ projY X Y) = 𝟙 (X ⊗ Y) := by
  rw [← tensorHom_def, tensorHom_def']
  exact copy_projY_projX X Y

attribute [-instance] Comon.instComonObjTensorObj in
/-- **Theorem 4.1 (left half)** (`thm:conditionalsviaBayes`): if $L : Y \to X \otimes Y$ is a left
Bayes map for $(X \otimes Y, s) \xrightarrow{\pi_Y} (Y, q)$, then
$s|_Y := L \gg \pi_X : Y \to X$ is a $Y$-conditional of $s$. -/
theorem conditionalY_of_leftBayesMap {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (L : Y ⟶ X ⊗ Y)
    (hL : IsLeftBayesMap s (marginalY s) (projY X Y) L) :
    IsYConditional s (L ≫ projX X Y) := by
  unfold IsYConditional
  have hL' := congrArg (fun m => m ≫ (projX X Y ▷ Y)) hL
  rw [comp_whiskerRight, ← Category.assoc Δ[Y], ← Category.assoc (marginalY s), hL',
    Category.assoc, Category.assoc, copy_projY_projX, Category.comp_id]

attribute [-instance] Comon.instComonObjTensorObj in
/-- **Theorem 4.1 (right half)** (`thm:conditionalsviaBayes`): if $R : X \to X \otimes Y$ is a right
Bayes map for $(X \otimes Y, s) \xrightarrow{\pi_X} (X, p)$, then
$s|_X := R \gg \pi_Y : X \to Y$ is an $X$-conditional of $s$. -/
theorem conditionalX_of_rightBayesMap {X Y : C} (s : 𝟙_ C ⟶ X ⊗ Y) (R : X ⟶ X ⊗ Y)
    (hR : IsRightBayesMap s (marginalX s) (projX X Y) R) :
    IsXConditional s (R ≫ projY X Y) := by
  unfold IsXConditional
  have hR' := congrArg (fun m => m ≫ (X ◁ projY X Y)) hR
  rw [whiskerLeft_comp, ← Category.assoc Δ[X], ← Category.assoc (marginalX s), hR',
    Category.assoc, Category.assoc, copy_projX_projY, Category.comp_id]

end Categorical

section ClassicalMarkov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- In any classical Markov category viewed via `quantumMarkovCategoryOfMarkov`, left and right
Bayes maps coincide (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftBayesMap_iff_isRightBayesMap_of_markovCategory {X Y : C}
    (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X) :
    @IsLeftBayesMap C _ _ _ (quantumMarkovCategoryOfMarkov C) X Y p q f fB ↔
      @IsRightBayesMap C _ _ _ (quantumMarkovCategoryOfMarkov C) X Y p q f fB := by
  let _ : QuantumMarkovCategory.{v} C := quantumMarkovCategoryOfMarkov C
  exact isLeftBayesMap_iff_isRightBayesMap_of_isStarPreserving p q f fB
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard p)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard q)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard f)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard fB)

/-- In any classical Markov category viewed via `quantumMarkovCategoryOfMarkov`, left and right
$p$-a.e. equivalence coincide (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftAEEquiv_iff_isRightAEEquiv_of_markovCategory {X Y : C}
    (p : 𝟙_ C ⟶ X) (f g : X ⟶ Y) :
    @IsLeftAEEquiv C _ _ _ (quantumMarkovCategoryOfMarkov C) X Y p f g ↔
      @IsRightAEEquiv C _ _ _ (quantumMarkovCategoryOfMarkov C) X Y p f g := by
  let _ : QuantumMarkovCategory.{v} C := quantumMarkovCategoryOfMarkov C
  exact isLeftAEEquiv_iff_isRightAEEquiv_of_isStarPreserving p f g
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard p)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard f)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard g)

/-- In any classical Markov category viewed via `quantumMarkovCategoryOfMarkov`, left and right
Bayesian inverses coincide (Section 3 remark, `conditionals_arXiv_v3.tex:737`). -/
theorem isLeftBayesianInverse_iff_isRightBayesianInverse_of_markovCategory
    (𝒪 : CategoryTheory.ObjectProperty C) (𝒞 : CategoryTheory.MorphismProperty C)
    {X Y : C} (p : 𝟙_ C ⟶ X) (q : 𝟙_ C ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X) :
    @IsLeftBayesianInverse C _ _ _ (quantumMarkovCategoryOfMarkov C) 𝒪 𝒞 X Y p q f fB ↔
      @IsRightBayesianInverse C _ _ _ (quantumMarkovCategoryOfMarkov C) 𝒪 𝒞 X Y p q f fB := by
  let _ : QuantumMarkovCategory.{v} C := quantumMarkovCategoryOfMarkov C
  exact isLeftBayesianInverse_iff_isRightBayesianInverse_of_isStarPreserving 𝒪 𝒞 p q f fB
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard p)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard q)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard f)
    (isStarPreserving_of_quantumCDCategoryOfCopyDiscard fB)

end ClassicalMarkov

/-! ### Classical Bayes' Theorems in `FinStoch` (Theorems 3.7, 3.8, and Example 3.9) -/

namespace FinStochObj

attribute [local instance] quantumMarkovCategoryFinStochObj

/-- Left $p$-a.e. equivalence in $\mathbf{FinStoch}$ holds if and only if the kernels agree on the
support of $p$ (Section 3 remark, `conditionals_arXiv_v3.tex:903`). -/
theorem isLeftAEEquiv_iff_support {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (f g : X ⟶ Y) :
    IsLeftAEEquiv p f g ↔
      ∀ x : X.Carrier, p.kernel PUnit.unit x ≠ 0 →
        ∀ y : Y.Carrier, f.kernel x y = g.kernel x y := by
  have hker : ∀ (h : X ⟶ Y) (x : X.Carrier) (y : Y.Carrier),
      (p ≫ Δ[X] ≫ (h ▷ X)).kernel PUnit.unit (y, x) =
        p.kernel PUnit.unit x * h.kernel x y := by
    intro h x y
    simp [comp_kernel, ComonObj.comul, comulHom_kernel, whiskerRight_kernel, sum_tensorObj,
      ite_and]
  rw [IsLeftAEEquiv]
  constructor
  · intro h x hx y
    have hyx := congrArg (fun m : 𝟙_ FinStochObj.{u} ⟶ Y ⊗ X => m.kernel PUnit.unit (y, x)) h
    rw [hker f x y, hker g x y] at hyx
    exact mul_left_cancel₀ hx hyx
  · intro h
    ext ⟨⟩ ⟨y, x⟩
    rw [hker f x y, hker g x y]
    by_cases hx : p.kernel PUnit.unit x = 0
    · simp [hx]
    · rw [h x hx y]

/-- Right $p$-a.e. equivalence in $\mathbf{FinStoch}$ holds if and only if the kernels agree on the
support of $p$ (Section 3 remark, `conditionals_arXiv_v3.tex:903`). -/
theorem isRightAEEquiv_iff_support {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (f g : X ⟶ Y) :
    IsRightAEEquiv p f g ↔
      ∀ x : X.Carrier, p.kernel PUnit.unit x ≠ 0 → ∀ y : Y.Carrier, f.kernel x y = g.kernel x y :=
  (isLeftAEEquiv_iff_isRightAEEquiv_of_isCommComonObj p f g).symm.trans
    (isLeftAEEquiv_iff_support p f g)

/-- When a prior state $p : \{\bullet\} \to X$ in $\mathbf{FinStoch}$ has full support, left
$p$-a.e. equivalence reduces to equality of morphisms (Section 3 remark,
`conditionals_arXiv_v3.tex:903`). -/
theorem isLeftAEEquiv_iff_eq_of_support_univ {X Y : FinStochObj.{u}}
    (p : 𝟙_ FinStochObj.{u} ⟶ X) (hp : ∀ x : X.Carrier, p.kernel PUnit.unit x ≠ 0)
    (f g : X ⟶ Y) :
    IsLeftAEEquiv p f g ↔ f = g := by
  rw [isLeftAEEquiv_iff_support]
  exact ⟨fun h => hom_ext fun x y => h x (hp x) y, fun h x _ y => h ▸ rfl⟩

/-- When a prior state $p : \{\bullet\} \to X$ in $\mathbf{FinStoch}$ has full support, right
$p$-a.e. equivalence reduces to equality of morphisms (Section 3 remark,
`conditionals_arXiv_v3.tex:903`). -/
theorem isRightAEEquiv_iff_eq_of_support_univ {X Y : FinStochObj.{u}}
    (p : 𝟙_ FinStochObj.{u} ⟶ X) (hp : ∀ x : X.Carrier, p.kernel PUnit.unit x ≠ 0)
    (f g : X ⟶ Y) :
    IsRightAEEquiv p f g ↔ f = g :=
  (isLeftAEEquiv_iff_isRightAEEquiv_of_isCommComonObj p f g).symm.trans
    (isLeftAEEquiv_iff_eq_of_support_univ p hp f g)

/-- Explicit Bayesian inverse of a stochastic map $f : X \to Y$ with prior state
$p : \{\bullet\} \to X$ in $\mathbf{FinStoch}$ (Theorem 3.7):
$\overline{f}_{xy} = p_x f_{yx} / (p \gg f)_y$ when $(p \gg f)_y \ne 0$, and $p_x$ otherwise. -/
noncomputable def bayesInv {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X) (f : X ⟶ Y) :
    Y ⟶ X where
  kernel y x :=
    if (p ≫ f).kernel PUnit.unit y = 0 then
      p.kernel PUnit.unit x
    else
      p.kernel PUnit.unit x * f.kernel x y / (p ≫ f).kernel PUnit.unit y
  nonneg y x := by
    split_ifs
    · exact p.nonneg PUnit.unit x
    · exact div_nonneg (mul_nonneg (p.nonneg PUnit.unit x) (f.nonneg x y))
        ((p ≫ f).nonneg PUnit.unit y)
  sum_one y := by
    by_cases hy : (p ≫ f).kernel PUnit.unit y = 0
    · simp [hy, p.sum_one]
    · simp only [hy, ↓reduceIte, ← Finset.sum_div]
      exact div_self hy

theorem bayesInv_isLeftBayesMap {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (q : 𝟙_ FinStochObj.{u} ⟶ Y) (f : X ⟶ Y) (hpq : IsStatePreserving p q f) :
    IsLeftBayesMap p q f (bayesInv p f) := by
  unfold IsLeftBayesMap
  ext ⟨⟩ ⟨x, y⟩
  suffices hgoal :
      q.kernel PUnit.unit y * (bayesInv p f).kernel y x =
      p.kernel PUnit.unit x * f.kernel x y by
    simpa [comp_kernel, ComonObj.comul, comulHom_kernel, whiskerRight_kernel,
      whiskerLeft_kernel, sum_tensorObj, ite_and] using hgoal
  have hq : q.kernel PUnit.unit y = (p ≫ f).kernel PUnit.unit y := by
    rw [← hpq]
  simp only [bayesInv]
  split_ifs with h0
  · rw [hq, h0, zero_mul]
    have hsum : ∑ x' : X.Carrier, p.kernel PUnit.unit x' * f.kernel x' y = 0 := by
      simpa only [comp_kernel] using h0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
      mul_nonneg (p.nonneg PUnit.unit x') (f.nonneg x' y)).mp hsum
    exact (hzero x (Finset.mem_univ x)).symm
  · rw [hq]
    exact mul_div_cancel₀ _ h0

/-- **Theorem 3.7** (`thm:BayesInversion`): every state-preserving stochastic map
$(X, p) \xrightarrow{f} (Y, q)$ in $\mathbf{FinStoch}$ admits a (necessarily a.e. unique)
Bayesian inverse. -/
theorem finStoch_bayesInversion {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (q : 𝟙_ FinStochObj.{u} ⟶ Y) (f : X ⟶ Y) (hpq : IsStatePreserving p q f) :
    ∃ fB : Y ⟶ X,
      IsLeftBayesMap p q f fB ∧
      IsRightBayesMap p q f fB ∧
      ∀ gB : Y ⟶ X, IsLeftBayesMap p q f gB → IsLeftAEEquiv q fB gB := by
  have hL := bayesInv_isLeftBayesMap p q f hpq
  exact ⟨bayesInv p f, hL,
    (isLeftBayesMap_iff_isRightBayesMap_of_isCommComonObj p q f (bayesInv p f)).mp hL,
    fun gB hgB => hL.ae_unique hgB⟩

/-- **Theorem 3.8** (`thm:BayesConditional`): every joint state $s : \{\bullet\} \to X \otimes Y$
in $\mathbf{FinStoch}$ admits both (necessarily a.e. unique) $X$ and $Y$ conditionals, obtained
from Theorem 3.7 and Theorem 4.1. -/
theorem finStoch_bayesConditional {X Y : FinStochObj.{u}} (s : 𝟙_ FinStochObj.{u} ⟶ X ⊗ Y) :
    (∃ sY : Y ⟶ X, IsYConditional s sY ∧
      ∀ cY : Y ⟶ X, IsYConditional s cY → IsLeftAEEquiv (marginalY s) sY cY) ∧
    (∃ sX : X ⟶ Y, IsXConditional s sX ∧
      ∀ cX : X ⟶ Y, IsXConditional s cX → IsRightAEEquiv (marginalX s) sX cX) := by
  obtain ⟨L, hL, _, _⟩ := finStoch_bayesInversion s (marginalY s) (projY X Y) rfl
  obtain ⟨R, _, hR, _⟩ := finStoch_bayesInversion s (marginalX s) (projX X Y) rfl
  refine ⟨⟨L ≫ projX X Y, conditionalY_of_leftBayesMap s L hL, fun cY hcY =>
    IsYConditional.ae_unique (conditionalY_of_leftBayesMap s L hL) hcY⟩,
    ⟨R ≫ projY X Y, conditionalX_of_rightBayesMap s R hR, fun cX hcX =>
    IsXConditional.ae_unique (conditionalX_of_rightBayesMap s R hR) hcX⟩⟩

/-- **Example 3.9 (Eq. 3.10, left)** (`conditionals_arXiv_v3.tex:917-929`): pointwise equation
$p(x \mid y) p(y) = p(y \mid x) p(x)$ for any Bayesian inverse in $\mathbf{FinStoch}$. -/
theorem bayesInversion_kernel_eq {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (q : 𝟙_ FinStochObj.{u} ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X)
    (hL : IsLeftBayesMap p q f fB) (x : X.Carrier) (y : Y.Carrier) :
    q.kernel PUnit.unit y * fB.kernel y x = p.kernel PUnit.unit x * f.kernel x y := by
  have hxy := congrArg (fun m : 𝟙_ FinStochObj.{u} ⟶ X ⊗ Y => m.kernel PUnit.unit (x, y)) hL
  simpa [comp_kernel, ComonObj.comul, comulHom_kernel, whiskerRight_kernel,
    whiskerLeft_kernel, sum_tensorObj, ite_and] using hxy

/-- Right Bayes map version of `bayesInversion_kernel_eq` (Example 3.9, Eq. 3.10). -/
theorem bayesInversion_kernel_eq_of_right {X Y : FinStochObj.{u}} (p : 𝟙_ FinStochObj.{u} ⟶ X)
    (q : 𝟙_ FinStochObj.{u} ⟶ Y) (f : X ⟶ Y) (fB : Y ⟶ X)
    (hR : IsRightBayesMap p q f fB) (x : X.Carrier) (y : Y.Carrier) :
    q.kernel PUnit.unit y * fB.kernel y x = p.kernel PUnit.unit x * f.kernel x y :=
  bayesInversion_kernel_eq p q f fB
    ((isLeftBayesMap_iff_isRightBayesMap_of_isCommComonObj p q f fB).mpr hR) x y

/-- **Example 3.9 (Eq. 3.10, right)** (`conditionals_arXiv_v3.tex:917-929`): pointwise equation
$p(x \mid y) p(y) = p(x, y) = p(y \mid x) p(x)$ for $Y$ and $X$ conditionals in
$\mathbf{FinStoch}$. -/
theorem conditional_kernel_eq {X Y : FinStochObj.{u}} (s : 𝟙_ FinStochObj.{u} ⟶ X ⊗ Y)
    (sY : Y ⟶ X) (sX : X ⟶ Y) (hY : IsYConditional s sY) (hX : IsXConditional s sX)
    (x : X.Carrier) (y : Y.Carrier) :
    (marginalY s).kernel PUnit.unit y * sY.kernel y x = s.kernel PUnit.unit (x, y) ∧
      s.kernel PUnit.unit (x, y) = (marginalX s).kernel PUnit.unit x * sX.kernel x y := by
  have hYxy := congrArg (fun m : 𝟙_ FinStochObj.{u} ⟶ X ⊗ Y => m.kernel PUnit.unit (x, y)) hY
  have hXxy := congrArg (fun m : 𝟙_ FinStochObj.{u} ⟶ X ⊗ Y => m.kernel PUnit.unit (x, y)) hX
  constructor
  · simpa [comp_kernel, ComonObj.comul, comulHom_kernel, whiskerRight_kernel, sum_tensorObj,
      ite_and] using hYxy
  · simpa [comp_kernel, ComonObj.comul, comulHom_kernel, whiskerLeft_kernel, sum_tensorObj,
      ite_and] using hXxy.symm

end FinStochObj

/-- Concrete non-degenerate Bayes and conditional witness in $\mathbf{FinStoch}$ on `Bool`
with prior `p = (2/5, 3/5)` and channel `false ↦ (1/3, 2/3)`, `true ↦ (3/4, 1/4)`,
demonstrating `IsStatePreserving`, `IsLeftBayesMap`, `IsRightBayesMap`,
`IsLeftBayesianInverse`, and explicit Bayes conditionals. -/
theorem finStoch_bayes_witness :
    let X : FinStochObj.{0} := ⟨Bool⟩
    let p : 𝟙_ FinStochObj.{0} ⟶ X :=
      { kernel := fun _ x => if x then (3 / 5 : ℝ) else (2 / 5 : ℝ)
        nonneg := fun _ x => by cases x <;> norm_num
        sum_one := fun _ => by change ∑ x : Bool, _ = 1; rw [Fintype.sum_bool]; norm_num }
    let f : X ⟶ X :=
      { kernel := fun x y =>
          match x, y with
          | false, false => 1 / 3
          | false, true => 2 / 3
          | true, false => 3 / 4
          | true, true => 1 / 4
        nonneg := fun x y => by cases x <;> cases y <;> norm_num
        sum_one := fun x => by
          change ∑ y : Bool, _ = 1
          rw [Fintype.sum_bool]
          cases x <;> norm_num }
    let q : 𝟙_ FinStochObj.{0} ⟶ X :=
      { kernel := fun _ y => if y then (25 / 60 : ℝ) else (35 / 60 : ℝ)
        nonneg := fun _ y => by cases y <;> norm_num
        sum_one := fun _ => by change ∑ y : Bool, _ = 1; rw [Fintype.sum_bool]; norm_num }
    let fB : X ⟶ X :=
      { kernel := fun y x =>
          match y, x with
          | false, false => 8 / 35
          | false, true => 27 / 35
          | true, false => 16 / 25
          | true, true => 9 / 25
        nonneg := fun y x => by cases y <;> cases x <;> norm_num
        sum_one := fun y => by
          change ∑ x : Bool, _ = 1
          rw [Fintype.sum_bool]
          cases y <;> norm_num }
    let s : 𝟙_ FinStochObj.{0} ⟶ X ⊗ X :=
      { kernel := fun _ xy => p.kernel PUnit.unit xy.1 * f.kernel xy.1 xy.2
        nonneg := fun _ xy => mul_nonneg (p.nonneg PUnit.unit xy.1) (f.nonneg xy.1 xy.2)
        sum_one := fun _ => by
          change ∑ xy : Bool × Bool, p.kernel PUnit.unit xy.1 * f.kernel xy.1 xy.2 = 1
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool]
          dsimp [p, f]
          norm_num }
    let _ : QuantumMarkovCategory FinStochObj.{0} := FinStochObj.quantumMarkovCategoryFinStochObj
    IsStatePreserving p q f ∧
      IsLeftBayesMap p q f fB ∧
      IsRightBayesMap p q f fB ∧
      IsLeftBayesianInverse (⊤ : CategoryTheory.ObjectProperty _)
        (⊤ : CategoryTheory.MorphismProperty _) p q f fB ∧
      IsYConditional s fB ∧
      IsXConditional s f := by
  intro X p f q fB s
  let _ : QuantumMarkovCategory FinStochObj.{0} := FinStochObj.quantumMarkovCategoryFinStochObj
  have hpq : IsStatePreserving p q f := by
    unfold IsStatePreserving
    ext ⟨⟩ y
    change ∑ x : Bool, p.kernel PUnit.unit x * f.kernel x y = q.kernel PUnit.unit y
    rw [Fintype.sum_bool]
    cases y <;> (dsimp [p, f, q]; norm_num)
  have hL : IsLeftBayesMap p q f fB := by
    unfold IsLeftBayesMap
    ext ⟨⟩ ⟨x, y⟩
    have hmul : q.kernel PUnit.unit y * fB.kernel y x = p.kernel PUnit.unit x * f.kernel x y := by
      cases x <;> cases y <;> (dsimp [p, f, q, fB]; norm_num)
    have h1 : (q ≫ Δ[X] ≫ (fB ▷ X)).kernel PUnit.unit (x, y) =
        q.kernel PUnit.unit y * fB.kernel y x := by
      simp [FinStochObj.comp_kernel, ComonObj.comul, FinStochObj.comulHom_kernel,
        FinStochObj.whiskerRight_kernel, FinStochObj.sum_tensorObj, ite_and]
    have h2 : (p ≫ Δ[X] ≫ (X ◁ f)).kernel PUnit.unit (x, y) =
        p.kernel PUnit.unit x * f.kernel x y := by
      simp [FinStochObj.comp_kernel, ComonObj.comul, FinStochObj.comulHom_kernel,
        FinStochObj.whiskerLeft_kernel, FinStochObj.sum_tensorObj, ite_and]
    exact h1.trans (hmul.trans h2.symm)
  have hR : IsRightBayesMap p q f fB :=
    (isLeftBayesMap_iff_isRightBayesMap_of_isCommComonObj p q f fB).mp hL
  have hmargY : marginalY s = q := by
    ext ⟨⟩ y
    change ∑ xy : Bool × Bool,
        s.kernel PUnit.unit xy *
          ∑ z : PUnit × Bool,
            ((if PUnit.unit = z.1 then 1 else 0) * (if xy.2 = z.2 then 1 else 0)) *
              (if z.2 = y then 1 else 0) =
      q.kernel PUnit.unit y
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases y <;> (dsimp [s, p, f, q]; norm_num)
  have hmargX : marginalX s = p := by
    ext ⟨⟩ x
    change ∑ xy : Bool × Bool,
        s.kernel PUnit.unit xy *
          ∑ z : Bool × PUnit,
            ((if xy.1 = z.1 then 1 else 0) * (if PUnit.unit = z.2 then 1 else 0)) *
              (if z.1 = x then 1 else 0) =
      p.kernel PUnit.unit x
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases x <;> (dsimp [s, p, f]; norm_num)
  have hY : IsYConditional s fB := by
    unfold IsYConditional
    rw [hmargY]
    ext ⟨⟩ ⟨x, y⟩
    have hmul : q.kernel PUnit.unit y * fB.kernel y x = s.kernel PUnit.unit (x, y) := by
      cases x <;> cases y <;> (dsimp [s, p, f, q, fB]; norm_num)
    have h1 : (q ≫ Δ[X] ≫ (fB ▷ X)).kernel PUnit.unit (x, y) =
        q.kernel PUnit.unit y * fB.kernel y x := by
      simp [FinStochObj.comp_kernel, ComonObj.comul, FinStochObj.comulHom_kernel,
        FinStochObj.whiskerRight_kernel, FinStochObj.sum_tensorObj, ite_and]
    exact h1.trans hmul
  have hX : IsXConditional s f := by
    unfold IsXConditional
    rw [hmargX]
    ext ⟨⟩ ⟨x, y⟩
    have hmul : p.kernel PUnit.unit x * f.kernel x y = s.kernel PUnit.unit (x, y) := by
      dsimp [s]
    have h1 : (p ≫ Δ[X] ≫ (X ◁ f)).kernel PUnit.unit (x, y) =
        p.kernel PUnit.unit x * f.kernel x y := by
      simp [FinStochObj.comp_kernel, ComonObj.comul, FinStochObj.comulHom_kernel,
        FinStochObj.whiskerLeft_kernel, FinStochObj.sum_tensorObj, ite_and]
    exact h1.trans hmul
  exact ⟨hpq, hL, hR, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hL⟩, hY, hX⟩

end Papers.arxiv_2102_01529
