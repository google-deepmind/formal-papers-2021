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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.CategoryTheory.CopyDiscardCategory.Basic
public import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real

/-!
# Quantum CD and Markov Categories

This module formalizes Section 2 of Arthur J. Parzygnat, *Conditional Distributions for Quantum
Systems* (`arXiv:2102.01529v3`).

## Main declarations

* `Z2GradedSymmetricMonoidalCategory` — $\mathbb{Z}_2$-graded symmetric monoidal category whose
  even subcategory is a symmetric monoidal category and whose odd morphisms compose and tensor
  compatibly.
* `QuantumCDCategory`, `QuantumMarkovCategory` — quantum copy-discard and Markov categories
  (Definition 2.5), equipping each object with even discard `ε[X]`, even copy `Δ[X]`, and odd
  involution `starObj X` satisfying twisted cocommutativity, involutivity, monoidality, and
  discard invariance.
* `isStarPreserving_of_quantumCDCategoryOfCopyDiscard` — every morphism in a classical CD category
  viewed as a quantum CD category is $*$-preserving (Section 3).
* `FinStochObj` — concrete instance of the classical Markov category $\mathbf{FinStoch}$
  (Example 2.4), including determinism of functions (`FinStochObj.deterministic_ofFun`) and a
  concrete non-deterministic channel witness (`finStoch_quantumMarkov_witness`).

## Source correspondence

* Definition 2.1 (`eq:MarkovCatA`, `eq:MarkovCatB`, Eqs. 2.2–2.3):
  `CategoryTheory.CopyDiscardCategory`, `CategoryTheory.MarkovCategory`
* Example 2.4: `FinStochObj`, `instMarkovCategoryFinStochObj`, `FinStochObj.deterministic_ofFun`,
  `finStoch_quantumMarkov_witness`
* Definition 2.5 (Eq. 2.6): `Z2GradedSymmetricMonoidalCategory`, `QuantumCDCategory`,
  `QuantumMarkovCategory`, `IsStarPreserving`
* Section 3 (trivial grading remark): `isStarPreserving_of_quantumCDCategoryOfCopyDiscard`
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj

universe v u

/-- A $\mathbb{Z}_2$-graded symmetric monoidal category whose even morphisms form a symmetric
monoidal category `C` and whose odd morphisms `OddHom X Y` compose with even and odd morphisms
and admit a monoidal tensor product on pairs of odd morphisms. -/
class Z2GradedSymmetricMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] where
  /-- Odd morphisms from `X` to `Y`. -/
  OddHom : C → C → Type v
  /-- Pre-composition of an odd morphism with an even morphism. -/
  compEvenOdd {X Y Z : C} : (X ⟶ Y) → OddHom Y Z → OddHom X Z
  /-- Post-composition of an odd morphism with an even morphism. -/
  compOddEven {X Y Z : C} : OddHom X Y → (Y ⟶ Z) → OddHom X Z
  /-- Composition of two odd morphisms produces an even morphism. -/
  compOddOdd {X Y Z : C} : OddHom X Y → OddHom Y Z → (X ⟶ Z)
  /-- Tensor product of two odd morphisms produces an odd morphism. -/
  tensorOdd {X₁ Y₁ X₂ Y₂ : C} : OddHom X₁ Y₁ → OddHom X₂ Y₂ → OddHom (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)
  id_compEvenOdd {X Y : C} (f : OddHom X Y) : compEvenOdd (𝟙 X) f = f := by cat_disch
  compOddEven_id {X Y : C} (f : OddHom X Y) : compOddEven f (𝟙 Y) = f := by cat_disch
  compEvenOdd_assoc {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : OddHom Y Z) :
      compEvenOdd (f ≫ g) h = compEvenOdd f (compEvenOdd g h) := by cat_disch
  compOddEven_assoc {W X Y Z : C} (f : OddHom W X) (g : X ⟶ Y) (h : Y ⟶ Z) :
      compOddEven (compOddEven f g) h = compOddEven f (g ≫ h) := by cat_disch
  compEvenOdd_compOddEven {W X Y Z : C} (f : W ⟶ X) (g : OddHom X Y) (h : Y ⟶ Z) :
      compOddEven (compEvenOdd f g) h = compEvenOdd f (compOddEven g h) := by cat_disch
  compOddOdd_assoc_left {W X Y Z : C} (f : OddHom W X) (g : OddHom X Y) (h : Y ⟶ Z) :
      compOddOdd f g ≫ h = compOddOdd f (compOddEven g h) := by cat_disch
  compOddOdd_assoc_right {W X Y Z : C} (f : W ⟶ X) (g : OddHom X Y) (h : OddHom Y Z) :
      f ≫ compOddOdd g h = compOddOdd (compEvenOdd f g) h := by cat_disch
  compOddOdd_assoc_mid {W X Y Z : C} (f : OddHom W X) (g : X ⟶ Y) (h : OddHom Y Z) :
      compOddOdd (compOddEven f g) h = compOddOdd f (compEvenOdd g h) := by cat_disch
  compOddOdd_compEvenOdd {W X Y Z : C} (f : OddHom W X) (g : OddHom X Y) (h : OddHom Y Z) :
      compEvenOdd (compOddOdd f g) h = compOddEven f (compOddOdd g h) := by cat_disch
  tensorOdd_compOddOdd {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : OddHom X₁ Y₁) (g₁ : OddHom Y₁ Z₁)
      (f₂ : OddHom X₂ Y₂) (g₂ : OddHom Y₂ Z₂) :
      compOddOdd (tensorOdd f₁ f₂) (tensorOdd g₁ g₂) =
        compOddOdd f₁ g₁ ⊗ₘ compOddOdd f₂ g₂ := by cat_disch
  compEvenOdd_tensor {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
      (g₁ : OddHom Y₁ Z₁) (g₂ : OddHom Y₂ Z₂) :
      compEvenOdd (f₁ ⊗ₘ f₂) (tensorOdd g₁ g₂) =
        tensorOdd (compEvenOdd f₁ g₁) (compEvenOdd f₂ g₂) := by cat_disch
  compOddEven_tensor {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : OddHom X₁ Y₁) (f₂ : OddHom X₂ Y₂)
      (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
      compOddEven (tensorOdd f₁ f₂) (g₁ ⊗ₘ g₂) =
        tensorOdd (compOddEven f₁ g₁) (compOddEven f₂ g₂) := by cat_disch
  braiding_naturality_odd {X₁ Y₁ X₂ Y₂ : C} (f₁ : OddHom X₁ Y₁) (f₂ : OddHom X₂ Y₂) :
      compOddEven (tensorOdd f₁ f₂) (β_ Y₁ Y₂).hom =
        compEvenOdd (β_ X₁ X₂).hom (tensorOdd f₂ f₁) := by cat_disch
  associator_naturality_odd {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
      (f₁ : OddHom X₁ Y₁) (f₂ : OddHom X₂ Y₂) (f₃ : OddHom X₃ Y₃) :
      compOddEven (tensorOdd (tensorOdd f₁ f₂) f₃) (α_ Y₁ Y₂ Y₃).hom =
        compEvenOdd (α_ X₁ X₂ X₃).hom (tensorOdd f₁ (tensorOdd f₂ f₃)) := by cat_disch

/-- A quantum copy-discard (CD) category (Definition 2.5): a $\mathbb{Z}_2$-graded symmetric
monoidal category where every object has an even comonoid structure `(Δ[X], ε[X])` compatible
with tensor products and an odd involution `starObj X` satisfying Eq. (2.6). -/
class QuantumCDCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] extends Z2GradedSymmetricMonoidalCategory.{v} C where
  /-- Every object has an even comonoid structure. -/
  [comonObj : (X : C) → ComonObj X]
  /-- Copy distributes over tensor products. -/
  copy_tensor (X Y : C) : Δ[X ⊗ Y] = (Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y := by cat_disch
  /-- Discard distributes over tensor products. -/
  discard_tensor (X Y : C) : ε[X ⊗ Y] = (ε[X] ⊗ₘ ε[Y]) ≫ (λ_ (𝟙_ C)).hom := by cat_disch
  /-- Copy on the monoidal unit. -/
  copy_unit : Δ[𝟙_ C] = (λ_ (𝟙_ C)).inv := by cat_disch
  /-- Discard on the monoidal unit. -/
  discard_unit : ε[𝟙_ C] = 𝟙 (𝟙_ C) := by cat_disch
  /-- Odd involution `*` on each object. -/
  starObj (X : C) : OddHom X X
  /-- Twisted cocommutativity: `β_{X,X} ∘ (*_X ⊗ *_X) ∘ Δ_X = Δ_X ∘ *_X`. -/
  star_comul (X : C) :
      compOddEven (compEvenOdd Δ[X] (tensorOdd (starObj X) (starObj X))) (β_ X X).hom =
        compOddEven (starObj X) Δ[X]
  /-- Involutivity: `*_X ∘ *_X = id_X`. -/
  star_involutive (X : C) : compOddOdd (starObj X) (starObj X) = 𝟙 X
  /-- Monoidality of `*`: `*_{X ⊗ Y} = *_X ⊗ *_Y`. -/
  star_tensor (X Y : C) : starObj (X ⊗ Y) = tensorOdd (starObj X) (starObj Y)
  /-- Discard commutes with `*`: `!_X ∘ *_X = *_I ∘ !_X`. -/
  star_discard (X : C) :
      compOddEven (starObj X) ε[X] = compEvenOdd ε[X] (starObj (𝟙_ C))

/-- Scoped `ComonObj` instance on objects of a `QuantumCDCategory`. -/
@[instance_reducible] scoped instance instComonObj {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [SymmetricCategory.{v} C] [QuantumCDCategory.{v} C] (X : C) :
    ComonObj X :=
  QuantumCDCategory.comonObj X

/-- A quantum Markov category (Definition 2.5): a quantum CD category in which every even
morphism is unital (`f ≫ ε[Y] = ε[X]`). -/
class QuantumMarkovCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] extends QuantumCDCategory.{v} C where
  /-- Every even morphism is unital with respect to the discarder. -/
  discard_natural {X Y : C} (f : X ⟶ Y) : f ≫ ε[Y] = ε[X]

attribute [reassoc (attr := simp)] QuantumMarkovCategory.discard_natural

/-- An even morphism `f : X ⟶ Y` in a quantum CD category is `*`-preserving iff
`f ≫ *_Y = *_X ≫ f` (Definition 2.5). -/
def IsStarPreserving {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [QuantumCDCategory.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  Z2GradedSymmetricMonoidalCategory.compEvenOdd f (QuantumCDCategory.starObj Y) =
    Z2GradedSymmetricMonoidalCategory.compOddEven (QuantumCDCategory.starObj X) f

theorem isStarPreserving_def {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [QuantumCDCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    IsStarPreserving f =
      (Z2GradedSymmetricMonoidalCategory.compEvenOdd f (QuantumCDCategory.starObj Y) =
        Z2GradedSymmetricMonoidalCategory.compOddEven (QuantumCDCategory.starObj X) f) :=
  rfl

/-- Every classical CD category (`CategoryTheory.CopyDiscardCategory`) forms a quantum CD
category with trivial odd grading (`OddHom X Y := X ⟶ Y`) and `starObj X := 𝟙 X`. -/
@[instance_reducible]
def quantumCDCategoryOfCopyDiscard (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] : QuantumCDCategory.{v} C where
  OddHom X Y := X ⟶ Y
  compEvenOdd f g := f ≫ g
  compOddEven f g := f ≫ g
  compOddOdd f g := f ≫ g
  tensorOdd f₁ f₂ := f₁ ⊗ₘ f₂
  compOddOdd_compEvenOdd _ _ _ := Category.assoc _ _ _
  tensorOdd_compOddOdd _ _ _ _ := tensorHom_comp_tensorHom _ _ _ _
  compEvenOdd_tensor _ _ _ _ := tensorHom_comp_tensorHom _ _ _ _
  compOddEven_tensor _ _ _ _ := tensorHom_comp_tensorHom _ _ _ _
  braiding_naturality_odd f₁ f₂ := braiding_naturality f₁ f₂
  associator_naturality_odd f₁ f₂ f₃ := associator_naturality f₁ f₂ f₃
  comonObj := CopyDiscardCategory.comonObj
  copy_tensor := CopyDiscardCategory.copy_tensor
  discard_tensor := CopyDiscardCategory.discard_tensor
  copy_unit := CopyDiscardCategory.copy_unit
  discard_unit := CopyDiscardCategory.discard_unit
  starObj X := 𝟙 X
  star_comul X := by simp
  star_involutive X := Category.id_comp (𝟙 X)
  star_tensor X Y := (id_tensorHom_id X Y).symm
  star_discard X := by simp

/-- Every morphism in a classical CD category viewed as a quantum CD category via
`quantumCDCategoryOfCopyDiscard` is `*`-preserving (Section 3). -/
theorem isStarPreserving_of_quantumCDCategoryOfCopyDiscard {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    @IsStarPreserving C _ _ _ (quantumCDCategoryOfCopyDiscard C) X Y f := by
  change f ≫ 𝟙 Y = 𝟙 X ≫ f
  simp

/-- Every classical Markov category (`CategoryTheory.MarkovCategory`) forms a quantum Markov
category with trivial involution `starObj X := 𝟙 X`. -/
@[instance_reducible]
def quantumMarkovCategoryOfMarkov (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] : QuantumMarkovCategory.{v} C where
  toQuantumCDCategory := quantumCDCategoryOfCopyDiscard C
  discard_natural := MarkovCategory.discard_natural

/-! ### Example 2.4: The classical Markov category `FinStoch` -/

/-- Objects of $\mathbf{FinStoch}$ (Example 2.4): finite types. -/
structure FinStochObj : Type (u + 1) where
  /-- Underlying carrier type. -/
  Carrier : Type u
  /-- `Fintype` instance on `Carrier`. -/
  [fintype : Fintype Carrier]
  /-- `DecidableEq` instance on `Carrier`. -/
  [decidableEq : DecidableEq Carrier]

/-- Scoped `Fintype` instance on `X.Carrier`. -/
scoped instance instFintypeCarrier (X : FinStochObj.{u}) : Fintype X.Carrier :=
  X.fintype

/-- Scoped `DecidableEq` instance on `X.Carrier`. -/
scoped instance instDecidableEqCarrier (X : FinStochObj.{u}) : DecidableEq X.Carrier :=
  X.decidableEq

/-- Stochastic maps / Markov kernels between finite sets (Example 2.4): `kernel x y` is the
transition probability $f_{yx} = P(Y = y \mid X = x)$. -/
@[ext]
structure FinStochHom (X Y : FinStochObj.{u}) : Type u where
  /-- Transition probabilities `kernel x y`. -/
  kernel : X.Carrier → Y.Carrier → ℝ
  nonneg : ∀ x y, 0 ≤ kernel x y
  sum_one : ∀ x, ∑ y : Y.Carrier, kernel x y = 1

namespace FinStochObj

/-- Identity stochastic map `δ_{x, x'}`. -/
def idHom (X : FinStochObj.{u}) : FinStochHom X X where
  kernel x x' := if x = x' then 1 else 0
  nonneg x x' := by split_ifs <;> norm_num
  sum_one x := by simp

/-- Chapman–Kolmogorov composition of stochastic maps: `(g ∘ f)_{zx} = ∑_y g_{zy} f_{yx}`. -/
def compHom {X Y Z : FinStochObj.{u}} (f : FinStochHom X Y) (g : FinStochHom Y Z) :
    FinStochHom X Z where
  kernel x z := ∑ y : Y.Carrier, f.kernel x y * g.kernel y z
  nonneg x z := Finset.sum_nonneg fun y _ => mul_nonneg (f.nonneg x y) (g.nonneg y z)
  sum_one x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, g.sum_one, mul_one, f.sum_one]

instance : Category.{u, u + 1} FinStochObj.{u} where
  Hom := FinStochHom
  id := idHom
  comp := compHom
  id_comp f := by
    ext x y
    simp [idHom, compHom]
  comp_id f := by
    ext x y
    simp [idHom, compHom]
  assoc f g h := by
    ext x w
    simp only [compHom, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring

@[ext]
theorem hom_ext {X Y : FinStochObj.{u}} {f g : X ⟶ Y}
    (h : ∀ x y, f.kernel x y = g.kernel x y) : f = g :=
  FinStochHom.ext (funext fun x => funext fun y => h x y)

@[simp]
theorem id_kernel (X : FinStochObj.{u}) (x x' : X.Carrier) :
    (𝟙 X : X ⟶ X).kernel x x' = if x = x' then 1 else 0 :=
  rfl

@[simp]
theorem comp_kernel {X Y Z : FinStochObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.Carrier) (z : Z.Carrier) :
    (f ≫ g).kernel x z = ∑ y : Y.Carrier, f.kernel x y * g.kernel y z :=
  rfl

/-- Tensor product of objects in $\mathbf{FinStoch}$ is Cartesian product. -/
@[reducible]
def tensorObj (X Y : FinStochObj.{u}) : FinStochObj.{u} where
  Carrier := X.Carrier × Y.Carrier

/-- Tensor unit in $\mathbf{FinStoch}$ is the singleton type `PUnit`. -/
@[reducible]
def unitObj : FinStochObj.{u} where
  Carrier := PUnit.{u + 1}

/-- Tensor product of stochastic maps: `(f ⊗ f')((x, x'), (y, y')) = f(x, y) f'(x', y')`. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : FinStochObj.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ where
  kernel p q := f.kernel p.1 q.1 * g.kernel p.2 q.2
  nonneg p q := mul_nonneg (f.nonneg p.1 q.1) (g.nonneg p.2 q.2)
  sum_one p := by
    change ∑ q : Y₁.Carrier × Y₂.Carrier, f.kernel p.1 q.1 * g.kernel p.2 q.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, g.sum_one, mul_one, f.sum_one]

/-- Deterministic stochastic map induced by a function `φ : X → Y`. -/
def ofFun {X Y : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier) : X ⟶ Y where
  kernel x y := if φ x = y then 1 else 0
  nonneg x y := by split_ifs <;> norm_num
  sum_one x := by simp

@[simp]
theorem ofFun_kernel {X Y : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier)
    (x : X.Carrier) (y : Y.Carrier) :
    (ofFun φ).kernel x y = if φ x = y then 1 else 0 :=
  rfl

/-- Every deterministic stochastic map induced by a function has `{0, 1}`-valued kernel
(Example 2.4). -/
theorem ofFun_kernel_zero_or_one {X Y : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier)
    (x : X.Carrier) (y : Y.Carrier) :
    (ofFun φ).kernel x y = 0 ∨ (ofFun φ).kernel x y = 1 := by
  simp only [ofFun_kernel]
  split_ifs <;> simp

theorem ofFun_comp_ofFun {X Y Z : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier)
    (ψ : Y.Carrier → Z.Carrier) :
    (ofFun φ ≫ ofFun ψ : FinStochHom X Z) = ofFun (ψ ∘ φ) := by
  ext x z
  simp only [comp_kernel, ofFun_kernel]
  rw [Finset.sum_eq_single (φ x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem ofFun_id (X : FinStochObj.{u}) :
    (ofFun (fun x : X.Carrier => x) : FinStochHom X X) = 𝟙 X := by
  ext x y
  rfl

instance : MonoidalCategoryStruct FinStochObj.{u} where
  tensorObj := tensorObj
  whiskerLeft X {_ _} g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unitObj
  associator X Y Z :=
    { hom := ofFun (fun p : (X.Carrier × Y.Carrier) × Z.Carrier => (p.1.1, (p.1.2, p.2)))
      inv := ofFun (fun p : X.Carrier × (Y.Carrier × Z.Carrier) => ((p.1, p.2.1), p.2.2))
      hom_inv_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _)
      inv_hom_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _) }
  leftUnitor X :=
    { hom := ofFun (fun p : PUnit × X.Carrier => p.2)
      inv := ofFun (fun x : X.Carrier => (PUnit.unit, x))
      hom_inv_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _)
      inv_hom_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _) }
  rightUnitor X :=
    { hom := ofFun (fun p : X.Carrier × PUnit => p.1)
      inv := ofFun (fun x : X.Carrier => (x, PUnit.unit))
      hom_inv_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _)
      inv_hom_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _) }

@[simp]
theorem tensorHom_kernel {X₁ Y₁ X₂ Y₂ : FinStochObj.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁.Carrier × X₂.Carrier) (q : Y₁.Carrier × Y₂.Carrier) :
    (f ⊗ₘ g).kernel p q = f.kernel p.1 q.1 * g.kernel p.2 q.2 :=
  rfl

@[simp]
theorem whiskerLeft_kernel (X : FinStochObj.{u}) {Y Z : FinStochObj.{u}} (f : Y ⟶ Z)
    (p : X.Carrier × Y.Carrier) (q : X.Carrier × Z.Carrier) :
    (X ◁ f).kernel p q = (if p.1 = q.1 then 1 else 0) * f.kernel p.2 q.2 :=
  rfl

@[simp]
theorem whiskerRight_kernel {X Y : FinStochObj.{u}} (f : X ⟶ Y) (Z : FinStochObj.{u})
    (p : X.Carrier × Z.Carrier) (q : Y.Carrier × Z.Carrier) :
    (f ▷ Z).kernel p q = f.kernel p.1 q.1 * (if p.2 = q.2 then 1 else 0) :=
  rfl

@[simp]
theorem associator_hom_kernel (X Y Z : FinStochObj.{u})
    (p : (X.Carrier × Y.Carrier) × Z.Carrier) (q : X.Carrier × (Y.Carrier × Z.Carrier)) :
    (α_ X Y Z).hom.kernel p q = if (p.1.1, (p.1.2, p.2)) = q then 1 else 0 :=
  rfl

@[simp]
theorem associator_inv_kernel (X Y Z : FinStochObj.{u})
    (p : X.Carrier × (Y.Carrier × Z.Carrier)) (q : (X.Carrier × Y.Carrier) × Z.Carrier) :
    (α_ X Y Z).inv.kernel p q = if ((p.1, p.2.1), p.2.2) = q then 1 else 0 :=
  rfl

@[simp]
theorem leftUnitor_hom_kernel (X : FinStochObj.{u}) (p : PUnit × X.Carrier) (q : X.Carrier) :
    (λ_ X).hom.kernel p q = if p.2 = q then 1 else 0 :=
  rfl

@[simp]
theorem rightUnitor_hom_kernel (X : FinStochObj.{u}) (p : X.Carrier × PUnit) (q : X.Carrier) :
    (ρ_ X).hom.kernel p q = if p.1 = q then 1 else 0 :=
  rfl

/-- Deterministic stochastic map between tensor products induced by a product function. -/
def ofFun₂ {X Y Z W : FinStochObj.{u}} (φ : X.Carrier × Y.Carrier → Z.Carrier × W.Carrier) :
    X ⊗ Y ⟶ Z ⊗ W :=
  ofFun φ

theorem whiskerLeft_ofFun (X : FinStochObj.{u}) {Y Z : FinStochObj.{u}}
    (φ : Y.Carrier → Z.Carrier) :
    X ◁ ofFun φ = ofFun₂ (fun p : X.Carrier × Y.Carrier => (p.1, φ p.2)) := by
  ext ⟨x, y⟩ ⟨x', z'⟩
  simp only [whiskerLeft_kernel, ofFun₂, ofFun_kernel]
  by_cases h₁ : x = x' <;> by_cases h₂ : φ y = z'
  · subst h₁; subst h₂; simp
  · simp only [h₁, h₂, ↓reduceIte, one_mul]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, mul_one]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, mul_zero]
    split_ifs with h
    · cases h; contradiction
    · rfl

theorem whiskerRight_ofFun {X Y : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier)
    (Z : FinStochObj.{u}) :
    ofFun φ ▷ Z = ofFun₂ (fun p : X.Carrier × Z.Carrier => (φ p.1, p.2)) := by
  ext ⟨x, z⟩ ⟨y', z'⟩
  simp only [whiskerRight_kernel, ofFun₂, ofFun_kernel]
  by_cases h₁ : φ x = y' <;> by_cases h₂ : z = z'
  · subst h₁; subst h₂; simp
  · simp only [h₁, h₂, ↓reduceIte, mul_zero]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, mul_one]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, zero_mul]
    split_ifs with h
    · cases h; contradiction
    · rfl

theorem tensorHom_ofFun {X₁ Y₁ X₂ Y₂ : FinStochObj.{u}} (φ : X₁.Carrier → Y₁.Carrier)
    (ψ : X₂.Carrier → Y₂.Carrier) :
    ofFun φ ⊗ₘ ofFun ψ = ofFun₂ (fun p : X₁.Carrier × X₂.Carrier => (φ p.1, ψ p.2)) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [tensorHom_kernel, ofFun₂, ofFun_kernel]
  by_cases h₁ : φ x₁ = y₁ <;> by_cases h₂ : ψ x₂ = y₂
  · subst h₁; subst h₂; simp
  · simp only [h₁, h₂, ↓reduceIte, mul_zero]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, mul_one]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, ↓reduceIte, zero_mul]
    split_ifs with h
    · cases h; contradiction
    · rfl

theorem sum_tensorObj {X Y : FinStochObj.{u}} (g : X.Carrier × Y.Carrier → ℝ) :
    (∑ p : (X ⊗ Y).Carrier, g p) = ∑ x : X.Carrier, ∑ y : Y.Carrier, g (x, y) :=
  Fintype.sum_prod_type g

theorem sum_tensorUnit (g : PUnit.{u + 1} → ℝ) :
    (∑ u : (𝟙_ FinStochObj.{u}).Carrier, g u) = g PUnit.unit :=
  Fintype.sum_unique g

theorem ite_prod_eq {X Y : FinStochObj.{u}} (p q : (X ⊗ Y).Carrier) :
    (if p = q then (1 : ℝ) else 0) =
      if (p : X.Carrier × Y.Carrier).1 = (q : X.Carrier × Y.Carrier).1 ∧
          (p : X.Carrier × Y.Carrier).2 = (q : X.Carrier × Y.Carrier).2 then 1 else 0 := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  by_cases h₁ : p₁ = q₁ <;> by_cases h₂ : p₂ = q₂
  · subst h₁; subst h₂; simp
  · simp only [h₁, h₂, and_false, ↓reduceIte]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, false_and, ↓reduceIte]
    split_ifs with h
    · cases h; contradiction
    · rfl
  · simp only [h₁, h₂, and_self, ↓reduceIte]
    split_ifs with h
    · cases h; contradiction
    · rfl

instance : MonoidalCategory FinStochObj.{u} where
  tensorHom_def f g := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [comp_kernel, tensorHom_kernel, whiskerRight_kernel, whiskerLeft_kernel]
    rw [sum_tensorObj]
    simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    simp
  id_tensorHom_id X Y := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [tensorHom_kernel, id_kernel, ite_prod_eq, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [comp_kernel, tensorHom_kernel]
    rw [sum_tensorObj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    ring
  whiskerLeft_id X Y := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [whiskerLeft_kernel, id_kernel, ite_prod_eq, ite_and, ite_mul, one_mul, zero_mul]
  id_whiskerRight X Y := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [whiskerRight_kernel, id_kernel, ite_prod_eq, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  associator_naturality f₁ f₂ f₃ := by
    ext ⟨⟨p₁, p₂⟩, p₃⟩ ⟨q₁, ⟨q₂, q₃⟩⟩
    simp only [comp_kernel, associator_hom_kernel, tensorHom_kernel]
    simp_rw [sum_tensorObj]
    simp only [Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    simp [mul_assoc]
  leftUnitor_naturality f := by
    ext ⟨u, p⟩ q
    simp only [comp_kernel, whiskerLeft_kernel, leftUnitor_hom_kernel]
    rw [sum_tensorObj, sum_tensorUnit]
    have hu : u = PUnit.unit := rfl
    subst hu
    simp only [↓reduceIte, one_mul, ite_mul, zero_mul]
    simp
  rightUnitor_naturality f := by
    ext ⟨p, u⟩ q
    simp only [comp_kernel, whiskerRight_kernel, rightUnitor_hom_kernel]
    rw [sum_tensorObj]
    simp_rw [sum_tensorUnit]
    have hu : u = PUnit.unit := rfl
    subst hu
    simp only [↓reduceIte, mul_one, ite_mul, one_mul, zero_mul]
    simp
  pentagon W X Y Z := by
    dsimp only [MonoidalCategoryStruct.associator]
    simp only [whiskerRight_ofFun, whiskerLeft_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  triangle X Y := by
    dsimp only [MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor,
      MonoidalCategoryStruct.rightUnitor]
    simp only [whiskerLeft_ofFun, whiskerRight_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl

/-- Swap stochastic map `(x, y) ↦ (y, x)`. -/
def swapHom (X Y : FinStochObj.{u}) : X ⊗ Y ⟶ Y ⊗ X :=
  ofFun₂ (fun p : X.Carrier × Y.Carrier => (p.2, p.1))

@[simp]
theorem swapHom_kernel (X Y : FinStochObj.{u}) (p : X.Carrier × Y.Carrier)
    (q : Y.Carrier × X.Carrier) :
    (swapHom X Y).kernel p q = if (p.2, p.1) = q then 1 else 0 :=
  rfl

instance : SymmetricCategory FinStochObj.{u} where
  braiding X Y :=
    { hom := swapHom X Y
      inv := swapHom Y X
      hom_inv_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _)
      inv_hom_id := (ofFun_comp_ofFun _ _).trans (ofFun_id _) }
  braiding_naturality_left f Z := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [comp_kernel, whiskerRight_kernel, whiskerLeft_kernel, swapHom_kernel]
    rw [sum_tensorObj, sum_tensorObj]
    simp only [Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    simp
  braiding_naturality_right Z {X Y} f := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [comp_kernel, whiskerLeft_kernel, whiskerRight_kernel, swapHom_kernel]
    rw [sum_tensorObj, sum_tensorObj]
    simp only [Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    simp
  hexagon_forward X Y Z := by
    dsimp only [MonoidalCategoryStruct.associator, swapHom]
    simp only [whiskerRight_ofFun, whiskerLeft_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  hexagon_reverse X Y Z := by
    dsimp only [MonoidalCategoryStruct.associator, swapHom]
    simp only [whiskerRight_ofFun, whiskerLeft_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  symmetry X Y :=
    (ofFun_comp_ofFun _ _).trans (ofFun_id _)

/-- Discard stochastic map `X → 1`. -/
def counitHom (X : FinStochObj.{u}) : X ⟶ 𝟙_ FinStochObj.{u} :=
  ofFun (fun _ : X.Carrier => PUnit.unit)

/-- Copy stochastic map `x ↦ (x, x)`. -/
def comulHom (X : FinStochObj.{u}) : X ⟶ X ⊗ X :=
  ofFun (fun x : X.Carrier => (x, x))

@[simp]
theorem counitHom_kernel (X : FinStochObj.{u}) (x : X.Carrier) (u : PUnit.{u + 1}) :
    (counitHom X).kernel x u = 1 :=
  rfl

@[simp]
theorem comulHom_kernel (X : FinStochObj.{u}) (x : X.Carrier) (q : X.Carrier × X.Carrier) :
    (comulHom X).kernel x q = if (x, x) = q then 1 else 0 :=
  rfl

instance (X : FinStochObj.{u}) : ComonObj X where
  counit := counitHom X
  comul := comulHom X
  counit_comul := by
    dsimp only [MonoidalCategoryStruct.leftUnitor, counitHom, comulHom]
    simp only [whiskerRight_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  comul_counit := by
    dsimp only [MonoidalCategoryStruct.rightUnitor, counitHom, comulHom]
    simp only [whiskerLeft_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  comul_assoc := by
    dsimp only [MonoidalCategoryStruct.associator, comulHom]
    simp only [whiskerRight_ofFun, whiskerLeft_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl

instance (X : FinStochObj.{u}) : IsCommComonObj X where
  comul_comm := by
    dsimp only [ComonObj.comul, BraidedCategory.braiding, swapHom, comulHom]
    simp only [ofFun₂, ofFun_comp_ofFun]
    rfl

instance : CopyDiscardCategory FinStochObj.{u} where
  copy_tensor X Y := by
    dsimp only [tensorμ, ComonObj.comul, MonoidalCategoryStruct.associator,
      BraidedCategory.braiding, swapHom, comulHom]
    simp only [tensorHom_ofFun, whiskerLeft_ofFun, whiskerRight_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  discard_tensor X Y := by
    dsimp only [ComonObj.counit, MonoidalCategoryStruct.leftUnitor, counitHom]
    simp only [tensorHom_ofFun, ofFun₂, ofFun_comp_ofFun]
    rfl
  copy_unit := by
    dsimp only [ComonObj.comul, MonoidalCategoryStruct.leftUnitor, comulHom]
    rfl
  discard_unit := by
    dsimp only [ComonObj.counit, counitHom]
    exact ofFun_id (𝟙_ FinStochObj.{u})

/-- $\mathbf{FinStoch}$ is a classical Markov category (Example 2.4). -/
instance instMarkovCategoryFinStochObj : MarkovCategory FinStochObj.{u} where
  discard_natural {X Y} f := by
    ext x u
    simp only [comp_kernel]
    change ∑ y, f.kernel x y * (counitHom Y).kernel y u = (counitHom X).kernel x u
    simp only [counitHom_kernel, mul_one]
    exact f.sum_one x

/-- Every function `φ : X.Carrier → Y.Carrier` induces a deterministic stochastic map in
$\mathbf{FinStoch}$ (Example 2.4). -/
instance deterministic_ofFun {X Y : FinStochObj.{u}} (φ : X.Carrier → Y.Carrier) :
    CategoryTheory.Deterministic (ofFun φ) where
  hom_counit := by
    ext x u
    simp [ComonObj.counit, counitHom, ofFun_comp_ofFun]
  hom_comul := by
    change ofFun φ ≫ comulHom Y = comulHom X ≫ (ofFun φ ⊗ₘ ofFun φ)
    rw [tensorHom_ofFun]
    simp only [comulHom, ofFun₂, ofFun_comp_ofFun]
    rfl

/-- Every `{0, 1}`-valued stochastic map in $\mathbf{FinStoch}$ is induced by a function
`φ : X.Carrier → Y.Carrier` (Example 2.4). -/
theorem exists_ofFun_of_kernel_zero_or_one {X Y : FinStochObj.{u}} (f : X ⟶ Y)
    (h01 : ∀ x y, f.kernel x y = 0 ∨ f.kernel x y = 1) :
    ∃ φ : X.Carrier → Y.Carrier, f = ofFun φ := by
  have hex : ∀ x : X.Carrier, ∃ y : Y.Carrier, f.kernel x y = 1 := by
    intro x
    by_contra h
    push Not at h
    have hzero : ∀ y : Y.Carrier, f.kernel x y = 0 := fun y => (h01 x y).resolve_right (h y)
    have hsum := f.sum_one x
    simp [hzero] at hsum
  choose φ hφ using hex
  refine ⟨φ, ?_⟩
  ext x y
  simp only [ofFun_kernel]
  split_ifs with hy
  · subst hy; exact hφ x
  · have hsplit := Finset.add_sum_erase Finset.univ (fun z => f.kernel x z) (Finset.mem_univ (φ x))
    rw [f.sum_one x, hφ x] at hsplit
    have hrest : ∑ z ∈ Finset.univ.erase (φ x), f.kernel x z = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => f.nonneg x z).mp hrest
    exact hall y (Finset.mem_erase.mpr ⟨Ne.symm hy, Finset.mem_univ y⟩)

/-- Every deterministic morphism in $\mathbf{FinStoch}$ has a `{0, 1}`-valued kernel
(Example 2.4). -/
theorem kernel_zero_or_one_of_deterministic {X Y : FinStochObj.{u}} (f : X ⟶ Y)
    [CategoryTheory.Deterministic f] (x : X.Carrier) (y : Y.Carrier) :
    f.kernel x y = 0 ∨ f.kernel x y = 1 := by
  have hcopy := congrArg (fun m : X ⟶ Y ⊗ Y => m.kernel x (y, y))
    (CategoryTheory.Deterministic.copy_natural (f := f))
  have hlhs : (f ≫ Δ[Y]).kernel x (y, y) = f.kernel x y := by
    change ∑ y' : Y.Carrier, f.kernel x y' * (comulHom Y).kernel y' (y, y) = f.kernel x y
    simp only [comulHom_kernel, Prod.mk.injEq, and_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrhs : (Δ[X] ≫ (f ⊗ₘ f)).kernel x (y, y) = f.kernel x y * f.kernel x y := by
    change ∑ p : X.Carrier × X.Carrier,
        (comulHom X).kernel x p * (f.kernel p.1 y * f.kernel p.2 y) =
      f.kernel x y * f.kernel x y
    simp only [comulHom_kernel, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hlhs, hrhs] at hcopy
  have hfac : f.kernel x y * (f.kernel x y - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- In $\mathbf{FinStoch}$, a stochastic map is deterministic if and only if its kernel is
`{0, 1}`-valued, equivalently if and only if it is induced by a function (Example 2.4). -/
theorem deterministic_iff_kernel_zero_or_one {X Y : FinStochObj.{u}} (f : X ⟶ Y) :
    Nonempty (CategoryTheory.Deterministic f) ↔
      ∀ x y, f.kernel x y = 0 ∨ f.kernel x y = 1 := by
  constructor
  · rintro ⟨hf⟩ x y
    exact kernel_zero_or_one_of_deterministic f x y
  · intro h01
    obtain ⟨φ, rfl⟩ := exists_ofFun_of_kernel_zero_or_one f h01
    exact ⟨deterministic_ofFun φ⟩

/-- A state `𝟙_ FinStochObj.{u} ⟶ X` on `X` encodes a probability distribution on `X.Carrier`
(Example 2.4). -/
def stateEquivProbDist (X : FinStochObj.{u}) :
    (𝟙_ FinStochObj.{u} ⟶ X) ≃
      { p : X.Carrier → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x : X.Carrier, p x = 1 } where
  toFun f := ⟨fun x => f.kernel PUnit.unit x, fun x => f.nonneg PUnit.unit x, f.sum_one PUnit.unit⟩
  invFun p :=
    { kernel := fun _ x => p.1 x
      nonneg := fun _ x => p.2.1 x
      sum_one := fun _ => p.2.2 }
  left_inv f := by
    ext u x
    cases u
    rfl
  right_inv p := by
    ext x
    rfl

@[simp]
theorem stateEquivProbDist_apply (X : FinStochObj.{u}) (f : 𝟙_ FinStochObj.{u} ⟶ X)
    (x : X.Carrier) :
    (stateEquivProbDist X f).1 x = f.kernel PUnit.unit x :=
  rfl

@[simp]
theorem stateEquivProbDist_symm_kernel (X : FinStochObj.{u})
    (p : { p : X.Carrier → ℝ // (∀ x, 0 ≤ p x) ∧ ∑ x : X.Carrier, p x = 1 })
    (u : (𝟙_ FinStochObj.{u}).Carrier) (x : X.Carrier) :
    ((stateEquivProbDist X).symm p).kernel u x = p.1 x :=
  rfl

/-- $\mathbf{FinStoch}$ is also a quantum Markov category with trivial involution (Example 2.4). -/
@[instance_reducible]
def quantumMarkovCategoryFinStochObj : QuantumMarkovCategory FinStochObj.{u} :=
  quantumMarkovCategoryOfMarkov FinStochObj.{u}

end FinStochObj

/-- Concrete non-deterministic channel in $\mathbf{FinStoch}$ on `Fin 2` sending
`0 ↦ (1/3, 2/3)` and `1 ↦ (1/2, 1/2)`: it forms a morphism in the quantum Markov category
`FinStochObj.{0}`, is `*`-preserving, and is not deterministic. -/
theorem finStoch_quantumMarkov_witness :
    ∃ (X : FinStochObj.{0}) (f : X ⟶ X),
      Nonempty (QuantumMarkovCategory FinStochObj.{0}) ∧
      @IsStarPreserving FinStochObj.{0} _ _ _
        FinStochObj.quantumMarkovCategoryFinStochObj.toQuantumCDCategory X X f ∧
      ¬ CategoryTheory.Deterministic f := by
  let X : FinStochObj.{0} := ⟨Fin 2⟩
  let f : X ⟶ X :=
    { kernel := fun x y =>
        match x, y with
        | 0, 0 => 1 / 3
        | 0, 1 => 2 / 3
        | 1, 0 => 1 / 2
        | 1, 1 => 1 / 2
      nonneg := fun x y => by fin_cases x <;> fin_cases y <;> norm_num
      sum_one := fun x => by
        dsimp only [X]
        fin_cases x <;> (rw [Fin.sum_univ_two]; norm_num) }
  refine ⟨X, f, ⟨FinStochObj.quantumMarkovCategoryFinStochObj⟩,
    isStarPreserving_of_quantumCDCategoryOfCopyDiscard f, ?_⟩
  intro hdet
  have hcopy := congrArg (fun m : X ⟶ X ⊗ X => m.kernel 0 (0, 1))
    (@CategoryTheory.Deterministic.copy_natural _ _ _ _ _ _ f hdet)
  have hne₁ : ((0 : Fin 2), (0 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2)) := by decide
  have hne₂ : ((1 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2)) := by decide
  have hne₃ : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2)) := by decide
  have hne₄ : ((0 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2)) := by decide
  have h1 : (f ≫ Δ[X]).kernel 0 (0, 1) = 0 := by
    change ∑ y : Fin 2, f.kernel 0 y * (FinStochObj.comulHom X).kernel y (0, 1) = 0
    rw [Fin.sum_univ_two]
    simp only [FinStochObj.comulHom_kernel, hne₁, hne₂, ↓reduceIte, mul_zero, add_zero]
  have h2 : (Δ[X] ≫ (f ⊗ₘ f)).kernel 0 (0, 1) = (1 / 3 : ℝ) * (2 / 3 : ℝ) := by
    change ∑ p : Fin 2 × Fin 2,
        (FinStochObj.comulHom X).kernel 0 p * (f.kernel p.1 0 * f.kernel p.2 1) =
      (1 / 3 : ℝ) * (2 / 3 : ℝ)
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [FinStochObj.comulHom_kernel, hne₁, hne₃, hne₄, ↓reduceIte, one_mul, zero_mul,
      add_zero]
    rfl
  rw [h1, h2] at hcopy
  norm_num at hcopy

end Papers.arxiv_2102_01529
