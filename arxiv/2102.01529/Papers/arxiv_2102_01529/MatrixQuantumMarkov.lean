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

public import «Papers».arxiv_2102_01529.FdCStarCategory
public import «Papers».arxiv_2102_01529.MatrixCategory

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quantum CD and Quantum Markov Structure on Matrix Algebras (Example 2.7)

This module completes Example 2.7 of Arthur J. Parzygnat, *Conditional Distributions for Quantum
Systems* (`arXiv:2102.01529v3`), equipping `MatrixAlgOpObj` with its $\mathbb{Z}_2$-graded
symmetric monoidal structure (conjugate-linear odd maps), comonoid copy/discard maps
(multiplication and unit inclusion), conjugate-transpose involution $*$, and quantum Markov
category structure, embedding `MatrixAlgOpObj` fully and faithfully into `FdCStarAlgOpObj`, and
formalizing the positive unital subcategory $\mathbf{fdC\text{*-}AlgPU}^{\op}$ and the
non-positivity of the copy map $\Delta_A$.

## Main declarations

* `instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj`,
  `instQuantumCDCategoryMatrixAlgOpObj`, `instQuantumMarkovCategoryMatrixAlgOpObj` —
  $\mathbb{Z}_2$-graded symmetric monoidal, quantum CD, and quantum Markov category structures on
  `MatrixAlgOpObj.{u}` (Example 2.7).
* `matrixToFdCStar` — full and faithful embedding functor
  `MatrixAlgOpObj.{u} ⥤ FdCStarAlgOpObj.{u}`.
* `matrixToFdCStar_isStarPreserving_iff` — $*$-preservation is reflected and preserved by
  `matrixToFdCStar`.
* `FdCStarAlg.IsPositive`, `FdCStarAlg.IsStarPreservingMap`, `fdCStarAlgPUSubcategory`,
  `isStarPreserving_of_fdCStarAlgPUSubcategory` — positivity, $*$-preservation, and the positive
  unital subcategory $\mathbf{fdC\text{*-}AlgPU}^{\op}$ (Example 2.7, Notation 3.11).
* `MatrixAlgOpObj.mulHom_not_positive`, `FdCStarAlgOpObj.mulHom_not_positive` — non-positivity (and
  non-$*$-preservation) of the copy morphism `Δ[A]` on $\mathcal{M}_2(\mathbb{C})$, showing
  $\mathbf{fdC\text{*-}AlgPU}^{\op}$ is not closed under `Δ[A]` (Example 2.7).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj

open scoped Papers.arxiv_2102_01529

universe u

namespace MatrixAlgOpObj

open scoped Kronecker

@[simp]
theorem tensorSemilinearMap_kroneckerTensor {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}}
    (F : Matrix B₁.Index B₁.Index ℂ →ₛₗ[starRingEnd ℂ] Matrix A₁.Index A₁.Index ℂ)
    (G : Matrix B₂.Index B₂.Index ℂ →ₛₗ[starRingEnd ℂ] Matrix A₂.Index A₂.Index ℂ)
    (X : Matrix B₁.Index B₁.Index ℂ) (Y : Matrix B₂.Index B₂.Index ℂ) :
    tensorSemilinearMap F G (kroneckerTensor B₁ B₂ X Y) =
      kroneckerTensor A₁ A₂ (F X) (G Y) :=
  tensorSemilinearMap_kronecker F G X Y

private theorem oddHom_triple_right_kronecker_ext {D A B C : MatrixAlgOpObj.{u}}
    {f g : MatrixAlgOpOddHom D (A ⊗ (B ⊗ C))}
    (h : ∀ (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ)
      (Z : Matrix C.Index C.Index ℂ),
      f.toSemilinearMap (kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z)) =
        g.toSemilinearMap (kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z))) :
    f = g := by
  apply oddHom_kronecker_ext; intro X YZ
  conv_lhs => rw [kroneckerTensor_eq_sum_single YZ]
  conv_rhs => rw [kroneckerTensor_eq_sum_single YZ]
  simp only [kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smulₛₗ, h]

instance instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj :
    Z2GradedSymmetricMonoidalCategory.{u} MatrixAlgOpObj.{u} where
  OddHom := MatrixAlgOpOddHom
  compEvenOdd f g :=
    { toSemilinearMap := f.toLinearMap.comp g.toSemilinearMap
      map_one' := by simp [g.map_one', f.map_one'] }
  compOddEven f g :=
    { toSemilinearMap := f.toSemilinearMap.comp g.toLinearMap
      map_one' := by simp [g.map_one', f.map_one'] }
  compOddOdd f g :=
    { toLinearMap :=
        { toFun := fun X => f.toSemilinearMap (g.toSemilinearMap X)
          map_add' := fun X Y => by simp [map_add]
          map_smul' := fun c X => by simp [map_smulₛₗ] }
      map_one' := by simp [g.map_one', f.map_one'] }
  compOddOdd_compEvenOdd _ _ _ := rfl
  tensorOdd {A₁ B₁ A₂ B₂} f g :=
    { toSemilinearMap := tensorSemilinearMap f.toSemilinearMap g.toSemilinearMap
      map_one' := by
        have h1 : (1 : Matrix (B₁ ⊗ B₂).Index (B₁ ⊗ B₂).Index ℂ) =
            kroneckerTensor B₁ B₂ 1 1 :=
          one_kronecker_one.symm
        have h2 : (1 : Matrix (A₁ ⊗ A₂).Index (A₁ ⊗ A₂).Index ℂ) =
            kroneckerTensor A₁ A₂ 1 1 :=
          one_kronecker_one.symm
        rw [h1]
        change tensorSemilinearMap f.toSemilinearMap g.toSemilinearMap
            (kroneckerTensor B₁ B₂ 1 1) =
          (1 : Matrix (A₁ ⊗ A₂).Index (A₁ ⊗ A₂).Index ℂ)
        rw [tensorSemilinearMap_kroneckerTensor, f.map_one', g.map_one', ← h2] }
  tensorOdd_compOddOdd f₁ g₁ f₂ g₂ := by
    apply evenHom_kronecker_ext; intro X Y
    change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
      (tensorSemilinearMap g₁.toSemilinearMap g₂.toSemilinearMap (kroneckerTensor _ _ X Y)) =
      (tensorEvenHom _ _).toLinearMap (kroneckerTensor _ _ X Y)
    rw [tensorSemilinearMap_kroneckerTensor, tensorSemilinearMap_kroneckerTensor,
      tensorEvenHom_toLinearMap_kronecker]
    rfl
  compEvenOdd_tensor f₁ f₂ g₁ g₂ := by
    apply oddHom_kronecker_ext; intro X Y
    change (f₁ ⊗ₘ f₂).toLinearMap
        (tensorSemilinearMap g₁.toSemilinearMap g₂.toSemilinearMap (kroneckerTensor _ _ X Y)) =
      tensorSemilinearMap (f₁.toLinearMap.comp g₁.toSemilinearMap)
        (f₂.toLinearMap.comp g₂.toSemilinearMap) (kroneckerTensor _ _ X Y)
    rw [tensorSemilinearMap_kroneckerTensor, tensorHom_toLinearMap_kronecker,
      tensorSemilinearMap_kroneckerTensor]
    rfl
  compOddEven_tensor f₁ f₂ g₁ g₂ := by
    apply oddHom_kronecker_ext; intro X Y
    change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
        ((g₁ ⊗ₘ g₂).toLinearMap (kroneckerTensor _ _ X Y)) =
      tensorSemilinearMap (f₁.toSemilinearMap.comp g₁.toLinearMap)
        (f₂.toSemilinearMap.comp g₂.toLinearMap) (kroneckerTensor _ _ X Y)
    rw [tensorHom_toLinearMap_kronecker, tensorSemilinearMap_kroneckerTensor,
      tensorSemilinearMap_kroneckerTensor]
    rfl
  braiding_naturality_odd {X₁ Y₁ X₂ Y₂} f₁ f₂ := by
    apply MatrixAlgOpOddHom.ext
    exact semilinearMap_kronecker_ext (n₁ := Y₂.Index) (n₂ := Y₁.Index) fun Y X => by
      change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
          ((β_ Y₁ Y₂).hom.toLinearMap (kroneckerTensor Y₂ Y₁ Y X)) =
        (β_ X₁ X₂).hom.toLinearMap
          (tensorSemilinearMap f₂.toSemilinearMap f₁.toSemilinearMap (kroneckerTensor Y₂ Y₁ Y X))
      rw [braiding_hom_kronecker, tensorSemilinearMap_kroneckerTensor,
        tensorSemilinearMap_kroneckerTensor, braiding_hom_kronecker]
  associator_naturality_odd {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply oddHom_triple_right_kronecker_ext; intro X Y Z
    let T_Y : Matrix (Y₁ ⊗ Y₂).Index (Y₁ ⊗ Y₂).Index ℂ →ₛₗ[starRingEnd ℂ]
        Matrix (X₁ ⊗ X₂).Index (X₁ ⊗ X₂).Index ℂ :=
      tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
    let T_YZ : Matrix (Y₂ ⊗ Y₃).Index (Y₂ ⊗ Y₃).Index ℂ →ₛₗ[starRingEnd ℂ]
        Matrix (X₂ ⊗ X₃).Index (X₂ ⊗ X₃).Index ℂ :=
      tensorSemilinearMap f₂.toSemilinearMap f₃.toSemilinearMap
    change tensorSemilinearMap T_Y f₃.toSemilinearMap
        ((α_ Y₁ Y₂ Y₃).hom.toLinearMap
          (kroneckerTensor Y₁ (Y₂ ⊗ Y₃) X (kroneckerTensor Y₂ Y₃ Y Z))) =
      (α_ X₁ X₂ X₃).hom.toLinearMap (tensorSemilinearMap f₁.toSemilinearMap T_YZ
        (kroneckerTensor Y₁ (Y₂ ⊗ Y₃) X (kroneckerTensor Y₂ Y₃ Y Z)))
    have hT_Y : T_Y (kroneckerTensor Y₁ Y₂ X Y) =
        kroneckerTensor X₁ X₂ (f₁.toSemilinearMap X) (f₂.toSemilinearMap Y) :=
      tensorSemilinearMap_kroneckerTensor f₁.toSemilinearMap f₂.toSemilinearMap X Y
    have hT_YZ : T_YZ (kroneckerTensor Y₂ Y₃ Y Z) =
        kroneckerTensor X₂ X₃ (f₂.toSemilinearMap Y) (f₃.toSemilinearMap Z) :=
      tensorSemilinearMap_kroneckerTensor f₂.toSemilinearMap f₃.toSemilinearMap Y Z
    rw [associator_hom_kronecker, tensorSemilinearMap_kroneckerTensor,
      tensorSemilinearMap_kroneckerTensor, hT_Y, hT_YZ, associator_hom_kronecker]

/-- Discard morphism `!_A : A ⟶ I` in $\mathbf{fdC\text{*-}AlgU}^{\op}$: unit inclusion
`z ↦ z • 1`. -/
def unitHom (A : MatrixAlgOpObj.{u}) : A ⟶ 𝟙_ MatrixAlgOpObj.{u} where
  toLinearMap :=
    { toFun := fun (z : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) =>
        z PUnit.unit PUnit.unit • (1 : Matrix A.Index A.Index ℂ)
      map_add' := fun (z w : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) => by
        ext i j
        change (z PUnit.unit PUnit.unit + w PUnit.unit PUnit.unit) *
            (1 : Matrix A.Index A.Index ℂ) i j =
          z PUnit.unit PUnit.unit * (1 : Matrix A.Index A.Index ℂ) i j +
            w PUnit.unit PUnit.unit * (1 : Matrix A.Index A.Index ℂ) i j
        exact add_mul _ _ _
      map_smul' := fun c (z : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) => by
        ext i j
        change (c * z PUnit.unit PUnit.unit) * (1 : Matrix A.Index A.Index ℂ) i j =
          c * (z PUnit.unit PUnit.unit * (1 : Matrix A.Index A.Index ℂ) i j)
        exact mul_assoc _ _ _ }
  map_one' := by
    ext i j
    change (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit *
        (1 : Matrix A.Index A.Index ℂ) i j =
      (1 : Matrix A.Index A.Index ℂ) i j
    simp

/-- Copy morphism `Δ_A : A ⟶ A ⊗ A` in $\mathbf{fdC\text{*-}AlgU}^{\op}$: matrix multiplication
`X ↦ ∑ k, X (i, k) (k, j)`. -/
def mulHom (A : MatrixAlgOpObj.{u}) : A ⟶ A ⊗ A where
  toLinearMap :=
    { toFun := fun (X : Matrix (A.Index × A.Index) (A.Index × A.Index) ℂ) =>
        Matrix.of fun i j => ∑ k : A.Index, X (i, k) (k, j)
      map_add' := fun (X Y : Matrix (A.Index × A.Index) (A.Index × A.Index) ℂ) => by
        ext i j
        exact Finset.sum_add_distrib
      map_smul' := fun c (X : Matrix (A.Index × A.Index) (A.Index × A.Index) ℂ) => by
        ext i j
        exact (Finset.mul_sum _ _ _).symm }
  map_one' := by
    ext i j
    change ∑ k : A.Index, (1 : Matrix (A.Index × A.Index) (A.Index × A.Index) ℂ) (i, k) (k, j) =
      (1 : Matrix A.Index A.Index ℂ) i j
    simp [Matrix.one_apply, ite_and]

@[simp]
theorem mulHom_kronecker (A : MatrixAlgOpObj.{u}) (X Y : Matrix A.Index A.Index ℂ) :
    (mulHom A).toLinearMap (kroneckerTensor A A X Y) = X * Y := by
  ext i j
  exact Finset.sum_congr rfl fun k _ => rfl

instance instComonObjMatrixAlgOpObj (A : MatrixAlgOpObj.{u}) : ComonObj A where
  counit := unitHom A
  comul := mulHom A
  counit_comul := by
    apply evenHom_kronecker_ext; intro z X
    change (mulHom A).toLinearMap ((unitHom A ▷ A).toLinearMap
        (kroneckerTensor (𝟙_ MatrixAlgOpObj.{u}) A z X)) =
      (λ_ A).inv.toLinearMap (kroneckerTensor (𝟙_ MatrixAlgOpObj.{u}) A z X)
    rw [whiskerRight_toLinearMap_kronecker, mulHom_kronecker]
    let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
    ext i j
    change ((z' PUnit.unit PUnit.unit • (1 : Matrix A.Index A.Index ℂ)) * X) i j =
      z' PUnit.unit PUnit.unit * X i j
    simp
  comul_counit := by
    apply evenHom_kronecker_ext; intro X z
    change (mulHom A).toLinearMap ((A ◁ unitHom A).toLinearMap
        (kroneckerTensor A (𝟙_ MatrixAlgOpObj.{u}) X z)) =
      (ρ_ A).inv.toLinearMap (kroneckerTensor A (𝟙_ MatrixAlgOpObj.{u}) X z)
    rw [whiskerLeft_toLinearMap_kronecker, mulHom_kronecker]
    let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
    ext i j
    change (X * (z' PUnit.unit PUnit.unit • (1 : Matrix A.Index A.Index ℂ))) i j =
      X i j * z' PUnit.unit PUnit.unit
    simp [mul_comm]
  comul_assoc := by
    apply evenHom_kronecker_ext; intro X YZ
    change (mulHom A).toLinearMap ((A ◁ mulHom A).toLinearMap
        (kroneckerTensor A (A ⊗ A) X YZ)) =
      (mulHom A).toLinearMap ((mulHom A ▷ A).toLinearMap
        ((α_ A A A).hom.toLinearMap (kroneckerTensor A (A ⊗ A) X YZ)))
    have hYZ : YZ = ∑ p : A.Index × A.Index, ∑ q : A.Index × A.Index,
        YZ p q • kroneckerTensor A A (Matrix.single p.1 q.1 (1 : ℂ))
          (Matrix.single p.2 q.2 (1 : ℂ)) :=
      matrix_prod_eq_sum_kronecker YZ
    conv_lhs => rw [hYZ]
    conv_rhs => rw [hYZ]
    simp only [kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [whiskerLeft_toLinearMap_kronecker, mulHom_kronecker, mulHom_kronecker,
      associator_hom_kronecker, whiskerRight_toLinearMap_kronecker, mulHom_kronecker,
      mulHom_kronecker, Matrix.mul_assoc]

@[simp]
theorem tensorμ_kronecker (A B C D : MatrixAlgOpObj.{u})
    (X₁ : Matrix A.Index A.Index ℂ) (Y₁ : Matrix C.Index C.Index ℂ)
    (X₂ : Matrix B.Index B.Index ℂ) (Y₂ : Matrix D.Index D.Index ℂ) :
    (tensorμ A B C D).toLinearMap
        (kroneckerTensor (A ⊗ C) (B ⊗ D)
          (kroneckerTensor A C X₁ Y₁) (kroneckerTensor B D X₂ Y₂)) =
      kroneckerTensor (A ⊗ B) (C ⊗ D)
        (kroneckerTensor A B X₁ X₂) (kroneckerTensor C D Y₁ Y₂) := by
  dsimp only [tensorμ]
  rw [comp_toLinearMap, comp_toLinearMap, comp_toLinearMap, comp_toLinearMap,
    associator_inv_kronecker, whiskerLeft_toLinearMap_kronecker,
    associator_hom_kronecker, whiskerLeft_toLinearMap_kronecker,
    whiskerRight_toLinearMap_kronecker, braiding_hom_kronecker,
    whiskerLeft_toLinearMap_kronecker, associator_inv_kronecker,
    associator_hom_kronecker]

theorem mulHom_copy_tensor (A B : MatrixAlgOpObj.{u}) :
    Δ[A ⊗ B] = (Δ[A] ⊗ₘ Δ[B]) ≫ tensorμ A A B B := by
  apply evenHom_kronecker_ext; intro XY₁ XY₂
  have h4 : ∀ (X₁ X₂ : Matrix A.Index A.Index ℂ) (Y₁ Y₂ : Matrix B.Index B.Index ℂ),
      (mulHom (A ⊗ B)).toLinearMap
          (kroneckerTensor (A ⊗ B) (A ⊗ B)
            (kroneckerTensor A B X₁ Y₁) (kroneckerTensor A B X₂ Y₂)) =
        ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
          (kroneckerTensor (A ⊗ B) (A ⊗ B)
            (kroneckerTensor A B X₁ Y₁) (kroneckerTensor A B X₂ Y₂)) := by
    intro X₁ X₂ Y₁ Y₂
    rw [comp_toLinearMap, tensorμ_kronecker, mulHom_kronecker,
      tensorHom_toLinearMap_kronecker, mulHom_kronecker, mulHom_kronecker]
    exact (Matrix.mul_kronecker_mul X₁ X₂ Y₁ Y₂).symm
  have h_right : ∀ (X₁ : Matrix A.Index A.Index ℂ) (Y₁ : Matrix B.Index B.Index ℂ)
      (XY₂ : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ),
      (mulHom (A ⊗ B)).toLinearMap
          (kroneckerTensor (A ⊗ B) (A ⊗ B) (kroneckerTensor A B X₁ Y₁) XY₂) =
        ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
          (kroneckerTensor (A ⊗ B) (A ⊗ B) (kroneckerTensor A B X₁ Y₁) XY₂) := by
    intro X₁ Y₁ XY₂
    have hXY₂ : XY₂ = ∑ p₂ : A.Index × B.Index, ∑ q₂ : A.Index × B.Index,
        XY₂ p₂ q₂ • kroneckerTensor A B (Matrix.single p₂.1 q₂.1 (1 : ℂ))
          (Matrix.single p₂.2 q₂.2 (1 : ℂ)) :=
      matrix_prod_eq_sum_kronecker XY₂
    conv_lhs => rw [hXY₂]
    conv_rhs => rw [hXY₂]
    simp only [kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    refine congrArg (fun M : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ => XY₂ p₂ q₂ • M) ?_
    exact h4 X₁ (Matrix.single p₂.1 q₂.1 (1 : ℂ)) Y₁ (Matrix.single p₂.2 q₂.2 (1 : ℂ))
  change (mulHom (A ⊗ B)).toLinearMap (kroneckerTensor (A ⊗ B) (A ⊗ B) XY₁ XY₂) =
    ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
      (kroneckerTensor (A ⊗ B) (A ⊗ B) XY₁ XY₂)
  have hXY₁ : XY₁ = ∑ p₁ : A.Index × B.Index, ∑ q₁ : A.Index × B.Index,
      XY₁ p₁ q₁ • kroneckerTensor A B (Matrix.single p₁.1 q₁.1 (1 : ℂ))
        (Matrix.single p₁.2 q₁.2 (1 : ℂ)) :=
    matrix_prod_eq_sum_kronecker XY₁
  conv_lhs => rw [hXY₁]
  conv_rhs => rw [hXY₁]
  simp only [sum_kroneckerTensor, smul_kroneckerTensor, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
  refine congrArg (fun M : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ => XY₁ p₁ q₁ • M) ?_
  exact h_right (Matrix.single p₁.1 q₁.1 (1 : ℂ)) (Matrix.single p₁.2 q₁.2 (1 : ℂ)) XY₂

theorem unitHom_discard_tensor (A B : MatrixAlgOpObj.{u}) :
    ε[A ⊗ B] = (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ MatrixAlgOpObj.{u})).hom := by
  apply hom_ext; intro z
  rw [comp_toLinearMap, leftUnitor_hom_kronecker, tensorHom_toLinearMap_kronecker]
  ext ⟨i, j⟩ ⟨i', j'⟩
  let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
  change z' PUnit.unit PUnit.unit *
      (1 : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ) (i, j) (i', j') =
    ((1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit *
        (1 : Matrix A.Index A.Index ℂ) i i') *
      (z' PUnit.unit PUnit.unit * (1 : Matrix B.Index B.Index ℂ) j j')
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.one_apply, Prod.mk.injEq, hi, hj]

theorem mulHom_copy_unit :
    Δ[𝟙_ MatrixAlgOpObj.{u}] = (λ_ (𝟙_ MatrixAlgOpObj.{u})).inv := by
  apply hom_ext; intro X; ext ⟨⟩ ⟨⟩
  change ∑ k : PUnit.{u + 1}, X (PUnit.unit, k) (k, PUnit.unit) =
    X (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
  exact Fintype.sum_unique _

theorem unitHom_discard_unit :
    ε[𝟙_ MatrixAlgOpObj.{u}] = 𝟙 (𝟙_ MatrixAlgOpObj.{u}) := by
  apply hom_ext; intro z; ext ⟨⟩ ⟨⟩
  let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
  change z' PUnit.unit PUnit.unit *
      (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit =
    z' PUnit.unit PUnit.unit
  simp

theorem conjTranspose_star_comul (A : MatrixAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compOddEven
        (instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compEvenOdd Δ[A]
          (instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.tensorOdd
            (conjTransposeOdd A) (conjTransposeOdd A)))
        (β_ A A).hom =
      instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compOddEven
        (conjTransposeOdd A) Δ[A] := by
  apply oddHom_kronecker_ext; intro X Y
  change (mulHom A).toLinearMap
    (tensorSemilinearMap (conjTransposeOdd A).toSemilinearMap
      (conjTransposeOdd A).toSemilinearMap
      ((β_ A A).hom.toLinearMap (kroneckerTensor A A X Y))) =
    Matrix.conjTranspose ((mulHom A).toLinearMap (kroneckerTensor A A X Y))
  rw [braiding_hom_kronecker, tensorSemilinearMap_kroneckerTensor, mulHom_kronecker,
    mulHom_kronecker, Matrix.conjTranspose_mul]
  rfl

theorem conjTranspose_star_involutive (A : MatrixAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compOddOdd
        (conjTransposeOdd A) (conjTransposeOdd A) = 𝟙 A := by
  apply hom_ext; intro X
  exact Matrix.conjTranspose_conjTranspose X

theorem conjTranspose_star_tensor (A B : MatrixAlgOpObj.{u}) :
    conjTransposeOdd (A ⊗ B) =
      instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.tensorOdd
        (conjTransposeOdd A) (conjTransposeOdd B) := by
  apply oddHom_kronecker_ext; intro X Y
  change (conjTransposeOdd (A ⊗ B)).toSemilinearMap (kroneckerTensor A B X Y) =
    tensorSemilinearMap (conjTransposeOdd A).toSemilinearMap
      (conjTransposeOdd B).toSemilinearMap (kroneckerTensor A B X Y)
  rw [tensorSemilinearMap_kroneckerTensor]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change star ((A.kroneckerTensor B X Y) (j₁, j₂) (i₁, i₂)) =
    (A.kroneckerTensor B (Matrix.conjTranspose X) (Matrix.conjTranspose Y)) (i₁, i₂) (j₁, j₂)
  simp [kroneckerTensor, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, star_mul']

theorem conjTranspose_star_discard (A : MatrixAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compOddEven
        (conjTransposeOdd A) ε[A] =
      instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compEvenOdd
        ε[A] (conjTransposeOdd (𝟙_ MatrixAlgOpObj.{u})) := by
  change instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compOddEven
      (conjTransposeOdd A) (unitHom A) =
    instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj.compEvenOdd
      (unitHom A) (conjTransposeOdd (𝟙_ MatrixAlgOpObj.{u}))
  apply odd_hom_ext; intro z; ext i j
  let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
  change star (z' PUnit.unit PUnit.unit * (1 : Matrix A.Index A.Index ℂ) j i) =
    star (z' PUnit.unit PUnit.unit) * (1 : Matrix A.Index A.Index ℂ) i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

/-- $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ on matrix algebras is a quantum CD
category (Example 2.7). -/
noncomputable instance instQuantumCDCategoryMatrixAlgOpObj :
    QuantumCDCategory.{u} MatrixAlgOpObj.{u} where
  toZ2GradedSymmetricMonoidalCategory := instZ2GradedSymmetricMonoidalCategoryMatrixAlgOpObj
  comonObj := instComonObjMatrixAlgOpObj
  copy_tensor := mulHom_copy_tensor
  discard_tensor := unitHom_discard_tensor
  copy_unit := mulHom_copy_unit
  discard_unit := unitHom_discard_unit
  starObj := conjTransposeOdd
  star_comul := conjTranspose_star_comul
  star_involutive := conjTranspose_star_involutive
  star_tensor := conjTranspose_star_tensor
  star_discard := conjTranspose_star_discard

/-- $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ on matrix algebras is a quantum Markov
category (Example 2.7), because every even morphism is unital (`f 1 = 1`). -/
noncomputable instance instQuantumMarkovCategoryMatrixAlgOpObj :
    QuantumMarkovCategory.{u} MatrixAlgOpObj.{u} where
  toQuantumCDCategory := instQuantumCDCategoryMatrixAlgOpObj
  discard_natural {X Y} f := by
    apply hom_ext; intro z; ext i j
    let z' : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ := z
    change f.toLinearMap (z' PUnit.unit PUnit.unit • (1 : Matrix Y.Index Y.Index ℂ)) i j =
      (z' PUnit.unit PUnit.unit • (1 : Matrix X.Index X.Index ℂ)) i j
    simp [map_smul, f.map_one', Matrix.smul_apply, smul_eq_mul]

end MatrixAlgOpObj

/-- Full and faithful embedding of the matrix algebra quantum Markov category `MatrixAlgOpObj.{u}`
as single-block algebras `{ Block := PUnit.{u + 1}, Dim := fun _ => A.Index }` inside
`FdCStarAlgOpObj.{u}` (Example 2.7). -/
def matrixToFdCStar : MatrixAlgOpObj.{u} ⥤ FdCStarAlgOpObj.{u} where
  obj A :=
    { Block := PUnit.{u + 1}
      Dim := fun _ => A.Index }
  map f :=
    { toLinearMap :=
        { toFun := fun Y _ => f.toLinearMap (Y PUnit.unit)
          map_add' := fun Y₁ Y₂ => by
            funext _
            exact f.toLinearMap.map_add (Y₁ PUnit.unit) (Y₂ PUnit.unit)
          map_smul' := fun c Y => by
            funext _
            exact f.toLinearMap.map_smul c (Y PUnit.unit) }
      map_one' := by
        funext _
        exact f.map_one' }
  map_id A := by
    apply FdCStarAlgOpObj.hom_ext; intro Y; funext _
    rfl
  map_comp f g := by
    apply FdCStarAlgOpObj.hom_ext; intro Y; funext _
    rfl

@[simp]
theorem matrixToFdCStar_map_apply {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B)
    (Y : FdCStarAlg (matrixToFdCStar.obj B)) (b : PUnit.{u + 1}) :
    (matrixToFdCStar.map f).toLinearMap Y b = f.toLinearMap (Y PUnit.unit) :=
  rfl

instance instFullMatrixToFdCStar : matrixToFdCStar.{u}.Full where
  map_surjective {A B} g := by
    let f : A ⟶ B :=
      { toLinearMap :=
          { toFun := fun X => g.toLinearMap (fun _ => X) PUnit.unit
            map_add' := fun X₁ X₂ =>
              congrFun (g.toLinearMap.map_add (fun _ => X₁) (fun _ => X₂)) PUnit.unit
            map_smul' := fun c X =>
              congrFun (g.toLinearMap.map_smul c (fun _ => X)) PUnit.unit }
        map_one' := congrFun g.map_one' PUnit.unit }
    refine ⟨f, ?_⟩
    apply FdCStarAlgOpObj.hom_ext; intro Y; funext ⟨⟩
    rfl

instance instFaithfulMatrixToFdCStar : matrixToFdCStar.{u}.Faithful where
  map_injective {A B} f₁ f₂ h := by
    apply MatrixAlgOpObj.hom_ext; intro X
    exact congrFun (congrArg (fun m => m.toLinearMap (fun _ => X)) h) PUnit.unit

/-- The embedding `matrixToFdCStar` both preserves and reflects $*$-preservation of even
morphisms (Example 2.7). -/
theorem matrixToFdCStar_isStarPreserving_iff {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B) :
    IsStarPreserving (matrixToFdCStar.map f) ↔ IsStarPreserving f := by
  rw [isStarPreserving_def, isStarPreserving_def]
  constructor
  · intro h
    apply MatrixAlgOpObj.odd_hom_ext; intro X
    exact congrFun (congrArg (fun m => m.toSemilinearMap (fun _ => X)) h) PUnit.unit
  · intro h
    apply FdCStarAlgOpObj.odd_hom_ext; intro Y; funext ⟨⟩
    exact congrArg (fun m => m.toSemilinearMap (Y PUnit.unit)) h

/-- An even morphism `f : A ⟶ B` in `MatrixAlgOpObj.{u}` is $*$-preserving iff its underlying
unital $\mathbb{C}$-linear map `f.toLinearMap` sends Hermitian matrices to Hermitian matrices
(Example 2.7). -/
theorem MatrixAlgOpObj.isStarPreserving_iff_maps_isHermitian {A B : MatrixAlgOpObj.{u}}
    (f : A ⟶ B) :
    IsStarPreserving f ↔
      ∀ X : Matrix B.Index B.Index ℂ, X.IsHermitian → (f.toLinearMap X).IsHermitian := by
  rw [← matrixToFdCStar_isStarPreserving_iff,
    Papers.arxiv_2102_01529.isStarPreserving_iff_maps_isHermitian]
  constructor
  · intro h X hX
    exact Pi.isSelfAdjoint.mp
      (h (fun _ => X) (Pi.isSelfAdjoint.mpr fun _ => hX)) PUnit.unit
  · intro h X hX
    exact Pi.isSelfAdjoint.mpr fun _ => h (X PUnit.unit) (Pi.isSelfAdjoint.mp hX PUnit.unit)

/-- `matrixToFdCStar` sends the monoidal unit of `MatrixAlgOpObj.{u}` to the monoidal unit of
`FdCStarAlgOpObj.{u}` definitionally. -/
theorem matrixToFdCStar_unitEq :
    matrixToFdCStar.obj (𝟙_ MatrixAlgOpObj.{u}) = 𝟙_ FdCStarAlgOpObj.{u} :=
  rfl

/-- `matrixToFdCStar` preserves tensor products up to canonical block-reindexing isomorphism. -/
def matrixToFdCStar_tensorIso (A B : MatrixAlgOpObj.{u}) :
    matrixToFdCStar.obj (A ⊗ B) ≅ matrixToFdCStar.obj A ⊗ matrixToFdCStar.obj B where
  hom := FdCStarAlgOpObj.reindexEven
    (A := matrixToFdCStar.obj (A ⊗ B)) (B := matrixToFdCStar.obj A ⊗ matrixToFdCStar.obj B)
    (Equiv.punitProd PUnit.{u + 1}).symm (fun _ => Equiv.refl (A.Index × B.Index))
  inv := FdCStarAlgOpObj.reindexEven
    (A := matrixToFdCStar.obj A ⊗ matrixToFdCStar.obj B) (B := matrixToFdCStar.obj (A ⊗ B))
    (Equiv.punitProd PUnit.{u + 1}) (fun _ => Equiv.refl (A.Index × B.Index))
  hom_inv_id := by apply FdCStarAlgOpObj.hom_ext; intro _; rfl
  inv_hom_id := by apply FdCStarAlgOpObj.hom_ext; intro _; rfl

/-- Naturality of `matrixToFdCStar_tensorIso` with respect to tensor products of morphisms. -/
theorem matrixToFdCStar_tensorIso_natural {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    matrixToFdCStar.map (f ⊗ₘ g) ≫ (matrixToFdCStar_tensorIso B₁ B₂).hom =
      (matrixToFdCStar_tensorIso A₁ A₂).hom ≫
        (matrixToFdCStar.map f ⊗ₘ matrixToFdCStar.map g) := by
  apply FdCStarAlgOpObj.evenHom_blockKron_ext; intro X Y
  rw [FdCStarAlgOpObj.comp_toLinearMap, FdCStarAlgOpObj.comp_toLinearMap,
    FdCStarAlgOpObj.tensorHom_toLinearMap_blockKron]
  funext ⟨⟩
  exact MatrixAlgOpObj.tensorHom_toLinearMap_kronecker f g (X PUnit.unit) (Y PUnit.unit)

/-- `matrixToFdCStar` commutes with the discarder `ε` via `matrixToFdCStar_unitEq`. -/
theorem matrixToFdCStar_map_unitHom (A : MatrixAlgOpObj.{u}) :
    matrixToFdCStar.map ε[A] ≫ eqToHom matrixToFdCStar_unitEq = ε[matrixToFdCStar.obj A] := by
  have hEq : eqToHom matrixToFdCStar_unitEq = 𝟙 (𝟙_ FdCStarAlgOpObj.{u}) :=
    eqToHom_refl _ _
  rw [hEq]
  apply FdCStarAlgOpObj.hom_ext; intro z; funext ⟨⟩; ext i j; rfl

/-- `matrixToFdCStar` commutes with the copy map `Δ` via `matrixToFdCStar_tensorIso`. -/
theorem matrixToFdCStar_map_mulHom (A : MatrixAlgOpObj.{u}) :
    matrixToFdCStar.map Δ[A] ≫ (matrixToFdCStar_tensorIso A A).hom =
      Δ[matrixToFdCStar.obj A] := by
  apply FdCStarAlgOpObj.hom_ext; intro X; funext ⟨⟩; ext i j; rfl

/-- Action of `matrixToFdCStar` on odd (conjugate-linear) morphisms. -/
def matrixToFdCStarOdd {A B : MatrixAlgOpObj.{u}} (f : MatrixAlgOpOddHom A B) :
    FdCStarAlgOpOddHom (matrixToFdCStar.obj A) (matrixToFdCStar.obj B) where
  toSemilinearMap :=
    { toFun := fun Y _ => f.toSemilinearMap (Y PUnit.unit)
      map_add' := fun Y₁ Y₂ => by funext _; exact map_add f.toSemilinearMap _ _
      map_smul' := fun c Y => by funext _; exact map_smulₛₗ f.toSemilinearMap c _ }
  map_one' := by funext _; exact f.map_one'

/-- `matrixToFdCStarOdd` commutes with the odd involution `starObj`. -/
theorem matrixToFdCStarOdd_starObj (A : MatrixAlgOpObj.{u}) :
    matrixToFdCStarOdd (QuantumCDCategory.starObj A) =
      QuantumCDCategory.starObj (matrixToFdCStar.obj A) := by
  apply FdCStarAlgOpObj.odd_hom_ext; intro Y; funext ⟨⟩; ext i j; rfl

section Positivity

open scoped ComplexOrder Kronecker Matrix

/-- An element `X : FdCStarAlg A` is positive iff every matrix block `X b` is positive
semidefinite (Example 2.7, Notation 3.11). -/
def FdCStarAlg.IsPositive {A : FdCStarAlgOpObj.{u}} (X : FdCStarAlg A) : Prop :=
  ∀ b : A.Block, (X b).PosSemidef

/-- Definitional expansion of `FdCStarAlg.IsPositive`. -/
theorem FdCStarAlg.isPositive_def {A : FdCStarAlgOpObj.{u}} (X : FdCStarAlg A) :
    FdCStarAlg.IsPositive X = ∀ b : A.Block, (X b).PosSemidef :=
  rfl

/-- Characterization of `FdCStarAlg.IsPositive`. -/
@[simp]
theorem FdCStarAlg.isPositive_iff {A : FdCStarAlgOpObj.{u}} {X : FdCStarAlg A} :
    FdCStarAlg.IsPositive X ↔ ∀ b : A.Block, (X b).PosSemidef :=
  Iff.rfl

/-- Every positive element of `FdCStarAlg A` is self-adjoint (Example 2.7, Notation 3.11). -/
theorem FdCStarAlg.IsPositive.isSelfAdjoint {A : FdCStarAlgOpObj.{u}} {X : FdCStarAlg A}
    (hX : FdCStarAlg.IsPositive X) : IsSelfAdjoint X :=
  Pi.isSelfAdjoint.mpr fun b => (hX b).isHermitian

/-- Blockwise Kronecker product of positive elements in `FdCStarAlg` is positive. -/
theorem FdCStarAlg.IsPositive.blockKron {A B : FdCStarAlgOpObj.{u}} {X : FdCStarAlg A}
    {Y : FdCStarAlg B} (hX : FdCStarAlg.IsPositive X) (hY : FdCStarAlg.IsPositive Y) :
    FdCStarAlg.IsPositive (FdCStarAlgOpObj.blockKron A B X Y) :=
  fun p => (hX p.1).kronecker (hY p.2)

/-- A $\mathbb{C}$-linear map `F : FdCStarAlg B →ₗ[ℂ] FdCStarAlg A` is $*$-preserving iff it
commutes with `star` (Example 2.7). -/
def FdCStarAlg.IsStarPreservingMap {A B : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B →ₗ[ℂ] FdCStarAlg A) : Prop :=
  ∀ X : FdCStarAlg B, F (star X) = star (F X)

/-- Definitional expansion of `FdCStarAlg.IsStarPreservingMap`. -/
theorem FdCStarAlg.isStarPreservingMap_def {A B : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B →ₗ[ℂ] FdCStarAlg A) :
    FdCStarAlg.IsStarPreservingMap F = ∀ X : FdCStarAlg B, F (star X) = star (F X) :=
  rfl

/-- Characterization of `FdCStarAlg.IsStarPreservingMap`. -/
@[simp]
theorem FdCStarAlg.isStarPreservingMap_iff {A B : FdCStarAlgOpObj.{u}}
    {F : FdCStarAlg B →ₗ[ℂ] FdCStarAlg A} :
    FdCStarAlg.IsStarPreservingMap F ↔ ∀ X : FdCStarAlg B, F (star X) = star (F X) :=
  Iff.rfl

/-- Categorical $*$-preservation on `FdCStarAlgOpObj.{u}` coincides with
`FdCStarAlg.IsStarPreservingMap` on the underlying linear map (Example 2.7). -/
theorem isStarPreserving_iff_fdCStarAlg_isStarPreservingMap {A B : FdCStarAlgOpObj.{u}}
    (f : A ⟶ B) :
    IsStarPreserving f ↔ FdCStarAlg.IsStarPreservingMap f.toLinearMap := by
  rw [isStarPreserving_def, FdCStarAlg.isStarPreservingMap_iff]
  constructor
  · intro h X
    exact congrArg (fun m : FdCStarAlgOpOddHom A B => m.toSemilinearMap X) h
  · intro h
    apply FdCStarAlgOpObj.odd_hom_ext; intro X
    exact h X

/-- The positive unital subcategory $\mathbf{fdC\text{*-}AlgPU}^{\op}$ of
$\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ (Example 2.7, Notation 3.11): even
morphisms whose underlying unital $\mathbb{C}$-linear map preserves positivity. -/
def fdCStarAlgPUSubcategory : CategoryTheory.MorphismProperty FdCStarAlgOpObj.{u} :=
  fun _ _ f => ∀ ⦃X : FdCStarAlg _⦄, FdCStarAlg.IsPositive X →
    FdCStarAlg.IsPositive (f.toLinearMap X)

/-- Definitional expansion of `fdCStarAlgPUSubcategory`. -/
theorem fdCStarAlgPUSubcategory_def :
    (fdCStarAlgPUSubcategory.{u} : CategoryTheory.MorphismProperty FdCStarAlgOpObj.{u}) =
      fun _ _ f => ∀ ⦃X : FdCStarAlg _⦄, FdCStarAlg.IsPositive X →
        FdCStarAlg.IsPositive (f.toLinearMap X) :=
  rfl

/-- Characterization of membership in `fdCStarAlgPUSubcategory`. -/
@[simp]
theorem fdCStarAlgPUSubcategory_iff {A B : FdCStarAlgOpObj.{u}} (f : A ⟶ B) :
    fdCStarAlgPUSubcategory f ↔
      ∀ ⦃X : FdCStarAlg B⦄, FdCStarAlg.IsPositive X →
        FdCStarAlg.IsPositive (f.toLinearMap X) :=
  Iff.rfl

/-- Identity morphisms belong to `fdCStarAlgPUSubcategory` (Example 2.7, Notation 3.11). -/
theorem fdCStarAlgPUSubcategory_id (A : FdCStarAlgOpObj.{u}) :
    fdCStarAlgPUSubcategory (𝟙 A) :=
  fun _ hX => hX

/-- `fdCStarAlgPUSubcategory` is closed under categorical composition
(Example 2.7, Notation 3.11). -/
theorem fdCStarAlgPUSubcategory_comp {A B C : FdCStarAlgOpObj.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : fdCStarAlgPUSubcategory f) (hg : fdCStarAlgPUSubcategory g) :
    fdCStarAlgPUSubcategory (f ≫ g) :=
  fun _ hX => hf (hg hX)

/-- An even morphism `f : A ⟶ B` in `MatrixAlgOpObj.{u}` maps into `fdCStarAlgPUSubcategory` under
`matrixToFdCStar` iff its underlying linear map preserves positive semidefiniteness. -/
theorem fdCStarAlgPUSubcategory_matrixToFdCStar_iff {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B) :
    fdCStarAlgPUSubcategory (matrixToFdCStar.map f) ↔
      ∀ ⦃X : Matrix B.Index B.Index ℂ⦄, X.PosSemidef → (f.toLinearMap X).PosSemidef := by
  constructor
  · intro hf X hX
    exact (hf (X := fun _ => X) (fun _ => hX)) PUnit.unit
  · intro hf X hX _
    exact hf (hX PUnit.unit)

private theorem matrix_isHermitian_exists_posSemidef_sub {n : Type*} [Finite n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = A := by
  classical
  have := Fintype.ofFinite n
  let U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  let Dpos : Matrix n n ℂ := Matrix.diagonal fun i => ((max (hA.eigenvalues i) 0 : ℝ) : ℂ)
  let Dneg : Matrix n n ℂ := Matrix.diagonal fun i => ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ)
  have hDpos : Dpos.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (le_max_right _ _)
  have hDneg : Dneg.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (le_max_right _ _)
  refine ⟨U * Dpos * Uᴴ, U * Dneg * Uᴴ,
    Matrix.PosSemidef.mul_mul_conjTranspose_same hDpos U,
    Matrix.PosSemidef.mul_mul_conjTranspose_same hDneg U, ?_⟩
  have hDsub : Dpos - Dneg = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dpos, Dneg, Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply]
      change ((max (hA.eigenvalues i) 0 : ℝ) : ℂ) - ((max (-hA.eigenvalues i) 0 : ℝ) : ℂ) =
        ((hA.eigenvalues i : ℝ) : ℂ)
      rw [← Complex.ofReal_sub]
      congr 1
      rcases le_total (hA.eigenvalues i) 0 with h | h <;> simp [h]
    · simp [Dpos, Dneg, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
  calc
    U * Dpos * Uᴴ - U * Dneg * Uᴴ = U * (Dpos - Dneg) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by rw [hDsub]
    _ = (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary)
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    _ = A := hA.spectral_theorem.symm

/-- Every positive unital morphism in `fdCStarAlgPUSubcategory` is $*$-preserving (Example 2.7,
Notation 3.11). -/
theorem isStarPreserving_of_fdCStarAlgPUSubcategory {A B : FdCStarAlgOpObj.{u}} {f : A ⟶ B}
    (hf : fdCStarAlgPUSubcategory f) : IsStarPreserving f := by
  rw [isStarPreserving_iff_maps_isHermitian]
  intro X hX
  have hXb : ∀ b : B.Block,
      ∃ P Q : Matrix (B.Dim b) (B.Dim b) ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ P - Q = X b :=
    fun b => matrix_isHermitian_exists_posSemidef_sub (Pi.isSelfAdjoint.mp hX b)
  choose P Q hP hQ hPQ using hXb
  have hXeq : X = P - Q := by
    funext b
    exact (hPQ b).symm
  rw [hXeq, map_sub]
  have hFP : FdCStarAlg.IsPositive (f.toLinearMap P) := hf hP
  have hFQ : FdCStarAlg.IsPositive (f.toLinearMap Q) := hf hQ
  exact Pi.isSelfAdjoint.mpr fun a => (hFP a).isHermitian.sub (hFQ a).isHermitian

private theorem mul_not_isHermitian_fin_two :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ ¬ (P * Q).IsHermitian := by
  let u : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let v : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
  let P : Matrix (Fin 2) (Fin 2) ℂ := uᴴ * u
  let Q : Matrix (Fin 2) (Fin 2) ℂ := vᴴ * v
  refine ⟨P, Q, Matrix.posSemidef_conjTranspose_mul_self u,
    Matrix.posSemidef_conjTranspose_mul_self v, fun hHerm => ?_⟩
  have h10 : (P * Q) 1 0 = star ((P * Q) 0 1) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hHerm.eq
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hP_eval : P = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, u, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_eval : Q = !![1, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, v, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hP_eval, hQ_eval] at h10
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h10

private theorem mul_not_isHermitian_ulift_fin_two :
    ∃ P Q : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ,
      P.PosSemidef ∧ Q.PosSemidef ∧ ¬ (P * Q).IsHermitian := by
  let u : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
    Matrix.of fun i j => if i.down = 0 ∧ j.down = 0 then 1 else 0
  let v : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
    Matrix.of fun i _ => if i.down = 0 then 1 else 0
  let P : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ := uᴴ * u
  let Q : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ := vᴴ * v
  refine ⟨P, Q, Matrix.posSemidef_conjTranspose_mul_self u,
    Matrix.posSemidef_conjTranspose_mul_self v, fun hHerm => ?_⟩
  have h10 : (P * Q) ⟨1⟩ ⟨0⟩ = star ((P * Q) ⟨0⟩ ⟨1⟩) := by
    have h := congrArg
      (fun M : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ => M ⟨1⟩ ⟨0⟩) hHerm.eq
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hsum : ∀ f : ULift.{u} (Fin 2) → ℂ, ∑ k : ULift.{u} (Fin 2), f k = f ⟨0⟩ + f ⟨1⟩ := by
    intro f
    rw [Fintype.sum_equiv Equiv.ulift (fun k => f k) (fun k => f ⟨k⟩) (fun _ => rfl),
      Fin.sum_univ_two]
  have hP00 : P ⟨0⟩ ⟨0⟩ = 1 := by simp [P, u, Matrix.mul_apply, hsum]
  have hP01 : P ⟨0⟩ ⟨1⟩ = 0 := by simp [P, u, Matrix.mul_apply, hsum]
  have hP10 : P ⟨1⟩ ⟨0⟩ = 0 := by simp [P, u, Matrix.mul_apply, hsum]
  have hP11 : P ⟨1⟩ ⟨1⟩ = 0 := by simp [P, u, Matrix.mul_apply, hsum]
  have hQ01 : Q ⟨0⟩ ⟨1⟩ = 1 := by simp [Q, v, Matrix.mul_apply, hsum]
  have hQ11 : Q ⟨1⟩ ⟨1⟩ = 1 := by simp [Q, v, Matrix.mul_apply, hsum]
  have hPQ01 : (P * Q) ⟨0⟩ ⟨1⟩ = 1 := by
    simp [Matrix.mul_apply, hsum, hP00, hP01, hQ01, hQ11]
  have hPQ10 : (P * Q) ⟨1⟩ ⟨0⟩ = 0 := by
    simp [Matrix.mul_apply, hsum, hP10, hP11]
  rw [hPQ01, hPQ10, star_one] at h10
  exact zero_ne_one h10

/-- Explicit non-positivity witness for the copy morphism `Δ[A] = mulHom A` on `A = ⟨Fin 2⟩` in
`MatrixAlgOpObj.{0}` (Example 2.7): for rank-1 positive semidefinite matrices `P, Q`, `P ⊗ₖ Q` is
positive semidefinite while `Δ[A](P ⊗ₖ Q) = P * Q` is not even Hermitian. -/
theorem MatrixAlgOpObj.mulHom_not_positive :
    ¬ ∀ ⦃X : Matrix ((⟨Fin 2⟩ : MatrixAlgOpObj.{0}) ⊗ ⟨Fin 2⟩).Index
        ((⟨Fin 2⟩ : MatrixAlgOpObj.{0}) ⊗ ⟨Fin 2⟩).Index ℂ⦄,
      X.PosSemidef → ((Δ[(⟨Fin 2⟩ : MatrixAlgOpObj.{0})]).toLinearMap X).PosSemidef := by
  intro hpos
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_fin_two
  let A : MatrixAlgOpObj.{0} := ⟨Fin 2⟩
  have hPQ : ((MatrixAlgOpObj.mulHom A).toLinearMap
      (MatrixAlgOpObj.kroneckerTensor A A P Q)).PosSemidef :=
    hpos (hP.kronecker hQ)
  rw [MatrixAlgOpObj.mulHom_kronecker] at hPQ
  exact hnot hPQ.isHermitian

/-- The copy morphism `Δ[A]` on `A = ⟨Fin 2⟩` in `MatrixAlgOpObj.{0}` is not $*$-preserving
(Example 2.7). -/
theorem MatrixAlgOpObj.mulHom_not_isStarPreserving :
    ¬ IsStarPreserving Δ[(⟨Fin 2⟩ : MatrixAlgOpObj.{0})] := by
  intro hstar
  rw [isStarPreserving_def] at hstar
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_fin_two
  let A : MatrixAlgOpObj.{0} := ⟨Fin 2⟩
  have hX_herm : (MatrixAlgOpObj.kroneckerTensor A A P Q).IsHermitian :=
    (hP.kronecker hQ).isHermitian
  have hmap := congrArg
    (fun m : MatrixAlgOpOddHom A (A ⊗ A) =>
      m.toSemilinearMap (MatrixAlgOpObj.kroneckerTensor A A P Q)) hstar
  change (MatrixAlgOpObj.mulHom A).toLinearMap ((MatrixAlgOpObj.kroneckerTensor A A P Q)ᴴ) =
      ((MatrixAlgOpObj.mulHom A).toLinearMap (MatrixAlgOpObj.kroneckerTensor A A P Q))ᴴ at hmap
  rw [hX_herm.eq, MatrixAlgOpObj.mulHom_kronecker] at hmap
  exact hnot hmap.symm

/-- The copy morphism `Δ[A] = mulHom A` on `A = matrixToFdCStar.obj ⟨Fin 2⟩` does not belong to
`fdCStarAlgPUSubcategory` (Example 2.7): $\mathbf{fdC\text{*-}AlgPU}^{\op}$ is not closed under
the ambient quantum copy map $\Delta_A$. -/
theorem FdCStarAlgOpObj.mulHom_not_positive :
    ¬ fdCStarAlgPUSubcategory (Δ[matrixToFdCStar.obj (⟨Fin 2⟩ : MatrixAlgOpObj.{0})]) := by
  intro hpos
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_fin_two
  let A' : FdCStarAlgOpObj.{0} := matrixToFdCStar.obj (⟨Fin 2⟩ : MatrixAlgOpObj.{0})
  let XP : FdCStarAlg A' := fun _ => P
  let YQ : FdCStarAlg A' := fun _ => Q
  have hK : FdCStarAlg.IsPositive (FdCStarAlgOpObj.blockKron A' A' XP YQ) :=
    FdCStarAlg.IsPositive.blockKron (fun _ => hP) (fun _ => hQ)
  have hmul : ((FdCStarAlgOpObj.mulHom A').toLinearMap
      (FdCStarAlgOpObj.blockKron A' A' XP YQ) PUnit.unit).PosSemidef :=
    hpos hK PUnit.unit
  rw [FdCStarAlgOpObj.mulHom_blockKron] at hmul
  exact hnot hmul.isHermitian

/-- The copy morphism `Δ[A]` on `A = matrixToFdCStar.obj ⟨Fin 2⟩` is not $*$-preserving
(Example 2.7). -/
theorem FdCStarAlgOpObj.mulHom_not_isStarPreserving :
    ¬ IsStarPreserving (Δ[matrixToFdCStar.obj (⟨Fin 2⟩ : MatrixAlgOpObj.{0})]) := by
  intro hstar
  rw [isStarPreserving_iff_maps_isHermitian] at hstar
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_fin_two
  let A' : FdCStarAlgOpObj.{0} := matrixToFdCStar.obj (⟨Fin 2⟩ : MatrixAlgOpObj.{0})
  let XP : FdCStarAlg A' := fun _ => P
  let YQ : FdCStarAlg A' := fun _ => Q
  have hK : FdCStarAlg.IsPositive (FdCStarAlgOpObj.blockKron A' A' XP YQ) :=
    FdCStarAlg.IsPositive.blockKron (fun _ => hP) (fun _ => hQ)
  have hOut : IsSelfAdjoint ((FdCStarAlgOpObj.mulHom A').toLinearMap
      (FdCStarAlgOpObj.blockKron A' A' XP YQ)) :=
    hstar (FdCStarAlgOpObj.blockKron A' A' XP YQ) hK.isSelfAdjoint
  rw [FdCStarAlgOpObj.mulHom_blockKron] at hOut
  exact hnot (Pi.isSelfAdjoint.mp hOut PUnit.unit)

/-- In any universe `u`, `fdCStarAlgPUSubcategory.{u}` is not closed under the ambient copy
morphism `Δ[A]` (Example 2.7). -/
theorem FdCStarAlgOpObj.exists_mulHom_not_positive :
    ∃ A : FdCStarAlgOpObj.{u}, ¬ fdCStarAlgPUSubcategory (Δ[A]) := by
  let A : FdCStarAlgOpObj.{u} :=
    { Block := PUnit.{u + 1}
      Dim := fun _ => ULift.{u} (Fin 2) }
  refine ⟨A, fun hpos => ?_⟩
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_ulift_fin_two.{u}
  let XP : FdCStarAlg A := fun _ => P
  let YQ : FdCStarAlg A := fun _ => Q
  have hK : FdCStarAlg.IsPositive (FdCStarAlgOpObj.blockKron A A XP YQ) :=
    FdCStarAlg.IsPositive.blockKron (fun _ => hP) (fun _ => hQ)
  have hmul : ((FdCStarAlgOpObj.mulHom A).toLinearMap
      (FdCStarAlgOpObj.blockKron A A XP YQ) PUnit.unit).PosSemidef :=
    hpos hK PUnit.unit
  rw [FdCStarAlgOpObj.mulHom_blockKron] at hmul
  exact hnot hmul.isHermitian

/-- In any universe `u`, there exists `A : MatrixAlgOpObj.{u}` whose copy morphism `Δ[A]` does
not preserve positive semidefiniteness (Example 2.7). -/
theorem MatrixAlgOpObj.exists_mulHom_not_positive :
    ∃ A : MatrixAlgOpObj.{u},
      ¬ ∀ ⦃X : Matrix (A ⊗ A).Index (A ⊗ A).Index ℂ⦄,
        X.PosSemidef → ((Δ[A]).toLinearMap X).PosSemidef := by
  let A : MatrixAlgOpObj.{u} := ⟨ULift.{u} (Fin 2)⟩
  refine ⟨A, fun hpos => ?_⟩
  obtain ⟨P, Q, hP, hQ, hnot⟩ := mul_not_isHermitian_ulift_fin_two.{u}
  have hPQ : ((MatrixAlgOpObj.mulHom A).toLinearMap
      (MatrixAlgOpObj.kroneckerTensor A A P Q)).PosSemidef :=
    hpos (hP.kronecker hQ)
  rw [MatrixAlgOpObj.mulHom_kronecker] at hPQ
  exact hnot hPQ.isHermitian

end Positivity

end Papers.arxiv_2102_01529
