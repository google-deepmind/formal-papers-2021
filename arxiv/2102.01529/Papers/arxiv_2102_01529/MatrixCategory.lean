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
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import «Papers».arxiv_2102_01529.QuantumMarkov

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real

/-!
# Quantum Markov Category of Matrix Algebras (Example 2.7)

This module formalizes Example 2.7 of Arthur J. Parzygnat, *Conditional Distributions for
Quantum Systems* (`arXiv:2102.01529v3`), constructing the $\mathbb{Z}_2$-graded symmetric
monoidal and quantum Markov category structure on finite-dimensional complex matrix algebras
$\mathcal{M}_n(\mathbb{C})$ with unital $\mathbb{C}$-linear (even) and unital
conjugate-linear (odd) maps in opposite composition order.

## Main declarations

* `MatrixAlgOpObj`, `MatrixAlgOpEvenHom`, `MatrixAlgOpOddHom` — objects and even/odd morphisms
  of the matrix algebra subcategory of $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$.
* `MatrixAlgOpObj.tensorLinearMap`, `MatrixAlgOpObj.tensorSemilinearMap`,
  `MatrixAlgOpObj.conjTransposeOdd`, and symmetric monoidal category instances (completed to
  a quantum Markov category in `MatrixQuantumMarkov.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj
open scoped Papers.arxiv_2102_01529

universe u

/-- Objects of the matrix algebra subcategory of $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$
(Example 2.7): complex matrix algebras $\mathcal{M}_n(\mathbb{C})$. -/
structure MatrixAlgOpObj : Type (u + 1) where
  /-- Index type of the matrix algebra `Matrix Index Index ℂ`. -/
  Index : Type u
  /-- `Fintype` instance on `Index`. -/
  [fintype : Fintype Index]
  /-- `DecidableEq` instance on `Index`. -/
  [decidableEq : DecidableEq Index]

/-- Scoped `Fintype` instance on `A.Index`. -/
scoped instance instFintypeIndex (A : MatrixAlgOpObj.{u}) : Fintype A.Index := A.fintype

/-- Scoped `DecidableEq` instance on `A.Index`. -/
scoped instance instDecidableEqIndex (A : MatrixAlgOpObj.{u}) : DecidableEq A.Index :=
  A.decidableEq

/-- Even morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ from `A` to `B`:
unital $\mathbb{C}$-linear maps `Matrix B.Index B.Index ℂ →ₗ[ℂ] Matrix A.Index A.Index ℂ`
(arrow direction reversed because of ${}^{\op}$). -/
@[ext]
structure MatrixAlgOpEvenHom (A B : MatrixAlgOpObj.{u}) : Type u where
  /-- Underlying unital $\mathbb{C}$-linear map in the Heisenberg picture. -/
  toLinearMap : Matrix B.Index B.Index ℂ →ₗ[ℂ] Matrix A.Index A.Index ℂ
  map_one' : toLinearMap 1 = 1

/-- Odd morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ from `A` to `B`:
unital conjugate-linear maps
`Matrix B.Index B.Index ℂ →ₛₗ[starRingEnd ℂ] Matrix A.Index A.Index ℂ`. -/
@[ext]
structure MatrixAlgOpOddHom (A B : MatrixAlgOpObj.{u}) : Type u where
  /-- Underlying unital conjugate-linear map in the Heisenberg picture. -/
  toSemilinearMap :
    Matrix B.Index B.Index ℂ →ₛₗ[starRingEnd ℂ] Matrix A.Index A.Index ℂ
  map_one' : toSemilinearMap 1 = 1

namespace MatrixAlgOpObj

open scoped Kronecker

instance : Category.{u, u + 1} MatrixAlgOpObj.{u} where
  Hom := MatrixAlgOpEvenHom
  id A :=
    { toLinearMap := LinearMap.id
      map_one' := rfl }
  comp f g :=
    { toLinearMap := f.toLinearMap.comp g.toLinearMap
      map_one' := by simp [f.map_one', g.map_one'] }

@[ext]
theorem hom_ext {A B : MatrixAlgOpObj.{u}} {f g : A ⟶ B}
    (h : ∀ X, f.toLinearMap X = g.toLinearMap X) : f = g :=
  MatrixAlgOpEvenHom.ext (LinearMap.ext h)

@[ext]
theorem odd_hom_ext {A B : MatrixAlgOpObj.{u}} {f g : MatrixAlgOpOddHom A B}
    (h : ∀ X, f.toSemilinearMap X = g.toSemilinearMap X) : f = g :=
  MatrixAlgOpOddHom.ext (LinearMap.ext h)

@[simp]
theorem id_toLinearMap (A : MatrixAlgOpObj.{u}) (X : Matrix A.Index A.Index ℂ) :
    (𝟙 A : A ⟶ A).toLinearMap X = X :=
  rfl

@[simp]
theorem comp_toLinearMap {A B C : MatrixAlgOpObj.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (X : Matrix C.Index C.Index ℂ) :
    (f ≫ g).toLinearMap X = f.toLinearMap (g.toLinearMap X) :=
  rfl

/-- Tensor product of matrix algebras $\mathcal{M}_m(\mathbb{C}) \otimes \mathcal{M}_n(\mathbb{C})
\cong \mathcal{M}_{m \times n}(\mathbb{C})$. -/
def tensorObj (A B : MatrixAlgOpObj.{u}) : MatrixAlgOpObj.{u} where
  Index := A.Index × B.Index

/-- Tensor unit $\mathbb{C} \cong \mathcal{M}_1(\mathbb{C})$. -/
def unitObj : MatrixAlgOpObj.{u} where
  Index := PUnit.{u + 1}

theorem matrix_prod_eq_sum_kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (X : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) :
    X = ∑ p : n₁ × n₂, ∑ q : n₁ × n₂,
      X p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.single_kronecker_single, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]

theorem linearMap_kronecker_ext {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {F G : Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] M}
    (h : ∀ (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ), F (A ⊗ₖ B) = G (A ⊗ₖ B)) :
    F = G := by
  classical
  cases nonempty_fintype n₁
  cases nonempty_fintype n₂
  ext X
  conv_lhs => rw [matrix_prod_eq_sum_kronecker X]
  conv_rhs => rw [matrix_prod_eq_sum_kronecker X]
  simp [map_sum, map_smul, h]

theorem semilinearMap_kronecker_ext {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {F G : Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₛₗ[starRingEnd ℂ] M}
    (h : ∀ (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ), F (A ⊗ₖ B) = G (A ⊗ₖ B)) :
    F = G := by
  classical
  cases nonempty_fintype n₁
  cases nonempty_fintype n₂
  ext X
  conv_lhs => rw [matrix_prod_eq_sum_kronecker X]
  conv_rhs => rw [matrix_prod_eq_sum_kronecker X]
  simp [map_sum, map_smulₛₗ, h]

/-- Unital $\mathbb{C}$-linear tensor product of two unital $\mathbb{C}$-linear maps on matrix
algebras, sending `A ⊗ₖ B` to `F A ⊗ₖ G B`. -/
def tensorLinearMap {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ where
  toFun X := Matrix.of fun (i : m₁ × m₂) (j : m₁ × m₂) =>
    ∑ p : n₁ × n₂, ∑ q : n₁ × n₂,
      X p q * F (Matrix.single p.1 q.1 (1 : ℂ)) i.1 j.1 *
        G (Matrix.single p.2 q.2 (1 : ℂ)) i.2 j.2
  map_add' X Y := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]

theorem sum_kronecker {ι m₁ n₁ m₂ n₂ : Type*} (s : Finset ι)
    (A : ι → Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Matrix.add_kronecker, ih]

theorem kronecker_sum {ι m₁ n₁ m₂ n₂ : Type*} (A : Matrix m₁ n₁ ℂ)
    (s : Finset ι) (B : ι → Matrix m₂ n₂ ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Matrix.kronecker_add, ih]

theorem tensorLinearMap_kronecker_single {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)
    (p₁ q₁ : n₁) (p₂ q₂ : n₂) :
    tensorLinearMap F G (Matrix.single p₁ q₁ (1 : ℂ) ⊗ₖ Matrix.single p₂ q₂ (1 : ℂ)) =
      F (Matrix.single p₁ q₁ (1 : ℂ)) ⊗ₖ G (Matrix.single p₂ q₂ (1 : ℂ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tensorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, ite_and]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  simp

theorem tensorLinearMap_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) :
    tensorLinearMap F G (A ⊗ₖ B) = F A ⊗ₖ G B := by
  have hA : A = ∑ i : n₁, ∑ j : n₁, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp [Matrix.smul_single]
  have hB : B = ∑ i : n₂, ∑ j : n₂, B i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp [Matrix.smul_single]
  conv_lhs => rw [hA, hB]
  conv_rhs => rw [hA, hB]
  simp only [sum_kronecker, kronecker_sum, Matrix.smul_kronecker, Matrix.kronecker_smul,
    map_sum, map_smul, tensorLinearMap_kronecker_single]

/-- Unital conjugate-linear tensor product of two unital conjugate-linear maps on matrix
algebras (Example 2.7). -/
def tensorSemilinearMap {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₂ m₂ ℂ) :
    Matrix (n₁ × n₂) (n₁ × n₂) ℂ →ₛₗ[starRingEnd ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ where
  toFun X := Matrix.of fun (i : m₁ × m₂) (j : m₁ × m₂) =>
    ∑ p : n₁ × n₂, ∑ q : n₁ × n₂,
      star (X p q) * F (Matrix.single p.1 q.1 (1 : ℂ)) i.1 j.1 *
        G (Matrix.single p.2 q.2 (1 : ℂ)) i.2 j.2
  map_add' X Y := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.of_apply, Matrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply,
      mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]

theorem tensorSemilinearMap_kronecker_single {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₂ m₂ ℂ)
    (p₁ q₁ : n₁) (p₂ q₂ : n₂) :
    tensorSemilinearMap F G (Matrix.single p₁ q₁ (1 : ℂ) ⊗ₖ Matrix.single p₂ q₂ (1 : ℂ)) =
      F (Matrix.single p₁ q₁ (1 : ℂ)) ⊗ₖ G (Matrix.single p₂ q₂ (1 : ℂ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [tensorSemilinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, ite_and, star_mul']
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p₁, Finset.sum_eq_single p₂,
    Finset.sum_eq_single q₁, Finset.sum_eq_single q₂]
  · simp
  · intro b₂ _ hb₂; simp [Ne.symm hb₂]
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro b₁ _ hb₁; simp [Ne.symm hb₁]
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro a₂ _ ha₂; simp [Ne.symm ha₂]
  · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro a₁ _ ha₁; simp [Ne.symm ha₁]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem tensorSemilinearMap_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (F : Matrix n₁ n₁ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₁ m₁ ℂ)
    (G : Matrix n₂ n₂ ℂ →ₛₗ[starRingEnd ℂ] Matrix m₂ m₂ ℂ)
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) :
    tensorSemilinearMap F G (A ⊗ₖ B) = F A ⊗ₖ G B := by
  have hA : A = ∑ i : n₁, ∑ j : n₁, A i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp [Matrix.smul_single]
  have hB : B = ∑ i : n₂, ∑ j : n₂, B i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp [Matrix.smul_single]
  conv_lhs => rw [hA, hB]
  conv_rhs => rw [hA, hB]
  simp only [sum_kronecker, kronecker_sum, Matrix.smul_kronecker, Matrix.kronecker_smul,
    map_sum, map_smulₛₗ, starRingEnd_apply, tensorSemilinearMap_kronecker_single]

theorem one_kronecker_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    ((1 : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) = (1 : Matrix (m × n) (m × n) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq, ite_and]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]

/-- Unital $\mathbb{C}$-linear map induced by a bijection of matrix indices
`e : A.Index ≃ B.Index`. -/
def reindexEven {A B : MatrixAlgOpObj.{u}} (e : A.Index ≃ B.Index) : A ⟶ B where
  toLinearMap :=
    { toFun := fun X => Matrix.of fun i j => X (e i) (e j)
      map_add' := fun X Y => by ext; simp
      map_smul' := fun c X => by ext; simp }
  map_one' := by
    ext i j
    simp [Matrix.one_apply]

theorem reindexEven_comp_symm {A B : MatrixAlgOpObj.{u}} (e : A.Index ≃ B.Index) :
    reindexEven e ≫ reindexEven e.symm = 𝟙 A := by
  apply hom_ext; intro X; ext i j
  simp [reindexEven]

theorem reindexEven_symm_comp {A B : MatrixAlgOpObj.{u}} (e : A.Index ≃ B.Index) :
    reindexEven e.symm ≫ reindexEven e = 𝟙 B := by
  apply hom_ext; intro X; ext i j
  simp [reindexEven]

/-- Odd involution `*_A : A ⟶₁ A` in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ is
conjugate transposition `X ↦ Xᴴ`. -/
def conjTransposeOdd (A : MatrixAlgOpObj.{u}) : MatrixAlgOpOddHom A A where
  toSemilinearMap :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c X => by
        ext i j
        simp [Matrix.conjTranspose_apply] }
  map_one' := Matrix.conjTranspose_one

/-- Tensor product of even morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$. -/
def tensorEvenHom {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    tensorObj A₁ A₂ ⟶ tensorObj B₁ B₂ where
  toLinearMap := tensorLinearMap f.toLinearMap g.toLinearMap
  map_one' := by
    change tensorLinearMap f.toLinearMap g.toLinearMap 1 = 1
    rw [← one_kronecker_one, tensorLinearMap_kronecker]
    simp [f.map_one', g.map_one']

instance : MonoidalCategoryStruct MatrixAlgOpObj.{u} where
  tensorObj := tensorObj
  whiskerLeft A {_ _} g := tensorEvenHom (𝟙 A) g
  whiskerRight f B := tensorEvenHom f (𝟙 B)
  tensorHom := tensorEvenHom
  tensorUnit := unitObj
  associator A B C :=
    { hom := reindexEven (Equiv.prodAssoc A.Index B.Index C.Index)
      inv := reindexEven (Equiv.prodAssoc A.Index B.Index C.Index).symm
      hom_inv_id := by apply hom_ext; intro X; ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; rfl
      inv_hom_id := by apply hom_ext; intro X; ext ⟨a, ⟨b, c⟩⟩ ⟨a', ⟨b', c'⟩⟩; rfl }
  leftUnitor A :=
    { hom := reindexEven (Equiv.punitProd A.Index)
      inv := reindexEven (Equiv.punitProd A.Index).symm
      hom_inv_id := by apply hom_ext; intro X; ext ⟨u, a⟩ ⟨u', a'⟩; rfl
      inv_hom_id := by apply hom_ext; intro X; ext a a'; rfl }
  rightUnitor A :=
    { hom := reindexEven (Equiv.prodPUnit A.Index)
      inv := reindexEven (Equiv.prodPUnit A.Index).symm
      hom_inv_id := by apply hom_ext; intro X; ext ⟨a, u⟩ ⟨a', u'⟩; rfl
      inv_hom_id := by apply hom_ext; intro X; ext a a'; rfl }

/-- Kronecker product typed on `(A ⊗ B).Index` so monoidal operations unify at reducible
transparency. -/
def kroneckerTensor (A B : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ) :
    Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ :=
  X ⊗ₖ Y

theorem kroneckerTensor_eq_sum_single {A B : MatrixAlgOpObj.{u}}
    (X : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) :
    X = ∑ p : A.Index × B.Index, ∑ q : A.Index × B.Index,
      X p q •
        kroneckerTensor A B (Matrix.single p.1 q.1 (1 : ℂ)) (Matrix.single p.2 q.2 (1 : ℂ)) :=
  matrix_prod_eq_sum_kronecker X

theorem sum_kroneckerTensor {ι : Type*} (A B : MatrixAlgOpObj.{u})
    (s : Finset ι) (X : ι → Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ) :
    kroneckerTensor A B (∑ i ∈ s, X i) Y = ∑ i ∈ s, kroneckerTensor A B (X i) Y :=
  sum_kronecker s X Y

theorem smul_kroneckerTensor (A B : MatrixAlgOpObj.{u})
    (c : ℂ) (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ) :
    kroneckerTensor A B (c • X) Y = c • kroneckerTensor A B X Y :=
  Matrix.smul_kronecker c X Y

theorem kroneckerTensor_sum {ι : Type*} (A B : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (s : Finset ι) (Y : ι → Matrix B.Index B.Index ℂ) :
    kroneckerTensor A B X (∑ i ∈ s, Y i) = ∑ i ∈ s, kroneckerTensor A B X (Y i) :=
  kronecker_sum X s Y

theorem kroneckerTensor_smul (A B : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (c : ℂ) (Y : Matrix B.Index B.Index ℂ) :
    kroneckerTensor A B X (c • Y) = c • kroneckerTensor A B X Y :=
  Matrix.kronecker_smul c X Y

theorem evenHom_kronecker_ext {A B₁ B₂ : MatrixAlgOpObj.{u}} {f g : A ⟶ B₁ ⊗ B₂}
    (h : ∀ (X : Matrix B₁.Index B₁.Index ℂ) (Y : Matrix B₂.Index B₂.Index ℂ),
      f.toLinearMap (kroneckerTensor B₁ B₂ X Y) = g.toLinearMap (kroneckerTensor B₁ B₂ X Y)) :
    f = g := by
  apply MatrixAlgOpEvenHom.ext
  exact linearMap_kronecker_ext (n₁ := B₁.Index) (n₂ := B₂.Index) h

theorem oddHom_kronecker_ext {A B₁ B₂ : MatrixAlgOpObj.{u}}
    {f g : MatrixAlgOpOddHom A (B₁ ⊗ B₂)}
    (h : ∀ (X : Matrix B₁.Index B₁.Index ℂ) (Y : Matrix B₂.Index B₂.Index ℂ),
      f.toSemilinearMap (kroneckerTensor B₁ B₂ X Y) =
        g.toSemilinearMap (kroneckerTensor B₁ B₂ X Y)) :
    f = g := by
  apply MatrixAlgOpOddHom.ext
  exact semilinearMap_kronecker_ext (n₁ := B₁.Index) (n₂ := B₂.Index) h

@[simp]
theorem tensorEvenHom_toLinearMap_kronecker {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (X : Matrix B₁.Index B₁.Index ℂ) (Y : Matrix B₂.Index B₂.Index ℂ) :
    (tensorEvenHom f g).toLinearMap (kroneckerTensor B₁ B₂ X Y) =
      kroneckerTensor A₁ A₂ (f.toLinearMap X) (g.toLinearMap Y) :=
  tensorLinearMap_kronecker f.toLinearMap g.toLinearMap X Y

@[simp]
theorem tensorHom_toLinearMap_kronecker {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (X : Matrix B₁.Index B₁.Index ℂ) (Y : Matrix B₂.Index B₂.Index ℂ) :
    (f ⊗ₘ g).toLinearMap (kroneckerTensor B₁ B₂ X Y) =
      kroneckerTensor A₁ A₂ (f.toLinearMap X) (g.toLinearMap Y) :=
  tensorLinearMap_kronecker f.toLinearMap g.toLinearMap X Y

@[simp]
theorem whiskerLeft_toLinearMap_kronecker (A : MatrixAlgOpObj.{u}) {B C : MatrixAlgOpObj.{u}}
    (g : B ⟶ C) (X : Matrix A.Index A.Index ℂ) (Y : Matrix C.Index C.Index ℂ) :
    (A ◁ g).toLinearMap (kroneckerTensor A C X Y) =
      kroneckerTensor A B X (g.toLinearMap Y) :=
  tensorLinearMap_kronecker LinearMap.id g.toLinearMap X Y

@[simp]
theorem whiskerRight_toLinearMap_kronecker {A B : MatrixAlgOpObj.{u}}
    (f : A ⟶ B) (C : MatrixAlgOpObj.{u})
    (X : Matrix B.Index B.Index ℂ) (Y : Matrix C.Index C.Index ℂ) :
    (f ▷ C).toLinearMap (kroneckerTensor B C X Y) =
      kroneckerTensor A C (f.toLinearMap X) Y :=
  tensorLinearMap_kronecker f.toLinearMap LinearMap.id X Y

@[simp]
theorem associator_hom_kronecker (A B C : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ)
    (Z : Matrix C.Index C.Index ℂ) :
    (α_ A B C).hom.toLinearMap (kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z)) =
      kroneckerTensor (A ⊗ B) C (kroneckerTensor A B X Y) Z := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  exact (mul_assoc (X a a') (Y b b') (Z c c')).symm

@[simp]
theorem associator_inv_kronecker (A B C : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ)
    (Z : Matrix C.Index C.Index ℂ) :
    (α_ A B C).inv.toLinearMap (kroneckerTensor (A ⊗ B) C (kroneckerTensor A B X Y) Z) =
      kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z) := by
  ext ⟨a, ⟨b, c⟩⟩ ⟨a', ⟨b', c'⟩⟩
  exact mul_assoc (X a a') (Y b b') (Z c c')

theorem tensorEvenHom_apply {A₁ B₁ A₂ B₂ : MatrixAlgOpObj.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂)
    (X : Matrix (B₁ ⊗ B₂).Index (B₁ ⊗ B₂).Index ℂ)
    (i j : A₁.Index × A₂.Index) :
    (tensorEvenHom f g).toLinearMap X i j =
      ∑ p : B₁.Index × B₂.Index, ∑ q : B₁.Index × B₂.Index,
        X p q * f.toLinearMap (Matrix.single p.1 q.1 (1 : ℂ)) i.1 j.1 *
          g.toLinearMap (Matrix.single p.2 q.2 (1 : ℂ)) i.2 j.2 :=
  rfl

theorem associator_hom_apply (A B C : MatrixAlgOpObj.{u})
    (X : Matrix (A ⊗ (B ⊗ C)).Index (A ⊗ (B ⊗ C)).Index ℂ)
    (a : A.Index) (b : B.Index) (c : C.Index) (a' : A.Index) (b' : B.Index) (c' : C.Index) :
    (α_ A B C).hom.toLinearMap X ((a, b), c) ((a', b'), c') = X (a, (b, c)) (a', (b', c')) :=
  rfl

theorem leftUnitor_hom_apply (A : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (u u' : PUnit.{u + 1}) (a a' : A.Index) :
    (λ_ A).hom.toLinearMap X (u, a) (u', a') = X a a' :=
  rfl

theorem rightUnitor_hom_apply (A : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (a a' : A.Index) (u u' : PUnit.{u + 1}) :
    (ρ_ A).hom.toLinearMap X (a, u) (a', u') = X a a' :=
  rfl

@[simp]
theorem leftUnitor_hom_kronecker (A : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) :
    (λ_ A).hom.toLinearMap X = kroneckerTensor (𝟙_ MatrixAlgOpObj.{u}) A 1 X := by
  ext ⟨u, a⟩ ⟨u', a'⟩
  have hu : u = PUnit.unit := rfl
  have hu' : u' = PUnit.unit := rfl
  subst hu; subst hu'
  change X a a' = (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit * X a a'
  simp

@[simp]
theorem rightUnitor_hom_kronecker (A : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) :
    (ρ_ A).hom.toLinearMap X = kroneckerTensor A (𝟙_ MatrixAlgOpObj.{u}) X 1 := by
  ext ⟨a, u⟩ ⟨a', u'⟩
  have hu : u = PUnit.unit := rfl
  have hu' : u' = PUnit.unit := rfl
  subst hu; subst hu'
  change X a a' = X a a' * (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit
  simp

theorem pentagon_matrixAlgOpObj (W X Y Z : MatrixAlgOpObj.{u}) :
    ((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom) =
      ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) := by
  apply evenHom_kronecker_ext; intro W_mat XYZ
  conv_lhs => rw [kroneckerTensor_eq_sum_single (A := X) (B := Y ⊗ Z) XYZ]
  conv_rhs => rw [kroneckerTensor_eq_sum_single (A := X) (B := Y ⊗ Z) XYZ]
  simp only [comp_toLinearMap, kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
  refine congrArg (fun M => XYZ p₁ q₁ • M) ?_
  have h3 : ∀ (X_mat : Matrix X.Index X.Index ℂ) (YZ : Matrix (Y ⊗ Z).Index (Y ⊗ Z).Index ℂ),
      ((α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom).toLinearMap
          (kroneckerTensor W (X ⊗ (Y ⊗ Z)) W_mat (kroneckerTensor X (Y ⊗ Z) X_mat YZ)) =
        ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom).toLinearMap
          (kroneckerTensor W (X ⊗ (Y ⊗ Z)) W_mat (kroneckerTensor X (Y ⊗ Z) X_mat YZ)) := by
    intro X_mat YZ
    conv_lhs => rw [kroneckerTensor_eq_sum_single (A := Y) (B := Z) YZ]
    conv_rhs => rw [kroneckerTensor_eq_sum_single (A := Y) (B := Z) YZ]
    simp only [comp_toLinearMap, kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    refine congrArg (fun M => YZ p₂ q₂ • M) ?_
    rw [whiskerLeft_toLinearMap_kronecker, associator_hom_kronecker,
      associator_hom_kronecker, whiskerRight_toLinearMap_kronecker,
      associator_hom_kronecker, associator_hom_kronecker, associator_hom_kronecker]
  exact h3 (Matrix.single p₁.1 q₁.1 (1 : ℂ)) (Matrix.single p₁.2 q₁.2 (1 : ℂ))

instance : MonoidalCategory MatrixAlgOpObj.{u} where
  tensorHom_def f g := by
    apply evenHom_kronecker_ext; intro X Y
    rw [tensorHom_toLinearMap_kronecker, comp_toLinearMap,
      whiskerLeft_toLinearMap_kronecker, whiskerRight_toLinearMap_kronecker]
  id_tensorHom_id A B := by
    apply evenHom_kronecker_ext; intro X Y
    rw [tensorHom_toLinearMap_kronecker, id_toLinearMap, id_toLinearMap, id_toLinearMap]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply evenHom_kronecker_ext; intro X Y
    rw [comp_toLinearMap, tensorHom_toLinearMap_kronecker, tensorHom_toLinearMap_kronecker,
      tensorHom_toLinearMap_kronecker, comp_toLinearMap, comp_toLinearMap]
  whiskerLeft_id A B := by
    apply evenHom_kronecker_ext; intro X Y
    rw [whiskerLeft_toLinearMap_kronecker, id_toLinearMap, id_toLinearMap]
  id_whiskerRight A B := by
    apply evenHom_kronecker_ext; intro X Y
    rw [whiskerRight_toLinearMap_kronecker, id_toLinearMap, id_toLinearMap]
  associator_naturality f₁ f₂ f₃ := by
    apply evenHom_kronecker_ext; intro X YZ
    conv_lhs => rw [kroneckerTensor_eq_sum_single YZ]
    conv_rhs => rw [kroneckerTensor_eq_sum_single YZ]
    simp only [comp_toLinearMap, kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1
    rw [tensorHom_toLinearMap_kronecker, tensorHom_toLinearMap_kronecker, associator_hom_kronecker,
      tensorHom_toLinearMap_kronecker, tensorHom_toLinearMap_kronecker, associator_hom_kronecker]
  leftUnitor_naturality {X Y} f := by
    apply hom_ext; intro M
    rw [comp_toLinearMap, leftUnitor_hom_kronecker, whiskerLeft_toLinearMap_kronecker,
      comp_toLinearMap, leftUnitor_hom_kronecker]
  rightUnitor_naturality {X Y} f := by
    apply hom_ext; intro M
    rw [comp_toLinearMap, rightUnitor_hom_kronecker, whiskerRight_toLinearMap_kronecker,
      comp_toLinearMap, rightUnitor_hom_kronecker]
  pentagon W X Y Z := pentagon_matrixAlgOpObj W X Y Z
  triangle X Y := by
    apply evenHom_kronecker_ext; intro M N
    rw [comp_toLinearMap, whiskerLeft_toLinearMap_kronecker, leftUnitor_hom_kronecker,
      associator_hom_kronecker, whiskerRight_toLinearMap_kronecker, rightUnitor_hom_kronecker]

theorem triple_left_kronecker_ext {D A B C : MatrixAlgOpObj.{u}} {f g : D ⟶ (A ⊗ B) ⊗ C}
    (h : ∀ (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ)
      (Z : Matrix C.Index C.Index ℂ),
      f.toLinearMap (kroneckerTensor (A ⊗ B) C (kroneckerTensor A B X Y) Z) =
        g.toLinearMap (kroneckerTensor (A ⊗ B) C (kroneckerTensor A B X Y) Z)) :
    f = g := by
  apply evenHom_kronecker_ext; intro XY Z
  conv_lhs => rw [kroneckerTensor_eq_sum_single XY]
  conv_rhs => rw [kroneckerTensor_eq_sum_single XY]
  simp only [sum_kroneckerTensor, smul_kroneckerTensor, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  refine congrArg (fun M : Matrix D.Index D.Index ℂ => XY p q • M) ?_
  exact h (Matrix.single p.1 q.1 (1 : ℂ)) (Matrix.single p.2 q.2 (1 : ℂ)) Z

theorem triple_right_kronecker_ext {D A B C : MatrixAlgOpObj.{u}} {f g : D ⟶ A ⊗ (B ⊗ C)}
    (h : ∀ (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ)
      (Z : Matrix C.Index C.Index ℂ),
      f.toLinearMap (kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z)) =
        g.toLinearMap (kroneckerTensor A (B ⊗ C) X (kroneckerTensor B C Y Z))) :
    f = g := by
  apply evenHom_kronecker_ext; intro X YZ
  conv_lhs => rw [kroneckerTensor_eq_sum_single YZ]
  conv_rhs => rw [kroneckerTensor_eq_sum_single YZ]
  simp only [kroneckerTensor_sum, kroneckerTensor_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  refine congrArg (fun M : Matrix D.Index D.Index ℂ => YZ p q • M) ?_
  exact h X (Matrix.single p.1 q.1 (1 : ℂ)) (Matrix.single p.2 q.2 (1 : ℂ))

theorem reindex_prodComm_kronecker (A B : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ) :
    (reindexEven (Equiv.prodComm A.Index B.Index)).toLinearMap (kroneckerTensor B A Y X) =
      kroneckerTensor A B X Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kroneckerTensor, reindexEven, Matrix.kroneckerMap_apply]
  exact mul_comm (Y b b') (X a a')

/-- Swap isomorphism `A ⊗ B ≅ B ⊗ A` induced by `Equiv.prodComm`. -/
def braidingIso (A B : MatrixAlgOpObj.{u}) : A ⊗ B ≅ B ⊗ A where
  hom := reindexEven (A := A ⊗ B) (B := B ⊗ A) (Equiv.prodComm A.Index B.Index)
  inv := reindexEven (A := B ⊗ A) (B := A ⊗ B) (Equiv.prodComm A.Index B.Index).symm
  hom_inv_id := reindexEven_comp_symm (A := A ⊗ B) (B := B ⊗ A) (Equiv.prodComm A.Index B.Index)
  inv_hom_id := reindexEven_symm_comp (A := A ⊗ B) (B := B ⊗ A) (Equiv.prodComm A.Index B.Index)

instance : BraidedCategory MatrixAlgOpObj.{u} where
  braiding := braidingIso
  braiding_naturality_left f C := by
    apply evenHom_kronecker_ext; intro Y X
    change (f ▷ C ≫ (braidingIso _ C).hom).toLinearMap (kroneckerTensor C _ Y X) =
      ((braidingIso _ C).hom ≫ C ◁ f).toLinearMap (kroneckerTensor C _ Y X)
    dsimp only [braidingIso]
    rw [comp_toLinearMap, reindex_prodComm_kronecker, whiskerRight_toLinearMap_kronecker,
      comp_toLinearMap, whiskerLeft_toLinearMap_kronecker, reindex_prodComm_kronecker]
  braiding_naturality_right A {Y Z} f := by
    apply evenHom_kronecker_ext; intro Z_mat X
    change (A ◁ f ≫ (braidingIso A _).hom).toLinearMap (kroneckerTensor _ A Z_mat X) =
      ((braidingIso A _).hom ≫ f ▷ A).toLinearMap (kroneckerTensor _ A Z_mat X)
    dsimp only [braidingIso]
    rw [comp_toLinearMap, reindex_prodComm_kronecker, whiskerLeft_toLinearMap_kronecker,
      comp_toLinearMap, whiskerRight_toLinearMap_kronecker, reindex_prodComm_kronecker]
  hexagon_forward A B C := by
    apply triple_right_kronecker_ext
    intro B_mat C_mat A_mat
    change ((α_ A B C).hom ≫ (braidingIso A (B ⊗ C)).hom ≫ (α_ B C A).hom).toLinearMap _ =
      ((braidingIso A B).hom ▷ C ≫ (α_ B A C).hom ≫ B ◁ (braidingIso A C).hom).toLinearMap _
    dsimp only [braidingIso]
    simp only [comp_toLinearMap, associator_hom_kronecker, reindex_prodComm_kronecker,
      whiskerLeft_toLinearMap_kronecker, whiskerRight_toLinearMap_kronecker]
  hexagon_reverse A B C := by
    apply triple_left_kronecker_ext
    intro C_mat A_mat B_mat
    change ((α_ A B C).inv ≫ (braidingIso (A ⊗ B) C).hom ≫ (α_ C A B).inv).toLinearMap _ =
      (A ◁ (braidingIso B C).hom ≫ (α_ A C B).inv ≫ (braidingIso A C).hom ▷ B).toLinearMap _
    dsimp only [braidingIso]
    simp only [comp_toLinearMap, associator_inv_kronecker, reindex_prodComm_kronecker,
      whiskerLeft_toLinearMap_kronecker, whiskerRight_toLinearMap_kronecker]

@[simp]
theorem braiding_hom_kronecker (A B : MatrixAlgOpObj.{u})
    (X : Matrix A.Index A.Index ℂ) (Y : Matrix B.Index B.Index ℂ) :
    (β_ A B).hom.toLinearMap (kroneckerTensor B A Y X) = kroneckerTensor A B X Y := by
  change (braidingIso A B).hom.toLinearMap (kroneckerTensor B A Y X) = kroneckerTensor A B X Y
  exact reindex_prodComm_kronecker A B X Y

instance : SymmetricCategory MatrixAlgOpObj.{u} where
  symmetry A B := by
    apply evenHom_kronecker_ext; intro X Y
    rw [comp_toLinearMap, braiding_hom_kronecker, braiding_hom_kronecker, id_toLinearMap]

end MatrixAlgOpObj

end Papers.arxiv_2102_01529
