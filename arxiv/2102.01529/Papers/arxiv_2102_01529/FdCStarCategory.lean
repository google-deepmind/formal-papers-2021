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

public import PaperLib.Analysis.CStarAlgebra.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import «Papers».arxiv_2102_01529.QuantumMarkov

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real

/-!
# Quantum Markov Category of Finite-Dimensional $C^*$-Algebras (Example 2.7)

This module formalizes Example 2.7 of Arthur J. Parzygnat, *Conditional Distributions for
Quantum Systems* (`arXiv:2102.01529v3`), at full finite-dimensional $C^*$-algebra generality
(finite direct sums of complex matrix algebras $\bigoplus_b \mathcal{M}_{n_b}(\mathbb{C})$),
constructing the $\mathbb{Z}_2$-graded symmetric monoidal, quantum CD, and quantum Markov category
$\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$.

## Main declarations

* `FdCStarAlgOpObj`, `FdCStarAlg`, `FdCStarAlgOpEvenHom`, `FdCStarAlgOpOddHom` — objects,
  underlying $*$-algebras, and unital linear (even) / conjugate-linear (odd) morphisms.
* `instQuantumCDCategoryFdCStarAlgOpObj`, `instQuantumMarkovCategoryFdCStarAlgOpObj` — quantum CD
  and quantum Markov category structures on `FdCStarAlgOpObj` (Example 2.7).
* `isStarPreserving_iff_maps_isHermitian` — $*$-preservation iff preserving self-adjointness.
* `fdCStar_directSum_witness` — non-degenerate witness on
  $\mathbb{C} \oplus \mathcal{M}_2(\mathbb{C})$.
* `exists_fdCStarAlgOpObj_starAlgEquiv`, `exists_fdCStarAlgOpObj_ulift_starAlgEquiv` —
  Artin–Wedderburn grounding of `FdCStarAlgOpObj` in arbitrary finite-dimensional unital
  $C^*$-algebras (Example 2.7, Footnote 5).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj

open scoped Papers.arxiv_2102_01529 Kronecker TensorProduct

universe u

/-- Objects of $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ (Example 2.7, Footnote 5):
finite direct sums $\bigoplus_b \mathcal{M}_{n_b}(\mathbb{C})$ of complex matrix algebras. -/
structure FdCStarAlgOpObj : Type (u + 1) where
  /-- Finite index type of direct-sum matrix blocks. -/
  Block : Type u
  /-- `Fintype` instance on `Block`. -/
  [blockFintype : Fintype Block]
  /-- `DecidableEq` instance on `Block`. -/
  [blockDecidableEq : DecidableEq Block]
  /-- Matrix dimension index type for each block `b : Block`. -/
  Dim : Block → Type u
  /-- `Fintype` instance on `Dim b`. -/
  [dimFintype : ∀ b, Fintype (Dim b)]
  /-- `DecidableEq` instance on `Dim b`. -/
  [dimDecidableEq : ∀ b, DecidableEq (Dim b)]

/-- Scoped `Fintype` instance on `A.Block`. -/
scoped instance instFintypeFdCStarBlock (A : FdCStarAlgOpObj.{u}) : Fintype A.Block :=
  A.blockFintype

/-- Scoped `DecidableEq` instance on `A.Block`. -/
scoped instance instDecidableEqFdCStarBlock (A : FdCStarAlgOpObj.{u}) : DecidableEq A.Block :=
  A.blockDecidableEq

/-- Scoped `Fintype` instance on `A.Dim b`. -/
scoped instance instFintypeFdCStarDim (A : FdCStarAlgOpObj.{u}) (b : A.Block) :
    Fintype (A.Dim b) := A.dimFintype b

/-- Scoped `DecidableEq` instance on `A.Dim b`. -/
scoped instance instDecidableEqFdCStarDim (A : FdCStarAlgOpObj.{u}) (b : A.Block) :
    DecidableEq (A.Dim b) := A.dimDecidableEq b

/-- Underlying finite-dimensional unital $C^*$-algebra $\bigoplus_b \mathcal{M}_{n_b}(\mathbb{C})$
of an object `A : FdCStarAlgOpObj`. -/
abbrev FdCStarAlg (A : FdCStarAlgOpObj.{u}) : Type u :=
  ∀ b : A.Block, Matrix (A.Dim b) (A.Dim b) ℂ

/-- Even morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ from `A` to `B`:
unital $\mathbb{C}$-linear maps `FdCStarAlg B →ₗ[ℂ] FdCStarAlg A` (reversed arrow direction). -/
@[ext] structure FdCStarAlgOpEvenHom (A B : FdCStarAlgOpObj.{u}) : Type u where
  /-- Underlying unital $\mathbb{C}$-linear map in the Heisenberg picture. -/
  toLinearMap : FdCStarAlg B →ₗ[ℂ] FdCStarAlg A
  map_one' : toLinearMap 1 = 1

/-- Odd morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ from `A` to `B`:
unital conjugate-linear maps `FdCStarAlg B →ₛₗ[starRingEnd ℂ] FdCStarAlg A`. -/
@[ext] structure FdCStarAlgOpOddHom (A B : FdCStarAlgOpObj.{u}) : Type u where
  /-- Underlying unital conjugate-linear map in the Heisenberg picture. -/
  toSemilinearMap : FdCStarAlg B →ₛₗ[starRingEnd ℂ] FdCStarAlg A
  map_one' : toSemilinearMap 1 = 1

namespace FdCStarAlgOpObj

instance : Category.{u, u + 1} FdCStarAlgOpObj.{u} where
  Hom := FdCStarAlgOpEvenHom
  id _ := { toLinearMap := LinearMap.id, map_one' := rfl }
  comp f g := { toLinearMap := f.toLinearMap.comp g.toLinearMap
                map_one' := by simp [f.map_one', g.map_one'] }

@[ext] theorem hom_ext {A B : FdCStarAlgOpObj.{u}} {f g : A ⟶ B}
    (h : ∀ X, f.toLinearMap X = g.toLinearMap X) : f = g :=
  FdCStarAlgOpEvenHom.ext (LinearMap.ext h)

@[ext] theorem odd_hom_ext {A B : FdCStarAlgOpObj.{u}} {f g : FdCStarAlgOpOddHom A B}
    (h : ∀ X, f.toSemilinearMap X = g.toSemilinearMap X) : f = g :=
  FdCStarAlgOpOddHom.ext (LinearMap.ext h)

@[simp] theorem id_toLinearMap (A : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) :
    (𝟙 A : A ⟶ A).toLinearMap X = X := rfl

@[simp] theorem comp_toLinearMap {A B C : FdCStarAlgOpObj.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (X : FdCStarAlg C) : (f ≫ g).toLinearMap X = f.toLinearMap (g.toLinearMap X) := rfl

/-- Tensor product of finite-dimensional $C^*$-algebras. -/
@[reducible] def tensorObj (A B : FdCStarAlgOpObj.{u}) : FdCStarAlgOpObj.{u} where
  Block := A.Block × B.Block
  Dim p := A.Dim p.1 × B.Dim p.2

/-- Monoidal unit $\mathbb{C} \cong \mathcal{M}_1(\mathbb{C})$. -/
@[reducible] def unitObj : FdCStarAlgOpObj.{u} where
  Block := PUnit.{u + 1}
  Dim _ := PUnit.{u + 1}

/-- Blockwise Kronecker tensor product `X ⊗ₖ Y` in `FdCStarAlg (tensorObj A B)`. -/
def blockKron (A B : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) (Y : FdCStarAlg B) :
    FdCStarAlg (tensorObj A B) := fun p => X p.1 ⊗ₖ Y p.2

theorem sum_blockKron {ι : Type*} (A B : FdCStarAlgOpObj.{u}) (s : Finset ι)
    (X : ι → FdCStarAlg A) (Y : FdCStarAlg B) :
    blockKron A B (∑ i ∈ s, X i) Y = ∑ i ∈ s, blockKron A B (X i) Y := by
  funext p; ext i j; simp [blockKron, Finset.sum_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem blockKron_sum {ι : Type*} (A B : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A)
    (s : Finset ι) (Y : ι → FdCStarAlg B) :
    blockKron A B X (∑ i ∈ s, Y i) = ∑ i ∈ s, blockKron A B X (Y i) := by
  funext p; ext i j; simp [blockKron, Finset.sum_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem smul_blockKron (A B : FdCStarAlgOpObj.{u}) (c : ℂ) (X : FdCStarAlg A)
    (Y : FdCStarAlg B) : blockKron A B (c • X) Y = c • blockKron A B X Y := by
  funext p; exact Matrix.smul_kronecker c (X p.1) (Y p.2)

theorem blockKron_smul (A B : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) (c : ℂ)
    (Y : FdCStarAlg B) : blockKron A B X (c • Y) = c • blockKron A B X Y := by
  funext p; exact Matrix.kronecker_smul c (X p.1) (Y p.2)

theorem one_blockKron_one (A B : FdCStarAlgOpObj.{u}) :
    blockKron A B 1 1 = (1 : FdCStarAlg (tensorObj A B)) := by
  funext ⟨a, b⟩; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [blockKron, Pi.one_apply, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁, h₂]

theorem fdCStarAlg_eq_sum_single (A : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) :
    X = ∑ b : A.Block, ∑ i : A.Dim b, ∑ j : A.Dim b,
      X b i j • Pi.single b (Matrix.single i j (1 : ℂ)) := by
  funext b₀; ext i₀ j₀
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _)]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
    · simp [Matrix.single_apply_same]
    · intro j _ hj; rw [Matrix.single_apply_of_col_ne _ _ hj, mul_zero]
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by
        rw [Matrix.single_apply_of_row_ne hi, mul_zero]
  · intro b _ hb; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [Pi.single_eq_of_ne hb.symm]; simp

theorem blockKron_single_basis (A B : FdCStarAlgOpObj.{u})
    (b₁ : A.Block) (i₁ j₁ : A.Dim b₁) (b₂ : B.Block) (i₂ j₂ : B.Dim b₂) :
    blockKron A B (Pi.single b₁ (Matrix.single i₁ j₁ (1 : ℂ)))
        (Pi.single b₂ (Matrix.single i₂ j₂ (1 : ℂ))) =
      Pi.single (b₁, b₂) (Matrix.single (i₁, i₂) (j₁, j₂) (1 : ℂ)) := by
  funext ⟨p₁, p₂⟩
  by_cases h₁ : p₁ = b₁ <;> by_cases h₂ : p₂ = b₂
  · subst h₁ h₂; dsimp only [FdCStarAlg, tensorObj]; ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    simp only [blockKron, Pi.single_eq_same, Matrix.kroneckerMap_apply,
      Matrix.single_eq_of_single_single, Matrix.of_apply]
    by_cases hr₁ : r₁ = i₁ <;> by_cases hs₁ : s₁ = j₁ <;>
      by_cases hr₂ : r₂ = i₂ <;> by_cases hs₂ : s₂ = j₂ <;>
      simp [hr₁, hs₁, hr₂, hs₂, Prod.mk.injEq]
  · simp [blockKron, Pi.single_eq_of_ne, Prod.mk.injEq, h₂]
  · simp [blockKron, Pi.single_eq_of_ne, Prod.mk.injEq, h₁]
  · simp [blockKron, Pi.single_eq_of_ne, Prod.mk.injEq, h₁]

theorem fdCStarAlg_prod_eq_sum_blockKron (A B : FdCStarAlgOpObj.{u})
    (Z : FdCStarAlg (tensorObj A B)) :
    Z = ∑ p : A.Block × B.Block,
      ∑ i : A.Dim p.1 × B.Dim p.2, ∑ j : A.Dim p.1 × B.Dim p.2,
        Z p i j • blockKron A B (Pi.single p.1 (Matrix.single i.1 j.1 (1 : ℂ)))
          (Pi.single p.2 (Matrix.single i.2 j.2 (1 : ℂ))) := by
  conv_lhs => rw [fdCStarAlg_eq_sum_single (tensorObj A B) Z]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [blockKron_single_basis]

private theorem semilinear_blockKron_ext_aux {σ : ℂ →+* ℂ} {A B : FdCStarAlgOpObj.{u}}
    {M : Type*} [AddCommMonoid M] [Module ℂ M] {F G : FdCStarAlg (tensorObj A B) →ₛₗ[σ] M}
    (h : ∀ (X : FdCStarAlg A) (Y : FdCStarAlg B), F (blockKron A B X Y) = G (blockKron A B X Y)) :
    F = G := by
  refine LinearMap.ext fun Z => ?_
  conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B Z]
  conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B Z]
  simp only [map_sum, map_smulₛₗ, h]

/-- Unified semilinear tensor product on `FdCStarAlg` over `σ : ℂ →+* ℂ`. -/
def tensorSemilinearAux {σ : ℂ →+* ℂ} {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₛₗ[σ] FdCStarAlg A₁) (G : FdCStarAlg B₂ →ₛₗ[σ] FdCStarAlg A₂) :
    FdCStarAlg (tensorObj B₁ B₂) →ₛₗ[σ] FdCStarAlg (tensorObj A₁ A₂) where
  toFun X q := Matrix.of fun r s =>
    ∑ p : B₁.Block × B₂.Block,
      ∑ i : B₁.Dim p.1 × B₂.Dim p.2, ∑ j : B₁.Dim p.1 × B₂.Dim p.2,
        σ (X p i j) * F (Pi.single p.1 (Matrix.single i.1 j.1 (1 : ℂ))) q.1 r.1 s.1 *
          G (Pi.single p.2 (Matrix.single i.2 j.2 (1 : ℂ))) q.2 r.2 s.2
  map_add' _ _ := by
    funext q; ext r s
    simp only [Pi.add_apply, Matrix.of_apply, Matrix.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext q; ext r s
    simp only [Pi.smul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

private theorem tensorSemilinearAux_blockKron_basis {σ : ℂ →+* ℂ}
    {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₛₗ[σ] FdCStarAlg A₁) (G : FdCStarAlg B₂ →ₛₗ[σ] FdCStarAlg A₂)
    (b₁ : B₁.Block) (i₁ j₁ : B₁.Dim b₁) (b₂ : B₂.Block) (i₂ j₂ : B₂.Dim b₂) :
    tensorSemilinearAux F G (blockKron B₁ B₂ (Pi.single b₁ (Matrix.single i₁ j₁ (1 : ℂ)))
        (Pi.single b₂ (Matrix.single i₂ j₂ (1 : ℂ)))) =
      blockKron A₁ A₂ (F (Pi.single b₁ (Matrix.single i₁ j₁ (1 : ℂ))))
        (G (Pi.single b₂ (Matrix.single i₂ j₂ (1 : ℂ)))) := by
  rw [blockKron_single_basis]
  funext ⟨q₁, q₂⟩; dsimp only [FdCStarAlg, tensorObj]; ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
  simp only [tensorSemilinearAux, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, blockKron,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single_of_mem (b₁, b₂) (Finset.mem_univ _)]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single_of_mem (i₁, i₂) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem (j₁, j₂) (Finset.mem_univ _)]
    · simp [Matrix.single_apply_same]
    · intro j _ hj; rw [Matrix.single_apply_of_col_ne _ _ hj.symm]; simp
    · intro i _ hi; exact Finset.sum_eq_zero fun _ _ => by
        rw [Matrix.single_apply_of_row_ne hi.symm]; simp
  · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [Pi.single_eq_of_ne hp]; simp

private theorem tensorSemilinearAux_blockKron {σ : ℂ →+* ℂ} {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₛₗ[σ] FdCStarAlg A₁) (G : FdCStarAlg B₂ →ₛₗ[σ] FdCStarAlg A₂)
    (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂) :
    tensorSemilinearAux F G (blockKron B₁ B₂ X Y) = blockKron A₁ A₂ (F X) (G Y) := by
  conv_lhs => rw [fdCStarAlg_eq_sum_single B₁ X, fdCStarAlg_eq_sum_single B₂ Y]
  conv_rhs => rw [fdCStarAlg_eq_sum_single B₁ X, fdCStarAlg_eq_sum_single B₂ Y]
  simp only [sum_blockKron, blockKron_sum, smul_blockKron, blockKron_smul, map_sum, map_smulₛₗ,
    tensorSemilinearAux_blockKron_basis]

/-- Tensor product of $\mathbb{C}$-linear maps on `FdCStarAlg`. -/
def tensorLinearMap {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₗ[ℂ] FdCStarAlg A₁) (G : FdCStarAlg B₂ →ₗ[ℂ] FdCStarAlg A₂) :
    FdCStarAlg (tensorObj B₁ B₂) →ₗ[ℂ] FdCStarAlg (tensorObj A₁ A₂) := tensorSemilinearAux F G

@[simp] theorem tensorLinearMap_blockKron {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₗ[ℂ] FdCStarAlg A₁) (G : FdCStarAlg B₂ →ₗ[ℂ] FdCStarAlg A₂)
    (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂) :
    tensorLinearMap F G (blockKron B₁ B₂ X Y) = blockKron A₁ A₂ (F X) (G Y) :=
  tensorSemilinearAux_blockKron F G X Y

/-- Tensor product of conjugate-linear maps on `FdCStarAlg` (Example 2.7). -/
def tensorSemilinearMap {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₛₗ[starRingEnd ℂ] FdCStarAlg A₁)
    (G : FdCStarAlg B₂ →ₛₗ[starRingEnd ℂ] FdCStarAlg A₂) :
    FdCStarAlg (tensorObj B₁ B₂) →ₛₗ[starRingEnd ℂ] FdCStarAlg (tensorObj A₁ A₂) :=
  tensorSemilinearAux F G

@[simp] theorem tensorSemilinearMap_blockKron {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (F : FdCStarAlg B₁ →ₛₗ[starRingEnd ℂ] FdCStarAlg A₁)
    (G : FdCStarAlg B₂ →ₛₗ[starRingEnd ℂ] FdCStarAlg A₂)
    (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂) :
    tensorSemilinearMap F G (blockKron B₁ B₂ X Y) = blockKron A₁ A₂ (F X) (G Y) :=
  tensorSemilinearAux_blockKron F G X Y

/-- Odd involution `*_A : A ⟶₁ A` in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$. -/
def conjTransposeOdd (A : FdCStarAlgOpObj.{u}) : FdCStarAlgOpOddHom A A where
  toSemilinearMap := { toFun := star, map_add' := star_add, map_smul' := star_smul }
  map_one' := star_one _

/-- Tensor product of even morphisms in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$. -/
def tensorEvenHom {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    tensorObj A₁ A₂ ⟶ tensorObj B₁ B₂ where
  toLinearMap := tensorLinearMap f.toLinearMap g.toLinearMap
  map_one' := by
    change tensorLinearMap f.toLinearMap g.toLinearMap 1 = 1
    rw [← one_blockKron_one, tensorLinearMap_blockKron, f.map_one', g.map_one', one_blockKron_one]

/-- Reindexing isomorphism of direct-sum matrix algebras from block/dimension equivalences. -/
def reindexEven {A B : FdCStarAlgOpObj.{u}} (eB : A.Block ≃ B.Block)
    (eD : ∀ a : A.Block, A.Dim a ≃ B.Dim (eB a)) : A ⟶ B where
  toLinearMap :=
    { toFun := fun X a => Matrix.of fun i j => X (eB a) (eD a i) (eD a j)
      map_add' := fun _ _ => by funext a; ext i j; rfl
      map_smul' := fun _ _ => by funext a; ext i j; rfl }
  map_one' := by funext a; ext i j; simp [Matrix.one_apply]

instance : MonoidalCategoryStruct FdCStarAlgOpObj.{u} where
  tensorObj := tensorObj
  whiskerLeft A {_ _} g := tensorEvenHom (𝟙 A) g
  whiskerRight f B := tensorEvenHom f (𝟙 B)
  tensorHom := tensorEvenHom
  tensorUnit := unitObj
  associator A B C :=
    { hom := reindexEven (A := tensorObj (tensorObj A B) C) (B := tensorObj A (tensorObj B C))
        (Equiv.prodAssoc A.Block B.Block C.Block)
        (fun ⟨⟨a, b⟩, c⟩ => Equiv.prodAssoc (A.Dim a) (B.Dim b) (C.Dim c))
      inv := reindexEven (A := tensorObj A (tensorObj B C)) (B := tensorObj (tensorObj A B) C)
        (Equiv.prodAssoc A.Block B.Block C.Block).symm
        (fun ⟨a, ⟨b, c⟩⟩ => (Equiv.prodAssoc (A.Dim a) (B.Dim b) (C.Dim c)).symm)
      hom_inv_id := by apply hom_ext; intro _; rfl
      inv_hom_id := by apply hom_ext; intro _; rfl }
  leftUnitor A :=
    { hom := reindexEven (A := tensorObj unitObj A) (B := A) (Equiv.punitProd A.Block)
        (fun ⟨_, a⟩ => Equiv.punitProd (A.Dim a))
      inv := reindexEven (A := A) (B := tensorObj unitObj A) (Equiv.punitProd A.Block).symm
        (fun a => (Equiv.punitProd (A.Dim a)).symm)
      hom_inv_id := by apply hom_ext; intro _; rfl
      inv_hom_id := by apply hom_ext; intro _; rfl }
  rightUnitor A :=
    { hom := reindexEven (A := tensorObj A unitObj) (B := A) (Equiv.prodPUnit A.Block)
        (fun ⟨a, _⟩ => Equiv.prodPUnit (A.Dim a))
      inv := reindexEven (A := A) (B := tensorObj A unitObj) (Equiv.prodPUnit A.Block).symm
        (fun a => (Equiv.prodPUnit (A.Dim a)).symm)
      hom_inv_id := by apply hom_ext; intro _; rfl
      inv_hom_id := by apply hom_ext; intro _; rfl }

theorem evenHom_blockKron_ext {A B₁ B₂ : FdCStarAlgOpObj.{u}} {f g : A ⟶ B₁ ⊗ B₂}
    (h : ∀ (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂),
      f.toLinearMap (blockKron B₁ B₂ X Y) = g.toLinearMap (blockKron B₁ B₂ X Y)) : f = g :=
  FdCStarAlgOpEvenHom.ext (semilinear_blockKron_ext_aux h)

theorem oddHom_blockKron_ext {A B₁ B₂ : FdCStarAlgOpObj.{u}}
    {f g : FdCStarAlgOpOddHom A (B₁ ⊗ B₂)}
    (h : ∀ (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂),
      f.toSemilinearMap (blockKron B₁ B₂ X Y) = g.toSemilinearMap (blockKron B₁ B₂ X Y)) :
    f = g :=
  FdCStarAlgOpOddHom.ext (semilinear_blockKron_ext_aux h)

@[simp] theorem tensorHom_toLinearMap_blockKron {A₁ B₁ A₂ B₂ : FdCStarAlgOpObj.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (X : FdCStarAlg B₁) (Y : FdCStarAlg B₂) :
    (f ⊗ₘ g).toLinearMap (blockKron B₁ B₂ X Y) =
      blockKron A₁ A₂ (f.toLinearMap X) (g.toLinearMap Y) :=
  tensorLinearMap_blockKron f.toLinearMap g.toLinearMap X Y

@[simp] theorem whiskerLeft_toLinearMap_blockKron (A : FdCStarAlgOpObj.{u})
    {B C : FdCStarAlgOpObj.{u}} (g : B ⟶ C) (X : FdCStarAlg A) (Y : FdCStarAlg C) :
    (A ◁ g).toLinearMap (blockKron A C X Y) = blockKron A B X (g.toLinearMap Y) :=
  tensorLinearMap_blockKron LinearMap.id g.toLinearMap X Y

@[simp] theorem whiskerRight_toLinearMap_blockKron {A B : FdCStarAlgOpObj.{u}}
    (f : A ⟶ B) (C : FdCStarAlgOpObj.{u}) (X : FdCStarAlg B) (Y : FdCStarAlg C) :
    (f ▷ C).toLinearMap (blockKron B C X Y) = blockKron A C (f.toLinearMap X) Y :=
  tensorLinearMap_blockKron f.toLinearMap LinearMap.id X Y

@[simp] theorem associator_hom_blockKron (A B C : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A)
    (Y : FdCStarAlg B) (Z : FdCStarAlg C) :
    (α_ A B C).hom.toLinearMap (blockKron A (B ⊗ C) X (blockKron B C Y Z)) =
      blockKron (A ⊗ B) C (blockKron A B X Y) Z := by
  funext ⟨⟨a, b⟩, c⟩; ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  exact (mul_assoc (X a i₁ j₁) (Y b i₂ j₂) (Z c i₃ j₃)).symm

@[simp] theorem associator_inv_blockKron (A B C : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A)
    (Y : FdCStarAlg B) (Z : FdCStarAlg C) :
    (α_ A B C).inv.toLinearMap (blockKron (A ⊗ B) C (blockKron A B X Y) Z) =
      blockKron A (B ⊗ C) X (blockKron B C Y Z) := by
  funext ⟨a, ⟨b, c⟩⟩; ext ⟨i₁, ⟨i₂, i₃⟩⟩ ⟨j₁, ⟨j₂, j₃⟩⟩
  exact mul_assoc (X a i₁ j₁) (Y b i₂ j₂) (Z c i₃ j₃)

@[simp] theorem leftUnitor_hom_blockKron (A : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) :
    (λ_ A).hom.toLinearMap X = blockKron (𝟙_ FdCStarAlgOpObj.{u}) A 1 X := by
  funext ⟨⟨⟩, a⟩; ext ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  change X a i j = (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit * X a i j
  simp

@[simp] theorem rightUnitor_hom_blockKron (A : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A) :
    (ρ_ A).hom.toLinearMap X = blockKron A (𝟙_ FdCStarAlgOpObj.{u}) X 1 := by
  funext ⟨a, ⟨⟩⟩; ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  change X a i j = X a i j * (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit
  simp

@[simp] theorem leftUnitor_inv_blockKron (A : FdCStarAlgOpObj.{u})
    (z : FdCStarAlg (𝟙_ FdCStarAlgOpObj.{u})) (X : FdCStarAlg A) :
    (λ_ A).inv.toLinearMap (blockKron (𝟙_ FdCStarAlgOpObj.{u}) A z X) =
      z PUnit.unit PUnit.unit PUnit.unit • X := rfl

@[simp] theorem rightUnitor_inv_blockKron (A : FdCStarAlgOpObj.{u})
    (X : FdCStarAlg A) (z : FdCStarAlg (𝟙_ FdCStarAlgOpObj.{u})) :
    (ρ_ A).inv.toLinearMap (blockKron A (𝟙_ FdCStarAlgOpObj.{u}) X z) =
      z PUnit.unit PUnit.unit PUnit.unit • X := by
  funext a; ext i j; exact mul_comm (X a i j) (z PUnit.unit PUnit.unit PUnit.unit)

theorem triple_left_blockKron_ext {D A B C : FdCStarAlgOpObj.{u}} {f g : D ⟶ (A ⊗ B) ⊗ C}
    (h : ∀ (X : FdCStarAlg A) (Y : FdCStarAlg B) (Z : FdCStarAlg C),
      f.toLinearMap (blockKron (A ⊗ B) C (blockKron A B X Y) Z) =
        g.toLinearMap (blockKron (A ⊗ B) C (blockKron A B X Y) Z)) : f = g := by
  apply evenHom_blockKron_ext; intro XY Z
  conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY]
  conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY]
  simp only [sum_blockKron, smul_blockKron, map_sum, map_smul, h]

theorem triple_right_blockKron_ext {D A B C : FdCStarAlgOpObj.{u}} {f g : D ⟶ A ⊗ (B ⊗ C)}
    (h : ∀ (X : FdCStarAlg A) (Y : FdCStarAlg B) (Z : FdCStarAlg C),
      f.toLinearMap (blockKron A (B ⊗ C) X (blockKron B C Y Z)) =
        g.toLinearMap (blockKron A (B ⊗ C) X (blockKron B C Y Z))) : f = g := by
  apply evenHom_blockKron_ext; intro X YZ
  conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron B C YZ]
  conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron B C YZ]
  simp only [blockKron_sum, blockKron_smul, map_sum, map_smul, h]

instance : MonoidalCategory FdCStarAlgOpObj.{u} where
  tensorHom_def _ _ := by apply evenHom_blockKron_ext; intro _ _; simp
  id_tensorHom_id _ _ := by apply evenHom_blockKron_ext; intro _ _; simp
  tensorHom_comp_tensorHom _ _ _ _ := by apply evenHom_blockKron_ext; intro _ _; simp
  whiskerLeft_id _ _ := by apply evenHom_blockKron_ext; intro _ _; simp
  id_whiskerRight _ _ := by apply evenHom_blockKron_ext; intro _ _; simp
  associator_naturality _ _ _ := by apply triple_right_blockKron_ext; intro _ _ _; simp
  leftUnitor_naturality _ := by apply hom_ext; intro _; simp
  rightUnitor_naturality _ := by apply hom_ext; intro _; simp
  pentagon _ _ _ _ := by
    apply triple_right_blockKron_ext; intro _ _ YZ
    conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron _ _ YZ]
    conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron _ _ YZ]
    simp only [blockKron_sum, blockKron_smul, map_sum, map_smul, comp_toLinearMap,
      whiskerLeft_toLinearMap_blockKron, associator_hom_blockKron,
      whiskerRight_toLinearMap_blockKron]
  triangle _ _ := by apply evenHom_blockKron_ext; intro _ _; simp

/-- Swap isomorphism `A ⊗ B ≅ B ⊗ A` induced by swapping tensor factors. -/
def braidingIso (A B : FdCStarAlgOpObj.{u}) : A ⊗ B ≅ B ⊗ A where
  hom := reindexEven (A := A ⊗ B) (B := B ⊗ A) (Equiv.prodComm A.Block B.Block)
    (fun ⟨a, b⟩ => Equiv.prodComm (A.Dim a) (B.Dim b))
  inv := reindexEven (A := B ⊗ A) (B := A ⊗ B) (Equiv.prodComm A.Block B.Block).symm
    (fun ⟨b, a⟩ => (Equiv.prodComm (A.Dim a) (B.Dim b)).symm)
  hom_inv_id := by apply hom_ext; intro _; rfl
  inv_hom_id := by apply hom_ext; intro _; rfl

private theorem braidingIso_hom_blockKron (A B : FdCStarAlgOpObj.{u})
    (X : FdCStarAlg A) (Y : FdCStarAlg B) :
    (braidingIso A B).hom.toLinearMap (blockKron B A Y X) = blockKron A B X Y := by
  funext ⟨a, b⟩; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; exact mul_comm (Y b i₂ j₂) (X a i₁ j₁)

instance : BraidedCategory FdCStarAlgOpObj.{u} where
  braiding := braidingIso
  braiding_naturality_left {_ _} _ _ := by
    apply evenHom_blockKron_ext; intro _ _; simp [braidingIso_hom_blockKron]
  braiding_naturality_right _ {_ _} _ := by
    apply evenHom_blockKron_ext; intro _ _; simp [braidingIso_hom_blockKron]
  hexagon_forward _ _ _ := by
    apply triple_right_blockKron_ext; intro _ _ _; simp [braidingIso_hom_blockKron]
  hexagon_reverse _ _ _ := by
    apply triple_left_blockKron_ext; intro _ _ _; simp [braidingIso_hom_blockKron]

@[simp] theorem braiding_hom_blockKron (A B : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A)
    (Y : FdCStarAlg B) : (β_ A B).hom.toLinearMap (blockKron B A Y X) = blockKron A B X Y :=
  braidingIso_hom_blockKron A B X Y

instance : SymmetricCategory FdCStarAlgOpObj.{u} where
  symmetry _ _ := by apply evenHom_blockKron_ext; intro _ _; simp

instance instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj :
    Z2GradedSymmetricMonoidalCategory.{u} FdCStarAlgOpObj.{u} where
  OddHom := FdCStarAlgOpOddHom
  compEvenOdd f g :=
    { toSemilinearMap := f.toLinearMap.comp g.toSemilinearMap
      map_one' := by simp [g.map_one', f.map_one'] }
  compOddEven f g :=
    { toSemilinearMap := f.toSemilinearMap.comp g.toLinearMap
      map_one' := by simp [g.map_one', f.map_one'] }
  compOddOdd f g :=
    { toLinearMap :=
        { toFun := fun X => f.toSemilinearMap (g.toSemilinearMap X)
          map_add' := fun _ _ => by simp [map_add]
          map_smul' := fun _ _ => by simp [map_smulₛₗ] }
      map_one' := by simp [g.map_one', f.map_one'] }
  tensorOdd f g :=
    { toSemilinearMap := tensorSemilinearMap f.toSemilinearMap g.toSemilinearMap
      map_one' := by
        change tensorSemilinearMap f.toSemilinearMap g.toSemilinearMap 1 = 1
        rw [← one_blockKron_one, tensorSemilinearMap_blockKron, f.map_one', g.map_one',
          one_blockKron_one] }
  compOddOdd_compEvenOdd _ _ _ := rfl
  tensorOdd_compOddOdd f₁ g₁ f₂ g₂ := by
    apply evenHom_blockKron_ext; intro X Y
    change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
        (tensorSemilinearMap g₁.toSemilinearMap g₂.toSemilinearMap (blockKron _ _ X Y)) =
      tensorLinearMap _ _ (blockKron _ _ X Y)
    rw [tensorSemilinearMap_blockKron, tensorSemilinearMap_blockKron, tensorLinearMap_blockKron]
    rfl
  compEvenOdd_tensor f₁ f₂ g₁ g₂ := by
    apply oddHom_blockKron_ext; intro X Y
    change (f₁ ⊗ₘ f₂).toLinearMap
        (tensorSemilinearMap g₁.toSemilinearMap g₂.toSemilinearMap (blockKron _ _ X Y)) =
      tensorSemilinearMap (f₁.toLinearMap.comp g₁.toSemilinearMap)
        (f₂.toLinearMap.comp g₂.toSemilinearMap) (blockKron _ _ X Y)
    rw [tensorSemilinearMap_blockKron, tensorHom_toLinearMap_blockKron,
      tensorSemilinearMap_blockKron]; rfl
  compOddEven_tensor f₁ f₂ g₁ g₂ := by
    apply oddHom_blockKron_ext; intro X Y
    change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
        ((g₁ ⊗ₘ g₂).toLinearMap (blockKron _ _ X Y)) =
      tensorSemilinearMap (f₁.toSemilinearMap.comp g₁.toLinearMap)
        (f₂.toSemilinearMap.comp g₂.toLinearMap) (blockKron _ _ X Y)
    rw [tensorHom_toLinearMap_blockKron, tensorSemilinearMap_blockKron,
      tensorSemilinearMap_blockKron]; rfl
  braiding_naturality_odd {X₁ Y₁ X₂ Y₂} f₁ f₂ := by
    apply oddHom_blockKron_ext; intro X Y
    change tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap
        ((β_ Y₁ Y₂).hom.toLinearMap (blockKron _ _ X Y)) =
      (β_ X₁ X₂).hom.toLinearMap
        (tensorSemilinearMap f₂.toSemilinearMap f₁.toSemilinearMap (blockKron _ _ X Y))
    rw [braiding_hom_blockKron, tensorSemilinearMap_blockKron, tensorSemilinearMap_blockKron,
      braiding_hom_blockKron]
  associator_naturality_odd {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply oddHom_blockKron_ext; intro X YZ
    change tensorSemilinearMap (tensorSemilinearMap f₁.toSemilinearMap f₂.toSemilinearMap)
        f₃.toSemilinearMap ((α_ Y₁ Y₂ Y₃).hom.toLinearMap (blockKron Y₁ (Y₂ ⊗ Y₃) X YZ)) =
      (α_ X₁ X₂ X₃).hom.toLinearMap (tensorSemilinearMap f₁.toSemilinearMap
        (tensorSemilinearMap f₂.toSemilinearMap f₃.toSemilinearMap) (blockKron Y₁ (Y₂ ⊗ Y₃) X YZ))
    conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron Y₂ Y₃ YZ]
    conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron Y₂ Y₃ YZ]
    simp only [blockKron_sum, blockKron_smul, map_sum, map_smulₛₗ, RingHom.id_apply]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => congrArg _ ?_
    rw [associator_hom_blockKron]
    dsimp only [MonoidalCategoryStruct.tensorObj]
    rw [tensorSemilinearMap_blockKron, tensorSemilinearMap_blockKron,
      tensorSemilinearMap_blockKron, tensorSemilinearMap_blockKron]
    exact (associator_hom_blockKron X₁ X₂ X₃ _ _ _).symm

/-- Discard morphism `!_A : A ⟶ I` in $\mathbf{fdC\text{*-}AlgU}^{\op}$. -/
def unitHom (A : FdCStarAlgOpObj.{u}) : A ⟶ 𝟙_ FdCStarAlgOpObj.{u} where
  toLinearMap :=
    { toFun := fun z => z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg A)
      map_add' := fun _ _ => by simp [add_smul]
      map_smul' := fun _ _ => by simp [mul_smul] }
  map_one' := by simp

/-- Copy morphism `Δ_A : A ⟶ A ⊗ A` in $\mathbf{fdC\text{*-}AlgU}^{\op}$: blockwise matrix
multiplication `X ↦ fun b => Matrix.of fun i j => ∑ k, X (b, b) (i, k) (k, j)`. -/
def mulHom (A : FdCStarAlgOpObj.{u}) : A ⟶ A ⊗ A where
  toLinearMap :=
    { toFun := fun X b => Matrix.of fun i j => ∑ k : A.Dim b, X (b, b) (i, k) (k, j)
      map_add' := fun _ _ => by funext b; ext i j; exact Finset.sum_add_distrib
      map_smul' := fun _ _ => by funext b; ext i j; exact (Finset.mul_sum _ _ _).symm }
  map_one' := by
    funext b; ext i j
    change ∑ k : A.Dim b,
        (1 : Matrix (A.Dim b × A.Dim b) (A.Dim b × A.Dim b) ℂ) (i, k) (k, j) =
      (1 : Matrix (A.Dim b) (A.Dim b) ℂ) i j
    simp [Matrix.one_apply, ite_and]

@[simp] theorem mulHom_blockKron (A : FdCStarAlgOpObj.{u}) (X Y : FdCStarAlg A) :
    (mulHom A).toLinearMap (blockKron A A X Y) = X * Y := by
  funext b; ext i j; exact Finset.sum_congr rfl fun _ _ => rfl

instance instComonObjFdCStarAlgOpObj (A : FdCStarAlgOpObj.{u}) : ComonObj A where
  counit := unitHom A
  comul := mulHom A
  counit_comul := by apply evenHom_blockKron_ext; intro _ _; simp [unitHom]
  comul_counit := by apply evenHom_blockKron_ext; intro _ _; simp [unitHom]
  comul_assoc := by apply triple_right_blockKron_ext; intro _ _ _; simp [mul_assoc]

@[simp] theorem tensorμ_blockKron (A B C D : FdCStarAlgOpObj.{u})
    (X₁ : FdCStarAlg A) (Y₁ : FdCStarAlg C) (X₂ : FdCStarAlg B) (Y₂ : FdCStarAlg D) :
    (tensorμ A B C D).toLinearMap
        (blockKron (A ⊗ C) (B ⊗ D) (blockKron A C X₁ Y₁) (blockKron B D X₂ Y₂)) =
      blockKron (A ⊗ B) (C ⊗ D) (blockKron A B X₁ X₂) (blockKron C D Y₁ Y₂) := by
  dsimp only [tensorμ]; simp

theorem mulHom_copy_tensor (A B : FdCStarAlgOpObj.{u}) :
    Δ[A ⊗ B] = (Δ[A] ⊗ₘ Δ[B]) ≫ tensorμ A A B B := by
  apply evenHom_blockKron_ext; intro XY₁ XY₂
  have h4 (X₁ X₂ : FdCStarAlg A) (Y₁ Y₂ : FdCStarAlg B) :
      (mulHom (A ⊗ B)).toLinearMap
          (blockKron (A ⊗ B) (A ⊗ B) (blockKron A B X₁ Y₁) (blockKron A B X₂ Y₂)) =
        ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
          (blockKron (A ⊗ B) (A ⊗ B) (blockKron A B X₁ Y₁) (blockKron A B X₂ Y₂)) := by
    rw [comp_toLinearMap, tensorμ_blockKron, mulHom_blockKron, tensorHom_toLinearMap_blockKron,
      mulHom_blockKron, mulHom_blockKron]
    funext ⟨a, b⟩; exact (Matrix.mul_kronecker_mul (X₁ a) (X₂ a) (Y₁ b) (Y₂ b)).symm
  have h_right (X₁ : FdCStarAlg A) (Y₁ : FdCStarAlg B) (XY₂ : FdCStarAlg (A ⊗ B)) :
      (mulHom (A ⊗ B)).toLinearMap (blockKron (A ⊗ B) (A ⊗ B) (blockKron A B X₁ Y₁) XY₂) =
        ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
          (blockKron (A ⊗ B) (A ⊗ B) (blockKron A B X₁ Y₁) XY₂) := by
    conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY₂]
    conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY₂]
    simp only [blockKron_sum, blockKron_smul, map_sum, map_smul, h4]
  change (mulHom (A ⊗ B)).toLinearMap (blockKron (A ⊗ B) (A ⊗ B) XY₁ XY₂) =
    ((mulHom A ⊗ₘ mulHom B) ≫ tensorμ A A B B).toLinearMap
      (blockKron (A ⊗ B) (A ⊗ B) XY₁ XY₂)
  conv_lhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY₁]
  conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B XY₁]
  simp only [sum_blockKron, smul_blockKron, map_sum, map_smul, h_right]

theorem unitHom_discard_tensor (A B : FdCStarAlgOpObj.{u}) :
    ε[A ⊗ B] = (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ FdCStarAlgOpObj.{u})).hom := by
  apply hom_ext; intro z; simp only [comp_toLinearMap, leftUnitor_hom_blockKron,
    tensorHom_toLinearMap_blockKron]
  change (z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg (A ⊗ B))) =
    blockKron A B ((1 : FdCStarAlg (𝟙_ FdCStarAlgOpObj.{u})) PUnit.unit PUnit.unit PUnit.unit •
      (1 : FdCStarAlg A)) (z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg B))
  simp [blockKron_smul, one_blockKron_one]

theorem mulHom_copy_unit : Δ[𝟙_ FdCStarAlgOpObj.{u}] = (λ_ (𝟙_ FdCStarAlgOpObj.{u})).inv := by
  apply hom_ext; intro X; funext ⟨⟩; ext ⟨⟩ ⟨⟩
  change ∑ k : PUnit.{u + 1}, X (PUnit.unit, PUnit.unit) (PUnit.unit, k) (k, PUnit.unit) =
    X (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
  exact Fintype.sum_unique _

theorem unitHom_discard_unit : ε[𝟙_ FdCStarAlgOpObj.{u}] = 𝟙 (𝟙_ FdCStarAlgOpObj.{u}) := by
  apply hom_ext; intro z; funext ⟨⟩; ext ⟨⟩ ⟨⟩
  change (z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg (𝟙_ FdCStarAlgOpObj.{u})))
    PUnit.unit PUnit.unit PUnit.unit = z PUnit.unit PUnit.unit PUnit.unit
  simp

theorem conjTranspose_star_comul (A : FdCStarAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compOddEven
        (instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compEvenOdd Δ[A]
          (instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.tensorOdd
            (conjTransposeOdd A) (conjTransposeOdd A)))
        (β_ A A).hom =
      instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compOddEven
        (conjTransposeOdd A) Δ[A] := by
  apply oddHom_blockKron_ext; intro X Y
  change (mulHom A).toLinearMap (tensorSemilinearMap (conjTransposeOdd A).toSemilinearMap
      (conjTransposeOdd A).toSemilinearMap ((β_ A A).hom.toLinearMap (blockKron A A X Y))) =
    star ((mulHom A).toLinearMap (blockKron A A X Y))
  rw [braiding_hom_blockKron, tensorSemilinearMap_blockKron, mulHom_blockKron, mulHom_blockKron]
  exact (star_mul X Y).symm

theorem conjTranspose_star_involutive (A : FdCStarAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compOddOdd
        (conjTransposeOdd A) (conjTransposeOdd A) = 𝟙 A := by
  apply hom_ext; intro X; exact star_star X

theorem conjTranspose_star_tensor (A B : FdCStarAlgOpObj.{u}) :
    conjTransposeOdd (A ⊗ B) =
      instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.tensorOdd
        (conjTransposeOdd A) (conjTransposeOdd B) := by
  apply oddHom_blockKron_ext; intro X Y
  change star (blockKron A B X Y) = tensorSemilinearMap (conjTransposeOdd A).toSemilinearMap
    (conjTransposeOdd B).toSemilinearMap (blockKron A B X Y)
  rw [tensorSemilinearMap_blockKron]; funext ⟨a, b⟩; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [conjTransposeOdd, blockKron, Matrix.kroneckerMap_apply, Matrix.star_apply, star_mul']

theorem conjTranspose_star_discard (A : FdCStarAlgOpObj.{u}) :
    instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compOddEven (conjTransposeOdd A) ε[A] =
      instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj.compEvenOdd
        ε[A] (conjTransposeOdd (𝟙_ FdCStarAlgOpObj.{u})) := by
  apply odd_hom_ext; intro z
  change star (z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg A)) =
    star (z PUnit.unit PUnit.unit PUnit.unit) • (1 : FdCStarAlg A)
  simp [star_smul]

/-- $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ on finite direct sums of complex matrix
algebras is a quantum CD category (Example 2.7). -/
noncomputable instance instQuantumCDCategoryFdCStarAlgOpObj :
    QuantumCDCategory.{u} FdCStarAlgOpObj.{u} where
  toZ2GradedSymmetricMonoidalCategory := instZ2GradedSymmetricMonoidalCategoryFdCStarAlgOpObj
  comonObj := instComonObjFdCStarAlgOpObj
  copy_tensor := mulHom_copy_tensor
  discard_tensor := unitHom_discard_tensor
  copy_unit := mulHom_copy_unit
  discard_unit := unitHom_discard_unit
  starObj := conjTransposeOdd
  star_comul := conjTranspose_star_comul
  star_involutive := conjTranspose_star_involutive
  star_tensor := conjTranspose_star_tensor
  star_discard := conjTranspose_star_discard

/-- $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ on finite direct sums of complex matrix
algebras is a quantum Markov category (Example 2.7), since every even morphism is unital. -/
noncomputable instance instQuantumMarkovCategoryFdCStarAlgOpObj :
    QuantumMarkovCategory.{u} FdCStarAlgOpObj.{u} where
  toQuantumCDCategory := instQuantumCDCategoryFdCStarAlgOpObj
  discard_natural {X Y} f := by
    apply hom_ext; intro z
    change f.toLinearMap (z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg Y)) =
      z PUnit.unit PUnit.unit PUnit.unit • (1 : FdCStarAlg X)
    rw [map_smul, f.map_one']

/-- Canonical $\ast$-algebra isomorphism `FdCStarAlg unitObj ≃⋆ₐ[ℂ] ℂ` (Example 2.7). -/
def unitAlgEquiv : FdCStarAlg unitObj ≃⋆ₐ[ℂ] ℂ where
  toFun z := z PUnit.unit PUnit.unit PUnit.unit
  invFun c _ := Matrix.of fun _ _ => c
  left_inv _ := by funext ⟨⟩; ext ⟨⟩ ⟨⟩; rfl
  right_inv _ := rfl
  map_mul' _ _ := by simp [Pi.mul_apply, Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem unitAlgEquiv_apply (z : FdCStarAlg unitObj) :
    unitAlgEquiv z = z PUnit.unit PUnit.unit PUnit.unit := rfl

/-- Canonical $\ast$-algebra homomorphism `(FdCStarAlg A ⊗[ℂ] FdCStarAlg B) →⋆ₐ[ℂ]
FdCStarAlg (tensorObj A B)` sending `X ⊗ₜ[ℂ] Y ↦ blockKron A B X Y`. -/
def tensorStarAlgHom (A B : FdCStarAlgOpObj.{u}) :
    (FdCStarAlg A ⊗[ℂ] FdCStarAlg B) →⋆ₐ[ℂ] FdCStarAlg (tensorObj A B) :=
  let bilin := LinearMap.mk₂ ℂ (blockKron A B)
    (fun _ _ _ => by funext p; ext i j; simp [blockKron, Matrix.kroneckerMap_apply, add_mul])
    (smul_blockKron A B)
    (fun _ _ _ => by funext p; ext i j; simp [blockKron, Matrix.kroneckerMap_apply, mul_add])
    (fun c X Y => blockKron_smul A B X c Y)
  let f : (FdCStarAlg A ⊗[ℂ] FdCStarAlg B) →ₐ[ℂ] FdCStarAlg (tensorObj A B) :=
    Algebra.TensorProduct.algHomOfLinearMapTensorProduct (TensorProduct.lift bilin)
      (fun X₁ X₂ Y₁ Y₂ => by
        change blockKron A B (X₁ * X₂) (Y₁ * Y₂) = blockKron A B X₁ Y₁ * blockKron A B X₂ Y₂
        funext ⟨a, b⟩; exact Matrix.mul_kronecker_mul (X₁ a) (X₂ a) (Y₁ b) (Y₂ b))
      (one_blockKron_one A B)
  have hstar : ∀ z, f (star z) = star (f z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul X Y =>
      change blockKron A B (star X) (star Y) = star (blockKron A B X Y)
      funext ⟨a, b⟩; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [blockKron, Matrix.kroneckerMap_apply, Matrix.star_apply, star_mul']
    | add x y hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
  ⟨f, hstar⟩

@[simp] theorem tensorStarAlgHom_tmul (A B : FdCStarAlgOpObj.{u}) (X : FdCStarAlg A)
    (Y : FdCStarAlg B) : tensorStarAlgHom A B (X ⊗ₜ[ℂ] Y) = blockKron A B X Y := rfl

theorem tensorStarAlgHom_surjective (A B : FdCStarAlgOpObj.{u}) :
    Function.Surjective (tensorStarAlgHom A B) := fun Z => by
  refine ⟨∑ p : A.Block × B.Block, ∑ i : A.Dim p.1 × B.Dim p.2, ∑ j : A.Dim p.1 × B.Dim p.2,
    Z p i j • (Pi.single p.1 (Matrix.single i.1 j.1 (1 : ℂ)) ⊗ₜ[ℂ]
      Pi.single p.2 (Matrix.single i.2 j.2 (1 : ℂ))), ?_⟩
  conv_rhs => rw [fdCStarAlg_prod_eq_sum_blockKron A B Z]
  simp [map_sum, map_smul]

theorem tensorStarAlgHom_injective (A B : FdCStarAlgOpObj.{u}) :
    Function.Injective (tensorStarAlgHom A B) := by
  let invFun : FdCStarAlg (tensorObj A B) → (FdCStarAlg A ⊗[ℂ] FdCStarAlg B) := fun Z =>
    ∑ a : A.Block, ∑ i₁ : A.Dim a, ∑ j₁ : A.Dim a, ∑ b : B.Block, ∑ i₂ : B.Dim b,
      ∑ j₂ : B.Dim b, Z (a, b) (i₁, i₂) (j₁, j₂) •
        (Pi.single a (Matrix.single i₁ j₁ (1 : ℂ)) ⊗ₜ[ℂ]
          Pi.single b (Matrix.single i₂ j₂ (1 : ℂ)))
  have hleft : ∀ w, invFun (tensorStarAlgHom A B w) = w := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul X Y =>
      rw [tensorStarAlgHom_tmul]
      dsimp only [invFun, blockKron, Matrix.kroneckerMap_apply]
      conv_rhs => rw [fdCStarAlg_eq_sum_single A X, fdCStarAlg_eq_sum_single B Y]
      simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
    | add x y hx hy => rw [map_add]; simp [invFun, add_smul, Finset.sum_add_distrib, hx, hy]
  exact fun _ _ h => by simpa [hleft _] using congrArg invFun h

end FdCStarAlgOpObj

/-- An even morphism `f : A ⟶ B` in $\mathbf{fdC\text{*-}AlgU}_{\text{\Yinyang}}^{\op}$ is
$*$-preserving iff its underlying unital $\mathbb{C}$-linear map `f.toLinearMap` sends
self-adjoint elements to self-adjoint elements (Example 2.7). -/
theorem isStarPreserving_iff_maps_isHermitian {A B : FdCStarAlgOpObj.{u}} (f : A ⟶ B) :
    IsStarPreserving f ↔
      ∀ X : FdCStarAlg B, IsSelfAdjoint X → IsSelfAdjoint (f.toLinearMap X) := by
  rw [isStarPreserving_def]
  constructor
  · intro h X hX
    have hX' : f.toLinearMap (star X) = star (f.toLinearMap X) :=
      congrArg (fun m : FdCStarAlgOpOddHom A B => m.toSemilinearMap X) h
    rw [IsSelfAdjoint, ← hX', hX.star_eq]
  · intro h; apply FdCStarAlgOpObj.odd_hom_ext; intro X
    change f.toLinearMap (star X) = star (f.toLinearMap X)
    have h1_sa : IsSelfAdjoint (X + star X) := by simp [IsSelfAdjoint, star_add, add_comm]
    have h2_sa : IsSelfAdjoint (Complex.I • (X - star X)) := by
      simp [IsSelfAdjoint, star_smul, star_sub, neg_smul, ← smul_neg, neg_sub]
    have h1 : star (f.toLinearMap X) + star (f.toLinearMap (star X)) =
        f.toLinearMap X + f.toLinearMap (star X) := by
      simpa [map_add, star_add] using (h (X + star X) h1_sa).star_eq
    have h2 : star (f.toLinearMap X) - star (f.toLinearMap (star X)) =
        f.toLinearMap (star X) - f.toLinearMap X := by
      have h2s : (-Complex.I) • (star (f.toLinearMap X) - star (f.toLinearMap (star X))) =
          Complex.I • (f.toLinearMap X - f.toLinearMap (star X)) := by
        simpa [map_smul, map_sub, star_smul, star_sub] using
          (h (Complex.I • (X - star X)) h2_sa).star_eq
      simpa [smul_smul, Complex.I_mul_I] using congrArg (fun v => Complex.I • v) h2s
    have hsum : (2 : ℂ) • star (f.toLinearMap X) = (2 : ℂ) • f.toLinearMap (star X) := by
      calc (2 : ℂ) • star (f.toLinearMap X)
          = (star (f.toLinearMap X) + star (f.toLinearMap (star X))) +
              (star (f.toLinearMap X) - star (f.toLinearMap (star X))) := by rw [two_smul]; abel
        _ = (f.toLinearMap X + f.toLinearMap (star X)) +
              (f.toLinearMap (star X) - f.toLinearMap X) := by rw [h1, h2]
        _ = (2 : ℂ) • f.toLinearMap (star X) := by rw [two_smul]; abel
    exact (smul_right_injective (FdCStarAlg A) (by norm_num : (2 : ℂ) ≠ 0) hsum).symm

/-- Non-degenerate direct-sum witness on $\mathbb{C} \oplus \mathcal{M}_2(\mathbb{C})$
(`Block := Bool`, `Dim false := Fin 1`, `Dim true := Fin 2`) exhibiting `QuantumMarkovCategory`,
non-cocommutativity (`Δ[A] ≫ (β_ A A).hom ≠ Δ[A]`), a $*$-preserving unital linear map, and a
non-$*$-preserving unital linear map. -/
theorem fdCStar_directSum_witness :
    ∃ (A : FdCStarAlgOpObj.{0}) (e : A.Block ≃ Bool) (fStar fNonStar : A ⟶ A),
      Nonempty (A.Dim (e.symm false) ≃ Fin 1) ∧ Nonempty (A.Dim (e.symm true) ≃ Fin 2) ∧
      Nonempty (QuantumMarkovCategory FdCStarAlgOpObj.{0}) ∧
      Δ[A] ≫ (β_ A A).hom ≠ Δ[A] ∧ IsStarPreserving fStar ∧ ¬ IsStarPreserving fNonStar := by
  let A : FdCStarAlgOpObj.{0} :=
    { Block := Bool, Dim := Bool.rec (Fin 1) (Fin 2)
      dimFintype := fun b => match b with | false => inferInstance | true => inferInstance
      dimDecidableEq := fun b => match b with | false => inferInstance | true => inferInstance }
  let fStar : A ⟶ A :=
    { toLinearMap :=
        { toFun := fun X b => match b with
            | false => X false 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ)
            | true => X false 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          map_add' := fun _ _ => by funext b; cases b <;> simp [add_smul]
          map_smul' := fun _ _ => by funext b; cases b <;> simp [mul_smul] }
      map_one' := by funext b; cases b <;> simp }
  let fNonStar : A ⟶ A :=
    { toLinearMap :=
        { toFun := fun X b => match b with
            | false => Matrix.of fun _ _ => X false 0 0 + X true 0 1
            | true => X true
          map_add' := fun _ _ => by
            funext b; cases b with | false => ext; simp [add_add_add_comm] | true => rfl
          map_smul' := fun _ _ => by
            funext b; cases b with | false => ext; simp [mul_add] | true => rfl }
      map_one' := by
        funext b; cases b with
        | false => ext i j; simp [Matrix.one_apply, Subsingleton.elim i j]
        | true => rfl }
  refine ⟨A, Equiv.refl Bool, fStar, fNonStar, ⟨Equiv.refl _⟩, ⟨Equiv.refl _⟩,
    ⟨FdCStarAlgOpObj.instQuantumMarkovCategoryFdCStarAlgOpObj⟩, ?_, ?_, ?_⟩
  · intro hcomm
    let E01 : FdCStarAlg A := Pi.single true (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
    let E10 : FdCStarAlg A := Pi.single true (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ))
    have h00 := congrArg
      (fun m : A ⟶ A ⊗ A => m.toLinearMap (FdCStarAlgOpObj.blockKron A A E01 E10) true 0 0)
      hcomm
    have hlhs : (Δ[A] ≫ (β_ A A).hom).toLinearMap
        (FdCStarAlgOpObj.blockKron A A E01 E10) true 0 0 = 0 := by
      change (FdCStarAlgOpObj.mulHom A).toLinearMap
          ((β_ A A).hom.toLinearMap (FdCStarAlgOpObj.blockKron A A E01 E10)) true 0 0 = 0
      rw [FdCStarAlgOpObj.braiding_hom_blockKron, FdCStarAlgOpObj.mulHom_blockKron]
      change ∑ k : Fin 2, E10 true 0 k * E01 true k 0 = 0
      rw [Fin.sum_univ_two]; simp [E01, E10, Matrix.single]
    have hrhs : (Δ[A]).toLinearMap (FdCStarAlgOpObj.blockKron A A E01 E10) true 0 0 = 1 := by
      change (FdCStarAlgOpObj.mulHom A).toLinearMap
          (FdCStarAlgOpObj.blockKron A A E01 E10) true 0 0 = 1
      rw [FdCStarAlgOpObj.mulHom_blockKron]
      change ∑ k : Fin 2, E01 true 0 k * E10 true k 0 = 1
      rw [Fin.sum_univ_two]; simp [E01, E10, Matrix.single]
    rw [hlhs, hrhs] at h00; exact zero_ne_one h00
  · rw [isStarPreserving_iff_maps_isHermitian]
    intro X hX; funext b
    have hX0 : star (X false 0 0) = X false 0 0 := by
      have hb := congrArg (fun M : Matrix (A.Dim false) (A.Dim false) ℂ => M 0 0)
        (Pi.isSelfAdjoint.mp hX false).star_eq
      simpa [Matrix.star_apply] using hb
    cases b <;> simp [fStar, star_smul, hX0]
  · intro hstar
    have hmap := congrArg (fun m : FdCStarAlgOpOddHom A A =>
        m.toSemilinearMap (Pi.single true (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)))
          false 0 0) hstar
    change (fNonStar.toLinearMap
          (star (Pi.single true (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)))))
        false 0 0 =
      star (fNonStar.toLinearMap
          (Pi.single true (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))))
        false 0 0 at hmap
    simp only [fNonStar, Pi.star_apply] at hmap
    simp [Matrix.star_apply, Matrix.single] at hmap

/-- Grounding of `FdCStarAlgOpObj` in arbitrary finite-dimensional unital $C^*$-algebras
(Example 2.7, Footnote 5): every finite-dimensional unital complex $C^*$-algebra `A` is
$\ast$-isomorphic to `FdCStarAlg O` for some `O : FdCStarAlgOpObj.{0}` with nonempty block
dimensions. -/
theorem exists_fdCStarAlgOpObj_starAlgEquiv (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] :
    ∃ O : FdCStarAlgOpObj.{0}, (∀ b : O.Block, Nonempty (O.Dim b)) ∧
      Nonempty (A ≃⋆ₐ[ℂ] FdCStarAlg O) := by
  obtain ⟨k, n, hn, ⟨e⟩⟩ := CStarAlgebra.exists_starAlgEquiv_pi_matrix (A := A)
  refine ⟨{ Block := Fin k, Dim := fun i => Fin (n i) },
    fun i => Fin.pos_iff_nonempty.mp (hn i).pos, ⟨e⟩⟩

/-- Same-universe grounding of `FdCStarAlgOpObj.{u}` in arbitrary finite-dimensional unital
$C^*$-algebras `A : Type u` via `ULift`. -/
theorem exists_fdCStarAlgOpObj_ulift_starAlgEquiv (A : Type u) [CStarAlgebra A]
    [FiniteDimensional ℂ A] :
    ∃ O : FdCStarAlgOpObj.{u}, (∀ b : O.Block, Nonempty (O.Dim b)) ∧
      Nonempty (A ≃⋆ₐ[ℂ] FdCStarAlg O) := by
  obtain ⟨O₀, hO₀, ⟨e⟩⟩ := exists_fdCStarAlgOpObj_starAlgEquiv A
  let O : FdCStarAlgOpObj.{u} :=
    { Block := ULift.{u} O₀.Block
      Dim := fun b => ULift.{u} (O₀.Dim b.down) }
  let liftEquiv : FdCStarAlg O₀ ≃⋆ₐ[ℂ] FdCStarAlg O :=
    { toFun := fun X b => Matrix.of fun i j => X b.down i.down j.down
      invFun := fun Y b => Matrix.of fun i j => Y ⟨b⟩ ⟨i⟩ ⟨j⟩
      left_inv := fun X => by funext b; ext i j; rfl
      right_inv := fun Y => by funext ⟨b⟩; ext ⟨i⟩ ⟨j⟩; rfl
      map_mul' := fun X₁ X₂ => by
        funext b; ext i j
        simp only [Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply]
        exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  refine ⟨O, fun b => ⟨⟨(hO₀ b.down).some⟩⟩, ⟨e.trans liftEquiv⟩⟩

end Papers.arxiv_2102_01529
