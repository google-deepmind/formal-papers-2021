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

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import «Papers».arxiv_2102_01529.BayesConditional
public import «Papers».arxiv_2102_01529.MatrixQuantumMarkov

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Bayes Maps and Quantum Conditional Distributions

This module formalizes Notation 3.11, Example 3.13 (`ex:BayesQM`), and Corollary 4.5
(`cor:formulaforQMconditionals`) of Arthur J. Parzygnat, *Conditional Distributions for Quantum
Systems* (`arXiv:2102.01529v3`).

## Main declarations

* `single_one_mul_single_one`, `posSemidef_iff_exists_conjTranspose_mul_self`,
  `posSemidef_iff_isHermitian_eigenvalues_nonneg` — standard matrix units and characterizations of
  positive semidefinite matrices (Notation 3.11).
* `fdCAlgPUSubcategory`, `fdCAlgPUObjectProperty`,
  `fdCAlgPUSubcategory_iff_fdCStarAlgPUSubcategory`, `not_fdCAlgPUSubcategory_mulHom`,
  `exists_not_fdCAlgPUSubcategory_mulHom` — positive unital subcategory
  $\mathbf{fdC\text{*-}AlgPU}^{\op}$ of `MatrixAlgOpObj.{u}` using canonical
  `Matrix.IsPositiveMap`, equivalence with `fdCStarAlgPUSubcategory` along `matrixToFdCStar`, and
  non-closure under `Δ[A]` (Example 2.7, Notation 3.11).
* `iotaALin`, `iotaBLin`, `partialTraceRightLin`, `partialTraceLeftLin`, `adjointMap_iotaALin`,
  `adjointMap_iotaBLin`, `partialTraceRight_mul_one_kronecker_eq`,
  `iotaALin_isCompletelyPositiveMap`, `iotaALin_isPositiveMap`, `iotaBLin_isPositiveMap`,
  `partialTraceRightLin_isQuantumChannel`, `partialTraceRightLin_not_unital`,
  `partialTraceLeftLin_not_unital`, `partialTraceRightLin_not_unital_of_one_lt_card`,
  `partialTraceLeftLin_not_unital_of_one_lt_card` — canonical inclusions, partial traces as
  Hilbert–Schmidt adjoints (`Matrix.adjointMap`), positivity / complete positivity / quantum
  channel properties, Eq. (3.12), and non-unitality counterexamples showing partial trace is
  CPTP rather than CPU (Notation 3.11).
* `stateOfDensity`, `isLeftAEEquiv_stateOfDensity_iff_eq`, `isRightAEEquiv_stateOfDensity_iff_eq`,
  `matrixLeftBayesLin`, `matrixRightBayesLin`, `matrix_bayesMap_unique`, `petzRecoveryLin`,
  `matrix_leftBayes_eq_rightBayes_iff_starPreserving` — faithful-state a.e. equality, unique
  left/right Bayes maps, and $*$-preservation equivalence with the Petz recovery map
  (Example 3.13, Footnote 7, Eqs. 3.14–3.15).
* `matrixConditionalYLin`, `matrixConditionalXLin`, `matrix_conditionalY_unique`,
  `matrix_conditionalX_unique`, `matrix_conditional_unique`, `adjointMap_matrixConditionalYLin`,
  `adjointMap_matrixConditionalXLin` — unique quantum conditionals and their Hilbert–Schmidt
  duals via Theorem 4.1 and Example 3.13 (Corollary 4.5, Eqs. 4.6–4.7).
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MonoidalCategory BraidedCategory ComonObj MatrixAlgOpObj
open scoped Papers.arxiv_2102_01529 ComplexOrder Kronecker Matrix MatrixOrder

universe u

/-! ### Notation 3.11: Matrix Positivity, Matrix Units, Hilbert–Schmidt Adjoints, and `Ad_A` -/

/-- Standard matrix units $E_{ij}^{(n)}$ satisfy
$E_{ij}^{(n)} E_{kl}^{(n)} = \delta_{jk} E_{il}^{(n)}$ (Notation 3.11). -/
theorem single_one_mul_single_one {n : Type*} [Fintype n] [DecidableEq n] (i j k l : n) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
      if j = k then Matrix.single i l (1 : ℂ) else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne 1 i j k hjk 1

/-- Positive semidefiniteness is equivalent to $A = C^{\dagger} C$ (Notation 3.11). -/
theorem posSemidef_iff_exists_conjTranspose_mul_self {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) :
    A.PosSemidef ↔ ∃ C : Matrix n n ℂ, Cᴴ * C = A := by
  classical
  constructor
  · intro hA
    have hnonneg : (0 : Matrix n n ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
    have hsqrt_nonneg : (0 : Matrix n n ℂ) ≤ CFC.sqrt A := CFC.sqrt_nonneg A
    have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp hsqrt_nonneg).1
    refine ⟨CFC.sqrt A, ?_⟩
    rw [hsqrt_herm.eq, CFC.sqrt_mul_sqrt_self A]
  · rintro ⟨C, rfl⟩
    exact Matrix.posSemidef_conjTranspose_mul_self C

/-- Positive semidefiniteness is equivalent to self-adjointness ($A^{\dagger} = A$) with
nonnegative eigenvalues (Notation 3.11). -/
theorem posSemidef_iff_isHermitian_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    A.PosSemidef ↔ ∃ hA : A.IsHermitian, ∀ i : n, 0 ≤ hA.eigenvalues i :=
  ⟨fun hA => ⟨hA.isHermitian, hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA⟩,
   fun ⟨hA, heig⟩ => hA.posSemidef_iff_eigenvalues_nonneg.mpr heig⟩

/-- Positive unital subcategory $\mathbf{fdC\text{*-}AlgPU}^{\op}$ of `MatrixAlgOpObj.{u}`
(Notation 3.11): morphisms are unital positive $\mathbb{C}$-linear maps. -/
def fdCAlgPUSubcategory : CategoryTheory.MorphismProperty MatrixAlgOpObj.{u} :=
  fun _ _ f => Matrix.IsPositiveMap f.toLinearMap

/-- Object property of $\mathbf{fdC\text{*-}AlgPU}^{\op}$ (Notation 3.11): all objects of
`MatrixAlgOpObj.{u}`. -/
def fdCAlgPUObjectProperty : CategoryTheory.ObjectProperty MatrixAlgOpObj.{u} := ⊤

theorem fdCAlgPUSubcategory_id (A : MatrixAlgOpObj.{u}) :
    fdCAlgPUSubcategory (𝟙 A) :=
  fun _ hX => hX

theorem fdCAlgPUSubcategory_comp {A B C : MatrixAlgOpObj.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : fdCAlgPUSubcategory f) (hg : fdCAlgPUSubcategory g) :
    fdCAlgPUSubcategory (f ≫ g) :=
  fun _ hX => hf (hg hX)

/-- `fdCAlgPUSubcategory` coincides with `fdCStarAlgPUSubcategory` along the full and faithful
embedding `matrixToFdCStar` (Example 2.7, Notation 3.11). -/
theorem fdCAlgPUSubcategory_iff_fdCStarAlgPUSubcategory {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B) :
    fdCAlgPUSubcategory f ↔ fdCStarAlgPUSubcategory (matrixToFdCStar.map f) :=
  (fdCStarAlgPUSubcategory_matrixToFdCStar_iff f).symm

/-- The copy morphism `Δ[A]` on `A = ⟨Fin 2⟩` in `MatrixAlgOpObj.{0}` does not belong to
`fdCAlgPUSubcategory` (Example 2.7): $\mathbf{fdC\text{*-}AlgPU}^{\op}$ is not closed under the
ambient copy map $\Delta_A$. -/
theorem not_fdCAlgPUSubcategory_mulHom :
    ¬ fdCAlgPUSubcategory (Δ[(⟨Fin 2⟩ : MatrixAlgOpObj.{0})]) :=
  MatrixAlgOpObj.mulHom_not_positive

/-- In any universe `u`, `fdCAlgPUSubcategory.{u}` is not closed under the ambient copy morphism
`Δ[A]` (Example 2.7). -/
theorem exists_not_fdCAlgPUSubcategory_mulHom :
    ∃ A : MatrixAlgOpObj.{u}, ¬ fdCAlgPUSubcategory (Δ[A]) :=
  MatrixAlgOpObj.exists_mulHom_not_positive

/-- Categorical $*$-preservation in `MatrixAlgOpObj.{u}` is equivalent to
`Matrix.IsStarPreservingMap` on the underlying linear map. -/
theorem isStarPreserving_iff_isStarPreservingMap {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B) :
    IsStarPreserving f ↔ Matrix.IsStarPreservingMap f.toLinearMap := by
  rw [isStarPreserving_def, Matrix.isStarPreservingMap_iff]
  constructor
  · intro h X
    exact congrArg (fun m => m.toSemilinearMap X) h
  · intro h
    apply odd_hom_ext; intro X
    exact h X

/-- Every morphism in `fdCAlgPUSubcategory` is $*$-preserving. -/
theorem isStarPreserving_of_fdCAlgPUSubcategory {A B : MatrixAlgOpObj.{u}} {f : A ⟶ B}
    (hf : fdCAlgPUSubcategory f) : IsStarPreserving f :=
  (isStarPreserving_iff_isStarPreservingMap f).mpr
    (Matrix.IsPositiveMap.isStarPreservingMap hf)

/-- Complete positivity (`Matrix.IsCompletelyPositiveMap`, defined via $\mathrm{id}_{\mathcal{M}_k}
\otimes F$) coincides with positivity of $F \otimes \mathrm{id}_{\mathcal{M}_k(\mathbb{C})}$ for
all $k \in \mathbb{N}$ (Notation 3.11). -/
theorem isCompletelyPositiveMap_iff_tensorLinearMap_id {m n : Type*}
    [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix.IsCompletelyPositiveMap Φ ↔
      ∀ k : ℕ, Matrix.IsPositiveMap (MatrixAlgOpObj.tensorLinearMap Φ
        (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)) := by
  have hcomm (k : ℕ) (X : Matrix (m × Fin k) (m × Fin k) ℂ) :
      (MatrixAlgOpObj.tensorLinearMap Φ
          (LinearMap.id : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) X).submatrix
          (Equiv.prodComm (Fin k) n) (Equiv.prodComm (Fin k) n) =
        Matrix.idTensorMap (Fin k) Φ
          (X.submatrix (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin k) m)) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hblock :
        (X.submatrix (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin k) m)).submatrix
            (a, ·) (b, ·) =
          ∑ p₁ : m, ∑ q₁ : m, X (p₁, a) (q₁, b) • Matrix.single p₁ q₁ (1 : ℂ) := by
      conv_lhs =>
        rw [Matrix.matrix_eq_sum_single
          ((X.submatrix (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin k) m)).submatrix
            (a, ·) (b, ·))]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [Matrix.idTensorMap_apply, hblock]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap,
      MatrixAlgOpObj.tensorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      LinearMap.id_coe, id_eq]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro q₂ _ hq
        simp [hq]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ _))
    · intro p₂ _ hp
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      simp [hp]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  constructor
  · intro hΦ k X hX
    rw [← Matrix.posSemidef_submatrix_equiv (Equiv.prodComm (Fin k) n), hcomm k X]
    exact hΦ k (hX.submatrix (Equiv.prodComm (Fin k) m))
  · intro hΦ k Y hY
    let X : Matrix (m × Fin k) (m × Fin k) ℂ :=
      Y.submatrix (Equiv.prodComm m (Fin k)) (Equiv.prodComm m (Fin k))
    have hY_eq :
        X.submatrix (Equiv.prodComm (Fin k) m) (Equiv.prodComm (Fin k) m) = Y := by
      ext ⟨a, p₁⟩ ⟨b, q₁⟩
      rfl
    have hsub := (hΦ k (hY.submatrix (Equiv.prodComm m (Fin k)))).submatrix
      (Equiv.prodComm (Fin k) n)
    rwa [hcomm k X, hY_eq] at hsub

/-- Non-degeneracy of the Hilbert–Schmidt pairing $\mathrm{Tr}(M X) = \mathrm{Tr}(N X)$
(Notation 3.11). -/
theorem trace_mul_eq_iff {n : Type*} [Fintype n] {M N : Matrix n n ℂ} :
    (∀ X : Matrix n n ℂ, (M * X).trace = (N * X).trace) ↔ M = N := by
  classical
  constructor
  · intro h
    ext i j
    have hij := h (Matrix.single j i (1 : ℂ))
    have htr : ∀ P : Matrix n n ℂ, (P * Matrix.single j i (1 : ℂ)).trace = P i j := by
      intro P
      change ∑ a : n, (P * Matrix.single j i (1 : ℂ)) a a = P i j
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_single_apply_same]
      · intro a _ hai
        exact Matrix.mul_single_apply_of_ne (1 : ℂ) j i a a hai P
      · intro h0
        exact False.elim (h0 (Finset.mem_univ _))
    rwa [htr M, htr N] at hij
  · rintro rfl _
    rfl

/-- Uniqueness of the Hilbert–Schmidt adjoint `Matrix.adjointMap F` (Notation 3.11). -/
theorem adjointMap_unique {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (G : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hG : ∀ A B, (G A * B).trace = (A * F B).trace) :
    G = Matrix.adjointMap F := by
  classical
  ext A l k
  have h1 := trace_mul_eq_iff.mp fun B =>
    (hG A B).trans (Matrix.trace_mul_adjointMap_eq F A B).symm
  exact congrFun (congrFun h1 l) k

/-- The Hilbert–Schmidt adjoint of a $*$-preserving linear map is $*$-preserving
(Notation 3.11). -/
theorem adjointMap_isStarPreservingMap {m n : Type*} [Fintype m]
    [Finite n] [DecidableEq n] (F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hF : Matrix.IsStarPreservingMap F) :
    Matrix.IsStarPreservingMap (Matrix.adjointMap F) := by
  classical
  cases nonempty_fintype n
  intro A
  rw [← trace_mul_eq_iff]
  intro B
  have h1 : (Matrix.adjointMap F Aᴴ * B).trace = star ((F Bᴴ * A).trace) := by
    calc
      (Matrix.adjointMap F Aᴴ * B).trace = (Aᴴ * F B).trace :=
        Matrix.trace_mul_adjointMap_eq F Aᴴ B
      _ = (((F B)ᴴ * A)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = star (((F B)ᴴ * A).trace) := Matrix.trace_conjTranspose _
      _ = star ((F Bᴴ * A).trace) := by rw [hF B]
  have h2 : ((Matrix.adjointMap F A)ᴴ * B).trace = star ((F Bᴴ * A).trace) := by
    calc
      ((Matrix.adjointMap F A)ᴴ * B).trace = (B * (Matrix.adjointMap F A)ᴴ).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((Matrix.adjointMap F A * Bᴴ)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = star ((Matrix.adjointMap F A * Bᴴ).trace) := Matrix.trace_conjTranspose _
      _ = star ((A * F Bᴴ).trace) := by rw [Matrix.trace_mul_adjointMap_eq]
      _ = star ((F Bᴴ * A).trace) := by rw [Matrix.trace_mul_comm]
  exact h1.trans h2.symm

/-- Canonical inclusion $\iota_{\mathcal{A}} : \mathcal{M}_m(\mathbb{C}) \to
\mathcal{M}_m(\mathbb{C}) \otimes \mathcal{M}_n(\mathbb{C})$, $A \mapsto A \otimes \mathds{1}_n$
(Notation 3.11). -/
def iotaALin {m n : Type*} [DecidableEq n] :
    Matrix m m ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix n n ℂ)
  map_add' A₁ A₂ := Matrix.add_kronecker A₁ A₂ 1
  map_smul' c A := Matrix.smul_kronecker c A 1

@[simp]
theorem iotaALin_apply {m n : Type*} [DecidableEq n] (A : Matrix m m ℂ) :
    iotaALin (m := m) (n := n) A = A ⊗ₖ (1 : Matrix n n ℂ) :=
  rfl

theorem iotaALin_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    iotaALin (m := m) (n := n) 1 = 1 :=
  one_kronecker_one

/-- Canonical inclusion $\iota_{\mathcal{B}} : \mathcal{M}_n(\mathbb{C}) \to
\mathcal{M}_m(\mathbb{C}) \otimes \mathcal{M}_n(\mathbb{C})$, $B \mapsto \mathds{1}_m \otimes B$
(Notation 3.11). -/
def iotaBLin {m n : Type*} [DecidableEq m] :
    Matrix n n ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun B := (1 : Matrix m m ℂ) ⊗ₖ B
  map_add' B₁ B₂ := Matrix.kronecker_add 1 B₁ B₂
  map_smul' c B := Matrix.kronecker_smul c 1 B

@[simp]
theorem iotaBLin_apply {m n : Type*} [DecidableEq m] (B : Matrix n n ℂ) :
    iotaBLin (m := m) (n := n) B = (1 : Matrix m m ℂ) ⊗ₖ B :=
  rfl

theorem iotaBLin_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    iotaBLin (m := m) (n := n) 1 = 1 :=
  one_kronecker_one

/-- Right partial trace $\mathrm{Tr}_{\mathcal{B}} : \mathcal{M}_{m \times n}(\mathbb{C}) \to
\mathcal{M}_m(\mathbb{C})$ bundled as a $\mathbb{C}$-linear map (Notation 3.11). -/
def partialTraceRightLin {m n : Type*} [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := Matrix.partialTraceRight
  map_add' := Matrix.partialTraceRight_add
  map_smul' := Matrix.partialTraceRight_smul

@[simp]
theorem partialTraceRightLin_apply {m n : Type*} [Fintype n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    partialTraceRightLin Y = Matrix.partialTraceRight Y :=
  rfl

/-- Left partial trace $\mathrm{Tr}_{\mathcal{A}} : \mathcal{M}_{m \times n}(\mathbb{C}) \to
\mathcal{M}_n(\mathbb{C})$ bundled as a $\mathbb{C}$-linear map (Notation 3.11). -/
def partialTraceLeftLin {m n : Type*} [Fintype m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := Matrix.partialTraceLeft
  map_add' := Matrix.partialTraceLeft_add
  map_smul' := Matrix.partialTraceLeft_smul

@[simp]
theorem partialTraceLeftLin_apply {m n : Type*} [Fintype m]
    (Y : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeftLin Y = Matrix.partialTraceLeft Y :=
  rfl

/-- Action of $\mathrm{Tr}_{\mathcal{B}}$ on simple tensors:
$\mathrm{Tr}_{\mathcal{B}}(A \otimes B) = \mathrm{Tr}(B) A$ (Notation 3.11). -/
theorem partialTraceRightLin_kronecker {m n : Type*} [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRightLin (A ⊗ₖ B) = B.trace • A :=
  Matrix.partialTraceRight_kronecker A B

/-- Action of $\mathrm{Tr}_{\mathcal{A}}$ on simple tensors:
$\mathrm{Tr}_{\mathcal{A}}(A \otimes B) = \mathrm{Tr}(A) B$ (Notation 3.11). -/
theorem partialTraceLeftLin_kronecker {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeftLin (A ⊗ₖ B) = A.trace • B :=
  Matrix.partialTraceLeft_kronecker A B

/-- $\mathrm{Tr}_{\mathcal{B}}$ is uniquely determined by its action on simple tensors
(Notation 3.11). -/
theorem eq_partialTraceRightLin_of_kronecker {m n : Type*} [Finite m] [Fintype n]
    (G : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hG : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), G (A ⊗ₖ B) = B.trace • A) :
    G = partialTraceRightLin :=
  linearMap_kronecker_ext fun A B => (hG A B).trans (partialTraceRightLin_kronecker A B).symm

/-- $\mathrm{Tr}_{\mathcal{A}}$ is uniquely determined by its action on simple tensors
(Notation 3.11). -/
theorem eq_partialTraceLeftLin_of_kronecker {m n : Type*} [Fintype m] [Finite n]
    (G : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hG : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), G (A ⊗ₖ B) = A.trace • B) :
    G = partialTraceLeftLin :=
  linearMap_kronecker_ext fun A B => (hG A B).trans (partialTraceLeftLin_kronecker A B).symm

/-- $\mathrm{Tr}_{\mathcal{B}}$ is the Hilbert–Schmidt adjoint of $A \mapsto A \otimes \mathds{1}_n$
(Notation 3.11). -/
theorem trace_partialTraceRight_mul {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) (A : Matrix m m ℂ) :
    (Matrix.partialTraceRight Y * A).trace = (Y * (A ⊗ₖ (1 : Matrix n n ℂ))).trace := by
  rw [← Matrix.partialTraceRight_mul_kronecker_one]
  exact Matrix.trace_partialTraceRight (Y * (A ⊗ₖ (1 : Matrix n n ℂ)))

/-- $\mathrm{Tr}_{\mathcal{A}}$ is the Hilbert–Schmidt adjoint of $B \mapsto \mathds{1}_m \otimes B$
(Notation 3.11). -/
theorem trace_partialTraceLeft_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (Y : Matrix (m × n) (m × n) ℂ) (B : Matrix n n ℂ) :
    (Matrix.partialTraceLeft Y * B).trace = (Y * ((1 : Matrix m m ℂ) ⊗ₖ B)).trace := by
  rw [← Matrix.partialTraceLeft_mul_one_kronecker Y B]
  exact Matrix.trace_partialTraceLeft (Y * ((1 : Matrix m m ℂ) ⊗ₖ B))

/-- $\iota_{\mathcal{A}}^* = \mathrm{Tr}_{\mathcal{B}}$ (Notation 3.11). -/
theorem adjointMap_iotaALin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix.adjointMap (iotaALin (m := m) (n := n)) = partialTraceRightLin :=
  (adjointMap_unique iotaALin partialTraceRightLin
    fun Y A => trace_partialTraceRight_mul Y A).symm

/-- $\iota_{\mathcal{B}}^* = \mathrm{Tr}_{\mathcal{A}}$ (Notation 3.11). -/
theorem adjointMap_iotaBLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix.adjointMap (iotaBLin (m := m) (n := n)) = partialTraceLeftLin :=
  (adjointMap_unique iotaBLin partialTraceLeftLin
    fun Y B => trace_partialTraceLeft_mul Y B).symm

/-- Cyclic invariance of partial trace over $\mathcal{B}$ with respect to $\mathds{1}_m \otimes C$
(Eq. 3.12). -/
theorem partialTraceRight_mul_one_kronecker_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (Y : Matrix (m × n) (m × n) ℂ) (C : Matrix n n ℂ) :
    Matrix.partialTraceRight (Y * ((1 : Matrix m m ℂ) ⊗ₖ C)) =
      Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ C) * Y) := by
  classical
  ext i j
  rw [Matrix.partialTraceRight_apply, Matrix.partialTraceRight_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · have hrhs :
        (∑ k', ∑ x, ∑ x_1, (1 : Matrix m m ℂ) (i, k').1 (x, x_1).1 * C k' x_1 *
          Y (x, x_1) (j, k')) =
          ∑ k', ∑ x_1, C k' x_1 * Y (i, x_1) (j, k') := by
      refine Finset.sum_congr (M := ℂ) rfl fun k' _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    rw [hrhs]
    simp only [Matrix.one_apply_eq, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℂ) rfl fun x _ => Finset.sum_congr (M := ℂ) rfl fun y _ => ?_
    ring
  · intro a _ ha; simp [ha]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-- Cyclic invariance of partial trace over $\mathcal{A}$ with respect to
$C \otimes \mathds{1}_n$. -/
theorem partialTraceLeft_mul_kronecker_one_eq {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) (C : Matrix m m ℂ) :
    Matrix.partialTraceLeft (Y * (C ⊗ₖ (1 : Matrix n n ℂ))) =
      Matrix.partialTraceLeft ((C ⊗ₖ (1 : Matrix n n ℂ)) * Y) := by
  classical
  ext i j
  rw [Matrix.partialTraceLeft_apply, Matrix.partialTraceLeft_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro a _ ha; simp [ha.symm]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · intro a _ ha; simp [ha]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

/-- The inclusion $\iota_{\mathcal{A}}(A) = A \otimes \mathds{1}_n$ is completely positive
(and unital, hence CPU; Notation 3.11). -/
theorem iotaALin_isCompletelyPositiveMap {m n : Type*} [Finite m] [Finite n] [DecidableEq n] :
    Matrix.IsCompletelyPositiveMap (iotaALin (m := m) (n := n)) := by
  classical
  intro k X hX
  let e : (Fin k × (m × n)) ≃ ((Fin k × m) × n) := (Equiv.prodAssoc (Fin k) m n).symm
  have hid : Matrix.idTensorMap (Fin k) (iotaALin (m := m) (n := n)) X =
      (X ⊗ₖ (1 : Matrix n n ℂ)).submatrix e e := by
    ext ⟨a, i, j⟩ ⟨b, i', j'⟩
    simp [Matrix.idTensorMap_apply, iotaALin_apply, Matrix.kroneckerMap_apply, e]
  rw [hid]
  exact (hX.kronecker Matrix.PosSemidef.one).submatrix e

/-- The inclusion $\iota_{\mathcal{A}}(A) = A \otimes \mathds{1}_n$ is positive (and unital,
hence PU; Notation 3.11). -/
theorem iotaALin_isPositiveMap {m n : Type*} [Finite m] [Finite n] [DecidableEq n] :
    Matrix.IsPositiveMap (iotaALin (m := m) (n := n)) :=
  (iotaALin_isCompletelyPositiveMap (m := m) (n := n)).isPositiveMap

/-- The inclusion $\iota_{\mathcal{B}}(B) = \mathds{1}_m \otimes B$ is completely positive
(and unital, hence CPU; Notation 3.11). -/
theorem iotaBLin_isCompletelyPositiveMap {m n : Type*} [Finite m] [DecidableEq m] [Finite n] :
    Matrix.IsCompletelyPositiveMap (iotaBLin (m := m) (n := n)) := by
  classical
  intro k X hX
  let e : (Fin k × (m × n)) ≃ (m × (Fin k × n)) :=
    { toFun := fun (a, i, j) => (i, (a, j))
      invFun := fun (i, a, j) => (a, i, j)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hid : Matrix.idTensorMap (Fin k) (iotaBLin (m := m) (n := n)) X =
      ((1 : Matrix m m ℂ) ⊗ₖ X).submatrix e e := by
    ext ⟨a, i, j⟩ ⟨b, i', j'⟩
    simp [Matrix.idTensorMap_apply, iotaBLin_apply, Matrix.kroneckerMap_apply, e]
  rw [hid]
  exact (Matrix.PosSemidef.one.kronecker hX).submatrix e

/-- The inclusion $\iota_{\mathcal{B}}(B) = \mathds{1}_m \otimes B$ is positive (and unital,
hence PU; Notation 3.11). -/
theorem iotaBLin_isPositiveMap {m n : Type*} [Finite m] [DecidableEq m] [Finite n] :
    Matrix.IsPositiveMap (iotaBLin (m := m) (n := n)) :=
  (iotaBLin_isCompletelyPositiveMap (m := m) (n := n)).isPositiveMap

/-- The right partial trace $\mathrm{Tr}_{\mathcal{B}}$ is a quantum channel
(CPTP: completely positive and trace-preserving; Notation 3.11). -/
theorem partialTraceRightLin_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.IsQuantumChannel (partialTraceRightLin (m := m) (n := n)) := by
  classical
  refine ⟨fun k X hX => ?_, fun X => Matrix.trace_partialTraceRight X⟩
  let e : ((Fin k × m) × n) ≃ (Fin k × (m × n)) := Equiv.prodAssoc (Fin k) m n
  have hpt : Matrix.idTensorMap (Fin k) (partialTraceRightLin (m := m) (n := n)) X =
      Matrix.partialTraceRight (X.submatrix e e) := by
    ext ⟨a, i⟩ ⟨b, i'⟩
    simp [Matrix.idTensorMap_apply, partialTraceRightLin_apply, Matrix.partialTraceRight_apply, e]
  rw [hpt]
  exact (hX.submatrix e).partialTraceRight

/-- The left partial trace $\mathrm{Tr}_{\mathcal{A}}$ is a quantum channel
(CPTP: completely positive and trace-preserving; Notation 3.11). -/
theorem partialTraceLeftLin_isQuantumChannel {m n : Type*} [Fintype m] [Fintype n] :
    Matrix.IsQuantumChannel (partialTraceLeftLin (m := m) (n := n)) := by
  classical
  refine ⟨fun k X hX => ?_, fun X => Matrix.trace_partialTraceLeft X⟩
  let e : (m × (Fin k × n)) ≃ (Fin k × (m × n)) :=
    { toFun := fun (i, a, j) => (a, (i, j))
      invFun := fun (a, i, j) => (i, (a, j))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have hpt : Matrix.idTensorMap (Fin k) (partialTraceLeftLin (m := m) (n := n)) X =
      Matrix.partialTraceLeft (X.submatrix e e) := by
    ext ⟨a, j⟩ ⟨b, j'⟩
    simp [Matrix.idTensorMap_apply, partialTraceLeftLin_apply, Matrix.partialTraceLeft_apply, e]
  rw [hpt]
  exact (hX.submatrix e).partialTraceLeft

/-- Partial trace over $\mathcal{B}$ is not unital whenever $\dim \mathcal{B} > 1$ and
$\mathcal{A}$ is nonempty: $\mathrm{Tr}_{\mathcal{B}}(\mathds{1}_{m \times n}) = |n| \mathds{1}_m
\ne \mathds{1}_m$ (Notation 3.11). -/
theorem partialTraceRightLin_not_unital_of_one_lt_card {m n : Type*} [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] (hn : 1 < Fintype.card n) :
    partialTraceRightLin (m := m) (n := n) 1 ≠ 1 := by
  intro h
  let i₀ : m := Classical.arbitrary m
  have hii := congrFun (congrFun h i₀) i₀
  simp only [partialTraceRightLin_apply, Matrix.partialTraceRight_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hii
  have hcard : Fintype.card n = 1 := by exact_mod_cast hii
  exact hn.ne' hcard

/-- Partial trace over $\mathcal{A}$ is not unital whenever $\dim \mathcal{A} > 1$ and
$\mathcal{B}$ is nonempty: $\mathrm{Tr}_{\mathcal{A}}(\mathds{1}_{m \times n}) = |m| \mathds{1}_n
\ne \mathds{1}_n$ (Notation 3.11). -/
theorem partialTraceLeftLin_not_unital_of_one_lt_card {m n : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq n] [Nonempty n] (hm : 1 < Fintype.card m) :
    partialTraceLeftLin (m := m) (n := n) 1 ≠ 1 := by
  intro h
  let j₀ : n := Classical.arbitrary n
  have hjj := congrFun (congrFun h j₀) j₀
  simp only [partialTraceLeftLin_apply, Matrix.partialTraceLeft_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hjj
  have hcard : Fintype.card m = 1 := by exact_mod_cast hjj
  exact hm.ne' hcard

/-- Partial trace over $\mathcal{B} = \mathcal{M}_2(\mathbb{C})$ is not unital
($\mathrm{Tr}_{\mathcal{B}}(\mathds{1}_1 \otimes \mathds{1}_2) = 2\mathds{1}_1 \ne \mathds{1}_1$):
it is CPTP rather than CPU (Notation 3.11). -/
theorem partialTraceRightLin_not_unital :
    partialTraceRightLin (m := Fin 1) (n := Fin 2) 1 ≠ 1 :=
  partialTraceRightLin_not_unital_of_one_lt_card (by decide)

/-- Partial trace over $\mathcal{A} = \mathcal{M}_2(\mathbb{C})$ is not unital
($\mathrm{Tr}_{\mathcal{A}}(\mathds{1}_2 \otimes \mathds{1}_1) = 2\mathds{1}_1 \ne \mathds{1}_1$):
it is CPTP rather than CPU (Notation 3.11). -/
theorem partialTraceLeftLin_not_unital :
    partialTraceLeftLin (m := Fin 2) (n := Fin 1) 1 ≠ 1 :=
  partialTraceLeftLin_not_unital_of_one_lt_card (by decide)

/-- Partial trace over $\mathcal{B}$ is unital when $\dim \mathcal{B} = 1$
(`[Subsingleton n]`, `[Nonempty n]`): $\mathrm{Tr}_{\mathcal{B}}(\mathds{1}_m \otimes
\mathds{1}_1) = \mathds{1}_m$ (Notation 3.11). -/
theorem partialTraceRightLin_unital_of_subsingleton {m n : Type*} [DecidableEq m]
    [Fintype n] [Subsingleton n] [Nonempty n] [DecidableEq n] :
    partialTraceRightLin (m := m) (n := n) 1 = 1 := by
  have : Unique n := uniqueOfSubsingleton (Classical.arbitrary n)
  simp [partialTraceRightLin_apply, Matrix.partialTraceRight_one, Fintype.card_unique]

/-- Partial trace over $\mathcal{A}$ is unital when $\dim \mathcal{A} = 1$
(`[Subsingleton m]`, `[Nonempty m]`): $\mathrm{Tr}_{\mathcal{A}}(\mathds{1}_1 \otimes
\mathds{1}_n) = \mathds{1}_n$ (Notation 3.11). -/
theorem partialTraceLeftLin_unital_of_subsingleton {m n : Type*} [Fintype m] [Subsingleton m]
    [Nonempty m] [DecidableEq m] [DecidableEq n] :
    partialTraceLeftLin (m := m) (n := n) 1 = 1 := by
  have : Unique m := uniqueOfSubsingleton (Classical.arbitrary m)
  simp [partialTraceLeftLin_apply, Matrix.partialTraceLeft_one, Fintype.card_unique]

/-- Conjugation $\mathrm{Ad}_A(C) = A C A^{\dagger}$ (`Matrix.unitaryChannel A`) is completely
positive for every matrix $A$ (Notation 3.11). -/
theorem isCompletelyPositiveMap_unitaryChannel {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix n m ℂ) :
    Matrix.IsCompletelyPositiveMap (Matrix.unitaryChannel A) := by
  classical
  intro k X hX
  let U : Matrix (Fin k × n) (Fin k × m) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A
  have hid : Matrix.idTensorMap (Fin k) (Matrix.unitaryChannel A) X = U * X * Uᴴ := by
    have hleft (a : Fin k) (i : n) (d : Fin k) (q : m) :
        (U * X) (a, i) (d, q) = ∑ p : m, A i p * X (a, p) (d, q) := by
      simp only [U, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca
        simp [hca.symm]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ _))
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.idTensorMap_apply, Matrix.unitaryChannel_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, hleft, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.submatrix_apply, U]
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb
      simp [hdb.symm]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  rw [hid]
  exact hX.mul_mul_conjTranspose_same U

/-- The Hilbert–Schmidt adjoint of $\mathrm{Ad}_A$ is $\mathrm{Ad}_{A^{\dagger}}$ (Notation 3.11).
-/
theorem adjointMap_unitaryChannel {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix n m ℂ) :
    Matrix.adjointMap (Matrix.unitaryChannel A) = Matrix.unitaryChannel Aᴴ := by
  classical
  refine (adjointMap_unique (Matrix.unitaryChannel A) (Matrix.unitaryChannel Aᴴ) fun P C => ?_).symm
  simp only [Matrix.unitaryChannel_apply, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Aᴴ (P * (A * C))]
  simp only [Matrix.mul_assoc]

/-! ### Example 3.13: Matrix Bayes Maps and Petz Recovery -/

/-- State $I \to A$ in $\mathbf{fdC\text{*-}AlgU}^{\op}$ induced by a trace-one matrix $\rho$:
$X \mapsto \mathrm{Tr}(\rho X)$ (Example 3.13). -/
def stateOfDensity (A : MatrixAlgOpObj.{u}) (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) :
    𝟙_ MatrixAlgOpObj.{u} ⟶ A where
  toLinearMap :=
    { toFun := fun X => Matrix.of fun _ _ => (ρ * X).trace
      map_add' := fun X Y => by
        ext ⟨⟩ ⟨⟩
        change (ρ * (X + Y)).trace = (ρ * X).trace + (ρ * Y).trace
        simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by
        ext ⟨⟩ ⟨⟩
        change (ρ * (c • X)).trace = c • (ρ * X).trace
        simp [Matrix.trace_smul] }
  map_one' := by
    ext ⟨⟩ ⟨⟩
    change (ρ * 1).trace =
      (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) PUnit.unit PUnit.unit
    simp [hρ]

@[simp]
theorem stateOfDensity_apply (A : MatrixAlgOpObj.{u}) (ρ : Matrix A.Index A.Index ℂ)
    (hρ : ρ.trace = 1) (X : Matrix A.Index A.Index ℂ) :
    (stateOfDensity A ρ hρ).toLinearMap X PUnit.unit PUnit.unit = (ρ * X).trace :=
  rfl

/-- State preservation for matrix states: `stateOfDensity B σ ≫ F = stateOfDensity A ρ` iff
$F^*(\sigma) = \rho$ (Example 3.13). -/
theorem isStatePreserving_stateOfDensity {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) :
    IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F ↔
      Matrix.adjointMap F.toLinearMap σ = ρ := by
  rw [isStatePreserving_def, ← trace_mul_eq_iff]
  constructor
  · intro h Y
    have hY := congrFun (congrFun
      (congrArg (fun m => m.toLinearMap Y) h) PUnit.unit) PUnit.unit
    simpa [comp_toLinearMap, stateOfDensity_apply, Matrix.trace_mul_adjointMap_eq] using hY
  · intro h
    apply hom_ext; intro Y; ext ⟨⟩ ⟨⟩
    simpa [comp_toLinearMap, stateOfDensity_apply, Matrix.trace_mul_adjointMap_eq] using h Y

/-- When $\rho$ is invertible (faithful state), left $\rho$-a.e. equivalence reduces to
equality of morphisms (Example 3.13, Footnote 7). -/
theorem isLeftAEEquiv_stateOfDensity_iff_eq {A B : MatrixAlgOpObj.{u}}
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_inv : IsUnit ρ.det)
    (f g : A ⟶ B) :
    IsLeftAEEquiv (stateOfDensity A ρ hρ) f g ↔ f = g := by
  unfold IsLeftAEEquiv
  constructor
  · intro h
    apply hom_ext; intro X
    have hmul : ρ * f.toLinearMap X = ρ * g.toLinearMap X := by
      rw [← trace_mul_eq_iff]
      intro Y
      have hXY := congrFun (congrFun
        (congrArg (fun m => m.toLinearMap (kroneckerTensor B A X Y)) h) PUnit.unit) PUnit.unit
      simp only [comp_toLinearMap, whiskerRight_toLinearMap_kronecker, ComonObj.comul,
        mulHom_kronecker, stateOfDensity_apply] at hXY
      rwa [Matrix.mul_assoc, Matrix.mul_assoc]
    have hinv := congrArg (fun M => ρ⁻¹ * M) hmul
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hρ_inv, one_mul, one_mul] at hinv
  · rintro rfl
    rfl

/-- When $\rho$ is invertible (faithful state), right $\rho$-a.e. equivalence reduces to
equality of morphisms (Example 3.13, Footnote 7). -/
theorem isRightAEEquiv_stateOfDensity_iff_eq {A B : MatrixAlgOpObj.{u}}
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_inv : IsUnit ρ.det)
    (f g : A ⟶ B) :
    IsRightAEEquiv (stateOfDensity A ρ hρ) f g ↔ f = g := by
  unfold IsRightAEEquiv
  constructor
  · intro h
    apply hom_ext; intro X
    have hmul : f.toLinearMap X * ρ = g.toLinearMap X * ρ := by
      rw [← trace_mul_eq_iff]
      intro Y
      have hYX := congrFun (congrFun
        (congrArg (fun m => m.toLinearMap (kroneckerTensor A B Y X)) h) PUnit.unit) PUnit.unit
      simp only [comp_toLinearMap, whiskerLeft_toLinearMap_kronecker, ComonObj.comul,
        mulHom_kronecker, stateOfDensity_apply] at hYX
      have hf1 : (f.toLinearMap X * ρ * Y).trace = (ρ * (Y * f.toLinearMap X)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have hg1 : (g.toLinearMap X * ρ * Y).trace = (ρ * (Y * g.toLinearMap X)).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [hf1, hg1]
      exact hYX
    have hinv := congrArg (fun M => M * ρ⁻¹) hmul
    rwa [Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hρ_inv, mul_one, mul_one] at hinv
  · rintro rfl
    rfl

/-- Characterization of left Bayes maps in `MatrixAlgOpObj.{u}` (Example 3.13):
`FL` is a left Bayes map for `(B, σ) →[F] (A, ρ)` iff $\rho F_L(X) = F^*(\sigma X)$ for all $X$. -/
theorem isLeftBayesMap_matrix_iff {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A) (FL : A ⟶ B)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) :
    IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FL ↔
      ∀ X : Matrix B.Index B.Index ℂ,
        ρ * FL.toLinearMap X = Matrix.adjointMap F.toLinearMap (σ * X) := by
  unfold IsLeftBayesMap
  constructor
  · intro h X
    rw [← trace_mul_eq_iff]
    intro Y
    have hXY := congrFun (congrFun
      (congrArg (fun m => m.toLinearMap (kroneckerTensor B A X Y)) h) PUnit.unit) PUnit.unit
    simp only [comp_toLinearMap, whiskerRight_toLinearMap_kronecker,
      whiskerLeft_toLinearMap_kronecker, ComonObj.comul, mulHom_kronecker,
      stateOfDensity_apply] at hXY
    rw [Matrix.mul_assoc, Matrix.trace_mul_adjointMap_eq, Matrix.mul_assoc]
    exact hXY
  · intro h
    apply evenHom_kronecker_ext; intro X Y
    ext ⟨⟩ ⟨⟩
    simp only [comp_toLinearMap, whiskerRight_toLinearMap_kronecker,
      whiskerLeft_toLinearMap_kronecker, ComonObj.comul, mulHom_kronecker,
      stateOfDensity_apply]
    have hX := congrArg (fun M => (M * Y).trace) (h X)
    rw [Matrix.trace_mul_adjointMap_eq, Matrix.mul_assoc, Matrix.mul_assoc] at hX
    exact hX

/-- Characterization of right Bayes maps in `MatrixAlgOpObj.{u}` (Example 3.13):
`FR` is a right Bayes map for `(B, σ) →[F] (A, ρ)` iff $F_R(X) \rho = F^*(X \sigma)$ for all $X$.
-/
theorem isRightBayesMap_matrix_iff {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A) (FR : A ⟶ B)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) :
    IsRightBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FR ↔
      ∀ X : Matrix B.Index B.Index ℂ,
        FR.toLinearMap X * ρ = Matrix.adjointMap F.toLinearMap (X * σ) := by
  unfold IsRightBayesMap
  constructor
  · intro h X
    rw [← trace_mul_eq_iff]
    intro Y
    have hYX := congrFun (congrFun
      (congrArg (fun m => m.toLinearMap (kroneckerTensor A B Y X)) h) PUnit.unit) PUnit.unit
    simp only [comp_toLinearMap, whiskerLeft_toLinearMap_kronecker,
      whiskerRight_toLinearMap_kronecker, ComonObj.comul, mulHom_kronecker,
      stateOfDensity_apply] at hYX
    have h1 : (FR.toLinearMap X * ρ * Y).trace = (ρ * (Y * FR.toLinearMap X)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h2 : (Matrix.adjointMap F.toLinearMap (X * σ) * Y).trace =
        (σ * (F.toLinearMap Y * X)).trace := by
      rw [Matrix.trace_mul_adjointMap_eq, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
    rw [h1, h2]
    exact hYX
  · intro h
    apply evenHom_kronecker_ext; intro Y X
    ext ⟨⟩ ⟨⟩
    simp only [comp_toLinearMap, whiskerLeft_toLinearMap_kronecker,
      whiskerRight_toLinearMap_kronecker, ComonObj.comul, mulHom_kronecker,
      stateOfDensity_apply]
    have hX := congrArg (fun M => (M * Y).trace) (h X)
    rw [Matrix.trace_mul_adjointMap_eq] at hX
    have h1 : (FR.toLinearMap X * ρ * Y).trace = (ρ * (Y * FR.toLinearMap X)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h2 : (X * σ * F.toLinearMap Y).trace = (σ * (F.toLinearMap Y * X)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [← h1, ← h2]
    exact hX

/-- Explicit left Bayes map formula $\overline{F}^L(X) := \rho^{-1} F^*(\sigma X)$
(Example 3.13, Eq. 3.14 left). -/
noncomputable def matrixLeftBayesLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := ρ⁻¹ * Matrix.adjointMap F (σ * X)
  map_add' X Y := by simp [Matrix.mul_add, map_add]
  map_smul' c X := by simp [map_smul]

@[simp]
theorem matrixLeftBayesLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ X : Matrix n n ℂ) :
    matrixLeftBayesLin F ρ σ X = ρ⁻¹ * Matrix.adjointMap F (σ * X) :=
  rfl

/-- Explicit right Bayes map formula $\overline{F}^R(X) := F^*(X \sigma) \rho^{-1}$
(Example 3.13, Eq. 3.14 right). -/
noncomputable def matrixRightBayesLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := Matrix.adjointMap F (X * σ) * ρ⁻¹
  map_add' X Y := by simp [Matrix.add_mul, map_add]
  map_smul' c X := by simp [map_smul]

@[simp]
theorem matrixRightBayesLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ X : Matrix n n ℂ) :
    matrixRightBayesLin F ρ σ X = Matrix.adjointMap F (X * σ) * ρ⁻¹ :=
  rfl

/-- **Example 3.13 (part 1)** (`ex:BayesQM`): when $\rho$ is invertible and $F$ is
state-preserving, $\overline{F}^L(X) = \rho^{-1} F^*(\sigma X)$ and
$\overline{F}^R(X) = F^*(X \sigma) \rho^{-1}$ are the unique left and right Bayes maps. -/
theorem matrix_bayesMap_unique {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_inv : IsUnit ρ.det)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    ∃ (FL FR : A ⟶ B),
      FL.toLinearMap = matrixLeftBayesLin F.toLinearMap ρ σ ∧
      FR.toLinearMap = matrixRightBayesLin F.toLinearMap ρ σ ∧
      (∀ G : A ⟶ B,
        IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F G ↔ G = FL) ∧
      (∀ G : A ⟶ B,
        IsRightBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F G ↔ G = FR) := by
  have hFσ : Matrix.adjointMap F.toLinearMap σ = ρ :=
    (isStatePreserving_stateOfDensity F ρ hρ σ hσ).mp hpres
  let FL : A ⟶ B :=
    { toLinearMap := matrixLeftBayesLin F.toLinearMap ρ σ
      map_one' := by
        change ρ⁻¹ * Matrix.adjointMap F.toLinearMap (σ * 1) = 1
        rw [mul_one, hFσ, Matrix.nonsing_inv_mul _ hρ_inv] }
  let FR : A ⟶ B :=
    { toLinearMap := matrixRightBayesLin F.toLinearMap ρ σ
      map_one' := by
        change Matrix.adjointMap F.toLinearMap (1 * σ) * ρ⁻¹ = 1
        rw [one_mul, hFσ, Matrix.mul_nonsing_inv _ hρ_inv] }
  have hFL : IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FL := by
    rw [isLeftBayesMap_matrix_iff]
    intro X
    change ρ * (ρ⁻¹ * Matrix.adjointMap F.toLinearMap (σ * X)) =
      Matrix.adjointMap F.toLinearMap (σ * X)
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hρ_inv, one_mul]
  have hFR : IsRightBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FR := by
    rw [isRightBayesMap_matrix_iff]
    intro X
    change Matrix.adjointMap F.toLinearMap (X * σ) * ρ⁻¹ * ρ =
      Matrix.adjointMap F.toLinearMap (X * σ)
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρ_inv, mul_one]
  refine ⟨FL, FR, rfl, rfl, ?_, ?_⟩
  · intro G
    exact ⟨fun hG => (isLeftAEEquiv_stateOfDensity_iff_eq ρ hρ hρ_inv G FL).mp
      (hG.ae_unique hFL), fun hG => hG ▸ hFL⟩
  · intro G
    exact ⟨fun hG => (isRightAEEquiv_stateOfDensity_iff_eq ρ hρ hρ_inv G FR).mp
      (hG.ae_unique hFR), fun hG => hG ▸ hFR⟩

/-- The Petz recovery map $\mathfrak{R}(X) := \sqrt{\rho^{-1}} F^*(\sqrt{\sigma} X \sqrt{\sigma})
\sqrt{\rho^{-1}}$ (Example 3.13, Eq. 3.15). -/
noncomputable def petzRecoveryLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X :=
    CFC.sqrt ρ⁻¹ * Matrix.adjointMap F (CFC.sqrt σ * X * CFC.sqrt σ) * CFC.sqrt ρ⁻¹
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c X := by simp [map_smul]

@[simp]
theorem petzRecoveryLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (σ X : Matrix n n ℂ) :
    petzRecoveryLin F ρ σ X =
      CFC.sqrt ρ⁻¹ * Matrix.adjointMap F (CFC.sqrt σ * X * CFC.sqrt σ) * CFC.sqrt ρ⁻¹ :=
  rfl

/-- **Example 3.13 (part 2)** (`ex:BayesQM`): when $F$ is $*$-preserving and $\rho, \sigma$ are
Hermitian invertible density matrices, $\overline{F}^L = \overline{F}^R$ iff $\overline{F}^L$ is
$*$-preserving. -/
theorem matrix_leftBayes_eq_rightBayes_iff_starPreserving {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (hF : Matrix.IsStarPreservingMap F)
    (ρ : Matrix m m ℂ) (hρ_herm : ρ.IsHermitian)
    (σ : Matrix n n ℂ) (hσ_herm : σ.IsHermitian) :
    matrixLeftBayesLin F ρ σ = matrixRightBayesLin F ρ σ ↔
      Matrix.IsStarPreservingMap (matrixLeftBayesLin F ρ σ) := by
  have hrel : ∀ X : Matrix n n ℂ,
      (matrixLeftBayesLin F ρ σ Xᴴ)ᴴ = matrixRightBayesLin F ρ σ X := by
    intro X
    change (ρ⁻¹ * Matrix.adjointMap F (σ * Xᴴ))ᴴ = Matrix.adjointMap F (X * σ) * ρ⁻¹
    rw [Matrix.conjTranspose_mul, ← adjointMap_isStarPreservingMap F hF,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ_herm.eq,
      Matrix.conjTranspose_nonsing_inv, hρ_herm.eq]
  rw [Matrix.isStarPreservingMap_iff]
  constructor
  · intro h X
    rw [← Matrix.conjTranspose_inj, hrel X, h, Matrix.conjTranspose_conjTranspose]
  · intro h
    ext X i j
    have h1 := congrArg Matrix.conjTranspose (h X)
    rw [hrel X, Matrix.conjTranspose_conjTranspose] at h1
    exact congrFun (congrFun h1.symm i) j

/-- **Example 3.13 (part 2, categorical form)** (`ex:BayesQM`): when $F : B \to A$ is
$*$-preserving and state-preserving between Hermitian density matrices with $\rho$ invertible,
$\overline{F}^L = \overline{F}^R$ iff there exists a $*$-preserving two-sided Bayes map
$\overline{F} : A \to B$. -/
theorem matrix_bayesMap_eq_iff_exists_starPreserving {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : IsStarPreserving F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_herm : ρ.IsHermitian)
    (hρ_inv : IsUnit ρ.det)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_herm : σ.IsHermitian)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ ↔
      ∃ FB : A ⟶ B,
        IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FB ∧
        IsRightBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F FB ∧
        IsStarPreserving FB := by
  obtain ⟨FL, FR, hFL_lin, hFR_lin, hFL_uniq, hFR_uniq⟩ :=
    matrix_bayesMap_unique F ρ hρ hρ_inv σ hσ hpres
  have hF_star : Matrix.IsStarPreservingMap F.toLinearMap :=
    (isStarPreserving_iff_isStarPreservingMap F).mp hF
  have hstar_iff :
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ ↔
        IsStarPreserving FL := by
    rw [matrix_leftBayes_eq_rightBayes_iff_starPreserving F.toLinearMap hF_star ρ hρ_herm σ hσ_herm,
      ← hFL_lin, isStarPreserving_iff_isStarPreservingMap]
  constructor
  · intro heq
    have hFL_star : IsStarPreserving FL := hstar_iff.mp heq
    have hFL_eq_FR : FL = FR := by
      apply hom_ext; intro X
      rw [LinearMap.congr_fun hFL_lin X, LinearMap.congr_fun hFR_lin X, heq]
    refine ⟨FL, (hFL_uniq FL).mpr rfl, ?_, hFL_star⟩
    rw [hFL_eq_FR]
    exact (hFR_uniq FR).mpr rfl
  · rintro ⟨FB, hFB_L, _, hFB_star⟩
    have hFB_eq : FB = FL := (hFL_uniq FB).mp hFB_L
    rw [hFB_eq] at hFB_star
    exact hstar_iff.mpr hFB_star

/-! ### Corollary 4.5: Explicit Formulas for Quantum Conditionals -/

@[simp]
theorem projX_toLinearMap (A B : MatrixAlgOpObj.{u}) :
    (projX A B).toLinearMap = iotaALin := by
  ext1 M
  simp only [projX, comp_toLinearMap, rightUnitor_hom_kronecker,
    whiskerLeft_toLinearMap_kronecker, ComonObj.counit, B.unitHom.map_one']
  rfl

@[simp]
theorem projY_toLinearMap (A B : MatrixAlgOpObj.{u}) :
    (projY A B).toLinearMap = iotaBLin := by
  ext1 N
  simp only [projY, comp_toLinearMap, leftUnitor_hom_kronecker,
    whiskerRight_toLinearMap_kronecker, ComonObj.counit, A.unitHom.map_one']
  rfl

/-- Left marginal of a bipartite density matrix $\nu$ is $\rho = \mathrm{Tr}_{\mathcal{B}}(\nu)$
(Corollary 4.5). -/
theorem marginalX_stateOfDensity (A B : MatrixAlgOpObj.{u})
    (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) (hν : ν.trace = 1) :
    marginalX (stateOfDensity (A ⊗ B) ν hν) =
      stateOfDensity A (Matrix.partialTraceRight ν)
        ((Matrix.trace_partialTraceRight
          (ν : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ)).trans hν) := by
  apply hom_ext; intro X; ext ⟨⟩ ⟨⟩
  simp only [marginalX, projX, comp_toLinearMap, whiskerLeft_toLinearMap_kronecker,
    rightUnitor_hom_kronecker, stateOfDensity_apply, ComonObj.counit, B.unitHom.map_one']
  let ν' : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ := ν
  exact (trace_partialTraceRight_mul ν' X).symm

/-- Right marginal of a bipartite density matrix $\nu$ is $\sigma = \mathrm{Tr}_{\mathcal{A}}(\nu)$
(Corollary 4.5). -/
theorem marginalY_stateOfDensity (A B : MatrixAlgOpObj.{u})
    (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) (hν : ν.trace = 1) :
    marginalY (stateOfDensity (A ⊗ B) ν hν) =
      stateOfDensity B (Matrix.partialTraceLeft ν)
        ((Matrix.trace_partialTraceLeft
          (ν : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ)).trans hν) := by
  apply hom_ext; intro Y; ext ⟨⟩ ⟨⟩
  simp only [marginalY, projY, comp_toLinearMap, whiskerRight_toLinearMap_kronecker,
    leftUnitor_hom_kronecker, stateOfDensity_apply, ComonObj.counit, A.unitHom.map_one']
  let ν' : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ := ν
  exact (trace_partialTraceLeft_mul ν' Y).symm

/-- Explicit $A$-conditional map $F(B) := \mathrm{Tr}_{\mathcal{B}}((\mathds{1}_m \otimes B)\nu)
\rho^{-1}$ (Corollary 4.5, Eq. 4.6 left). -/
noncomputable def matrixConditionalYLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun B := Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹
  map_add' B₁ B₂ := by
    simp [Matrix.kronecker_add, Matrix.add_mul, Matrix.partialTraceRight_add]
  map_smul' c B := by
    simp [Matrix.kronecker_smul, Matrix.partialTraceRight_smul]

@[simp]
theorem matrixConditionalYLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ)
    (B : Matrix n n ℂ) :
    matrixConditionalYLin ν ρ B =
      Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ B) * ν) * ρ⁻¹ :=
  rfl

/-- Explicit $B$-conditional map $G(A) := \sigma^{-1} \mathrm{Tr}_{\mathcal{A}}(\nu(A \otimes
\mathds{1}_n))$ (Corollary 4.5, Eq. 4.6 right). -/
noncomputable def matrixConditionalXLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (σ : Matrix n n ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := σ⁻¹ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ)))
  map_add' A₁ A₂ := by
    simp [Matrix.add_kronecker, Matrix.mul_add, Matrix.partialTraceLeft_add]
  map_smul' c A := by
    simp [Matrix.smul_kronecker, Matrix.partialTraceLeft_smul]

@[simp]
theorem matrixConditionalXLin_apply {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (σ : Matrix n n ℂ)
    (A : Matrix m m ℂ) :
    matrixConditionalXLin ν σ A =
      σ⁻¹ * Matrix.partialTraceLeft (ν * (A ⊗ₖ (1 : Matrix n n ℂ))) :=
  rfl

/-- **Corollary 4.5 (part 1a)** (`cor:formulaforQMconditionals`, Eq. 4.6 left): when the reduced
density matrix $\rho = \mathrm{Tr}_{\mathcal{B}}(\nu)$ is invertible,
$F(B) = \mathrm{Tr}_{\mathcal{B}}((\mathds{1}_m \otimes B)\nu)\rho^{-1}$ is the unique
$A$-conditional of $\zeta = \mathrm{Tr}(\nu\,\cdot\,)$, obtained via Theorem 4.1 and
Example 3.13. -/
theorem matrix_conditionalY_unique (A B : MatrixAlgOpObj.{u})
    (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) (hν : ν.trace = 1)
    (hρ_inv : IsUnit (Matrix.partialTraceRight ν).det) :
    let ζ := stateOfDensity (A ⊗ B) ν hν
    let ρ := Matrix.partialTraceRight ν
    ∃ F : A ⟶ B,
      F.toLinearMap = matrixConditionalYLin ν ρ ∧
      ∀ F' : A ⟶ B, IsXConditional ζ F' ↔ F' = F := by
  intro ζ ρ
  have hρ_tr : ρ.trace = 1 :=
    (Matrix.trace_partialTraceRight
      (ν : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ)).trans hν
  have hmargX : marginalX ζ = stateOfDensity A ρ hρ_tr :=
    marginalX_stateOfDensity A B ν hν
  obtain ⟨_, R, _, hR_lin, _, hR_uniq⟩ :=
    matrix_bayesMap_unique (projX A B) ρ hρ_tr hρ_inv ν hν hmargX
  have hR_state : IsRightBayesMap ζ (stateOfDensity A ρ hρ_tr) (projX A B) R :=
    (hR_uniq R).mpr rfl
  have hR : IsRightBayesMap ζ (marginalX ζ) (projX A B) R := by
    rwa [hmargX]
  have hF : IsXConditional ζ (R ≫ projY A B) :=
    conditionalX_of_rightBayesMap ζ R hR
  refine ⟨R ≫ projY A B, ?_, fun F' => ?_⟩
  · ext B_mat i j
    rw [comp_toLinearMap, LinearMap.congr_fun hR_lin, projX_toLinearMap, projY_toLinearMap]
    let ν' : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ := ν
    have hmat : matrixRightBayesLin iotaALin ρ ν (iotaBLin B_mat) =
        matrixConditionalYLin ν ρ B_mat := by
      change Matrix.adjointMap iotaALin (((1 : Matrix A.Index A.Index ℂ) ⊗ₖ B_mat) * ν') * ρ⁻¹ =
        partialTraceRightLin (((1 : Matrix A.Index A.Index ℂ) ⊗ₖ B_mat) * ν') * ρ⁻¹
      rw [adjointMap_iotaALin]
    exact congrFun (congrFun hmat i) j
  · constructor
    · intro hF'
      have hae : IsRightAEEquiv (marginalX ζ) F' (R ≫ projY A B) := hF'.ae_unique hF
      rw [hmargX] at hae
      exact (isRightAEEquiv_stateOfDensity_iff_eq ρ hρ_tr hρ_inv F' (R ≫ projY A B)).mp hae
    · rintro rfl
      exact hF

/-- **Corollary 4.5 (part 1b)** (`cor:formulaforQMconditionals`, Eq. 4.6 right): when the reduced
density matrix $\sigma = \mathrm{Tr}_{\mathcal{A}}(\nu)$ is invertible,
$G(A) = \sigma^{-1}\mathrm{Tr}_{\mathcal{A}}(\nu(A \otimes \mathds{1}_n))$ is the unique
$B$-conditional of $\zeta = \mathrm{Tr}(\nu\,\cdot\,)$, obtained via Theorem 4.1 and
Example 3.13. -/
theorem matrix_conditionalX_unique (A B : MatrixAlgOpObj.{u})
    (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) (hν : ν.trace = 1)
    (hσ_inv : IsUnit (Matrix.partialTraceLeft ν).det) :
    let ζ := stateOfDensity (A ⊗ B) ν hν
    let σ := Matrix.partialTraceLeft ν
    ∃ G : B ⟶ A,
      G.toLinearMap = matrixConditionalXLin ν σ ∧
      ∀ G' : B ⟶ A, IsYConditional ζ G' ↔ G' = G := by
  intro ζ σ
  have hσ_tr : σ.trace = 1 :=
    (Matrix.trace_partialTraceLeft
      (ν : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ)).trans hν
  have hmargY : marginalY ζ = stateOfDensity B σ hσ_tr :=
    marginalY_stateOfDensity A B ν hν
  obtain ⟨L, _, hL_lin, _, hL_uniq, _⟩ :=
    matrix_bayesMap_unique (projY A B) σ hσ_tr hσ_inv ν hν hmargY
  have hL_state : IsLeftBayesMap ζ (stateOfDensity B σ hσ_tr) (projY A B) L :=
    (hL_uniq L).mpr rfl
  have hL : IsLeftBayesMap ζ (marginalY ζ) (projY A B) L := by
    rwa [hmargY]
  have hG : IsYConditional ζ (L ≫ projX A B) :=
    conditionalY_of_leftBayesMap ζ L hL
  refine ⟨L ≫ projX A B, ?_, fun G' => ?_⟩
  · ext A_mat i j
    rw [comp_toLinearMap, LinearMap.congr_fun hL_lin, projX_toLinearMap, projY_toLinearMap]
    let ν' : Matrix (A.Index × B.Index) (A.Index × B.Index) ℂ := ν
    have hmat : matrixLeftBayesLin iotaBLin σ ν (iotaALin A_mat) =
        matrixConditionalXLin ν σ A_mat := by
      change σ⁻¹ * Matrix.adjointMap iotaBLin (ν' * (A_mat ⊗ₖ (1 : Matrix B.Index B.Index ℂ))) =
        σ⁻¹ * partialTraceLeftLin (ν' * (A_mat ⊗ₖ (1 : Matrix B.Index B.Index ℂ)))
      rw [adjointMap_iotaBLin]
    exact congrFun (congrFun hmat i) j
  · constructor
    · intro hG'
      have hae : IsLeftAEEquiv (marginalY ζ) G' (L ≫ projX A B) := hG'.ae_unique hG
      rw [hmargY] at hae
      exact (isLeftAEEquiv_stateOfDensity_iff_eq σ hσ_tr hσ_inv G' (L ≫ projX A B)).mp hae
    · rintro rfl
      exact hG

/-- **Corollary 4.5 (part 1)** (`cor:formulaforQMconditionals`, Eq. 4.6): when the reduced
density matrices $\rho = \mathrm{Tr}_{\mathcal{B}}(\nu)$ and
$\sigma = \mathrm{Tr}_{\mathcal{A}}(\nu)$ are invertible,
$F(B) = \mathrm{Tr}_{\mathcal{B}}((\mathds{1}_m \otimes B)\nu)\rho^{-1}$ and
$G(A) = \sigma^{-1}\mathrm{Tr}_{\mathcal{A}}(\nu(A \otimes \mathds{1}_n))$ are the unique
conditionals of $\zeta = \mathrm{Tr}(\nu\,\cdot\,)$. -/
theorem matrix_conditional_unique (A B : MatrixAlgOpObj.{u})
    (ν : Matrix (A ⊗ B).Index (A ⊗ B).Index ℂ) (hν : ν.trace = 1)
    (hρ_inv : IsUnit (Matrix.partialTraceRight ν).det)
    (hσ_inv : IsUnit (Matrix.partialTraceLeft ν).det) :
    let ζ := stateOfDensity (A ⊗ B) ν hν
    let ρ := Matrix.partialTraceRight ν
    let σ := Matrix.partialTraceLeft ν
    ∃ (F : A ⟶ B) (G : B ⟶ A),
      F.toLinearMap = matrixConditionalYLin ν ρ ∧
      G.toLinearMap = matrixConditionalXLin ν σ ∧
      (∀ F' : A ⟶ B, IsXConditional ζ F' ↔ F' = F) ∧
      (∀ G' : B ⟶ A, IsYConditional ζ G' ↔ G' = G) := by
  obtain ⟨F, hF_lin, hF_uniq⟩ := matrix_conditionalY_unique A B ν hν hρ_inv
  obtain ⟨G, hG_lin, hG_uniq⟩ := matrix_conditionalX_unique A B ν hν hσ_inv
  exact ⟨F, G, hF_lin, hG_lin, hF_uniq, hG_uniq⟩

/-- **Corollary 4.5 (part 2)** (`cor:formulaforQMconditionals`, Eq. 4.7 left):
$F^*(A) = \mathrm{Tr}_{\mathcal{A}}(\nu ((\rho^{-1} A) \otimes \mathds{1}_n))$. -/
theorem adjointMap_matrixConditionalYLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (ρ : Matrix m m ℂ)
    (A : Matrix m m ℂ) :
    Matrix.adjointMap (matrixConditionalYLin ν ρ) A =
      Matrix.partialTraceLeft (ν * ((ρ⁻¹ * A) ⊗ₖ (1 : Matrix n n ℂ))) := by
  rw [← trace_mul_eq_iff]
  intro B
  rw [Matrix.trace_mul_adjointMap_eq, trace_partialTraceLeft_mul]
  let L : Matrix (m × n) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ B
  let R : Matrix (m × n) (m × n) ℂ := (ρ⁻¹ * A) ⊗ₖ (1 : Matrix n n ℂ)
  change (A * (Matrix.partialTraceRight (L * ν) * ρ⁻¹)).trace = (ν * R * L).trace
  calc
    (A * (Matrix.partialTraceRight (L * ν) * ρ⁻¹)).trace =
      (Matrix.partialTraceRight (L * ν) * (ρ⁻¹ * A)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (L * ν * R).trace := trace_partialTraceRight_mul _ _
    _ = (L * (ν * R)).trace := by rw [Matrix.mul_assoc]
    _ = (ν * R * L).trace := Matrix.trace_mul_comm L (ν * R)

/-- **Corollary 4.5 (part 2)** (`cor:formulaforQMconditionals`, Eq. 4.7 right):
$G^*(B) = \mathrm{Tr}_{\mathcal{B}}((\mathds{1}_m \otimes (B \sigma^{-1})) \nu)$. -/
theorem adjointMap_matrixConditionalXLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ν : Matrix (m × n) (m × n) ℂ) (σ : Matrix n n ℂ)
    (B : Matrix n n ℂ) :
    Matrix.adjointMap (matrixConditionalXLin ν σ) B =
      Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ (B * σ⁻¹)) * ν) := by
  rw [← trace_mul_eq_iff]
  intro A
  rw [Matrix.trace_mul_adjointMap_eq, trace_partialTraceRight_mul]
  let L : Matrix (m × n) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ (B * σ⁻¹)
  let R : Matrix (m × n) (m × n) ℂ := A ⊗ₖ (1 : Matrix n n ℂ)
  change (B * (σ⁻¹ * Matrix.partialTraceLeft (ν * R))).trace = (L * ν * R).trace
  calc
    (B * (σ⁻¹ * Matrix.partialTraceLeft (ν * R))).trace =
      (Matrix.partialTraceLeft (ν * R) * (B * σ⁻¹)).trace := by
      rw [← Matrix.mul_assoc B σ⁻¹, Matrix.trace_mul_comm]
    _ = (ν * R * L).trace := trace_partialTraceLeft_mul _ _
    _ = (L * (ν * R)).trace := Matrix.trace_mul_comm (ν * R) L
    _ = (L * ν * R).trace := by rw [← Matrix.mul_assoc]

end Papers.arxiv_2102_01529
