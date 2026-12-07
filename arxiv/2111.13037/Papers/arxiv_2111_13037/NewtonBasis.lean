module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13037.OptimalRecovery
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Newton Basis, Cholesky Factorization, and Real-Time Incremental RKHS Updates

Formalization of the Section 3 Remark (Newton basis and incremental updates) of *Learning
dynamical systems from data: A simple cross-validation perspective, part III: Irregularly-Sampled
Time Series* (J. Lee, E. De Brouwer, B. Hamzi, H. Owhadi, `arXiv:2111.13037v2`, `submitted2.tex`)
under standard Lean axioms.

## Main declarations

* `rkhsGramMatrix`, `rkhsGramMatrix_eq_sampleGramMatrix`, `rkhsGramMatrix_eq_gram`,
  `posSemidef_rkhsGramMatrix`: empirical RKHS kernel Gram matrix $A = K(X, X)$.
* `exists_posDef_cholesky`, `inv_mul_of_isUnit`, `mul_inv_of_isUnit`, `isLowerTriangular_inv`:
  existence of a positive-diagonal invertible lower-triangular Cholesky factor $A = L L^\top$
  for every real positive-definite matrix, matrix-inverse identities, and preservation of lower
  triangularity under inversion.
* `newtonBasisVec`, `inner_newtonBasisVec_eq`, `choleskyInvTranspose_gram_eq_one`,
  `inner_newtonBasisVec_of_cholesky`, `orthonormal_newtonBasisVec_of_cholesky`,
  `span_newtonBasisVec_eq_span`, `span_newtonBasisVec_eq_of_cholesky`: Newton basis
  $v_j = \sum_i (L^{-\top})_{ij} K_{x_i}$, its RKHS orthonormality, and equality of spans.
* `sum_newtonBasisVec_eq_sum_kernelSection`, `sum_kernelSection_eq_sum_newtonBasisVec`,
  `rkhsOptimalRecovery_eq_sum_newtonBasisVec`: kernel-to-Newton basis conversion and exact
  Newton-basis expansion of the RKHS interpolant.
* `schurComplement_posDef_of_cholesky`, `exists_block_cholesky_update`,
  `newtonBasisVec_blockCholesky_inl`, `orthonormal_newtonBasisVec_blockCholesky`,
  `rkhsOptimalRecovery_append_eq_add_newton`: block Cholesky update for appended sample batches,
  preservation of existing Newton basis vectors, and exact real-time incremental RKHS interpolant
  update.
* `newtonExpansion`, `newtonExpansion_append`, `newtonExpansion_apply`,
  `newtonExpansion_append_apply`: sequence-level Newton expansion identities.
* `exists_rkhs_blockCholesky_incremental_witness`: concrete non-vacuity witness on a canonical
  Moore--Aronszajn RKHS with a non-diagonal positive-definite $2 \times 2$ kernel.

## Source correspondence

* Section 3 Remark (`submitted2.tex`, Section 3):
  `rkhsGramMatrix*`, `exists_posDef_cholesky`, `newtonBasisVec*`,
  `orthonormal_newtonBasisVec_of_cholesky`, `span_newtonBasisVec_eq_of_cholesky`,
  `sum_kernelSection_eq_sum_newtonBasisVec`, `rkhsOptimalRecovery_eq_sum_newtonBasisVec`,
  `exists_block_cholesky_update`, `rkhsOptimalRecovery_append_eq_add_newton`,
  `newtonExpansion*`.
-/

namespace Papers.arxiv_2111_13037

open Matrix InnerProductSpace
open scoped Matrix InnerProductSpace

public noncomputable section

/-! ## Section 1: RKHS Gram Matrix and Positive-Definite Cholesky Factorization -/

section GramAndCholesky

variable {X : Type*} {ι : Type*} {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Empirical RKHS kernel Gram matrix $A_{ij} = K(x_i, x_j)$ on an indexed sample $x : \iota \to X$.
-/
def rkhsGramMatrix (x : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ rkhsScalarKernel H (x i) (x j)

/-- Unfolding equation for `rkhsGramMatrix`. -/
lemma rkhsGramMatrix_def (x : ι → X) :
    rkhsGramMatrix H x = Matrix.of fun i j ↦ rkhsScalarKernel H (x i) (x j) := by rfl

/-- Entrywise evaluation of `rkhsGramMatrix`. -/
@[simp, grind =]
lemma rkhsGramMatrix_apply (x : ι → X) (i j : ι) :
    rkhsGramMatrix H x i j = rkhsScalarKernel H (x i) (x j) := by rfl

/-- On `Fin N`, `rkhsGramMatrix` coincides with `sampleGramMatrix (rkhsScalarKernel H)`. -/
lemma rkhsGramMatrix_eq_sampleGramMatrix (x : Fin N → X) :
    rkhsGramMatrix H x = sampleGramMatrix (rkhsScalarKernel H) x := by
  ext i j
  simp [rkhsGramMatrix_apply, sampleGramMatrix_apply]

/-- The RKHS Gram matrix coincides with the Hilbert-space Gram matrix of kernel sections. -/
theorem rkhsGramMatrix_eq_gram (x : ι → X) :
    rkhsGramMatrix H x = Matrix.gram ℝ (fun i ↦ rkhsKernelSection H (x i)) := by
  ext i j
  simp [rkhsGramMatrix_apply, Matrix.gram_apply]

/-- On `Fin N`, `rkhsGramMatrix` coincides with `optimalRecoveryGram` of kernel sections. -/
lemma rkhsGramMatrix_eq_optimalRecoveryGram (x : Fin N → X) :
    rkhsGramMatrix H x = optimalRecoveryGram (fun i ↦ rkhsKernelSection H (x i)) := by
  rw [rkhsGramMatrix_eq_sampleGramMatrix]
  exact (optimalRecoveryGram_rkhsKernelSection H x).symm

/-- Every empirical RKHS Gram matrix is positive semidefinite. -/
theorem posSemidef_rkhsGramMatrix (x : ι → X) :
    (rkhsGramMatrix H x).PosSemidef := by
  have hsub : rkhsGramMatrix H x = (Matrix.of (rkhsScalarKernel H)).submatrix x x := by
    ext i j; rfl
  rw [hsub]
  exact (posSemidef_rkhsScalarKernel H).submatrix x

variable {H}

/-- Left inverse identity $L^{-1} L = I$ for an invertible real matrix $L$. -/
lemma inv_mul_of_isUnit [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsUnit L) :
    L⁻¹ * L = 1 :=
  Matrix.nonsing_inv_mul L ((Matrix.isUnit_iff_isUnit_det L).mp hL)

/-- Right inverse identity $L L^{-1} = I$ for an invertible real matrix $L$. -/
lemma mul_inv_of_isUnit [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsUnit L) :
    L * L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL)

/-- The inverse of an invertible lower-triangular real matrix on `Fin N` is lower triangular. -/
theorem isLowerTriangular_inv {L : Matrix (Fin N) (Fin N) ℝ} (hL : L.IsLowerTriangular)
    (hU : IsUnit L) : L⁻¹.IsLowerTriangular := by
  have hdet_ne : L.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det L).mp hU).ne_zero
  rw [Matrix.det_of_isLowerTriangular L hL] at hdet_ne
  have hdiag : ∀ i : Fin N, L i i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  have hmul : L * L⁻¹ = 1 := mul_inv_of_isUnit hU
  have haux : ∀ k : ℕ, ∀ (i j : Fin N), i.val = k → i < j → L⁻¹ i j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i j hik hij
      have h0 : (L * L⁻¹) i j = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_lt hij)]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ r : Fin N, L i r * L⁻¹ r j = L i i * L⁻¹ i j := by
        refine Finset.sum_eq_single i (fun r _ hri ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [ih r.val (hik ▸ hlt) r j rfl (lt_trans hlt hij), mul_zero]
        · rw [hL hgt, zero_mul]
      rw [hsum] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hdiag i)
  intro i j hij
  exact haux i.val i j rfl hij

/-- Every real symmetric positive-definite matrix $A \in \mathbb{R}^{N \times N}$ admits a
lower-triangular Cholesky factorization $A = L L^\top$ with strictly positive diagonal and
invertible factor $L$. -/
theorem exists_posDef_cholesky {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    ∃ L : Matrix (Fin N) (Fin N) ℝ,
      L.IsLowerTriangular ∧ (∀ i : Fin N, 0 < L i i) ∧ IsUnit L ∧ A = L * Lᵀ := by
  rcases hA.posSemidef.exists_isLowerTriangular_mul_transpose_self with
    ⟨L, hL_tri, hL_diag, hA_eq⟩
  have hdet_pos : 0 < (L * Lᵀ).det := hA_eq ▸ hA.det_pos
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet_pos
  have hL_det_ne : L.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL_det_ne)
  have hprod_ne : ∏ i : Fin N, L i i ≠ 0 := by
    rwa [← Matrix.det_of_isLowerTriangular L hL_tri]
  have hdiag_pos : ∀ i : Fin N, 0 < L i i := fun i ↦
    lt_of_le_of_ne (hL_diag i)
      (Ne.symm (Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)))
  exact ⟨L, hL_tri, hdiag_pos, hL_unit, hA_eq⟩

end GramAndCholesky

/-! ## Section 2: Newton Basis Vectors, Orthonormality, Span, and Basis Conversion -/

section NewtonBasisCore

variable {X : Type*} {ι : Type*} [Fintype ι] {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Newton basis vector $v_j = \sum_{i} B_{ij} K_{x_i} \in \mathcal{H}$ induced by a sample
$x : \iota \to X$ and transformation matrix $B \in \mathbb{R}^{\iota \times \iota}$. -/
def newtonBasisVec (x : ι → X) (B : Matrix ι ι ℝ) (j : ι) : H :=
  ∑ i : ι, B i j • rkhsKernelSection H (x i)

/-- Unfolding equation for `newtonBasisVec`. -/
lemma newtonBasisVec_def (x : ι → X) (B : Matrix ι ι ℝ) (j : ι) :
    newtonBasisVec H x B j = ∑ i : ι, B i j • rkhsKernelSection H (x i) := by rfl

/-- Pointwise evaluation of a Newton basis vector:
$v_j(z) = \sum_i B_{ij} K(x_i, z)$. -/
@[simp, grind =]
theorem newtonBasisVec_apply (x : ι → X) (B : Matrix ι ι ℝ) (j : ι) (z : X) :
    newtonBasisVec H x B j z = ∑ i : ι, B i j * rkhsScalarKernel H (x i) z := by
  rw [newtonBasisVec_def, ← inner_rkhsKernelSection_right H _ z, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_rkhsKernelSection]

/-- Symmetric pointwise evaluation of a Newton basis vector:
$v_j(z) = \sum_i B_{ij} K(z, x_i)$. -/
theorem newtonBasisVec_apply_symm (x : ι → X) (B : Matrix ι ι ℝ) (j : ι) (z : X) :
    newtonBasisVec H x B j z = ∑ i : ι, B i j * rkhsScalarKernel H z (x i) := by
  rw [newtonBasisVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rkhsScalarKernel_symm]

/-- RKHS inner product of Newton basis vectors:
$\langle v_j, v_k \rangle_{\mathcal{H}} = (B^\top A B)_{jk}$. -/
theorem inner_newtonBasisVec_eq (x : ι → X) (B : Matrix ι ι ℝ) (j k : ι) :
    ⟪newtonBasisVec H x B j, newtonBasisVec H x B k⟫_ℝ =
      (Bᵀ * rkhsGramMatrix H x * B) j k := by
  rw [newtonBasisVec_def, newtonBasisVec_def, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_rkhsKernelSection]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rkhsGramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Algebraic congruence identity $(L^{-\top})^\top (L L^\top) L^{-\top} = I$. -/
theorem choleskyInvTranspose_gram_eq_one [DecidableEq ι] {A L L_inv : Matrix ι ι ℝ}
    (hA : A = L * Lᵀ) (hinv : L_inv * L = 1) :
    (L_invᵀ)ᵀ * A * L_invᵀ = 1 := by
  rw [Matrix.transpose_transpose, hA, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul, ← Matrix.transpose_mul, hinv, Matrix.transpose_one]

/-- Orthonormality matrix identity for Newton basis vectors formed from a Cholesky factor:
$\langle v_j, v_k \rangle_{\mathcal{H}} = \delta_{jk}$. -/
theorem inner_newtonBasisVec_of_cholesky [DecidableEq ι] (x : ι → X) {L L_inv : Matrix ι ι ℝ}
    (hA : rkhsGramMatrix H x = L * Lᵀ) (hinv : L_inv * L = 1) (j k : ι) :
    ⟪newtonBasisVec H x L_invᵀ j, newtonBasisVec H x L_invᵀ k⟫_ℝ = if j = k then 1 else 0 := by
  rw [inner_newtonBasisVec_eq, choleskyInvTranspose_gram_eq_one hA hinv, Matrix.one_apply]

/-- Newton basis vectors constructed from a Cholesky factorization $A = L L^\top$ via
$B = L^{-\top}$ are orthonormal in the RKHS inner product. -/
theorem orthonormal_newtonBasisVec_of_cholesky [DecidableEq ι] (x : ι → X)
    {L L_inv : Matrix ι ι ℝ} (hA : rkhsGramMatrix H x = L * Lᵀ) (hinv : L_inv * L = 1) :
    Orthonormal ℝ (newtonBasisVec H x L_invᵀ) := by
  rw [orthonormal_iff_ite]
  exact inner_newtonBasisVec_of_cholesky H x hA hinv

/-- Every Newton basis vector lies in the linear span of the kernel sections $\{K_{x_i}\}$. -/
theorem span_newtonBasisVec_le (x : ι → X) (B : Matrix ι ι ℝ) :
    Submodule.span ℝ (Set.range (newtonBasisVec H x B)) ≤
      Submodule.span ℝ (Set.range fun i ↦ rkhsKernelSection H (x i)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  rw [newtonBasisVec_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Whenever $B$ has a right inverse $C$ ($B C = I$), the Newton basis spans the same subspace
as the kernel sections $\{K_{x_i}\}$. -/
theorem span_newtonBasisVec_eq_span [DecidableEq ι] (x : ι → X) {B C : Matrix ι ι ℝ}
    (hBC : B * C = 1) :
    Submodule.span ℝ (Set.range (newtonBasisVec H x B)) =
      Submodule.span ℝ (Set.range fun i ↦ rkhsKernelSection H (x i)) := by
  refine le_antisymm (span_newtonBasisVec_le H x B) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hrep : rkhsKernelSection H (x k) = ∑ j : ι, C j k • newtonBasisVec H x B j := by
    simp_rw [newtonBasisVec_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff : ∀ i : ι, (∑ j : ι, (C j k * B i j) • rkhsKernelSection H (x i)) =
        (B * C) i k • rkhsKernelSection H (x i) := fun i ↦ by
      rw [← Finset.sum_smul, Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hcoeff, hBC, Matrix.one_apply]
    symm
    refine Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
      (fun hk ↦ absurd (Finset.mem_univ k) hk) |>.trans ?_
    simp
  rw [hrep]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- For any invertible Cholesky factor $L$ ($L_{\mathrm{inv}} L = I$), the Newton basis spans the
exact same RKHS subspace as the kernel sections $\{K_{x_i}\}$. -/
theorem span_newtonBasisVec_eq_of_cholesky [DecidableEq ι] (x : ι → X) {L L_inv : Matrix ι ι ℝ}
    (hinv : L_inv * L = 1) :
    Submodule.span ℝ (Set.range (newtonBasisVec H x L_invᵀ)) =
      Submodule.span ℝ (Set.range fun i ↦ rkhsKernelSection H (x i)) := by
  have hmul : L_invᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, mul_eq_one_comm.mp hinv, Matrix.transpose_one]
  exact span_newtonBasisVec_eq_span H x hmul

/-- Newton-to-kernel basis conversion:
$\sum_j b_j v_j = \sum_i (B b)_i K_{x_i}$. -/
theorem sum_newtonBasisVec_eq_sum_kernelSection (x : ι → X) (B : Matrix ι ι ℝ) (b : ι → ℝ) :
    (∑ j : ι, b j • newtonBasisVec H x B j) =
      ∑ i : ι, (B *ᵥ b) i • rkhsKernelSection H (x i) := by
  simp_rw [newtonBasisVec_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Kernel-to-Newton basis conversion:
$\sum_i c_i K_{x_i} = \sum_j (L^\top c)_j v_j$ for $B = L^{-\top}$. -/
theorem sum_kernelSection_eq_sum_newtonBasisVec [DecidableEq ι] (x : ι → X)
    {L L_inv : Matrix ι ι ℝ} (hinv : L_inv * L = 1) (c : ι → ℝ) :
    (∑ i : ι, c i • rkhsKernelSection H (x i)) =
      ∑ j : ι, (Lᵀ *ᵥ c) j • newtonBasisVec H x L_invᵀ j := by
  rw [sum_newtonBasisVec_eq_sum_kernelSection, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    mul_eq_one_comm.mp hinv, Matrix.transpose_one, Matrix.one_mulVec]

/-- Exact Newton-basis expansion of the RKHS optimal recovery interpolant:
if $A = L L^\top$ and $L_{\mathrm{inv}} L = I$, then
$v^* = \sum_{j=1}^N (L_{\mathrm{inv}} y)_j v_j$. -/
theorem rkhsOptimalRecovery_eq_sum_newtonBasisVec (x : Fin N → X) (y : Fin N → ℝ)
    {L L_inv : Matrix (Fin N) (Fin N) ℝ} (hA : rkhsGramMatrix H x = L * Lᵀ)
    (hinv : L_inv * L = 1) :
    rkhsOptimalRecovery H x y =
      ∑ j : Fin N, (L_inv *ᵥ y) j • newtonBasisVec H x L_invᵀ j := by
  have hmul_comm : L * L_inv = 1 := mul_eq_one_comm.mp hinv
  have hAinv : (rkhsGramMatrix H x)⁻¹ = L_invᵀ * L_inv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc Lᵀ, ← Matrix.transpose_mul, hinv,
      Matrix.transpose_one, Matrix.one_mul, hmul_comm]
  rw [rkhsOptimalRecovery_def, optimalRecoverySol_eq_sum_mulVec,
    ← rkhsGramMatrix_eq_optimalRecoveryGram, hAinv,
    sum_newtonBasisVec_eq_sum_kernelSection, Matrix.mulVec_mulVec]

/-- Pointwise evaluation of the exact Newton-basis expansion of the RKHS interpolant:
$v^*(z) = \sum_{j=1}^N (L_{\mathrm{inv}} y)_j v_j(z)$. -/
theorem rkhsOptimalRecovery_apply_eq_sum_newtonBasisVec (x : Fin N → X) (y : Fin N → ℝ)
    {L L_inv : Matrix (Fin N) (Fin N) ℝ} (hA : rkhsGramMatrix H x = L * Lᵀ)
    (hinv : L_inv * L = 1) (z : X) :
    rkhsOptimalRecovery H x y z =
      ∑ j : Fin N, (L_inv *ᵥ y) j * newtonBasisVec H x L_invᵀ j z := by
  rw [rkhsOptimalRecovery_eq_sum_newtonBasisVec H x y hA hinv,
    ← inner_rkhsKernelSection_right H _ z, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_rkhsKernelSection_right]

end NewtonBasisCore

/-! ## Section 3: Block Cholesky Update and Real-Time Incremental RKHS Interpolant Update -/

section BlockCholeskyAndIncrementalUpdate

variable {X : Type*} {N m : ℕ}

private lemma sumElim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma isLowerTriangular_reindex_fromBlocks {L₁₁ : Matrix (Fin N) (Fin N) ℝ}
    {L₂₁ : Matrix (Fin m) (Fin N) ℝ} {L₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hL₁₁ : L₁₁.IsLowerTriangular) (hL₂₂ : L₂₂.IsLowerTriangular) :
    ((Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂).reindex finSumFinEquiv
      finSumFinEquiv).IsLowerTriangular := by
  intro i j hij
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  rw [OrderDual.toDual_lt_toDual] at hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  cases a with
  | inl i₁ =>
    cases b with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₁₁]
      apply hL₁₁
      rw [OrderDual.toDual_lt_toDual]
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_castAdd, Fin.val_castAdd] at hij
      exact Fin.lt_def.mpr hij
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr i₂ =>
    cases b with
    | inl j₁ =>
      exfalso
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
        Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂]
      apply hL₂₂
      rw [OrderDual.toDual_lt_toDual]
      rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_natAdd, Fin.val_natAdd] at hij
      exact Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hij)

/-- Positive definiteness of the Schur complement $S = A_{22} - L_{21} L_{21}^\top$ where
$L_{21} = A_{12}^\top L_{11}^{-\top}$, given that the block matrix
$\begin{pmatrix} A_{11} & A_{12} \\ A_{12}^\top & A_{22} \end{pmatrix}$ is positive definite
and $A_{11} = L_{11} L_{11}^\top$ with $L_{11}$ invertible. -/
theorem schurComplement_posDef_of_cholesky
    {A₁₁ : Matrix (Fin N) (Fin N) ℝ} {A₁₂ : Matrix (Fin N) (Fin m) ℝ}
    {A₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hA' : (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂).PosDef)
    {L₁₁ : Matrix (Fin N) (Fin N) ℝ} (hL₁₁_unit : IsUnit L₁₁)
    (hA₁₁ : A₁₁ = L₁₁ * L₁₁ᵀ) :
    (A₂₂ - (A₁₂ᵀ * (L₁₁⁻¹)ᵀ) * (A₁₂ᵀ * (L₁₁⁻¹)ᵀ)ᵀ).PosDef := by
  set L₂₁ : Matrix (Fin m) (Fin N) ℝ := A₁₂ᵀ * (L₁₁⁻¹)ᵀ
  set S : Matrix (Fin m) (Fin m) ℝ := A₂₂ - L₂₁ * L₂₁ᵀ
  have hA₂₂_symm : A₂₂ᵀ = A₂₂ := by
    have hH := hA'.isHermitian.eq
    ext j k
    have hjk := congr_fun (congr_fun hH (Sum.inr j)) (Sum.inr k)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hjk
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hA₂₂_symm]
  have hmul_r : L₁₁ * L₁₁⁻¹ = 1 := mul_inv_of_isUnit hL₁₁_unit
  have hmul_l : L₁₁⁻¹ * L₁₁ = 1 := inv_mul_of_isUnit hL₁₁_unit
  have hL₂₁_t : L₂₁ᵀ = L₁₁⁻¹ * A₁₂ := by
    simp [L₂₁, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS_herm, fun v hv ↦ ?_⟩
  let u : Fin N → ℝ := -((L₁₁⁻¹)ᵀ *ᵥ (L₂₁ᵀ *ᵥ v))
  let w : Fin N ⊕ Fin m → ℝ := Sum.elim u v
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    ext j
    have hj := congr_fun h0 (Sum.inr j)
    simpa [w] using hj
  have htop : A₁₁ *ᵥ u + A₁₂ *ᵥ v = 0 := by
    have h1 : A₁₁ *ᵥ u = -(A₁₂ *ᵥ v) := by
      simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hA₁₁, hL₂₁_t]
      have hmat : L₁₁ * L₁₁ᵀ * ((L₁₁⁻¹)ᵀ * (L₁₁⁻¹ * A₁₂)) = A₁₂ := by
        calc
          L₁₁ * L₁₁ᵀ * ((L₁₁⁻¹)ᵀ * (L₁₁⁻¹ * A₁₂))
              = L₁₁ * (L₁₁ᵀ * (L₁₁⁻¹)ᵀ) * L₁₁⁻¹ * A₁₂ := by simp [Matrix.mul_assoc]
          _ = L₁₁ * (L₁₁⁻¹ * L₁₁)ᵀ * L₁₁⁻¹ * A₁₂ := by rw [← Matrix.transpose_mul]
          _ = L₁₁ * 1 * L₁₁⁻¹ * A₁₂ := by rw [hmul_l, Matrix.transpose_one]
          _ = (L₁₁ * L₁₁⁻¹) * A₁₂ := by simp [Matrix.mul_assoc]
          _ = A₁₂ := by rw [hmul_r, Matrix.one_mul]
      rw [hmat]
    rw [h1, neg_add_cancel]
  have hbot : A₁₂ᵀ *ᵥ u + A₂₂ *ᵥ v = S *ᵥ v := by
    have h2 : A₁₂ᵀ *ᵥ u = -((L₂₁ * L₂₁ᵀ) *ᵥ v) := by
      simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, L₂₁, Matrix.mul_assoc]
    rw [h2]
    simp only [S, Matrix.sub_mulVec]
    abel
  have hquad : star w ⬝ᵥ (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ *ᵥ w) = star v ⬝ᵥ (S *ᵥ v) := by
    have hstarw : star w = Sum.elim u v := by ext x; cases x <;> simp [w]
    have hstarv : star v = v := by ext j; simp
    have hwi : w ∘ Sum.inl = u := rfl
    have hwr : w ∘ Sum.inr = v := rfl
    rw [hstarw, hstarv, Matrix.fromBlocks_mulVec, hwi, hwr, htop, hbot, sumElim_dotProduct,
      dotProduct_zero, zero_add]
  rw [← hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA').2 hw

/-- **Block Cholesky update theorem.** Given a positive-definite block matrix
$A' = \begin{pmatrix} A_{11} & A_{12} \\ A_{12}^\top & A_{22} \end{pmatrix}$ and a lower-triangular
invertible Cholesky factor $L_{11}$ of $A_{11}$, setting $L_{21} = A_{12}^\top L_{11}^{-\top}$ and
factoring the positive-definite Schur complement
$S = A_{22} - L_{21} L_{21}^\top = L_{22} L_{22}^\top$ yields an updated invertible Cholesky factor
$L' = \begin{pmatrix} L_{11} & 0 \\ L_{21} & L_{22} \end{pmatrix}$ with explicit block inverse
$(L')^{-1} = \begin{pmatrix} L_{11}^{-1} & 0 \\ -L_{22}^{-1} L_{21} L_{11}^{-1} & L_{22}^{-1}
\end{pmatrix}$ whose transport along `finSumFinEquiv` is lower triangular. -/
theorem exists_block_cholesky_update
    {A₁₁ : Matrix (Fin N) (Fin N) ℝ} {A₁₂ : Matrix (Fin N) (Fin m) ℝ}
    {A₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hA' : (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂).PosDef)
    {L₁₁ : Matrix (Fin N) (Fin N) ℝ} (hL₁₁_tri : L₁₁.IsLowerTriangular)
    (hL₁₁_unit : IsUnit L₁₁) (hA₁₁ : A₁₁ = L₁₁ * L₁₁ᵀ) :
    let L₂₁ : Matrix (Fin m) (Fin N) ℝ := A₁₂ᵀ * (L₁₁⁻¹)ᵀ
    ∃ L₂₂ : Matrix (Fin m) (Fin m) ℝ,
      L₂₂.IsLowerTriangular ∧
      (∀ j : Fin m, 0 < L₂₂ j j) ∧
      IsUnit L₂₂ ∧
      A₂₂ - L₂₁ * L₂₁ᵀ = L₂₂ * L₂₂ᵀ ∧
      (let L' := Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂;
        Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ = L' * L'ᵀ ∧
        IsUnit L' ∧
        L'⁻¹ = Matrix.fromBlocks L₁₁⁻¹ 0 (-(L₂₂⁻¹ * L₂₁ * L₁₁⁻¹)) L₂₂⁻¹ ∧
        (L'.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular) := by
  intro L₂₁
  have hS : (A₂₂ - L₂₁ * L₂₁ᵀ).PosDef :=
    schurComplement_posDef_of_cholesky hA' hL₁₁_unit hA₁₁
  rcases exists_posDef_cholesky hS with ⟨L₂₂, hL₂₂_tri, hL₂₂_pos, hL₂₂_unit, hS_eq⟩
  refine ⟨L₂₂, hL₂₂_tri, hL₂₂_pos, hL₂₂_unit, hS_eq, ?_⟩
  set L' : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ := Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂
  set L'_inv : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ :=
    Matrix.fromBlocks L₁₁⁻¹ 0 (-(L₂₂⁻¹ * L₂₁ * L₁₁⁻¹)) L₂₂⁻¹
  have h11r : L₁₁ * L₁₁⁻¹ = 1 := mul_inv_of_isUnit hL₁₁_unit
  have h11l : L₁₁⁻¹ * L₁₁ = 1 := inv_mul_of_isUnit hL₁₁_unit
  have h22l : L₂₂⁻¹ * L₂₂ = 1 := inv_mul_of_isUnit hL₂₂_unit
  have h12_eq : L₁₁ * L₂₁ᵀ = A₁₂ := by
    simp only [L₂₁, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, h11r,
      Matrix.one_mul]
  have h21_eq : L₂₁ * L₁₁ᵀ = A₁₂ᵀ := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congr_arg Matrix.transpose h12_eq
  have h22_eq : L₂₁ * L₂₁ᵀ + L₂₂ * L₂₂ᵀ = A₂₂ := by
    rw [← hS_eq, add_sub_cancel]
  have hfac : Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂ = L' * L'ᵀ := by
    simp only [L', Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, hA₁₁, h12_eq, h21_eq, h22_eq]
  have hlinv : L'_inv * L' = 1 := by
    simp only [L'_inv, L', Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, h11l, h22l]
    have hbl : -(L₂₂⁻¹ * L₂₁ * L₁₁⁻¹) * L₁₁ + L₂₂⁻¹ * L₂₁ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, h11l, Matrix.mul_one, neg_add_cancel]
    rw [hbl, Matrix.fromBlocks_one]
  have hrinv : L' * L'_inv = 1 := mul_eq_one_comm.mp hlinv
  have hL'_unit : IsUnit L' := ⟨⟨L', L'_inv, hrinv, hlinv⟩, rfl⟩
  have hL'_inv_eq : L'⁻¹ = L'_inv := Matrix.inv_eq_left_inv hlinv
  have hL'_tri : (L'.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular :=
    isLowerTriangular_reindex_fromBlocks hL₁₁_tri hL₂₂_tri
  exact ⟨hfac, hL'_unit, hL'_inv_eq, hL'_tri⟩

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Block decomposition of the empirical RKHS Gram matrix on an appended sample
`Sum.elim x₁ x₂`. -/
theorem rkhsGramMatrix_sumElim_eq_fromBlocks (x₁ : Fin N → X) (x₂ : Fin m → X) :
    let A₁₂ : Matrix (Fin N) (Fin m) ℝ :=
      Matrix.of fun i j ↦ rkhsScalarKernel H (x₁ i) (x₂ j)
    rkhsGramMatrix H (Sum.elim x₁ x₂) =
      Matrix.fromBlocks (rkhsGramMatrix H x₁) A₁₂ A₁₂ᵀ (rkhsGramMatrix H x₂) := by
  intro A₁₂
  ext p q
  cases p <;> cases q
  · simp [rkhsGramMatrix_apply]
  · simp [rkhsGramMatrix_apply, A₁₂]
  · simp [rkhsGramMatrix_apply, A₁₂, rkhsScalarKernel_symm]
  · simp [rkhsGramMatrix_apply]

/-- Preservation of old Newton basis vectors under a block-lower-triangular Cholesky inverse:
for every $j \in \mathrm{Fin}\,N$, the $(\mathrm{inl}\,j)$-th updated Newton basis vector equals
the original $j$-th Newton basis vector. -/
theorem newtonBasisVec_blockCholesky_inl (x₁ : Fin N → X) (x₂ : Fin m → X)
    (M₁₁ : Matrix (Fin N) (Fin N) ℝ) (M₂₁ : Matrix (Fin m) (Fin N) ℝ)
    (M₂₂ : Matrix (Fin m) (Fin m) ℝ) (j : Fin N) :
    newtonBasisVec H (Sum.elim x₁ x₂) (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂)ᵀ (Sum.inl j) =
      newtonBasisVec H x₁ M₁₁ᵀ j := by
  rw [newtonBasisVec_def, newtonBasisVec_def, Fintype.sum_sum_type]
  have hzero :
      (∑ k : Fin m,
        (Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂)ᵀ (Sum.inr k) (Sum.inl j) •
          rkhsKernelSection H (Sum.elim x₁ x₂ (Sum.inr k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Orthonormality of all $N + m$ updated Newton basis vectors on `Fin N ⊕ Fin m`. -/
theorem orthonormal_newtonBasisVec_blockCholesky (x₁ : Fin N → X) (x₂ : Fin m → X)
    {L' : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ}
    (hA' : rkhsGramMatrix H (Sum.elim x₁ x₂) = L' * L'ᵀ) (hU : IsUnit L') :
    Orthonormal ℝ (newtonBasisVec H (Sum.elim x₁ x₂) (L'⁻¹)ᵀ) :=
  orthonormal_newtonBasisVec_of_cholesky H (Sum.elim x₁ x₂) hA' (inv_mul_of_isUnit hU)

private lemma finAppend_eq_sumElim_comp {α : Type*} (a : Fin N → α) (b : Fin m → α) :
    Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective k
  cases p with
  | inl i => simp [finSumFinEquiv]
  | inr j => simp [finSumFinEquiv]

private lemma rkhsGramMatrix_append_eq_reindex (x₁ : Fin N → X) (x₂ : Fin m → X) :
    rkhsGramMatrix H (Fin.append x₁ x₂) =
      (rkhsGramMatrix H (Sum.elim x₁ x₂)).reindex finSumFinEquiv finSumFinEquiv := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, rkhsGramMatrix_apply, rkhsGramMatrix_apply,
    finAppend_eq_sumElim_comp, Function.comp_apply, Function.comp_apply]

private lemma newtonBasisVec_reindex_eq (x₁ : Fin N → X) (x₂ : Fin m → X)
    (B : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ) (p : Fin N ⊕ Fin m) :
    newtonBasisVec H (Fin.append x₁ x₂) (B.reindex finSumFinEquiv finSumFinEquiv)
        (finSumFinEquiv p) =
      newtonBasisVec H (Sum.elim x₁ x₂) B p := by
  rw [newtonBasisVec_def, newtonBasisVec_def]
  rw [← Equiv.sum_comp finSumFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, finAppend_eq_sumElim_comp, Function.comp_apply, Equiv.symm_apply_apply]

/-- **Exact real-time incremental RKHS interpolant update.**
Given an existing sample $(x_1, y_1)$ with lower-triangular invertible Cholesky factor $L_{11}$ of
$K(x_1, x_1)$ and a new batch $(x_2, y_2)$ such that the augmented kernel matrix
$K(\mathrm{append}\, x_1\, x_2, \mathrm{append}\, x_1\, x_2)$ is positive definite, there exists a
lower-triangular invertible updated Cholesky factor $L_{\mathrm{fin}}$ extending $L_{11}$ by
$L_{21} = A_{12}^\top L_{11}^{-\top}$ and Schur factor $L_{22}$ such that the updated Newton basis
$v_{\mathrm{fin}}$ on $\mathrm{Fin}\,(N + m)$ satisfies:
1. $v_{\mathrm{fin}}$ is orthonormal in $\mathcal{H}$;
2. the first $N$ basis vectors are preserved verbatim:
   $v_{\mathrm{fin}}(\mathrm{castAdd}\,m\,i) = v_{\mathrm{old}}(i)$;
3. the new exact RKHS interpolant decomposes incrementally as
   $f_{\mathrm{new}} = f_{\mathrm{old}} + \sum_{j=1}^m c_{\mathrm{new}, j} v_{\mathrm{new}, j}$
   with $c_{\mathrm{new}} = L_{22}^{-1} (y_2 - L_{21} L_{11}^{-1} y_1)$;
4. $f_{\mathrm{new}}$ interpolates all $N + m$ points: $f_{\mathrm{new}}(x_1(i)) = y_1(i)$ and
   $f_{\mathrm{new}}(x_2(j)) = y_2(j)$. -/
theorem rkhsOptimalRecovery_append_eq_add_newton
    (x₁ : Fin N → X) (x₂ : Fin m → X) (y₁ : Fin N → ℝ) (y₂ : Fin m → ℝ)
    (hA_append : (rkhsGramMatrix H (Fin.append x₁ x₂)).PosDef)
    {L₁₁ : Matrix (Fin N) (Fin N) ℝ} (hL₁₁_tri : L₁₁.IsLowerTriangular)
    (hL₁₁_unit : IsUnit L₁₁) (hA₁₁ : rkhsGramMatrix H x₁ = L₁₁ * L₁₁ᵀ) :
    let A₁₂ : Matrix (Fin N) (Fin m) ℝ :=
      Matrix.of fun i j ↦ rkhsScalarKernel H (x₁ i) (x₂ j)
    let L₂₁ : Matrix (Fin m) (Fin N) ℝ := A₁₂ᵀ * (L₁₁⁻¹)ᵀ
    ∃ (L₂₂ : Matrix (Fin m) (Fin m) ℝ) (L_fin : Matrix (Fin (N + m)) (Fin (N + m)) ℝ),
      L₂₂.IsLowerTriangular ∧
      (∀ j : Fin m, 0 < L₂₂ j j) ∧
      IsUnit L₂₂ ∧
      L_fin.IsLowerTriangular ∧
      IsUnit L_fin ∧
      rkhsGramMatrix H (Fin.append x₁ x₂) = L_fin * L_finᵀ ∧
      (let v_fin := newtonBasisVec H (Fin.append x₁ x₂) (L_fin⁻¹)ᵀ
       let f_old := rkhsOptimalRecovery H x₁ y₁
       let f_new := rkhsOptimalRecovery H (Fin.append x₁ x₂) (Fin.append y₁ y₂)
       let c_new := L₂₂⁻¹ *ᵥ (y₂ - L₂₁ *ᵥ (L₁₁⁻¹ *ᵥ y₁))
       Orthonormal ℝ v_fin ∧
       (∀ i : Fin N, v_fin (Fin.castAdd m i) = newtonBasisVec H x₁ (L₁₁⁻¹)ᵀ i) ∧
       f_new = f_old + ∑ j : Fin m, c_new j • v_fin (Fin.natAdd N j) ∧
       (∀ i : Fin N, f_new (x₁ i) = y₁ i) ∧
       (∀ j : Fin m, f_new (x₂ j) = y₂ j)) := by
  intro A₁₂ L₂₁
  have hblock :
      rkhsGramMatrix H (Sum.elim x₁ x₂) =
        Matrix.fromBlocks (rkhsGramMatrix H x₁) A₁₂ A₁₂ᵀ (rkhsGramMatrix H x₂) :=
    rkhsGramMatrix_sumElim_eq_fromBlocks H x₁ x₂
  have hA'_pos :
      (Matrix.fromBlocks (rkhsGramMatrix H x₁) A₁₂ A₁₂ᵀ (rkhsGramMatrix H x₂)).PosDef := by
    rw [← hblock]
    have hre : rkhsGramMatrix H (Sum.elim x₁ x₂) =
        (rkhsGramMatrix H (Fin.append x₁ x₂)).submatrix finSumFinEquiv finSumFinEquiv := by
      rw [rkhsGramMatrix_append_eq_reindex, Matrix.reindex_apply]
      ext p q
      simp
    rw [hre]
    exact hA_append.submatrix finSumFinEquiv.injective
  rcases exists_block_cholesky_update hA'_pos hL₁₁_tri hL₁₁_unit hA₁₁ with
    ⟨L₂₂, hL₂₂_tri, hL₂₂_pos, hL₂₂_unit, _, hfac, hL'_unit, hL'_inv, hL_fin_tri⟩
  set L' : Matrix (Fin N ⊕ Fin m) (Fin N ⊕ Fin m) ℝ := Matrix.fromBlocks L₁₁ 0 L₂₁ L₂₂
  set L_fin : Matrix (Fin (N + m)) (Fin (N + m)) ℝ := L'.reindex finSumFinEquiv finSumFinEquiv
  set L_fin_inv : Matrix (Fin (N + m)) (Fin (N + m)) ℝ :=
    L'⁻¹.reindex finSumFinEquiv finSumFinEquiv
  have hmul_fin : L_fin_inv * L_fin = 1 := by
    simp only [L_fin_inv, L_fin, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, inv_mul_of_isUnit hL'_unit, Matrix.submatrix_one_equiv]
  have hrmul_fin : L_fin * L_fin_inv = 1 := mul_eq_one_comm.mp hmul_fin
  have hL_fin_unit : IsUnit L_fin := ⟨⟨L_fin, L_fin_inv, hrmul_fin, hmul_fin⟩, rfl⟩
  have hL_fin_inv_eq : L_fin⁻¹ = L_fin_inv := Matrix.inv_eq_left_inv hmul_fin
  have hA_fin_fac : rkhsGramMatrix H (Fin.append x₁ x₂) = L_fin * L_finᵀ := by
    rw [rkhsGramMatrix_append_eq_reindex, hblock, hfac]
    simp only [L_fin, Matrix.reindex_apply]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  refine ⟨L₂₂, L_fin, hL₂₂_tri, hL₂₂_pos, hL₂₂_unit, hL_fin_tri, hL_fin_unit, hA_fin_fac, ?_⟩
  dsimp only
  set v_fin := newtonBasisVec H (Fin.append x₁ x₂) (L_fin⁻¹)ᵀ
  set c_new := L₂₂⁻¹ *ᵥ (y₂ - L₂₁ *ᵥ (L₁₁⁻¹ *ᵥ y₁))
  have hL_fin_inv_t : (L_fin⁻¹)ᵀ = (L'⁻¹)ᵀ.reindex finSumFinEquiv finSumFinEquiv := by
    rw [hL_fin_inv_eq]
    simp only [L_fin_inv, Matrix.reindex_apply, Matrix.transpose_submatrix]
  have hv_fin_eq (p : Fin N ⊕ Fin m) :
      v_fin (finSumFinEquiv p) = newtonBasisVec H (Sum.elim x₁ x₂) (L'⁻¹)ᵀ p := by
    simp only [v_fin, hL_fin_inv_t]
    exact newtonBasisVec_reindex_eq H x₁ x₂ (L'⁻¹)ᵀ p
  have horth : Orthonormal ℝ v_fin :=
    orthonormal_newtonBasisVec_of_cholesky H (Fin.append x₁ x₂) hA_fin_fac
      (inv_mul_of_isUnit hL_fin_unit)
  have hpres (i : Fin N) : v_fin (Fin.castAdd m i) = newtonBasisVec H x₁ (L₁₁⁻¹)ᵀ i := by
    have h1 := hv_fin_eq (Sum.inl i)
    simp only [finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl] at h1
    rw [h1, hL'_inv]
    exact newtonBasisVec_blockCholesky_inl H x₁ x₂ L₁₁⁻¹ (-(L₂₂⁻¹ * L₂₁ * L₁₁⁻¹)) L₂₂⁻¹ i
  have hmulVec_eq (p : Fin N ⊕ Fin m) :
      (L_fin⁻¹ *ᵥ Fin.append y₁ y₂) (finSumFinEquiv p) =
        (L'⁻¹ *ᵥ Sum.elim y₁ y₂) p := by
    rw [hL_fin_inv_eq]
    simp only [L_fin_inv, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, finAppend_eq_sumElim_comp, Function.comp_apply,
      Equiv.symm_apply_apply]
  have hcoeff_inl (i : Fin N) :
      (L'⁻¹ *ᵥ Sum.elim y₁ y₂) (Sum.inl i) = (L₁₁⁻¹ *ᵥ y₁) i := by
    rw [hL'_inv, Matrix.fromBlocks_mulVec]
    simp
  have hcoeff_inr (j : Fin m) :
      (L'⁻¹ *ᵥ Sum.elim y₁ y₂) (Sum.inr j) = c_new j := by
    rw [hL'_inv, Matrix.fromBlocks_mulVec]
    have hyl : (Sum.elim y₁ y₂) ∘ Sum.inl = y₁ := rfl
    have hyr : (Sum.elim y₁ y₂) ∘ Sum.inr = y₂ := rfl
    rw [hyl, hyr]
    simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, c_new,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, L₂₁, Matrix.mul_assoc]
    simp only [Pi.sub_apply]
    ring
  have hupdate :
      rkhsOptimalRecovery H (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
        rkhsOptimalRecovery H x₁ y₁ + ∑ j : Fin m, c_new j • v_fin (Fin.natAdd N j) := by
    rw [rkhsOptimalRecovery_eq_sum_newtonBasisVec H (Fin.append x₁ x₂) (Fin.append y₁ y₂)
      hA_fin_fac (inv_mul_of_isUnit hL_fin_unit)]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · rw [rkhsOptimalRecovery_eq_sum_newtonBasisVec H x₁ y₁ hA₁₁ (inv_mul_of_isUnit hL₁₁_unit)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmulVec_eq (Sum.inl i), hcoeff_inl i]
      have hcast : finSumFinEquiv (Sum.inl i) = Fin.castAdd m i := rfl
      rw [hcast, ← hpres i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmulVec_eq (Sum.inr j), hcoeff_inr j]
      rfl
  have hA_sample : (sampleGramMatrix (rkhsScalarKernel H) (Fin.append x₁ x₂)).PosDef := by
    rwa [← rkhsGramMatrix_eq_sampleGramMatrix]
  have hinterp₁ (i : Fin N) :
      rkhsOptimalRecovery H (Fin.append x₁ x₂) (Fin.append y₁ y₂) (x₁ i) = y₁ i := by
    have h := rkhsOptimalRecovery_eval H hA_sample (Fin.append y₁ y₂) (Fin.castAdd m i)
    simpa [Fin.append_left] using h
  have hinterp₂ (j : Fin m) :
      rkhsOptimalRecovery H (Fin.append x₁ x₂) (Fin.append y₁ y₂) (x₂ j) = y₂ j := by
    have h := rkhsOptimalRecovery_eval H hA_sample (Fin.append y₁ y₂) (Fin.natAdd N j)
    simpa [Fin.append_right] using h
  exact ⟨horth, hpres, hupdate, hinterp₁, hinterp₂⟩

end BlockCholeskyAndIncrementalUpdate

/-! ## Section 4: Sequence-Level Newton Expansion -/

section SequenceNewtonExpansion

variable {X : Type*} {H : Type*}

/-- Truncated Newton-basis expansion $f_N = \sum_{i=0}^{N-1} b_i v_i \in \mathcal{H}$ for a
sequence of basis vectors $v : \mathbb{N} \to \mathcal{H}$ and coefficients $b : \mathbb{N} \to
\mathbb{R}$. -/
def newtonExpansion [AddCommMonoid H] [Module ℝ H] (v : ℕ → H) (b : ℕ → ℝ) (N : ℕ) : H :=
  ∑ i ∈ Finset.range N, b i • v i

/-- Unfolding equation for `newtonExpansion`. -/
lemma newtonExpansion_def [AddCommMonoid H] [Module ℝ H] (v : ℕ → H) (b : ℕ → ℝ) (N : ℕ) :
    newtonExpansion v b N = ∑ i ∈ Finset.range N, b i • v i := by rfl

/-- Appending $m$ new Newton-basis terms adds $\sum_{i=N}^{N+m-1} b_i v_i$ without altering the
preceding terms. -/
theorem newtonExpansion_append [AddCommMonoid H] [Module ℝ H] (v : ℕ → H) (b : ℕ → ℝ) (N m : ℕ) :
    newtonExpansion v b (N + m) =
      newtonExpansion v b N + ∑ i ∈ Finset.Ico N (N + m), b i • v i := by
  rw [newtonExpansion_def, newtonExpansion_def,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ b i • v i) (Nat.le_add_right N m)]

/-- Pointwise evaluation of `newtonExpansion`:
$f_N(z) = \sum_{i=0}^{N-1} b_i v_i(z)$. -/
@[simp, grind =]
theorem newtonExpansion_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (v : ℕ → H) (b : ℕ → ℝ) (N : ℕ) (z : X) :
    newtonExpansion v b N z = ∑ i ∈ Finset.range N, b i * v i z := by
  rw [newtonExpansion_def, ← inner_rkhsKernelSection_right H _ z, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_rkhsKernelSection_right]

/-- Pointwise incremental form of `newtonExpansion_append`:
$f_{N+m}(z) = f_N(z) + \sum_{i=N}^{N+m-1} b_i v_i(z)$. -/
theorem newtonExpansion_append_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (v : ℕ → H) (b : ℕ → ℝ) (N m : ℕ) (z : X) :
    newtonExpansion v b (N + m) z =
      newtonExpansion v b N z + ∑ i ∈ Finset.Ico N (N + m), b i * v i z := by
  rw [newtonExpansion_apply, newtonExpansion_apply,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ b i * v i z) (Nat.le_add_right N m)]

end SequenceNewtonExpansion

/-! ## Section 5: Concrete RKHS Non-Vacuity Witness -/

section ConcreteWitness

/-- Concrete joint non-vacuity witness on the canonical Moore--Aronszajn RKHS
`hK.posSemidef.KolmogorovSpace` for the non-diagonal positive-definite kernel
$K = \begin{pmatrix} 4 & 2 \\ 2 & 5 \end{pmatrix}$ on $\mathrm{Fin}\,2$, demonstrating the
$N = 1, m = 1$ block Cholesky update, orthonormal Newton basis, and exact incremental
interpolation. -/
theorem exists_rkhs_blockCholesky_incremental_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![2, 5]]
    ∃ hK : K.PosDef,
      let : RKHS ℝ hK.posSemidef.KolmogorovSpace (Fin 2) ℝ := hK.posSemidef.rkhs
      let H := hK.posSemidef.KolmogorovSpace
      let x₁ : Fin 1 → Fin 2 := ![0]
      let x₂ : Fin 1 → Fin 2 := ![1]
      let y₁ : Fin 1 → ℝ := ![2]
      let y₂ : Fin 1 → ℝ := ![5]
      ∃ (L₁₁ : Matrix (Fin 1) (Fin 1) ℝ) (L₂₂ : Matrix (Fin 1) (Fin 1) ℝ)
        (L_fin : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ),
        L₁₁.IsLowerTriangular ∧
        IsUnit L₁₁ ∧
        rkhsGramMatrix H x₁ = L₁₁ * L₁₁ᵀ ∧
        L₂₂.IsLowerTriangular ∧
        IsUnit L₂₂ ∧
        L_fin.IsLowerTriangular ∧
        IsUnit L_fin ∧
        rkhsGramMatrix H (Fin.append x₁ x₂) = L_fin * L_finᵀ ∧
        (let v_fin := newtonBasisVec H (Fin.append x₁ x₂) (L_fin⁻¹)ᵀ
         let f_old := rkhsOptimalRecovery H x₁ y₁
         let f_new := rkhsOptimalRecovery H (Fin.append x₁ x₂) (Fin.append y₁ y₂)
         let A₁₂ : Matrix (Fin 1) (Fin 1) ℝ :=
           Matrix.of fun i j ↦ rkhsScalarKernel H (x₁ i) (x₂ j)
         let L₂₁ : Matrix (Fin 1) (Fin 1) ℝ := A₁₂ᵀ * (L₁₁⁻¹)ᵀ
         let c_new := L₂₂⁻¹ *ᵥ (y₂ - L₂₁ *ᵥ (L₁₁⁻¹ *ᵥ y₁))
         Orthonormal ℝ v_fin ∧
         v_fin (Fin.castAdd 1 0) = newtonBasisVec H x₁ (L₁₁⁻¹)ᵀ 0 ∧
         f_new = f_old + c_new 0 • v_fin (Fin.natAdd 1 0) ∧
         f_new 0 = 2 ∧
         f_new 1 = 5) := by
  intro K
  have hK_pos : K.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [K]
    · have hquad : star z ⬝ᵥ (K *ᵥ z) = (2 * z 0 + z 1) ^ 2 + (2 * z 1) ^ 2 := by
        simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hquad]
      have hcoord : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (by ext i; fin_cases i <;> [exact h.1; exact h.2])
      rcases hcoord with h0 | h1
      · by_cases hz1 : z 1 = 0
        · rw [hz1]; nlinarith [mul_self_pos.mpr h0]
        · nlinarith [sq_nonneg (2 * z 0 + z 1), mul_self_pos.mpr hz1]
      · nlinarith [sq_nonneg (2 * z 0 + z 1), mul_self_pos.mpr h1]
  refine ⟨hK_pos, ?_⟩
  let _ : RKHS ℝ hK_pos.posSemidef.KolmogorovSpace (Fin 2) ℝ := hK_pos.posSemidef.rkhs
  set H := hK_pos.posSemidef.KolmogorovSpace
  set x₁ : Fin 1 → Fin 2 := ![0]
  set x₂ : Fin 1 → Fin 2 := ![1]
  set y₁ : Fin 1 → ℝ := ![2]
  set y₂ : Fin 1 → ℝ := ![5]
  have hker : rkhsScalarKernel H = K := rkhsScalarKernel_kolmogorovSpace hK_pos.posSemidef
  have hgram_append : rkhsGramMatrix H (Fin.append x₁ x₂) = K := by
    ext i j
    rw [rkhsGramMatrix_apply, hker]
    fin_cases i <;> fin_cases j <;> rfl
  have hA_append : (rkhsGramMatrix H (Fin.append x₁ x₂)).PosDef := by
    rw [hgram_append]; exact hK_pos
  let L₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hL₁₁_tri : L₁₁.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hL₁₁_unit : IsUnit L₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [L₁₁]
  have hA₁₁ : rkhsGramMatrix H x₁ = L₁₁ * L₁₁ᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [rkhsGramMatrix_apply, hker, K, L₁₁, x₁, Matrix.mul_apply]
    norm_num
  rcases rkhsOptimalRecovery_append_eq_add_newton H x₁ x₂ y₁ y₂ hA_append hL₁₁_tri hL₁₁_unit
      hA₁₁ with
    ⟨L₂₂, L_fin, hL₂₂_tri, _, hL₂₂_unit, hL_fin_tri, hL_fin_unit, hA_fin_fac,
      horth, hpres, hupdate, hinterp₁, hinterp₂⟩
  refine ⟨L₁₁, L₂₂, L_fin, hL₁₁_tri, hL₁₁_unit, hA₁₁, hL₂₂_tri, hL₂₂_unit, hL_fin_tri,
    hL_fin_unit, hA_fin_fac, ?_⟩
  dsimp only
  refine ⟨horth, hpres 0, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_one] using hupdate
  · simpa [x₁, y₁] using hinterp₁ 0
  · simpa [x₂, y₂] using hinterp₂ 0

end ConcreteWitness

end

end Papers.arxiv_2111_13037
