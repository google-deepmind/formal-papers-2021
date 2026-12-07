module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Spyridon Pougkakiotis, John
   W. Pearson, "General-purpose preconditioning for regularized interior point methods",
   arXiv:2107.06822v1, https://arxiv.org/abs/2107.06822. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Regularized Saddle-Point Systems and General-Purpose Hessian Approximations

This module formalizes Section 1 and the opening setup of Section 2 of Jacek Gondzio, Spyridon
Pougkakiotis, and John W. Pearson, *"General-purpose preconditioning for regularized interior point
methods"* (`arXiv:2107.06822v2`), under standard Lean axioms.

## Main declarations

- Index-splitting and diagonal-choice infrastructure: `finSplitEquiv`, `blockDiagChoice`,
  `isSymm_blockDiagChoice`, `posSemidef_blockDiagChoice`,
  `trace_add_smul_inv_mul_of_blockDiagChoice`, `permMatrix_transpose_mul_self`,
  `permMatrix_mul_transpose_self`, `permMatrix_mul_mul_transpose`,
  `permMatrix_transpose_mul_mul`.
- Regularized saddle-point system and Schur complement: `regHessian`, `invRegHessian`,
  `regNormalMatrix`, `saddleMatrix`, `posDef_regHessian`, `posDef_invRegHessian`,
  `posDef_regNormalMatrix`, `isUnit_saddleMatrix`, `saddleMatrix_mulVec_eq_iff`,
  `existsUnique_saddleMatrix_mulVec`.
- Block-separable Hessian approximation and approximate normal equations: `hessianBlock1`,
  `hessianBlock2`, `hessianOffDiag`, `approxHessianBlock1`, `approxHessianBlock2`,
  `approxHessian`, `approxRegHessian`, `approxInvHessian`, `approxNormalMatrix`,
  `posSemidef_approxHessian`, `posDef_approxRegHessian`, `posDef_approxInvHessian`,
  `posDef_approxNormalMatrix`, `approxInvHessian_eq_perm_fromBlocks`,
  `approxHessian_eq_self_of_diagonal`, `approxNormalMatrix_eq_regNormalMatrix_of_diagonal`,
  `trace_approxRegHessian_inv_mul_regHessian`.

## Source correspondence

- `` (Section 1, Eq. 1.1): `regHessian`, `invRegHessian`,
  `regNormalMatrix`, `saddleMatrix`, `saddleMatrix_mulVec_eq_iff`,
  `existsUnique_saddleMatrix_mulVec`.
- ``, `` (Eq. 2.1),
  `` (Eq. 2.2): `approxHessian`,
  `approxRegHessian`, `approxInvHessian`, `approxNormalMatrix`,
  `approxInvHessian_eq_perm_fromBlocks`, `approxNormalMatrix_eq_regNormalMatrix_of_diagonal`,
  `trace_approxRegHessian_inv_mul_regHessian`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_06822

/-! ### 1. Index-Splitting Equivalence, Diagonal Choice, and Permutation Helpers -/

/-- Canonical index splitting `Fin k ⊕ Fin (n - k) ≃ Fin n` for `k ≤ n`, identifying the first `k`
indices with `Sum.inl` and the remaining `n - k` indices with `Sum.inr`. -/
def finSplitEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

/-- Definitional unfolding of `finSplitEquiv`. -/
theorem finSplitEquiv_def {n k : ℕ} (hk : k ≤ n) :
    finSplitEquiv hk = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)) := by
  rfl

@[simp]
private lemma val_finSplitEquiv_inl {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (finSplitEquiv hk (Sum.inl i)).val = i.val := by
  simp [finSplitEquiv_def]

@[simp]
private lemma val_finSplitEquiv_inr {n k : ℕ} (hk : k ≤ n) (j : Fin (n - k)) :
    (finSplitEquiv hk (Sum.inr j)).val = k + j.val := by
  simp [finSplitEquiv_def]

/-- Conditional diagonal extraction operator: returns `Matrix.diagonal M.diag` when
`useDiag = true` and returns `M` unchanged when `useDiag = false`. -/
def blockDiagChoice {ι : Type*} [DecidableEq ι] (useDiag : Bool) (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  if useDiag then Matrix.diagonal M.diag else M

/-- Definitional unfolding of `blockDiagChoice`. -/
theorem blockDiagChoice_def {ι : Type*} [DecidableEq ι] (useDiag : Bool) (M : Matrix ι ι ℝ) :
    blockDiagChoice useDiag M = if useDiag then Matrix.diagonal M.diag else M := by
  rfl

/-- `blockDiagChoice false` acts as the identity on matrices. -/
@[simp]
theorem blockDiagChoice_false {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℝ) :
    blockDiagChoice false M = M := by
  rfl

/-- `blockDiagChoice true` extracts the diagonal matrix `Matrix.diagonal M.diag`. -/
@[simp]
theorem blockDiagChoice_true {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℝ) :
    blockDiagChoice true M = Matrix.diagonal M.diag := by
  rfl

/-- On a diagonal matrix `Matrix.diagonal d`, `blockDiagChoice` returns `Matrix.diagonal d` for
both boolean choices. -/
@[simp]
theorem blockDiagChoice_diagonal {ι : Type*} [DecidableEq ι] (useDiag : Bool) (d : ι → ℝ) :
    blockDiagChoice useDiag (Matrix.diagonal d) = Matrix.diagonal d := by
  cases useDiag <;> simp [blockDiagChoice_def]

/-- `blockDiagChoice` preserves matrix symmetry. -/
theorem isSymm_blockDiagChoice {ι : Type*} [DecidableEq ι] (useDiag : Bool) {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) : (blockDiagChoice useDiag M).IsSymm := by
  cases useDiag
  · exact hM
  · exact isSymm_diagonal M.diag

private lemma diag_nonneg_of_posSemidef {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i : ι) : 0 ≤ M i i := by
  classical
  have _ := Fintype.ofFinite ι
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [mulVec, dotProduct, Pi.single_apply] using h

/-- `blockDiagChoice` preserves positive semidefiniteness. -/
theorem posSemidef_blockDiagChoice {ι : Type*} [Finite ι] [DecidableEq ι] (useDiag : Bool)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : (blockDiagChoice useDiag M).PosSemidef := by
  cases useDiag
  · exact hM
  · refine PosSemidef.diagonal fun i ↦ ?_
    exact diag_nonneg_of_posSemidef hM i

/-- Adding `ρ • 1` (`0 < ρ`) to `blockDiagChoice useDiag M` of a positive semidefinite matrix `M`
yields a positive definite matrix. -/
theorem posDef_blockDiagChoice_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    (useDiag : Bool) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    (blockDiagChoice useDiag M + ρ • 1).PosDef := by
  rw [add_comm]
  exact (PosDef.one.smul hρ).add_posSemidef (posSemidef_blockDiagChoice useDiag hM)

/-- For any positive semidefinite matrix `M : Matrix ι ι ℝ`, `0 < ρ`, and `useDiag : Bool`, the
trace of `(blockDiagChoice useDiag M + ρ • 1)⁻¹ * (M + ρ • 1)` equals `Fintype.card ι`. -/
theorem trace_add_smul_inv_mul_of_blockDiagChoice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (useDiag : Bool) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) :
    ((blockDiagChoice useDiag M + ρ • 1)⁻¹ * (M + ρ • 1)).trace = Fintype.card ι := by
  cases useDiag
  · have hpd : (M + ρ • 1).PosDef := by
      simpa using posDef_blockDiagChoice_add_smul_one false hM hρ
    have hdet : IsUnit (M + ρ • 1).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
    rw [blockDiagChoice_false, nonsing_inv_mul _ hdet, trace_one]
  · rw [blockDiagChoice_true]
    have hdiag_pos : ∀ i : ι, 0 < M i i + ρ := fun i ↦
      add_pos_of_nonneg_of_pos (diag_nonneg_of_posSemidef hM i) hρ
    have hsum_eq : Matrix.diagonal M.diag + ρ • (1 : Matrix ι ι ℝ) =
        Matrix.diagonal (fun i ↦ M i i + ρ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    have hinv_eq : (Matrix.diagonal (fun i ↦ M i i + ρ))⁻¹ =
        Matrix.diagonal (fun i ↦ (M i i + ρ)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [inv_mul_cancel₀ (hdiag_pos i).ne']
      · simp [hij]
    rw [hsum_eq, hinv_eq, Matrix.trace]
    have hterm : ∀ i : ι,
        ((Matrix.diagonal (fun k ↦ (M k k + ρ)⁻¹) * (M + ρ • 1)).diag i) = 1 := by
      intro i
      simp [Matrix.diag, Matrix.diagonal_mul, inv_mul_cancel₀ (hdiag_pos i).ne']
    simp_rw [hterm]
    simp

/-- Orthogonality of a permutation matrix: `Pᵀ * P = 1`. -/
theorem permMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1 := by
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- Orthogonality of a permutation matrix: `P * Pᵀ = 1`. -/
theorem permMatrix_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : σ.permMatrix ℝ * (σ.permMatrix ℝ)ᵀ = 1 := by
  rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Every permutation matrix over `ℝ` is a unit. -/
theorem isUnit_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsUnit (σ.permMatrix ℝ) :=
  ⟨⟨σ.permMatrix ℝ, (σ.permMatrix ℝ)ᵀ, permMatrix_mul_transpose_self σ,
    permMatrix_transpose_mul_self σ⟩, rfl⟩

/-- Similarity by `σ.permMatrix ℝ` permutes rows and columns by `σ`. -/
theorem permMatrix_mul_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι ι ℝ) :
    σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ = M.submatrix σ σ := by
  ext i j
  rw [← PEquiv.toMatrix_symm]
  simp [PEquiv.toMatrix_mul_apply, PEquiv.mul_toMatrix_apply]

/-- Similarity by `(σ.permMatrix ℝ)ᵀ` permutes rows and columns by `σ.symm`. -/
theorem permMatrix_transpose_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι ι ℝ) :
    (σ.permMatrix ℝ)ᵀ * M * σ.permMatrix ℝ = M.submatrix σ.symm σ.symm := by
  have h := permMatrix_mul_mul_transpose σ⁻¹ M
  rwa [← transpose_permMatrix, transpose_transpose] at h

/-- Congruence `A * G * Aᵀ` preserves positive semidefiniteness. -/
theorem posSemidef_mul_posSemidef_mul_transpose {ι κ : Type*} [Fintype ι] [Finite κ]
    {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (A : Matrix κ ι ℝ) :
    (A * G * Aᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hG.conjTranspose_mul_mul_same Aᵀ

private lemma trace_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁₁ : Matrix ι₁ ι₁ ℝ) (M₁₂ : Matrix ι₁ ι₂ ℝ)
    (M₂₁ : Matrix ι₂ ι₁ ℝ) (M₂₂ : Matrix ι₂ ι₂ ℝ) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace = M₁₁.trace + M₂₂.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-! ### 2. Regularized Saddle-Point System and Schur Complement -/

/-- Regularized primal Hessian block $F = Q + \rho I_n$. -/
def regHessian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + ρ • 1

/-- Definitional unfolding of `regHessian`. -/
theorem regHessian_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    regHessian Q ρ = Q + ρ • 1 := by
  rfl

/-- Inverse regularized Hessian $G = (Q + \rho I_n)^{-1}$. -/
noncomputable def invRegHessian {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (regHessian Q ρ)⁻¹

/-- Definitional unfolding of `invRegHessian`. -/
theorem invRegHessian_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    invRegHessian Q ρ = (regHessian Q ρ)⁻¹ := by
  rfl

/-- Regularized normal equations (Schur complement) matrix $M = A (Q + \rho I_n)^{-1} A^\top +
\delta I_m$. -/
noncomputable def regNormalMatrix {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * invRegHessian Q ρ * Aᵀ + δ • 1

/-- Definitional unfolding of `regNormalMatrix`. -/
theorem regNormalMatrix_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ) :
    regNormalMatrix Q A ρ δ = A * invRegHessian Q ρ * Aᵀ + δ • 1 := by
  rfl

/-- Regularized augmented (saddle-point) matrix
$K = \begin{bmatrix} -(Q + \rho I_n) & A^\top \\ A & \delta I_m \end{bmatrix}$. -/
def saddleMatrix {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ δ : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-regHessian Q ρ) Aᵀ A (δ • 1)

/-- Definitional unfolding of `saddleMatrix`. -/
theorem saddleMatrix_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ δ : ℝ) :
    saddleMatrix Q A ρ δ = Matrix.fromBlocks (-regHessian Q ρ) Aᵀ A (δ • 1) := by
  rfl

/-- Symmetry of `regHessian Q ρ` when `Q` is symmetric. -/
theorem isSymm_regHessian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (regHessian Q ρ).IsSymm :=
  hQ.add (isSymm_one.smul ρ)

/-- Positive definiteness of `regHessian Q ρ` for positive semidefinite `Q` and `0 < ρ`. -/
theorem posDef_regHessian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {ρ : ℝ}
    (hρ : 0 < ρ) : (regHessian Q ρ).PosDef := by
  rw [regHessian_def, add_comm]
  exact (PosDef.one.smul hρ).add_posSemidef hQ

/-- Invertibility of `regHessian Q ρ` for positive semidefinite `Q` and `0 < ρ`. -/
theorem isUnit_regHessian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {ρ : ℝ}
    (hρ : 0 < ρ) : IsUnit (regHessian Q ρ) :=
  (posDef_regHessian hQ hρ).isUnit

/-- Symmetry of `invRegHessian Q ρ` when `Q` is symmetric. -/
theorem isSymm_invRegHessian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ρ : ℝ) :
    (invRegHessian Q ρ).IsSymm := by
  rw [invRegHessian_def, IsSymm, transpose_nonsing_inv, (isSymm_regHessian hQ ρ).eq]

/-- Positive definiteness of `invRegHessian Q ρ` for positive semidefinite `Q` and `0 < ρ`. -/
theorem posDef_invRegHessian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) {ρ : ℝ}
    (hρ : 0 < ρ) : (invRegHessian Q ρ).PosDef :=
  (posDef_regHessian hQ hρ).inv

/-- Symmetry of `regNormalMatrix Q A ρ δ` when `Q` is symmetric. -/
theorem isSymm_regNormalMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ) : (regNormalMatrix Q A ρ δ).IsSymm := by
  refine IsSymm.add ?_ (isSymm_one.smul δ)
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (isSymm_invRegHessian hQ ρ).eq,
    Matrix.mul_assoc]

/-- Positive definiteness of `regNormalMatrix Q A ρ δ` for positive semidefinite `Q` and
`0 < ρ`, `0 < δ`. -/
theorem posDef_regNormalMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (regNormalMatrix Q A ρ δ).PosDef := by
  rw [regNormalMatrix_def, add_comm]
  exact (PosDef.one.smul hδ).add_posSemidef
    (posSemidef_mul_posSemidef_mul_transpose (posDef_invRegHessian hQ hρ).posSemidef A)

/-- Symmetry of the regularized saddle-point matrix `saddleMatrix Q A ρ δ` when `Q` is
symmetric. -/
theorem isSymm_saddleMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ δ : ℝ) : (saddleMatrix Q A ρ δ).IsSymm := by
  simp [IsSymm, saddleMatrix_def, fromBlocks_transpose, (isSymm_regHessian hQ ρ).eq,
    (isSymm_one.smul δ).eq]

/-- General Schur-complement reduction for a 2×2 saddle-point system with invertible `(1,1)` block
`F`. -/
theorem general_saddle_mulVec_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {F : Matrix ι ι ℝ} (hF : IsUnit F) (A : Matrix κ ι ℝ)
    (δ : ℝ) (dx ξ₁ : ι → ℝ) (dy ξ₂ : κ → ℝ) :
    Matrix.fromBlocks (-F) Aᵀ A (δ • 1) *ᵥ Sum.elim dx dy = Sum.elim ξ₁ ξ₂ ↔
      (A * F⁻¹ * Aᵀ + δ • 1) *ᵥ dy = ξ₂ + A *ᵥ (F⁻¹ *ᵥ ξ₁) ∧
        dx = F⁻¹ *ᵥ (Aᵀ *ᵥ dy - ξ₁) := by
  have hFdet : IsUnit F.det := (isUnit_iff_isUnit_det F).mp hF
  have h1 : Matrix.fromBlocks (-F) Aᵀ A (δ • 1) *ᵥ Sum.elim dx dy = Sum.elim ξ₁ ξ₂ ↔
      (-F) *ᵥ dx + Aᵀ *ᵥ dy = ξ₁ ∧ A *ᵥ dx + (δ • (1 : Matrix κ κ ℝ)) *ᵥ dy = ξ₂ := by
    rw [fromBlocks_mulVec]
    exact ⟨fun h ↦ ⟨by simpa using congrArg (· ∘ Sum.inl) h,
        by simpa using congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨hl, hr⟩ ↦ by ext (i | j) <;> [exact congrFun hl i; exact congrFun hr j]⟩
  rw [h1]
  constructor
  · rintro ⟨hl, hr⟩
    have hFdx : F *ᵥ dx = Aᵀ *ᵥ dy - ξ₁ := by
      rw [neg_mulVec] at hl
      ext i
      have hi := congrFun hl i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
      linarith
    have hdx : dx = F⁻¹ *ᵥ (Aᵀ *ᵥ dy - ξ₁) := by
      rw [← hFdx, mulVec_mulVec, nonsing_inv_mul F hFdet, one_mulVec]
    refine ⟨?_, hdx⟩
    rw [hdx, mulVec_sub, mulVec_sub] at hr
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    ext j
    have hj := congrFun hr j
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
    linarith
  · rintro ⟨hdy, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [neg_mulVec, mulVec_mulVec, mul_nonsing_inv F hFdet, one_mulVec]
      ext i
      simp
    · rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at hdy
      rw [mulVec_sub, mulVec_sub]
      ext j
      have hj := congrFun hdy j
      simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith

/-- Block Schur-complement reduction of the regularized saddle-point linear system
$K (\Delta x, \Delta y) = (\xi_1, \xi_2)$ to the normal equations
$M \Delta y = \xi_2 + A G \xi_1$ and $\Delta x = G (A^\top \Delta y - \xi_1)$. -/
theorem saddleMatrix_mulVec_eq_iff {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ)
    (dx ξ₁ : Fin n → ℝ) (dy ξ₂ : Fin m → ℝ) :
    saddleMatrix Q A ρ δ *ᵥ Sum.elim dx dy = Sum.elim ξ₁ ξ₂ ↔
      regNormalMatrix Q A ρ δ *ᵥ dy = ξ₂ + A *ᵥ (invRegHessian Q ρ *ᵥ ξ₁) ∧
        dx = invRegHessian Q ρ *ᵥ (Aᵀ *ᵥ dy - ξ₁) :=
  general_saddle_mulVec_eq_iff (isUnit_regHessian hQ hρ) A δ dx ξ₁ dy ξ₂

/-- Nonsingularity (`IsUnit`) of `saddleMatrix Q A ρ δ` for positive semidefinite `Q` and
`0 < ρ`, `0 < δ`. -/
theorem isUnit_saddleMatrix {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    IsUnit (saddleMatrix Q A ρ δ) := by
  refine mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
  have hsub : saddleMatrix Q A ρ δ *ᵥ Sum.elim ((u - v) ∘ Sum.inl) ((u - v) ∘ Sum.inr) =
      Sum.elim (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
    have heq : Sum.elim ((u - v) ∘ Sum.inl) ((u - v) ∘ Sum.inr) = u - v := by
      ext (i | j) <;> rfl
    have hz : (0 : Fin n ⊕ Fin m → ℝ) = Sum.elim (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
      ext (i | j) <;> rfl
    rw [heq, mulVec_sub, huv, sub_self, hz]
  obtain ⟨hdy, hdx⟩ :=
    (saddleMatrix_mulVec_eq_iff hQ A hρ δ _ (0 : Fin n → ℝ) _ (0 : Fin m → ℝ)).mp hsub
  simp only [mulVec_zero, add_zero] at hdy
  have hM : IsUnit (regNormalMatrix Q A ρ δ) := (posDef_regNormalMatrix hQ A hρ hδ).isUnit
  have hdy0 : (u - v) ∘ Sum.inr = 0 :=
    (mulVec_injective_iff_isUnit.mpr hM) (by simpa using hdy)
  rw [hdy0, mulVec_zero, sub_zero, mulVec_zero] at hdx
  refine sub_eq_zero.mp ?_
  ext (i | j)
  · exact congrFun hdx i
  · exact congrFun hdy0 j

/-- Unique solvability of the regularized saddle-point system `saddleMatrix Q A ρ δ *ᵥ u = ξ` for
every right-hand side `ξ`. -/
theorem existsUnique_saddleMatrix_mulVec {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (ξ : Fin n ⊕ Fin m → ℝ) :
    ∃! u : Fin n ⊕ Fin m → ℝ, saddleMatrix Q A ρ δ *ᵥ u = ξ := by
  obtain ⟨K, hK⟩ := isUnit_saddleMatrix hQ A hρ hδ
  refine ⟨(↑K⁻¹ : Matrix _ _ ℝ) *ᵥ ξ, ?_, fun u hu ↦ ?_⟩
  · dsimp only
    rw [← hK, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hu, ← hK, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-! ### 3. Block-Separable Hessian Approximation and Approximate Normal Equations -/

/-- Leading `kc × kc` block $Q_1$ of $\mathscr{P}_c^\top Q \mathscr{P}_c$. -/
def hessianBlock1 {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) : Matrix (Fin kc) (Fin kc) ℝ :=
  ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
    (finSplitEquiv hkc ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inl)

/-- Definitional unfolding of `hessianBlock1`. -/
theorem hessianBlock1_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) :
    hessianBlock1 Q Pc hkc = ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
      (finSplitEquiv hkc ∘ Sum.inl) (finSplitEquiv hkc ∘ Sum.inl) := by
  rfl

/-- Trailing `(n - kc) × (n - kc)` block $Q_2$ of $\mathscr{P}_c^\top Q \mathscr{P}_c$. -/
def hessianBlock2 {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) : Matrix (Fin (n - kc)) (Fin (n - kc)) ℝ :=
  ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
    (finSplitEquiv hkc ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inr)

/-- Definitional unfolding of `hessianBlock2`. -/
theorem hessianBlock2_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) :
    hessianBlock2 Q Pc hkc = ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
      (finSplitEquiv hkc ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inr) := by
  rfl

/-- Lower-left `(n - kc) × kc` off-diagonal block $Q_3$ of $\mathscr{P}_c^\top Q \mathscr{P}_c$. -/
def hessianOffDiag {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) : Matrix (Fin (n - kc)) (Fin kc) ℝ :=
  ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
    (finSplitEquiv hkc ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inl)

/-- Definitional unfolding of `hessianOffDiag`. -/
theorem hessianOffDiag_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) :
    hessianOffDiag Q Pc hkc = ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
      (finSplitEquiv hkc ∘ Sum.inr) (finSplitEquiv hkc ∘ Sum.inl) := by
  rfl

/-- Block decomposition of $\mathscr{P}_c^\top Q \mathscr{P}_c$ along `finSplitEquiv hkc` for
symmetric `Q`. -/
theorem perm_hessian_submatrix_eq_fromBlocks {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
        (finSplitEquiv hkc) (finSplitEquiv hkc) =
      Matrix.fromBlocks (hessianBlock1 Q Pc hkc) (hessianOffDiag Q Pc hkc)ᵀ
        (hessianOffDiag Q Pc hkc) (hessianBlock2 Q Pc hkc) := by
  have hsymm : ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).IsSymm :=
    hQ.transpose_mul_mul (Pc.permMatrix ℝ)
  ext (i | i) (j | j)
  · rfl
  · exact (hsymm.apply (finSplitEquiv hkc (Sum.inl i)) (finSplitEquiv hkc (Sum.inr j))).symm
  · rfl
  · rfl

/-- Approximated leading block $\widehat{Q}_1$ (`Q₁` or `Diag(Q₁)` according to `diag1`). -/
def approxHessianBlock1 {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 : Bool) : Matrix (Fin kc) (Fin kc) ℝ :=
  blockDiagChoice diag1 (hessianBlock1 Q Pc hkc)

/-- Definitional unfolding of `approxHessianBlock1`. -/
theorem approxHessianBlock1_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 : Bool) :
    approxHessianBlock1 Q Pc hkc diag1 = blockDiagChoice diag1 (hessianBlock1 Q Pc hkc) := by
  rfl

/-- Approximated trailing block $\widehat{Q}_2$ (`Q₂` or `Diag(Q₂)` according to `diag2`). -/
def approxHessianBlock2 {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag2 : Bool) : Matrix (Fin (n - kc)) (Fin (n - kc)) ℝ :=
  blockDiagChoice diag2 (hessianBlock2 Q Pc hkc)

/-- Definitional unfolding of `approxHessianBlock2`. -/
theorem approxHessianBlock2_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag2 : Bool) :
    approxHessianBlock2 Q Pc hkc diag2 = blockDiagChoice diag2 (hessianBlock2 Q Pc hkc) := by
  rfl

/-- Block-separable positive semidefinite Hessian approximation
$\widehat{Q} = \mathscr{P}_c \mathrm{diag}(\widehat{Q}_1, \widehat{Q}_2) \mathscr{P}_c^\top$,
treating all four combinations of `diag1, diag2 : Bool` concurrently. -/
def approxHessian {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Pc.permMatrix ℝ *
    (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1) 0 0
      (approxHessianBlock2 Q Pc hkc diag2)).submatrix
        (finSplitEquiv hkc).symm (finSplitEquiv hkc).symm *
    (Pc.permMatrix ℝ)ᵀ

/-- Definitional unfolding of `approxHessian`. -/
theorem approxHessian_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) :
    approxHessian Q Pc hkc diag1 diag2 =
      Pc.permMatrix ℝ *
        (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1) 0 0
          (approxHessianBlock2 Q Pc hkc diag2)).submatrix
            (finSplitEquiv hkc).symm (finSplitEquiv hkc).symm *
        (Pc.permMatrix ℝ)ᵀ := by
  rfl

/-- Regularized approximate Hessian $\widehat{F} = \widehat{Q} + \rho I_n$. -/
def approxRegHessian {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  approxHessian Q Pc hkc diag1 diag2 + ρ • 1

/-- Definitional unfolding of `approxRegHessian`. -/
theorem approxRegHessian_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) :
    approxRegHessian Q Pc hkc diag1 diag2 ρ = approxHessian Q Pc hkc diag1 diag2 + ρ • 1 := by
  rfl

/-- Inverse regularized approximate Hessian $\widehat{G} = (\widehat{Q} + \rho I_n)^{-1}$. -/
noncomputable def approxInvHessian {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (approxRegHessian Q Pc hkc diag1 diag2 ρ)⁻¹

/-- Definitional unfolding of `approxInvHessian`. -/
theorem approxInvHessian_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) :
    approxInvHessian Q Pc hkc diag1 diag2 ρ = (approxRegHessian Q Pc hkc diag1 diag2 ρ)⁻¹ := by
  rfl

/-- Approximate regularized normal equations matrix
$\widehat{M} = A \widehat{G} A^\top + \delta I_m$. -/
noncomputable def approxNormalMatrix {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) (ρ δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ + δ • 1

/-- Definitional unfolding of `approxNormalMatrix`. -/
theorem approxNormalMatrix_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ =
      A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ + δ • 1 := by
  rfl

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq]
  · rw [star_trivial]
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exact add_nonneg
      (by simpa [dotProduct, star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (by simpa [dotProduct, star_trivial] using hB.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

/-- Positive semidefiniteness of `hessianBlock1` when `Q` is positive semidefinite. -/
theorem posSemidef_hessianBlock1 {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) : (hessianBlock1 Q Pc hkc).PosSemidef := by
  rw [hessianBlock1_def, permMatrix_transpose_mul_mul]
  exact (hQ.submatrix Pc.symm).submatrix (finSplitEquiv hkc ∘ Sum.inl)

/-- Positive semidefiniteness of `hessianBlock2` when `Q` is positive semidefinite. -/
theorem posSemidef_hessianBlock2 {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) : (hessianBlock2 Q Pc hkc).PosSemidef := by
  rw [hessianBlock2_def, permMatrix_transpose_mul_mul]
  exact (hQ.submatrix Pc.symm).submatrix (finSplitEquiv hkc ∘ Sum.inr)

/-- Positive semidefiniteness of `approxHessianBlock1` when `Q` is positive semidefinite. -/
theorem posSemidef_approxHessianBlock1 {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 : Bool) :
    (approxHessianBlock1 Q Pc hkc diag1).PosSemidef :=
  posSemidef_blockDiagChoice diag1 (posSemidef_hessianBlock1 hQ Pc hkc)

/-- Positive semidefiniteness of `approxHessianBlock2` when `Q` is positive semidefinite. -/
theorem posSemidef_approxHessianBlock2 {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag2 : Bool) :
    (approxHessianBlock2 Q Pc hkc diag2).PosSemidef :=
  posSemidef_blockDiagChoice diag2 (posSemidef_hessianBlock2 hQ Pc hkc)

/-- Positive semidefiniteness of the block-separable Hessian approximation `approxHessian`. -/
theorem posSemidef_approxHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) :
    (approxHessian Q Pc hkc diag1 diag2).PosSemidef := by
  rw [approxHessian_def, permMatrix_mul_mul_transpose]
  exact ((posSemidef_fromBlocks_zero (posSemidef_approxHessianBlock1 hQ Pc hkc diag1)
    (posSemidef_approxHessianBlock2 hQ Pc hkc diag2)).submatrix (finSplitEquiv hkc).symm).submatrix
      Pc

/-- Symmetry of `approxHessian` when `Q` is symmetric. -/
theorem isSymm_approxHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) :
    (approxHessian Q Pc hkc diag1 diag2).IsSymm := by
  have hP := hQ.transpose_mul_mul (Pc.permMatrix ℝ)
  have h1 : (approxHessianBlock1 Q Pc hkc diag1).IsSymm :=
    isSymm_blockDiagChoice diag1 (hP.submatrix (finSplitEquiv hkc ∘ Sum.inl))
  have h2 : (approxHessianBlock2 Q Pc hkc diag2).IsSymm :=
    isSymm_blockDiagChoice diag2 (hP.submatrix (finSplitEquiv hkc ∘ Sum.inr))
  have hfb : (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1) 0 0
      (approxHessianBlock2 Q Pc hkc diag2)).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, h1.eq, h2.eq]
  rw [approxHessian_def, permMatrix_mul_mul_transpose]
  exact (hfb.submatrix (finSplitEquiv hkc).symm).submatrix Pc

/-- Positive definiteness of `approxRegHessian` for positive semidefinite `Q` and `0 < ρ`. -/
theorem posDef_approxRegHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (approxRegHessian Q Pc hkc diag1 diag2 ρ).PosDef := by
  rw [approxRegHessian_def, add_comm]
  exact (PosDef.one.smul hρ).add_posSemidef (posSemidef_approxHessian hQ Pc hkc diag1 diag2)

/-- Positive definiteness of `approxInvHessian` for positive semidefinite `Q` and `0 < ρ`. -/
theorem posDef_approxInvHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (approxInvHessian Q Pc hkc diag1 diag2 ρ).PosDef :=
  (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).inv

/-- Positive definiteness of `approxNormalMatrix` for positive semidefinite `Q` and
`0 < ρ`, `0 < δ`. -/
theorem posDef_approxNormalMatrix {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ).PosDef := by
  rw [approxNormalMatrix_def, add_comm]
  exact (PosDef.one.smul hδ).add_posSemidef
    (posSemidef_mul_posSemidef_mul_transpose
      (posDef_approxInvHessian hQ Pc hkc diag1 diag2 hρ).posSemidef A)

/-- Symmetry of `approxNormalMatrix` when `Q` is symmetric. -/
theorem isSymm_approxNormalMatrix {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    (approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ).IsSymm := by
  have hF : (approxRegHessian Q Pc hkc diag1 diag2 ρ).IsSymm :=
    (isSymm_approxHessian hQ Pc hkc diag1 diag2).add (isSymm_one.smul ρ)
  have hG : (approxInvHessian Q Pc hkc diag1 diag2 ρ).IsSymm := by
    rw [approxInvHessian_def, IsSymm, transpose_nonsing_inv, hF.eq]
  refine IsSymm.add ?_ (isSymm_one.smul δ)
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hG.eq, Matrix.mul_assoc]

private lemma approxRegHessian_eq_perm_fromBlocks {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) (ρ : ℝ) :
    approxRegHessian Q Pc hkc diag1 diag2 ρ =
      Pc.permMatrix ℝ *
        (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1) 0 0
          (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)).submatrix
            (finSplitEquiv hkc).symm (finSplitEquiv hkc).symm *
        (Pc.permMatrix ℝ)ᵀ := by
  rw [approxRegHessian_def, approxHessian_def, permMatrix_mul_mul_transpose,
    permMatrix_mul_mul_transpose]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
    Matrix.one_apply]
  rcases h1 : (finSplitEquiv hkc).symm (Pc i) with i₁ | i₂ <;>
    rcases h2 : (finSplitEquiv hkc).symm (Pc j) with j₁ | j₂
  · have heq : i = j ↔ i₁ = j₁ := by
      constructor
      · intro hij; subst hij; rw [h1] at h2; exact Sum.inl.inj h2
      · intro hij; subst hij
        exact Pc.injective ((finSplitEquiv hkc).symm.injective (h1.trans h2.symm))
    simp [heq, Matrix.one_apply]
  · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
    simp [hne]
  · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
    simp [hne]
  · have heq : i = j ↔ i₂ = j₂ := by
      constructor
      · intro hij; subst hij; rw [h1] at h2; exact Sum.inr.inj h2
      · intro hij; subst hij
        exact Pc.injective ((finSplitEquiv hkc).symm.injective (h1.trans h2.symm))
    simp [heq, Matrix.one_apply]

/-- Block-separable inverse formula for $\widehat{G} = (\widehat{Q} + \rho I_n)^{-1}$ in terms of
$(\widehat{Q}_1 + \rho I_{k_c})^{-1}$ and $(\widehat{Q}_2 + \rho I_{n - k_c})^{-1}$. -/
theorem approxInvHessian_eq_perm_fromBlocks {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ}
    (hρ : 0 < ρ) :
    approxInvHessian Q Pc hkc diag1 diag2 ρ =
      Pc.permMatrix ℝ *
        (Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1)⁻¹ 0 0
          (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)⁻¹).submatrix
            (finSplitEquiv hkc).symm (finSplitEquiv hkc).symm *
        (Pc.permMatrix ℝ)ᵀ := by
  rw [approxInvHessian_def]
  apply Matrix.inv_eq_left_inv
  rw [approxRegHessian_eq_perm_fromBlocks, permMatrix_mul_mul_transpose,
    permMatrix_mul_mul_transpose]
  have hpd1 : (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1).PosDef :=
    posDef_blockDiagChoice_add_smul_one diag1 (posSemidef_hessianBlock1 hQ Pc hkc) hρ
  have hpd2 : (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1).PosDef :=
    posDef_blockDiagChoice_add_smul_one diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ
  have hdet1 : IsUnit (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1).det :=
    (isUnit_iff_isUnit_det _).mp hpd1.isUnit
  have hdet2 : IsUnit (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1).det :=
    (isUnit_iff_isUnit_det _).mp hpd2.isUnit
  let e : Fin n ≃ Fin kc ⊕ Fin (n - kc) := Pc.trans (finSplitEquiv hkc).symm
  let Binv := Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1)⁻¹ 0 0
    (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)⁻¹
  let Bmat := Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1) 0 0
    (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)
  change Binv.submatrix e e * Bmat.submatrix e e = 1
  rw [submatrix_mul_equiv Binv Bmat e e e]
  dsimp only [Binv, Bmat]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    nonsing_inv_mul _ hdet1, nonsing_inv_mul _ hdet2, fromBlocks_one, submatrix_one_equiv]

/-- Diagonal exactness of `approxHessian`: when `Q = Matrix.diagonal q`, $\widehat{Q} = Q$ for all
permutations `Pc`, split sizes `kc ≤ n`, and boolean flags `diag1, diag2`. -/
theorem approxHessian_eq_self_of_diagonal {n kc : ℕ} (q : Fin n → ℝ) (Pc : Equiv.Perm (Fin n))
    (hkc : kc ≤ n) (diag1 diag2 : Bool) :
    approxHessian (Matrix.diagonal q) Pc hkc diag1 diag2 = Matrix.diagonal q := by
  have hperm : (Pc.permMatrix ℝ)ᵀ * Matrix.diagonal q * Pc.permMatrix ℝ =
      Matrix.diagonal (q ∘ Pc.symm) := by
    rw [permMatrix_transpose_mul_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Pc.symm i ≠ Pc.symm j := fun h ↦ hij (Pc.symm.injective h)
      simp [hij, hne, Matrix.diagonal]
  have hb1 : hessianBlock1 (Matrix.diagonal q) Pc hkc =
      Matrix.diagonal (q ∘ Pc.symm ∘ finSplitEquiv hkc ∘ Sum.inl) := by
    rw [hessianBlock1_def, hperm]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : finSplitEquiv hkc (Sum.inl i) ≠ finSplitEquiv hkc (Sum.inl j) := fun h ↦
        hij (Sum.inl.inj ((finSplitEquiv hkc).injective h))
      simp [hij, hne, Matrix.diagonal]
  have hb2 : hessianBlock2 (Matrix.diagonal q) Pc hkc =
      Matrix.diagonal (q ∘ Pc.symm ∘ finSplitEquiv hkc ∘ Sum.inr) := by
    rw [hessianBlock2_def, hperm]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : finSplitEquiv hkc (Sum.inr i) ≠ finSplitEquiv hkc (Sum.inr j) := fun h ↦
        hij (Sum.inr.inj ((finSplitEquiv hkc).injective h))
      simp [hij, hne, Matrix.diagonal]
  rw [approxHessian_def, permMatrix_mul_mul_transpose, approxHessianBlock1_def,
    approxHessianBlock2_def, hb1, hb2, blockDiagChoice_diagonal, blockDiagChoice_diagonal]
  ext i j
  simp only [Matrix.submatrix_apply]
  rcases h1 : (finSplitEquiv hkc).symm (Pc i) with i₁ | i₂ <;>
    rcases h2 : (finSplitEquiv hkc).symm (Pc j) with j₁ | j₂
  · by_cases hij : i = j
    · subst hij
      rw [h1] at h2
      cases Sum.inl.inj h2
      have hkey : finSplitEquiv hkc (Sum.inl i₁) = Pc i :=
        (finSplitEquiv hkc).eq_symm_apply.mp h1.symm
      simp [hkey]
    · have hne : i₁ ≠ j₁ := fun h ↦
        hij (Pc.injective ((finSplitEquiv hkc).symm.injective (h1.trans (h ▸ h2.symm))))
      simp [hij, hne, Matrix.diagonal]
  · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
    simp [hne]
  · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
    simp [hne]
  · by_cases hij : i = j
    · subst hij
      rw [h1] at h2
      cases Sum.inr.inj h2
      have hkey : finSplitEquiv hkc (Sum.inr i₂) = Pc i :=
        (finSplitEquiv hkc).eq_symm_apply.mp h1.symm
      simp [hkey]
    · have hne : i₂ ≠ j₂ := fun h ↦
        hij (Pc.injective ((finSplitEquiv hkc).symm.injective (h1.trans (h ▸ h2.symm))))
      simp [hij, hne, Matrix.diagonal]

/-- Diagonal exactness of `approxNormalMatrix`: when `Q = Matrix.diagonal q`, the approximate
normal equations matrix $\widehat{M}$ coincides with the exact normal equations matrix $M$. -/
theorem approxNormalMatrix_eq_regNormalMatrix_of_diagonal {n m kc : ℕ} (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) (ρ δ : ℝ) :
    approxNormalMatrix (Matrix.diagonal q) A Pc hkc diag1 diag2 ρ δ =
      regNormalMatrix (Matrix.diagonal q) A ρ δ := by
  rw [approxNormalMatrix_def, approxInvHessian_def, approxRegHessian_def,
    approxHessian_eq_self_of_diagonal, regNormalMatrix_def, invRegHessian_def, regHessian_def]

/-- Exact unit-mean trace identity $\mathrm{Tr}(\widehat{F}^{-1} F) = n$ for positive semidefinite
`Q` and `0 < ρ`, across all permutations `Pc`, split sizes `kc ≤ n`, and boolean diagonal choices
`diag1, diag2`. -/
theorem trace_approxRegHessian_inv_mul_regHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ((approxRegHessian Q Pc hkc diag1 diag2 ρ)⁻¹ * regHessian Q ρ).trace = n := by
  rw [← approxInvHessian_def, approxInvHessian_eq_perm_fromBlocks hQ Pc hkc diag1 diag2 hρ]
  rw [permMatrix_mul_mul_transpose]
  let e : Fin n ≃ Fin kc ⊕ Fin (n - kc) := Pc.trans (finSplitEquiv hkc).symm
  have hreg_sub : (regHessian Q ρ).submatrix e.symm e.symm =
      Matrix.fromBlocks (hessianBlock1 Q Pc hkc + ρ • 1) (hessianOffDiag Q Pc hkc)ᵀ
        (hessianOffDiag Q Pc hkc) (hessianBlock2 Q Pc hkc + ρ • 1) := by
    have hF : ((Pc.permMatrix ℝ)ᵀ * regHessian Q ρ * Pc.permMatrix ℝ).submatrix
        (finSplitEquiv hkc) (finSplitEquiv hkc) = (regHessian Q ρ).submatrix e.symm e.symm := by
      rw [permMatrix_transpose_mul_mul]
      rfl
    rw [← hF, regHessian_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, permMatrix_transpose_mul_self]
    have hadd :
        ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ +
          ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
            (finSplitEquiv hkc) (finSplitEquiv hkc) =
          ((Pc.permMatrix ℝ)ᵀ * Q * Pc.permMatrix ℝ).submatrix
            (finSplitEquiv hkc) (finSplitEquiv hkc) +
            ρ • (1 : Matrix (Fin kc ⊕ Fin (n - kc)) (Fin kc ⊕ Fin (n - kc)) ℝ) := by
      ext x y
      simp [Matrix.one_apply]
    rw [hadd, perm_hessian_submatrix_eq_fromBlocks hQ.isHermitian.isSymm Pc hkc]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hF_eq : regHessian Q ρ = ((regHessian Q ρ).submatrix e.symm e.symm).submatrix e e := by
    ext i j; simp
  let Binv := Matrix.fromBlocks (approxHessianBlock1 Q Pc hkc diag1 + ρ • 1)⁻¹ 0 0
    (approxHessianBlock2 Q Pc hkc diag2 + ρ • 1)⁻¹
  let Breg := Matrix.fromBlocks (hessianBlock1 Q Pc hkc + ρ • 1) (hessianOffDiag Q Pc hkc)ᵀ
    (hessianOffDiag Q Pc hkc) (hessianBlock2 Q Pc hkc + ρ • 1)
  rw [hF_eq, hreg_sub]
  change (Binv.submatrix e e * Breg.submatrix e e).trace = (n : ℝ)
  rw [submatrix_mul_equiv Binv Breg e e e]
  have htr : ((Binv * Breg).submatrix e e).trace = (Binv * Breg).trace :=
    e.sum_comp (fun x ↦ (Binv * Breg) x x)
  rw [htr]
  dsimp only [Binv, Breg]
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  rw [trace_fromBlocks, approxHessianBlock1_def, approxHessianBlock2_def,
    trace_add_smul_inv_mul_of_blockDiagChoice diag1 (posSemidef_hessianBlock1 hQ Pc hkc) hρ,
    trace_add_smul_inv_mul_of_blockDiagChoice diag2 (posSemidef_hessianBlock2 hQ Pc hkc) hρ]
  simp only [Fintype.card_fin]
  exact_mod_cast Nat.add_sub_of_le hkc

end Papers.arxiv_2107_06822
