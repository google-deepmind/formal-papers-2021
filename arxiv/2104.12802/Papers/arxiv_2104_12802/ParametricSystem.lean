module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Chellappa, Lihong Feng, Valentin de
   la Rubia, Peter Benner, "Inf-Sup-Constant-Free State Error Estimator for Model Order
   Reduction of Parametric Systems in Electromagnetics", arXiv:2104.12802 (v3),
   https://arxiv.org/abs/2104.12802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Parametric Linear Systems, Galerkin Reduced-Order Models, and Standard Error Estimation

This module formalizes the parametric full-order model (FOM), Galerkin reduced-order model (ROM),
multi-input port extension, residual-error identities, and standard singular-value state error
bounds from Section 2 (`sec:prob` and `subsec:standard_errest`) and the multi-port setup of
Section 5 (`sec:numer`) of Chellappa, Feng, de la Rubia, and Benner (`arXiv:2104.12802v3`).

## Main declarations

- `Papers.arxiv_2104_12802.galerkinMatrix`, `Papers.arxiv_2104_12802.galerkinRhs`,
  `Papers.arxiv_2104_12802.galerkinMatrixRhs`, `Papers.arxiv_2104_12802.realEmbedMatrix`,
  `Papers.arxiv_2104_12802.liftReducedVec`.
- `Papers.arxiv_2104_12802.IsFomSol`, `Papers.arxiv_2104_12802.IsGalerkinRomSol`,
  `Papers.arxiv_2104_12802.IsMultiInputFomSol`,
  `Papers.arxiv_2104_12802.IsMultiInputGalerkinRomSol`.
- `Papers.arxiv_2104_12802.linearResidual_eq_toEuclideanLin_error`,
  `Papers.arxiv_2104_12802.error_eq_inv_linearResidual`,
  `Papers.arxiv_2104_12802.galerkinRhs_linearResidual_eq_zero`.
- `Papers.arxiv_2104_12802.stdErrorEstimator`,
  `Papers.arxiv_2104_12802.norm_linearResidual_le_maxSingularValue_mul_norm_sub`,
  `Papers.arxiv_2104_12802.norm_sub_le_inv_minSingularValue_mul_norm_linearResidual`,
  `Papers.arxiv_2104_12802.norm_sub_sandwich_singularValues`.
- `Papers.arxiv_2104_12802.maxPortStateError`, `Papers.arxiv_2104_12802.maxEstimatorValue`,
  `Papers.arxiv_2104_12802.estimatorEffectivity`.
- `Papers.arxiv_2104_12802.exists_stdErrorEstimator_overestimation_witness`,
  `Papers.arxiv_2104_12802.exists_residual_underestimation_witness`,
  `Papers.arxiv_2104_12802.exists_fom_rom_witness_fin_two`.

## Source correspondence

- `InfSup_Free_Error_Estimation_MPITemplate.tex`
  (`arXiv:2104.12802v3`):
  - Eq. (`eq:fom`): `IsFomSol`.
  - Eq. (`eq:rom`): `galerkinMatrix`, `galerkinRhs`, `IsGalerkinRomSol`, `liftReducedVec`.
  - Remark 1 & Sec. `\label{sec:numer}` multi-port equations: `galerkinMatrixRhs`,
    `IsMultiInputFomSol`, `IsMultiInputGalerkinRomSol`,
    `isMultiInputFomSol_iff_forall_col`, `isMultiInputGalerkinRomSol_iff_forall_col`,
    `maxPortStateError`, `maxEstimatorValue`, `estimatorEffectivity`.
  - Eqs. (`eq:residual`), (`eq:resi2`), (`eq:err-resi`):
    `Matrix.linearResidual`, `linearResidual_eq_toEuclideanLin_error`,
    `error_eq_inv_linearResidual`.
  - Proposition (`eq:std_err_bnd`) & Eq. (`eq:err_std`):
    `stdErrorEstimator`, `norm_linearResidual_le_maxSingularValue_mul_norm_sub`,
    `norm_sub_le_inv_minSingularValue_mul_norm_linearResidual`,
    `norm_sub_sandwich_singularValues`.
  - Sec. `\label{subsec:standard_errest}` & Sec. `\label{sec:new_erest}` near-singular/small-norm
    remarks: `exists_stdErrorEstimator_overestimation_witness`,
    `exists_residual_underestimation_witness`.

## Formalization Notes

None for the Section 2 statements formalized in this module (requiring `[NeZero n]` for the
indexed minimal singular value `(toEuclideanLin A).singularValues (n - 1)`).
-/

public section

namespace Papers.arxiv_2104_12802

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Galerkin Reduced Operators, Vectors, and Real-to-Complex Matrix Embedding -/

section GalerkinMatrices

variable {n r p 𝕜 : Type*} [Fintype n] [CommSemiring 𝕜]

/-- The Galerkin reduced system matrix $\hat{A} = V^{\top} A V \in \mathbb{K}^{r \times r}$ for
full-order matrix `A : Matrix n n 𝕜` and projection matrix `V : Matrix n r 𝕜`. -/
def galerkinMatrix (A : Matrix n n 𝕜) (V : Matrix n r 𝕜) : Matrix r r 𝕜 :=
  Vᵀ * A * V

/-- Definitional unfolding of `galerkinMatrix`. -/
theorem galerkinMatrix_def (A : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    galerkinMatrix A V = Vᵀ * A * V := by rfl

/-- Entrywise formula for `galerkinMatrix A V`. -/
@[simp, grind =]
theorem galerkinMatrix_apply (A : Matrix n n 𝕜) (V : Matrix n r 𝕜) (i j : r) :
    galerkinMatrix A V i j = V.col i ⬝ᵥ (A *ᵥ V.col j) := by
  rw [galerkinMatrix_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, mulVec, dotProduct, col_apply]

@[simp, grind =]
theorem galerkinMatrix_zero_left (V : Matrix n r 𝕜) :
    galerkinMatrix (0 : Matrix n n 𝕜) V = 0 := by
  simp [galerkinMatrix_def]

@[simp, grind =]
theorem galerkinMatrix_zero_right (A : Matrix n n 𝕜) :
    galerkinMatrix A (0 : Matrix n r 𝕜) = 0 := by
  simp [galerkinMatrix_def]

/-- Additivity of `galerkinMatrix` in the full-order matrix `A`. -/
theorem galerkinMatrix_add_left (A₁ A₂ : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    galerkinMatrix (A₁ + A₂) V = galerkinMatrix A₁ V + galerkinMatrix A₂ V := by
  rw [galerkinMatrix_def, galerkinMatrix_def, galerkinMatrix_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `galerkinMatrix` in the full-order matrix `A`. -/
theorem galerkinMatrix_smul_left (c : 𝕜) (A : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    galerkinMatrix (c • A) V = c • galerkinMatrix A V := by
  rw [galerkinMatrix_def, galerkinMatrix_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Multi-input Galerkin reduced right-hand side matrix $\hat{B} = V^{\top} B$ for
`B : Matrix n p 𝕜` and `V : Matrix n r 𝕜`. -/
def galerkinMatrixRhs (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) : Matrix r p 𝕜 :=
  Vᵀ * B

/-- Definitional unfolding of `galerkinMatrixRhs`. -/
theorem galerkinMatrixRhs_def (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) :
    galerkinMatrixRhs B V = Vᵀ * B := by rfl

@[simp, grind =]
theorem galerkinMatrixRhs_apply (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) (i : r) (j : p) :
    galerkinMatrixRhs B V i j = V.col i ⬝ᵥ B.col j := by
  simp [galerkinMatrixRhs_def, Matrix.mul_apply, dotProduct]

/-- Each column `j` of `galerkinMatrixRhs B V` equals `Vᵀ *ᵥ B.col j`. -/
theorem galerkinMatrixRhs_col (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) (j : p) :
    (galerkinMatrixRhs B V).col j = Vᵀ *ᵥ B.col j := by
  ext i
  simp [galerkinMatrixRhs_apply, Matrix.mulVec, dotProduct]

end GalerkinMatrices

section GalerkinVectors

variable {n r 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The Galerkin reduced right-hand side vector $\hat{b} = V^{\top} b \in \mathbb{K}^{r}$ for
`b : EuclideanSpace 𝕜 n` and `V : Matrix n r 𝕜`. -/
def galerkinRhs (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) : EuclideanSpace 𝕜 r :=
  WithLp.toLp 2 (Vᵀ *ᵥ b.ofLp)

/-- Definitional unfolding of `galerkinRhs`. -/
theorem galerkinRhs_def (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    galerkinRhs b V = WithLp.toLp 2 (Vᵀ *ᵥ b.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_galerkinRhs (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    (galerkinRhs b V).ofLp = Vᵀ *ᵥ b.ofLp := by rfl

@[simp, grind =]
theorem galerkinRhs_apply (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) (i : r) :
    (galerkinRhs b V).ofLp i = V.col i ⬝ᵥ b.ofLp := by rfl

@[simp, grind =]
theorem galerkinRhs_zero_left (V : Matrix n r 𝕜) :
    galerkinRhs (0 : EuclideanSpace 𝕜 n) V = 0 := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs]
  change Vᵀ *ᵥ (0 : n → 𝕜) = (0 : r → 𝕜)
  rw [Matrix.mulVec_zero]

@[simp, grind =]
theorem galerkinRhs_zero_right (b : EuclideanSpace 𝕜 n) :
    galerkinRhs b (0 : Matrix n r 𝕜) = 0 := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs]
  change (0 : Matrix n r 𝕜)ᵀ *ᵥ b.ofLp = (0 : r → 𝕜)
  rw [Matrix.transpose_zero, Matrix.zero_mulVec]

/-- Additivity of `galerkinRhs` in the right-hand side vector `b`. -/
theorem galerkinRhs_add_left (b₁ b₂ : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    galerkinRhs (b₁ + b₂) V = galerkinRhs b₁ V + galerkinRhs b₂ V := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs]
  change Vᵀ *ᵥ (b₁.ofLp + b₂.ofLp) = (galerkinRhs b₁ V).ofLp + (galerkinRhs b₂ V).ofLp
  rw [Matrix.mulVec_add, ofLp_galerkinRhs, ofLp_galerkinRhs]

/-- Scalar homogeneity of `galerkinRhs` in the right-hand side vector `b`. -/
theorem galerkinRhs_smul_left (c : 𝕜) (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    galerkinRhs (c • b) V = c • galerkinRhs b V := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs]
  change Vᵀ *ᵥ (c • b.ofLp) = c • (galerkinRhs b V).ofLp
  rw [Matrix.mulVec_smul, ofLp_galerkinRhs]

/-- Subtraction linearity of `galerkinRhs` in the right-hand side vector `b`. -/
theorem galerkinRhs_sub_left (b₁ b₂ : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) :
    galerkinRhs (b₁ - b₂) V = galerkinRhs b₁ V - galerkinRhs b₂ V := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs]
  change Vᵀ *ᵥ (b₁.ofLp - b₂.ofLp) = (galerkinRhs b₁ V).ofLp - (galerkinRhs b₂ V).ofLp
  rw [Matrix.mulVec_sub, ofLp_galerkinRhs, ofLp_galerkinRhs]

end GalerkinVectors

section LiftReduced

variable {n r 𝕜 : Type*} [Fintype r] [DecidableEq r] [RCLike 𝕜]

/-- Lifting a reduced vector `z : EuclideanSpace 𝕜 r` to full order $\hat{x} = V z$ in
`EuclideanSpace 𝕜 n`. -/
def liftReducedVec (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r) :
    EuclideanSpace 𝕜 n :=
  V.toEuclideanLin z

/-- Definitional unfolding of `liftReducedVec`. -/
theorem liftReducedVec_def (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r) :
    liftReducedVec V z = V.toEuclideanLin z := by rfl

@[simp, grind =]
theorem ofLp_liftReducedVec (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r) :
    (liftReducedVec V z).ofLp = V *ᵥ z.ofLp := by
  rw [liftReducedVec_def]
  rfl

@[simp, grind =]
theorem liftReducedVec_zero (V : Matrix n r 𝕜) :
    liftReducedVec V (0 : EuclideanSpace 𝕜 r) = 0 := by
  rw [liftReducedVec_def, map_zero]

end LiftReduced

section RealEmbedding

variable {n r : Type*}

/-- Embedding of a real matrix `V : Matrix n r ℝ` into `Matrix n r ℂ` via entrywise coercion. -/
def realEmbedMatrix (V : Matrix n r ℝ) : Matrix n r ℂ :=
  V.map Complex.ofReal

/-- Definitional unfolding of `realEmbedMatrix`. -/
theorem realEmbedMatrix_def (V : Matrix n r ℝ) :
    realEmbedMatrix V = V.map Complex.ofReal := by rfl

@[simp, grind =]
theorem realEmbedMatrix_apply (V : Matrix n r ℝ) (i : n) (j : r) :
    realEmbedMatrix V i j = (V i j : ℂ) := by rfl

/-- Transposition commutes with `realEmbedMatrix`. -/
theorem realEmbedMatrix_transpose (V : Matrix n r ℝ) :
    (realEmbedMatrix V)ᵀ = Vᵀ.map Complex.ofReal := by
  ext i j; rw [transpose_apply, realEmbedMatrix_apply, map_apply, transpose_apply]

/-- Conjugate transposition of `realEmbedMatrix V` agrees with `Vᵀ.map Complex.ofReal`. -/
theorem realEmbedMatrix_conjTranspose (V : Matrix n r ℝ) :
    (realEmbedMatrix V)ᴴ = Vᵀ.map Complex.ofReal := by
  ext i j; simp [realEmbedMatrix_apply]

/-- For real `A` and real `V`, complex Galerkin projection equals the embedded real Galerkin
projection. -/
theorem galerkinMatrix_realEmbedMatrix [Fintype n] (A : Matrix n n ℝ) (V : Matrix n r ℝ) :
    galerkinMatrix (A.map Complex.ofReal) (realEmbedMatrix V) =
      (galerkinMatrix A V).map Complex.ofReal := by
  ext i j
  simp [galerkinMatrix_apply, dotProduct, mulVec]

end RealEmbedding

section RingSub

variable {n r 𝕜 : Type*} [Fintype n] [CommRing 𝕜]

/-- Subtraction linearity of `galerkinMatrix` in the full-order matrix `A`. -/
theorem galerkinMatrix_sub_left (A₁ A₂ : Matrix n n 𝕜) (V : Matrix n r 𝕜) :
    galerkinMatrix (A₁ - A₂) V = galerkinMatrix A₁ V - galerkinMatrix A₂ V := by
  rw [galerkinMatrix_def, galerkinMatrix_def, galerkinMatrix_def, Matrix.mul_sub, Matrix.sub_mul]

end RingSub

/-! ### 2. Full-Order and Galerkin Reduced-Order System Solutions -/

section Solutions

variable {n r p 𝕜 : Type*}

/-- Full-order model solution predicate $A x = b$ in `EuclideanSpace 𝕜 n`. -/
def IsFomSol [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix n n 𝕜)
    (b x : EuclideanSpace 𝕜 n) : Prop :=
  A.toEuclideanLin x = b

/-- Definitional unfolding of `IsFomSol`. -/
theorem isFomSol_def [Fintype n] [DecidableEq n] [RCLike 𝕜] (A : Matrix n n 𝕜)
    (b x : EuclideanSpace 𝕜 n) :
    IsFomSol A b x ↔ A.toEuclideanLin x = b := by rfl

@[simp, grind =]
theorem isFomSol_iff [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}
    {b x : EuclideanSpace 𝕜 n} :
    IsFomSol A b x ↔ A.toEuclideanLin x = b := by rfl

/-- Matrix-vector characterization of `IsFomSol`. -/
theorem isFomSol_iff_mulVec [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}
    {b x : EuclideanSpace 𝕜 n} :
    IsFomSol A b x ↔ A *ᵥ x.ofLp = b.ofLp := by
  rw [isFomSol_iff]
  constructor
  · intro h; exact congrArg WithLp.ofLp h
  · intro h; exact WithLp.ofLp_injective 2 h

/-- When `A` is invertible, `IsFomSol A b x` holds iff `x = A⁻¹.toEuclideanLin b`. -/
theorem isFomSol_eq_inv_iff [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}
    (hA : IsUnit A) {b x : EuclideanSpace 𝕜 n} :
    IsFomSol A b x ↔ x = A⁻¹.toEuclideanLin b := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [isFomSol_iff_mulVec]
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    change x.ofLp = A⁻¹ *ᵥ b.ofLp
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · rintro rfl
    change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Galerkin reduced-order model solution predicate $\hat{A} z = \hat{b}$, where
$\hat{A} = V^{\top} A V$ and $\hat{b} = V^{\top} b$. -/
def IsGalerkinRomSol [Fintype n] [Fintype r] [DecidableEq r] [RCLike 𝕜] (A : Matrix n n 𝕜)
    (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r) : Prop :=
  (galerkinMatrix A V).toEuclideanLin z = galerkinRhs b V

/-- Definitional unfolding of `IsGalerkinRomSol`. -/
theorem isGalerkinRomSol_def [Fintype n] [Fintype r] [DecidableEq r] [RCLike 𝕜]
    (A : Matrix n n 𝕜) (b : EuclideanSpace 𝕜 n) (V : Matrix n r 𝕜) (z : EuclideanSpace 𝕜 r) :
    IsGalerkinRomSol A b V z ↔ (galerkinMatrix A V).toEuclideanLin z = galerkinRhs b V := by
  rfl

@[simp, grind =]
theorem isGalerkinRomSol_iff [Fintype n] [Fintype r] [DecidableEq r] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {z : EuclideanSpace 𝕜 r} :
    IsGalerkinRomSol A b V z ↔ (galerkinMatrix A V).toEuclideanLin z = galerkinRhs b V := by
  rfl

/-- Matrix-vector characterization of `IsGalerkinRomSol`. -/
theorem isGalerkinRomSol_iff_mulVec [Fintype n] [Fintype r] [DecidableEq r] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {z : EuclideanSpace 𝕜 r} :
    IsGalerkinRomSol A b V z ↔ galerkinMatrix A V *ᵥ z.ofLp = Vᵀ *ᵥ b.ofLp := by
  rw [isGalerkinRomSol_iff]
  constructor
  · intro h; exact congrArg WithLp.ofLp h
  · intro h; exact WithLp.ofLp_injective 2 h

/-- When `galerkinMatrix A V` is invertible, `IsGalerkinRomSol A b V z` holds iff
`z = (galerkinMatrix A V)⁻¹.toEuclideanLin (galerkinRhs b V)`. -/
theorem isGalerkinRomSol_eq_inv_iff [Fintype n] [Fintype r] [DecidableEq r] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜}
    (hAhat : IsUnit (galerkinMatrix A V)) {z : EuclideanSpace 𝕜 r} :
    IsGalerkinRomSol A b V z ↔
      z = (galerkinMatrix A V)⁻¹.toEuclideanLin (galerkinRhs b V) := by
  have hdet : IsUnit (galerkinMatrix A V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAhat
  rw [isGalerkinRomSol_iff_mulVec]
  constructor
  · intro h
    apply WithLp.ofLp_injective 2
    change z.ofLp = (galerkinMatrix A V)⁻¹ *ᵥ (galerkinRhs b V).ofLp
    rw [ofLp_galerkinRhs, ← h, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    change galerkinMatrix A V *ᵥ ((galerkinMatrix A V)⁻¹ *ᵥ (galerkinRhs b V).ofLp) =
      Vᵀ *ᵥ b.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      ofLp_galerkinRhs]

/-- Multi-input full-order solution predicate $A X = B$ for $B, X \in \mathbb{K}^{n \times p}$. -/
def IsMultiInputFomSol [Fintype n] [CommSemiring 𝕜] (A : Matrix n n 𝕜) (B X : Matrix n p 𝕜) :
    Prop :=
  A * X = B

/-- Definitional unfolding of `IsMultiInputFomSol`. -/
theorem isMultiInputFomSol_def [Fintype n] [CommSemiring 𝕜] (A : Matrix n n 𝕜)
    (B X : Matrix n p 𝕜) :
    IsMultiInputFomSol A B X ↔ A * X = B := by rfl

@[simp, grind =]
theorem isMultiInputFomSol_iff [Fintype n] [CommSemiring 𝕜] {A : Matrix n n 𝕜}
    {B X : Matrix n p 𝕜} :
    IsMultiInputFomSol A B X ↔ A * X = B := by rfl

/-- Multi-input FOM solvability decouples port-by-port into single-input FOM systems
`A *ᵥ X.col j = B.col j`. -/
theorem isMultiInputFomSol_iff_forall_col [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {B X : Matrix n p 𝕜} :
    IsMultiInputFomSol A B X ↔
      ∀ j : p, IsFomSol A (WithLp.toLp 2 (B.col j)) (WithLp.toLp 2 (X.col j)) := by
  rw [isMultiInputFomSol_iff]
  constructor
  · intro h j
    rw [isFomSol_iff_mulVec]
    ext i
    have hij := congr_fun (congr_fun h i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  · intro h
    ext i j
    have hij := congr_fun (isFomSol_iff_mulVec.mp (h j)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij

/-- Multi-input Galerkin ROM solution predicate $\hat{A} Z = \hat{B}$ for
$Z \in \mathbb{K}^{r \times p}$. -/
def IsMultiInputGalerkinRomSol [Fintype n] [Fintype r] [CommSemiring 𝕜] (A : Matrix n n 𝕜)
    (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) (Z : Matrix r p 𝕜) : Prop :=
  galerkinMatrix A V * Z = galerkinMatrixRhs B V

/-- Definitional unfolding of `IsMultiInputGalerkinRomSol`. -/
theorem isMultiInputGalerkinRomSol_def [Fintype n] [Fintype r] [CommSemiring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n p 𝕜) (V : Matrix n r 𝕜) (Z : Matrix r p 𝕜) :
    IsMultiInputGalerkinRomSol A B V Z ↔ galerkinMatrix A V * Z = galerkinMatrixRhs B V := by
  rfl

@[simp, grind =]
theorem isMultiInputGalerkinRomSol_iff [Fintype n] [Fintype r] [CommSemiring 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n p 𝕜} {V : Matrix n r 𝕜} {Z : Matrix r p 𝕜} :
    IsMultiInputGalerkinRomSol A B V Z ↔ galerkinMatrix A V * Z = galerkinMatrixRhs B V := by
  rfl

/-- Multi-input Galerkin ROM solvability decouples port-by-port into single-input ROM systems. -/
theorem isMultiInputGalerkinRomSol_iff_forall_col [Fintype n] [Fintype r] [DecidableEq r]
    [RCLike 𝕜] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜} {V : Matrix n r 𝕜} {Z : Matrix r p 𝕜} :
    IsMultiInputGalerkinRomSol A B V Z ↔
      ∀ j : p, IsGalerkinRomSol A (WithLp.toLp 2 (B.col j)) V (WithLp.toLp 2 (Z.col j)) := by
  rw [isMultiInputGalerkinRomSol_iff]
  constructor
  · intro h j
    rw [isGalerkinRomSol_iff_mulVec]
    ext i
    have hij := congr_fun (congr_fun h i) j
    simpa [galerkinMatrixRhs_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij
  · intro h
    ext i j
    have hij := congr_fun (isGalerkinRomSol_iff_mulVec.mp (h j)) i
    simpa [galerkinMatrixRhs_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hij

/-- Column `j` of the multi-input ROM approximation `V * Z` equals the single-input lift
`liftReducedVec V (WithLp.toLp 2 (Z.col j))`. -/
theorem col_mul_eq_liftReducedVec [Fintype r] [DecidableEq r] [RCLike 𝕜]
    (V : Matrix n r 𝕜) (Z : Matrix r p 𝕜) (j : p) :
    WithLp.toLp 2 ((V * Z).col j) = liftReducedVec V (WithLp.toLp 2 (Z.col j)) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_liftReducedVec]
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

end Solutions

/-! ### 3. Residual-Error Equations and Standard Singular-Value Error Bounds -/

section ResidualAndError

variable {n r 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Residual-error equation**: when `A x = b`, the residual
`r = A.linearResidual b xHat = b - A xHat` satisfies `r = A (x - xHat)`. -/
theorem linearResidual_eq_toEuclideanLin_error {A : Matrix n n 𝕜} {b x : EuclideanSpace 𝕜 n}
    (hx : IsFomSol A b x) (xHat : EuclideanSpace 𝕜 n) :
    A.linearResidual b xHat = A.toEuclideanLin (x - xHat) :=
  A.linearResidual_sub_of_toEuclideanLin_eq (isFomSol_iff.mp hx) xHat

/-- **Inverted residual-error identity**: for invertible `A` and exact solution `A x = b`,
the state error satisfies `x - xHat = A⁻¹ (A.linearResidual b xHat)`. -/
theorem error_eq_inv_linearResidual {A : Matrix n n 𝕜} (hA : IsUnit A)
    {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x) (xHat : EuclideanSpace 𝕜 n) :
    x - xHat = A⁻¹.toEuclideanLin (A.linearResidual b xHat) := by
  rw [linearResidual_eq_toEuclideanLin_error hx xHat]
  apply WithLp.ofLp_injective 2
  change (x - xHat).ofLp = A⁻¹ *ᵥ (A *ᵥ (x - xHat).ofLp)
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- **Galerkin orthogonality**: for any Galerkin ROM solution `z` (`IsGalerkinRomSol A b V z`),
the projected residual `Vᵀ *ᵥ r` vanishes: `galerkinRhs (A.linearResidual b (V z)) V = 0`. -/
theorem galerkinRhs_linearResidual_eq_zero [Fintype r] [DecidableEq r] {A : Matrix n n 𝕜}
    {b : EuclideanSpace 𝕜 n} {V : Matrix n r 𝕜} {z : EuclideanSpace 𝕜 r}
    (hz : IsGalerkinRomSol A b V z) :
    galerkinRhs (A.linearResidual b (liftReducedVec V z)) V = 0 := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_galerkinRhs, Matrix.ofLp_linearResidual, ofLp_liftReducedVec,
    Matrix.mulVec_sub]
  have hmul : Vᵀ *ᵥ (A *ᵥ (V *ᵥ z.ofLp)) = (galerkinMatrix A V) *ᵥ z.ofLp := by
    rw [galerkinMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, (isGalerkinRomSol_iff_mulVec.mp hz).symm, sub_self]
  rfl

/-- General-index operator-norm error sandwich `(‖A‖)⁻¹ * ‖r‖ ≤ ‖e‖ ≤ ‖A⁻¹‖ * ‖r‖` for any
invertible `A : Matrix n n 𝕜` on `[Nonempty n]` (where `‖A‖ > 0`). -/
theorem norm_sub_sandwich_opNorm [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A)
    {b x : EuclideanSpace 𝕜 n} (hx : IsFomSol A b x) (xHat : EuclideanSpace 𝕜 n) :
    ‖A‖⁻¹ * ‖A.linearResidual b xHat‖ ≤ ‖x - xHat‖ ∧
      ‖x - xHat‖ ≤ ‖A⁻¹‖ * ‖A.linearResidual b xHat‖ := by
  have hAnorm_pos : 0 < ‖A‖ := by
    by_contra! hle
    have h0 : A = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg A))
    have hdet : IsUnit (0 : Matrix n n 𝕜).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (h0 ▸ hA)
    rw [Matrix.det_zero] at hdet
    exact zero_ne_one (isUnit_zero_iff.mp hdet)
  have hupper_r : ‖A.linearResidual b xHat‖ ≤ ‖A‖ * ‖x - xHat‖ := by
    rw [linearResidual_eq_toEuclideanLin_error hx xHat]
    have hmv := A.l2_opNorm_mulVec (x - xHat)
    have heq : (EuclideanSpace.equiv n 𝕜).symm (A *ᵥ (x - xHat).ofLp) =
        A.toEuclideanLin (x - xHat) := by rfl
    rwa [heq] at hmv
  have hupper_e : ‖x - xHat‖ ≤ ‖A⁻¹‖ * ‖A.linearResidual b xHat‖ := by
    rw [error_eq_inv_linearResidual hA hx xHat]
    have hmv := A⁻¹.l2_opNorm_mulVec (A.linearResidual b xHat)
    have heq : (EuclideanSpace.equiv n 𝕜).symm (A⁻¹ *ᵥ (A.linearResidual b xHat).ofLp) =
        A⁻¹.toEuclideanLin (A.linearResidual b xHat) := by rfl
    rwa [heq] at hmv
  refine ⟨?_, hupper_e⟩
  rw [inv_mul_eq_div, div_le_iff₀ hAnorm_pos, mul_comm]
  exact hupper_r

end ResidualAndError

section StandardSingularValueBounds

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The standard inf-sup / minimal-singular-value a posteriori state error estimator
$\delta := \sigma_{\min}(A)^{-1} \|r\|_2$ for `A : Matrix (Fin n) (Fin n) 𝕜`. -/
noncomputable def stdErrorEstimator (A : Matrix (Fin n) (Fin n) 𝕜)
    (b xHat : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  ((toEuclideanLin A).singularValues (n - 1))⁻¹ * ‖A.linearResidual b xHat‖

/-- Definitional unfolding of `stdErrorEstimator`. -/
theorem stdErrorEstimator_def (A : Matrix (Fin n) (Fin n) 𝕜)
    (b xHat : EuclideanSpace 𝕜 (Fin n)) :
    stdErrorEstimator A b xHat =
      ((toEuclideanLin A).singularValues (n - 1))⁻¹ * ‖A.linearResidual b xHat‖ := by rfl

/-- Nonnegativity of `stdErrorEstimator A b xHat`. -/
theorem stdErrorEstimator_nonneg (A : Matrix (Fin n) (Fin n) 𝕜)
    (b xHat : EuclideanSpace 𝕜 (Fin n)) : 0 ≤ stdErrorEstimator A b xHat := by
  rw [stdErrorEstimator_def]
  exact mul_nonneg (inv_nonneg.mpr ((toEuclideanLin A).singularValues_nonneg (n - 1)))
    (norm_nonneg _)

/-- For invertible `A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]`, the maximal singular value
$\sigma_{\max}(A)$ is strictly positive. -/
theorem maxSingularValue_pos_of_isUnit [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) : 0 < (toEuclideanLin A).singularValues 0 := by
  have hmin := Matrix.singularValues_pred_pos_of_isUnit hA
  exact lt_of_lt_of_le hmin ((toEuclideanLin A).singularValues_antitone (Nat.zero_le (n - 1)))

/-- **Residual upper bound / lower error bound via maximal singular value**:
if `A` is nonsingular (`[NeZero n]`) and `A x = b`, then `‖r‖₂ ≤ σ_max(A) * ‖e‖₂`, equivalently
`σ_max(A)⁻¹ * ‖r‖₂ ≤ ‖e‖₂`. -/
theorem norm_linearResidual_le_maxSingularValue_mul_norm_sub [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 (Fin n)}
    (hx : IsFomSol A b x) (xHat : EuclideanSpace 𝕜 (Fin n)) :
    ‖A.linearResidual b xHat‖ ≤ (toEuclideanLin A).singularValues 0 * ‖x - xHat‖ ∧
      ((toEuclideanLin A).singularValues 0)⁻¹ * ‖A.linearResidual b xHat‖ ≤ ‖x - xHat‖ := by
  have hlow := (norm_sub_sandwich_opNorm hA hx xHat).1
  rw [Matrix.l2_opNorm_eq_singularValues_zero A] at hlow
  have hσmax_pos := maxSingularValue_pos_of_isUnit hA
  refine ⟨?_, hlow⟩
  have hdiv :
      ‖A.linearResidual b xHat‖ / (toEuclideanLin A).singularValues 0 ≤ ‖x - xHat‖ := by
    simpa only [div_eq_inv_mul] using hlow
  exact ((div_le_iff₀ hσmax_pos).mp hdiv).trans_eq (mul_comm _ _)

/-- **Upper error bound via minimal singular value**:
if `A` is nonsingular (`[NeZero n]`) and `A x = b`, then
`‖e‖₂ ≤ σ_min(A)⁻¹ * ‖r‖₂ = stdErrorEstimator A b xHat`. -/
theorem norm_sub_le_inv_minSingularValue_mul_norm_linearResidual [NeZero n]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 (Fin n)}
    (hx : IsFomSol A b x) (xHat : EuclideanSpace 𝕜 (Fin n)) :
    ‖x - xHat‖ ≤ ((toEuclideanLin A).singularValues (n - 1))⁻¹ * ‖A.linearResidual b xHat‖ := by
  have hhigh := (norm_sub_sandwich_opNorm hA hx xHat).2
  rwa [Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA] at hhigh

/-- **Two-sided singular-value error sandwich**:
for nonsingular `A : Matrix (Fin n) (Fin n) 𝕜` with `[NeZero n]` and `A x = b`,
$$\sigma_{\max}(A)^{-1} \|r\|_2 \le \|e\|_2 \le \sigma_{\min}(A)^{-1} \|r\|_2 = \delta.$$ -/
theorem norm_sub_sandwich_singularValues [NeZero n] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUnit A) {b x : EuclideanSpace 𝕜 (Fin n)} (hx : IsFomSol A b x)
    (xHat : EuclideanSpace 𝕜 (Fin n)) :
    0 < (toEuclideanLin A).singularValues (n - 1) ∧
      0 < (toEuclideanLin A).singularValues 0 ∧
      ((toEuclideanLin A).singularValues 0)⁻¹ * ‖A.linearResidual b xHat‖ ≤ ‖x - xHat‖ ∧
      ‖x - xHat‖ ≤ stdErrorEstimator A b xHat := by
  refine ⟨Matrix.singularValues_pred_pos_of_isUnit hA, maxSingularValue_pos_of_isUnit hA,
    (norm_linearResidual_le_maxSingularValue_mul_norm_sub hA hx xHat).2, ?_⟩
  rw [stdErrorEstimator_def]
  exact norm_sub_le_inv_minSingularValue_mul_norm_linearResidual hA hx xHat

end StandardSingularValueBounds

/-! ### 4. Multi-Port Error, Maximal Error Estimator, and Effectivity (Section 5) -/

section MultiPortMetrics

/-- Maximal state error
$\epsilon_{\mathrm{true}} = \max_{i, \mu \in \Xi} \|X_i(\mu) - \hat{X}_i(\mu)\|_2$
over a finite nonempty training set `Ξ` and port set `Fin p`. -/
noncomputable def maxPortStateError {P : Type*} {n p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (Ξ : Finset P) (hΞ : Ξ.Nonempty) (X XHat : P → Matrix (Fin n) (Fin p) 𝕜) : ℝ :=
  Finset.sup' (Ξ ×ˢ (Finset.univ : Finset (Fin p)))
    (Finset.Nonempty.product hΞ Finset.univ_nonempty)
    fun q ↦ ‖WithLp.toLp 2 ((X q.1).col q.2 - (XHat q.1).col q.2)‖

/-- Definitional unfolding of `maxPortStateError`. -/
theorem maxPortStateError_def {P : Type*} {n p : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (Ξ : Finset P) (hΞ : Ξ.Nonempty) (X XHat : P → Matrix (Fin n) (Fin p) 𝕜) :
    maxPortStateError Ξ hΞ X XHat =
      Finset.sup' (Ξ ×ˢ (Finset.univ : Finset (Fin p)))
        (Finset.Nonempty.product hΞ Finset.univ_nonempty)
        fun q ↦ ‖WithLp.toLp 2 ((X q.1).col q.2 - (XHat q.1).col q.2)‖ := by rfl

/-- Every port-parameter error is bounded by `maxPortStateError`. -/
theorem norm_port_sub_le_maxPortStateError {P : Type*} {n p : ℕ} [NeZero p] {𝕜 : Type*}
    [RCLike 𝕜] {Ξ : Finset P} (hΞ : Ξ.Nonempty) (X XHat : P → Matrix (Fin n) (Fin p) 𝕜)
    {μ : P} (hμ : μ ∈ Ξ) (j : Fin p) :
    ‖WithLp.toLp 2 ((X μ).col j - (XHat μ).col j)‖ ≤ maxPortStateError Ξ hΞ X XHat := by
  rw [maxPortStateError_def]
  let f : P × Fin p → ℝ := fun q ↦ ‖WithLp.toLp 2 ((X q.1).col q.2 - (XHat q.1).col q.2)‖
  change f (μ, j) ≤ _
  exact Finset.le_sup' f (Finset.mem_product.mpr ⟨hμ, Finset.mem_univ j⟩)

/-- Maximal error estimator $\epsilon_{\mathrm{est}} = \max_{i, \mu \in \Xi} \Delta_i(\mu)$. -/
noncomputable def maxEstimatorValue {P : Type*} {p : ℕ} [NeZero p]
    (Ξ : Finset P) (hΞ : Ξ.Nonempty) (Δ : P → Fin p → ℝ) : ℝ :=
  Finset.sup' (Ξ ×ˢ (Finset.univ : Finset (Fin p)))
    (Finset.Nonempty.product hΞ Finset.univ_nonempty)
    fun q ↦ Δ q.1 q.2

/-- Definitional unfolding of `maxEstimatorValue`. -/
theorem maxEstimatorValue_def {P : Type*} {p : ℕ} [NeZero p]
    (Ξ : Finset P) (hΞ : Ξ.Nonempty) (Δ : P → Fin p → ℝ) :
    maxEstimatorValue Ξ hΞ Δ =
      Finset.sup' (Ξ ×ˢ (Finset.univ : Finset (Fin p)))
        (Finset.Nonempty.product hΞ Finset.univ_nonempty)
        fun q ↦ Δ q.1 q.2 := by rfl

/-- If each port-parameter estimator dominates its true port error, then `maxPortStateError` is
bounded by `maxEstimatorValue`. -/
theorem maxPortStateError_le_maxEstimatorValue {P : Type*} {n p : ℕ} [NeZero p] {𝕜 : Type*}
    [RCLike 𝕜] {Ξ : Finset P} (hΞ : Ξ.Nonempty) (X XHat : P → Matrix (Fin n) (Fin p) 𝕜)
    (Δ : P → Fin p → ℝ)
    (hbound : ∀ μ ∈ Ξ, ∀ j : Fin p, ‖WithLp.toLp 2 ((X μ).col j - (XHat μ).col j)‖ ≤ Δ μ j) :
    maxPortStateError Ξ hΞ X XHat ≤ maxEstimatorValue Ξ hΞ Δ := by
  rw [maxPortStateError_def, maxEstimatorValue_def]
  refine Finset.sup'_le (Finset.Nonempty.product hΞ Finset.univ_nonempty) _ fun q hq ↦ ?_
  obtain ⟨hμ, _⟩ := Finset.mem_product.mp hq
  exact (hbound q.1 hμ q.2).trans
    (Finset.le_sup' (f := fun q' : P × Fin p ↦ Δ q'.1 q'.2) hq)

/-- Effectivity ratio $\texttt{eff} := \epsilon_{\mathrm{est}} / \epsilon_{\mathrm{true}}$
(guarded to `0` when $\epsilon_{\mathrm{true}} \le 0$). -/
noncomputable def estimatorEffectivity (ε_est ε_true : ℝ) : ℝ :=
  if 0 < ε_true then ε_est / ε_true else 0

/-- Definitional unfolding of `estimatorEffectivity`. -/
theorem estimatorEffectivity_def (ε_est ε_true : ℝ) :
    estimatorEffectivity ε_est ε_true = if 0 < ε_true then ε_est / ε_true else 0 := by rfl

/-- On strictly positive `ε_true`, `estimatorEffectivity ε_est ε_true = ε_est / ε_true`. -/
theorem estimatorEffectivity_of_pos {ε_est ε_true : ℝ} (hpos : 0 < ε_true) :
    estimatorEffectivity ε_est ε_true = ε_est / ε_true := by
  rw [estimatorEffectivity_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]

/-- Any upper-bounding estimator (`0 < ε_true ≤ ε_est`) has effectivity `≥ 1`. -/
theorem one_le_estimatorEffectivity_of_le {ε_est ε_true : ℝ} (hpos : 0 < ε_true)
    (hle : ε_true ≤ ε_est) : 1 ≤ estimatorEffectivity ε_est ε_true := by
  rw [estimatorEffectivity_of_pos hpos, one_le_div hpos]
  exact hle

end MultiPortMetrics

/-! ### 5. Non-Vacuity and Estimator Sharpness / Failure Witnesses -/

section Witnesses

/-- **Standard estimator overestimation witness (`Fin 2` over `ℂ`)**: for any `ε ∈ (0, 1)`, the
diagonal matrix `A = diagonal ![1, (ε : ℂ)]` is nonsingular with `σ_min(A) = ε`, `σ_max(A) = 1`,
and admits nonzero solution `x` and approximation `xHat` with `‖e‖₂ = ‖r‖₂ = 1` while
`stdErrorEstimator A b xHat = 1 / ε` (diverging as `ε → 0⁺`). -/
theorem exists_stdErrorEstimator_overestimation_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b x xHat : EuclideanSpace ℂ (Fin 2)),
      IsUnit A ∧ IsFomSol A b x ∧
      (toEuclideanLin A).singularValues 1 = ε ∧
      (toEuclideanLin A).singularValues 0 = 1 ∧
      ‖x - xHat‖ = 1 ∧ ‖A.linearResidual b xHat‖ = 1 ∧
      stdErrorEstimator A b xHat = 1 / ε := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), (ε : ℂ)]
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xHat : EuclideanSpace ℂ (Fin 2) := 0
  have hA_det : A.det = (ε : ℂ) := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hA_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr hε0.ne'
  have hx : IsFomSol A b x := by
    rw [isFomSol_iff_mulVec]
    ext i; fin_cases i <;> simp [A, b, x, Matrix.mulVec_diagonal]
  have hnorm_x : ‖x - xHat‖ = 1 := by
    have hsq : ‖x - xHat‖ ^ 2 = 1 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_two]
    nlinarith [norm_nonneg (x - xHat)]
  have hres_eq : A.linearResidual b xHat = b := Matrix.linearResidual_zero_right A b
  have hnorm_r : ‖A.linearResidual b xHat‖ = 1 := by rw [hres_eq]; simpa [x, xHat] using hnorm_x
  have hσ : ∀ i : Fin 2, (toEuclideanLin A).singularValues i = ![1, ε] i := by
    have hdiag : A = (1 : unitaryGroup (Fin 2) ℂ) *
        diagonal (fun i : Fin 2 ↦ ((![1, ε] i : ℝ) : ℂ)) * (1 : unitaryGroup (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hnonneg : ∀ i : Fin 2, 0 ≤ ![1, ε] i := fun i ↦ by
      fin_cases i
      · exact zero_le_one
      · exact hε0.le
    have hanti : Antitone (![1, ε] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hε1.le
      · simp at hij
      · exact le_rfl
    exact fun i ↦ Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A ![1, ε] hnonneg hanti 1 1 hdiag i
  have hσ1 : (toEuclideanLin A).singularValues 1 = ε := by simpa using hσ 1
  have hσ0 : (toEuclideanLin A).singularValues 0 = 1 := by simpa using hσ 0
  refine ⟨A, b, x, xHat, hA_unit, hx, hσ1, hσ0, hnorm_x, hnorm_r, ?_⟩
  rw [stdErrorEstimator_def, show (2 : ℕ) - 1 = 1 from rfl, hσ1, hnorm_r, mul_one, one_div]

/-- **Residual-heuristic underestimation witness (`Fin 2` over `ℂ`)**: for any `ε ∈ (0, 1)`, the
scalar-multiple matrix `A = (ε : ℂ) • 1` is nonsingular with `σ_max(A) = ε`, `‖r‖₂ = 1`, while
the true error satisfies `‖e‖₂ = 1 / ε > 1 = ‖r‖₂`. -/
theorem exists_residual_underestimation_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b x xHat : EuclideanSpace ℂ (Fin 2)),
      IsUnit A ∧ IsFomSol A b x ∧
      (toEuclideanLin A).singularValues 0 = ε ∧
      ‖A.linearResidual b xHat‖ = 1 ∧ ‖x - xHat‖ = 1 / ε ∧
      ‖A.linearResidual b xHat‖ < ‖x - xHat‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(ε : ℂ), (ε : ℂ)]
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((ε⁻¹ : ℝ) : ℂ), 0]
  let xHat : EuclideanSpace ℂ (Fin 2) := 0
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, isUnit_iff_ne_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0.ne') (Complex.ofReal_ne_zero.mpr hε0.ne')
  have hx : IsFomSol A b x := by
    rw [isFomSol_iff_mulVec]
    ext i; fin_cases i
    · simp only [A, b, x, Matrix.mulVec_diagonal]
      change (ε : ℂ) * ((ε⁻¹ : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hε0.ne', Complex.ofReal_one]
    · simp [A, b, x, Matrix.mulVec_diagonal]
  have hnorm_r : ‖A.linearResidual b xHat‖ = 1 := by
    rw [Matrix.linearResidual_zero_right]
    have hsq : ‖b‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [b, Fin.sum_univ_two]
    nlinarith [norm_nonneg b]
  have hnorm_e : ‖x - xHat‖ = 1 / ε := by
    have hsq : ‖x - xHat‖ ^ 2 = (1 / ε) ^ 2 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      simp [x, Fin.sum_univ_two, Complex.norm_real, one_div]
    nlinarith [norm_nonneg (x - xHat), one_div_pos.mpr hε0]
  have hσ0 : (toEuclideanLin A).singularValues 0 = ε := by
    have hdiag : A = (1 : unitaryGroup (Fin 2) ℂ) *
        diagonal (fun i : Fin 2 ↦ ((![ε, ε] i : ℝ) : ℂ)) * (1 : unitaryGroup (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hnonneg : ∀ i : Fin 2, 0 ≤ ![ε, ε] i := fun i ↦ by fin_cases i <;> exact hε0.le
    have hanti : Antitone (![ε, ε] : Fin 2 → ℝ) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact le_rfl
      · simp at hij
      · exact le_rfl
    simpa using Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      A ![ε, ε] hnonneg hanti 1 1 hdiag 0
  refine ⟨A, b, x, xHat, hA_unit, hx, hσ0, hnorm_r, hnorm_e, ?_⟩
  rw [hnorm_r, hnorm_e]
  exact one_lt_one_div hε0 hε1

/-- **Non-degenerate complex FOM/ROM witness (`Fin 2` over `ℂ`)**: exhibits a complex nonsingular
matrix `A`, real projection `V : Matrix (Fin 2) (Fin 1) ℝ` embedded into `ℂ`, exact FOM solution
`x`, nontrivial Galerkin ROM solution `z`, nonzero residual `r`, and nonzero error `e`. -/
theorem exists_fom_rom_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (b x : EuclideanSpace ℂ (Fin 2))
      (V : Matrix (Fin 2) (Fin 1) ℝ) (z : EuclideanSpace ℂ (Fin 1)),
      IsUnit A ∧ IsUnit (galerkinMatrix A (realEmbedMatrix V)) ∧
      IsFomSol A b x ∧ IsGalerkinRomSol A b (realEmbedMatrix V) z ∧
      x - liftReducedVec (realEmbedMatrix V) z ≠ 0 ∧
      A.linearResidual b (liftReducedVec (realEmbedMatrix V) z) ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), Complex.I]
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -Complex.I]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two, isUnit_iff_ne_zero]
  have hAhat : IsUnit (galerkinMatrix A (realEmbedMatrix V)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have heq : galerkinMatrix A (realEmbedMatrix V) = Matrix.of (fun _ _ ↦ (2 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [galerkinMatrix_apply, A, V, dotProduct, mulVec, Fin.sum_univ_two]
    rw [heq, Matrix.det_unique]
    simp [isUnit_iff_ne_zero]
  have hx : IsFomSol A b x := by
    rw [isFomSol_iff_mulVec]
    ext i; fin_cases i <;> simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hz : IsGalerkinRomSol A b (realEmbedMatrix V) z := by
    rw [isGalerkinRomSol_iff_mulVec]
    ext i; fin_cases i
    simp [galerkinMatrix_apply, A, b, V, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have herr_ne : x - liftReducedVec (realEmbedMatrix V) z ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    have h2 : (x - liftReducedVec (realEmbedMatrix V) z).ofLp 1 = -Complex.I := by
      change x.ofLp 1 - ((realEmbedMatrix V) *ᵥ z.ofLp) 1 = -Complex.I
      simp [x, V, z, Matrix.mulVec, dotProduct]
    rw [h2] at h1
    simp at h1
  have hres_ne : A.linearResidual b (liftReducedVec (realEmbedMatrix V) z) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1) h0
    have h2 : (A.linearResidual b (liftReducedVec (realEmbedMatrix V) z)).ofLp 1 = 1 := by
      rw [Matrix.linearResidual_apply, ofLp_liftReducedVec]
      simp [A, b, V, z, Matrix.mulVec, dotProduct]
    rw [h2] at h1
    simp at h1
  exact ⟨A, b, x, V, z, hA, hAhat, hx, hz, herr_ne, hres_ne⟩

end Witnesses

end Papers.arxiv_2104_12802
