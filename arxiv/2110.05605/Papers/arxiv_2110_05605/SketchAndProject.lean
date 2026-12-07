module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jarman, Nathan Mankovich, Jacob D.
   Moorman, "Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project",
   arXiv:2110.05605, https://arxiv.org/abs/2110.05605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Sketch-and-Project Framework, Variational Equivalence, and Mean-Square Convergence

This module formalizes the Sketch-and-Project (SAP) framework of Gower and Richtárik (2015) as
presented in Section 1.2, Section 2.2, and Section 4 of Jarman, Mankovich, and Moorman,
*Randomized Extended Kaczmarz is a Limit Point of Sketch-and-Project* (`arXiv:2110.05605v2`), in
standard Lean axioms.

All declarations are polymorphic over finite index types (`[Fintype m]`, `[Fintype n]`,
`[Fintype q]`) so that downstream saddle-point embeddings and block-diagonal operators over
`Fin n ⊕ Fin m` and `Fin m ⊕ Fin n` instantiate the theory directly without reindexing casts.

## Main declarations

- **Matrix-weighted quadratic norm (`bNormSq`)**:
  `bNormSq`, `bNormSq_fromBlocks_diag`, `bNormSq_fromBlocks_one_smul_one`,
  `bNormSq_eq_dotProduct_sqrt`, `bNormSq_eq_norm_sq_sqrt`.
- **SAP update operator and variational optimality (`sapZ`, `sapStep`)**:
  `sapZ`, `sapStep`, `sapStep_eq_sub_inv_sapZ_add`, `sapStep_sub_eq_one_sub_inv_sapZ_mulVec`,
  `isSymm_sapZ`, `isHermitian_sapZ`, `posSemidef_sapZ`, `sapStep_eq_blockKaczmarzStepPinv`,
  `sketched_mulVec_sapStep`, `isLeast_bNormSq_sapStep`, `eq_sapStep_iff_bNormSq_eq`,
  `bNormSq_sub_eq_sapStep_add`.
- **Normalized orthogonal projection and Borel measurability (`sapNormalizedProj`)**:
  `posDef_inv_sqrt_mul_sapZ`, `sapNormalizedProj`, `sapNormalizedProj_eq_gram_pinv`,
  `sapNormalizedProj_eq_pinv_mul`, `isHermitian_sapNormalizedProj`, `isSymm_sapNormalizedProj`,
  `sapNormalizedProj_mul_self`, `posSemidef_sapNormalizedProj`,
  `posSemidef_one_sub_sapNormalizedProj`, `sqrt_mulVec_sapStep_sub`, `bNormSq_sapStep_sub`,
  `norm_sapNormalizedProj_le_one`, `measurable_sapZ`, `measurable_sapNormalizedProj`,
  `integrable_sapZ`, `integrable_sapNormalizedProj`.
- **Smallest positive eigenvalue and spectral invariances (`minPosEigenvalue`)**:
  `minPosEigenvalue`, `isLeast_minPosEigenvalue`, `minPosEigenvalue_pos_iff`,
  `minPosEigenvalue_le_one_of_one_sub_posSemidef`, `minPosEigenvalue_eq_minEigenvalue_of_posDef`,
  `minPosEigenvalue_mul_norm_sq_le_of_mem_orthogonal_ker`, `minPosEigenvalue_mul_dotProduct_le`,
  `spectrum_conj_of_orthogonal`, `minPosEigenvalue_conj_of_orthogonal`,
  `spectrum_reindex`, `minPosEigenvalue_reindex`,
  `spectrum_fromBlocks_zero`, `minPosEigenvalue_fromBlocks_zero`,
  `minPosEigenvalue_fromBlocks_zero_right`, `minPosEigenvalue_fromBlocks_zero_left`,
  `minPosEigenvalue_smul`.
- **SAP random trajectories and linear convergence (`sapIter`)**:
  `sapIter`, `expected_bNormSq_sapIter_succ`, `expected_bNormSq_sapIter_sub_le_of_minorant_ae`,
  `expected_bNormSq_sapIter_sub_le_of_minorant`, `expected_bNormSq_sapIter_sub_le_of_posDef`.

## Source correspondence

- Section 1.2 (`\label{notation}`, lines 269–272 of `main.tex`):
  `minPosEigenvalue` (`\lambda_{\min}^+(\mathbf{W})`), `bNormSq` (`\|\mathbf{y}\|_{\mathbf{B}}^2`).
- Section 2.2 (`\label{sapbackground}`, lines 370–437 of `main.tex`):
  `\label{eqn:sap-optimization-update}` (Eq. (2)), `\label{eqn:sap-update}` (Eq. (3)), Algorithm 2
  (`\label{SAPcode}`), and Theorem 2.2 (`\label{thm:sapconvergence}`, `\label{eqn:convrate}`).
- Section 3.1 (lines 546–550 of `main.tex`): `sapStep_eq_sub_inv_sapZ_add`.
- Section 4 (`\label{SAP-REKanalysis}`, lines 784–787 and 915–926 of `main.tex`):
  `expected_bNormSq_sapIter_sub_le_of_minorant_ae`, `expected_bNormSq_sapIter_sub_le_of_minorant`.

## Formalization notes

None in the positive-definite Theorem 2.2 (`\label{thm:sapconvergence}`); in Section 4 (lines
785–787 of `main.tex`), the prose summary omits the $\mathbf{B}$-subscript on the right-hand norm
and invokes $\lambda_{\min}^+(\mathbf{W})$ without stating the kernel-orthogonality invariant
needed when $\mathbf{W}$ or its Loewner minorant $\mathbf{W}'$ has a nontrivial nullspace. Both are
made explicit in `expected_bNormSq_sapIter_sub_le_of_minorant`.
-/

@[expose] public section

namespace Papers.arxiv_2110_05605

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Matrix-weighted `B`-norm squared (`bNormSq`) -/

section BNormSq

/-- Squared $\mathbf{B}$-norm `y ⬝ᵥ (B *ᵥ y)` associated to a weight matrix `B : Matrix n n ℝ`. -/
def bNormSq {n : Type*} [Fintype n] (B : Matrix n n ℝ) (y : n → ℝ) : ℝ := y ⬝ᵥ (B *ᵥ y)
/-- Definitional formula for `bNormSq`. -/
theorem bNormSq_def {n : Type*} [Fintype n] (B : Matrix n n ℝ) (y : n → ℝ) :
    bNormSq B y = y ⬝ᵥ (B *ᵥ y) := rfl
/-- The squared `B`-norm of the zero vector is zero. -/
@[simp, grind =] theorem bNormSq_zero {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    bNormSq B (0 : n → ℝ) = 0 := by simp [bNormSq_def]
/-- The squared `0`-norm of any vector is zero. -/
@[simp, grind =] theorem bNormSq_zero_left {n : Type*} [Fintype n] (y : n → ℝ) :
    bNormSq (0 : Matrix n n ℝ) y = 0 := by simp [bNormSq_def]
/-- For the identity weight `1`, `bNormSq 1 y` reduces to the Euclidean dot product `y ⬝ᵥ y`. -/
@[simp, grind =] theorem bNormSq_one {n : Type*} [Fintype n] [DecidableEq n] (y : n → ℝ) :
    bNormSq (1 : Matrix n n ℝ) y = y ⬝ᵥ y := by simp [bNormSq_def]
/-- Invariance of `bNormSq B` under vector negation. -/
@[simp, grind =] theorem bNormSq_neg {n : Type*} [Fintype n] (B : Matrix n n ℝ) (y : n → ℝ) :
    bNormSq B (-y) = bNormSq B y := by
  rw [bNormSq_def, bNormSq_def, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
/-- Quadratic homogeneity of `bNormSq B` with respect to vector scalar multiplication. -/
theorem bNormSq_smul {n : Type*} [Fintype n] (B : Matrix n n ℝ) (c : ℝ) (y : n → ℝ) :
    bNormSq B (c • y) = c ^ 2 * bNormSq B y := by
  rw [bNormSq_def, bNormSq_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]; ring
/-- Linearity of `bNormSq` in the weight matrix under scalar multiplication. -/
@[simp, grind =] theorem bNormSq_smul_left {n : Type*} [Fintype n] (c : ℝ) (B : Matrix n n ℝ)
    (y : n → ℝ) : bNormSq (c • B) y = c * bNormSq B y := by
  simp [bNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
/-- Symmetry of `bNormSq B (x - y)` in `x` and `y`. -/
theorem bNormSq_sub_comm {n : Type*} [Fintype n] (B : Matrix n n ℝ) (x y : n → ℝ) :
    bNormSq B (x - y) = bNormSq B (y - x) := by
  rw [show x - y = -(y - x) by abel, bNormSq_neg]
/-- Polarization identity for `bNormSq B (x + y)` when `B` is symmetric. -/
theorem bNormSq_add {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm) (x y : n → ℝ) :
    bNormSq B (x + y) = bNormSq B x + 2 * (x ⬝ᵥ (B *ᵥ y)) + bNormSq B y := by
  have hcross : y ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (B *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
  simp only [bNormSq_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]; ring
/-- Polarization identity for `bNormSq B (x - y)` when `B` is symmetric. -/
theorem bNormSq_sub {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm) (x y : n → ℝ) :
    bNormSq B (x - y) = bNormSq B x - 2 * (x ⬝ᵥ (B *ᵥ y)) + bNormSq B y := by
  rw [sub_eq_add_neg, bNormSq_add hB, Matrix.mulVec_neg, dotProduct_neg, bNormSq_neg]; ring
/-- Nonnegativity of `bNormSq B y` for a positive-semidefinite matrix `B`. -/
theorem bNormSq_nonneg {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (y : n → ℝ) : 0 ≤ bNormSq B y := by
  simpa only [bNormSq_def, star_trivial] using hB.dotProduct_mulVec_nonneg y
/-- Strict positivity characterization of `bNormSq B y` for a positive-definite matrix `B`. -/
theorem bNormSq_pos_iff {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.PosDef)
    {y : n → ℝ} : 0 < bNormSq B y ↔ y ≠ 0 :=
  ⟨fun h hy ↦ by simp [hy] at h,
    fun hy ↦ by simpa only [bNormSq_def, star_trivial] using hB.dotProduct_mulVec_pos hy⟩
/-- Vanishing characterization of `bNormSq B y` for a positive-definite matrix `B`. -/
theorem bNormSq_eq_zero_iff {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.PosDef)
    {y : n → ℝ} : bNormSq B y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hy; exact ((bNormSq_pos_iff hB).mpr hy).ne' h
/-- Block-diagonal decomposition of `bNormSq` on a direct-sum vector `Sum.elim z x`. -/
@[simp, grind =] theorem bNormSq_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    (B₁ : Matrix m m ℝ) (B₂ : Matrix n n ℝ) (z : m → ℝ) (x : n → ℝ) :
    bNormSq (Matrix.fromBlocks B₁ 0 0 B₂) (Sum.elim z x) = bNormSq B₁ z + bNormSq B₂ x := by
  have hc1 : Sum.elim z x ∘ Sum.inl = z := rfl
  have hc2 : Sum.elim z x ∘ Sum.inr = x := rfl
  rw [bNormSq_def, Matrix.fromBlocks_mulVec, hc1, hc2]; simp [bNormSq_def]
/-- Specialization of `bNormSq_fromBlocks_diag` to `Matrix.fromBlocks 1 0 0 (ε • 1)`. -/
theorem bNormSq_fromBlocks_one_smul_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (ε : ℝ) (z : m → ℝ) (x : n → ℝ) :
    bNormSq (Matrix.fromBlocks (1 : Matrix m m ℝ) 0 0 (ε • (1 : Matrix n n ℝ))) (Sum.elim z x) =
      z ⬝ᵥ z + ε * (x ⬝ᵥ x) := by simp [bNormSq_fromBlocks_diag]

local instance instNonUnitalCFCMatrixReal {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical infer_instance

/-- Square-root factorization of `bNormSq B y` as `((CFC.sqrt B) *ᵥ y) ⬝ᵥ ((CFC.sqrt B) *ᵥ y)`
for positive-definite `B`. -/
theorem bNormSq_eq_dotProduct_sqrt {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : B.PosDef) (y : n → ℝ) :
    bNormSq B y = ((CFC.sqrt B) *ᵥ y) ⬝ᵥ ((CFC.sqrt B) *ᵥ y) := by
  classical
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  symm
  calc ((CFC.sqrt B) *ᵥ y) ⬝ᵥ ((CFC.sqrt B) *ᵥ y)
      = ((CFC.sqrt B) *ᵥ y) ⬝ᵥ ((CFC.sqrt B)ᵀ *ᵥ y) := by rw [hsymm]
    _ = (((CFC.sqrt B) *ᵥ y) ᵥ* (CFC.sqrt B)ᵀ) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = y ⬝ᵥ ((CFC.sqrt B * CFC.sqrt B) *ᵥ y) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    _ = bNormSq B y := by rw [hsq, bNormSq_def]

/-- Euclidean `L²`-norm squared representation of `bNormSq B y` via `CFC.sqrt B`. -/
theorem bNormSq_eq_norm_sq_sqrt {n : Type*} [Fintype n] {B : Matrix n n ℝ}
    (hB : B.PosDef) (y : n → ℝ) :
    bNormSq B y = ‖WithLp.toLp 2 ((CFC.sqrt B) *ᵥ y)‖ ^ 2 := by
  rw [bNormSq_eq_dotProduct_sqrt hB y, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

end BNormSq

/-! ### 2. Sketch-and-Project Update Operator & Variational Equivalence -/

section SAPUpdate

variable {m n q : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype q]

/-- The Sketch-and-Project symmetric update matrix
`Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ * M`. -/
def sapZ (M : Matrix m n ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ) : Matrix n n ℝ :=
  Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ * M
/-- Definitional formula for `sapZ`. -/
theorem sapZ_def (M : Matrix m n ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ) :
    sapZ M B S = Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ * M := rfl
/-- `sapZ` vanishes when the system matrix `M` is zero. -/
@[simp, grind =] theorem sapZ_zero_left (B : Matrix n n ℝ) (S : Matrix m q ℝ) :
    sapZ (0 : Matrix m n ℝ) B S = 0 := by simp [sapZ_def]
/-- `sapZ` vanishes when the weight matrix `B` is zero. -/
@[simp, grind =] theorem sapZ_zero_mid (M : Matrix m n ℝ) (S : Matrix m q ℝ) :
    sapZ M (0 : Matrix n n ℝ) S = 0 := by simp [sapZ_def]
/-- `sapZ` vanishes when the sketching matrix `S` is zero. -/
@[simp, grind =] theorem sapZ_zero_right (M : Matrix m n ℝ) (B : Matrix n n ℝ) :
    sapZ M B (0 : Matrix m q ℝ) = 0 := by simp [sapZ_def]

/-- Single Sketch-and-Project iteration update
`y - (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) *ᵥ (M *ᵥ y - c)`. -/
def sapStep (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ)
    (y : n → ℝ) : n → ℝ :=
  y - (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) *ᵥ (M *ᵥ y - c)
/-- Definitional formula for `sapStep`. -/
theorem sapStep_def (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ)
    (y : n → ℝ) :
    sapStep M c B S y =
      y - (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) *ᵥ (M *ᵥ y - c) := rfl
/-- With a zero sketching matrix `S = 0`, `sapStep` leaves `y` unchanged. -/
@[simp, grind =] theorem sapStep_zero_sketch (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (y : n → ℝ) : sapStep M c B (0 : Matrix m q ℝ) y = y := by simp [sapStep_def]
/-- Any vector satisfying the sketched equation `(Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c` is a fixed point of
`sapStep M c B S`. -/
theorem sapStep_of_sketched_mulVec_eq {M : Matrix m n ℝ} {c : m → ℝ} (B : Matrix n n ℝ)
    {S : Matrix m q ℝ} {y : n → ℝ} (hy : (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c) :
    sapStep M c B S y = y := by
  have hsub : Sᵀ *ᵥ (M *ᵥ y - c) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hy, sub_self]
  rw [sapStep_def, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero, sub_zero]
/-- Any exact solution `M *ᵥ y = c` is a fixed point of `sapStep M c B S`. -/
theorem sapStep_of_mulVec_eq {M : Matrix m n ℝ} {c : m → ℝ} (B : Matrix n n ℝ)
    (S : Matrix m q ℝ) {y : n → ℝ} (hy : M *ᵥ y = c) :
    sapStep M c B S y = y := by simp [sapStep_def, hy]

/-- Affine decomposition of `sapStep` separating the linear action `B⁻¹ * sapZ M B S` on `y`
from the `y`-independent shift vector. -/
theorem sapStep_eq_sub_inv_sapZ_add (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (S : Matrix m q ℝ) (y : n → ℝ) :
    sapStep M c B S y =
      y - (B⁻¹ * sapZ M B S) *ᵥ y +
        (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) *ᵥ c := by
  have hassoc :
      (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) * M = B⁻¹ * sapZ M B S := by
    simp only [sapZ_def, Matrix.mul_assoc]
  rw [sapStep_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hassoc, sub_sub_eq_add_sub, add_comm,
    add_sub_assoc, add_comm]

/-- Linear error propagation for `sapStep` relative to any solution `M *ᵥ y_star = c`:
`sapStep M c B S y - y_star = (1 - B⁻¹ * sapZ M B S) *ᵥ (y - y_star)`. -/
theorem sapStep_sub_eq_one_sub_inv_sapZ_mulVec {M : Matrix m n ℝ} {c : m → ℝ}
    (B : Matrix n n ℝ) (S : Matrix m q ℝ) (y : n → ℝ) {y_star : n → ℝ}
    (hy_star : M *ᵥ y_star = c) :
    sapStep M c B S y - y_star = (1 - B⁻¹ * sapZ M B S) *ᵥ (y - y_star) := by
  have hassoc :
      (B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) * M = B⁻¹ * sapZ M B S := by
    simp only [sapZ_def, Matrix.mul_assoc]
  rw [sapStep_def, ← hy_star, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hassoc,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_right_comm]

omit [Fintype q] in
/-- Symmetry of the inner sketched Gram matrix `Sᵀ * M * B⁻¹ * Mᵀ * S` when `B` is symmetric. -/
theorem isSymm_sketchedGram {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (Sᵀ * M * B⁻¹ * Mᵀ * S).IsSymm := by
  have hBinv : B⁻¹ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hB.eq]
  rw [Matrix.IsSymm]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hBinv, Matrix.mul_assoc]
omit [Fintype q] in
/-- Hermiticity of the inner sketched Gram matrix `Sᵀ * M * B⁻¹ * Mᵀ * S` when `B` is symmetric. -/
theorem isHermitian_sketchedGram {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (Sᵀ * M * B⁻¹ * Mᵀ * S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sketchedGram hB M S)
/-- When `B` is symmetric, the SAP update matrix `sapZ M B S` is symmetric. -/
theorem isSymm_sapZ {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapZ M B S).IsSymm := by
  let H : Matrix q q ℝ := Sᵀ * M * B⁻¹ * Mᵀ * S
  have hH : Hᵀ = H := (isSymm_sketchedGram hB M S).eq
  have hpinv : H.pinvᵀ = H.pinv := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hH] using
      (Matrix.pinv_conjTranspose H).symm
  rw [Matrix.IsSymm, sapZ_def]
  change (Mᵀ * S * H.pinv * Sᵀ * M)ᵀ = Mᵀ * S * H.pinv * Sᵀ * M
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hpinv, Matrix.mul_assoc]
/-- When `B` is symmetric, the SAP update matrix `sapZ M B S` is Hermitian. -/
theorem isHermitian_sapZ {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapZ M B S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapZ hB M S)
/-- Exact identification of `sapStep M c B S y` with the pseudoinverse matrix-weighted block
Kaczmarz step `Matrix.blockKaczmarzStepPinv B⁻¹ (Sᵀ * M) (Sᵀ *ᵥ c) y`. -/
theorem sapStep_eq_blockKaczmarzStepPinv (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (S : Matrix m q ℝ) (y : n → ℝ) :
    sapStep M c B S y = Matrix.blockKaczmarzStepPinv B⁻¹ (Sᵀ * M) (Sᵀ *ᵥ c) y := by
  rw [sapStep_def, Matrix.blockKaczmarzStepPinv_eq_sub_mulVec_pinv]
  have hC : (Sᵀ * M)ᵀ = Mᵀ * S := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hres : (Sᵀ * M) *ᵥ y - Sᵀ *ᵥ c = Sᵀ *ᵥ (M *ᵥ y - c) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  rw [hC, hres, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
/-- Feasibility of `sapStep`: for positive-definite `B` and any consistent sketched system
`∃ y, (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c`, the update `sapStep M c B S y_k` satisfies the sketched linear
equations `(Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c`. -/
theorem sketched_mulVec_sapStep {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) {S : Matrix m q ℝ} (hcons : ∃ y : n → ℝ, (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c)
    (y_k : n → ℝ) : (Sᵀ * M) *ᵥ sapStep M c B S y_k = Sᵀ *ᵥ c := by
  rw [sapStep_eq_blockKaczmarzStepPinv]
  exact Matrix.mulVec_blockKaczmarzStepPinv hB.inv hcons y_k
/-- Feasibility of `sapStep` when the full linear system `M *ᵥ y = c` is consistent. -/
theorem sketched_mulVec_sapStep_of_consistent {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (hcons : ∃ y : n → ℝ, M *ᵥ y = c) (S : Matrix m q ℝ) (y_k : n → ℝ) :
    (Sᵀ * M) *ᵥ sapStep M c B S y_k = Sᵀ *ᵥ c := by
  obtain ⟨y_star, hy_star⟩ := hcons
  exact sketched_mulVec_sapStep hB ⟨y_star, by rw [← Matrix.mulVec_mulVec, hy_star]⟩ y_k

private lemma inv_inv_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) : (B⁻¹)⁻¹ = B :=
  Matrix.nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)

/-- Variational equivalence of the closed-form SAP update and the constrained `B`-norm projection:
for positive-definite `B` and consistent sketched equations `(Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c`,
`sapStep M c B S y_k` minimizes `bNormSq B (y - y_k)` over `{y | (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c}`. -/
theorem isLeast_bNormSq_sapStep {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) {S : Matrix m q ℝ} (hcons : ∃ y : n → ℝ, (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c)
    (y_k : n → ℝ) :
    IsLeast ((fun y : n → ℝ ↦ bNormSq B (y - y_k)) '' {y | (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c})
      (bNormSq B (sapStep M c B S y_k - y_k)) := by
  have h := Matrix.isLeast_weightedNormSq_sub_blockKaczmarzStepPinv hB.inv (Sᵀ * M) hcons y_k
  dsimp only at h
  simpa only [inv_inv_of_posDef hB, ← bNormSq_def, ← sapStep_eq_blockKaczmarzStepPinv] using h
/-- Uniqueness of the constrained `B`-norm SAP projection: among vectors satisfying
`(Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c`, `sapStep M c B S y_k` is the unique minimizer of
`bNormSq B (y - y_k)`. -/
theorem eq_sapStep_iff_bNormSq_eq {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) {S : Matrix m q ℝ} (y_k : n → ℝ) {y : n → ℝ}
    (hy : (Sᵀ * M) *ᵥ y = Sᵀ *ᵥ c) :
    bNormSq B (y - y_k) = bNormSq B (sapStep M c B S y_k - y_k) ↔
      y = sapStep M c B S y_k := by
  have h := Matrix.eq_blockKaczmarzStepPinv_iff_weightedNormSq_sub_eq hB.inv y_k hy
  dsimp only at h
  simpa only [inv_inv_of_posDef hB, ← bNormSq_def, ← sapStep_eq_blockKaczmarzStepPinv] using h
/-- Exact `B`-norm Pythagorean decomposition for a single SAP step relative to any sketched
solution `(Sᵀ * M) *ᵥ y_star = Sᵀ *ᵥ c`. -/
theorem bNormSq_sub_eq_sapStep_add {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) {S : Matrix m q ℝ} (y_k : n → ℝ) {y_star : n → ℝ}
    (hy_star : (Sᵀ * M) *ᵥ y_star = Sᵀ *ᵥ c) :
    bNormSq B (y_k - y_star) =
      bNormSq B (sapStep M c B S y_k - y_star) +
        bNormSq B (y_k - sapStep M c B S y_k) := by
  have h := Matrix.weightedNormSq_sub_eq_blockKaczmarzStepPinv_add hB.inv (x := y_k) hy_star
  dsimp only at h
  simpa only [inv_inv_of_posDef hB, ← bNormSq_def, ← sapStep_eq_blockKaczmarzStepPinv] using h

end SAPUpdate

/-! ### 3. Normalized Projection Matrix `sapNormalizedProj` and Borel Measurability -/

section SqrtHelpers

private local instance {n : Type*} [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical infer_instance

private lemma isSymm_sqrt {n : Type*} [Fintype n] (B : Matrix n n ℝ) : (CFC.sqrt B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq

private lemma isUnit_sqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.PosDef) : IsUnit (CFC.sqrt B) :=
  hB.isStrictlyPositive.isUnit_cfcSqrt B

private lemma posDef_sqrt_of_posDef {n : Type*} [Fintype n] {B : Matrix n n ℝ} (hB : B.PosDef) :
    (CFC.sqrt B).PosDef := by
  classical
  have hpsd : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hB)
  let R : Matrix n n ℝ := CFC.sqrt (CFC.sqrt B)
  have hRR : R * R = CFC.sqrt B := CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
  have hRsymm : Rᵀ = R := (isSymm_sqrt (CFC.sqrt B)).eq
  have hRdet : IsUnit R.det := isUnit_of_mul_isUnit_left (by rwa [← Matrix.det_mul, hRR])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  rw [star_trivial]
  have hRx_ne : R *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] using congrArg (R⁻¹ *ᵥ ·) h0
  have hquad : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ ((CFC.sqrt B) *ᵥ x) := by
    calc (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = (R *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ x) := by rw [hRsymm]
      _ = ((R *ᵥ x) ᵥ* Rᵀ) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ ((CFC.sqrt B) *ᵥ x) := by
            rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hRR, dotProduct_comm]
  rw [← hquad]; simpa using Matrix.dotProduct_star_self_pos_iff.mpr hRx_ne

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma transpose_inv_sqrt (B : Matrix n n ℝ) :
    ((CFC.sqrt B)⁻¹)ᵀ = (CFC.sqrt B)⁻¹ := by rw [Matrix.transpose_nonsing_inv, (isSymm_sqrt B).eq]

private lemma sqrt_mul_inv_sqrt_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) :
    CFC.sqrt B * (CFC.sqrt B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hB))

private lemma inv_sqrt_mul_sqrt_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * CFC.sqrt B = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrt_of_posDef hB))

private lemma inv_sqrt_mul_self_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]

/-- Congruence by `(CFC.sqrt B)⁻¹` preserves positive definiteness: if `B` and `EZ` are positive
definite, then `(CFC.sqrt B)⁻¹ * EZ * (CFC.sqrt B)⁻¹` is positive definite. -/
theorem posDef_inv_sqrt_mul_sapZ {B EZ : Matrix n n ℝ} (hB : B.PosDef) (hEZ : EZ.PosDef) :
    ((CFC.sqrt B)⁻¹ * EZ * (CFC.sqrt B)⁻¹).PosDef := by
  have hSH : ((CFC.sqrt B)⁻¹)ᴴ = (CFC.sqrt B)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_inv_sqrt]
  have hunit : IsUnit ((CFC.sqrt B)⁻¹) :=
    Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_sqrt_of_posDef hB)
  nth_rw 1 [← hSH]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hEZ

end SqrtHelpers

section NormalizedProj

variable {m n q : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype q]

/-- Normalized SAP projection matrix `(CFC.sqrt B)⁻¹ * sapZ M B S * (CFC.sqrt B)⁻¹`, i.e.,
$\mathbf{B}^{-1/2} \mathbf{Z} \mathbf{B}^{-1/2}$. -/
def sapNormalizedProj (M : Matrix m n ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ) : Matrix n n ℝ :=
  (CFC.sqrt B)⁻¹ * sapZ M B S * (CFC.sqrt B)⁻¹
/-- Definitional formula for `sapNormalizedProj`. -/
theorem sapNormalizedProj_def (M : Matrix m n ℝ) (B : Matrix n n ℝ) (S : Matrix m q ℝ) :
    sapNormalizedProj M B S = (CFC.sqrt B)⁻¹ * sapZ M B S * (CFC.sqrt B)⁻¹ := rfl
/-- `sapNormalizedProj` vanishes on the zero sketch `S = 0`. -/
@[simp, grind =] theorem sapNormalizedProj_zero_sketch (M : Matrix m n ℝ) (B : Matrix n n ℝ) :
    sapNormalizedProj M B (0 : Matrix m q ℝ) = 0 := by simp [sapNormalizedProj_def]
/-- Reconstruction of `sapZ M B S` from `sapNormalizedProj M B S` for positive-definite `B`. -/
theorem sapZ_eq_sqrt_mul_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.PosDef)
    (M : Matrix m n ℝ) (S : Matrix m q ℝ) :
    sapZ M B S = CFC.sqrt B * sapNormalizedProj M B S * CFC.sqrt B := by
  rw [sapNormalizedProj_def]
  calc sapZ M B S
      = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * sapZ M B S * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
          rw [sqrt_mul_inv_sqrt_of_posDef hB, inv_sqrt_mul_sqrt_of_posDef hB]; simp
    _ = CFC.sqrt B * ((CFC.sqrt B)⁻¹ * sapZ M B S * (CFC.sqrt B)⁻¹) * CFC.sqrt B := by
          simp only [Matrix.mul_assoc]
/-- Gram-pseudoinverse factorization `sapNormalizedProj M B S = Gᵀ * (G * Gᵀ).pinv * G` where
`G = Sᵀ * M * (CFC.sqrt B)⁻¹` for positive-definite `B`. -/
theorem sapNormalizedProj_eq_gram_pinv {B : Matrix n n ℝ} (hB : B.PosDef)
    (M : Matrix m n ℝ) (S : Matrix m q ℝ) :
    let G : Matrix q n ℝ := Sᵀ * M * (CFC.sqrt B)⁻¹
    sapNormalizedProj M B S = Gᵀ * (G * Gᵀ).pinv * G := by
  intro G
  have hGT : Gᵀ = (CFC.sqrt B)⁻¹ * Mᵀ * S := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, transpose_inv_sqrt,
      Matrix.mul_assoc]
  have hGG : G * Gᵀ = Sᵀ * M * B⁻¹ * Mᵀ * S := by
    rw [hGT]; simp only [G, Matrix.mul_assoc, ← inv_sqrt_mul_self_of_posDef hB]
  rw [sapNormalizedProj_def, sapZ_def, ← hGG, hGT]; simp only [G, Matrix.mul_assoc]
/-- Orthogonal row-space projection formula
`sapNormalizedProj M B S = (Sᵀ * M * (CFC.sqrt B)⁻¹).pinv * (Sᵀ * M * (CFC.sqrt B)⁻¹)` for
positive-definite `B`. -/
theorem sapNormalizedProj_eq_pinv_mul {B : Matrix n n ℝ} (hB : B.PosDef)
    (M : Matrix m n ℝ) (S : Matrix m q ℝ) :
    sapNormalizedProj M B S =
      (Sᵀ * M * (CFC.sqrt B)⁻¹).pinv * (Sᵀ * M * (CFC.sqrt B)⁻¹) := by
  let G : Matrix q n ℝ := Sᵀ * M * (CFC.sqrt B)⁻¹
  have h1 : Gᵀ * (G * Gᵀ).pinv * G = Gᵀ * Gᵀ.pinv := by
    simpa only [Matrix.transpose_transpose] using
      Matrix.mul_pinv_transpose_mul_self_mul_transpose Gᵀ
  have h2 : Gᵀ.pinv = G.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose G
  have h3 : (G.pinv * G)ᵀ = G.pinv * G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_pinv_mul G).eq
  calc sapNormalizedProj M B S
      = Gᵀ * (G * Gᵀ).pinv * G := sapNormalizedProj_eq_gram_pinv hB M S
    _ = Gᵀ * G.pinvᵀ := by rw [h1, h2]
    _ = (G.pinv * G)ᵀ := (Matrix.transpose_mul G.pinv G).symm
    _ = G.pinv * G := h3
/-- Symmetry of `sapNormalizedProj M B S` when `B` is symmetric. -/
theorem isSymm_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapNormalizedProj M B S).IsSymm := by
  rw [Matrix.IsSymm, sapNormalizedProj_def]
  simp only [Matrix.transpose_mul, transpose_inv_sqrt, (isSymm_sapZ hB M S).eq, Matrix.mul_assoc]
/-- Hermiticity of `sapNormalizedProj M B S` when `B` is symmetric. -/
theorem isHermitian_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapNormalizedProj M B S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_sapNormalizedProj hB M S)
/-- Idempotence `P * P = P` of `sapNormalizedProj M B S` for positive-definite `B`. -/
theorem sapNormalizedProj_mul_self {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) :
    sapNormalizedProj M B S * sapNormalizedProj M B S = sapNormalizedProj M B S := by
  let G : Matrix q n ℝ := Sᵀ * M * (CFC.sqrt B)⁻¹
  rw [sapNormalizedProj_eq_pinv_mul hB M S]
  calc (G.pinv * G) * (G.pinv * G)
      = (G.pinv * G * G.pinv) * G := by simp only [Matrix.mul_assoc]
    _ = G.pinv * G := by rw [Matrix.pinv_mul_self_mul_pinv]
/-- Positive semidefiniteness of `sapNormalizedProj M B S` for positive-definite `B`. -/
theorem posSemidef_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapNormalizedProj M B S).PosSemidef := by
  set P := sapNormalizedProj M B S
  have hPP : Pᴴ * P = P := by
    rw [(isHermitian_sapNormalizedProj hB.isHermitian.isSymm M S).eq,
      sapNormalizedProj_mul_self hB M S]
  rw [← hPP]; exact Matrix.posSemidef_conjTranspose_mul_self P
/-- Positive semidefiniteness of the complementary projector `1 - sapNormalizedProj M B S` for
positive-definite `B`. -/
theorem posSemidef_one_sub_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.PosDef)
    (M : Matrix m n ℝ) (S : Matrix m q ℝ) : (1 - sapNormalizedProj M B S).PosSemidef := by
  set Q : Matrix n n ℝ := 1 - sapNormalizedProj M B S
  have hQH : Qᴴ = Q := (Matrix.isHermitian_one.sub
    (isHermitian_sapNormalizedProj hB.isHermitian.isSymm M S)).eq
  have hQQ : Qᴴ * Q = Q := by
    rw [hQH]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
      sapNormalizedProj_mul_self hB M S, sub_self, sub_zero]
  rw [← hQQ]; exact Matrix.posSemidef_conjTranspose_mul_self Q
/-- Positive semidefiniteness of `sapZ M B S` for positive-definite `B`. -/
theorem posSemidef_sapZ {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : (sapZ M B S).PosSemidef := by
  have hSH : (CFC.sqrt B)ᴴ = CFC.sqrt B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_sqrt B).eq]
  rw [sapZ_eq_sqrt_mul_sapNormalizedProj hB M S]; nth_rw 1 [← hSH]
  exact (posSemidef_sapNormalizedProj hB M S).conjTranspose_mul_mul_same (CFC.sqrt B)

/-- Exact normalized error recurrence: for positive-definite `B` and `M *ᵥ y_star = c`,
`(CFC.sqrt B) *ᵥ (sapStep M c B S y - y_star) =
  (1 - sapNormalizedProj M B S) *ᵥ ((CFC.sqrt B) *ᵥ (y - y_star))`. -/
theorem sqrt_mulVec_sapStep_sub {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (S : Matrix m q ℝ) (y : n → ℝ) {y_star : n → ℝ}
    (hy_star : M *ᵥ y_star = c) :
    (CFC.sqrt B) *ᵥ (sapStep M c B S y - y_star) =
      (1 - sapNormalizedProj M B S) *ᵥ ((CFC.sqrt B) *ᵥ (y - y_star)) := by
  rw [sapStep_sub_eq_one_sub_inv_sapZ_mulVec B S y hy_star, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sapNormalizedProj_def,
    ← inv_sqrt_mul_self_of_posDef hB]
  calc CFC.sqrt B - CFC.sqrt B * ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ * sapZ M B S)
      = CFC.sqrt B - (CFC.sqrt B * (CFC.sqrt B)⁻¹) * (CFC.sqrt B)⁻¹ * sapZ M B S * 1 := by
          simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = CFC.sqrt B - (CFC.sqrt B)⁻¹ * sapZ M B S * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
          rw [sqrt_mul_inv_sqrt_of_posDef hB, inv_sqrt_mul_sqrt_of_posDef hB, Matrix.one_mul]
    _ = CFC.sqrt B - (CFC.sqrt B)⁻¹ * sapZ M B S * (CFC.sqrt B)⁻¹ * CFC.sqrt B := by
          simp only [Matrix.mul_assoc]

/-- Exact one-step `B`-norm squared identity for `sapStep` relative to any solution
`M *ᵥ y_star = c`. -/
theorem bNormSq_sapStep_sub {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (S : Matrix m q ℝ) (y : n → ℝ) {y_star : n → ℝ}
    (hy_star : M *ᵥ y_star = c) :
    bNormSq B (sapStep M c B S y - y_star) =
      bNormSq B (y - y_star) -
        ((CFC.sqrt B) *ᵥ (y - y_star)) ⬝ᵥ
          (sapNormalizedProj M B S *ᵥ ((CFC.sqrt B) *ᵥ (y - y_star))) := by
  let u : n → ℝ := (CFC.sqrt B) *ᵥ (y - y_star)
  let P : Matrix n n ℝ := sapNormalizedProj M B S
  let Q : Matrix n n ℝ := 1 - P
  have hQsymm : Qᵀ = Q := by
    simp [Q, P, (isSymm_sapNormalizedProj hB.isHermitian.isSymm M S).eq]
  have hQQ : Q * Q = Q := by
    simp [Q, P, Matrix.sub_mul, Matrix.mul_sub, sapNormalizedProj_mul_self hB M S]
  rw [bNormSq_eq_dotProduct_sqrt hB (sapStep M c B S y - y_star),
    bNormSq_eq_dotProduct_sqrt hB (y - y_star), sqrt_mulVec_sapStep_sub hB S y hy_star]
  change (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u - u ⬝ᵥ (P *ᵥ u)
  calc (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) := by rw [hQsymm]
    _ = (Q *ᵥ (Q *ᵥ u)) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (Q *ᵥ u) := by rw [Matrix.mulVec_mulVec, hQQ, dotProduct_comm]
    _ = u ⬝ᵥ u - u ⬝ᵥ (P *ᵥ u) := by simp [Q, Matrix.sub_mulVec, dotProduct_sub]

/-- Deterministic one-step `B`-norm contraction for `sapStep`. -/
theorem bNormSq_sapStep_sub_le {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (S : Matrix m q ℝ) (y : n → ℝ) {y_star : n → ℝ}
    (hy_star : M *ᵥ y_star = c) :
    bNormSq B (sapStep M c B S y - y_star) ≤ bNormSq B (y - y_star) := by
  rw [bNormSq_sapStep_sub hB S y hy_star]
  have hnn : 0 ≤ ((CFC.sqrt B) *ᵥ (y - y_star)) ⬝ᵥ
      (sapNormalizedProj M B S *ᵥ ((CFC.sqrt B) *ᵥ (y - y_star))) := by
    simpa only [star_trivial] using
      (posSemidef_sapNormalizedProj hB M S).dotProduct_mulVec_nonneg ((CFC.sqrt B) *ᵥ (y - y_star))
  linarith

/-- Uniform Euclidean operator-norm bound `‖sapNormalizedProj M B S‖ ≤ 1` for positive-definite
`B` and arbitrary sketching matrices `S`. -/
theorem norm_sapNormalizedProj_le_one {B : Matrix n n ℝ} (hB : B.PosDef)
    (M : Matrix m n ℝ) (S : Matrix m q ℝ) : ‖sapNormalizedProj M B S‖ ≤ 1 := by
  let P := sapNormalizedProj M B S
  have hPsymm : Pᵀ = P := (isSymm_sapNormalizedProj hB.isHermitian.isSymm M S).eq
  have hPP : P * P = P := sapNormalizedProj_mul_self hB M S
  have h1P : (1 - P).PosSemidef := posSemidef_one_sub_sapNormalizedProj hB M S
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; let v : n → ℝ := x.ofLp
  have hPv_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : n, ‖(P *ᵥ v) i‖ ^ 2 = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    change ∑ i : n, ‖(P *ᵥ v) i‖ ^ 2 = v ⬝ᵥ (P *ᵥ v)
    calc ∑ i : n, ‖(P *ᵥ v) i‖ ^ 2 = (P *ᵥ v) ⬝ᵥ (Pᵀ *ᵥ v) := by rw [hsum, hPsymm]
      _ = (P *ᵥ (P *ᵥ v)) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (P *ᵥ v) := by rw [Matrix.mulVec_mulVec, hPP, dotProduct_comm]
  have hv_sq : ‖x‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
  have hle : v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
    have h0 := h1P.dotProduct_mulVec_nonneg v
    rwa [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at h0
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) P x), norm_nonneg x, hPv_sq, hv_sq, hle]

/-- Uniform Euclidean operator-norm bound `‖sapZ M B S‖ ≤ ‖CFC.sqrt B‖ ^ 2` for positive-definite
`B` and arbitrary sketching matrices `S`. -/
theorem norm_sapZ_le {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    (S : Matrix m q ℝ) : ‖sapZ M B S‖ ≤ ‖CFC.sqrt B‖ ^ 2 := by
  rw [sapZ_eq_sqrt_mul_sapNormalizedProj hB M S, sq]
  calc ‖CFC.sqrt B * sapNormalizedProj M B S * CFC.sqrt B‖
      ≤ ‖CFC.sqrt B * sapNormalizedProj M B S‖ * ‖CFC.sqrt B‖ := norm_mul_le _ _
    _ ≤ (‖CFC.sqrt B‖ * ‖sapNormalizedProj M B S‖) * ‖CFC.sqrt B‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (‖CFC.sqrt B‖ * 1) * ‖CFC.sqrt B‖ := by
          gcongr; exact norm_sapNormalizedProj_le_one hB M S
    _ = ‖CFC.sqrt B‖ * ‖CFC.sqrt B‖ := by ring

private lemma measurable_matrix_mul {α r s t : Type*} [MeasurableSpace α] [Fintype s]
    {f : α → Matrix r s ℝ} {g : α → Matrix s t ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a * g a) :=
  Measurable.of_eval_matrix _ fun i k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ hf.eval_matrix.mul hg.eval_matrix

/-- Global Borel measurability of `(S ↦ (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv)` when `B` is symmetric. -/
theorem measurable_pinv_sketchedGram {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ) :
    Measurable (fun S : Matrix m q ℝ ↦ (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv) := by
  classical
  have heq : (fun S : Matrix m q ℝ ↦ (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv) =
      Matrix.hermitianPseudoInverse ∘ (fun S : Matrix m q ℝ ↦ Sᵀ * M * B⁻¹ * Mᵀ * S) := by
    funext S; let H : Matrix q q ℝ := Sᵀ * M * B⁻¹ * Mᵀ * S
    exact Matrix.eq_hermitianPseudoInverse_of_penrose (isHermitian_sketchedGram hB M S)
      (Matrix.mul_pinv_mul_self H) (Matrix.pinv_mul_self_mul_pinv H)
      (Matrix.isHermitian_mul_pinv H) (Matrix.isHermitian_pinv_mul H)
  let K : Matrix m m ℝ := M * B⁻¹ * Mᵀ
  have hST : Measurable (fun S : Matrix m q ℝ ↦ Sᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.eval_matrix
  have hgram : Measurable (fun S : Matrix m q ℝ ↦ Sᵀ * M * B⁻¹ * Mᵀ * S) := by
    have hK : (fun S : Matrix m q ℝ ↦ Sᵀ * M * B⁻¹ * Mᵀ * S) = fun S ↦ (Sᵀ * K) * S := by
      funext S; simp only [K, Matrix.mul_assoc]
    rw [hK]
    exact measurable_matrix_mul
      (measurable_matrix_mul hST (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ K))
      measurable_id
  rw [heq]; exact Matrix.measurable_hermitianPseudoInverse.comp hgram

/-- Global Borel measurability of `sapZ M B` with respect to `S : Matrix m q ℝ` when `B` is
symmetric. -/
theorem measurable_sapZ {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ) :
    Measurable (sapZ M B : Matrix m q ℝ → Matrix n n ℝ) := by
  have hL : Measurable (fun S : Matrix m q ℝ ↦ Mᵀ * S) :=
    measurable_matrix_mul (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ Mᵀ) measurable_id
  have hR : Measurable (fun S : Matrix m q ℝ ↦ Sᵀ * M) :=
    measurable_matrix_mul (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.eval_matrix)
      (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ M)
  have heq : (sapZ M B : Matrix m q ℝ → Matrix n n ℝ) =
      fun S ↦ ((Mᵀ * S) * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv) * (Sᵀ * M) := by
    funext S; simp only [sapZ_def, Matrix.mul_assoc]
  rw [heq]
  exact measurable_matrix_mul (measurable_matrix_mul hL (measurable_pinv_sketchedGram hB M)) hR

/-- Global Borel measurability of `sapNormalizedProj M B` with respect to `S : Matrix m q ℝ` when
`B` is symmetric. -/
theorem measurable_sapNormalizedProj {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ) :
    Measurable (sapNormalizedProj M B : Matrix m q ℝ → Matrix n n ℝ) :=
  measurable_matrix_mul
    (measurable_matrix_mul
      (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ (CFC.sqrt B)⁻¹)
      (measurable_sapZ hB M))
    (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ (CFC.sqrt B)⁻¹)

/-- Joint Borel measurability of `sapStep M c B` in `(S, y)` when `B` is symmetric. -/
theorem measurable_sapStep {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ) (c : m → ℝ) :
    Measurable (fun p : Matrix m q ℝ × (n → ℝ) ↦ sapStep M c B p.1 p.2) := by
  have hST : Measurable (fun S : Matrix m q ℝ ↦ Sᵀ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_id.eval_matrix
  have hL : Measurable (fun S : Matrix m q ℝ ↦ B⁻¹ * Mᵀ * S) :=
    measurable_matrix_mul (measurable_const : Measurable fun _ : Matrix m q ℝ ↦ B⁻¹ * Mᵀ)
      measurable_id
  have hgain : Measurable (fun S : Matrix m q ℝ ↦
      B⁻¹ * Mᵀ * S * (Sᵀ * M * B⁻¹ * Mᵀ * S).pinv * Sᵀ) :=
    measurable_matrix_mul (measurable_matrix_mul hL (measurable_pinv_sketchedGram hB M)) hST
  have hK := hgain.comp (measurable_fst : Measurable (Prod.fst : Matrix m q ℝ × (n → ℝ) → _))
  have hsnd : Measurable (Prod.snd : Matrix m q ℝ × (n → ℝ) → n → ℝ) := measurable_snd
  have hres : Measurable (fun p : Matrix m q ℝ × (n → ℝ) ↦ M *ᵥ p.2 - c) :=
    Measurable.of_eval fun i ↦ by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum (Finset.univ : Finset n) fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hsnd)).sub measurable_const
  refine Measurable.of_eval fun i ↦ ?_
  simp only [sapStep_def, Pi.sub_apply, Matrix.mulVec, dotProduct]
  exact ((measurable_pi_apply i).comp hsnd).sub
    (Finset.measurable_sum (Finset.univ : Finset m) fun k _ ↦
      hK.eval_matrix.mul ((measurable_pi_apply k).comp hres))

/-- On any finite measure space, `ω ↦ sapNormalizedProj M B (S ω)` is automatically Bochner
integrable whenever `B` is positive definite and `S` is measurable. -/
theorem integrable_sapNormalizedProj {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    {S : Ω → Matrix m q ℝ} (hS : Measurable S) :
    Integrable (fun ω ↦ sapNormalizedProj M B (S ω)) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_sapNormalizedProj hB.isHermitian.isSymm M).comp hS).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ norm_sapNormalizedProj_le_one hB M (S ω))

/-- On any finite measure space, `ω ↦ sapZ M B (S ω)` is automatically Bochner integrable whenever
`B` is positive definite and `S` is measurable. -/
theorem integrable_sapZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ)
    {S : Ω → Matrix m q ℝ} (hS : Measurable S) :
    Integrable (fun ω ↦ sapZ M B (S ω)) μ :=
  (integrable_const (‖CFC.sqrt B‖ ^ 2)).mono'
    ((measurable_sapZ hB.isHermitian.isSymm M).comp hS).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ norm_sapZ_le hB M (S ω))

end NormalizedProj

/-! ### 4. Smallest Positive Eigenvalue (`minPosEigenvalue`) and Spectral Invariances -/

section MinPosEigenvalue

/-- Smallest positive real spectral value `sInf {μ ∈ spectrum ℝ W | 0 < μ}` of a square real
matrix `W` (`0` when `W` has no positive real eigenvalues). -/
def minPosEigenvalue {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℝ) : ℝ :=
  sInf {μ ∈ spectrum ℝ W | 0 < μ}
/-- Definitional formula for `minPosEigenvalue`. -/
theorem minPosEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℝ) :
    minPosEigenvalue W = sInf {μ ∈ spectrum ℝ W | 0 < μ} := rfl

private lemma pos_spectrum_zero_eq_empty {n : Type*} [Fintype n] [DecidableEq n] :
    {μ ∈ spectrum ℝ (0 : Matrix n n ℝ) | 0 < μ} = ∅ := by
  ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hmem hpos; rw [spectrum.mem_iff, sub_zero] at hmem
  exact hmem ((isUnit_iff_ne_zero.mpr hpos.ne').map (algebraMap ℝ (Matrix n n ℝ)))

/-- The smallest positive eigenvalue of the zero matrix is `0`. -/
@[simp, grind =] theorem minPosEigenvalue_zero {n : Type*} [Fintype n] [DecidableEq n] :
    minPosEigenvalue (0 : Matrix n n ℝ) = 0 := by
  rw [minPosEigenvalue_def, pos_spectrum_zero_eq_empty, Real.sInf_empty]
/-- On an empty index type, `minPosEigenvalue W = 0`. -/
@[simp, grind =] theorem minPosEigenvalue_of_isEmpty {n : Type*} [Fintype n] [DecidableEq n]
    [IsEmpty n] (W : Matrix n n ℝ) : minPosEigenvalue W = 0 := by
  rw [Subsingleton.elim W 0, minPosEigenvalue_zero]
/-- `minPosEigenvalue W` is always nonnegative. -/
theorem minPosEigenvalue_nonneg {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℝ) :
    0 ≤ minPosEigenvalue W := Real.sInf_nonneg fun _ hμ ↦ hμ.2.le

private lemma isLeast_csInf_of_finite_nonempty {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    IsLeast S (sInf S) := by
  have hleast : IsLeast (hfin.toFinset : Set ℝ)
      (hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)) := Finset.isLeast_min' _ _
  rw [hfin.coe_toFinset] at hleast; rwa [← hleast.csInf_eq] at hleast

/-- For a nonzero positive-semidefinite matrix `W`, `minPosEigenvalue W` is the least element of
`{μ ∈ spectrum ℝ W | 0 < μ}`. -/
theorem isLeast_minPosEigenvalue {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) (hW0 : W ≠ 0) :
    IsLeast {μ ∈ spectrum ℝ W | 0 < μ} (minPosEigenvalue W) := by
  have hfin : {μ ∈ spectrum ℝ W | 0 < μ}.Finite := by
    rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).subset fun _ h ↦ h.1
  have hne : {μ ∈ spectrum ℝ W | 0 < μ}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hW0 (hW.isHermitian.eigenvalues_eq_zero_iff.mp ?_)
    ext i; by_contra hi
    have hpos : 0 < hW.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hW.eigenvalues_nonneg i) (Ne.symm hi)
    have hmem : hW.isHermitian.eigenvalues i ∈ {μ ∈ spectrum ℝ W | 0 < μ} := by
      rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues]; exact ⟨⟨i, rfl⟩, hpos⟩
    rw [hemp] at hmem; exact hmem
  exact isLeast_csInf_of_finite_nonempty hfin hne

/-- For a positive-semidefinite matrix `W`, `0 < minPosEigenvalue W` holds if and only if
`W ≠ 0`. -/
theorem minPosEigenvalue_pos_iff {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) : 0 < minPosEigenvalue W ↔ W ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun hW0 ↦ (isLeast_minPosEigenvalue hW hW0).1.2⟩
/-- For a positive-semidefinite matrix `W`, `minPosEigenvalue W = 0` holds if and only if
`W = 0`. -/
theorem minPosEigenvalue_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) : minPosEigenvalue W = 0 ↔ W = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne; exact ((minPosEigenvalue_pos_iff hW).mpr hne).ne' h

/-- If `W` and `1 - W` are both positive semidefinite, then `minPosEigenvalue W ≤ 1`. -/
theorem minPosEigenvalue_le_one_of_one_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) (h1W : (1 - W).PosSemidef) :
    minPosEigenvalue W ≤ 1 := by
  rcases eq_or_ne W 0 with rfl | hW0
  · simp
  · have hmem := (isLeast_minPosEigenvalue hW hW0).1.1
    rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    let v := hW.isHermitian.eigenvectorBasis i
    have hv_eig : W *ᵥ v.ofLp = hW.isHermitian.eigenvalues i • v.ofLp :=
      hW.isHermitian.mulVec_eigenvectorBasis i
    have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hW.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1; simpa [dotProduct, Real.norm_eq_abs, sq] using h1
    have h0 := h1W.dotProduct_mulVec_nonneg v.ofLp
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_eig,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one, hi] at h0
    linarith

/-- On a nonempty finite index type, `minPosEigenvalue W` agrees with
`hWp.isHermitian.minEigenvalue` whenever `W` is positive definite. -/
theorem minPosEigenvalue_eq_minEigenvalue_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {W : Matrix n n ℝ} (hWp : W.PosDef) :
    minPosEigenvalue W = hWp.isHermitian.minEigenvalue := by
  have hleast := hWp.isHermitian.isLeast_spectrum_real_minEigenvalue
  have hset : {μ ∈ spectrum ℝ W | 0 < μ} = spectrum ℝ W := by
    ext μ; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hWp.minEigenvalue_pos.trans_le (hleast.2 h)⟩⟩
  rw [minPosEigenvalue_def, hset, hleast.csInf_eq]

/-- **Subspace Rayleigh coercivity (`EuclideanSpace` form)**: for a positive-semidefinite matrix
`W` and any `v ∈ (LinearMap.ker W.toEuclideanLin)ᗮ`,
`minPosEigenvalue W * ‖v‖ ^ 2 ≤ ⟪v, W.toEuclideanLin v⟫_ℝ`. -/
theorem minPosEigenvalue_mul_norm_sq_le_of_mem_orthogonal_ker {n : Type*} [Fintype n]
    [DecidableEq n] {W : Matrix n n ℝ} (hW : W.PosSemidef) {v : EuclideanSpace ℝ n}
    (hv : v ∈ (LinearMap.ker W.toEuclideanLin)ᗮ) :
    minPosEigenvalue W * ‖v‖ ^ 2 ≤ ⟪v, W.toEuclideanLin v⟫_ℝ := by
  rcases eq_or_ne W 0 with rfl | hW0
  · simp
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hsym : ⟪v, W.toEuclideanLin v⟫_ℝ = RCLike.re ⟪W.toEuclideanLin v, v⟫_ℝ := by
      simp [real_inner_comm]
    have hsum : ∑ i : Fin (Fintype.card n), ‖b.repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right v
    rw [hsym, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v, ← hsum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change minPosEigenvalue W * ‖b.repr v i‖ ^ 2 ≤
      hW.isHermitian.eigenvalues₀ i * ‖b.repr v i‖ ^ 2
    rcases eq_or_lt_of_le (Matrix.PosSemidef.eigenvalues₀_nonneg hW i) with hzero | hpos
    · have hker : b i ∈ LinearMap.ker W.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace i
        change W.toEuclideanLin (b i) = 0; rw [heig]
        change (hW.isHermitian.eigenvalues₀ i : ℝ) • b i = 0
        have hz : hW.isHermitian.eigenvalues₀ i = 0 := hzero.symm
        rw [hz, zero_smul]
      have hrepr : b.repr v i = 0 := by
        rw [b.repr_apply_apply, (Submodule.mem_orthogonal _ _).mp hv (b i) hker]
      simp [hrepr]
    · have hmem : hW.isHermitian.eigenvalues₀ i ∈ {μ ∈ spectrum ℝ W | 0 < μ} := by
        rw [hW.isHermitian.spectrum_real_eq_range_eigenvalues]
        exact ⟨⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i,
          Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hW.isHermitian i⟩, hpos⟩
      exact mul_le_mul_of_nonneg_right ((isLeast_minPosEigenvalue hW hW0).2 hmem) (sq_nonneg _)

/-- **Subspace Rayleigh coercivity (`dotProduct` form)**: for a positive-semidefinite matrix `W`
and `u : n → ℝ` orthogonal to `ker W` (`∀ z, W *ᵥ z = 0 → z ⬝ᵥ u = 0`),
`minPosEigenvalue W * (u ⬝ᵥ u) ≤ u ⬝ᵥ (W *ᵥ u)`. -/
theorem minPosEigenvalue_mul_dotProduct_le {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) {u : n → ℝ}
    (hu : ∀ z : n → ℝ, W *ᵥ z = 0 → z ⬝ᵥ u = 0) :
    minPosEigenvalue W * (u ⬝ᵥ u) ≤ u ⬝ᵥ (W *ᵥ u) := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 u
  have hv : v ∈ (LinearMap.ker W.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw; rw [LinearMap.mem_ker] at hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hu w.ofLp (by simpa using congrArg WithLp.ofLp hw)
  have hnorm : ‖v‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
  have hinner : ⟪v, W.toEuclideanLin v⟫_ℝ = u ⬝ᵥ (W *ᵥ u) := Matrix.inner_toEuclideanCLM W v v
  have h := minPosEigenvalue_mul_norm_sq_le_of_mem_orthogonal_ker hW hv
  rwa [hnorm, hinner] at h

/-- Orthogonal conjugation preserves the real spectrum: if `Q * Qᵀ = 1` and `Qᵀ * Q = 1`, then
`spectrum ℝ (Q * W * Qᵀ) = spectrum ℝ W`. -/
theorem spectrum_conj_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQQ' : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1) (W : Matrix n n ℝ) :
    spectrum ℝ (Q * W * Qᵀ) = spectrum ℝ W := by
  let conjEquiv : Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ Q * X * Qᵀ
      invFun := fun Y ↦ Qᵀ * Y * Q
      left_inv := fun X ↦ by
        calc Qᵀ * (Q * X * Qᵀ) * Q = (Qᵀ * Q) * X * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hQ'Q, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        calc Q * (Qᵀ * Y * Q) * Qᵀ = (Q * Qᵀ) * Y * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hQQ', Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun X Y ↦ by
        calc Q * (X * Y) * Qᵀ = Q * X * (Qᵀ * Q) * Y * Qᵀ := by
              rw [hQ'Q]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (Q * X * Qᵀ) * (Q * Y * Qᵀ) := by simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hQQ'] }
  exact AlgEquiv.spectrum_eq conjEquiv W

/-- Orthogonal conjugation preserves `minPosEigenvalue`. -/
theorem minPosEigenvalue_conj_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQQ' : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1) (W : Matrix n n ℝ) :
    minPosEigenvalue (Q * W * Qᵀ) = minPosEigenvalue W := by
  simp only [minPosEigenvalue_def, spectrum_conj_of_orthogonal hQQ' hQ'Q W]
/-- Simultaneous row/column reindexing along an equivalence `e : n ≃ n'` preserves the real
spectrum. -/
theorem spectrum_reindex {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e : n ≃ n') (W : Matrix n n ℝ) :
    spectrum ℝ (Matrix.reindex e e W) = spectrum ℝ W :=
  AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℝ ℝ e) W
/-- Simultaneous row/column reindexing along an equivalence `e : n ≃ n'` preserves
`minPosEigenvalue`. -/
theorem minPosEigenvalue_reindex {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (e : n ≃ n') (W : Matrix n n ℝ) :
    minPosEigenvalue (Matrix.reindex e e W) = minPosEigenvalue W := by
  simp only [minPosEigenvalue_def, spectrum_reindex e W]
/-- The real spectrum of a block-diagonal matrix `Matrix.fromBlocks A 0 0 B` is the union of
`spectrum ℝ A` and `spectrum ℝ B`. -/
theorem spectrum_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    spectrum ℝ (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B) =
      spectrum ℝ A ∪ spectrum ℝ B := by
  ext μ; simp only [spectrum.mem_iff, Set.mem_union]
  have hshift :
      algebraMap ℝ (Matrix (m ⊕ n) (m ⊕ n) ℝ) μ -
          Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B =
        Matrix.fromBlocks (algebraMap ℝ (Matrix m m ℝ) μ - A) 0 0
          (algebraMap ℝ (Matrix n n ℝ) μ - B) := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hshift, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det, not_and_or]
/-- For nonzero positive-semidefinite blocks `A` and `B`,
`minPosEigenvalue (Matrix.fromBlocks A 0 0 B) = min (minPosEigenvalue A) (minPosEigenvalue B)`. -/
theorem minPosEigenvalue_fromBlocks_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    minPosEigenvalue (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B) =
      min (minPosEigenvalue A) (minPosEigenvalue B) := by
  have hset :
      {μ ∈ spectrum ℝ (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) B) | 0 < μ} =
        {μ ∈ spectrum ℝ A | 0 < μ} ∪ {μ ∈ spectrum ℝ B | 0 < μ} := by
    ext μ; simp [spectrum_fromBlocks_zero, and_or_right]
  rw [minPosEigenvalue_def, hset,
    ((isLeast_minPosEigenvalue hA hA0).union (isLeast_minPosEigenvalue hB hB0)).csInf_eq]
/-- Appending a zero lower-right block leaves `minPosEigenvalue` unchanged. -/
@[simp, grind =] theorem minPosEigenvalue_fromBlocks_zero_right {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) :
    minPosEigenvalue (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ)
      (0 : Matrix n n ℝ)) = minPosEigenvalue A := by
  have hset :
      {μ ∈ spectrum ℝ (Matrix.fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ)
          (0 : Matrix n n ℝ)) | 0 < μ} = {μ ∈ spectrum ℝ A | 0 < μ} := by
    ext μ; simp only [spectrum_fromBlocks_zero, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun ⟨hor, hpos⟩ ↦ ⟨hor.resolve_right fun h0 ↦ ?_, hpos⟩,
      fun ⟨hA, hpos⟩ ↦ ⟨Or.inl hA, hpos⟩⟩
    have hmem : μ ∈ {x ∈ spectrum ℝ (0 : Matrix n n ℝ) | 0 < x} := ⟨h0, hpos⟩
    rwa [pos_spectrum_zero_eq_empty] at hmem
  rw [minPosEigenvalue_def, minPosEigenvalue_def, hset]
/-- Prepending a zero upper-left block leaves `minPosEigenvalue` unchanged. -/
@[simp, grind =] theorem minPosEigenvalue_fromBlocks_zero_left {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    minPosEigenvalue (Matrix.fromBlocks (0 : Matrix m m ℝ) (0 : Matrix m n ℝ)
      (0 : Matrix n m ℝ) B) = minPosEigenvalue B := by
  have hset :
      {μ ∈ spectrum ℝ (Matrix.fromBlocks (0 : Matrix m m ℝ) (0 : Matrix m n ℝ)
          (0 : Matrix n m ℝ) B) | 0 < μ} = {μ ∈ spectrum ℝ B | 0 < μ} := by
    ext μ; simp only [spectrum_fromBlocks_zero, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun ⟨hor, hpos⟩ ↦ ⟨hor.resolve_left fun h0 ↦ ?_, hpos⟩,
      fun ⟨hB, hpos⟩ ↦ ⟨Or.inr hB, hpos⟩⟩
    have hmem : μ ∈ {x ∈ spectrum ℝ (0 : Matrix m m ℝ) | 0 < x} := ⟨h0, hpos⟩
    rwa [pos_spectrum_zero_eq_empty] at hmem
  rw [minPosEigenvalue_def, minPosEigenvalue_def, hset]

/-- Nonnegative homogeneity of `minPosEigenvalue`: for `0 ≤ c`,
`minPosEigenvalue (c • W) = c * minPosEigenvalue W`. -/
theorem minPosEigenvalue_smul {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : 0 ≤ c)
    (W : Matrix n n ℝ) : minPosEigenvalue (c • W) = c * minPosEigenvalue W := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · let S : Set ℝ := {μ ∈ spectrum ℝ W | 0 < μ}
    have hset : {μ ∈ spectrum ℝ (c • W) | 0 < μ} = (fun x ↦ c * x) '' S := by
      ext μ; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hmem, hpos⟩
        refine ⟨c⁻¹ * μ, ⟨?_, mul_pos (inv_pos.mpr hc_pos) hpos⟩, mul_inv_cancel_left₀ hc_pos.ne' μ⟩
        rw [spectrum.mem_iff] at hmem ⊢; intro hu; apply hmem
        have hsmul : algebraMap ℝ (Matrix n n ℝ) μ - c • W =
            algebraMap ℝ (Matrix n n ℝ) c * (algebraMap ℝ (Matrix n n ℝ) (c⁻¹ * μ) - W) := by
          simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
            mul_inv_cancel_left₀ hc_pos.ne']
        rw [hsmul]
        exact IsUnit.mul ((isUnit_iff_ne_zero.mpr hc_pos.ne').map (algebraMap ℝ (Matrix n n ℝ))) hu
      · rintro ⟨x, ⟨hx, hx_pos⟩, rfl⟩
        refine ⟨?_, mul_pos hc_pos hx_pos⟩
        rw [spectrum.mem_iff] at hx ⊢; intro hu; apply hx
        have hsmul : algebraMap ℝ (Matrix n n ℝ) x - W =
            algebraMap ℝ (Matrix n n ℝ) c⁻¹ *
              (algebraMap ℝ (Matrix n n ℝ) (c * x) - c • W) := by
          simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, ← mul_assoc,
            inv_mul_cancel₀ hc_pos.ne']
        rw [hsmul]
        exact IsUnit.mul
          ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc_pos.ne')).map (algebraMap ℝ (Matrix n n ℝ))) hu
    rw [minPosEigenvalue_def, minPosEigenvalue_def, hset]
    change sInf ((fun x ↦ c * x) '' S) = c * sInf S
    rcases S.eq_empty_or_nonempty with hS0 | hne
    · rw [hS0]; simp
    · have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.2.le⟩
      have hbdd' : BddBelow ((fun x ↦ c * x) '' S) := by
        refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg hc_pos.le hx.2.le
      refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
      · have h2 := le_csInf hne fun x hx ↦ by
          have h1 : sInf ((fun y ↦ c * y) '' S) ≤ c * x := csInf_le hbdd' ⟨x, hx, rfl⟩
          calc c⁻¹ * sInf ((fun y ↦ c * y) '' S)
              ≤ c⁻¹ * (c * x) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
            _ = x := inv_mul_cancel_left₀ hc_pos.ne' x
        calc sInf ((fun y ↦ c * y) '' S)
            = c * (c⁻¹ * sInf ((fun y ↦ c * y) '' S)) := (mul_inv_cancel_left₀ hc_pos.ne' _).symm
          _ ≤ c * sInf S := mul_le_mul_of_nonneg_left h2 hc_pos.le
      · rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc_pos.le

end MinPosEigenvalue

/-! ### 5. SAP Random Trajectories and Mean-Square Convergence Theorems -/

section SAPConvergence

section MatrixBochnerHelpers

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

private noncomputable def conjInvSqrtCLM (B : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (CFC.sqrt B)⁻¹ * X * (CFC.sqrt B)⁻¹
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by simp }

private noncomputable def quadFormMatrixCLM (u : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ u ⬝ᵥ (X *ᵥ u)
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private noncomputable def transposeMatrixCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ Matrix.transpose_smul c X }

private lemma norm_entry_le_l2_opNorm (A : Matrix n n ℝ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · simp [e]
      · intro k _ hkj; simp [e, Pi.single_eq_of_ne hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    nlinarith [norm_nonneg e]
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm e
  rw [he_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h1
  have h2 := PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) A e) i
  have h3 : (Matrix.toEuclideanCLM (𝕜 := ℝ) A e).ofLp i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j; simp
  exact (h3 ▸ h2).trans h1

private noncomputable def traceMulBilin : Matrix n n ℝ →L[ℝ] Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun X ↦
        { toFun := fun Y ↦ (X * Y).trace
          map_add' := fun Y₁ Y₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun r Y ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
      map_add' := fun X₁ X₂ ↦ by ext Y; simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by ext Y; simp [Matrix.trace_smul] }
    (Fintype.card n : ℝ)
    (fun X Y ↦ by
      dsimp only [Matrix.trace, Matrix.diag]
      calc ‖∑ i : n, (X * Y) i i‖
          ≤ ∑ i : n, ‖(X * Y) i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : n, ‖X * Y‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_entry_le_l2_opNorm (X * Y) i i
        _ = (Fintype.card n : ℝ) * ‖X * Y‖ := by simp
        _ ≤ (Fintype.card n : ℝ) * ‖X‖ * ‖Y‖ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_mul_le X Y) (Nat.cast_nonneg _))

private lemma traceMulBilin_vecMulVec (X : Matrix n n ℝ) (u : n → ℝ) :
    traceMulBilin X (Matrix.vecMulVec u u) = u ⬝ᵥ (X *ᵥ u) := by
  change ∑ i : n, (X * Matrix.vecMulVec u u) i i = u ⬝ᵥ (X *ᵥ u)
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_bochner_integral {P : Measure Ω} {F : Ω → Matrix n n ℝ}
    (hInt : Integrable F P) (hpsd : ∀ ω, (F ω).PosSemidef) :
    (∫ ω, F ω ∂P).PosSemidef := by
  have hT : (∫ ω, F ω ∂P)ᵀ = ∫ ω, (F ω)ᵀ ∂P := (transposeMatrixCLM.integral_comp_comm hInt).symm
  have hsymm : (∫ ω, F ω ∂P).IsSymm := by
    rw [Matrix.IsSymm, hT]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hpsd ω).isHermitian.isSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun u ↦ ?_
  have hQ : u ⬝ᵥ ((∫ ω, F ω ∂P) *ᵥ u) = ∫ ω, u ⬝ᵥ (F ω *ᵥ u) ∂P :=
    ((quadFormMatrixCLM u).integral_comp_comm hInt).symm
  rw [star_trivial, hQ]
  refine integral_nonneg (Pi.le_def.mpr fun ω ↦ ?_)
  simpa only [Pi.zero_apply, star_trivial] using (hpsd ω).dotProduct_mulVec_nonneg u

end MatrixBochnerHelpers

variable {Ω m n q : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype q]

/-- Random Sketch-and-Project trajectory `sapIter M c B S y₀ k ω` starting at `y₀` driven by a
sequence of random sketching matrices `S : ℕ → Ω → Matrix m q ℝ`. -/
def sapIter (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ) (S : ℕ → Ω → Matrix m q ℝ)
    (y₀ : n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => fun _ ↦ y₀
  | k + 1 => fun ω ↦ sapStep M c B (S k ω) (sapIter M c B S y₀ k ω)
/-- Initial iterate `sapIter M c B S y₀ 0 ω = y₀`. -/
@[simp, grind =] theorem sapIter_zero (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (S : ℕ → Ω → Matrix m q ℝ) (y₀ : n → ℝ) (ω : Ω) : sapIter M c B S y₀ 0 ω = y₀ := rfl
/-- Recursive step formula for `sapIter`. -/
@[simp, grind =] theorem sapIter_succ (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (S : ℕ → Ω → Matrix m q ℝ) (y₀ : n → ℝ) (k : ℕ) (ω : Ω) :
    sapIter M c B S y₀ (k + 1) ω = sapStep M c B (S k ω) (sapIter M c B S y₀ k ω) := rfl
/-- Deterministic pathwise `B`-norm boundedness of `sapIter` relative to any exact solution
`M *ᵥ y_star = c`. -/
theorem bNormSq_sapIter_sub_le_init {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (S : ℕ → Ω → Matrix m q ℝ) (y₀ : n → ℝ) {y_star : n → ℝ}
    (hy_star : M *ᵥ y_star = c) (k : ℕ) (ω : Ω) :
    bNormSq B (sapIter M c B S y₀ k ω - y_star) ≤ bNormSq B (y₀ - y_star) := by
  induction k with
  | zero => simp
  | succ k ih => exact (bNormSq_sapStep_sub_le hB (S k ω) (sapIter M c B S y₀ k ω) hy_star).trans ih

private def sapDetIter (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (y₀ : n → ℝ) : (k : ℕ) → (Finset.range k → Matrix m q ℝ) → (n → ℝ)
  | 0 => fun _ ↦ y₀
  | k + 1 => fun σ ↦
      sapStep M c B (σ ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
        (sapDetIter M c B y₀ k fun j ↦
          σ ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩)

private lemma sapIter_eq_sapDetIter (M : Matrix m n ℝ) (c : m → ℝ) (B : Matrix n n ℝ)
    (S : ℕ → Ω → Matrix m q ℝ) (y₀ : n → ℝ) (k : ℕ) (ω : Ω) :
    sapIter M c B S y₀ k ω = sapDetIter (q := q) M c B y₀ k (fun j ↦ S j.1 ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sapIter_succ, sapDetIter, ih]

private lemma measurable_sapDetIter {B : Matrix n n ℝ} (hB : B.IsSymm)
    (M : Matrix m n ℝ) (c : m → ℝ) (y₀ : n → ℝ) (k : ℕ) :
    Measurable (sapDetIter (q := q) M c B y₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
      have hhead : Measurable (fun σ : Finset.range (k + 1) → Matrix m q ℝ ↦
          σ ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩) := measurable_pi_apply _
      have hrestr : Measurable (fun σ : Finset.range (k + 1) → Matrix m q ℝ ↦
          fun j : Finset.range k ↦
            σ ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2))⟩) :=
        Measurable.of_eval fun _ ↦ measurable_pi_apply _
      exact (measurable_sapStep hB M c).comp (hhead.prodMk (ih.comp hrestr))

section StochasticAnalysis

variable [MeasurableSpace Ω]

/-- Measurability of the `k`-th SAP iterate `sapIter M c B S y₀ k` when `B` is symmetric and each
`S j` is measurable. -/
theorem measurable_sapIter {B : Matrix n n ℝ} (hB : B.IsSymm) (M : Matrix m n ℝ) (c : m → ℝ)
    {S : ℕ → Ω → Matrix m q ℝ} (hS : ∀ j, Measurable (S j)) (y₀ : n → ℝ) (k : ℕ) :
    Measurable (sapIter M c B S y₀ k) := by
  have heq : sapIter M c B S y₀ k =
      sapDetIter (q := q) M c B y₀ k ∘ fun ω (j : Finset.range k) ↦ S j.1 ω :=
    funext fun ω ↦ sapIter_eq_sapDetIter M c B S y₀ k ω
  rw [heq]
  exact (measurable_sapDetIter (q := q) hB M c y₀ k).comp (Measurable.of_eval fun j ↦ hS j.1)

/-- Stochastic independence of the `k`-th SAP iterate `sapIter M c B S y₀ k` and the fresh sketch
`S k` under mutually independent sketches `iIndepFun S P`. -/
theorem indepFun_sapIter_sketch {P : Measure Ω} {B : Matrix n n ℝ} (hB : B.IsSymm)
    (M : Matrix m n ℝ) (c : m → ℝ) {S : ℕ → Ω → Matrix m q ℝ}
    (hS_meas : ∀ j, Measurable (S j)) (hS_indep : iIndepFun S P) (y₀ : n → ℝ) (k : ℕ) :
    sapIter M c B S y₀ k ⟂ᵢ[P] S k := by
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hcomp := (hS_indep.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj hS_meas).comp
    (measurable_sapDetIter (q := q) hB M c y₀ k)
    (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)
  have hL : (sapDetIter (q := q) M c B y₀ k ∘ fun ω (j : Finset.range k) ↦ S j.1 ω) =
      sapIter M c B S y₀ k := funext fun ω ↦ (sapIter_eq_sapDetIter M c B S y₀ k ω).symm
  have hR : ((fun g : ({k} : Finset ℕ) → Matrix m q ℝ ↦ g ⟨k, Finset.mem_singleton_self k⟩) ∘
      fun ω (j : ({k} : Finset ℕ)) ↦ S j.1 ω) = S k := rfl
  rwa [hL, hR] at hcomp

/-- Bochner integrability of `ω ↦ bNormSq B (sapIter M c B S y₀ k ω - y_star)` on any finite
measure space when `B` is positive definite and `M *ᵥ y_star = c`. -/
theorem integrable_bNormSq_sapIter_sub {P : Measure Ω} [IsFiniteMeasure P]
    {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S : ℕ → Ω → Matrix m q ℝ} (hS_meas : ∀ j, Measurable (S j)) (y₀ : n → ℝ)
    {y_star : n → ℝ} (hy_star : M *ᵥ y_star = c) (k : ℕ) :
    Integrable (fun ω ↦ bNormSq B (sapIter M c B S y₀ k ω - y_star)) P := by
  have hcont : Continuous (fun y : n → ℝ ↦ bNormSq B (y - y_star)) := by
    simp only [bNormSq_def]
    exact (continuous_id.sub continuous_const).dotProduct
      (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))
  refine (integrable_const (bNormSq B (y₀ - y_star))).mono'
    (hcont.measurable.comp (measurable_sapIter hB.isHermitian.isSymm M c hS_meas y₀ k)
      |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (bNormSq_nonneg hB.posSemidef _)]
  exact bNormSq_sapIter_sub_le_init hB S y₀ hy_star k ω

/-- Expectation commutes with `CFC.sqrt B` normalization:
`∫ ω, sapNormalizedProj M B (S ω) ∂P = (CFC.sqrt B)⁻¹ * (∫ ω, sapZ M B (S ω) ∂P) * (CFC.sqrt B)⁻¹`
on any finite measure space whenever `B` is positive definite and `S` is measurable. -/
theorem integral_sapNormalizedProj_eq {P : Measure Ω} [IsFiniteMeasure P]
    {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ) {S : Ω → Matrix m q ℝ}
    (hS : Measurable S) :
    ∫ ω, sapNormalizedProj M B (S ω) ∂P =
      (CFC.sqrt B)⁻¹ * (∫ ω, sapZ M B (S ω) ∂P) * (CFC.sqrt B)⁻¹ :=
  (conjInvSqrtCLM B).integral_comp_comm (integrable_sapZ hB M hS)
/-- Positive semidefiniteness of the expected normalized projection matrix
`∫ ω, sapNormalizedProj M B (S ω) ∂P`. -/
theorem posSemidef_integral_sapNormalizedProj {P : Measure Ω} [IsFiniteMeasure P]
    {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ) {S : Ω → Matrix m q ℝ}
    (hS : Measurable S) : (∫ ω, sapNormalizedProj M B (S ω) ∂P).PosSemidef :=
  posSemidef_bochner_integral (integrable_sapNormalizedProj hB M hS)
    (fun ω ↦ posSemidef_sapNormalizedProj hB M (S ω))
/-- On a probability space, `1 - ∫ ω, sapNormalizedProj M B (S ω) ∂P` is positive semidefinite. -/
theorem posSemidef_one_sub_integral_sapNormalizedProj {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ) {S : Ω → Matrix m q ℝ}
    (hS : Measurable S) : (1 - ∫ ω, sapNormalizedProj M B (S ω) ∂P).PosSemidef := by
  have hint := integrable_sapNormalizedProj (μ := P) hB M hS
  have heq : (1 : Matrix n n ℝ) - ∫ ω, sapNormalizedProj M B (S ω) ∂P =
      ∫ ω, (1 - sapNormalizedProj M B (S ω)) ∂P := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  rw [heq]; exact posSemidef_bochner_integral ((integrable_const _).sub hint)
    (fun ω ↦ posSemidef_one_sub_sapNormalizedProj hB M (S ω))

/-- **Exact one-step expected `B`-norm error identity** for i.i.d. Sketch-and-Project iterates. -/
theorem expected_bNormSq_sapIter_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S : ℕ → Ω → Matrix m q ℝ} (hS_meas : ∀ j, Measurable (S j))
    (hS_indep : iIndepFun S P) (hS_id : ∀ j, IdentDistrib (S j) (S 0) P P)
    (y₀ : n → ℝ) {y_star : n → ℝ} (hy_star : M *ᵥ y_star = c) (k : ℕ) :
    ∫ ω, bNormSq B (sapIter M c B S y₀ (k + 1) ω - y_star) ∂P =
      ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P -
        ∫ ω, ((CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)) ⬝ᵥ
          ((∫ ω', sapNormalizedProj M B (S 0 ω') ∂P) *ᵥ
            ((CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star))) ∂P := by
  let u : Ω → n → ℝ := fun ω ↦ (CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)
  let X : Ω → Matrix n n ℝ := fun ω ↦ sapNormalizedProj M B (S k ω)
  let Φ : (n → ℝ) → Matrix n n ℝ := fun y ↦
    Matrix.vecMulVec ((CFC.sqrt B) *ᵥ (y - y_star)) ((CFC.sqrt B) *ᵥ (y - y_star))
  let Y : Ω → Matrix n n ℝ := fun ω ↦ Φ (sapIter M c B S y₀ k ω)
  have hΦ_cont : Continuous Φ := by
    have hu_cont : Continuous (fun y : n → ℝ ↦ (CFC.sqrt B) *ᵥ (y - y_star)) :=
      continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((continuous_apply i).comp hu_cont).mul ((continuous_apply j).comp hu_cont)
  have hX_int : Integrable X P := integrable_sapNormalizedProj hB M (hS_meas k)
  have hY_meas : Measurable Y :=
    hΦ_cont.measurable.comp (measurable_sapIter hB.isHermitian.isSymm M c hS_meas y₀ k)
  have hY_int : Integrable Y P := by
    refine (integrable_const ((Fintype.card n : ℝ) * bNormSq B (y₀ - y_star))).mono'
      hY_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine Matrix.l2_opNorm_le_card_mul_of_entry_le
      (bNormSq_nonneg hB.posSemidef (y₀ - y_star)) fun i j ↦ ?_
    change |u ω i * u ω j| ≤ bNormSq B (y₀ - y_star)
    have hnorm_u : ‖WithLp.toLp 2 (u ω)‖ ^ 2 ≤ bNormSq B (y₀ - y_star) := by
      rw [← bNormSq_eq_norm_sq_sqrt hB (sapIter M c B S y₀ k ω - y_star)]
      exact bNormSq_sapIter_sub_le_init hB S y₀ hy_star k ω
    have hi : |u ω i| ≤ ‖WithLp.toLp 2 (u ω)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u ω)) i
    have hj : |u ω j| ≤ ‖WithLp.toLp 2 (u ω)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u ω)) j
    rw [abs_mul]
    exact (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)).trans
      ((sq ‖WithLp.toLp 2 (u ω)‖).symm ▸ hnorm_u)
  have hindep_YX : Y ⟂ᵢ[P] X :=
    (indepFun_sapIter_sketch hB.isHermitian.isSymm M c hS_meas hS_indep y₀ k).comp
      hΦ_cont.measurable (measurable_sapNormalizedProj hB.isHermitian.isSymm M)
  have hbilin_int := hindep_YX.symm.integrable_bilin hX_int hY_int traceMulBilin
  have hquad_eq : (fun ω ↦ u ω ⬝ᵥ (X ω *ᵥ u ω)) = fun ω ↦ traceMulBilin (X ω) (Y ω) :=
    funext fun ω ↦ (traceMulBilin_vecMulVec (X ω) (u ω)).symm
  have hstep_eq : (fun ω ↦ bNormSq B (sapIter M c B S y₀ (k + 1) ω - y_star)) =
      fun ω ↦ bNormSq B (sapIter M c B S y₀ k ω - y_star) - u ω ⬝ᵥ (X ω *ᵥ u ω) :=
    funext fun ω ↦ bNormSq_sapStep_sub hB (S k ω) (sapIter M c B S y₀ k ω) hy_star
  have hEX : ∫ ω, X ω ∂P = ∫ ω, sapNormalizedProj M B (S 0 ω) ∂P :=
    ((hS_id k).comp (measurable_sapNormalizedProj hB.isHermitian.isSymm M)).integral_eq
  rw [hstep_eq, integral_sub (integrable_bNormSq_sapIter_sub hB hS_meas y₀ hy_star k)
    (hquad_eq ▸ hbilin_int)]
  congr 1
  rw [hquad_eq, hindep_YX.symm.integral_bilin hX_int hY_int traceMulBilin, hEX,
    ← (traceMulBilin (∫ ω, sapNormalizedProj M B (S 0 ω) ∂P)).integral_comp_comm hY_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    traceMulBilin_vecMulVec (∫ ω', sapNormalizedProj M B (S 0 ω') ∂P) (u ω))

/-- Any PSD Loewner minorant `W'` of `W = ∫ ω, sapNormalizedProj M B (S ω) ∂P` on a probability
space satisfies `minPosEigenvalue W' ≤ 1`. -/
theorem minPosEigenvalue_le_one_of_minorant {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ) {S : Ω → Matrix m q ℝ}
    (hS : Measurable S) {W' : Matrix n n ℝ} (hW' : W'.PosSemidef)
    (hle : ((∫ ω, sapNormalizedProj M B (S ω) ∂P) - W').PosSemidef) :
    minPosEigenvalue W' ≤ 1 := by
  have h1W := posSemidef_one_sub_integral_sapNormalizedProj (P := P) hB M hS
  have hsum : (1 : Matrix n n ℝ) - W' =
      (1 - ∫ ω, sapNormalizedProj M B (S ω) ∂P) +
        ((∫ ω, sapNormalizedProj M B (S ω) ∂P) - W') := by abel
  exact minPosEigenvalue_le_one_of_one_sub_posSemidef hW' (hsum ▸ h1W.add hle)
/-- Nonnegativity `0 ≤ 1 - minPosEigenvalue W'` of the SAP contraction factor for any PSD Loewner
minorant `W'` of `∫ ω, sapNormalizedProj M B (S ω) ∂P`. -/
theorem sub_minPosEigenvalue_nonneg_of_minorant {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Matrix n n ℝ} (hB : B.PosDef) (M : Matrix m n ℝ) {S : Ω → Matrix m q ℝ}
    (hS : Measurable S) {W' : Matrix n n ℝ} (hW' : W'.PosSemidef)
    (hle : ((∫ ω, sapNormalizedProj M B (S ω) ∂P) - W').PosSemidef) :
    0 ≤ 1 - minPosEigenvalue W' :=
  sub_nonneg.mpr (minPosEigenvalue_le_one_of_minorant hB M hS hW' hle)

/-- **Subspace / Loewner-minorized SAP linear convergence (almost-everywhere invariant form)**:
if `W'` is a positive-semidefinite minorant of `W = ∫ ω, sapNormalizedProj M B (S 0 ω) ∂P` and the
normalized SAP error `(CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)` is `P`-a.e. orthogonal
to `ker W'` at every step `k`, then the expected `B`-norm squared error contracts at rate
`(1 - minPosEigenvalue W') ^ k`. -/
theorem expected_bNormSq_sapIter_sub_le_of_minorant_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S : ℕ → Ω → Matrix m q ℝ} (hS_meas : ∀ k, Measurable (S k))
    (hS_indep : iIndepFun S P) (hS_id : ∀ k, IdentDistrib (S k) (S 0) P P)
    (y₀ : n → ℝ) {y_star : n → ℝ} (hy_star : M *ᵥ y_star = c)
    {W' : Matrix n n ℝ} (hW' : W'.PosSemidef)
    (hle : ((∫ ω, sapNormalizedProj M B (S 0 ω) ∂P) - W').PosSemidef)
    (hsub : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ z : n → ℝ, W' *ᵥ z = 0 →
      z ⬝ᵥ ((CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)) = 0)
    (k : ℕ) :
    ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P ≤
      (1 - minPosEigenvalue W') ^ k * bNormSq B (y₀ - y_star) := by
  let W : Matrix n n ℝ := ∫ ω, sapNormalizedProj M B (S 0 ω) ∂P
  have hrho_nn := sub_minPosEigenvalue_nonneg_of_minorant hB M (hS_meas 0) hW' hle
  induction k with
  | zero => simp [integral_const, probReal_univ]
  | succ k ih =>
      let u : Ω → n → ℝ := fun ω ↦ (CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)
      have hu_meas : Measurable u :=
        (continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).measurable.comp
          (measurable_sapIter hB.isHermitian.isSymm M c hS_meas y₀ k)
      have hquadW_int : Integrable (fun ω ↦ u ω ⬝ᵥ (W *ᵥ u ω)) P := by
        have hcont : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ (W *ᵥ v)) :=
          continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
        have hWpsd : W.PosSemidef := posSemidef_integral_sapNormalizedProj hB M (hS_meas 0)
        have h1W : (1 - W).PosSemidef :=
          posSemidef_one_sub_integral_sapNormalizedProj hB M (hS_meas 0)
        refine (integrable_const (bNormSq B (y₀ - y_star))).mono'
          (hcont.measurable.comp hu_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ u ω ⬝ᵥ (W *ᵥ u ω) := by
          simpa only [star_trivial] using hWpsd.dotProduct_mulVec_nonneg (u ω)
        have hle_uu : u ω ⬝ᵥ (W *ᵥ u ω) ≤ u ω ⬝ᵥ u ω := by
          have h0 := h1W.dotProduct_mulVec_nonneg (u ω)
          rwa [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
            sub_nonneg] at h0
        rw [Real.norm_of_nonneg hnn]
        calc u ω ⬝ᵥ (W *ᵥ u ω) ≤ u ω ⬝ᵥ u ω := hle_uu
          _ = bNormSq B (sapIter M c B S y₀ k ω - y_star) := (bNormSq_eq_dotProduct_sqrt hB _).symm
          _ ≤ bNormSq B (y₀ - y_star) := bNormSq_sapIter_sub_le_init hB S y₀ hy_star k ω
      have hae_bound : (fun ω ↦ minPosEigenvalue W' *
          bNormSq B (sapIter M c B S y₀ k ω - y_star)) ≤ᵐ[P] fun ω ↦ u ω ⬝ᵥ (W *ᵥ u ω) := by
        filter_upwards [hsub k] with ω hω
        have h1 := minPosEigenvalue_mul_dotProduct_le hW' hω
        have h2 : u ω ⬝ᵥ (W' *ᵥ u ω) ≤ u ω ⬝ᵥ (W *ᵥ u ω) := by
          have h0 := hle.dotProduct_mulVec_nonneg (u ω)
          rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h0
        rw [bNormSq_eq_dotProduct_sqrt hB (sapIter M c B S y₀ k ω - y_star)]
        exact h1.trans h2
      have hint_b := integrable_bNormSq_sapIter_sub (P := P) hB hS_meas y₀ hy_star k
      have hint_bound :
          minPosEigenvalue W' * ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P ≤
            ∫ ω, u ω ⬝ᵥ (W *ᵥ u ω) ∂P := by
        rw [← integral_const_mul]
        exact integral_mono_ae (hint_b.const_mul _) hquadW_int hae_bound
      have hrec := expected_bNormSq_sapIter_succ hB hS_meas hS_indep hS_id y₀ hy_star k
      calc ∫ ω, bNormSq B (sapIter M c B S y₀ (k + 1) ω - y_star) ∂P
          = ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P -
              ∫ ω, u ω ⬝ᵥ (W *ᵥ u ω) ∂P := hrec
        _ ≤ (1 - minPosEigenvalue W') *
              ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P := by linarith
        _ ≤ (1 - minPosEigenvalue W') *
              ((1 - minPosEigenvalue W') ^ k * bNormSq B (y₀ - y_star)) :=
                mul_le_mul_of_nonneg_left ih hrho_nn
        _ = (1 - minPosEigenvalue W') ^ (k + 1) * bNormSq B (y₀ - y_star) := by
              rw [pow_succ', mul_assoc]

/-- **Subspace / Loewner-minorized SAP linear convergence (pointwise invariant form)**:
specialization of `expected_bNormSq_sapIter_sub_le_of_minorant_ae` when kernel orthogonality holds
for every `(k, ω)`. -/
theorem expected_bNormSq_sapIter_sub_le_of_minorant (P : Measure Ω) [IsProbabilityMeasure P]
    {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S : ℕ → Ω → Matrix m q ℝ} (hS_meas : ∀ k, Measurable (S k))
    (hS_indep : iIndepFun S P) (hS_id : ∀ k, IdentDistrib (S k) (S 0) P P)
    (y₀ : n → ℝ) {y_star : n → ℝ} (hy_star : M *ᵥ y_star = c)
    {W' : Matrix n n ℝ} (hW' : W'.PosSemidef)
    (hle : ((∫ ω, sapNormalizedProj M B (S 0 ω) ∂P) - W').PosSemidef)
    (hsub : ∀ (k : ℕ) (ω : Ω) (z : n → ℝ), W' *ᵥ z = 0 →
      z ⬝ᵥ ((CFC.sqrt B) *ᵥ (sapIter M c B S y₀ k ω - y_star)) = 0)
    (k : ℕ) :
    ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P ≤
      (1 - minPosEigenvalue W') ^ k * bNormSq B (y₀ - y_star) :=
  expected_bNormSq_sapIter_sub_le_of_minorant_ae P hB hS_meas hS_indep hS_id y₀ hy_star hW' hle
    (fun k ↦ Filter.Eventually.of_forall (hsub k)) k

/-- Strict positivity `0 < λ_min(B^{-1/2} E[Z] B^{-1/2})` when `B` and `E[Z]` are positive
definite on a nonempty index type. -/
theorem minEigenvalue_expected_sapNormalizedProj_pos [Nonempty n] {P : Measure Ω}
    {M : Matrix m n ℝ} {B : Matrix n n ℝ} (hB : B.PosDef) {S₀ : Ω → Matrix m q ℝ}
    (hEZ : (∫ ω, sapZ M B (S₀ ω) ∂P).PosDef) :
    0 < (posDef_inv_sqrt_mul_sapZ hB hEZ).isHermitian.minEigenvalue :=
  (posDef_inv_sqrt_mul_sapZ hB hEZ).minEigenvalue_pos

/-- Upper bound `λ_min(B^{-1/2} E[Z] B^{-1/2}) ≤ 1` on any probability space when `B` and `E[Z]`
are positive definite and `S₀` is measurable. -/
theorem minEigenvalue_expected_sapNormalizedProj_le_one [Nonempty n] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Matrix m n ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S₀ : Ω → Matrix m q ℝ} (hS₀ : Measurable S₀)
    (hEZ : (∫ ω, sapZ M B (S₀ ω) ∂P).PosDef) :
    (posDef_inv_sqrt_mul_sapZ hB hEZ).isHermitian.minEigenvalue ≤ 1 := by
  let hW := posDef_inv_sqrt_mul_sapZ hB hEZ
  rw [← minPosEigenvalue_eq_minEigenvalue_of_posDef hW,
    ← integral_sapNormalizedProj_eq (P := P) hB M hS₀]
  exact minPosEigenvalue_le_one_of_one_sub_posSemidef
    (posSemidef_integral_sapNormalizedProj (P := P) hB M hS₀)
    (posSemidef_one_sub_integral_sapNormalizedProj (P := P) hB M hS₀)

/-- **Gower–Richtárik SAP linear convergence**: if `B` is positive definite, `M *ᵥ y_star = c`,
the sketches `S k` are measurable, mutually independent, and identically distributed to `S 0`, and
`E[Z] = ∫ ω, sapZ M B (S 0 ω) ∂P` is positive definite, then for every iteration `k : ℕ`,
`∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P ≤
  (1 - λ_min(B^{-1/2} E[Z] B^{-1/2})) ^ k * bNormSq B (y₀ - y_star)`. -/
theorem expected_bNormSq_sapIter_sub_le_of_posDef [Nonempty n] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : Matrix m n ℝ} {c : m → ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    {S : ℕ → Ω → Matrix m q ℝ} (hS_meas : ∀ k, Measurable (S k))
    (hS_indep : iIndepFun S P) (hS_id : ∀ k, IdentDistrib (S k) (S 0) P P)
    (y₀ : n → ℝ) {y_star : n → ℝ} (hy_star : M *ᵥ y_star = c)
    (hEZ : (∫ ω, sapZ M B (S 0 ω) ∂P).PosDef) (k : ℕ) :
    ∫ ω, bNormSq B (sapIter M c B S y₀ k ω - y_star) ∂P ≤
      (1 - (posDef_inv_sqrt_mul_sapZ hB hEZ).isHermitian.minEigenvalue) ^ k *
        bNormSq B (y₀ - y_star) := by
  let W₀ : Matrix n n ℝ := (CFC.sqrt B)⁻¹ * (∫ ω, sapZ M B (S 0 ω) ∂P) * (CFC.sqrt B)⁻¹
  have hW : W₀.PosDef := posDef_inv_sqrt_mul_sapZ hB hEZ
  have hWeq : ∫ ω, sapNormalizedProj M B (S 0 ω) ∂P = W₀ :=
    integral_sapNormalizedProj_eq hB M (hS_meas 0)
  have hle : ((∫ ω, sapNormalizedProj M B (S 0 ω) ∂P) - W₀).PosSemidef := by
    rw [hWeq, sub_self]; exact Matrix.PosSemidef.zero
  have hdet : IsUnit W₀.det := (Matrix.isUnit_iff_isUnit_det W₀).mp hW.isUnit
  have hsub : ∀ (j : ℕ) (ω : Ω) (z : n → ℝ), W₀ *ᵥ z = 0 →
      z ⬝ᵥ ((CFC.sqrt B) *ᵥ (sapIter M c B S y₀ j ω - y_star)) = 0 := by
    intro j ω z hz
    have hz0 : z = 0 := by
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W₀ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] using congrArg (W₀⁻¹ *ᵥ ·) hz
    simp [hz0]
  rw [← minPosEigenvalue_eq_minEigenvalue_of_posDef hW]
  exact expected_bNormSq_sapIter_sub_le_of_minorant P hB hS_meas hS_indep hS_id y₀ hy_star
    hW.posSemidef hle hsub k

end StochasticAnalysis

end SAPConvergence

end

end Papers.arxiv_2110_05605
