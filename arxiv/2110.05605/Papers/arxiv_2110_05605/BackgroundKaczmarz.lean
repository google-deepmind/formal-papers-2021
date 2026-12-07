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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomized Kaczmarz and Randomized Extended Kaczmarz Background and Convergence

This module formalizes the linear-algebraic and probabilistic background and convergence guarantees
for Randomized Kaczmarz (RK) and Randomized Extended Kaczmarz (REK) from Sections 1 and 2 of
Jarman, Mankovich, and Moorman (`arXiv:2110.05605v2`), proved under standard Lean axioms.

## Main declarations

- **Linear-algebraic background**: `rowVec`, `colVec`, `frobNormSq`, `leastSquaresSol`,
  `orthResidual`, `rkContractionFactor`, `frobNormSq_pos_iff`,
  `sum_rowVec_dotProduct_eq_frobNormSq`, `sum_colVec_dotProduct_eq_frobNormSq`,
  `frobNormSq_eq_frobenius_norm_sq`, `leastSquaresSol_mem_range_transpose`,
  `transpose_mulVec_orthResidual`, `mulVec_leastSquaresSol_add_orthResidual`,
  `isLeastSquaresSol_leastSquaresSol`, `leastSquaresSol_isLeastNorm_projected`,
  `rkContractionFactor_nonneg`, `rkContractionFactor_lt_one`.
- **Sampling laws**: `rkRowPMF`, `rekColPMF`, `rekPairPMF`, and their `toReal` mass formulas.
- **Randomized Kaczmarz (RK)**: `rkStep`, `rkStep_eq_kaczmarzStep`, `rkIter`,
  `rkIter_sub_mem_range_transpose`, `expected_norm_sq_rkIter_sub_le`,
  `expected_norm_sq_rkIter_sub_leastSquaresSol_le`, `counterexample_rkconvergence_without_rowspace`,
  `expected_norm_sq_rkIter_inconsistent_le`, `expected_norm_sq_rkIter_needell_le`,
  `needellMaxRowRatio`, `expected_norm_sq_rkIter_needellMaxRowRatio_le`,
  `counterexample_noisy_rk_unsquared_horizon`.
- **Randomized Extended Kaczmarz (REK)**: `rekZStep`, `rekXStep`, `rekStep`, `rekIter`,
  `rekIter_z_sub_mem_range`, `rekIter_x_sub_mem_range_transpose`,
  `expected_norm_sq_rekIter_z_sub_le`, `expected_norm_sq_rekIter_x_sub_le`,
  `expected_norm_sq_rekIter_x_sub_zero_init_le`, `counterexample_rek_convergence_prefactor`.

## Source correspondence

- `main.tex`, Section 1: Eq. `\label{eqn:rk-update}` (`rkStep`,
  `rkIter`), Theorem 1.1 `\label{rkconvergence}` (`expected_norm_sq_rkIter_sub_le`,
  `expected_norm_sq_rkIter_sub_leastSquaresSol_le`,
  `counterexample_rkconvergence_without_rowspace`), Theorem 1.2
  (`expected_norm_sq_rkIter_inconsistent_le`, `expected_norm_sq_rkIter_needell_le`,
  `expected_norm_sq_rkIter_needellMaxRowRatio_le`, `counterexample_noisy_rk_unsquared_horizon`),
  and `\label{notation}` (`rowVec`, `colVec`, `frobNormSq`, `frobNormSq_eq_frobenius_norm_sq`).
- `main.tex`, Section 2.1 (`\label{rekbackground}`): Algorithm 1
  `\label{REKcode}` (`rkRowPMF`, `rekColPMF`, `rekPairPMF`, `rekZStep`, `rekXStep`, `rekStep`,
  `rekIter`), projected system (`leastSquaresSol_isLeastNorm_projected`), and Theorem 2.1
  `\label{thm:rek-convergence}` (`expected_norm_sq_rekIter_z_sub_le`,
  `expected_norm_sq_rekIter_x_sub_le`, `expected_norm_sq_rekIter_x_sub_zero_init_le`,
  `counterexample_rek_convergence_prefactor`).

## Formalization notes

1. **Theorem 1.1 (`\label{rkconvergence}`, lines 218–224)**: omits
   $x^0 - x^\star \in \mathrm{range}(A^T)$; `counterexample_rkconvergence_without_rowspace`.
2. **Theorem 1.2 (lines 234–239)**: prints unsquared $\max_i |A_{i:} x^\star - b_i| / \|A_{i:}\|^2$
   without $\|A\|_F^2 / \sigma_{\min}^2(A)$; `counterexample_noisy_rk_unsquared_horizon`.
3. **Theorem 2.1 (`\label{thm:rek-convergence}`, lines 356–361)**: prints
   $\rho_k(1 - \rho_k) / \sigma_{\min}(A)$ instead of Du's $k \rho_k / \|A\|_F^2$;
   `counterexample_rek_convergence_prefactor`.
-/

@[expose] public section

namespace Papers.arxiv_2110_05605

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Row/Column Helpers, Frobenius Norm, and Least-Squares Decomposition -/

section LinearAlgebraBackground

variable {m n : ℕ}

/-- The `i`-th row vector `j ↦ A i j` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Fin n → ℝ := fun j ↦ A i j

/-- Definitional formula for `rowVec`. -/
theorem rowVec_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : rowVec A i = fun j ↦ A i j := rfl

/-- Entrywise evaluation of `rowVec`. -/
@[simp, grind =]
theorem rowVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec A i j = A i j := rfl

/-- The `j`-th column vector `i ↦ A i j` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def colVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : Fin m → ℝ := fun i ↦ A i j

/-- Definitional formula for `colVec`. -/
theorem colVec_def (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : colVec A j = fun i ↦ A i j := rfl

/-- Entrywise evaluation of `colVec`. -/
@[simp, grind =]
theorem colVec_apply (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec A j i = A i j := rfl

/-- Column `j` of `A` equals row `j` of `Aᵀ`. -/
@[simp, grind =]
theorem rowVec_transpose (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    rowVec Aᵀ j = colVec A j := rfl

private lemma norm_toLp_sq_eq_dotProduct {d : ℕ} (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def frobNormSq (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Definitional formula for `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := rfl

/-- Squared Frobenius norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem frobNormSq_zero : frobNormSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [frobNormSq_def]

/-- Transposing a matrix preserves `frobNormSq`. -/
@[simp, grind =]
theorem frobNormSq_transpose (A : Matrix (Fin m) (Fin n) ℝ) : frobNormSq Aᵀ = frobNormSq A := by
  rw [frobNormSq_def, frobNormSq_def, Finset.sum_comm]; rfl

/-- `frobNormSq A` is unconditionally nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobNormSq A` vanishes if and only if `A = 0`. -/
@[simp, grind =]
theorem frobNormSq_eq_zero_iff {A : Matrix (Fin m) (Fin n) ℝ} : frobNormSq A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ by simp [h]⟩
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    |>.mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi0 j (Finset.mem_univ j))

/-- `frobNormSq A` is strictly positive if and only if `A ≠ 0`. -/
@[simp, grind =]
theorem frobNormSq_pos_iff {A : Matrix (Fin m) (Fin n) ℝ} : 0 < frobNormSq A ↔ A ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ ?_⟩
  exact lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm (frobNormSq_eq_zero_iff.not.mpr h))

/-- Row-wise decomposition of `frobNormSq`: `∑ i, rowVec A i ⬝ᵥ rowVec A i = frobNormSq A`. -/
theorem sum_rowVec_dotProduct_eq_frobNormSq (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ i : Fin m, rowVec A i ⬝ᵥ rowVec A i) = frobNormSq A := by
  simp [frobNormSq_def, dotProduct, sq]

/-- Column-wise decomposition of `frobNormSq`: `∑ j, colVec A j ⬝ᵥ colVec A j = frobNormSq A`. -/
theorem sum_colVec_dotProduct_eq_frobNormSq (A : Matrix (Fin m) (Fin n) ℝ) :
    (∑ j : Fin n, colVec A j ⬝ᵥ colVec A j) = frobNormSq A := by
  rw [← frobNormSq_transpose, ← sum_rowVec_dotProduct_eq_frobNormSq]; rfl

open scoped Matrix.Norms.Frobenius in
/-- Bridge between `frobNormSq A` and `‖A‖ ^ 2` under `Matrix.Norms.Frobenius`. -/
theorem frobNormSq_eq_frobenius_norm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq A = ‖A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, frobNormSq_def]
  simp [sq]

/-- Minimum-norm Euclidean least-squares solution `A.pinv *ᵥ b` of `A *ᵥ x ≈ b`. -/
noncomputable def leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Fin n → ℝ :=
  A.pinv *ᵥ b

/-- Definitional formula for `leastSquaresSol`. -/
theorem leastSquaresSol_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    leastSquaresSol A b = A.pinv *ᵥ b := rfl

/-- Orthogonal residual `(1 - A * A.pinv) *ᵥ b` projecting `b` onto `ker(Aᵀ)`. -/
noncomputable def orthResidual (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Fin m → ℝ :=
  (1 - A * A.pinv) *ᵥ b

/-- Definitional formula for `orthResidual`. -/
theorem orthResidual_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    orthResidual A b = (1 - A * A.pinv) *ᵥ b := rfl

/-- `leastSquaresSol A b` lies in the row space `Set.range Aᵀ.mulVec`. -/
theorem leastSquaresSol_mem_range_transpose (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    leastSquaresSol A b ∈ Set.range Aᵀ.mulVec := by
  refine ⟨(A.pinvᵀ * A.pinv) *ᵥ b, ?_⟩
  have hpinv : A.pinv = Aᵀ * (A.pinvᵀ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = Aᵀ * (A.pinvᵀ * A.pinv) := by
            simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [leastSquaresSol_def, Matrix.mulVec_mulVec, ← hpinv]

/-- `orthResidual A b` lies in `ker(Aᵀ)`: `Aᵀ *ᵥ orthResidual A b = 0`. -/
@[simp, grind =]
theorem transpose_mulVec_orthResidual (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Aᵀ *ᵥ orthResidual A b = 0 := by
  have hmat : Aᵀ * (1 - A * A.pinv) = 0 := by
    have hh := (Matrix.isHermitian_mul_pinv A).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    rw [Matrix.mul_sub, Matrix.mul_one, ← hh, ← Matrix.transpose_mul, Matrix.mul_pinv_mul_self,
      sub_self]
  rw [orthResidual_def, Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec]

/-- Orthogonal decomposition `A *ᵥ leastSquaresSol A b + orthResidual A b = b`. -/
@[simp, grind =]
theorem mulVec_leastSquaresSol_add_orthResidual (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    A *ᵥ leastSquaresSol A b + orthResidual A b = b := by
  rw [leastSquaresSol_def, orthResidual_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, add_sub_cancel]

/-- Residual identity `orthResidual A b = b - A *ᵥ leastSquaresSol A b`. -/
theorem orthResidual_eq_sub (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    orthResidual A b = b - A *ᵥ leastSquaresSol A b :=
  eq_sub_of_add_eq' (mulVec_leastSquaresSol_add_orthResidual A b)

/-- Projected right-hand side identity `A *ᵥ leastSquaresSol A b = b - orthResidual A b`. -/
theorem mulVec_leastSquaresSol_eq_sub_orthResidual (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    A *ᵥ leastSquaresSol A b = b - orthResidual A b :=
  eq_sub_of_add_eq (mulVec_leastSquaresSol_add_orthResidual A b)

private lemma toLp_leastSquaresSol_eq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    WithLp.toLp 2 (leastSquaresSol A b) = A.pinv.toEuclideanLin (WithLp.toLp 2 b) := rfl

/-- `WithLp.toLp 2 (leastSquaresSol A b)` is a Euclidean least-squares minimizer of `(A, b)`. -/
theorem isLeastSquaresSol_leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 (leastSquaresSol A b)) :=
  A.isLeastSquaresSol_pinv (WithLp.toLp 2 b)

/-- `leastSquaresSol A b` is the unique minimum-norm solution of `A *ᵥ x = b - orthResidual A b`. -/
theorem leastSquaresSol_isLeastNorm_projected (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    A *ᵥ leastSquaresSol A b = b - orthResidual A b ∧
      ∀ x : Fin n → ℝ, A *ᵥ x = b - orthResidual A b →
        ‖WithLp.toLp 2 (leastSquaresSol A b)‖ ≤ ‖WithLp.toLp 2 x‖ ∧
          (‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 (leastSquaresSol A b)‖ ↔
            x = leastSquaresSol A b) := by
  refine ⟨mulVec_leastSquaresSol_eq_sub_orthResidual A b, fun x hx ↦ ?_⟩
  have hls : A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq]; apply WithLp.ofLp_injective 2
    change A *ᵥ x = (A * A.pinv) *ᵥ b
    rw [hx, orthResidual_eq_sub, sub_sub_cancel, leastSquaresSol_def, Matrix.mulVec_mulVec]
  rw [toLp_leastSquaresSol_eq]; refine ⟨A.norm_pinv_toEuclideanLin_le hls, ?_⟩
  rw [A.norm_eq_norm_pinv_iff_eq hls, ← toLp_leastSquaresSol_eq]
  exact ⟨fun h ↦ WithLp.toLp_injective 2 h, fun h ↦ congrArg (WithLp.toLp 2) h⟩

/-- On a consistent linear system `∃ x, A *ᵥ x = b`, `A *ᵥ leastSquaresSol A b = b`. -/
theorem mulVec_leastSquaresSol_of_consistent {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hcons : ∃ x : Fin n → ℝ, A *ᵥ x = b) : A *ᵥ leastSquaresSol A b = b :=
  ((Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff).mp hcons

/-- Bridge between membership in `Set.range Aᵀ.mulVec` and `(ker A.toEuclideanLin)ᗮ`. -/
theorem mem_orthogonal_ker_of_mem_range_transpose {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin n → ℝ}
    (hu : u ∈ Set.range Aᵀ.mulVec) :
    WithLp.toLp 2 u ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rcases hu with ⟨w, rfl⟩; rw [Submodule.mem_orthogonal]; intro v hv
  have hadj : WithLp.toLp 2 (Aᵀ *ᵥ w) = Aᴴ.toEuclideanLin (WithLp.toLp 2 w) := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin]
  rw [hadj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    LinearMap.mem_ker.mp hv, inner_zero_left]

/-- Row-space coercivity: for `u ∈ Set.range Aᵀ.mulVec`,
`A.minPosSingularValue ^ 2 * (u ⬝ᵥ u) ≤ (A *ᵥ u) ⬝ᵥ (A *ᵥ u)`. -/
theorem sq_minPosSingularValue_mul_dotProduct_le {A : Matrix (Fin m) (Fin n) ℝ} {u : Fin n → ℝ}
    (hu : u ∈ Set.range Aᵀ.mulVec) :
    A.minPosSingularValue ^ 2 * (u ⬝ᵥ u) ≤ (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
  have h := A.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker
    (mem_orthogonal_ker_of_mem_range_transpose hu)
  rw [norm_toLp_sq_eq_dotProduct] at h
  exact h.trans_eq (norm_toLp_sq_eq_dotProduct (A *ᵥ u))

/-- `Aᵀ.minPosSingularValue = A.minPosSingularValue` for any real rectangular matrix. -/
@[simp, grind =]
theorem minPosSingularValue_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.minPosSingularValue = A.minPosSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minPosSingularValue_def, A.rank_transpose]
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.singularValues_adjoint]

/-- Squared smallest positive singular value never exceeds `frobNormSq A`. -/
theorem sq_minPosSingularValue_le_frobNormSq (A : Matrix (Fin m) (Fin n) ℝ) :
    A.minPosSingularValue ^ 2 ≤ frobNormSq A := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hrank : 0 < A.rank := by
      have hpos := Matrix.minPosSingularValue_pos_iff.mpr hA
      rw [Matrix.minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← A.rank_eq_finrank_range_toEuclideanLin] at hpos; omega
    have hlt_n : A.rank - 1 < Fintype.card (Fin n) := by have hle := A.rank_le_card_width; omega
    have hlt_m : A.rank - 1 < Fintype.card (Fin m) := by have hle := A.rank_le_card_height; omega
    open scoped Matrix.Norms.Frobenius in
    have hmey := A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (B := 0) (k := 0)
      (by simp)
    rw [sub_zero, ← frobNormSq_eq_frobenius_norm_sq] at hmey
    let idx : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) :=
      ⟨A.rank - 1, lt_min hlt_n hlt_m⟩
    let s := Finset.univ.filter fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦
      0 ≤ (j : ℕ)
    have hmem : idx ∈ s := by simp [s]
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦
        (A.toEuclideanLin.singularValues j) ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    have heq : (A.toEuclideanLin.singularValues idx) ^ 2 = A.minPosSingularValue ^ 2 := by
      simp [idx, Matrix.minPosSingularValue_def]
    exact (heq ▸ hsingle).trans hmey

/-- For `A ≠ 0`, `0 < A.minPosSingularValue ^ 2 / frobNormSq A`. -/
theorem minPosSingularValue_sq_div_frobNormSq_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < A.minPosSingularValue ^ 2 / frobNormSq A :=
  div_pos (sq_pos_of_pos (Matrix.minPosSingularValue_pos_iff.mpr hA)) (frobNormSq_pos_iff.mpr hA)

/-- Unconditional upper bound `A.minPosSingularValue ^ 2 / frobNormSq A ≤ 1`. -/
theorem minPosSingularValue_sq_div_frobNormSq_le_one (A : Matrix (Fin m) (Fin n) ℝ) :
    A.minPosSingularValue ^ 2 / frobNormSq A ≤ 1 := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · exact (div_le_one (frobNormSq_pos_iff.mpr hA)).mpr (sq_minPosSingularValue_le_frobNormSq A)

/-- Single-step RK contraction factor `1 - A.minPosSingularValue ^ 2 / frobNormSq A`. -/
noncomputable def rkContractionFactor (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  1 - A.minPosSingularValue ^ 2 / frobNormSq A

/-- Definitional formula for `rkContractionFactor`. -/
theorem rkContractionFactor_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rkContractionFactor A = 1 - A.minPosSingularValue ^ 2 / frobNormSq A := rfl

/-- Contraction factor of `Aᵀ` equals `rkContractionFactor A`. -/
@[simp, grind =]
theorem rkContractionFactor_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    rkContractionFactor Aᵀ = rkContractionFactor A := by simp [rkContractionFactor_def]

/-- `rkContractionFactor A` is unconditionally nonnegative. -/
theorem rkContractionFactor_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ rkContractionFactor A :=
  sub_nonneg.mpr (minPosSingularValue_sq_div_frobNormSq_le_one A)

/-- For `A ≠ 0`, `rkContractionFactor A < 1`. -/
theorem rkContractionFactor_lt_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    rkContractionFactor A < 1 := sub_lt_self 1 (minPosSingularValue_sq_div_frobNormSq_pos hA)

end LinearAlgebraBackground

/-! ### 2. Row-Norm and Column-Norm Sampling `PMF`s -/

section SamplingPMFs

variable {m n : ℕ}

/-- Row-norm-squared `PMF` on `Fin m` for `A ≠ 0`. -/
noncomputable def rkRowPMF (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) : PMF (Fin m) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal ((rowVec A i ⬝ᵥ rowVec A i) / frobNormSq A)) (by
    have hpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      div_nonneg (by simpa using dotProduct_star_self_nonneg (rowVec A i)) hpos.le,
      ← Finset.sum_div, sum_rowVec_dotProduct_eq_frobNormSq, div_self hpos.ne', ENNReal.ofReal_one])

/-- Definitional formula for `rkRowPMF`. -/
theorem rkRowPMF_def (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    rkRowPMF A hA = PMF.ofFintype
      (fun i ↦ ENNReal.ofReal ((rowVec A i ⬝ᵥ rowVec A i) / frobNormSq A)) (by
        have hpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          div_nonneg (by simpa using dotProduct_star_self_nonneg (rowVec A i)) hpos.le,
          ← Finset.sum_div, sum_rowVec_dotProduct_eq_frobNormSq, div_self hpos.ne',
          ENNReal.ofReal_one]) := rfl

/-- Evaluation of `rkRowPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem rkRowPMF_apply (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (i : Fin m) :
    rkRowPMF A hA i = ENNReal.ofReal ((rowVec A i ⬝ᵥ rowVec A i) / frobNormSq A) := rfl

/-- Real probability weight of `rkRowPMF`. -/
@[grind =]
theorem rkRowPMF_toReal (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (i : Fin m) :
    (rkRowPMF A hA i).toReal = (rowVec A i ⬝ᵥ rowVec A i) / frobNormSq A :=
  ENNReal.toReal_ofReal (div_nonneg (by simpa using dotProduct_star_self_nonneg (rowVec A i))
    (frobNormSq_nonneg A))

/-- Column-norm-squared `PMF` on `Fin n` for `A ≠ 0`. -/
noncomputable def rekColPMF (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) : PMF (Fin n) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) (by
    have hpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      div_nonneg (by simpa using dotProduct_star_self_nonneg (colVec A j)) hpos.le,
      ← Finset.sum_div, sum_colVec_dotProduct_eq_frobNormSq, div_self hpos.ne', ENNReal.ofReal_one])

/-- Definitional formula for `rekColPMF`. -/
theorem rekColPMF_def (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    rekColPMF A hA = PMF.ofFintype
      (fun j ↦ ENNReal.ofReal ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A)) (by
        have hpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          div_nonneg (by simpa using dotProduct_star_self_nonneg (colVec A j)) hpos.le,
          ← Finset.sum_div, sum_colVec_dotProduct_eq_frobNormSq, div_self hpos.ne',
          ENNReal.ofReal_one]) := rfl

/-- Evaluation of `rekColPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem rekColPMF_apply (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (j : Fin n) :
    rekColPMF A hA j = ENNReal.ofReal ((colVec A j ⬝ᵥ colVec A j) / frobNormSq A) := rfl

/-- Real probability weight of `rekColPMF`. -/
@[grind =]
theorem rekColPMF_toReal (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (j : Fin n) :
    (rekColPMF A hA j).toReal = (colVec A j ⬝ᵥ colVec A j) / frobNormSq A :=
  ENNReal.toReal_ofReal (div_nonneg (by simpa using dotProduct_star_self_nonneg (colVec A j))
    (frobNormSq_nonneg A))

/-- `rekColPMF A hA` coincides with `rkRowPMF Aᵀ`. -/
theorem rekColPMF_eq_rkRowPMF_transpose (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    rekColPMF A hA = rkRowPMF Aᵀ (by simpa using hA) := by ext j; simp

/-- Independent row-column product sampling law on `Fin m × Fin n` for REK. -/
noncomputable def rekPairPMF (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) : PMF (Fin m × Fin n) :=
  (rkRowPMF A hA).bind fun i ↦ (rekColPMF A hA).map (i, ·)

/-- Definitional formula for `rekPairPMF`. -/
theorem rekPairPMF_def (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    rekPairPMF A hA = (rkRowPMF A hA).bind fun i ↦ (rekColPMF A hA).map (i, ·) := rfl

/-- Product mass identity `(rekPairPMF A hA p) = rkRowPMF A hA p.1 * rekColPMF A hA p.2`. -/
@[simp, grind =]
theorem rekPairPMF_apply (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (p : Fin m × Fin n) :
    rekPairPMF A hA p = rkRowPMF A hA p.1 * rekColPMF A hA p.2 := by
  rcases p with ⟨i, j⟩; rw [rekPairPMF_def, PMF.bind_apply, tsum_fintype]
  refine (Finset.sum_eq_single i (fun i' _ hi' ↦ ?_) (by simp)).trans ?_
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun b _ ↦ by simp [hi'.symm], mul_zero]
  · congr 1; rw [PMF.map_apply, tsum_fintype]
    exact (Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'.symm]) (by simp)).trans (by simp)

/-- Real product mass identity for `rekPairPMF`. -/
@[grind =]
theorem rekPairPMF_toReal (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (p : Fin m × Fin n) :
    (rekPairPMF A hA p).toReal = (rkRowPMF A hA p.1).toReal * (rekColPMF A hA p.2).toReal := by
  rw [rekPairPMF_apply, ENNReal.toReal_mul]

/-- Second-coordinate marginal of `rekPairPMF` is `rekColPMF`. -/
@[simp]
theorem map_snd_rekPairPMF (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    (rekPairPMF A hA).map Prod.snd = rekColPMF A hA := by
  ext j; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  refine (Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun i _ ↦ ?_) (by simp)).trans
    ?_
  · simp [hj'.symm]
  · simp only [↓reduceIte, rekPairPMF_apply, ← Finset.sum_mul]
    have hr : ∑ i : Fin m, rkRowPMF A hA i = 1 := by
      simpa [tsum_fintype] using (rkRowPMF A hA).tsum_coe
    rw [hr, one_mul]

end SamplingPMFs

/-! ### 3. Finite-State Expectation and Prefix-Step Independence Helpers -/

section ProbabilityHelpers

private lemma integral_pmf_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (D : PMF α) (g : α → ℝ) :
    ∫ a, g a ∂D.toMeasure = ∑ a : α, (D a).toReal * g a := by
  have hfin : D.support.Finite := Set.toFinite _
  rw [D.integral_toMeasure_eq_sum_of_support_finite hfin g]; simp_rw [smul_eq_mul]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  simp [(D.apply_eq_zero_iff a).mpr fun hmem ↦ ha (hfin.mem_toFinset.mpr hmem)]

private lemma integral_comp_eq_sum_pmf {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X P) {D : PMF α} (hmap : P.map X = D.toMeasure) (g : α → ℝ) :
    ∫ ω, g (X ω) ∂P = ∑ a : α, (D a).toReal * g a := by
  rw [← integral_map hX (Measurable.of_discrete (f := g)).aestronglyMeasurable, hmap,
    integral_pmf_fintype]

private lemma integrable_comp_finite {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {hist : Ω → H} (hhist : AEMeasurable hist P) (F : H → ℝ) :
    Integrable (fun ω ↦ F (hist ω)) P := by
  cases nonempty_fintype H
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ h : H, ‖F h‖ ≤ C := by
    by_cases hne : Nonempty H
    · exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun h ↦ ‖F h‖),
        fun h ↦ Finset.le_sup' (fun h ↦ ‖F h‖) (Finset.mem_univ h)⟩
    · exact ⟨0, fun h ↦ (hne ⟨h⟩).elim⟩
  exact Integrable.of_bound
    ((Measurable.of_discrete (f := F)).comp_aemeasurable hhist).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ hC (hist ω))

private lemma integral_indep_hist_step {Ω H α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {hist : Ω → H} {step : Ω → α} (hind : hist ⟂ᵢ[P] step)
    (hhist : AEMeasurable hist P) (hstep : AEMeasurable step P)
    {D : PMF α} (hmap : P.map step = D.toMeasure) (Φ : H → α → ℝ) :
    ∫ ω, Φ (hist ω) (step ω) ∂P = ∫ ω, (∑ a : α, (D a).toReal * Φ (hist ω) a) ∂P := by
  let g : H × α → ℝ := fun p ↦ Φ p.1 p.2
  rw [← integral_map (hhist.prodMk hstep) (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hhist hstep]
  have : IsProbabilityMeasure (P.map hist) := (hasLaw_map hhist).isProbabilityMeasure_iff.mp ‹_›
  have : IsProbabilityMeasure (P.map step) := (hasLaw_map hstep).isProbabilityMeasure_iff.mp ‹_›
  rw [integral_prod g
    (integrable_comp_finite (P := (P.map hist).prod (P.map step)) measurable_id.aemeasurable g)]
  have hinner : ∀ h : H, ∫ a, g (h, a) ∂(P.map step) = ∑ a : α, (D a).toReal * Φ h a := fun h ↦ by
    rw [hmap]; exact integral_pmf_fintype D (fun a ↦ Φ h a)
  simp_rw [hinner]; exact integral_map hhist (Measurable.of_discrete).aestronglyMeasurable

private lemma indepFun_prefix_step {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {idx : ℕ → Ω → α} (hind : iIndepFun idx P)
    (hmeas : ∀ k, AEMeasurable (idx k) P) (k : ℕ) :
    (fun ω (i : Fin k) ↦ idx i.val ω) ⟂ᵢ[P] (idx k) := by
  have hbase := hind.indepFun_finset₀ (Finset.range k) {k} (by simp) hmeas
  let φ : (∀ i : Finset.range k, α) → (Fin k → α) :=
    fun f j ↦ f ⟨j.val, Finset.mem_range.mpr j.isLt⟩
  let ψ : (∀ i : ({k} : Finset ℕ), α) → α := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
  have hφ : Measurable φ := Measurable.of_eval fun j ↦
    measurable_pi_apply (⟨j.val, Finset.mem_range.mpr j.isLt⟩ : Finset.range k)
  have hψ : Measurable ψ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  exact hbase.comp hφ hψ

private noncomputable def prefixTraj {α S : Type*} (stepFn : α → S → S) (s₀ : S) :
    (k : ℕ) → (Fin k → α) → S
  | 0, _ => s₀
  | k + 1, hist => stepFn (hist ⟨k, Nat.lt_succ_self k⟩)
      (prefixTraj stepFn s₀ k fun t ↦ hist t.castSucc)

private lemma integral_prefix_markov_step {Ω α S : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {idx : ℕ → Ω → α} (hmeas : ∀ t, AEMeasurable (idx t) P) (hind : iIndepFun idx P)
    {D : PMF α} (hlaw : ∀ t, P.map (idx t) = D.toMeasure) (stepFn : α → S → S) (s₀ : S)
    (iter : ℕ → Ω → S) (h0 : ∀ ω, iter 0 ω = s₀)
    (hsucc : ∀ t ω, iter (t + 1) ω = stepFn (idx t ω) (iter t ω)) (F : S → ℝ) (k : ℕ) :
    (∫ ω, F (iter (k + 1) ω) ∂P =
      ∫ ω, (∑ a : α, (D a).toReal * F (stepFn a (iter k ω))) ∂P) ∧
    Integrable (fun ω ↦ ∑ a : α, (D a).toReal * F (stepFn a (iter k ω))) P ∧
    Integrable (fun ω ↦ F (iter k ω)) P := by
  have htraj : ∀ t ω, iter t ω = prefixTraj stepFn s₀ t (fun j : Fin t ↦ idx j.val ω) := by
    intro t; induction t with
    | zero => exact h0
    | succ t ih => intro ω; simp only [hsucc, prefixTraj, ih]; rfl
  let hist : Ω → (Fin k → α) := fun ω j ↦ idx j.val ω
  have hhist : AEMeasurable hist P := aemeasurable_pi_iff.mpr fun j ↦ hmeas j.val
  let Φ : (Fin k → α) → α → ℝ := fun h a ↦ F (stepFn a (prefixTraj stepFn s₀ k h))
  have heq1 : (fun ω ↦ F (iter (k + 1) ω)) = fun ω ↦ Φ (hist ω) (idx k ω) := by
    ext ω; simp only [hsucc, htraj k ω, Φ, hist]
  have heq2 : (fun ω ↦ ∑ a : α, (D a).toReal * F (stepFn a (iter k ω))) =
      fun ω ↦ ∑ a : α, (D a).toReal * Φ (hist ω) a := by ext ω; simp only [htraj k ω, Φ, hist]
  have heq3 : (fun ω ↦ F (iter k ω)) = fun ω ↦ F (prefixTraj stepFn s₀ k (hist ω)) := by
    ext ω; simp only [htraj k ω, hist]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq1, heq2]
    exact integral_indep_hist_step (indepFun_prefix_step hind hmeas k) hhist (hmeas k) (hlaw k) Φ
  · rw [heq2]; exact integrable_comp_finite hhist fun h ↦ ∑ a : α, (D a).toReal * Φ h a
  · rw [heq3]; exact integrable_comp_finite hhist fun h ↦ F (prefixTraj stepFn s₀ k h)

private lemma geom_horizon_le_of_step {e : ℕ → ℝ} {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 ≤ c) (hstep : ∀ k, e (k + 1) ≤ ρ * e k + c) (k : ℕ) :
    e k ≤ ρ ^ k * e 0 + c / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  suffices htight : e k ≤ ρ ^ k * e 0 + c * ((1 - ρ ^ k) / (1 - ρ)) by
    refine htight.trans ?_
    have hfrac := div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 k)) h1m.le
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hfrac hc) _).trans_eq (by ring)
  induction k with
  | zero => simp
  | succ k ih =>
      refine (hstep k).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih hρ0) c).trans_eq ?_)
      field_simp [h1m.ne']; ring

private lemma iid_infinitePi {α : Type*} [MeasurableSpace α] (D : PMF α) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure) ∧
      (∀ k : ℕ, Measurable (fun ω : ℕ → α ↦ ω k)) ∧
      iIndepFun (fun (k : ℕ) (ω : ℕ → α) ↦ ω k)
        (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure) ∧
      (∀ k : ℕ, (Measure.infinitePi fun _ : ℕ ↦ D.toMeasure).map (fun ω : ℕ → α ↦ ω k) =
        D.toMeasure) :=
  ⟨inferInstance, fun k ↦ measurable_pi_apply k,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ D.toMeasure) (X := fun _ a ↦ a) (fun _ ↦ measurable_id),
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ D.toMeasure) k⟩

end ProbabilityHelpers

/-! ### 4. Randomized Kaczmarz (RK) and Section 1 Convergence Theorems -/

section RandomizedKaczmarz

variable {m n : ℕ}

/-- Single-row Kaczmarz update on row `i` of `A *ᵥ x = b`. -/
noncomputable def rkStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  x - ((rowVec A i ⬝ᵥ x - b i) / (rowVec A i ⬝ᵥ rowVec A i)) • rowVec A i

/-- Definitional formula for `rkStep`. -/
theorem rkStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m) (x : Fin n → ℝ) :
    rkStep A b i x = x - ((rowVec A i ⬝ᵥ x - b i) / (rowVec A i ⬝ᵥ rowVec A i)) • rowVec A i :=
  rfl

/-- Bridge equating `rkStep A b i x` with `Matrix.kaczmarzStep (rowVec A i) (b i) x`. -/
theorem rkStep_eq_kaczmarzStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (x : Fin n → ℝ) : rkStep A b i x = Matrix.kaczmarzStep (rowVec A i) (b i) x := rfl

/-- Randomized Kaczmarz trajectory driven by row-index sequence `idx : ℕ → Ω → Fin m`. -/
noncomputable def rkIter {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (idx : ℕ → Ω → Fin m) (x₀ : Fin n → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦ rkStep A b (idx k ω) (rkIter A b idx x₀ k ω)

/-- Initial iterate of `rkIter` is `x₀`. -/
@[simp, grind =]
theorem rkIter_zero {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (idx : ℕ → Ω → Fin m) (x₀ : Fin n → ℝ) (ω : Ω) : rkIter A b idx x₀ 0 ω = x₀ := rfl

/-- Successor step formula for `rkIter`. -/
@[simp, grind =]
theorem rkIter_succ {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (idx : ℕ → Ω → Fin m) (x₀ : Fin n → ℝ) (k : ℕ) (ω : Ω) :
    rkIter A b idx x₀ (k + 1) ω = rkStep A b (idx k ω) (rkIter A b idx x₀ k ω) := rfl

/-- Every row `rowVec A i` lies in the row space `Set.range Aᵀ.mulVec`. -/
theorem rowVec_mem_range_transpose (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i ∈ Set.range Aᵀ.mulVec := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl

/-- Single-step row-space invariance for `rkStep`. -/
theorem rkStep_sub_mem_range_transpose {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (i : Fin m) {x x_star : Fin n → ℝ} (hx : x - x_star ∈ Set.range Aᵀ.mulVec) :
    rkStep A b i x - x_star ∈ Set.range Aᵀ.mulVec := by
  rcases hx with ⟨u, hu⟩; rcases rowVec_mem_range_transpose A i with ⟨v, hv⟩
  refine ⟨u - ((rowVec A i ⬝ᵥ x - b i) / (rowVec A i ⬝ᵥ rowVec A i)) • v, ?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hv, rkStep_def]; abel

/-- Trajectory row-space invariance for `rkIter` when `x₀ - x_star ∈ Set.range Aᵀ.mulVec`. -/
theorem rkIter_sub_mem_range_transpose {Ω : Type*} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (idx : ℕ → Ω → Fin m) {x₀ x_star : Fin n → ℝ}
    (hx₀ : x₀ - x_star ∈ Set.range Aᵀ.mulVec) (k : ℕ) (ω : Ω) :
    rkIter A b idx x₀ k ω - x_star ∈ Set.range Aᵀ.mulVec := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact rkStep_sub_mem_range_transpose b (idx k ω) ih

/-- Exact single-row orthogonality identity around `A *ᵥ x_star = b_proj` with perturbed `b_tilde`.
-/
theorem dotProduct_rkStep_perturbed_sub {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m}
    (hi : rowVec A i ≠ 0) {b_proj : Fin m → ℝ} (b_tilde : Fin m → ℝ) {x_star : Fin n → ℝ}
    (hcons : A *ᵥ x_star = b_proj) (x : Fin n → ℝ) :
    (rkStep A b_tilde i x - x_star) ⬝ᵥ (rkStep A b_tilde i x - x_star) =
      (rkStep A b_proj i x - x_star) ⬝ᵥ (rkStep A b_proj i x - x_star) +
        (b_tilde i - b_proj i) ^ 2 / (rowVec A i ⬝ᵥ rowVec A i) := by
  have hii : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
  have hbi : rowVec A i ⬝ᵥ x_star = b_proj i := congrFun hcons i
  have horth : (rkStep A b_proj i x - x_star) ⬝ᵥ rowVec A i = 0 := by
    rw [dotProduct_comm, rkStep_eq_kaczmarzStep]
    exact Matrix.dotProduct_kaczmarzStep_sub_eq_zero hii hbi
  let c : ℝ := (b_tilde i - b_proj i) / (rowVec A i ⬝ᵥ rowVec A i)
  have hsplit : rkStep A b_tilde i x - x_star =
      (rkStep A b_proj i x - x_star) + c • rowVec A i := by
    ext j; simp only [rkStep_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]; ring
  have hstep : (c • rowVec A i) ⬝ᵥ (c • rowVec A i) =
      (b_tilde i - b_proj i) ^ 2 / (rowVec A i ⬝ᵥ rowVec A i) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; dsimp [c]; field_simp [hii]
  conv_lhs => rw [hsplit]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, horth,
    smul_eq_mul, mul_zero, add_zero, dotProduct_comm (rowVec A i), horth, smul_eq_mul, mul_zero,
    zero_add, hstep]

/-- Exact conditional expectation identity for one RK step on a consistent system `A *ᵥ x_star = b`.
-/
theorem sum_rkRowPMF_norm_sq_rkStep_sub {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {b : Fin m → ℝ} {x_star : Fin n → ℝ} (hcons : A *ᵥ x_star = b) (x : Fin n → ℝ) :
    (∑ i : Fin m, (rkRowPMF A hA i).toReal *
        ((rkStep A b i x - x_star) ⬝ᵥ (rkStep A b i x - x_star))) =
      (x - x_star) ⬝ᵥ (x - x_star) -
        ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A := by
  have hF : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  have hterm : ∀ i : Fin m,
      (rkRowPMF A hA i).toReal * ((rkStep A b i x - x_star) ⬝ᵥ (rkStep A b i x - x_star)) =
        (rkRowPMF A hA i).toReal * ((x - x_star) ⬝ᵥ (x - x_star)) -
          ((A *ᵥ (x - x_star)) i) ^ 2 / frobNormSq A := fun i ↦ by
    have hbi : rowVec A i ⬝ᵥ x_star = b i := congrFun hcons i
    have hres : (A *ᵥ (x - x_star)) i = rowVec A i ⬝ᵥ x - b i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hcons]; rfl
    by_cases hi : rowVec A i = 0
    · have hres0 : (A *ᵥ (x - x_star)) i = 0 := by
        change rowVec A i ⬝ᵥ (x - x_star) = 0; rw [hi, zero_dotProduct]
      rw [rkRowPMF_toReal, hres0]; simp [hi]
    · have hpyth := Matrix.dotProduct_sub_self_eq_kaczmarzStep_add hi hbi (x := x)
      dsimp only at hpyth; rw [← rkStep_eq_kaczmarzStep] at hpyth
      have hii : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
      rw [eq_sub_of_add_eq hpyth.symm, mul_sub, rkRowPMF_toReal, hres]
      congr 1; field_simp [hii, hF]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hp1 : ∑ i : Fin m, (rkRowPMF A hA i).toReal = 1 := by
    simp_rw [rkRowPMF_toReal, ← Finset.sum_div, sum_rowVec_dotProduct_eq_frobNormSq, div_self hF]
  have hnormA : ∑ i : Fin m, ((A *ᵥ (x - x_star)) i) ^ 2 =
      (A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star)) := by simp [dotProduct, sq]
  rw [hp1, one_mul, hnormA]

/-- Single-step expected contraction inequality for RK when `x - x_star ∈ Set.range Aᵀ.mulVec`. -/
theorem sum_rkRowPMF_norm_sq_rkStep_sub_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {b : Fin m → ℝ} {x_star : Fin n → ℝ} (hcons : A *ᵥ x_star = b) {x : Fin n → ℝ}
    (hx : x - x_star ∈ Set.range Aᵀ.mulVec) :
    (∑ i : Fin m, (rkRowPMF A hA i).toReal *
        ((rkStep A b i x - x_star) ⬝ᵥ (rkStep A b i x - x_star))) ≤
      rkContractionFactor A * ((x - x_star) ⬝ᵥ (x - x_star)) := by
  rw [sum_rkRowPMF_norm_sq_rkStep_sub hA hcons x, rkContractionFactor_def, sub_mul, one_mul]
  have hFpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
  have hdiv : A.minPosSingularValue ^ 2 / frobNormSq A * ((x - x_star) ⬝ᵥ (x - x_star)) ≤
      ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sq_minPosSingularValue_mul_dotProduct_le hx) hFpos.le
  linarith

/-- **Linear convergence in expectation of Randomized Kaczmarz on consistent systems**. -/
theorem expected_norm_sq_rkIter_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {b : Fin m → ℝ}
    {x_star : Fin n → ℝ} (hcons : A *ᵥ x_star = b) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ - x_star ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - x_star)‖ ^ 2 ∂P ≤
      (1 - A.minPosSingularValue ^ 2 / frobNormSq A) ^ k *
        ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 := by
  simp_rw [norm_toLp_sq_eq_dotProduct, ← rkContractionFactor_def]
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨hstep_eq, hint1, hint0⟩ := integral_prefix_markov_step hmeas hind hlaw
        (rkStep A b) x₀ (rkIter A b idx x₀) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun x ↦ (x - x_star) ⬝ᵥ (x - x_star)) k
      rw [hstep_eq]
      refine (integral_mono hint1 (hint0.const_mul _) fun ω ↦
        sum_rkRowPMF_norm_sq_rkStep_sub_le hA hcons
          (rkIter_sub_mem_range_transpose b idx hx₀ k ω)).trans ?_
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left ih (rkContractionFactor_nonneg A)).trans_eq (by ring)

/-- Specialization of consistent RK convergence to `leastSquaresSol A b`. -/
theorem expected_norm_sq_rkIter_sub_leastSquaresSol_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    {b : Fin m → ℝ} (hcons : ∃ x : Fin n → ℝ, A *ᵥ x = b) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      (1 - A.minPosSingularValue ^ 2 / frobNormSq A) ^ k *
        ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 := by
  rcases hx₀ with ⟨u, rfl⟩; rcases leastSquaresSol_mem_range_transpose A b with ⟨v, hv⟩
  exact expected_norm_sq_rkIter_sub_le hA (mulVec_leastSquaresSol_of_consistent hcons)
    ⟨u - v, by rw [Matrix.mulVec_sub, hv]⟩ hmeas hind hlaw k

private lemma sum_sq_singularValues_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.toEuclideanLin.singularValues 0) ^ 2 + (A.toEuclideanLin.singularValues 1) ^ 2 =
      frobNormSq A := by
  open scoped Matrix.Norms.Frobenius in
  have hsum := A.frobenius_norm_sub_truncatedSVD_sq 0
  rw [Matrix.truncatedSVD_zero, sub_zero, ← frobNormSq_eq_frobenius_norm_sq,
    Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _] at hsum
  have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
  have heq : (∑ j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
      (A.toEuclideanLin.singularValues j.val) ^ 2) =
      ∑ j : Fin 2, (A.toEuclideanLin.singularValues j.val) ^ 2 :=
    Fintype.sum_equiv (finCongr hcard) _ _ fun _ ↦ rfl
  rw [heq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hsum
  exact hsum.symm

/-- **Counterexample to consistent RK convergence without `x₀ - x_star ∈ range(Aᵀ)`**. -/
theorem counterexample_rkconvergence_without_rowspace :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
    let b : Fin 2 → ℝ := ![1, 1]; let x_star : Fin 2 → ℝ := ![1, 1]
    let x₀ : Fin 2 → ℝ := ![1, 0]; let idx : ℕ → (ℕ → Fin 2) → Fin 2 := fun k ω ↦ ω k
    ∃ hA : A ≠ 0,
      (∀ i : Fin 2, rowVec A i ≠ 0) ∧ A *ᵥ x_star = b ∧ x₀ ∈ Set.range Aᵀ.mulVec ∧
      (let P := Measure.infinitePi fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure
       ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 ∂P = 1 ∧
       (1 - A.minPosSingularValue ^ 2 / frobNormSq A) ^ 1 *
         ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 = 0 ∧
       ¬ (∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 ∂P ≤
            (1 - A.minPosSingularValue ^ 2 / frobNormSq A) ^ 1 *
              ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2)) := by
  intro A b x_star x₀ idx
  have hA : A ≠ 0 := fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h
  refine ⟨hA, fun i h0 ↦ ?_, ?_, ⟨![1, 0], ?_⟩, ?_⟩
  · fin_cases i <;> simpa [A, rowVec_def] using congrFun h0 0
  · ext i; fin_cases i <;> simp [A, b, x_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [A, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · dsimp only; set P := Measure.infinitePi fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure
    have : IsProbabilityMeasure P := (iid_infinitePi (rkRowPMF A hA)).1
    have hstep : ∀ i : Fin 2, rkStep A b i x₀ = x₀ := fun i ↦ by
      fin_cases i <;> ext j <;> fin_cases j <;>
        simp [rkStep_def, A, b, x₀, rowVec_def, dotProduct, Fin.sum_univ_two]
    have herr : ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_dotProduct]; simp [x₀, x_star, dotProduct, Fin.sum_univ_two]
    have hlhs : ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 ∂P = 1 := by
      have hconst : ∀ ω : ℕ → Fin 2,
          ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 = 1 := fun ω ↦ by
        rw [rkIter_succ, rkIter_zero, hstep, herr]
      simp_rw [hconst]; simp
    have hfrob : frobNormSq A = 2 := by simp [frobNormSq_def, A, Fin.sum_univ_two]; norm_num
    have hσ : A.minPosSingularValue ^ 2 = 2 := by
      have hrank_pos : 0 < A.rank := by
        have hpos := Matrix.minPosSingularValue_pos_iff.mpr hA
        rw [Matrix.minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
          ← A.rank_eq_finrank_range_toEuclideanLin] at hpos; omega
      have hrank1 : A.rank = 1 := le_antisymm (by
        rw [A.rank_eq_finrank_range_toEuclideanLin]
        let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
        have hsub : LinearMap.range A.toEuclideanLin ≤ Submodule.span ℝ {w} := by
          rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
          refine ⟨v 0, ?_⟩; apply WithLp.ofLp_injective 2; ext i
          fin_cases i <;> simp [A, w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            dotProduct, Fin.sum_univ_two]
        exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton (by
          intro hw; simpa [w] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hw)).le)
        hrank_pos
      have hσ1 : A.toEuclideanLin.singularValues 1 = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← A.rank_eq_finrank_range_toEuclideanLin, hrank1]
      have hsum := sum_sq_singularValues_fin_two A
      rw [hσ1, hfrob, zero_pow two_ne_zero, add_zero] at hsum
      rw [Matrix.minPosSingularValue_def, hrank1, Nat.sub_self, hsum]
    have hrhs : (1 - A.minPosSingularValue ^ 2 / frobNormSq A) ^ 1 *
        ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 = 0 := by rw [hσ, hfrob]; norm_num
    exact ⟨hlhs, hrhs, by linarith⟩

/-- Exact conditional expectation identity for one RK step around `leastSquaresSol A b` on a
possibly inconsistent system. -/
theorem sum_rkRowPMF_norm_sq_rkStep_inconsistent {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    let x_star := leastSquaresSol A b
    (∑ i : Fin m, (rkRowPMF A hA i).toReal *
        ((rkStep A b i x - x_star) ⬝ᵥ (rkStep A b i x - x_star))) =
      (x - x_star) ⬝ᵥ (x - x_star) -
        ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A +
        ∑ i : Fin m,
          if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A := by
  intro x_star; have hF : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  let b_proj : Fin m → ℝ := A *ᵥ x_star; have hcons_proj : A *ᵥ x_star = b_proj := rfl
  have hterm : ∀ i : Fin m,
      (rkRowPMF A hA i).toReal * ((rkStep A b i x - x_star) ⬝ᵥ (rkStep A b i x - x_star)) =
        (rkRowPMF A hA i).toReal *
            ((rkStep A b_proj i x - x_star) ⬝ᵥ (rkStep A b_proj i x - x_star)) +
          (if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A) := fun i ↦ by
    by_cases hi : rowVec A i = 0
    · rw [rkRowPMF_toReal]; simp [hi]
    · simp only [hi, ↓reduceIte]
      rw [dotProduct_rkStep_perturbed_sub hi b hcons_proj x, mul_add]; congr 1
      have hii : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
      have hsq : (b i - b_proj i) ^ 2 = ((A *ᵥ x_star - b) i) ^ 2 := by
        simp only [b_proj, Pi.sub_apply]; ring
      rw [rkRowPMF_toReal, hsq]; field_simp [hii, hF]
  simp_rw [hterm, Finset.sum_add_distrib]; rw [sum_rkRowPMF_norm_sq_rkStep_sub hA hcons_proj x]

private lemma expected_rkIter_inconsistent_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) (k : ℕ) :
    let x_star := leastSquaresSol A b
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ (k + 1) ω - x_star)‖ ^ 2 ∂P ≤
      rkContractionFactor A *
          (∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - x_star)‖ ^ 2 ∂P) +
        ∑ i : Fin m,
          if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A := by
  intro x_star; simp_rw [norm_toLp_sq_eq_dotProduct]
  rcases hx₀ with ⟨u₀, rfl⟩; rcases leastSquaresSol_mem_range_transpose A b with ⟨v₀, hv₀⟩
  have hdiff₀ : Aᵀ *ᵥ u₀ - x_star ∈ Set.range Aᵀ.mulVec := ⟨u₀ - v₀, by rw [Matrix.mulVec_sub, hv₀]⟩
  obtain ⟨hstep_eq, hint1, hint0⟩ := integral_prefix_markov_step hmeas hind hlaw
    (rkStep A b) (Aᵀ *ᵥ u₀) (rkIter A b idx (Aᵀ *ᵥ u₀)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x ↦ (x - x_star) ⬝ᵥ (x - x_star)) k
  rw [hstep_eq]
  let c : ℝ := ∑ i : Fin m,
    if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A
  have hint_rhs : Integrable (fun ω ↦ rkContractionFactor A *
      ((rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star) ⬝ᵥ
        (rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star)) + c) P :=
    (hint0.const_mul (rkContractionFactor A)).add (integrable_const c)
  refine (integral_mono hint1 hint_rhs fun ω ↦ ?_).trans_eq ?_
  · have hid := sum_rkRowPMF_norm_sq_rkStep_inconsistent hA b (rkIter A b idx (Aᵀ *ᵥ u₀) k ω)
    dsimp only at hid; rw [hid]
    have hFpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
    have hcoerc := sq_minPosSingularValue_mul_dotProduct_le
      (rkIter_sub_mem_range_transpose b idx hdiff₀ k ω)
    have hdiv : A.minPosSingularValue ^ 2 / frobNormSq A *
        ((rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star) ⬝ᵥ
          (rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star)) ≤
        ((A *ᵥ (rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star)) ⬝ᵥ
          (A *ᵥ (rkIter A b idx (Aᵀ *ᵥ u₀) k ω - x_star))) / frobNormSq A := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcoerc hFpos.le
    rw [rkContractionFactor_def, sub_mul, one_mul]; linarith
  · rw [integral_add (hint0.const_mul (rkContractionFactor A)) (integrable_const c),
      integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **Tight convergence horizon for Randomized Kaczmarz on inconsistent systems**. -/
theorem expected_norm_sq_rkIter_inconsistent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
        ‖WithLp.toLp 2 (A *ᵥ leastSquaresSol A b - b)‖ ^ 2 / A.minPosSingularValue ^ 2 := by
  let x_star := leastSquaresSol A b
  let e : ℕ → ℝ := fun t ↦ ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ t ω - x_star)‖ ^ 2 ∂P
  let c : ℝ := ‖WithLp.toLp 2 (A *ᵥ x_star - b)‖ ^ 2 / frobNormSq A
  have hFpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
  have hσpos : 0 < A.minPosSingularValue ^ 2 :=
    sq_pos_of_pos (Matrix.minPosSingularValue_pos_iff.mpr hA)
  have hstep : ∀ t, e (t + 1) ≤ rkContractionFactor A * e t + c := fun t ↦ by
    refine (expected_rkIter_inconsistent_step hA b hx₀ hmeas hind hlaw t).trans
      (add_le_add_right ?_ _)
    have hle : (∑ i : Fin m,
        if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A) ≤
        ∑ i : Fin m, ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [div_nonneg (sq_nonneg _) hFpos.le, le_rfl]
    refine hle.trans_eq ?_
    rw [← Finset.sum_div]; congr 1; rw [norm_toLp_sq_eq_dotProduct]; simp [dotProduct, sq]
  have hrec := geom_horizon_le_of_step (rkContractionFactor_nonneg A)
    (rkContractionFactor_lt_one hA) (div_nonneg (sq_nonneg _) hFpos.le) hstep k
  have he0 : e 0 = ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 := by simp [e]
  have hratio : c / (1 - rkContractionFactor A) =
      ‖WithLp.toLp 2 (A *ᵥ x_star - b)‖ ^ 2 / A.minPosSingularValue ^ 2 := by
    dsimp only [c]; rw [rkContractionFactor_def, sub_sub_cancel]; field_simp [hFpos.ne', hσpos.ne']
  rwa [he0, hratio] at hrec

/-- **Needell max-row convergence horizon for noisy Randomized Kaczmarz**. -/
theorem expected_norm_sq_rkIter_needell_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : Fin m → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ i : Fin m, rowVec A i ≠ 0 →
      |rowVec A i ⬝ᵥ leastSquaresSol A b - b i| ^ 2 / (rowVec A i ⬝ᵥ rowVec A i) ≤ γ) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
        (frobNormSq A / A.minPosSingularValue ^ 2) * γ := by
  let x_star := leastSquaresSol A b
  let e : ℕ → ℝ := fun t ↦ ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ t ω - x_star)‖ ^ 2 ∂P
  have hFpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
  have hσpos : 0 < A.minPosSingularValue ^ 2 :=
    sq_pos_of_pos (Matrix.minPosSingularValue_pos_iff.mpr hA)
  have hstep : ∀ t, e (t + 1) ≤ rkContractionFactor A * e t + γ := fun t ↦ by
    refine (expected_rkIter_inconsistent_step hA b hx₀ hmeas hind hlaw t).trans
      (add_le_add_right ?_ _)
    have hle : (∑ i : Fin m,
        if rowVec A i = 0 then 0 else ((A *ᵥ x_star - b) i) ^ 2 / frobNormSq A) ≤
        ∑ i : Fin m, (rkRowPMF A hA i).toReal * γ := Finset.sum_le_sum fun i _ ↦ by
      by_cases hi : rowVec A i = 0
      · rw [rkRowPMF_toReal]; simp [hi]
      · simp only [hi, ↓reduceIte]
        have hii_pos : 0 < rowVec A i ⬝ᵥ rowVec A i :=
          lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg (rowVec A i))
            (Ne.symm (Matrix.dotProduct_self_ne_zero_iff.mpr hi))
        have hbi := hγ i hi; rw [sq_abs] at hbi
        have hres : (A *ᵥ x_star - b) i = rowVec A i ⬝ᵥ x_star - b i := rfl
        rw [hres, rkRowPMF_toReal]
        refine (?_ : _ = ((rowVec A i ⬝ᵥ rowVec A i) / frobNormSq A) *
          ((rowVec A i ⬝ᵥ x_star - b i) ^ 2 / (rowVec A i ⬝ᵥ rowVec A i))).trans_le
          (mul_le_mul_of_nonneg_left hbi (div_nonneg hii_pos.le hFpos.le))
        field_simp [hii_pos.ne', hFpos.ne']
    refine hle.trans_eq ?_
    rw [← Finset.sum_mul]
    have hp1 : ∑ i : Fin m, (rkRowPMF A hA i).toReal = 1 := by
      simp_rw [rkRowPMF_toReal, ← Finset.sum_div, sum_rowVec_dotProduct_eq_frobNormSq,
        div_self hFpos.ne']
    rw [hp1, one_mul]
  have hrec := geom_horizon_le_of_step (rkContractionFactor_nonneg A)
    (rkContractionFactor_lt_one hA) hγ0 hstep k
  have he0 : e 0 = ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 := by simp [e]
  have hratio : γ / (1 - rkContractionFactor A) =
      (frobNormSq A / A.minPosSingularValue ^ 2) * γ := by
    rw [rkContractionFactor_def, sub_sub_cancel]; field_simp [hFpos.ne', hσpos.ne']
  rwa [he0, hratio] at hrec

/-- Maximum normalized squared residual over nonzero rows of `(A, b)`. -/
noncomputable def needellMaxRowRatio (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin m ↦
    if rowVec A i = 0 then 0
    else |rowVec A i ⬝ᵥ leastSquaresSol A b - b i| ^ 2 / (rowVec A i ⬝ᵥ rowVec A i)

/-- Definitional formula for `needellMaxRowRatio`. -/
theorem needellMaxRowRatio_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    needellMaxRowRatio A b = Finset.univ.fold max 0 fun i : Fin m ↦
      if rowVec A i = 0 then 0
      else |rowVec A i ⬝ᵥ leastSquaresSol A b - b i| ^ 2 / (rowVec A i ⬝ᵥ rowVec A i) := rfl

/-- `needellMaxRowRatio A b` is unconditionally nonnegative. -/
theorem needellMaxRowRatio_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    0 ≤ needellMaxRowRatio A b := by
  rw [needellMaxRowRatio_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- `needellMaxRowRatio A b` bounds every nonzero row's normalized squared residual. -/
theorem ratio_le_needellMaxRowRatio (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {i : Fin m}
    (hi : rowVec A i ≠ 0) :
    |rowVec A i ⬝ᵥ leastSquaresSol A b - b i| ^ 2 / (rowVec A i ⬝ᵥ rowVec A i) ≤
      needellMaxRowRatio A b := by
  rw [needellMaxRowRatio_def, Finset.le_fold_max]
  exact Or.inr ⟨i, Finset.mem_univ i, by simp [hi]⟩

/-- Closed-form Needell max-row horizon bound in terms of `needellMaxRowRatio A b`. -/
theorem expected_norm_sq_rkIter_needellMaxRowRatio_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : Fin m → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) {idx : ℕ → Ω → Fin m}
    (hmeas : ∀ k, AEMeasurable (idx k) P) (hind : iIndepFun idx P)
    (hlaw : ∀ k, P.map (idx k) = (rkRowPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ k ω - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
        (frobNormSq A / A.minPosSingularValue ^ 2) * needellMaxRowRatio A b :=
  expected_norm_sq_rkIter_needell_le hA b hx₀ hmeas hind hlaw
    (needellMaxRowRatio_nonneg A b) (fun _ hi ↦ ratio_le_needellMaxRowRatio A b hi) k

/-- **Counterexample to the unsquared noisy Randomized Kaczmarz horizon formula**. -/
theorem counterexample_noisy_rk_unsquared_horizon :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 0], ![0, 1]]
    let b : Fin 3 → ℝ := ![4, -4, 0]; let x₀ : Fin 2 → ℝ := 0
    let idx : ℕ → (ℕ → Fin 3) → Fin 3 := fun k ω ↦ ω k
    ∃ hA : A ≠ 0,
      Function.Injective A.mulVec ∧ (∀ i : Fin 3, rowVec A i ≠ 0) ∧
      x₀ ∈ Set.range Aᵀ.mulVec ∧ leastSquaresSol A b = 0 ∧
      (let x_star := leastSquaresSol A b
       let P := Measure.infinitePi fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure
       let unsquaredHorizon := Finset.univ.sup' Finset.univ_nonempty
         (fun i : Fin 3 ↦ |rowVec A i ⬝ᵥ x_star - b i| / (rowVec A i ⬝ᵥ rowVec A i))
       ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 ∂P = 32 / 3 ∧
       rkContractionFactor A ^ 1 * ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 + unsquaredHorizon = 4 ∧
       ¬ (∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - x_star)‖ ^ 2 ∂P ≤
            rkContractionFactor A ^ 1 * ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 + unsquaredHorizon)) := by
  intro A b x₀ idx
  have hA : A ≠ 0 := fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h
  have hinj : Function.Injective A.mulVec := fun u v huv ↦ by
    have h0 := congrFun huv 0; have h2 := congrFun huv 2
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, zero_mul, add_zero,
      zero_add] at h0 h2
    ext j; fin_cases j <;> assumption
  have hrows : ∀ i : Fin 3, rowVec A i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · simpa [A, rowVec_def] using congrFun h0 0
    · simpa [A, rowVec_def] using congrFun h0 0
    · simpa [A, rowVec_def] using congrFun h0 1
  have hAb : Aᵀ *ᵥ b = 0 := by
    ext j; fin_cases j <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hx_star : leastSquaresSol A b = 0 := by
    have hls : A.IsLeastSquaresSol (WithLp.toLp 2 b) 0 := by
      rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, hAb]
    have h0eq : (0 : EuclideanSpace ℝ (Fin 2)) = A.pinv.toEuclideanLin (WithLp.toLp 2 b) :=
      (A.norm_eq_norm_pinv_iff_eq hls).mp
        (le_antisymm (by simp) (A.norm_pinv_toEuclideanLin_le hls))
    exact (congrArg (WithLp.ofLp (p := 2)) h0eq).symm
  refine ⟨hA, hinj, hrows, ⟨0, by simp [x₀]⟩, hx_star, ?_⟩; dsimp only
  set P := Measure.infinitePi fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure
  obtain ⟨_, hmeas, _, hlaw⟩ := iid_infinitePi (rkRowPMF A hA)
  have hfrob : frobNormSq A = 3 := by
    simp [frobNormSq_def, A, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  have hlhs : ∫ ω, ‖WithLp.toLp 2 (rkIter A b idx x₀ 1 ω - leastSquaresSol A b)‖ ^ 2 ∂P =
      32 / 3 := by
    simp_rw [hx_star, sub_zero, rkIter_succ, rkIter_zero]
    rw [integral_comp_eq_sum_pmf (hmeas 0).aemeasurable (hlaw 0)
      (fun i : Fin 3 ↦ ‖WithLp.toLp 2 (rkStep A b i x₀)‖ ^ 2)]
    simp_rw [norm_toLp_sq_eq_dotProduct, rkRowPMF_toReal, hfrob]; rw [Fin.sum_univ_three]
    simp [rkStep_def, A, b, x₀, rowVec_def, dotProduct, Fin.sum_univ_two]; norm_num
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin 3 ↦ |rowVec A i ⬝ᵥ (0 : Fin 2 → ℝ) - b i| /
        (rowVec A i ⬝ᵥ rowVec A i)) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [A, b, dotProduct, Fin.sum_univ_two]
    · have h0 := Finset.le_sup'
        (f := fun i : Fin 3 ↦ |rowVec A i ⬝ᵥ (0 : Fin 2 → ℝ) - b i| /
          (rowVec A i ⬝ᵥ rowVec A i)) (Finset.mem_univ (0 : Fin 3))
      have hv0 : |rowVec A 0 ⬝ᵥ (0 : Fin 2 → ℝ) - b 0| / (rowVec A 0 ⬝ᵥ rowVec A 0) = 4 := by
        simp [A, b, dotProduct, Fin.sum_univ_two]
      linarith
  have hrhs : rkContractionFactor A ^ 1 * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ |rowVec A i ⬝ᵥ leastSquaresSol A b - b i| /
          (rowVec A i ⬝ᵥ rowVec A i)) = 4 := by simp_rw [hx_star]; rw [hsup]; simp [x₀]
  exact ⟨hlhs, hrhs, by linarith⟩

end RandomizedKaczmarz

/-! ### 5. Randomized Extended Kaczmarz (REK) and Section 2 Convergence -/

section RandomizedExtendedKaczmarz

variable {m n : ℕ}

/-- Auxiliary `z`-update of REK projecting onto `{z | colVec A j ⬝ᵥ z = 0}`. -/
noncomputable def rekZStep (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (z : Fin m → ℝ) :
    Fin m → ℝ :=
  z - ((colVec A j ⬝ᵥ z) / (colVec A j ⬝ᵥ colVec A j)) • colVec A j

/-- Definitional formula for `rekZStep`. -/
theorem rekZStep_def (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (z : Fin m → ℝ) :
    rekZStep A j z = z - ((colVec A j ⬝ᵥ z) / (colVec A j ⬝ᵥ colVec A j)) • colVec A j := rfl

/-- `rekZStep A j z` coincides with `rkStep Aᵀ 0 j z`. -/
@[simp, grind =]
theorem rekZStep_eq_rkStep_transpose (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (z : Fin m → ℝ) :
    rekZStep A j z = rkStep Aᵀ 0 j z := by simp [rekZStep_def, rkStep_def]

/-- Primary `x`-update of REK using the updated auxiliary iterate `zNext`. -/
noncomputable def rekXStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (zNext : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - ((rowVec A i ⬝ᵥ x - b i + zNext i) / (rowVec A i ⬝ᵥ rowVec A i)) • rowVec A i

/-- Definitional formula for `rekXStep`. -/
theorem rekXStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (zNext : Fin m → ℝ) (x : Fin n → ℝ) :
    rekXStep A b i zNext x =
      x - ((rowVec A i ⬝ᵥ x - b i + zNext i) / (rowVec A i ⬝ᵥ rowVec A i)) • rowVec A i := rfl

/-- `rekXStep A b i zNext x` coincides with `rkStep A (b - zNext) i x`. -/
@[simp, grind =]
theorem rekXStep_eq_rkStep_sub (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin m)
    (zNext : Fin m → ℝ) (x : Fin n → ℝ) :
    rekXStep A b i zNext x = rkStep A (b - zNext) i x := by
  simp only [rekXStep_def, rkStep_def, Pi.sub_apply]; congr 3; ring

/-- Paired single-iteration REK update `(z', rekXStep A b ij.1 z' zx.2)`. -/
noncomputable def rekStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ij : Fin m × Fin n)
    (zx : (Fin m → ℝ) × (Fin n → ℝ)) : (Fin m → ℝ) × (Fin n → ℝ) :=
  let z' := rekZStep A ij.2 zx.1; (z', rekXStep A b ij.1 z' zx.2)

/-- Definitional formula for `rekStep`. -/
theorem rekStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ij : Fin m × Fin n)
    (zx : (Fin m → ℝ) × (Fin n → ℝ)) :
    rekStep A b ij zx = (let z' := rekZStep A ij.2 zx.1; (z', rekXStep A b ij.1 z' zx.2)) := rfl

/-- First (`z`) component of `rekStep`. -/
@[simp, grind =]
theorem rekStep_fst (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ij : Fin m × Fin n)
    (zx : (Fin m → ℝ) × (Fin n → ℝ)) : (rekStep A b ij zx).1 = rekZStep A ij.2 zx.1 := rfl

/-- Second (`x`) component of `rekStep`. -/
@[simp, grind =]
theorem rekStep_snd (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ij : Fin m × Fin n)
    (zx : (Fin m → ℝ) × (Fin n → ℝ)) :
    (rekStep A b ij zx).2 = rekXStep A b ij.1 (rekZStep A ij.2 zx.1) zx.2 := rfl

/-- Randomized Extended Kaczmarz trajectory driven by pair-index sequence `ij`. -/
noncomputable def rekIter {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ij : ℕ → Ω → Fin m × Fin n) (zx₀ : (Fin m → ℝ) × (Fin n → ℝ)) :
    ℕ → Ω → (Fin m → ℝ) × (Fin n → ℝ)
  | 0 => fun _ ↦ zx₀
  | k + 1 => fun ω ↦ rekStep A b (ij k ω) (rekIter A b ij zx₀ k ω)

/-- Initial iterate of `rekIter` is `zx₀`. -/
@[simp, grind =]
theorem rekIter_zero {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ij : ℕ → Ω → Fin m × Fin n) (zx₀ : (Fin m → ℝ) × (Fin n → ℝ)) (ω : Ω) :
    rekIter A b ij zx₀ 0 ω = zx₀ := rfl

/-- Successor step formula for `rekIter`. -/
@[simp, grind =]
theorem rekIter_succ {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ij : ℕ → Ω → Fin m × Fin n) (zx₀ : (Fin m → ℝ) × (Fin n → ℝ)) (k : ℕ) (ω : Ω) :
    rekIter A b ij zx₀ (k + 1) ω = rekStep A b (ij k ω) (rekIter A b ij zx₀ k ω) := rfl

/-- The `z`-component of `rekIter` coincides pathwise with `rkIter Aᵀ 0 (fun k ω ↦ (ij k ω).2) z₀`.
-/
theorem rekIter_fst_eq_rkIter_transpose {Ω : Type*} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ij : ℕ → Ω → Fin m × Fin n) (z₀ : Fin m → ℝ) (x₀ : Fin n → ℝ) (k : ℕ) (ω : Ω) :
    (rekIter A b ij (z₀, x₀) k ω).1 = rkIter Aᵀ 0 (fun t ω' ↦ (ij t ω').2) z₀ k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rekIter_succ, rkIter_succ, ih]

/-- If `z₀ - b ∈ Set.range A.mulVec`, then `z₀ - orthResidual A b ∈ Set.range A.mulVec`. -/
theorem sub_orthResidual_mem_range_of_sub_mem_range {A : Matrix (Fin m) (Fin n) ℝ}
    {b z₀ : Fin m → ℝ} (hz₀ : z₀ - b ∈ Set.range A.mulVec) :
    z₀ - orthResidual A b ∈ Set.range A.mulVec := by
  rcases hz₀ with ⟨u, hu⟩; refine ⟨u + leastSquaresSol A b, ?_⟩
  rw [Matrix.mulVec_add, hu, orthResidual_eq_sub]; abel

/-- Column-space invariance for the `z`-iterates of REK when `z₀ - b ∈ Set.range A.mulVec`. -/
theorem rekIter_z_sub_mem_range {Ω : Type*} {A : Matrix (Fin m) (Fin n) ℝ} {b z₀ : Fin m → ℝ}
    (hz₀ : z₀ - b ∈ Set.range A.mulVec) (ij : ℕ → Ω → Fin m × Fin n) (x₀ : Fin n → ℝ)
    (k : ℕ) (ω : Ω) :
    (rekIter A b ij (z₀, x₀) k ω).1 - orthResidual A b ∈ Set.range A.mulVec := by
  rw [rekIter_fst_eq_rkIter_transpose]
  have hz₀' : z₀ - orthResidual A b ∈ Set.range (Aᵀ)ᵀ.mulVec := by
    simpa using sub_orthResidual_mem_range_of_sub_mem_range hz₀
  simpa using rkIter_sub_mem_range_transpose 0 (fun t ω' ↦ (ij t ω').2) hz₀' k ω

/-- Row-space invariance for the `x`-iterates of REK when `x₀ ∈ Set.range Aᵀ.mulVec`. -/
theorem rekIter_x_sub_mem_range_transpose {Ω : Type*} {A : Matrix (Fin m) (Fin n) ℝ}
    (b z₀ : Fin m → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec)
    (ij : ℕ → Ω → Fin m × Fin n) (k : ℕ) (ω : Ω) :
    (rekIter A b ij (z₀, x₀) k ω).2 - leastSquaresSol A b ∈ Set.range Aᵀ.mulVec := by
  induction k with
  | zero =>
      rcases hx₀ with ⟨u, rfl⟩; rcases leastSquaresSol_mem_range_transpose A b with ⟨v, hv⟩
      exact ⟨u - v, by rw [Matrix.mulVec_sub, hv, rekIter_zero]⟩
  | succ k ih =>
      simp only [rekIter_succ, rekStep_snd, rekXStep_eq_rkStep_sub]
      exact rkStep_sub_mem_range_transpose _ _ ih

/-- **Linear convergence in expectation of the REK auxiliary `z`-iterates to `orthResidual A b`**.
-/
theorem expected_norm_sq_rekIter_z_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {b z₀ : Fin m → ℝ}
    (hz₀ : z₀ - b ∈ Set.range A.mulVec) (x₀ : Fin n → ℝ) {ij : ℕ → Ω → Fin m × Fin n}
    (hmeas : ∀ k, AEMeasurable (ij k) P) (hind : iIndepFun ij P)
    (hlaw : ∀ k, P.map (ij k) = (rekPairPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) k ω).1 - orthResidual A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 := by
  simp_rw [rekIter_fst_eq_rkIter_transpose]
  have hAT : Aᵀ ≠ 0 := by simpa using hA
  have hz₀' : z₀ - orthResidual A b ∈ Set.range (Aᵀ)ᵀ.mulVec := by
    simpa using sub_orthResidual_mem_range_of_sub_mem_range hz₀
  let colIdx : ℕ → Ω → Fin n := fun t ω ↦ (ij t ω).2
  have hlaw_col : ∀ t, P.map (colIdx t) = (rkRowPMF Aᵀ hAT).toMeasure := fun t ↦ by
    change P.map (Prod.snd ∘ ij t) = (rkRowPMF Aᵀ hAT).toMeasure
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hmeas t), hlaw t,
      PMF.toMeasure_map (rekPairPMF A hA) (f := Prod.snd) measurable_snd, map_snd_rekPairPMF,
      rekColPMF_eq_rkRowPMF_transpose]
  have hconv := expected_norm_sq_rkIter_sub_le hAT (transpose_mulVec_orthResidual A b) hz₀'
    (idx := colIdx) (fun t ↦ measurable_snd.comp_aemeasurable (hmeas t))
    (hind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)) hlaw_col k
  simpa [colIdx, rkContractionFactor_def, minPosSingularValue_transpose,
    frobNormSq_transpose] using hconv

/-- Conditional expectation identity over `(i, j) ~ rekPairPMF A hA` for one paired REK step. -/
theorem sum_rekPairPMF_norm_sq_rekXStep_sub {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : Fin m → ℝ) {z : Fin m → ℝ} (hz : z - orthResidual A b ∈ Set.range A.mulVec)
    (x : Fin n → ℝ) :
    let x_star := leastSquaresSol A b; let z_star := orthResidual A b
    (∑ p : Fin m × Fin n, (rekPairPMF A hA p).toReal *
        ((rekXStep A b p.1 (rekZStep A p.2 z) x - x_star) ⬝ᵥ
          (rekXStep A b p.1 (rekZStep A p.2 z) x - x_star))) =
      (x - x_star) ⬝ᵥ (x - x_star) -
        ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A +
        (∑ j : Fin n, (rekColPMF A hA j).toReal *
            ((rekZStep A j z - z_star) ⬝ᵥ (rekZStep A j z - z_star))) / frobNormSq A := by
  intro x_star z_star; have hF : frobNormSq A ≠ 0 := (frobNormSq_pos_iff.mpr hA).ne'
  let b_proj : Fin m → ℝ := b - z_star
  have hcons_proj : A *ᵥ x_star = b_proj := mulVec_leastSquaresSol_eq_sub_orthResidual A b
  have hrow_sum : ∀ z' : Fin m → ℝ, z' - z_star ∈ Set.range A.mulVec →
      (∑ i : Fin m, (rkRowPMF A hA i).toReal *
          ((rekXStep A b i z' x - x_star) ⬝ᵥ (rekXStep A b i z' x - x_star))) =
        (x - x_star) ⬝ᵥ (x - x_star) -
          ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A +
          ((z' - z_star) ⬝ᵥ (z' - z_star)) / frobNormSq A := fun z' hz' ↦ by
    have hterm : ∀ i : Fin m,
        (rkRowPMF A hA i).toReal *
            ((rekXStep A b i z' x - x_star) ⬝ᵥ (rekXStep A b i z' x - x_star)) =
          (rkRowPMF A hA i).toReal *
              ((rkStep A b_proj i x - x_star) ⬝ᵥ (rkStep A b_proj i x - x_star)) +
            (z' i - z_star i) ^ 2 / frobNormSq A := fun i ↦ by
      rw [rekXStep_eq_rkStep_sub]
      by_cases hi : rowVec A i = 0
      · rcases hz' with ⟨w, hw⟩
        have hzi0 : z' i - z_star i = 0 := by
          have hwi := (congrFun hw i).symm; rw [Pi.sub_apply] at hwi
          rw [hwi]; change rowVec A i ⬝ᵥ w = 0; rw [hi, zero_dotProduct]
        rw [rkRowPMF_toReal, hzi0]; simp [hi]
      · rw [dotProduct_rkStep_perturbed_sub hi (b - z') hcons_proj x, mul_add]; congr 1
        have hii : rowVec A i ⬝ᵥ rowVec A i ≠ 0 := Matrix.dotProduct_self_ne_zero_iff.mpr hi
        have hsq : ((b - z') i - b_proj i) ^ 2 = (z' i - z_star i) ^ 2 := by
          simp only [b_proj, Pi.sub_apply]; ring
        rw [rkRowPMF_toReal, hsq]; field_simp [hii, hF]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [sum_rkRowPMF_norm_sq_rkStep_sub hA hcons_proj x, ← Finset.sum_div]
    congr 2; simp [dotProduct, sq]
  rw [Fintype.sum_prod_type_right]
  have hcol : ∀ j : Fin n,
      (∑ i : Fin m, (rekPairPMF A hA (i, j)).toReal *
          ((rekXStep A b i (rekZStep A j z) x - x_star) ⬝ᵥ
            (rekXStep A b i (rekZStep A j z) x - x_star))) =
        (rekColPMF A hA j).toReal *
          ((x - x_star) ⬝ᵥ (x - x_star) -
            ((A *ᵥ (x - x_star)) ⬝ᵥ (A *ᵥ (x - x_star))) / frobNormSq A) +
        ((rekColPMF A hA j).toReal *
          ((rekZStep A j z - z_star) ⬝ᵥ (rekZStep A j z - z_star))) / frobNormSq A := fun j ↦ by
    have hz_step : rekZStep A j z - z_star ∈ Set.range A.mulVec := by
      rw [rekZStep_eq_rkStep_transpose]
      have hz' : z - z_star ∈ Set.range (Aᵀ)ᵀ.mulVec := by simpa using hz
      simpa using rkStep_sub_mem_range_transpose 0 j hz'
    have hfactor : ∀ i : Fin m,
        (rekPairPMF A hA (i, j)).toReal *
            ((rekXStep A b i (rekZStep A j z) x - x_star) ⬝ᵥ
              (rekXStep A b i (rekZStep A j z) x - x_star)) =
          (rekColPMF A hA j).toReal * ((rkRowPMF A hA i).toReal *
            ((rekXStep A b i (rekZStep A j z) x - x_star) ⬝ᵥ
              (rekXStep A b i (rekZStep A j z) x - x_star))) := fun i ↦ by
      rw [rekPairPMF_toReal]; ring
    simp_rw [hfactor, ← Finset.mul_sum, hrow_sum (rekZStep A j z) hz_step]; ring
  simp_rw [hcol, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hpc1 : ∑ j : Fin n, (rekColPMF A hA j).toReal = 1 := by
    simp_rw [rekColPMF_toReal, ← Finset.sum_div, sum_colVec_dotProduct_eq_frobNormSq, div_self hF]
  rw [hpc1, one_mul]

/-- **Linear convergence in expectation of Randomized Extended Kaczmarz (Du 2019)**. -/
theorem expected_norm_sq_rekIter_x_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {b z₀ : Fin m → ℝ}
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Set.range Aᵀ.mulVec) (hz₀ : z₀ - b ∈ Set.range A.mulVec)
    {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, AEMeasurable (ij k) P)
    (hind : iIndepFun ij P) (hlaw : ∀ k, P.map (ij k) = (rekPairPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) k ω).2 - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
        ((k : ℝ) * rkContractionFactor A ^ k / frobNormSq A) *
          ‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 := by
  let x_star := leastSquaresSol A b; let z_star := orthResidual A b
  have hFpos : 0 < frobNormSq A := frobNormSq_pos_iff.mpr hA
  have hAT : Aᵀ ≠ 0 := by simpa using hA
  induction k with
  | zero => simp
  | succ k ih =>
      obtain ⟨hstep_eq, hint1, hint_x⟩ := integral_prefix_markov_step hmeas hind hlaw
        (rekStep A b) (z₀, x₀) (rekIter A b ij (z₀, x₀)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun st ↦ ‖WithLp.toLp 2 (st.2 - x_star)‖ ^ 2) k
      obtain ⟨_, _, hint_z⟩ := integral_prefix_markov_step hmeas hind hlaw
        (rekStep A b) (z₀, x₀) (rekIter A b ij (z₀, x₀)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun st ↦ ‖WithLp.toLp 2 (st.1 - z_star)‖ ^ 2) k
      rw [hstep_eq]
      let g2 : Ω → ℝ := fun ω ↦
        rkContractionFactor A * ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) k ω).2 - x_star)‖ ^ 2 +
          (rkContractionFactor A / frobNormSq A) *
            ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) k ω).1 - z_star)‖ ^ 2
      have hpw : ∀ ω, (∑ p : Fin m × Fin n, (rekPairPMF A hA p).toReal *
          ‖WithLp.toLp 2 ((rekStep A b p (rekIter A b ij (z₀, x₀) k ω)).2 - x_star)‖ ^ 2) ≤
          g2 ω := fun ω ↦ by
        dsimp only [g2]; simp_rw [rekStep_snd, norm_toLp_sq_eq_dotProduct]
        set z_k := (rekIter A b ij (z₀, x₀) k ω).1; set x_k := (rekIter A b ij (z₀, x₀) k ω).2
        have hzk : z_k - z_star ∈ Set.range A.mulVec := rekIter_z_sub_mem_range hz₀ ij x₀ k ω
        have hxk : x_k - x_star ∈ Set.range Aᵀ.mulVec :=
          rekIter_x_sub_mem_range_transpose b z₀ hx₀ ij k ω
        have hid := sum_rekPairPMF_norm_sq_rekXStep_sub hA b hzk x_k
        dsimp only at hid; rw [hid]
        have hx_part : (x_k - x_star) ⬝ᵥ (x_k - x_star) -
            ((A *ᵥ (x_k - x_star)) ⬝ᵥ (A *ᵥ (x_k - x_star))) / frobNormSq A ≤
            rkContractionFactor A * ((x_k - x_star) ⬝ᵥ (x_k - x_star)) := by
          have hdiv : A.minPosSingularValue ^ 2 / frobNormSq A *
              ((x_k - x_star) ⬝ᵥ (x_k - x_star)) ≤
              ((A *ᵥ (x_k - x_star)) ⬝ᵥ (A *ᵥ (x_k - x_star))) / frobNormSq A := by
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (sq_minPosSingularValue_mul_dotProduct_le hxk) hFpos.le
          rw [rkContractionFactor_def, sub_mul, one_mul]; linarith
        have hz_part : (∑ j : Fin n, (rekColPMF A hA j).toReal *
            ((rekZStep A j z_k - z_star) ⬝ᵥ (rekZStep A j z_k - z_star))) ≤
            rkContractionFactor A * ((z_k - z_star) ⬝ᵥ (z_k - z_star)) := by
          have hzk' : z_k - z_star ∈ Set.range (Aᵀ)ᵀ.mulVec := by simpa using hzk
          have hle := sum_rkRowPMF_norm_sq_rkStep_sub_le hAT (transpose_mulVec_orthResidual A b)
            hzk'
          have hrew : (∑ j : Fin n, (rekColPMF A hA j).toReal *
              ((rekZStep A j z_k - z_star) ⬝ᵥ (rekZStep A j z_k - z_star))) =
              ∑ j : Fin n, (rkRowPMF Aᵀ hAT j).toReal *
                ((rkStep Aᵀ 0 j z_k - z_star) ⬝ᵥ (rkStep Aᵀ 0 j z_k - z_star)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [rekColPMF_eq_rkRowPMF_transpose, rekZStep_eq_rkStep_transpose]
          rw [hrew]; simpa [rkContractionFactor_transpose] using hle
        refine add_le_add hx_part ?_
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hz_part hFpos.le
      have hz_bound := expected_norm_sq_rekIter_z_sub_le hA hz₀ x₀ hmeas hind hlaw k
      have hint_g2 : Integrable g2 P := (hint_x.const_mul (rkContractionFactor A)).add
        (hint_z.const_mul (rkContractionFactor A / frobNormSq A))
      refine (integral_mono hint1 hint_g2 hpw).trans ?_
      dsimp only [g2]
      rw [integral_add (hint_x.const_mul (rkContractionFactor A))
        (hint_z.const_mul (rkContractionFactor A / frobNormSq A)),
        integral_const_mul, integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left ih (rkContractionFactor_nonneg A))
        (mul_le_mul_of_nonneg_left hz_bound
          (div_nonneg (rkContractionFactor_nonneg A) hFpos.le))).trans_eq ?_
      push_cast; field_simp [hFpos.ne']; ring

/-- Specialization of REK convergence to `z₀ = b` and `x₀ = 0`. -/
theorem expected_norm_sq_rekIter_x_sub_zero_init_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : Fin m → ℝ) {ij : ℕ → Ω → Fin m × Fin n} (hmeas : ∀ k, AEMeasurable (ij k) P)
    (hind : iIndepFun ij P) (hlaw : ∀ k, P.map (ij k) = (rekPairPMF A hA).toMeasure) (k : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (b, 0) k ω).2 - leastSquaresSol A b)‖ ^ 2 ∂P ≤
      rkContractionFactor A ^ k * ‖WithLp.toLp 2 (leastSquaresSol A b)‖ ^ 2 +
        ((k : ℝ) * rkContractionFactor A ^ k / frobNormSq A) *
          ‖WithLp.toLp 2 (A *ᵥ leastSquaresSol A b)‖ ^ 2 := by
  have hx0 : (0 : Fin n → ℝ) ∈ Set.range Aᵀ.mulVec := ⟨0, by simp⟩
  have hz0 : b - b ∈ Set.range A.mulVec := ⟨0, by simp⟩
  have hmain := expected_norm_sq_rekIter_x_sub_le hA hx0 hz0 hmeas hind hlaw k
  have h0sub : ‖WithLp.toLp 2 ((0 : Fin n → ℝ) - leastSquaresSol A b)‖ =
      ‖WithLp.toLp 2 (leastSquaresSol A b)‖ := by rw [zero_sub, WithLp.toLp_neg, norm_neg]
  rwa [h0sub, ← mulVec_leastSquaresSol_eq_sub_orthResidual A b] at hmain

/-- **Counterexample to the $\rho_k(1 - \rho_k) / \sigma_{\min}(A)$ prefactor for REK**. -/
theorem counterexample_rek_convergence_prefactor :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let b : Fin 2 → ℝ := ![1, 0]
    let z₀ : Fin 2 → ℝ := b; let x₀ : Fin 2 → ℝ := ![1, 0]
    let ij : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 × Fin 2 := fun k ω ↦ ω k
    ∃ hA : A ≠ 0,
      A.minPosSingularValue = 1 ∧ frobNormSq A = 2 ∧ rkContractionFactor A = 1 / 2 ∧
      leastSquaresSol A b = x₀ ∧ orthResidual A b = 0 ∧
      x₀ ∈ Set.range Aᵀ.mulVec ∧ z₀ - b ∈ Set.range A.mulVec ∧
      (let P := Measure.infinitePi fun _ : ℕ ↦ (rekPairPMF A hA).toMeasure
       let x_star := leastSquaresSol A b; let z_star := orthResidual A b
       let ρ₂ := rkContractionFactor A ^ 2
       ∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) 2 ω).2 - x_star)‖ ^ 2 ∂P = 1 / 4 ∧
       ρ₂ * ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 +
         (ρ₂ * (1 - ρ₂) / A.minPosSingularValue) * ‖WithLp.toLp 2 (z₀ - z_star)‖ ^ 2 = 3 / 16 ∧
       ¬ (∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) 2 ω).2 - x_star)‖ ^ 2 ∂P ≤
            ρ₂ * ‖WithLp.toLp 2 (x₀ - x_star)‖ ^ 2 +
              (ρ₂ * (1 - ρ₂) / A.minPosSingularValue) * ‖WithLp.toLp 2 (z₀ - z_star)‖ ^ 2)) := by
  intro A b z₀ x₀ ij
  have hA : A ≠ 0 := fun h ↦ by simpa [A] using congrArg (fun M ↦ M 0 0) h
  have hfrob : frobNormSq A = 2 := by simp [frobNormSq_def, A, Fin.sum_univ_two]; norm_num
  have hσ : A.minPosSingularValue = 1 := by
    have hinj : Function.Injective A.toEuclideanLin := fun u v huv ↦ by
      simpa [A, Matrix.toEuclideanLin] using huv
    rw [Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj,
      Matrix.minSingularValue_def]
    have h0le : 0 ≤ A.toEuclideanLin.singularValues 1 := A.toEuclideanLin.singularValues_nonneg 1
    have h1le0 : A.toEuclideanLin.singularValues 1 ≤ A.toEuclideanLin.singularValues 0 :=
      A.toEuclideanLin.singularValues_antitone (by omega)
    have h0_le_1 : A.toEuclideanLin.singularValues 0 ≤ 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.l2_opNorm_eq_singularValues_zero]
      exact (norm_one (α := Matrix (Fin 2) (Fin 2) ℝ)).le
    have hsum := sum_sq_singularValues_fin_two A; rw [hfrob] at hsum
    have hc2 : Fintype.card (Fin 2) - 1 = 1 := rfl
    rw [hc2]; nlinarith
  have hρ : rkContractionFactor A = 1 / 2 := by rw [rkContractionFactor_def, hσ, hfrob]; norm_num
  have hx_star : leastSquaresSol A b = x₀ := by simp [leastSquaresSol_def, A, b, x₀]
  have hz_star : orthResidual A b = 0 := by simp [orthResidual_def, A]
  refine ⟨hA, hσ, hfrob, hρ, hx_star, hz_star, ⟨x₀, by simp [A]⟩, ⟨0, by simp [z₀]⟩, ?_⟩
  dsimp only; set P := Measure.infinitePi fun _ : ℕ ↦ (rekPairPMF A hA).toMeasure
  obtain ⟨_, hmeas, hind, hlaw⟩ := iid_infinitePi (rekPairPMF A hA)
  have hmeas_ae : ∀ k, AEMeasurable (ij k) P := fun k ↦ (hmeas k).aemeasurable
  have hrhs : rkContractionFactor A ^ 2 * ‖WithLp.toLp 2 (x₀ - leastSquaresSol A b)‖ ^ 2 +
      (rkContractionFactor A ^ 2 * (1 - rkContractionFactor A ^ 2) / A.minPosSingularValue) *
        ‖WithLp.toLp 2 (z₀ - orthResidual A b)‖ ^ 2 = 3 / 16 := by
    have hz₀_norm : ‖WithLp.toLp 2 z₀‖ ^ 2 = 1 := by
      rw [norm_toLp_sq_eq_dotProduct]; simp [z₀, b, dotProduct, Fin.sum_univ_two]
    rw [hx_star, hz_star, sub_self, sub_zero, WithLp.toLp_zero, norm_zero, hρ, hσ, hz₀_norm]
    norm_num
  have hexact_step : ∀ z x : Fin 2 → ℝ,
      (∑ p : Fin 2 × Fin 2, (rekPairPMF A hA p).toReal *
          ((rekXStep A b p.1 (rekZStep A p.2 z) x - x₀) ⬝ᵥ
            (rekXStep A b p.1 (rekZStep A p.2 z) x - x₀))) =
        (1 / 2) * ((x - x₀) ⬝ᵥ (x - x₀)) + (1 / 4) * (z ⬝ᵥ z) := fun z x ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [rekPairPMF_toReal, rkRowPMF_toReal, rekColPMF_toReal, hfrob]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rekXStep_def, rekZStep_def, A, b, x₀, rowVec_def, colVec_def, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hexact_z1 : ∫ ω, ((rekIter A b ij (z₀, x₀) 1 ω).1 ⬝ᵥ
      (rekIter A b ij (z₀, x₀) 1 ω).1) ∂P = 1 / 2 := by
    simp_rw [rekIter_succ, rekIter_zero, rekStep_fst]
    rw [integral_comp_eq_sum_pmf (hmeas_ae 0) (hlaw 0)
      (fun p : Fin 2 × Fin 2 ↦ rekZStep A p.2 z₀ ⬝ᵥ rekZStep A p.2 z₀), Fintype.sum_prod_type]
    simp_rw [rekPairPMF_toReal, rkRowPMF_toReal, rekColPMF_toReal, hfrob]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rekZStep_def, A, z₀, b, rowVec_def, colVec_def, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hexact_x1 : ∫ ω, (((rekIter A b ij (z₀, x₀) 1 ω).2 - x₀) ⬝ᵥ
      ((rekIter A b ij (z₀, x₀) 1 ω).2 - x₀)) ∂P = 1 / 4 := by
    simp_rw [rekIter_succ, rekIter_zero, rekStep_snd]
    rw [integral_comp_eq_sum_pmf (hmeas_ae 0) (hlaw 0)
      (fun p : Fin 2 × Fin 2 ↦ (rekXStep A b p.1 (rekZStep A p.2 z₀) x₀ - x₀) ⬝ᵥ
        (rekXStep A b p.1 (rekZStep A p.2 z₀) x₀ - x₀)),
      hexact_step z₀ x₀, sub_self, zero_dotProduct]
    have hz0_sq : z₀ ⬝ᵥ z₀ = 1 := by simp [z₀, b, dotProduct, Fin.sum_univ_two]
    rw [hz0_sq]; norm_num
  have hlhs : ∫ ω, ‖WithLp.toLp 2 ((rekIter A b ij (z₀, x₀) 2 ω).2 - leastSquaresSol A b)‖ ^ 2 ∂P =
      1 / 4 := by
    rw [hx_star]; simp_rw [norm_toLp_sq_eq_dotProduct]
    obtain ⟨hstep_eq, _, hint_x1⟩ := integral_prefix_markov_step hmeas_ae hind hlaw
      (rekStep A b) (z₀, x₀) (rekIter A b ij (z₀, x₀)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun st ↦ (st.2 - x₀) ⬝ᵥ (st.2 - x₀)) 1
    obtain ⟨_, _, hint_z1⟩ := integral_prefix_markov_step hmeas_ae hind hlaw
      (rekStep A b) (z₀, x₀) (rekIter A b ij (z₀, x₀)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun st ↦ st.1 ⬝ᵥ st.1) 1
    rw [hstep_eq]; simp_rw [rekStep_snd, hexact_step]
    rw [integral_add (hint_x1.const_mul _) (hint_z1.const_mul _),
      integral_const_mul, integral_const_mul, hexact_x1, hexact_z1]
    norm_num
  exact ⟨hlhs, hrhs, by linarith⟩

end RandomizedExtendedKaczmarz

end Papers.arxiv_2110_05605
