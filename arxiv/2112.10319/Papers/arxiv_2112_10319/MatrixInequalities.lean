module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Matrix Norm Inequalities, Spectral Bounds, and Regularized Least-Squares Calculus

Deterministic matrix analysis, spectral trace bounds, ordinary and regularized least-squares
algebra, and matrix-inverse calculus for `arXiv:2112.10319v2`.

## Main declarations

- **Frobenius and Euclidean norm inequalities**: `FIRLeastSquares.norm_add_le_euclidean`,
  `FIRLeastSquares.abs_dotProduct_le_norm_mul_norm`,
  `FIRLeastSquares.norm_toEuclideanLin_apply_le_frobenius`, `FIRLeastSquares.frobenius_norm_mul_le`,
  `FIRLeastSquares.frobenius_norm_add_le`, `FIRLeastSquares.abs_trace_le_sqrt_mul_frobenius_norm`,
  `FIRLeastSquares.posDef_add_of_posDef_of_posSemidef`, `FIRLeastSquares.frobenius_norm_inv_add_le`,
  `FIRLeastSquares.frobenius_norm_inv_add_lt`.
- **Log-determinant and trace inequalities**:
  `FIRLeastSquares.trace_one_sub_inv_le_log_det_and_le_trace_sub_one`,
  `FIRLeastSquares.trace_one_sub_inv_le_log_det`, `FIRLeastSquares.log_det_le_trace_sub_one`.
- **Condition number and spectral trace bounds**: `FIRLeastSquares.largestEigenvalue`,
  `FIRLeastSquares.smallestEigenvalue`, `FIRLeastSquares.smallestEigenvector`,
  `FIRLeastSquares.matrixCond`, `FIRLeastSquares.smallestEigenvalue_pos`,
  `FIRLeastSquares.smallestEigenvalue_le_largestEigenvalue`, `FIRLeastSquares.one_le_matrixCond`,
  `FIRLeastSquares.mulVec_smallestEigenvector`,
  `FIRLeastSquares.dotProduct_smallestEigenvector_self`,
  `FIRLeastSquares.trace_transpose_mul_inv_pow_mul_bounds_of_eigenvector`,
  `FIRLeastSquares.trace_transpose_mul_inv_pow_mul_bounds`,
  `FIRLeastSquares.trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds_of_eigenvector`,
  `FIRLeastSquares.trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds`.
- **Deterministic LS and RLS algebra and matrix-inverse calculus**:
  `FIRLeastSquares.lsEstimator`, `FIRLeastSquares.lsNoiseVarEstimator`,
  `FIRLeastSquares.lsEstimator_sub_true_eq`, `FIRLeastSquares.rlsObjective`,
  `FIRLeastSquares.rlsQMatrix`, `FIRLeastSquares.rlsEstimator`, `FIRLeastSquares.hatSMatrix`,
  `FIRLeastSquares.posDef_rlsCovMatrix`, `FIRLeastSquares.posDef_gram_add_smul_inv`,
  `FIRLeastSquares.posDef_hatSMatrix`, `FIRLeastSquares.rlsQMatrix_eq_inv_gram_add_mul_transpose`,
  `FIRLeastSquares.rlsEstimator_eq_inv_gram_add_mulVec`,
  `FIRLeastSquares.rlsEstimator_eq_hatSMatrix_inv_mulVec`,
  `FIRLeastSquares.rlsObjective_sub_rlsEstimator_eq`,
  `FIRLeastSquares.rlsEstimator_isMin_rlsObjective`,
  `FIRLeastSquares.rlsEstimator_sub_true_eq`, `FIRLeastSquares.matrix_inv_sub_inv`,
  `FIRLeastSquares.frobenius_norm_hatSMatrix_inv_le`, `FIRLeastSquares.partialDeriv`,
  `FIRLeastSquares.secondPartialDeriv`, `FIRLeastSquares.differentiableAt_matrix_inv_of_posDef`,
  `FIRLeastSquares.partialDeriv_matrix_inv`, `FIRLeastSquares.secondPartialDeriv_matrix_inv`,
  `FIRLeastSquares.hatSMatrix_inv_sub_inv_eq`,
  `FIRLeastSquares.hatSMatrix_inv_sub_inv_entrywise_mvt`,
  `FIRLeastSquares.hatSMatrix_inv_sub_inv_integral_mvt`,
  `FIRLeastSquares.not_exists_single_point_mvt_diag_posDef`.

## Source correspondence

- `\label{lemma:matrix norm inequality}` (Lemma B.1): `norm_add_le_euclidean`,
  `abs_dotProduct_le_norm_mul_norm`, `norm_toEuclideanLin_apply_le_frobenius`,
  `frobenius_norm_mul_le`, `frobenius_norm_add_le`, `abs_trace_le_sqrt_mul_frobenius_norm`.
- `\label{lem:relationship between log determinant and trace}` (Lemma B.16):
  `trace_one_sub_inv_le_log_det_and_le_trace_sub_one`, `trace_one_sub_inv_le_log_det`,
  `log_det_le_trace_sub_one`.
- `\label{lemma:bounds of traces}` (Lemma B.23): `largestEigenvalue`, `smallestEigenvalue`,
  `smallestEigenvector`, `matrixCond`, `trace_transpose_mul_inv_pow_mul_bounds_of_eigenvector`,
  `trace_transpose_mul_inv_pow_mul_bounds`,
  `trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds_of_eigenvector`,
  `trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds`.
- Deterministic LS/RLS identities (`\eqref{eq:ls estimator}`, `\eqref{eq:noise variance estimator}`,
  `\eqref{eq:rls criterion}`, `\eqref{eq:rls estimator}`, `\eqref{eq:def of SN_hat}`,
  `\eqref{eq:diff of rls estimator and true value}`, `\eqref{eq:matrix inversion}`):
  `lsEstimator`, `lsNoiseVarEstimator`, `lsEstimator_sub_true_eq`, `rlsObjective`, `rlsQMatrix`,
  `rlsEstimator`, `hatSMatrix`, `rlsQMatrix_eq_inv_gram_add_mul_transpose`,
  `rlsEstimator_eq_inv_gram_add_mulVec`, `rlsEstimator_eq_hatSMatrix_inv_mulVec`,
  `rlsObjective_sub_rlsEstimator_eq`, `rlsEstimator_isMin_rlsObjective`,
  `rlsEstimator_sub_true_eq`, `matrix_inv_sub_inv`, `frobenius_norm_hatSMatrix_inv_le`,
  `partialDeriv_matrix_inv`, `secondPartialDeriv_matrix_inv`, `hatSMatrix_inv_sub_inv_eq`,
  `hatSMatrix_inv_sub_inv_entrywise_mvt`, `hatSMatrix_inv_sub_inv_integral_mvt`.

## Formalization Notes

- In Theorem 7(3), `\eqref{eq:diff of S_inv and P_inv for general P}` writes a single
  intermediate point `\tilde{\eta}_N` simultaneously across all matrix entries in the
  multivariate first-order expansion of `P(\hat{\eta}_N) - P(\eta^*)`. For matrix-valued maps,
  the Lagrange mean value theorem applies entrywise (`hatSMatrix_inv_sub_inv_entrywise_mvt`) or
  in Bochner-integral form (`hatSMatrix_inv_sub_inv_integral_mvt`), whereas a single shared point
  fails in general (`not_exists_single_point_mvt_diag_posDef`).
-/

public section

namespace Papers.arxiv_2112_10319.FIRLeastSquares

section MatrixNormInequalities

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-- Triangle inequality for the Euclidean norm on `EuclideanSpace ℝ (Fin m)`. -/
theorem norm_add_le_euclidean {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ ≤ ‖a‖ + ‖b‖ :=
  norm_add_le a b

/-- Cauchy--Schwarz inequality bounding the absolute dot product of two vectors in
`EuclideanSpace ℝ (Fin m)` by the product of their Euclidean norms. -/
theorem abs_dotProduct_le_norm_mul_norm {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    |WithLp.ofLp a ⬝ᵥ WithLp.ofLp b| ≤ ‖a‖ * ‖b‖ := by
  have hinner : WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪b, a⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hinner, mul_comm]
  exact abs_real_inner_le_norm b a

/-- Submultiplicativity of matrix-vector multiplication on `EuclideanSpace ℝ (Fin m)` with
respect to the Frobenius matrix norm and the Euclidean vector norm. -/
theorem norm_toEuclideanLin_apply_le_frobenius {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ‖B.toEuclideanLin b‖ ≤ ‖B‖ * ‖b‖ := by
  have hsq : ‖B.toEuclideanLin b‖ ^ 2 ≤ (‖B‖ * ‖b‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    let row_i : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (B i)
    have hsq_cs : (WithLp.ofLp row_i ⬝ᵥ WithLp.ofLp b) ^ 2 ≤ (‖row_i‖ * ‖b‖) ^ 2 := by
      rw [← sq_abs (WithLp.ofLp row_i ⬝ᵥ WithLp.ofLp b)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_norm_mul_norm row_i b) 2
    have hrow_norm : ‖row_i‖ ^ 2 = ∑ j : Fin m, (B i j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [row_i]
    change (WithLp.ofLp row_i ⬝ᵥ WithLp.ofLp b) ^ 2 ≤ (∑ j : Fin m, (B i j) ^ 2) * ‖b‖ ^ 2
    calc
      (WithLp.ofLp row_i ⬝ᵥ WithLp.ofLp b) ^ 2 ≤ ‖row_i‖ ^ 2 * ‖b‖ ^ 2 := by
        simpa only [mul_pow] using hsq_cs
      _ = (∑ j : Fin m, (B i j) ^ 2) * ‖b‖ ^ 2 := by rw [hrow_norm]
  nlinarith [norm_nonneg (B.toEuclideanLin b), mul_nonneg (norm_nonneg B) (norm_nonneg b)]

/-- Submultiplicativity of the Frobenius norm on `m × m` real matrices. -/
theorem frobenius_norm_mul_le {m : ℕ} (B C : Matrix (Fin m) (Fin m) ℝ) :
    ‖B * C‖ ≤ ‖B‖ * ‖C‖ :=
  Matrix.frobenius_norm_mul B C

/-- Triangle inequality for the Frobenius norm on `m × m` real matrices. -/
theorem frobenius_norm_add_le {m : ℕ} (B C : Matrix (Fin m) (Fin m) ℝ) :
    ‖B + C‖ ≤ ‖B‖ + ‖C‖ :=
  norm_add_le B C

/-- Cauchy--Schwarz bound `|B.trace| ≤ √m * ‖B‖` relating the trace and Frobenius norm of an
`m × m` real matrix. -/
theorem abs_trace_le_sqrt_mul_frobenius_norm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    |B.trace| ≤ Real.sqrt m * ‖B‖ := by
  have hinner : B.trace = ⟪(1 : Matrix (Fin m) (Fin m) ℝ), B⟫ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
      Matrix.one_mul]
  have hone : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ = Real.sqrt m := by
    simpa [NNReal.coe_mul] using
      congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin m) (α := ℝ))
  rw [hinner, ← hone]; exact abs_real_inner_le_norm 1 B

/-- Adding a positive-semidefinite matrix to a positive-definite real matrix yields a
positive-definite matrix. -/
theorem posDef_add_of_posDef_of_posSemidef {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef :=
  hA.add_posSemidef hB

private lemma frobenius_norm_sq_eq_sum_eigenvalues₀_sq {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) :
    ‖M‖ ^ 2 = ∑ i : Fin (Fintype.card (Fin m)), (hM.eigenvalues₀ i) ^ 2 := by
  have hsq : ‖M‖ ^ 2 = (M ^ 2).trace := by
    have hinner := Matrix.frobenius_inner_eq_trace_conjTranspose_mul M M
    rw [real_inner_self_eq_norm_sq, hM.eq, ← sq] at hinner; exact hinner
  have hspec : M ^ 2 = Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (hM.eigenvalues i) ^ 2) := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]; rfl
  rw [hsq, hspec, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal,
    ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.IsHermitian.eigenvalues]

private lemma eigenvalues₀_inv_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    (i : Fin (Fintype.card (Fin m))) :
    hM.inv.isHermitian.eigenvalues₀ i = (hM.isHermitian.eigenvalues₀ (Fin.rev i))⁻¹ := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.inv.isHermitian
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m)
  let b := hS.eigenvectorBasis hn
  let w := b.reindex Fin.revPerm
  let μ : Fin (Fintype.card (Fin m)) → ℝ := fun k ↦ (hS.eigenvalues hn (Fin.rev k))⁻¹
  have hpos : ∀ k, 0 < hS.eigenvalues hn k := fun k ↦ by
    change 0 < hM.isHermitian.eigenvalues₀ k
    rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hM.eigenvalues_pos _
  have hμ : Antitone μ := fun j k hjk ↦
    inv_anti₀ (hpos (Fin.rev j)) (hS.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hjk))
  have hw : ∀ k, Matrix.toEuclideanLin M⁻¹ (w k) = μ k • w k := fun k ↦ by
    have hb : Matrix.toEuclideanLin M (b (Fin.rev k)) =
        (hS.eigenvalues hn (Fin.rev k)) • b (Fin.rev k) := by simp [b]
    rw [show w k = b (Fin.rev k) by simp [w]]
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    have hlin : Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M (b (Fin.rev k))) =
        b (Fin.rev k) := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit]
    rw [hb, map_smul] at hlin
    calc
      Matrix.toEuclideanLin M⁻¹ (b (Fin.rev k)) =
          μ k • (hS.eigenvalues hn (Fin.rev k) • Matrix.toEuclideanLin M⁻¹ (b (Fin.rev k))) := by
        rw [smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul]
      _ = μ k • b (Fin.rev k) := by rw [hlin]
  exact congrFun (hsymm.eigenvalues_eq_of_eigenbasis hn w hμ hw) i

private lemma eigenvalues₀_mono_add_posSemidef {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (j : Fin (Fintype.card (Fin m))) :
    hA.isHermitian.eigenvalues₀ j ≤ (hA.add_posSemidef hB).isHermitian.eigenvalues₀ j := by
  apply LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add_posSemidef hB).isHermitian)
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin m))
  intro x
  simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, Matrix.add_mulVec, dotProduct_add]
  have hBx : 0 ≤ WithLp.ofLp x ⬝ᵥ (B *ᵥ WithLp.ofLp x) := by
    simpa [dotProduct_comm] using hB.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  linarith

private lemma inv_eigenvalue_sq_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) (i : Fin (Fintype.card (Fin m))) :
    ((hA.add_posSemidef hB).inv.isHermitian.eigenvalues₀ i) ^ 2 ≤
      (hA.inv.isHermitian.eigenvalues₀ i) ^ 2 := by
  rw [eigenvalues₀_inv_eq (hA.add_posSemidef hB) i, eigenvalues₀_inv_eq hA i]
  have hposA : 0 < hA.isHermitian.eigenvalues₀ (Fin.rev i) := by
    rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA.eigenvalues_pos _
  have hmono := eigenvalues₀_mono_add_posSemidef hA hB (Fin.rev i)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hposA.le.trans hmono)) (inv_anti₀ hposA hmono) 2

/-- Adding a positive-semidefinite matrix to a positive-definite real matrix does not increase
the Frobenius norm of the inverse: `‖(A + B)⁻¹‖ ≤ ‖A⁻¹‖`. -/
theorem frobenius_norm_inv_add_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : ‖(A + B)⁻¹‖ ≤ ‖A⁻¹‖ := by
  have hAB : (A + B).PosDef := hA.add_posSemidef hB
  have hsq : ‖(A + B)⁻¹‖ ^ 2 ≤ ‖A⁻¹‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_eigenvalues₀_sq hAB.inv.isHermitian,
      frobenius_norm_sq_eq_sum_eigenvalues₀_sq hA.inv.isHermitian]
    exact Finset.sum_le_sum fun i _ ↦ inv_eigenvalue_sq_le hA hB i
  nlinarith [norm_nonneg (A + B)⁻¹, norm_nonneg A⁻¹]

/-- Adding a positive-definite matrix to a positive-definite real matrix in positive dimension
strictly decreases the Frobenius norm of the inverse: `‖(A + B)⁻¹‖ < ‖A⁻¹‖`. -/
theorem frobenius_norm_inv_add_lt {m : ℕ} (hm : 0 < m) {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : ‖(A + B)⁻¹‖ < ‖A⁻¹‖ := by
  have hAB : (A + B).PosDef := hA.add hB
  have hsq : ‖(A + B)⁻¹‖ ^ 2 < ‖A⁻¹‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_eigenvalues₀_sq hAB.inv.isHermitian,
      frobenius_norm_sq_eq_sum_eigenvalues₀_sq hA.inv.isHermitian]
    let i₀ : Fin (Fintype.card (Fin m)) := ⟨0, by simpa using hm⟩
    refine Finset.sum_lt_sum (fun i _ ↦ inv_eigenvalue_sq_le hA hB.posSemidef i)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [eigenvalues₀_inv_eq hAB i₀, eigenvalues₀_inv_eq hA i₀]
    let j_min : Fin (Fintype.card (Fin m)) := ⟨Fintype.card (Fin m) - 1, by simp; omega⟩
    have hposA : 0 < hA.isHermitian.eigenvalues₀ (Fin.rev i₀) := by
      rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hA.eigenvalues_pos _
    have hposB : 0 < hB.isHermitian.eigenvalues₀ j_min := by
      rw [← hB.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hB.eigenvalues_pos _
    have hweyl := hA.isHermitian.le_eigenvalues₀_add hB.isHermitian
      (i := Fin.rev i₀) (j := j_min) (k := Fin.rev i₀) (by simp [j_min]; omega)
    have hstrict : hA.isHermitian.eigenvalues₀ (Fin.rev i₀) <
        hAB.isHermitian.eigenvalues₀ (Fin.rev i₀) := by
      change _ < (hA.isHermitian.add hB.isHermitian).eigenvalues₀ (Fin.rev i₀); linarith
    exact pow_lt_pow_left₀ (inv_strictAnti₀ hposA hstrict)
      (inv_nonneg.mpr (hposA.le.trans hstrict.le)) (by norm_num)
  nlinarith [norm_nonneg (A + B)⁻¹, norm_nonneg A⁻¹]

end MatrixNormInequalities

section LogDetAndTraceInequalities

open scoped Matrix

/-- Double bound `(1 - A⁻¹).trace ≤ Real.log A.det ∧ Real.log A.det ≤ (A - 1).trace` for any
positive-definite `m × m` real matrix `A`. -/
theorem trace_one_sub_inv_le_log_det_and_le_trace_sub_one {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (1 - A⁻¹).trace ≤ Real.log A.det ∧ Real.log A.det ≤ (A - 1).trace := by
  let hH := hA.isHermitian
  have hpos : ∀ i : Fin m, 0 < hH.eigenvalues i := hA.eigenvalues_pos
  have hlog : Real.log A.det = ∑ i : Fin m, Real.log (hH.eigenvalues i) := by
    rw [show A.det = ∏ i : Fin m, hH.eigenvalues i by simpa using hH.det_eq_prod_eigenvalues,
      Real.log_prod fun i _ ↦ (hpos i).ne']
  have htrA : A.trace = ∑ i : Fin m, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
  let B_inv : Matrix (Fin m) (Fin m) ℝ :=
    Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (hH.eigenvalues i)⁻¹)
  have hB_def : B_inv = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ (hH.eigenvalues i)⁻¹) := rfl
  have hspec_inv : A⁻¹ = B_inv := by
    have hA_eq := hH.spectral_theorem
    have hmul : A * B_inv = 1 := by
      have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *
          Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hpos i).ne']
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      calc
        A * B_inv = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * B_inv := by rw [← hA_eq]
        _ = Unitary.conjStarAlgAut ℝ _ hH.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) := by rw [hB_def, ← map_mul]
        _ = 1 := by rw [hdiag, map_one]
    calc
      A⁻¹ = A⁻¹ * (A * B_inv) := by rw [hmul, Matrix.mul_one]
      _ = (A⁻¹ * A) * B_inv := by rw [Matrix.mul_assoc]
      _ = B_inv := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul]
  have htr_inv : A⁻¹.trace = ∑ i : Fin m, (hH.eigenvalues i)⁻¹ := by
    rw [hspec_inv, hB_def, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_one : (1 : Matrix (Fin m) (Fin m) ℝ).trace = ∑ _i : Fin m, (1 : ℝ) := by
    simp [Matrix.trace]
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_sub, htr_one, htr_inv, ← Finset.sum_sub_distrib, hlog]
    exact Finset.sum_le_sum fun i _ ↦ Real.one_sub_inv_le_log_of_pos (hpos i)
  · rw [Matrix.trace_sub, htrA, htr_one, ← Finset.sum_sub_distrib, hlog]
    exact Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hpos i)

/-- Lower bound `(1 - A⁻¹).trace ≤ Real.log A.det` for a positive-definite `m × m` real matrix
`A`. -/
theorem trace_one_sub_inv_le_log_det {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (1 - A⁻¹).trace ≤ Real.log A.det :=
  (trace_one_sub_inv_le_log_det_and_le_trace_sub_one hA).1

/-- Upper bound `Real.log A.det ≤ (A - 1).trace` for a positive-definite `m × m` real matrix
`A`. -/
theorem log_det_le_trace_sub_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ (A - 1).trace :=
  (trace_one_sub_inv_le_log_det_and_le_trace_sub_one hA).2

end LogDetAndTraceInequalities

section ConditionNumberAndTraceBounds

open scoped Matrix

/-- Largest eigenvalue `λ₁(B)` of a positive-definite `m₁ × m₁` real matrix `B` (`0 < m₁`),
defined as the index-`0` entry of `hB.isHermitian.eigenvalues₀`. -/
noncomputable def largestEigenvalue {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) : ℝ :=
  hB.isHermitian.eigenvalues₀ ⟨0, by simpa using hm₁⟩

lemma largestEigenvalue_def {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    largestEigenvalue hm₁ hB = hB.isHermitian.eigenvalues₀ ⟨0, by simpa using hm₁⟩ := by rfl

@[simp, grind =]
lemma largestEigenvalue_apply {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    largestEigenvalue hm₁ hB = hB.isHermitian.eigenvalues₀ ⟨0, by simpa using hm₁⟩ := by rfl

/-- Smallest eigenvalue `λ_{m₁}(B)` of a positive-definite `m₁ × m₁` real matrix `B` (`0 < m₁`),
defined as the index-`(m₁ - 1)` entry of `hB.isHermitian.eigenvalues₀`. -/
noncomputable def smallestEigenvalue {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) : ℝ :=
  hB.isHermitian.eigenvalues₀ ⟨m₁ - 1, by simp; omega⟩

lemma smallestEigenvalue_def {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    smallestEigenvalue hm₁ hB = hB.isHermitian.eigenvalues₀ ⟨m₁ - 1, by simp; omega⟩ := by rfl

@[simp, grind =]
lemma smallestEigenvalue_apply {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    smallestEigenvalue hm₁ hB = hB.isHermitian.eigenvalues₀ ⟨m₁ - 1, by simp; omega⟩ := by rfl

/-- Unit eigenvector `u_{B, m₁}` of `B` associated with `smallestEigenvalue hm₁ hB`. -/
noncomputable def smallestEigenvector {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) : Fin m₁ → ℝ :=
  ⇑(hB.isHermitian.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁))) ⟨m₁ - 1, by simp; omega⟩))

lemma smallestEigenvector_def {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    smallestEigenvector hm₁ hB =
      ⇑(hB.isHermitian.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
          ⟨m₁ - 1, by simp; omega⟩)) := by rfl

@[simp, grind =]
lemma smallestEigenvector_apply {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) (j : Fin m₁) :
    smallestEigenvector hm₁ hB j =
      (hB.isHermitian.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
          ⟨m₁ - 1, by simp; omega⟩)) j := by rfl

/-- Spectral condition number `\mathrm{cond}(B) = \lambda_1(B) / \lambda_{m_1}(B)` of a
positive-definite `m₁ × m₁` real matrix `B` (`0 < m₁`). -/
noncomputable def matrixCond {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) : ℝ :=
  largestEigenvalue hm₁ hB / smallestEigenvalue hm₁ hB

lemma matrixCond_def {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    matrixCond hm₁ hB = largestEigenvalue hm₁ hB / smallestEigenvalue hm₁ hB := by rfl

@[simp, grind =]
lemma matrixCond_apply {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    matrixCond hm₁ hB = largestEigenvalue hm₁ hB / smallestEigenvalue hm₁ hB := by rfl

/-- The smallest eigenvalue of a positive-definite real matrix in positive dimension is strictly
positive. -/
theorem smallestEigenvalue_pos {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    0 < smallestEigenvalue hm₁ hB := by
  rw [smallestEigenvalue_def, ← hB.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hB.eigenvalues_pos _

/-- The smallest eigenvalue of a positive-definite real matrix is at most its largest
eigenvalue. -/
theorem smallestEigenvalue_le_largestEigenvalue {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    smallestEigenvalue hm₁ hB ≤ largestEigenvalue hm₁ hB := by
  rw [smallestEigenvalue_def, largestEigenvalue_def]
  exact hB.isHermitian.eigenvalues₀_antitone (Nat.zero_le _)

/-- The largest eigenvalue of a positive-definite real matrix in positive dimension is strictly
positive. -/
theorem largestEigenvalue_pos {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    0 < largestEigenvalue hm₁ hB :=
  (smallestEigenvalue_pos hm₁ hB).trans_le (smallestEigenvalue_le_largestEigenvalue hm₁ hB)

/-- The spectral condition number of a positive-definite real matrix in positive dimension is at
least `1`. -/
theorem one_le_matrixCond {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    1 ≤ matrixCond hm₁ hB := by
  rw [matrixCond_def, one_le_div (smallestEigenvalue_pos hm₁ hB)]
  exact smallestEigenvalue_le_largestEigenvalue hm₁ hB

/-- `smallestEigenvector hm₁ hB` is an eigenvector of `B` with eigenvalue
`smallestEigenvalue hm₁ hB`. -/
theorem mulVec_smallestEigenvector {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    B *ᵥ smallestEigenvector hm₁ hB =
      smallestEigenvalue hm₁ hB • smallestEigenvector hm₁ hB := by
  rw [smallestEigenvector_def, smallestEigenvalue_def,
    ← hB.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hB.isHermitian.mulVec_eigenvectorBasis _

/-- `smallestEigenvector hm₁ hB` has unit Euclidean squared norm `u ⬝ᵥ u = 1`. -/
theorem dotProduct_smallestEigenvector_self {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) :
    smallestEigenvector hm₁ hB ⬝ᵥ smallestEigenvector hm₁ hB = 1 := by
  rw [smallestEigenvector_def]
  let idx := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
    ⟨m₁ - 1, by simp; omega⟩
  have hnorm := hB.isHermitian.eigenvectorBasis.orthonormal.1 idx
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin m₁)) _
      (hB.isHermitian.eigenvectorBasis idx) (hB.isHermitian.eigenvectorBasis idx) =
      ⇑(hB.isHermitian.eigenvectorBasis idx) ⬝ᵥ ⇑(hB.isHermitian.eigenvectorBasis idx) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← hinner, real_inner_self_eq_norm_sq, hnorm, one_pow]

private lemma smallestEigenvalue_le_eigenvalues {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) (i : Fin m₁) :
    smallestEigenvalue hm₁ hB ≤ hB.isHermitian.eigenvalues i := by
  rw [smallestEigenvalue_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
  change _ ≤ hB.isHermitian.eigenvalues₀ (e.symm i)
  apply hB.isHermitian.eigenvalues₀_antitone
  have hlt := (e.symm i).2; rw [Fin.le_def]; simp at hlt ⊢; omega

private lemma inv_mulVec_of_eigenvector {m₁ : ℕ} {B : Matrix (Fin m₁) (Fin m₁) ℝ}
    (hB : B.PosDef) {μ : ℝ} (hμ : μ ≠ 0) {u : Fin m₁ → ℝ} (hu : B *ᵥ u = μ • u) :
    B⁻¹ *ᵥ u = μ⁻¹ • u := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  calc
    B⁻¹ *ᵥ u = μ⁻¹ • (μ • (B⁻¹ *ᵥ u)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • (B⁻¹ *ᵥ (μ • u)) := by rw [Matrix.mulVec_smul]
    _ = μ⁻¹ • (B⁻¹ *ᵥ (B *ᵥ u)) := by rw [hu]
    _ = μ⁻¹ • u := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

private lemma inv_pow_mulVec_of_eigenvector {m₁ : ℕ} {B : Matrix (Fin m₁) (Fin m₁) ℝ}
    (hB : B.PosDef) {μ : ℝ} (hμ : μ ≠ 0) {u : Fin m₁ → ℝ} (hu : B *ᵥ u = μ • u) (k : ℕ) :
    (B⁻¹ ^ k) *ᵥ u = (μ ^ k)⁻¹ • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      inv_mulVec_of_eigenvector hB hμ hu, smul_smul, pow_succ, mul_inv]

private lemma dotProduct_inv_pow_mulVec_le_of_posDef {m₁ : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef) (k : ℕ) (v : Fin m₁ → ℝ) :
    v ⬝ᵥ ((B⁻¹ ^ k) *ᵥ v) ≤ (smallestEigenvalue hm₁ hB ^ k)⁻¹ * (v ⬝ᵥ v) := by
  let hH := hB.isHermitian
  have hpos : ∀ i : Fin m₁, 0 < hH.eigenvalues i := hB.eigenvalues_pos
  have hinv_eig : ∀ i : Fin m₁,
      (B⁻¹ ^ k) *ᵥ ⇑(hH.eigenvectorBasis i) =
        ((hH.eigenvalues i) ^ k)⁻¹ • ⇑(hH.eigenvectorBasis i) :=
    fun i ↦ inv_pow_mulVec_of_eigenvector hB (hpos i).ne' (hH.mulVec_eigenvectorBasis i) k
  let vx : EuclideanSpace ℝ (Fin m₁) := WithLp.toLp 2 v
  let b : OrthonormalBasis (Fin (Fintype.card (Fin m₁))) ℝ (EuclideanSpace ℝ (Fin m₁)) :=
    hH.eigenvectorBasis.reindex
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))).symm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
  have hb : ∀ j : Fin (Fintype.card (Fin m₁)),
      Matrix.toEuclideanLin (B⁻¹ ^ k) (b j) = (((hH.eigenvalues (e j)) ^ k)⁻¹ : ℝ) • b j := by
    intro j
    apply WithLp.ofLp_injective 2
    simpa [b, e, Matrix.toLpLin_apply] using hinv_eig (e j)
  have hquad := LinearMap.re_inner_le_of_eigenbasis (Matrix.toEuclideanLin (B⁻¹ ^ k)) b hb
    (s := Set.univ) (c := (smallestEigenvalue hm₁ hB ^ k)⁻¹)
    (fun j _ ↦ inv_anti₀ (pow_pos (smallestEigenvalue_pos hm₁ hB) k)
      (pow_le_pow_left₀ (smallestEigenvalue_pos hm₁ hB).le
        (smallestEigenvalue_le_eigenvalues hm₁ hB (e j)) k))
    (x := vx) ((b.mem_spanIndices_iff).mpr fun i hi ↦ (hi (Set.mem_univ i)).elim)
  have hnorm_vx : ‖vx‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [vx, dotProduct, sq]
  have hinner_vx : RCLike.re (@inner ℝ (EuclideanSpace ℝ (Fin m₁)) _
      (Matrix.toEuclideanLin (B⁻¹ ^ k) vx) vx) = v ⬝ᵥ ((B⁻¹ ^ k) *ᵥ v) := by
    rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  rwa [hnorm_vx, hinner_vx] at hquad

private lemma single_sq_dotProduct_le {m₁ : ℕ}
    {u : Fin m₁ → ℝ} (hu_unit : u ⬝ᵥ u = 1) (v : Fin m₁ → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
  let ux : EuclideanSpace ℝ (Fin m₁) := WithLp.toLp 2 u
  let vx : EuclideanSpace ℝ (Fin m₁) := WithLp.toLp 2 v
  have hux_sq : ‖ux‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]; simpa [ux, dotProduct, sq] using hu_unit
  have hvx_sq : ‖vx‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [vx, dotProduct, sq]
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (‖ux‖ * ‖vx‖) ^ 2 := by
    rw [← sq_abs (u ⬝ᵥ v)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_norm_mul_norm ux vx) 2
  calc
    (u ⬝ᵥ v) ^ 2 ≤ ‖ux‖ ^ 2 * ‖vx‖ ^ 2 := by simpa only [mul_pow] using hsq
    _ = v ⬝ᵥ v := by rw [hux_sq, one_mul, hvx_sq]

private lemma col_dotProduct_inv_pow_ge_of_unit_eigenvector {m₁ k : ℕ} (hm₁ : 0 < m₁)
    {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef)
    {u : Fin m₁ → ℝ} (hu_eig : B *ᵥ u = smallestEigenvalue hm₁ hB • u)
    (hu_unit : u ⬝ᵥ u = 1) (v : Fin m₁ → ℝ) :
    (smallestEigenvalue hm₁ hB ^ k)⁻¹ * (u ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ ((B⁻¹ ^ k) *ᵥ v) := by
  have hmin_pos : 0 < smallestEigenvalue hm₁ hB := smallestEigenvalue_pos hm₁ hB
  let w : Fin m₁ → ℝ := v - (u ⬝ᵥ v) • u
  have huw : u ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_smul, hu_unit]
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, huw]
  have hv_decomp : v = (u ⬝ᵥ v) • u + w := by ext i; simp [w]
  have hP_symm : (B⁻¹ ^ k).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hB.inv.posSemidef.pow k).isHermitian
  have hPu : (B⁻¹ ^ k) *ᵥ u = (smallestEigenvalue hm₁ hB ^ k)⁻¹ • u :=
    inv_pow_mulVec_of_eigenvector hB hmin_pos.ne' hu_eig k
  have hcross1 : w ⬝ᵥ ((B⁻¹ ^ k) *ᵥ u) = 0 := by
    rw [hPu, dotProduct_smul, hwu, smul_eq_mul, mul_zero]
  have hcross2 : u ⬝ᵥ ((B⁻¹ ^ k) *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_symm.eq, dotProduct_comm, hcross1]
  have hw_nonneg : 0 ≤ w ⬝ᵥ ((B⁻¹ ^ k) *ᵥ w) := by
    simpa using (hB.inv.posSemidef.pow k).dotProduct_mulVec_nonneg w
  have hexpand : v ⬝ᵥ ((B⁻¹ ^ k) *ᵥ v) =
      (smallestEigenvalue hm₁ hB ^ k)⁻¹ * (u ⬝ᵥ v) ^ 2 + w ⬝ᵥ ((B⁻¹ ^ k) *ᵥ w) := by
    conv_lhs => rw [hv_decomp]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, hPu, hu_unit, hwu, hcross2, smul_eq_mul]
    ring
  linarith

private lemma trace_transpose_mul_mid_mul {m₁ m₂ : ℕ}
    (M : Matrix (Fin m₁) (Fin m₂) ℝ) (C : Matrix (Fin m₁) (Fin m₁) ℝ) :
    (Mᵀ * C * M).trace = ∑ j : Fin m₂, (fun i ↦ M i j) ⬝ᵥ (C *ᵥ (fun i ↦ M i j)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Trace double-bound for `(Aᵀ * (B⁻¹ ^ k) * A).trace` in terms of any unit eigenvector `u` of
`B` associated with `smallestEigenvalue hm₁ hB`, together with strict positivity of both bounds
when `Aᵀ *ᵥ u ≠ 0`. -/
theorem trace_transpose_mul_inv_pow_mul_bounds_of_eigenvector
    {m₁ m₂ k : ℕ} (hm₁ : 0 < m₁) (hk : 1 ≤ k)
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef)
    {u : Fin m₁ → ℝ} (hu_eig : B *ᵥ u = smallestEigenvalue hm₁ hB • u)
    (hu_unit : u ⬝ᵥ u = 1) (huA : Aᵀ *ᵥ u ≠ 0) :
    let B_L : ℝ := u ⬝ᵥ ((A * Aᵀ) *ᵥ u)
    let B_U : ℝ := (A * Aᵀ).trace
    0 < B_L ∧ 0 < B_U ∧
      (B_L / largestEigenvalue hm₁ hB ^ k) * matrixCond hm₁ hB ^ k ≤
        (Aᵀ * (B⁻¹ ^ k) * A).trace ∧
      (Aᵀ * (B⁻¹ ^ k) * A).trace ≤
        (B_U / largestEigenvalue hm₁ hB ^ k) * matrixCond hm₁ hB ^ k := by
  intro B_L B_U
  have _ := hk
  have hmax_pos : 0 < largestEigenvalue hm₁ hB := largestEigenvalue_pos hm₁ hB
  have hBL_eq : B_L = ∑ j : Fin m₂, (u ⬝ᵥ fun i ↦ A i j) ^ 2 := by
    dsimp [B_L]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq, mul_comm]
  have hBL_pos : 0 < B_L := by
    rw [hBL_eq]; obtain ⟨j, hj⟩ := Function.ne_iff.mp huA
    have hj_ne : (u ⬝ᵥ fun i ↦ A i j) ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hj
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj_ne⟩
  have hBU_eq : B_U = ∑ j : Fin m₂, (fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j) := by
    dsimp [B_U]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct]
    exact Finset.sum_comm
  have hBL_le_BU : B_L ≤ B_U := by
    rw [hBL_eq, hBU_eq]
    exact Finset.sum_le_sum fun j _ ↦ single_sq_dotProduct_le hu_unit (fun i ↦ A i j)
  have hcond_eq : ∀ x : ℝ,
      (x / largestEigenvalue hm₁ hB ^ k) * matrixCond hm₁ hB ^ k =
        (smallestEigenvalue hm₁ hB ^ k)⁻¹ * x := fun x ↦ by
    rw [matrixCond_def, div_pow, div_mul_div_cancel₀ (pow_ne_zero k hmax_pos.ne'), div_eq_inv_mul]
  refine ⟨hBL_pos, hBL_pos.trans_le hBL_le_BU, ?_, ?_⟩
  · rw [hcond_eq B_L, hBL_eq, Finset.mul_sum, trace_transpose_mul_mid_mul A (B⁻¹ ^ k)]
    exact Finset.sum_le_sum fun j _ ↦
      col_dotProduct_inv_pow_ge_of_unit_eigenvector hm₁ hB hu_eig hu_unit (fun i ↦ A i j)
  · rw [hcond_eq B_U, hBU_eq, Finset.mul_sum, trace_transpose_mul_mid_mul A (B⁻¹ ^ k)]
    exact Finset.sum_le_sum fun j _ ↦
      dotProduct_inv_pow_mulVec_le_of_posDef hm₁ hB k (fun i ↦ A i j)

/-- Trace double-bound for `(Aᵀ * (B⁻¹ ^ k) * A).trace` specialized to
`smallestEigenvector hm₁ hB`. -/
theorem trace_transpose_mul_inv_pow_mul_bounds
    {m₁ m₂ k : ℕ} (hm₁ : 0 < m₁) (hk : 1 ≤ k)
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef)
    (huA : Aᵀ *ᵥ smallestEigenvector hm₁ hB ≠ 0) :
    let u := smallestEigenvector hm₁ hB
    let B_L : ℝ := u ⬝ᵥ ((A * Aᵀ) *ᵥ u)
    let B_U : ℝ := (A * Aᵀ).trace
    0 < B_L ∧ 0 < B_U ∧
      (B_L / largestEigenvalue hm₁ hB ^ k) * matrixCond hm₁ hB ^ k ≤
        (Aᵀ * (B⁻¹ ^ k) * A).trace ∧
      (Aᵀ * (B⁻¹ ^ k) * A).trace ≤
        (B_U / largestEigenvalue hm₁ hB ^ k) * matrixCond hm₁ hB ^ k :=
  trace_transpose_mul_inv_pow_mul_bounds_of_eigenvector hm₁ hk A hB
    (mulVec_smallestEigenvector hm₁ hB) (dotProduct_smallestEigenvector_self hm₁ hB) huA

/-- Trace double-bound for `(B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace` in terms of any unit eigenvector
`u` of `B` associated with `smallestEigenvalue hm₁ hB`, together with strict positivity of both
bounds when `u ⬝ᵥ (A *ᵥ u) ≠ 0`. -/
theorem trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds_of_eigenvector
    {m₁ : ℕ} (hm₁ : 0 < m₁)
    (A : Matrix (Fin m₁) (Fin m₁) ℝ) {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef)
    {u : Fin m₁ → ℝ} (hu_eig : B *ᵥ u = smallestEigenvalue hm₁ hB • u)
    (hu_unit : u ⬝ᵥ u = 1) (huAu : u ⬝ᵥ (A *ᵥ u) ≠ 0) :
    let B_L : ℝ := (u ⬝ᵥ (A *ᵥ u)) ^ 2
    let B_U : ℝ := (A * Aᵀ).trace
    0 < B_L ∧ 0 < B_U ∧
      (B_L / largestEigenvalue hm₁ hB ^ 3) * matrixCond hm₁ hB ^ 3 ≤
        (B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace ∧
      (B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace ≤
        (B_U / largestEigenvalue hm₁ hB ^ 3) * matrixCond hm₁ hB ^ 3 := by
  intro B_L B_U
  have hmax_pos : 0 < largestEigenvalue hm₁ hB := largestEigenvalue_pos hm₁ hB
  have hmin_pos : 0 < smallestEigenvalue hm₁ hB := smallestEigenvalue_pos hm₁ hB
  have hBL_pos : 0 < B_L := sq_pos_of_ne_zero huAu
  have hBU_rows : B_U = ∑ j : Fin m₁, (fun i ↦ Aᵀ i j) ⬝ᵥ (fun i ↦ Aᵀ i j) := by
    dsimp [B_U]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct]
  have hBL_le_BU : B_L ≤ B_U := by
    have h1 : B_L ≤ (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
      dsimp [B_L]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm (Aᵀ *ᵥ u) u]
      exact single_sq_dotProduct_le hu_unit (Aᵀ *ᵥ u)
    have hBU_cols : B_U = ∑ j : Fin m₁, (fun i ↦ A i j) ⬝ᵥ (fun i ↦ A i j) := by
      dsimp [B_U]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct]
      exact Finset.sum_comm
    refine h1.trans ?_
    rw [hBU_cols, show (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) = ∑ j : Fin m₁, (u ⬝ᵥ fun i ↦ A i j) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq, mul_comm]]
    exact Finset.sum_le_sum fun j _ ↦ single_sq_dotProduct_le hu_unit (fun i ↦ A i j)
  have hBinv_symm : B⁻¹ᵀ = B⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB.inv.isHermitian
  let P : Matrix (Fin m₁) (Fin m₁) ℝ := (A * B⁻¹)ᵀ * B⁻¹ * (A * B⁻¹)
  have hP_eq : P = B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹ := by
    dsimp [P]; rw [Matrix.transpose_mul, hBinv_symm]; simp only [Matrix.mul_assoc]
  have hP_psd : P.PosSemidef := by
    dsimp [P]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.inv.posSemidef.conjTranspose_mul_mul_same (A * B⁻¹)
  have huPu_le_trace : u ⬝ᵥ (P *ᵥ u) ≤ P.trace := by
    let hHP := hP_psd.isHermitian
    let ux : EuclideanSpace ℝ (Fin m₁) := WithLp.toLp 2 u
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m₁)))
    let wP : OrthonormalBasis (Fin (Fintype.card (Fin m₁))) ℝ (EuclideanSpace ℝ (Fin m₁)) :=
      hHP.eigenvectorBasis.reindex e.symm
    have hwP : ∀ j : Fin (Fintype.card (Fin m₁)),
        Matrix.toEuclideanLin P (wP j) = (hHP.eigenvalues (e j) : ℝ) • wP j := fun j ↦ by
      apply WithLp.ofLp_injective 2
      simpa [wP, e, Matrix.toLpLin_apply] using hHP.mulVec_eigenvectorBasis (e j)
    have hexp := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
      (Matrix.toEuclideanLin P) wP hwP ux
    have hinnerP : RCLike.re (@inner ℝ (EuclideanSpace ℝ (Fin m₁)) _
        (Matrix.toEuclideanLin P ux) ux) = u ⬝ᵥ (P *ᵥ u) := by
      rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
    rw [hinnerP] at hexp
    rw [hexp, show P.trace = ∑ i : Fin m₁, hHP.eigenvalues i by
      simpa using hHP.trace_eq_sum_eigenvalues, ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hP_psd.eigenvalues_nonneg (e j)) ?_
    have hsum := wP.sum_sq_norm_inner_right ux
    rw [PiLp.norm_sq_eq_of_L2, show (∑ i, ‖ux i‖ ^ 2) = 1 by
      simpa [ux, dotProduct, sq] using hu_unit] at hsum
    rw [wP.repr_apply_apply ux j, ← hsum]
    exact Finset.single_le_sum
      (f := fun l ↦ ‖@inner ℝ (EuclideanSpace ℝ (Fin m₁)) _ (wP l) ux‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hcond3_eq : ∀ x : ℝ,
      (x / largestEigenvalue hm₁ hB ^ 3) * matrixCond hm₁ hB ^ 3 =
        (smallestEigenvalue hm₁ hB ^ 3)⁻¹ * x := fun x ↦ by
    rw [matrixCond_def, div_pow, div_mul_div_cancel₀ (pow_ne_zero 3 hmax_pos.ne'), div_eq_inv_mul]
  refine ⟨hBL_pos, hBL_pos.trans_le hBL_le_BU, ?_, ?_⟩
  · rw [hcond3_eq B_L, ← hP_eq]
    refine le_trans ?_ huPu_le_trace
    have hy0 : (A * B⁻¹) *ᵥ u = (smallestEigenvalue hm₁ hB)⁻¹ • (A *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, inv_mulVec_of_eigenvector hB hmin_pos.ne' hu_eig,
        Matrix.mulVec_smul]
    have huPu_eq : u ⬝ᵥ (P *ᵥ u) = ((A * B⁻¹) *ᵥ u) ⬝ᵥ (B⁻¹ *ᵥ ((A * B⁻¹) *ᵥ u)) := by
      dsimp [P]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [huPu_eq]
    have hstep := col_dotProduct_inv_pow_ge_of_unit_eigenvector (k := 1) hm₁ hB hu_eig hu_unit
      ((A * B⁻¹) *ᵥ u)
    simp only [pow_one] at hstep
    have hlhs : (smallestEigenvalue hm₁ hB)⁻¹ * (u ⬝ᵥ ((A * B⁻¹) *ᵥ u)) ^ 2 =
        (smallestEigenvalue hm₁ hB ^ 3)⁻¹ * B_L := by
      rw [hy0, dotProduct_smul, smul_eq_mul]; dsimp [B_L]; ring
    linarith
  · rw [hcond3_eq B_U, ← hP_eq]
    have hstep1 : P.trace ≤ (smallestEigenvalue hm₁ hB)⁻¹ *
        ∑ j : Fin m₁, (fun i ↦ (A * B⁻¹) i j) ⬝ᵥ (fun i ↦ (A * B⁻¹) i j) := by
      dsimp [P]
      rw [trace_transpose_mul_mid_mul (A * B⁻¹) B⁻¹, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa only [pow_one] using
          dotProduct_inv_pow_mulVec_le_of_posDef hm₁ hB 1 (fun i ↦ (A * B⁻¹) i j)
    have hsum_e : (∑ j : Fin m₁, (fun i ↦ (A * B⁻¹) i j) ⬝ᵥ (fun i ↦ (A * B⁻¹) i j)) =
        ∑ j : Fin m₁, (fun i ↦ Aᵀ i j) ⬝ᵥ ((B⁻¹ ^ 2) *ᵥ (fun i ↦ Aᵀ i j)) := by
      have h1 : (∑ j : Fin m₁, (fun i ↦ (A * B⁻¹) i j) ⬝ᵥ (fun i ↦ (A * B⁻¹) i j)) =
          ((A * B⁻¹)ᵀ * (A * B⁻¹)).trace := by
        simpa using (trace_transpose_mul_mid_mul (A * B⁻¹) 1).symm
      have h2 : ((A * B⁻¹)ᵀ * (A * B⁻¹)).trace = ((Aᵀ)ᵀ * (B⁻¹ ^ 2) * Aᵀ).trace := by
        rw [Matrix.transpose_transpose, Matrix.transpose_mul, hBinv_symm, Matrix.trace_mul_cycle,
          sq]
        simp only [Matrix.mul_assoc]
      rw [h1, h2, trace_transpose_mul_mid_mul Aᵀ (B⁻¹ ^ 2)]
    have hstep2 : (∑ j : Fin m₁, (fun i ↦ Aᵀ i j) ⬝ᵥ ((B⁻¹ ^ 2) *ᵥ (fun i ↦ Aᵀ i j))) ≤
        (smallestEigenvalue hm₁ hB ^ 2)⁻¹ * B_U := by
      rw [hBU_rows, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        dotProduct_inv_pow_mulVec_le_of_posDef hm₁ hB 2 (fun i ↦ Aᵀ i j)
    calc
      P.trace ≤ (smallestEigenvalue hm₁ hB)⁻¹ *
          ∑ j : Fin m₁, (fun i ↦ Aᵀ i j) ⬝ᵥ ((B⁻¹ ^ 2) *ᵥ (fun i ↦ Aᵀ i j)) := by
        rwa [hsum_e] at hstep1
      _ ≤ (smallestEigenvalue hm₁ hB)⁻¹ * ((smallestEigenvalue hm₁ hB ^ 2)⁻¹ * B_U) :=
        mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hmin_pos.le)
      _ = (smallestEigenvalue hm₁ hB ^ 3)⁻¹ * B_U := by rw [← mul_assoc, ← mul_inv]; ring_nf

/-- Trace double-bound for `(B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace` specialized to
`smallestEigenvector hm₁ hB`. -/
theorem trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds
    {m₁ : ℕ} (hm₁ : 0 < m₁)
    (A : Matrix (Fin m₁) (Fin m₁) ℝ) {B : Matrix (Fin m₁) (Fin m₁) ℝ} (hB : B.PosDef)
    (huAu : smallestEigenvector hm₁ hB ⬝ᵥ (A *ᵥ smallestEigenvector hm₁ hB) ≠ 0) :
    let u := smallestEigenvector hm₁ hB
    let B_L : ℝ := (u ⬝ᵥ (A *ᵥ u)) ^ 2
    let B_U : ℝ := (A * Aᵀ).trace
    0 < B_L ∧ 0 < B_U ∧
      (B_L / largestEigenvalue hm₁ hB ^ 3) * matrixCond hm₁ hB ^ 3 ≤
        (B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace ∧
      (B⁻¹ * Aᵀ * B⁻¹ * A * B⁻¹).trace ≤
        (B_U / largestEigenvalue hm₁ hB ^ 3) * matrixCond hm₁ hB ^ 3 :=
  trace_inv_mul_transpose_mul_inv_mul_mul_inv_bounds_of_eigenvector hm₁ A hB
    (mulVec_smallestEigenvector hm₁ hB) (dotProduct_smallestEigenvector_self hm₁ hB) huAu

end ConditionNumberAndTraceBounds

section RegularizedLeastSquaresAndMatrixCalculus

open scoped Matrix Matrix.Norms.Frobenius

/-- Ordinary least-squares estimator `\hat{\theta}^{\mathrm{LS}} = (\Phi^T \Phi)^{-1} \Phi^T Y`,
implemented via `ProbabilityTheory.multipleOlsEstimate`. -/
noncomputable def lsEstimator {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) :
    Fin n → ℝ :=
  ProbabilityTheory.multipleOlsEstimate Φ Y

lemma lsEstimator_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) :
    lsEstimator Φ Y = ProbabilityTheory.multipleOlsEstimate Φ Y := by rfl

@[simp, grind =]
lemma lsEstimator_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) (i : Fin n) :
    lsEstimator Φ Y i = ((Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ Y)) i := by
  rw [lsEstimator_def, ProbabilityTheory.multipleOlsEstimate_def, ProbabilityTheory.gramMatrix_def]

/-- Unbiased residual variance estimator
`\widehat{\sigma^2} = \|Y - \Phi \hat{\theta}^{\mathrm{LS}}\|_2^2 / (N - n)` from the linear
regression model. -/
noncomputable def lsNoiseVarEstimator {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) :
    ℝ :=
  ProbabilityTheory.olsObjective Φ Y (lsEstimator Φ Y) / ((N : ℝ) - (n : ℝ))

lemma lsNoiseVarEstimator_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) :
    lsNoiseVarEstimator Φ Y =
      ProbabilityTheory.olsObjective Φ Y (lsEstimator Φ Y) / ((N : ℝ) - (n : ℝ)) := by rfl

@[simp, grind =]
lemma lsNoiseVarEstimator_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) :
    lsNoiseVarEstimator Φ Y =
      (∑ t : Fin N, (Y t - (Φ *ᵥ lsEstimator Φ Y) t) ^ 2) / ((N : ℝ) - (n : ℝ)) := by
  rw [lsNoiseVarEstimator_def, ProbabilityTheory.olsObjective_def]

/-- In the linear model `Y = Φ *ᵥ θ₀ + V` with nonsingular Gram matrix `Φᵀ * Φ`, the LS
estimation error satisfies `lsEstimator Φ Y - θ₀ = (Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ V)`. -/
theorem lsEstimator_sub_true_eq {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (θ₀ : Fin n → ℝ) (V : Fin N → ℝ) (hGram : IsUnit (Φᵀ * Φ).det) :
    lsEstimator Φ (Φ *ᵥ θ₀ + V) - θ₀ = (Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ V) := by
  have hG : IsUnit (ProbabilityTheory.gramMatrix Φ).det := by
    rwa [ProbabilityTheory.gramMatrix_def]
  rw [lsEstimator_def, ProbabilityTheory.multipleOlsEstimate_mulVec_add hG θ₀ V,
    add_sub_cancel_left, ProbabilityTheory.multipleOlsEstimate_def,
    ProbabilityTheory.gramMatrix_def]

/-- Regularized least-squares objective
`\|Y - \Phi \theta\|_2^2 + \sigma^2 \theta^T P^{-1} \theta` with regularization matrix `P` and
noise-variance weight `\sigma^2`. -/
noncomputable def rlsObjective {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) : ℝ :=
  (Y - Φ *ᵥ θ) ⬝ᵥ (Y - Φ *ᵥ θ) + σ_sq * (θ ⬝ᵥ (P⁻¹ *ᵥ θ))

lemma rlsObjective_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    rlsObjective Φ Y σ_sq P θ =
      (Y - Φ *ᵥ θ) ⬝ᵥ (Y - Φ *ᵥ θ) + σ_sq * (θ ⬝ᵥ (P⁻¹ *ᵥ θ)) := by rfl

@[simp, grind =]
lemma rlsObjective_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    rlsObjective Φ Y σ_sq P θ =
      (Y - Φ *ᵥ θ) ⬝ᵥ (Y - Φ *ᵥ θ) + σ_sq * (θ ⬝ᵥ (P⁻¹ *ᵥ θ)) := by rfl

/-- Regularized inverse-covariance matrix `Q = P \Phi^T (\Phi P \Phi^T + \sigma^2 I_N)^{-1}`. -/
noncomputable def rlsQMatrix {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  P * Φᵀ * (Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹

lemma rlsQMatrix_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsQMatrix Φ σ_sq P =
      P * Φᵀ * (Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by rfl

@[simp, grind =]
lemma rlsQMatrix_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (t : Fin N) :
    rlsQMatrix Φ σ_sq P i t =
      (P * Φᵀ * (Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) i t := by rfl

/-- Regularized least-squares estimator `\hat{\theta}^{\mathrm{R}} = Q Y`. -/
noncomputable def rlsEstimator {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  rlsQMatrix Φ σ_sq P *ᵥ Y

lemma rlsEstimator_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsEstimator Φ Y σ_sq P = rlsQMatrix Φ σ_sq P *ᵥ Y := by rfl

@[simp, grind =]
lemma rlsEstimator_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rlsEstimator Φ Y σ_sq P i = (rlsQMatrix Φ σ_sq P *ᵥ Y) i := by rfl

/-- Scaled regularized normal-equation matrix
`\widehat{S}_N = \Phi^T \Phi / N + \sigma^2 P^{-1} / N`. -/
noncomputable def hatSMatrix {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (N : ℝ)⁻¹ • (Φᵀ * Φ) + (σ_sq / (N : ℝ)) • P⁻¹

lemma hatSMatrix_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    hatSMatrix Φ σ_sq P = (N : ℝ)⁻¹ • (Φᵀ * Φ) + (σ_sq / (N : ℝ)) • P⁻¹ := by rfl

@[simp, grind =]
lemma hatSMatrix_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hatSMatrix Φ σ_sq P i j =
      (N : ℝ)⁻¹ * (Φᵀ * Φ) i j + (σ_sq / (N : ℝ)) * P⁻¹ i j := by
  simp [hatSMatrix_def]

/-- Positive definiteness of `\Phi P \Phi^T + \sigma^2 I_N` whenever `P` is positive semidefinite
and `0 < σ_sq`. -/
theorem posDef_rlsCovMatrix {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    (Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have h1 : (Φ * P * Φᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same Φ
  exact (Matrix.PosDef.one.smul hσ).posSemidef_add h1

/-- Positive definiteness of `\Phi^T \Phi + \sigma^2 P^{-1}` whenever `P` is positive definite
and `0 < σ_sq`. -/
theorem posDef_gram_add_smul_inv {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (Φᵀ * Φ + σ_sq • P⁻¹).PosDef := by
  have hgram : (Φᵀ * Φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Φ
  exact (hP.inv.smul hσ).posSemidef_add hgram

/-- Positive definiteness of `\widehat{S}_N` for `0 < N`, `0 < σ_sq`, and positive-definite `P`. -/
theorem posDef_hatSMatrix {N n : ℕ} (hN : 0 < N) (Φ : Matrix (Fin N) (Fin n) ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (hatSMatrix Φ σ_sq P).PosDef := by
  have heq : hatSMatrix Φ σ_sq P = (N : ℝ)⁻¹ • (Φᵀ * Φ + σ_sq • P⁻¹) := by
    rw [hatSMatrix_def, smul_add, smul_smul, div_eq_inv_mul]
  rw [heq]
  exact (posDef_gram_add_smul_inv Φ hσ hP).smul (inv_pos.mpr (Nat.cast_pos.mpr hN))

/-- Push-through identity `rlsQMatrix Φ σ_sq P = (Φᵀ * Φ + σ_sq • P⁻¹)⁻¹ * Φᵀ` when `P` is
positive definite and `0 < σ_sq`. -/
theorem rlsQMatrix_eq_inv_gram_add_mul_transpose {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    rlsQMatrix Φ σ_sq P = (Φᵀ * Φ + σ_sq • P⁻¹)⁻¹ * Φᵀ := by
  let A := Φᵀ * Φ + σ_sq • P⁻¹
  let C := Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_gram_add_smul_inv Φ hσ hP).det_pos.ne'
  have hC_unit : IsUnit C.det :=
    isUnit_iff_ne_zero.mpr (posDef_rlsCovMatrix Φ hσ hP.posSemidef).det_pos.ne'
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hintertwine : A * (P * Φᵀ) = Φᵀ * C := by
    dsimp [A, C]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mul]
  rw [rlsQMatrix_def]
  change P * Φᵀ * C⁻¹ = A⁻¹ * Φᵀ
  calc
    P * Φᵀ * C⁻¹ = (A⁻¹ * A) * (P * Φᵀ) * C⁻¹ := by
      rw [Matrix.nonsing_inv_mul _ hA_unit, Matrix.one_mul]
    _ = A⁻¹ * (A * (P * Φᵀ)) * C⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * (Φᵀ * C) * C⁻¹ := by rw [hintertwine]
    _ = A⁻¹ * Φᵀ * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹ * Φᵀ := by rw [Matrix.mul_nonsing_inv _ hC_unit, Matrix.mul_one]

/-- Normal-equation form `rlsEstimator Φ Y σ_sq P = (Φᵀ * Φ + σ_sq • P⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ Y)`
for positive-definite `P` and `0 < σ_sq`. -/
theorem rlsEstimator_eq_inv_gram_add_mulVec {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    rlsEstimator Φ Y σ_sq P = (Φᵀ * Φ + σ_sq • P⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ Y) := by
  rw [rlsEstimator_def, rlsQMatrix_eq_inv_gram_add_mul_transpose Φ hσ hP, Matrix.mulVec_mulVec]

/-- Normalized form `rlsEstimator Φ Y σ_sq P = (hatSMatrix Φ σ_sq P)⁻¹ *ᵥ ((N : ℝ)⁻¹ • (Φᵀ *ᵥ Y))`
for `0 < N`, `0 < σ_sq`, and positive-definite `P`. -/
theorem rlsEstimator_eq_hatSMatrix_inv_mulVec {N n : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    rlsEstimator Φ Y σ_sq P = (hatSMatrix Φ σ_sq P)⁻¹ *ᵥ ((N : ℝ)⁻¹ • (Φᵀ *ᵥ Y)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let A := Φᵀ * Φ + σ_sq • P⁻¹
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_gram_add_smul_inv Φ hσ hP).det_pos.ne'
  have hS_eq : hatSMatrix Φ σ_sq P = (N : ℝ)⁻¹ • A := by
    dsimp [A]; rw [hatSMatrix_def, smul_add, smul_smul, div_eq_inv_mul]
  have hS_inv : (hatSMatrix Φ σ_sq P)⁻¹ = (N : ℝ) • A⁻¹ := by
    have hS_unit : IsUnit (hatSMatrix Φ σ_sq P).det :=
      isUnit_iff_ne_zero.mpr (posDef_hatSMatrix hN Φ hσ hP).det_pos.ne'
    have hmul : hatSMatrix Φ σ_sq P * ((N : ℝ) • A⁻¹) = 1 := by
      rw [hS_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN_ne, one_smul,
        Matrix.mul_nonsing_inv _ hA_unit]
    calc
      (hatSMatrix Φ σ_sq P)⁻¹ =
          (hatSMatrix Φ σ_sq P)⁻¹ * (hatSMatrix Φ σ_sq P * ((N : ℝ) • A⁻¹)) := by
        rw [hmul, Matrix.mul_one]
      _ = ((hatSMatrix Φ σ_sq P)⁻¹ * hatSMatrix Φ σ_sq P) * ((N : ℝ) • A⁻¹) := by
        rw [Matrix.mul_assoc]
      _ = (N : ℝ) • A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mul]
  rw [rlsEstimator_eq_inv_gram_add_mulVec Φ Y hσ hP, hS_inv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]

/-- Exact quadratic completion of `rlsObjective Φ Y σ_sq P` around `rlsEstimator Φ Y σ_sq P`:
the objective excess equals the quadratic form of `Φᵀ * Φ + σ_sq • P⁻¹` on `θ - θ_hat`. -/
theorem rlsObjective_sub_rlsEstimator_eq {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (θ : Fin n → ℝ) :
    let θ_hat := rlsEstimator Φ Y σ_sq P
    rlsObjective Φ Y σ_sq P θ - rlsObjective Φ Y σ_sq P θ_hat =
      (θ - θ_hat) ⬝ᵥ ((Φᵀ * Φ + σ_sq • P⁻¹) *ᵥ (θ - θ_hat)) := by
  intro θ_hat
  let A := Φᵀ * Φ + σ_sq • P⁻¹
  have hA_unit : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (posDef_gram_add_smul_inv Φ hσ hP).det_pos.ne'
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hP.inv.isHermitian
  have hnormal : A *ᵥ θ_hat = Φᵀ *ᵥ Y := by
    dsimp [θ_hat]
    rw [rlsEstimator_eq_inv_gram_add_mulVec Φ Y hσ hP, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
  let δ := θ - θ_hat
  have hθ : θ = θ_hat + δ := by ext i; simp [δ]
  have hquad_Φ : (Y - Φ *ᵥ (θ_hat + δ)) ⬝ᵥ (Y - Φ *ᵥ (θ_hat + δ)) -
      (Y - Φ *ᵥ θ_hat) ⬝ᵥ (Y - Φ *ᵥ θ_hat) =
      -2 * (δ ⬝ᵥ (Φᵀ *ᵥ Y)) + 2 * (δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ θ_hat)) + δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ δ) := by
    let r := Y - Φ *ᵥ θ_hat
    have hrw : Y - Φ *ᵥ (θ_hat + δ) = r - Φ *ᵥ δ := by
      dsimp [r]; rw [Matrix.mulVec_add, sub_add_eq_sub_sub]
    have hexp : (r - Φ *ᵥ δ) ⬝ᵥ (r - Φ *ᵥ δ) - r ⬝ᵥ r =
        -2 * ((Φ *ᵥ δ) ⬝ᵥ r) + (Φ *ᵥ δ) ⬝ᵥ (Φ *ᵥ δ) := by
      simp only [sub_dotProduct, dotProduct_sub]; rw [dotProduct_comm r (Φ *ᵥ δ)]; ring
    have h1 : (Φ *ᵥ δ) ⬝ᵥ Y = δ ⬝ᵥ (Φᵀ *ᵥ Y) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have h2 : (Φ *ᵥ δ) ⬝ᵥ (Φ *ᵥ θ_hat) = δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ θ_hat) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    have hr : (Φ *ᵥ δ) ⬝ᵥ r = δ ⬝ᵥ (Φᵀ *ᵥ Y) - δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ θ_hat) := by
      dsimp [r]; rw [dotProduct_sub, h1, h2]
    have h3 : (Φ *ᵥ δ) ⬝ᵥ (Φ *ᵥ δ) = δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ δ) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, dotProduct_comm]
    change (Y - Φ *ᵥ (θ_hat + δ)) ⬝ᵥ (Y - Φ *ᵥ (θ_hat + δ)) - r ⬝ᵥ r = _
    rw [hrw, hexp, hr, h3]; ring
  have hquad_P : (θ_hat + δ) ⬝ᵥ (P⁻¹ *ᵥ (θ_hat + δ)) - θ_hat ⬝ᵥ (P⁻¹ *ᵥ θ_hat) =
      2 * (δ ⬝ᵥ (P⁻¹ *ᵥ θ_hat)) + δ ⬝ᵥ (P⁻¹ *ᵥ δ) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [show θ_hat ⬝ᵥ (P⁻¹ *ᵥ δ) = δ ⬝ᵥ (P⁻¹ *ᵥ θ_hat) by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPinv_symm, dotProduct_comm]]; ring
  have hlin_zero : δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ θ_hat) + σ_sq * (δ ⬝ᵥ (P⁻¹ *ᵥ θ_hat)) =
      δ ⬝ᵥ (Φᵀ *ᵥ Y) := by
    rw [← show δ ⬝ᵥ (A *ᵥ θ_hat) = δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ θ_hat) + σ_sq * (δ ⬝ᵥ (P⁻¹ *ᵥ θ_hat)) by
      dsimp [A]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul], hnormal]
  have hquad_A : δ ⬝ᵥ (A *ᵥ δ) = δ ⬝ᵥ ((Φᵀ * Φ) *ᵥ δ) + σ_sq * (δ ⬝ᵥ (P⁻¹ *ᵥ δ)) := by
    dsimp [A]; simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  rw [rlsObjective_def, rlsObjective_def]; conv_lhs => rw [hθ]
  have hgoal : ((Y - Φ *ᵥ (θ_hat + δ)) ⬝ᵥ (Y - Φ *ᵥ (θ_hat + δ)) +
        σ_sq * ((θ_hat + δ) ⬝ᵥ (P⁻¹ *ᵥ (θ_hat + δ)))) -
      ((Y - Φ *ᵥ θ_hat) ⬝ᵥ (Y - Φ *ᵥ θ_hat) + σ_sq * (θ_hat ⬝ᵥ (P⁻¹ *ᵥ θ_hat))) =
      ((Y - Φ *ᵥ (θ_hat + δ)) ⬝ᵥ (Y - Φ *ᵥ (θ_hat + δ)) -
        (Y - Φ *ᵥ θ_hat) ⬝ᵥ (Y - Φ *ᵥ θ_hat)) +
      σ_sq * ((θ_hat + δ) ⬝ᵥ (P⁻¹ *ᵥ (θ_hat + δ)) - θ_hat ⬝ᵥ (P⁻¹ *ᵥ θ_hat)) := by ring
  change ((Y - Φ *ᵥ (θ_hat + δ)) ⬝ᵥ (Y - Φ *ᵥ (θ_hat + δ)) +
      σ_sq * ((θ_hat + δ) ⬝ᵥ (P⁻¹ *ᵥ (θ_hat + δ)))) -
    ((Y - Φ *ᵥ θ_hat) ⬝ᵥ (Y - Φ *ᵥ θ_hat) + σ_sq * (θ_hat ⬝ᵥ (P⁻¹ *ᵥ θ_hat))) = δ ⬝ᵥ (A *ᵥ δ)
  rw [hgoal, hquad_Φ, hquad_P, hquad_A]; linear_combination 2 * hlin_zero

/-- Strict global minimum of `rlsObjective`: `rlsEstimator Φ Y σ_sq P` minimizes `rlsObjective`,
with strict inequality whenever `θ ≠ rlsEstimator Φ Y σ_sq P`. -/
theorem rlsEstimator_isMin_rlsObjective {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (θ : Fin n → ℝ) :
    rlsObjective Φ Y σ_sq P (rlsEstimator Φ Y σ_sq P) ≤ rlsObjective Φ Y σ_sq P θ ∧
      (θ ≠ rlsEstimator Φ Y σ_sq P →
        rlsObjective Φ Y σ_sq P (rlsEstimator Φ Y σ_sq P) < rlsObjective Φ Y σ_sq P θ) := by
  have hdiff := rlsObjective_sub_rlsEstimator_eq Φ Y hσ hP θ
  dsimp only at hdiff
  have hA := posDef_gram_add_smul_inv Φ hσ hP
  refine ⟨?_, fun hne ↦ ?_⟩
  · have h0 : 0 ≤ (θ - rlsEstimator Φ Y σ_sq P) ⬝ᵥ
        ((Φᵀ * Φ + σ_sq • P⁻¹) *ᵥ (θ - rlsEstimator Φ Y σ_sq P)) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg (θ - rlsEstimator Φ Y σ_sq P)
    linarith
  · have hpos : 0 < (θ - rlsEstimator Φ Y σ_sq P) ⬝ᵥ
        ((Φᵀ * Φ + σ_sq • P⁻¹) *ᵥ (θ - rlsEstimator Φ Y σ_sq P)) := by
      simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith

/-- Decomposition of the RLS estimation error in the linear model `Y = Φ *ᵥ θ₀ + V` into
regularization bias and scaled noise projection. -/
theorem rlsEstimator_sub_true_eq {N n : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (θ₀ : Fin n → ℝ) (V : Fin N → ℝ)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    rlsEstimator Φ (Φ *ᵥ θ₀ + V) σ_sq P - θ₀ =
      -((σ_sq / (N : ℝ)) • ((hatSMatrix Φ σ_sq P)⁻¹ *ᵥ (P⁻¹ *ᵥ θ₀))) +
        (hatSMatrix Φ σ_sq P)⁻¹ *ᵥ ((N : ℝ)⁻¹ • (Φᵀ *ᵥ V)) := by
  let S := hatSMatrix Φ σ_sq P
  have hS_unit : IsUnit S.det :=
    isUnit_iff_ne_zero.mpr (posDef_hatSMatrix hN Φ hσ hP).det_pos.ne'
  have hgram : (N : ℝ)⁻¹ • ((Φᵀ * Φ) *ᵥ θ₀) = S *ᵥ θ₀ - (σ_sq / (N : ℝ)) • (P⁻¹ *ᵥ θ₀) := by
    dsimp [S]
    rw [hatSMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      add_sub_cancel_right]
  rw [rlsEstimator_eq_hatSMatrix_inv_mulVec hN Φ (Φ *ᵥ θ₀ + V) hσ hP]
  change S⁻¹ *ᵥ ((N : ℝ)⁻¹ • (Φᵀ *ᵥ (Φ *ᵥ θ₀ + V))) - θ₀ =
    -((σ_sq / (N : ℝ)) • (S⁻¹ *ᵥ (P⁻¹ *ᵥ θ₀))) + S⁻¹ *ᵥ ((N : ℝ)⁻¹ • (Φᵀ *ᵥ V))
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_add, Matrix.mulVec_add, hgram,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mulVec,
    Matrix.mulVec_smul]
  abel

/-- Resolvent identity `B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹` for invertible square real matrices
`A` and `B`. -/
theorem matrix_inv_sub_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA,
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]

/-- Frobenius-norm bound on `\widehat{S}_N^{-1}`:
`‖(hatSMatrix Φ σ_sq P)⁻¹‖ ≤ ‖((N : ℝ)⁻¹ • (Φᵀ * Φ))⁻¹‖` whenever `\Phi^T \Phi / N` is positive
definite, `P` is positive definite, and `0 ≤ σ_sq` (`0 < N`). -/
theorem frobenius_norm_hatSMatrix_inv_le {N n : ℕ} (_hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    (hGram : ((N : ℝ)⁻¹ • (Φᵀ * Φ)).PosDef) :
    ‖(hatSMatrix Φ σ_sq P)⁻¹‖ ≤ ‖((N : ℝ)⁻¹ • (Φᵀ * Φ))⁻¹‖ := by
  rw [hatSMatrix_def]
  exact frobenius_norm_inv_add_le hGram
    (hP.inv.posSemidef.smul (div_nonneg hσ (Nat.cast_nonneg N)))

end RegularizedLeastSquaresAndMatrixCalculus

section MatrixInverseCalculus

open scoped Matrix

/-- Entrywise first-order partial derivative `\partial P / \partial \eta_k` of a matrix-valued map
`P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ` at `η`. -/
noncomputable def partialDeriv {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin p) (η : Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ fderiv ℝ (fun ζ ↦ P ζ r s) η (Pi.single k 1)

lemma partialDeriv_def {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin p) (η : Fin p → ℝ) :
    partialDeriv P k η =
      Matrix.of fun r s ↦ fderiv ℝ (fun ζ ↦ P ζ r s) η (Pi.single k 1) := by rfl

@[simp, grind =]
lemma partialDeriv_apply {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin p) (η : Fin p → ℝ) (r s : Fin n) :
    partialDeriv P k η r s = fderiv ℝ (fun ζ ↦ P ζ r s) η (Pi.single k 1) := by rfl

/-- Entrywise second-order partial derivative `\partial^2 P / (\partial \eta_l \partial \eta_k)`
of a matrix-valued map `P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ` at `η`. -/
noncomputable def secondPartialDeriv {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l : Fin p) (η : Fin p → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  partialDeriv (partialDeriv P k) l η

lemma secondPartialDeriv_def {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l : Fin p) (η : Fin p → ℝ) :
    secondPartialDeriv P k l η = partialDeriv (partialDeriv P k) l η := by rfl

@[simp, grind =]
lemma secondPartialDeriv_apply {p n : ℕ}
    (P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l : Fin p) (η : Fin p → ℝ) (r s : Fin n) :
    secondPartialDeriv P k l η r s =
      fderiv ℝ (fun ζ ↦ partialDeriv P k ζ r s) η (Pi.single l 1) := by rfl

private lemma differentiableAt_finset_prod {p : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin p → ℝ) → ℝ} {η : Fin p → ℝ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) η) :
    DifferentiableAt ℝ (fun ζ ↦ ∏ i ∈ s, g i ζ) η := by
  classical
  exact (HasFDerivAt.finsetProd fun i hi ↦ (hg i hi).hasFDerivAt).differentiableAt

private lemma differentiableAt_matrix_mul {p n : ℕ}
    {A B : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ A ζ i j) η)
    (hB : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ B ζ i j) η) (i j : Fin n) :
    DifferentiableAt ℝ (fun ζ ↦ (A ζ * B ζ) i j) η := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)

private lemma partialDeriv_matrix_mul {p n : ℕ}
    {A B : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ A ζ i j) η)
    (hB : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ B ζ i j) η) (k : Fin p) :
    partialDeriv (fun ζ ↦ A ζ * B ζ) k η =
      partialDeriv A k η * B η + A η * partialDeriv B k η := by
  ext i j
  simp only [partialDeriv_apply, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  rw [fderiv_fun_sum (u := Finset.univ) (A := fun r ζ ↦ A ζ i r * B ζ r j)
    (fun r _ ↦ (hA i r).mul (hB r j)), sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fderiv_fun_mul (hA i r) (hB r j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Entrywise differentiability of `ζ ↦ (P ζ)⁻¹` at a point `η` where `P` is entrywise
differentiable and `P η` is positive definite, proved via Cramer's formula. -/
theorem differentiableAt_matrix_inv_of_posDef {p n : ℕ}
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ}
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P ζ i j) η) (hP_pos : (P η).PosDef)
    (i j : Fin n) : DifferentiableAt ℝ (fun ζ ↦ (P ζ)⁻¹ i j) η := by
  have hdet_diff : DifferentiableAt ℝ (fun ζ ↦ (P ζ).det) η := by
    simp only [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
      (differentiableAt_finset_prod Finset.univ fun r _ ↦ hP_diff (σ r) r) _
  have hadj_ent : DifferentiableAt ℝ (fun ζ ↦ (P ζ).adjugate i j) η := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine DifferentiableAt.fun_sum fun σ _ ↦
      DifferentiableAt.const_mul (differentiableAt_finset_prod Finset.univ fun r _ ↦ ?_) _
    by_cases hr : σ r = j <;> simp [hr, hP_diff]
  rw [show (fun ζ ↦ (P ζ)⁻¹ i j) = fun ζ ↦ ((P ζ).det)⁻¹ * (P ζ).adjugate i j by
    ext ζ; simp [Matrix.inv_def]]
  exact (hdet_diff.inv hP_pos.det_pos.ne').mul hadj_ent

/-- First-order partial derivative of a parameterized matrix inverse:
`partialDeriv (fun ζ ↦ (P ζ)⁻¹) k η = -(P η)⁻¹ * partialDeriv P k η * (P η)⁻¹`. -/
theorem partialDeriv_matrix_inv {p n : ℕ}
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P ζ i j) η) (hP_pos : (P η).PosDef) :
    partialDeriv (fun ζ ↦ (P ζ)⁻¹) k η = -(P η)⁻¹ * partialDeriv P k η * (P η)⁻¹ := by
  have hdet_ne : (P η).det ≠ 0 := hP_pos.det_pos.ne'
  have hinv_diff := differentiableAt_matrix_inv_of_posDef hP_diff hP_pos
  have hdet_diff : DifferentiableAt ℝ (fun ζ ↦ (P ζ).det) η := by
    simp only [Matrix.det_apply']
    exact DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul
      (differentiableAt_finset_prod Finset.univ fun r _ ↦ hP_diff (σ r) r) _
  have hzero : partialDeriv (fun ζ ↦ P ζ * (P ζ)⁻¹) k η = 0 := by
    ext i j
    have hmul_ij : (fun ζ ↦ (P ζ * (P ζ)⁻¹) i j) =ᶠ[nhds η]
        fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      filter_upwards [hdet_diff.continuousAt.eventually_ne hdet_ne] with ζ hζ
      exact congrArg (fun M ↦ M i j) (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hζ))
    rw [partialDeriv_apply, Filter.EventuallyEq.fderiv_eq hmul_ij]; simp
  rw [partialDeriv_matrix_mul hP_diff hinv_diff k] at hzero
  have hsum : (P η)⁻¹ * (partialDeriv P k η * (P η)⁻¹ +
      P η * partialDeriv (fun ζ ↦ (P ζ)⁻¹) k η) = 0 := by rw [hzero, Matrix.mul_zero]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mul] at hsum
  simpa [Matrix.neg_mul, Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hsum

/-- Second-order partial derivative of a parameterized matrix inverse on an open neighborhood `U`
where each entry of `P` is `C²` and `P ζ` is positive definite. -/
theorem secondPartialDeriv_matrix_inv {p n : ℕ}
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)} {η : Fin p → ℝ}
    (hU : IsOpen U) (hη : η ∈ U)
    (hP_c2 : ∀ i j, ContDiffOn ℝ 2 (fun ζ ↦ P ζ i j) U)
    (hP_pos : ∀ ζ ∈ U, (P ζ).PosDef) (k l : Fin p) :
    secondPartialDeriv (fun ζ ↦ (P ζ)⁻¹) k l η =
      (P η)⁻¹ * partialDeriv P l η * (P η)⁻¹ * partialDeriv P k η * (P η)⁻¹ -
        (P η)⁻¹ * secondPartialDeriv P k l η * (P η)⁻¹ +
        (P η)⁻¹ * partialDeriv P k η * (P η)⁻¹ * partialDeriv P l η * (P η)⁻¹ := by
  have hPk_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ partialDeriv P k ζ i j) η := fun i j ↦ by
    have hc2 := (hP_c2 i j).contDiffAt (hU.mem_nhds hη)
    have hfd := hc2.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).contDiff.contDiffAt.comp
      η hfd).differentiableAt one_ne_zero
  have hP_diff_on : ∀ ζ ∈ U, ∀ i j, DifferentiableAt ℝ (fun ξ ↦ P ξ i j) ζ := fun ζ hζ i j ↦
    ((hP_c2 i j).contDiffAt (hU.mem_nhds hζ)).differentiableAt (by norm_num)
  have hinv_diff := differentiableAt_matrix_inv_of_posDef (hP_diff_on η hη) (hP_pos η hη)
  have hinner_diff := differentiableAt_matrix_mul hPk_diff hinv_diff
  have heq_second : secondPartialDeriv (fun ζ ↦ (P ζ)⁻¹) k l η =
      -partialDeriv (fun ζ ↦ (P ζ)⁻¹ * (partialDeriv P k ζ * (P ζ)⁻¹)) l η := by
    ext i j
    have hij : (fun ζ ↦ partialDeriv (fun ξ ↦ (P ξ)⁻¹) k ζ i j) =ᶠ[nhds η]
        fun ζ ↦ -(((P ζ)⁻¹ * (partialDeriv P k ζ * (P ζ)⁻¹)) i j) := by
      filter_upwards [hU.mem_nhds hη] with ζ hζ
      rw [partialDeriv_matrix_inv k (hP_diff_on ζ hζ) (hP_pos ζ hζ)]; simp [Matrix.mul_assoc]
    rw [secondPartialDeriv_apply, Filter.EventuallyEq.fderiv_eq hij,
      fderiv_fun_neg, neg_apply, Matrix.neg_apply, partialDeriv_apply]
  rw [heq_second, partialDeriv_matrix_mul hinv_diff hinner_diff l,
    partialDeriv_matrix_mul hPk_diff hinv_diff l,
    partialDeriv_matrix_inv l (hP_diff_on η hη) (hP_pos η hη), ← secondPartialDeriv_def]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, neg_add_rev, neg_neg,
    Matrix.mul_assoc]
  abel

/-- Exact resolvent decomposition of `\widehat{S}_N(\eta_1)^{-1} - \widehat{S}_N(\eta_0)^{-1}` for
two hyperparameter vectors `\eta_0, \eta_1`. -/
theorem hatSMatrix_inv_sub_inv_eq {N n p : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ}
    (hP₀ : (P η₀).PosDef) (hP₁ : (P η₁).PosDef) :
    (hatSMatrix Φ σ_sq (P η₁))⁻¹ - (hatSMatrix Φ σ_sq (P η₀))⁻¹ =
      (σ_sq / (N : ℝ)) •
        ((hatSMatrix Φ σ_sq (P η₁))⁻¹ * (P η₁)⁻¹ * (P η₁ - P η₀) *
          (P η₀)⁻¹ * (hatSMatrix Φ σ_sq (P η₀))⁻¹) := by
  let S₀ := hatSMatrix Φ σ_sq (P η₀)
  let S₁ := hatSMatrix Φ σ_sq (P η₁)
  have hS₀_unit : IsUnit S₀.det :=
    isUnit_iff_ne_zero.mpr (posDef_hatSMatrix hN Φ hσ hP₀).det_pos.ne'
  have hS₁_unit : IsUnit S₁.det :=
    isUnit_iff_ne_zero.mpr (posDef_hatSMatrix hN Φ hσ hP₁).det_pos.ne'
  have hP₀_unit : IsUnit (P η₀).det := isUnit_iff_ne_zero.mpr hP₀.det_pos.ne'
  have hP₁_unit : IsUnit (P η₁).det := isUnit_iff_ne_zero.mpr hP₁.det_pos.ne'
  have hS_diff : S₀ - S₁ = (σ_sq / (N : ℝ)) • ((P η₁)⁻¹ * (P η₁ - P η₀) * (P η₀)⁻¹) := by
    dsimp [S₀, S₁]
    rw [hatSMatrix_def, hatSMatrix_def, add_sub_add_left_eq_sub, ← smul_sub]; congr 1
    rw [← neg_sub (P η₁)⁻¹, matrix_inv_sub_inv hP₀_unit hP₁_unit]
    ext i j; simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  change S₁⁻¹ - S₀⁻¹ = (σ_sq / (N : ℝ)) • (S₁⁻¹ * (P η₁)⁻¹ * (P η₁ - P η₀) * (P η₀)⁻¹ * S₀⁻¹)
  rw [matrix_inv_sub_inv hS₀_unit hS₁_unit, hS_diff, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_affine_segment {p : ℕ} (η₀ δ : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ η₀ + τ • δ) δ t := by
  have h_each : ∀ k : Fin p, HasFDerivAt (fun τ : ℝ ↦ η₀ k + τ * δ k)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (δ k)) t := fun k ↦ by
    simpa using ((hasFDerivAt_id t).smul_const (δ k)).const_add (η₀ k)
  exact (hasFDerivAt_pi.mpr h_each).hasDerivAt.congr_deriv (by ext k; simp)

private lemma hasDerivAt_entry_along_segment {n p : ℕ}
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ} {r s : Fin n} {t : ℝ}
    (hP_diff : DifferentiableAt ℝ (fun ζ ↦ P ζ r s) (η₀ + t • (η₁ - η₀))) :
    HasDerivAt (fun τ : ℝ ↦ P (η₀ + τ • (η₁ - η₀)) r s)
      (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (η₀ + t • (η₁ - η₀)) r s) t := by
  let δ := η₁ - η₀
  have hcomp := (hP_diff.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_affine_segment η₀ δ t)
  change HasDerivAt (fun τ : ℝ ↦ P (η₀ + τ • (η₁ - η₀)) r s)
    (fderiv ℝ (fun ζ ↦ P ζ r s) (η₀ + t • (η₁ - η₀)) δ) t at hcomp
  have hδ_sum : δ = ∑ k : Fin p, (η₁ k - η₀ k) • Pi.single k (1 : ℝ) := by
    ext k; simp [δ, Finset.sum_apply, Pi.single_apply]
  refine hcomp.congr_deriv ?_
  conv_lhs => arg 2; rw [hδ_sum]
  simp [map_sum, map_smul]

/-- Entrywise Lagrange mean value expansion for
`\widehat{S}_N(\eta_1)^{-1} - \widehat{S}_N(\eta_0)^{-1}` along the segment between `\eta_0` and
`\eta_1`: for each matrix entry `(r, s)` there exists `t ∈ [0, 1]` realizing the directional
derivative of `P` along the segment. -/
theorem hatSMatrix_inv_sub_inv_entrywise_mvt {N n p : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ}
    (hP₀ : (P η₀).PosDef) (hP₁ : (P η₁).PosDef)
    (hP_diff : ∀ r s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun ζ ↦ P ζ r s) (η₀ + t • (η₁ - η₀))) :
    ∃ Θ : Matrix (Fin n) (Fin n) ℝ,
      (∀ r s : Fin n, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        Θ r s = ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (η₀ + t • (η₁ - η₀)) r s) ∧
      (hatSMatrix Φ σ_sq (P η₁))⁻¹ - (hatSMatrix Φ σ_sq (P η₀))⁻¹ =
        (σ_sq / (N : ℝ)) • ((hatSMatrix Φ σ_sq (P η₁))⁻¹ * (P η₁)⁻¹ * Θ *
          (P η₀)⁻¹ * (hatSMatrix Φ σ_sq (P η₀))⁻¹) := by
  refine ⟨P η₁ - P η₀, fun r s ↦ ?_, hatSMatrix_inv_sub_inv_eq hN Φ hσ hP₀ hP₁⟩
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ P (η₀ + τ • (η₁ - η₀)) r s)
        (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (η₀ + t • (η₁ - η₀)) r s) t :=
    fun t ht ↦ hasDerivAt_entry_along_segment (hP_diff r s t ht)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ P (η₀ + τ • (η₁ - η₀)) r s)
    (fun t ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (η₀ + t • (η₁ - η₀)) r s)
    zero_lt_one (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  exact ⟨c, Set.Ioo_subset_Icc_self hc, by simpa [Matrix.sub_apply] using hslope.symm⟩

/-- Exact entrywise-integral mean value expansion for
`\widehat{S}_N(\eta_1)^{-1} - \widehat{S}_N(\eta_0)^{-1}` along the segment between `\eta_0` and
`\eta_1` when each entry of `P` is `C¹` on an open set containing the segment. -/
theorem hatSMatrix_inv_sub_inv_integral_mvt {N n p : ℕ} (hN : 0 < N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {P : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)} {η₀ η₁ : Fin p → ℝ}
    (hU : IsOpen U) (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, η₀ + t • (η₁ - η₀) ∈ U)
    (hP_c1 : ∀ r s, ContDiffOn ℝ 1 (fun ζ ↦ P ζ r s) U)
    (hP₀ : (P η₀).PosDef) (hP₁ : (P η₁).PosDef) :
    (hatSMatrix Φ σ_sq (P η₁))⁻¹ - (hatSMatrix Φ σ_sq (P η₀))⁻¹ =
      (σ_sq / (N : ℝ)) • ((hatSMatrix Φ σ_sq (P η₁))⁻¹ * (P η₁)⁻¹ *
        (∑ k : Fin p, (η₁ k - η₀ k) •
          Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1, partialDeriv P k (η₀ + t • (η₁ - η₀)) r s) *
        (P η₀)⁻¹ * (hatSMatrix Φ σ_sq (P η₀))⁻¹) := by
  suffices hP_int : P η₁ - P η₀ = ∑ k : Fin p, (η₁ k - η₀ k) •
      Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1, partialDeriv P k (η₀ + t • (η₁ - η₀)) r s by
    rw [hatSMatrix_inv_sub_inv_eq hN Φ hσ hP₀ hP₁, hP_int]
  ext r s
  let γ : ℝ → (Fin p → ℝ) := fun t ↦ η₀ + t • (η₁ - η₀)
  have hγ_cont : Continuous γ := by fun_prop
  have hPk_cont :
      ∀ k : Fin p, ContinuousOn (fun t : ℝ ↦ partialDeriv P k (γ t) r s) (Set.Icc 0 1) := by
    intro k t ht
    have hfd_cont : ContinuousAt (fderiv ℝ (fun ζ ↦ P ζ r s)) (γ t) :=
      (((hP_c1 r s).contDiffAt (hU.mem_nhds (hseg t ht))).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    let ek : Fin p → ℝ := Pi.single k 1
    exact (((ContinuousLinearMap.apply ℝ ℝ ek).continuous.continuousAt.comp
      hfd_cont).comp hγ_cont.continuousAt).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ P (γ τ) r s)
      (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (γ t) r s) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_entry_along_segment
      (((hP_c1 r s).contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt one_ne_zero)
  have hint_each : ∀ k : Fin p,
      IntervalIntegrable (fun t : ℝ ↦ (η₁ k - η₀ k) * partialDeriv P k (γ t) r s)
        MeasureTheory.volume 0 1 := fun k ↦
    ((hPk_cont k).const_smul (η₁ k - η₀ k)).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (γ t) r s)
      MeasureTheory.volume 0 1 := by
    have hsum := IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_each k
    rwa [show (∑ k : Fin p, fun t : ℝ ↦ (η₁ k - η₀ k) * partialDeriv P k (γ t) r s) =
      fun t : ℝ ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P k (γ t) r s by ext t; simp] at hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_sum
  rw [show P (γ 1) r s = P η₁ r s by simp [γ], show P (γ 0) r s = P η₀ r s by simp [γ]] at hftc
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← hftc, intervalIntegral.integral_finsetSum fun k _ ↦ hint_each k]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul (η₁ k - η₀ k) _

/-- Concrete counterexample refuting a single-point matrix mean value identity: for the smooth
positive-definite diagonal regularization family `P(η) = diag(1 + η₀², 1 + η₀³)` on `ℝ¹`, there is
no single point `\tilde{\eta}` at which `P(1) - P(0) = ∑_k (1 - 0) • \partial_k P(\tilde{\eta})`. -/
theorem not_exists_single_point_mvt_diag_posDef :
    ∃ P : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, ContDiff ℝ ⊤ (fun η ↦ P η i j)) ∧
      (∀ η : Fin 1 → ℝ, η 0 ∈ Set.Icc (0 : ℝ) 1 → (P η).PosDef) ∧
      ∃ η₀ η₁ : Fin 1 → ℝ, η₀ 0 = 0 ∧ η₁ 0 = 1 ∧
        ¬ ∃ η_tilde : Fin 1 → ℝ,
          P η₁ - P η₀ = ∑ k : Fin 1, (η₁ k - η₀ k) • partialDeriv P k η_tilde := by
  let P : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun η ↦ Matrix.diagonal ![1 + (η 0) ^ 2, 1 + (η 0) ^ 3]
  refine ⟨P, fun i j ↦ ?_, fun η hη ↦ ?_, fun _ ↦ 0, fun _ ↦ 1, rfl, rfl, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      · simp only [P, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        fun_prop
  · apply Matrix.PosDef.diagonal; intro i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h0 : 0 ≤ η 0 := hη.1; positivity
  · rintro ⟨η_tilde, h_eq⟩
    let δ : Fin 1 → ℝ := fun _ ↦ 1
    have hP00 : DifferentiableAt ℝ (fun ζ ↦ P ζ 0 0)
        (η_tilde + (0 : ℝ) • (η_tilde + δ - η_tilde)) := by
      simp only [P, Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero]; fun_prop
    have hP11 : DifferentiableAt ℝ (fun ζ ↦ P ζ 1 1)
        (η_tilde + (0 : ℝ) • (η_tilde + δ - η_tilde)) := by
      simp only [P, Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; fun_prop
    have hd00 : partialDeriv P 0 η_tilde 0 0 = 2 * η_tilde 0 := by
      have h1 := hasDerivAt_entry_along_segment (η₀ := η_tilde) (η₁ := η_tilde + δ) (t := 0) hP00
      rw [show (fun τ : ℝ ↦ P (η_tilde + τ • (η_tilde + δ - η_tilde)) 0 0) =
        fun τ : ℝ ↦ 1 + (η_tilde 0 + τ) ^ 2 by ext τ; simp [P, δ]] at h1
      have h2 : HasDerivAt (fun τ : ℝ ↦ 1 + (η_tilde 0 + τ) ^ 2) (2 * η_tilde 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (η_tilde 0)).pow 2).const_add 1
      simpa [Fin.sum_univ_one, δ] using h1.unique h2
    have hd11 : partialDeriv P 0 η_tilde 1 1 = 3 * (η_tilde 0) ^ 2 := by
      have h1 := hasDerivAt_entry_along_segment (η₀ := η_tilde) (η₁ := η_tilde + δ) (t := 0) hP11
      rw [show (fun τ : ℝ ↦ P (η_tilde + τ • (η_tilde + δ - η_tilde)) 1 1) =
        fun τ : ℝ ↦ 1 + (η_tilde 0 + τ) ^ 3 by ext τ; simp [P, δ]] at h1
      have h2 : HasDerivAt (fun τ : ℝ ↦ 1 + (η_tilde 0 + τ) ^ 3) (3 * (η_tilde 0) ^ 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (η_tilde 0)).pow 3).const_add 1
      simpa [Fin.sum_univ_one, δ] using h1.unique h2
    have he00 := congrArg (fun M ↦ M 0 0) h_eq
    have he11 := congrArg (fun M ↦ M 1 1) h_eq
    simp only [Fin.sum_univ_one, Fin.isValue, sub_zero, one_smul, Matrix.sub_apply, P,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hd00, hd11] at he00 he11
    nlinarith

end MatrixInverseCalculus

end Papers.arxiv_2112_10319.FIRLeastSquares




