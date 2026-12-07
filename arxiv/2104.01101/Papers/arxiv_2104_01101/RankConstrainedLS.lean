module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2104_01101.SketchingDefs

import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Sketched Unconstrained and Rank-Constrained Linear Least Squares

This module formalizes Appendix A.1 and Appendix A.2 (`contents/rc_least_squares.tex`) of Linjian
Ma and Edgar Solomonik, *Fast and Accurate Randomized Algorithms for Low-rank Tensor
Decompositions* (`arXiv:2104.01101v2`), under standard Lean axioms:

1. **Low-rank approximation and rank-constrained least squares (`IsBestRankApprox`,
   `IsRankConstrainedLSSol`)**: Eckart–Young truncated-SVD optimality, Frobenius Pythagorean
   decomposition (eq. (A.9), `orthonormal_ls_pythagoras`), and reduction of column-orthonormal
   rank-constrained least squares to best rank-`r` approximation of `X_opt = Pᵀ * B`.
2. **Sketched unconstrained linear least squares (Lemma A.1, ``,
   `unconstrained_ls_of_accurateSketch`)**: reduced thin-polar / QR factorization proof of
   `‖P * X_tilde - P * X_opt‖_F^2 ≤ 4 * ε^2 * ‖P * X_opt - B‖_F^2` and the Pythagorean residual
   corollary `‖P * X_tilde - B‖_F^2 ≤ (1 + 4 * ε^2) * ‖P * X_opt - B‖_F^2` with probability at
   least `1 - δ` for any `(1/2, δ, ε)`-accurate sketching matrix.
3. **Mirsky's singular-value perturbation inequality (Lemma A.2,
   ``, `mirsky_singularValue_perturbation`)**:
   `∑ i : Fin n, (σ_i(A) - σ_i(A + F))^2 ≤ ‖F‖_F^2`.
4. **Sketched rank-constrained linear least squares (Theorem A.3, ``,
   `rank_constrained_ls_deterministic_bound`, `rank_constrained_ls_of_accurateSketch`)**:
   full deterministic perturbation proof following eqs. (A.9)–(A.15) and `(1 - δ)` probability
   residual bound `‖P * X_tilde_r - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖_F^2` for `0 ≤ ε ≤ 1`,
   together with its general polynomial-in-`ε` bound and concrete `truncatedSVD` realization.
5. **Non-vacuity witness (`rank_constrained_ls_nonvacuity_witness`)**: concrete non-degenerate
   intended-domain instance (`s = 3, R = 2, n = 2, r = 1`) with non-identity sketch distortion,
   strictly positive orthogonal residual, and strictly positive low-rank truncation error.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Best Low-Rank Approximation and Rank-Constrained Least Squares -/

/-- `X_r` is a best rank-`≤ r` Frobenius approximation to `A` if `X_r.rank ≤ r` and
`‖A - X_r‖_F ≤ ‖A - Y‖_F` for every matrix `Y` of rank at most `r`. -/
def IsBestRankApprox {α β : Type*} [Fintype α] [Fintype β]
    (A X_r : Matrix α β ℝ) (r : ℕ) : Prop :=
  X_r.rank ≤ r ∧ ∀ Y : Matrix α β ℝ, Y.rank ≤ r → ‖A - X_r‖ ≤ ‖A - Y‖

/-- Definitional expansion of `IsBestRankApprox`. -/
theorem isBestRankApprox_def {α β : Type*} [Fintype α] [Fintype β]
    (A X_r : Matrix α β ℝ) (r : ℕ) :
    IsBestRankApprox A X_r r ↔
      X_r.rank ≤ r ∧ ∀ Y : Matrix α β ℝ, Y.rank ≤ r → ‖A - X_r‖ ≤ ‖A - Y‖ := by
  rfl

/-- Simplification characterization of `IsBestRankApprox`. -/
@[simp, grind =]
theorem isBestRankApprox_iff {α β : Type*} [Fintype α] [Fintype β]
    {A X_r : Matrix α β ℝ} {r : ℕ} :
    IsBestRankApprox A X_r r ↔
      X_r.rank ≤ r ∧ ∀ Y : Matrix α β ℝ, Y.rank ≤ r → ‖A - X_r‖ ≤ ‖A - Y‖ := by
  rfl

/-- The rank-`r` truncated SVD `A.truncatedSVD r` is a best rank-`≤ r` Frobenius approximation to
`A`. -/
theorem isBestRankApprox_truncatedSVD {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (r : ℕ) :
    IsBestRankApprox A (A.truncatedSVD r) r := by
  refine ⟨A.rank_truncatedSVD_le r, fun Y hY ↦ ?_⟩
  have hsq : ‖A - A.truncatedSVD r‖ ^ 2 ≤ ‖A - Y‖ ^ 2 := by
    rw [A.frobenius_norm_sub_truncatedSVD_sq r]
    exact A.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hY
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Any best rank-`≤ r` Frobenius approximation `X_r` to `A` achieves the same squared Frobenius
error as `A.truncatedSVD r`, equal to the tail sum of squared singular values `∑_{j ≥ r} σ_j(A)^2`.
-/
theorem frobenius_norm_sub_sq_of_isBestRankApprox {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {A X_r : Matrix α β ℝ} {r : ℕ} (hX : IsBestRankApprox A X_r r) :
    ‖X_r - A‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 ∧
      ‖X_r - A‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card β) (Fintype.card α)) ↦ r ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin A).singularValues j) ^ 2 := by
  have hle₁ : ‖A - X_r‖ ≤ ‖A - A.truncatedSVD r‖ :=
    hX.2 (A.truncatedSVD r) (A.rank_truncatedSVD_le r)
  have hle₂ : ‖A - A.truncatedSVD r‖ ≤ ‖A - X_r‖ :=
    (isBestRankApprox_truncatedSVD A r).2 X_r hX.1
  have heq : ‖X_r - A‖ ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
    rw [norm_sub_rev X_r A, le_antisymm hle₁ hle₂]
  exact ⟨heq, heq.trans (A.frobenius_norm_sub_truncatedSVD_sq r)⟩

/-- Tail singular-value formula for the squared error of any best rank-`≤ r` Frobenius
approximation `X_r` to `A` on `Fin R × Fin n`. -/
theorem frobenius_norm_sub_sq_eq_tail_singularValue {R n : ℕ}
    {A X_r : Matrix (Fin R) (Fin n) ℝ} {r : ℕ} (hX : IsBestRankApprox A X_r r) :
    ‖X_r - A‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n R) ↦ r ≤ (j : ℕ)),
        A.singularValue j ^ 2 := by
  rw [(frobenius_norm_sub_sq_of_isBestRankApprox hX).2]
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin R)) = min n R := by simp
  let e : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin R))) ≃ Fin (min n R) :=
    finCongr hcard
  rw [← Finset.sum_equiv e]
  · intro j
    have hval : (e j : ℕ) = (j : ℕ) := Fin.val_cast hcard j
    simp [hval]
  · intro j _
    have hval : (e j : ℕ) = (j : ℕ) := Fin.val_cast hcard j
    simp [hval, Matrix.singularValue_def]

/-- `X_r` solves the rank-`≤ r` constrained Frobenius linear least-squares problem
`min_{rank(Y) ≤ r} ‖P * Y - B‖_F`. -/
def IsRankConstrainedLSSol {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : Matrix α β ℝ) (B : Matrix α γ ℝ) (r : ℕ) (X_r : Matrix β γ ℝ) : Prop :=
  X_r.rank ≤ r ∧ ∀ Y : Matrix β γ ℝ, Y.rank ≤ r → ‖P * X_r - B‖ ≤ ‖P * Y - B‖

/-- Definitional expansion of `IsRankConstrainedLSSol`. -/
theorem isRankConstrainedLSSol_def {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : Matrix α β ℝ) (B : Matrix α γ ℝ) (r : ℕ) (X_r : Matrix β γ ℝ) :
    IsRankConstrainedLSSol P B r X_r ↔
      X_r.rank ≤ r ∧ ∀ Y : Matrix β γ ℝ, Y.rank ≤ r → ‖P * X_r - B‖ ≤ ‖P * Y - B‖ := by rfl

/-- Simplification characterization of `IsRankConstrainedLSSol`. -/
@[simp, grind =]
theorem isRankConstrainedLSSol_iff {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : Matrix α β ℝ} {B : Matrix α γ ℝ} {r : ℕ} {X_r : Matrix β γ ℝ} :
    IsRankConstrainedLSSol P B r X_r ↔
      X_r.rank ≤ r ∧ ∀ Y : Matrix β γ ℝ, Y.rank ≤ r → ‖P * X_r - B‖ ≤ ‖P * Y - B‖ := by rfl

/-- General Frobenius Pythagorean identity for unconstrained matrix least squares: if `X_opt`
minimizes `‖P * X - B‖_F`, then `‖P * Y - B‖_F^2 = ‖P * X_opt - B‖_F^2 + ‖P * Y - P * X_opt‖_F^2`
for every `Y`. -/
theorem matrixLeastSquares_pythagoras {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : Matrix α β ℝ} {B : Matrix α γ ℝ} {X_opt : Matrix β γ ℝ}
    (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) (Y : Matrix β γ ℝ) :
    ‖P * Y - B‖ ^ 2 = ‖P * X_opt - B‖ ^ 2 + ‖P * Y - P * X_opt‖ ^ 2 := by
  have hnorm_eq : Pᴴ * (P * X_opt - B) = 0 :=
    Matrix.isMatrixLeastSquaresSol_iff_normal_eq.mp hX_opt
  have horth : ⟪P * X_opt - B, P * (Y - X_opt)⟫_ℝ = 0 := by
    rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, hnorm_eq, Matrix.mul_zero, Matrix.trace_zero]
  have hsplit : P * Y - B = (P * X_opt - B) + P * (Y - X_opt) := by rw [Matrix.mul_sub]; abel
  rw [hsplit, norm_add_sq_real, horth, Matrix.mul_sub]; ring

/-- When `P` has orthonormal columns, `Pᵀ * B` is the unique unconstrained Frobenius least-squares
minimizer of `‖P * X - B‖_F`. -/
theorem isMatrixLeastSquaresSol_transpose_mul_of_isOrthonormalCols {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] {P : Matrix α β ℝ}
    (hP : P.IsOrthonormalCols) (B : Matrix α γ ℝ) :
    P.IsMatrixLeastSquaresSol B (Pᵀ * B) := by
  have hconj : Pᴴ = Pᵀ := by ext i j; simp
  have hu : P.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, hconj]; exact Matrix.isOrthonormalCols_iff.mp hP
  rw [hu.isMatrixLeastSquaresSol_iff, hconj]

/-- When `P` has orthonormal columns, any unconstrained least-squares solution `X_opt` equals
`Pᵀ * B`. -/
theorem eq_transpose_mul_of_isOrthonormalCols_isMatrixLeastSquaresSol {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] {P : Matrix α β ℝ}
    (hP : P.IsOrthonormalCols) {B : Matrix α γ ℝ} {X_opt : Matrix β γ ℝ}
    (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) :
    X_opt = Pᵀ * B := by
  have hconj : Pᴴ = Pᵀ := by ext i j; simp
  have hu : P.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, hconj]; exact Matrix.isOrthonormalCols_iff.mp hP
  rwa [hu.isMatrixLeastSquaresSol_iff, hconj] at hX_opt

/-- Frobenius Pythagorean decomposition for column-orthonormal least squares: when `P` has
orthonormal columns and `X_opt` solves `min_X ‖P * X - B‖_F`, every matrix `Y` satisfies
`‖P * Y - B‖_F^2 = ‖P * X_opt - B‖_F^2 + ‖Y - X_opt‖_F^2`. -/
theorem orthonormal_ls_pythagoras {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols) {B : Matrix α γ ℝ}
    {X_opt : Matrix β γ ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) (Y : Matrix β γ ℝ) :
    ‖P * Y - B‖ ^ 2 = ‖P * X_opt - B‖ ^ 2 + ‖Y - X_opt‖ ^ 2 := by
  rw [matrixLeastSquares_pythagoras hX_opt Y, ← Matrix.mul_sub,
    hP.frobenius_norm_mul_left_eq (Y - X_opt)]

/-- For column-orthonormal `P` and unconstrained least-squares minimizer `X_opt`, solving the
rank-`≤ r` constrained least-squares problem is equivalent to being a best rank-`≤ r` Frobenius
approximation to `X_opt`. -/
theorem isRankConstrainedLSSol_iff_isBestRankApprox {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] {P : Matrix α β ℝ}
    (hP : P.IsOrthonormalCols) {B : Matrix α γ ℝ} {X_opt X_r : Matrix β γ ℝ}
    (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) {r : ℕ} :
    IsRankConstrainedLSSol P B r X_r ↔ IsBestRankApprox X_opt X_r r := by
  rw [isRankConstrainedLSSol_iff, isBestRankApprox_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun Y ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [orthonormal_ls_pythagoras hP hX_opt X_r, orthonormal_ls_pythagoras hP hX_opt Y,
      norm_sub_rev X_r X_opt, norm_sub_rev Y X_opt] at hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  · intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpy : ‖P * X_r - B‖ ^ 2 ≤ ‖P * Y - B‖ ^ 2 := by
      rw [orthonormal_ls_pythagoras hP hX_opt X_r, orthonormal_ls_pythagoras hP hX_opt Y,
        norm_sub_rev X_r X_opt, norm_sub_rev Y X_opt]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hpy

/-- When `P` has orthonormal columns, `(Pᵀ * B).truncatedSVD r` solves the rank-`≤ r` constrained
linear least-squares problem `min_{rank(Y) ≤ r} ‖P * Y - B‖_F`. -/
theorem isRankConstrainedLSSol_truncatedSVD {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols)
    (B : Matrix α γ ℝ) (r : ℕ) :
    IsRankConstrainedLSSol P B r ((Pᵀ * B).truncatedSVD r) :=
  (isRankConstrainedLSSol_iff_isBestRankApprox hP
    (isMatrixLeastSquaresSol_transpose_mul_of_isOrthonormalCols hP B)).mpr
    (isBestRankApprox_truncatedSVD (Pᵀ * B) r)

/-- Any real matrix with orthonormal columns has injective `mulVec` (full column rank). -/
theorem mulVec_injective_of_isOrthonormalCols {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols) :
    Function.Injective P.mulVec := by
  intro x y hxy
  have hmul := congrArg Pᵀ.mulVec hxy
  simpa only [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hP, Matrix.one_mulVec]
    using hmul

/-! ### 2. Sketched Unconstrained Linear Least Squares (``) -/

private theorem unconstrained_ls_deterministic_step {m s R n : ℕ}
    {S₀ : Matrix (Fin m) (Fin s) ℝ} {P Q_P : Matrix (Fin s) (Fin R) ℝ}
    {R_P : Matrix (Fin R) (Fin R) ℝ} {B : Matrix (Fin s) (Fin n) ℝ} {ε : ℝ}
    {X_opt X_tilde : Matrix (Fin R) (Fin n) ℝ}
    (hQ : Q_P.IsOrthonormalCols) (hR : IsUnit R_P) (hPQR : P = Q_P * R_P)
    (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    (hemb : S₀.IsSubspaceEmbedding (LinearMap.range Q_P.toEuclideanLin) (1 / 2))
    (hamm : ‖Q_Pᵀ * S₀ᵀ * S₀ * (B - P * X_opt) - Q_Pᵀ * (B - P * X_opt)‖ ^ 2 ≤
      ε ^ 2 * ‖B - P * X_opt‖ ^ 2)
    (hX_tilde : (S₀ * P).IsMatrixLeastSquaresSol (S₀ * B) X_tilde) :
    ‖P * X_tilde - P * X_opt‖ ^ 2 ≤ 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 := by
  let B_perp : Matrix (Fin s) (Fin n) ℝ := B - P * X_opt
  have hR_det : IsUnit R_P.det := (Matrix.isUnit_iff_isUnit_det R_P).mp hR
  have hRt_det : IsUnit R_Pᵀ.det := by rw [Matrix.det_transpose]; exact hR_det
  have hQtB : Q_Pᵀ * B_perp = 0 := by
    have hnorm : Pᴴ * (P * X_opt - B) = 0 :=
      Matrix.isMatrixLeastSquaresSol_iff_normal_eq.mp hX_opt
    have hPt : Pᵀ * B_perp = 0 := by
      have hconj : Pᴴ = Pᵀ := by ext i j; simp
      rw [hconj] at hnorm
      calc Pᵀ * (B - P * X_opt) = -(Pᵀ * (P * X_opt - B)) := by
            rw [Matrix.mul_sub, Matrix.mul_sub, neg_sub]
        _ = 0 := by rw [hnorm, neg_zero]
    have hRQt : R_Pᵀ * (Q_Pᵀ * B_perp) = 0 := by
      simpa [hPQR, Matrix.transpose_mul, Matrix.mul_assoc] using hPt
    calc Q_Pᵀ * B_perp = (R_Pᵀ⁻¹ * R_Pᵀ) * (Q_Pᵀ * B_perp) := by
          rw [Matrix.nonsing_inv_mul R_Pᵀ hRt_det, Matrix.one_mul]
      _ = R_Pᵀ⁻¹ * (R_Pᵀ * (Q_Pᵀ * B_perp)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hRQt, Matrix.mul_zero]
  let Δ : Matrix (Fin R) (Fin n) ℝ := R_P * (X_tilde - X_opt)
  let G : Matrix (Fin R) (Fin R) ℝ := (S₀ * Q_P)ᴴ * (S₀ * Q_P)
  have hG_real : G = (S₀ * Q_P)ᵀ * (S₀ * Q_P) := by
    dsimp only [G]; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hopt : G * Δ = Q_Pᵀ * S₀ᵀ * S₀ * B_perp := by
    have hsk_norm : (S₀ * P)ᴴ * ((S₀ * P) * X_tilde - S₀ * B) = 0 :=
      Matrix.isMatrixLeastSquaresSol_iff_normal_eq.mp hX_tilde
    have hconj_SP : (S₀ * P)ᴴ = R_Pᵀ * (S₀ * Q_P)ᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPQR, ← Matrix.mul_assoc S₀ Q_P R_P,
        Matrix.transpose_mul]
    have hres_SP : (S₀ * P) * X_tilde - S₀ * B = (S₀ * Q_P) * Δ - S₀ * B_perp := by
      dsimp only [Δ, B_perp]
      rw [hPQR]; simp only [Matrix.mul_sub, Matrix.mul_assoc]; abel_nf
    rw [hconj_SP, hres_SP] at hsk_norm
    have hcancel : (S₀ * Q_P)ᵀ * ((S₀ * Q_P) * Δ - S₀ * B_perp) = 0 := by
      calc (S₀ * Q_P)ᵀ * ((S₀ * Q_P) * Δ - S₀ * B_perp)
          = (R_Pᵀ⁻¹ * R_Pᵀ) * ((S₀ * Q_P)ᵀ * ((S₀ * Q_P) * Δ - S₀ * B_perp)) := by
            rw [Matrix.nonsing_inv_mul R_Pᵀ hRt_det, Matrix.one_mul]
        _ = R_Pᵀ⁻¹ * (R_Pᵀ * (S₀ * Q_P)ᵀ * ((S₀ * Q_P) * Δ - S₀ * B_perp)) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hsk_norm, Matrix.mul_zero]
    rw [Matrix.mul_sub, sub_eq_zero] at hcancel
    rw [hG_real]
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hcancel
  have hQ_conj : Q_Pᴴ * Q_P = 1 := by
    rw [show Q_Pᴴ = Q_Pᵀ by ext i j; simp]
    exact Matrix.isOrthonormalCols_iff.mp hQ
  have hG_det : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (hemb.isUnit_sketchedGram hQ_conj)
  have hG_inv_norm : Matrix.spectralNorm G⁻¹ ≤ 2 := by
    open scoped Matrix.Norms.L2Operator in
    have hle := hemb.l2_opNorm_sketchedGram_inv_le hQ_conj
    rw [← Matrix.spectralNorm_eq_l2OpNorm] at hle
    exact hle.trans (by norm_num)
  have hΔ_le : ‖Δ‖ ≤ 2 * ‖G * Δ‖ := by
    have hΔ_eq : Δ = G⁻¹ * (G * Δ) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG_det, Matrix.one_mul]
    calc ‖Δ‖ = ‖G⁻¹ * (G * Δ)‖ := congrArg norm hΔ_eq
      _ ≤ Matrix.spectralNorm G⁻¹ * ‖G * Δ‖ := Matrix.frobenius_norm_mul_le_spectralNorm_mul _ _
      _ ≤ 2 * ‖G * Δ‖ := mul_le_mul_of_nonneg_right hG_inv_norm (norm_nonneg _)
  have hP_diff : ‖P * X_tilde - P * X_opt‖ = ‖Δ‖ := by
    have heq : P * X_tilde - P * X_opt = Q_P * Δ := by
      dsimp only [Δ]; rw [hPQR, ← Matrix.mul_sub, Matrix.mul_assoc]
    rw [heq, hQ.frobenius_norm_mul_left_eq]
  have hsq₁ : ‖P * X_tilde - P * X_opt‖ ^ 2 ≤ 4 * ‖G * Δ‖ ^ 2 := by
    rw [hP_diff]
    calc ‖Δ‖ ^ 2 ≤ (2 * ‖G * Δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_le 2
      _ = 4 * ‖G * Δ‖ ^ 2 := by ring
  rw [hopt] at hsq₁
  have hamm' : ‖Q_Pᵀ * S₀ᵀ * S₀ * B_perp‖ ^ 2 ≤ ε ^ 2 * ‖P * X_opt - B‖ ^ 2 := by
    have hsub0 : Q_Pᵀ * S₀ᵀ * S₀ * B_perp - Q_Pᵀ * B_perp = Q_Pᵀ * S₀ᵀ * S₀ * B_perp := by
      rw [hQtB, sub_zero]
    have hnorm_rev : ‖B_perp‖ = ‖P * X_opt - B‖ := norm_sub_rev B (P * X_opt)
    simpa [B_perp, hsub0, hnorm_rev] using hamm
  nlinarith

/-- Relative forward-prediction error bound for sketched unconstrained linear least squares:
given a full-column-rank matrix `P ∈ ℝ^{s × R}`, right-hand side `B ∈ ℝ^{s × n}`, optimal
unconstrained least-squares solution `X_opt`, and `(1/2, δ, ε)`-accurate sketching matrix `S`,
every sketched least-squares minimizer `X_tilde` satisfies
`‖P * X_tilde - P * X_opt‖_F^2 ≤ 4 * ε^2 * ‖P * X_opt - B‖_F^2` simultaneously with probability
at least `1 - δ`. -/
theorem unconstrained_ls_of_accurateSketch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m s R n : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin s) (Fin n) ℝ) {δ ε : ℝ} (hacc : IsAccurateSketchingMatrix μ S P (1 / 2) δ ε)
    {X_opt : Matrix (Fin R) (Fin n) ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) :
    1 - δ ≤ μ.real {ω | ∀ X_tilde : Matrix (Fin R) (Fin n) ℝ,
      (S ω * P).IsMatrixLeastSquaresSol (S ω * B) X_tilde →
        ‖P * X_tilde - P * X_opt‖ ^ 2 ≤ 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2} := by
  obtain ⟨Q_P, R_P, hQ_unit, _, hR, hPQR⟩ := Matrix.exists_thin_polar_of_mulVec_injective hP
  have hQ : Q_P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, show Q_Pᵀ = Q_Pᴴ by ext i j; simp]
    exact Matrix.isUnitaryCols_iff.mp hQ_unit
  have hR_det : IsUnit R_P.det := (Matrix.isUnit_iff_isUnit_det R_P).mp hR
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨R_P.toEuclideanLin x, WithLp.ofLp_injective 2 ?_⟩
      change Q_P *ᵥ (R_P *ᵥ x.ofLp) = P *ᵥ x.ofLp
      rw [Matrix.mulVec_mulVec, ← hPQR]
    · rintro _ ⟨y, rfl⟩
      refine ⟨R_P⁻¹.toEuclideanLin y, WithLp.ofLp_injective 2 ?_⟩
      change P *ᵥ (R_P⁻¹ *ᵥ y.ofLp) = Q_P *ᵥ y.ofLp
      rw [hPQR, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv R_P hR_det,
        Matrix.mul_one]
  have hjoint :=
    hacc.probReal_joint_bounds (by norm_num) (by norm_num) hQ hrange (B - P * X_opt)
  refine hjoint.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_))
  rintro ω ⟨hemb, hamm⟩ X_tilde hX_tilde
  exact unconstrained_ls_deterministic_step hQ hR hPQR hX_opt hemb hamm hX_tilde

/-- Pythagorean residual-norm corollary for sketched unconstrained linear least squares:
with probability at least `1 - δ`, every sketched least-squares minimizer `X_tilde` satisfies
`‖P * X_tilde - B‖_F^2 ≤ (1 + 4 * ε^2) * ‖P * X_opt - B‖_F^2`. -/
theorem unconstrained_ls_residual_of_accurateSketch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin s) (Fin n) ℝ) {δ ε : ℝ} (hacc : IsAccurateSketchingMatrix μ S P (1 / 2) δ ε)
    {X_opt : Matrix (Fin R) (Fin n) ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt) :
    1 - δ ≤ μ.real {ω | ∀ X_tilde : Matrix (Fin R) (Fin n) ℝ,
      (S ω * P).IsMatrixLeastSquaresSol (S ω * B) X_tilde →
        ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε ^ 2) * ‖P * X_opt - B‖ ^ 2} := by
  have hls := unconstrained_ls_of_accurateSketch hP B hacc hX_opt
  refine hls.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_))
  intro ω hω X_tilde hX_tilde
  have hbd := hω X_tilde hX_tilde
  rw [matrixLeastSquares_pythagoras hX_opt X_tilde]
  linarith

/-! ### 3. Mirsky's Singular-Value Perturbation Inequality (``) -/

/-- Mirsky's singular-value perturbation inequality summed up to `min n m`:
`∑ i : Fin (min n m), (σ_i(A) - σ_i(A + F))^2 ≤ ‖F‖_F^2`. -/
theorem mirsky_singularValue_perturbation_min {m n : ℕ} (A F : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin (min n m), (A.singularValue i - (A + F).singularValue i) ^ 2 ≤ ‖F‖ ^ 2 := by
  have hhw := Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
    A (A + F) (k := min (Fintype.card (Fin n)) (Fintype.card (Fin m)))
  have hsub : ‖A - (A + F)‖ = ‖F‖ := by
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  rw [hsub] at hhw
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min n m := by simp
  let e : Fin (min n m) ≃ Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) :=
    finCongr hcard.symm
  have heq : (∑ i : Fin (min n m), (A.singularValue i - (A + F).singularValue i) ^ 2) =
      ∑ j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))),
        ((Matrix.toEuclideanLin A).singularValues j -
          (Matrix.toEuclideanLin (A + F)).singularValues j) ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hval : (e i : ℕ) = (i : ℕ) := Fin.val_cast hcard.symm i
    simp [hval, Matrix.singularValue_def]
  exact heq.le.trans hhw

/-- Mirsky's singular-value perturbation inequality across all `n` column indices:
`∑ i : Fin n, (σ_i(A) - σ_i(A + F))^2 ≤ ‖F‖_F^2`. -/
theorem mirsky_singularValue_perturbation {m n : ℕ} (A F : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin n, (A.singularValue i - (A + F).singularValue i) ^ 2 ≤ ‖F‖ ^ 2 := by
  have hzero : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (k : ℕ), min n m ≤ k → M.singularValue k = 0 := by
    intro M k hk; apply Matrix.singularValue_eq_zero_of_rank_le
    exact (le_min (by simpa using M.rank_le_width) (by simpa using M.rank_le_height)).trans hk
  have heq : (∑ i : Fin n, (A.singularValue i - (A + F).singularValue i) ^ 2) =
      ∑ j : Fin (min n m), (A.singularValue j - (A + F).singularValue j) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < min n m)]
    have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < min n m),
        (A.singularValue i - (A + F).singularValue i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : min n m ≤ (i : ℕ) := not_lt.mp (Finset.mem_filter.mp hi).2
      rw [hzero A i hge, hzero (A + F) i hge, sub_self, zero_pow two_ne_zero]
    rw [htail, add_zero]; symm
    refine Finset.sum_bij (fun (j : Fin (min n m)) _ ↦ Fin.castLE (min_le_left n m) j)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ ↦ rfl)
  exact heq.le.trans (mirsky_singularValue_perturbation_min A F)

/-! ### 4. Sketched Rank-Constrained Linear Least Squares (``) -/

/-- Orthogonal-column residual decomposition for rank-constrained least squares: when `P` has
orthonormal columns and `X_opt` solves `min_X ‖P * X - B‖_F`, any candidate `X_tilde_r` and
intermediate `X_tilde_opt` satisfy
`‖P * X_tilde_r - B‖_F^2 = ‖X_tilde_r - X_tilde_opt‖_F^2 + ‖X_tilde_opt - X_opt‖_F^2 +
‖P * X_opt - B‖_F^2 + 2 * ⟪X_tilde_r - X_tilde_opt, X_tilde_opt - X_opt⟫_F`. -/
theorem orthonormal_rcls_error_decomposition {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Fintype γ] {P : Matrix α β ℝ} (hP : P.IsOrthonormalCols)
    {B : Matrix α γ ℝ} {X_opt : Matrix β γ ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    (X_tilde_opt X_tilde_r : Matrix β γ ℝ) :
    ‖P * X_tilde_r - B‖ ^ 2 =
      ‖X_tilde_r - X_tilde_opt‖ ^ 2 + ‖X_tilde_opt - X_opt‖ ^ 2 + ‖P * X_opt - B‖ ^ 2 +
        2 * ⟪X_tilde_r - X_tilde_opt, X_tilde_opt - X_opt⟫_ℝ := by
  rw [orthonormal_ls_pythagoras hP hX_opt X_tilde_r]
  have hsplit : X_tilde_r - X_opt = (X_tilde_r - X_tilde_opt) + (X_tilde_opt - X_opt) := by abel
  rw [hsplit, norm_add_sq_real]; ring

/-- Deterministic perturbation bound for rank-constrained linear least squares:
when `P ∈ ℝ^{s × R}` has orthonormal columns, `X_opt` solves `min_X ‖P * X - B‖_F`, `X_r` solves
`min_{rank(X) ≤ r} ‖P * X - B‖_F`, `X_tilde_r` is a best rank-`≤ r` Frobenius approximation to
`X_tilde_opt`, `0 ≤ ε`, and `‖P * X_tilde_opt - P * X_opt‖_F^2 ≤ 4 * ε^2 * ‖P * X_opt - B‖_F^2`,
both the low-rank truncation error bound
`‖X_tilde_r - X_tilde_opt‖_F^2 ≤ ‖X_r - X_opt‖_F^2 + 4 * ε^2 * ‖P * X_opt - B‖_F^2 +
2 * ε * ‖P * X_r - B‖_F^2` and the residual bound
`‖P * X_tilde_r - B‖_F^2 ≤ (1 + 4 * ε + 12 * ε^2 + 8 * ε^3) * ‖P * X_r - B‖_F^2` hold (reducing
to `(1 + 24 * ε) * ‖P * X_r - B‖_F^2` whenever `ε ≤ 1`). -/
theorem rank_constrained_ls_deterministic_bound {s R n : ℕ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : P.IsOrthonormalCols)
    {B : Matrix (Fin s) (Fin n) ℝ} {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {X_opt X_r X_tilde_opt X_tilde_r : Matrix (Fin R) (Fin n) ℝ}
    (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    (hX_r : IsRankConstrainedLSSol P B r X_r)
    (hX_tilde_r : IsBestRankApprox X_tilde_opt X_tilde_r r)
    (herr : ‖P * X_tilde_opt - P * X_opt‖ ^ 2 ≤ 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2) :
    ‖X_tilde_r - X_tilde_opt‖ ^ 2 ≤
        ‖X_r - X_opt‖ ^ 2 + 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 + 2 * ε * ‖P * X_r - B‖ ^ 2 ∧
      ‖P * X_tilde_r - B‖ ^ 2 ≤
        (1 + 4 * ε + 12 * ε ^ 2 + 8 * ε ^ 3) * ‖P * X_r - B‖ ^ 2 ∧
      (ε ≤ 1 → ‖P * X_tilde_r - B‖ ^ 2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖ ^ 2) := by
  have hpy_r : ‖P * X_r - B‖ ^ 2 = ‖P * X_opt - B‖ ^ 2 + ‖X_r - X_opt‖ ^ 2 :=
    orthonormal_ls_pythagoras hP hX_opt X_r
  have hbest_r : IsBestRankApprox X_opt X_r r :=
    (isRankConstrainedLSSol_iff_isBestRankApprox hP hX_opt).mp hX_r
  have herr_X : ‖X_tilde_opt - X_opt‖ ^ 2 ≤ 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 := by
    have heq : ‖P * X_tilde_opt - P * X_opt‖ = ‖X_tilde_opt - X_opt‖ := by
      rw [← Matrix.mul_sub, hP.frobenius_norm_mul_left_eq]
    rwa [heq] at herr
  let S_tail : Finset (Fin (min n R)) := Finset.univ.filter (fun j : Fin (min n R) ↦ r ≤ (j : ℕ))
  let σ : Fin (min n R) → ℝ := fun j ↦ X_opt.singularValue j
  let δσ : Fin (min n R) → ℝ := fun j ↦ X_tilde_opt.singularValue j - X_opt.singularValue j
  have htail_tilde : ‖X_tilde_r - X_tilde_opt‖ ^ 2 =
      (∑ j ∈ S_tail, σ j ^ 2) + (∑ j ∈ S_tail, δσ j ^ 2) + 2 * ∑ j ∈ S_tail, σ j * δσ j := by
    rw [frobenius_norm_sub_sq_eq_tail_singularValue hX_tilde_r]
    have hterm : ∀ j : Fin (min n R),
        X_tilde_opt.singularValue j ^ 2 = σ j ^ 2 + δσ j ^ 2 + 2 * (σ j * δσ j) := fun j ↦ by
      dsimp only [σ, δσ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have htail_opt : ∑ j ∈ S_tail, σ j ^ 2 = ‖X_r - X_opt‖ ^ 2 :=
    (frobenius_norm_sub_sq_eq_tail_singularValue hbest_r).symm
  have hmirsky_tail : ∑ j ∈ S_tail, δσ j ^ 2 ≤ 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 := by
    have hsub_sum : ∑ j ∈ S_tail, δσ j ^ 2 ≤ ∑ j : Fin (min n R), δσ j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hmirsky : ∑ j : Fin (min n R), δσ j ^ 2 ≤ ‖X_tilde_opt - X_opt‖ ^ 2 := by
      have hm := mirsky_singularValue_perturbation_min X_opt (X_tilde_opt - X_opt)
      rw [add_sub_cancel X_opt X_tilde_opt] at hm
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).le.trans hm
      dsimp only [δσ]; ring_nf
    exact (hsub_sum.trans hmirsky).trans herr_X
  have hcs_sq : (∑ j ∈ S_tail, σ j * δσ j) ^ 2 ≤
      (2 * ε * ‖X_r - X_opt‖ * ‖P * X_opt - B‖) ^ 2 := by
    calc (∑ j ∈ S_tail, σ j * δσ j) ^ 2
        ≤ (∑ j ∈ S_tail, σ j ^ 2) * (∑ j ∈ S_tail, δσ j ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq S_tail σ δσ
      _ = ‖X_r - X_opt‖ ^ 2 * (∑ j ∈ S_tail, δσ j ^ 2) := by rw [htail_opt]
      _ ≤ ‖X_r - X_opt‖ ^ 2 * (4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmirsky_tail (sq_nonneg _)
      _ = (2 * ε * ‖X_r - X_opt‖ * ‖P * X_opt - B‖) ^ 2 := by ring
  have hcs : ∑ j ∈ S_tail, σ j * δσ j ≤ 2 * ε * ‖X_r - X_opt‖ * ‖P * X_opt - B‖ :=
    (abs_le_of_sq_le_sq' hcs_sq (by positivity)).2
  have hamgm₁ : 2 * ∑ j ∈ S_tail, σ j * δσ j ≤ 2 * ε * ‖P * X_r - B‖ ^ 2 := by
    have hsq_diff : 0 ≤ (‖X_r - X_opt‖ - ‖P * X_opt - B‖) ^ 2 := sq_nonneg _
    nlinarith [hcs, hpy_r, hε, hsq_diff]
  have hlowrank_bound : ‖X_tilde_r - X_tilde_opt‖ ^ 2 ≤
      ‖X_r - X_opt‖ ^ 2 + 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 + 2 * ε * ‖P * X_r - B‖ ^ 2 := by
    rw [htail_tilde, htail_opt]; linarith [hmirsky_tail, hamgm₁]
  have herr_norm : ‖X_tilde_opt - X_opt‖ ≤ 2 * ε * ‖P * X_opt - B‖ := by
    have hsq' : ‖X_tilde_opt - X_opt‖ ^ 2 ≤ (2 * ε * ‖P * X_opt - B‖) ^ 2 := by
      have hmul_sq : (2 * ε * ‖P * X_opt - B‖) ^ 2 = 4 * ε ^ 2 * ‖P * X_opt - B‖ ^ 2 := by ring
      linarith [herr_X, hmul_sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  have hinner : 2 * ⟪X_tilde_r - X_tilde_opt, X_tilde_opt - X_opt⟫_ℝ ≤
      2 * ε * (‖X_tilde_r - X_tilde_opt‖ ^ 2 + ‖P * X_opt - B‖ ^ 2) := by
    have hcs_in : ⟪X_tilde_r - X_tilde_opt, X_tilde_opt - X_opt⟫_ℝ ≤
        ‖X_tilde_r - X_tilde_opt‖ * ‖X_tilde_opt - X_opt‖ := real_inner_le_norm _ _
    have hmul : ‖X_tilde_r - X_tilde_opt‖ * ‖X_tilde_opt - X_opt‖ ≤
        2 * ε * ‖X_tilde_r - X_tilde_opt‖ * ‖P * X_opt - B‖ := by
      have h := mul_le_mul_of_nonneg_left herr_norm (norm_nonneg (X_tilde_r - X_tilde_opt))
      linarith
    have hsq_diff : 0 ≤ (‖X_tilde_r - X_tilde_opt‖ - ‖P * X_opt - B‖) ^ 2 := sq_nonneg _
    nlinarith [hcs_in, hmul, hε, hsq_diff]
  have hpoly : ‖P * X_tilde_r - B‖ ^ 2 ≤
      (1 + 4 * ε + 12 * ε ^ 2 + 8 * ε ^ 3) * ‖P * X_r - B‖ ^ 2 := by
    rw [orthonormal_rcls_error_decomposition hP hX_opt X_tilde_opt X_tilde_r]
    have hV_le : ‖P * X_opt - B‖ ^ 2 ≤ ‖P * X_r - B‖ ^ 2 := by
      nlinarith [hpy_r, sq_nonneg ‖X_r - X_opt‖]
    have hW_plus_V : ‖X_tilde_r - X_tilde_opt‖ ^ 2 + ‖P * X_opt - B‖ ^ 2 ≤
        (1 + 2 * ε + 4 * ε ^ 2) * ‖P * X_r - B‖ ^ 2 := by
      nlinarith [hlowrank_bound, hpy_r, hV_le, show 0 ≤ 4 * ε ^ 2 by positivity]
    have hinner' : 2 * ⟪X_tilde_r - X_tilde_opt, X_tilde_opt - X_opt⟫_ℝ ≤
        (2 * ε + 4 * ε ^ 2 + 8 * ε ^ 3) * ‖P * X_r - B‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hW_plus_V (by positivity : 0 ≤ 2 * ε)]
    nlinarith [hlowrank_bound, herr_X, hinner', hpy_r, hV_le, show 0 ≤ 8 * ε ^ 2 by positivity]
  refine ⟨hlowrank_bound, hpoly, fun hε1 ↦ hpoly.trans ?_⟩
  have hcoeff : 1 + 4 * ε + 12 * ε ^ 2 + 8 * ε ^ 3 ≤ 1 + 24 * ε := by
    nlinarith [show ε ^ 2 ≤ ε by nlinarith, sq_nonneg ε]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- Polynomial-in-`ε` error bound for sketched rank-constrained linear least squares (valid for all
`0 ≤ ε`): when `P ∈ ℝ^{s × R}` has orthonormal columns, `S` is a `(1/2, δ, ε)`-accurate sketching
matrix for `P`, and `X_r` solves `min_{rank(X) ≤ r} ‖P * X - B‖_F`, with probability at least
`1 - δ`, every best rank-`≤ r` approximation `X_tilde_r` to any sketched unconstrained least-squares
minimizer `X_tilde_opt` satisfies
`‖P * X_tilde_r - B‖_F^2 ≤ (1 + 4 * ε + 12 * ε^2 + 8 * ε^3) * ‖P * X_r - B‖_F^2`. -/
theorem rank_constrained_ls_poly_of_accurateSketch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : P.IsOrthonormalCols)
    (B : Matrix (Fin s) (Fin n) ℝ) (r : ℕ) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hacc : IsAccurateSketchingMatrix μ S P (1 / 2) δ ε)
    {X_r : Matrix (Fin R) (Fin n) ℝ} (hX_r : IsRankConstrainedLSSol P B r X_r) :
    1 - δ ≤ μ.real {ω | ∀ X_tilde_opt X_tilde_r : Matrix (Fin R) (Fin n) ℝ,
      (S ω * P).IsMatrixLeastSquaresSol (S ω * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_r r →
          ‖P * X_tilde_r - B‖ ^ 2 ≤
            (1 + 4 * ε + 12 * ε ^ 2 + 8 * ε ^ 3) * ‖P * X_r - B‖ ^ 2} := by
  have hX_opt := isMatrixLeastSquaresSol_transpose_mul_of_isOrthonormalCols hP B
  have hls := unconstrained_ls_of_accurateSketch (mulVec_injective_of_isOrthonormalCols hP) B
    hacc hX_opt
  refine hls.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_))
  intro ω hω X_tilde_opt X_tilde_r hX_tilde_opt hX_tilde_r
  exact (rank_constrained_ls_deterministic_bound hP hε hX_opt hX_r hX_tilde_r
    (hω X_tilde_opt hX_tilde_opt)).2.1

/-- Relative residual error bound for sketched rank-constrained linear least squares:
given `P ∈ ℝ^{s × R}` with orthonormal columns, `B ∈ ℝ^{s × n}`, `0 ≤ ε ≤ 1`, a `(1/2, δ, ε)`-
accurate sketching matrix `S`, and a rank-`≤ r` least-squares solution `X_r`, with probability at
least `1 - δ`, every best rank-`≤ r` approximation `X_tilde_r` to any sketched unconstrained
least-squares minimizer `X_tilde_opt` satisfies
`‖P * X_tilde_r - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖_F^2`. -/
theorem rank_constrained_ls_of_accurateSketch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : P.IsOrthonormalCols)
    (B : Matrix (Fin s) (Fin n) ℝ) (r : ℕ) {δ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hacc : IsAccurateSketchingMatrix μ S P (1 / 2) δ ε)
    {X_r : Matrix (Fin R) (Fin n) ℝ} (hX_r : IsRankConstrainedLSSol P B r X_r) :
    1 - δ ≤ μ.real {ω | ∀ X_tilde_opt X_tilde_r : Matrix (Fin R) (Fin n) ℝ,
      (S ω * P).IsMatrixLeastSquaresSol (S ω * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_r r →
          ‖P * X_tilde_r - B‖ ^ 2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖ ^ 2} := by
  have hpoly := rank_constrained_ls_poly_of_accurateSketch hP B r hε0 hacc hX_r
  refine hpoly.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_))
  intro ω hω X_tilde_opt X_tilde_r hX_tilde_opt hX_tilde_r
  have hcoeff : 1 + 4 * ε + 12 * ε ^ 2 + 8 * ε ^ 3 ≤ 1 + 24 * ε := by
    nlinarith [show ε ^ 2 ≤ ε by nlinarith, sq_nonneg ε]
  exact (hω X_tilde_opt X_tilde_r hX_tilde_opt hX_tilde_r).trans
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-- Concrete `pinv` + `truncatedSVD` realization of sketched rank-constrained linear least squares:
with probability at least `1 - δ`, the truncated-SVD estimator
`((S ω * P).pinv * (S ω * B)).truncatedSVD r` satisfies
`‖P * ((S ω * P).pinv * (S ω * B)).truncatedSVD r - B‖_F^2 ≤ (1 + 24 * ε) * ‖P * X_r - B‖_F^2`. -/
theorem rank_constrained_ls_truncatedSVD_of_accurateSketch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s R n : ℕ} {S : Ω → Matrix (Fin m) (Fin s) ℝ}
    {P : Matrix (Fin s) (Fin R) ℝ} (hP : P.IsOrthonormalCols)
    (B : Matrix (Fin s) (Fin n) ℝ) (r : ℕ) {δ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hacc : IsAccurateSketchingMatrix μ S P (1 / 2) δ ε)
    {X_r : Matrix (Fin R) (Fin n) ℝ} (hX_r : IsRankConstrainedLSSol P B r X_r) :
    1 - δ ≤ μ.real {ω |
      ‖P * ((S ω * P).pinv * (S ω * B)).truncatedSVD r - B‖ ^ 2 ≤
        (1 + 24 * ε) * ‖P * X_r - B‖ ^ 2} := by
  have hrcls := rank_constrained_ls_of_accurateSketch hP B r hε0 hε1 hacc hX_r
  refine hrcls.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_))
  intro ω hω
  exact hω ((S ω * P).pinv * (S ω * B)) (((S ω * P).pinv * (S ω * B)).truncatedSVD r)
    (Matrix.isMatrixLeastSquaresSol_pinv_mul (S ω * P) (S ω * B))
    (isBestRankApprox_truncatedSVD ((S ω * P).pinv * (S ω * B)) r)

/-! ### 5. Non-Vacuity Witness (`s = 3, R = 2, n = 2, r = 1`) -/

/-- Non-degenerate intended-domain witness (`m = 3, s = 3, R = 2, n = 2, r = 1`) jointly
instantiating all hypotheses of `rank_constrained_ls_of_accurateSketch` with column-orthonormal
`P`, non-identity sketching matrix `S () = (4 / 5) • 1 ≠ 1`, accuracy parameters
`δ = 0 ∈ [0, 1)` and `ε = 9 / 25 ∈ (0, 1]`, rank-`1` constrained least-squares solution `X_r`,
strictly positive orthogonal residual `0 < ‖P * (Pᵀ * B) - B‖_F`, strictly positive
rank-truncation error `0 < ‖X_r - Pᵀ * B‖_F`, and `0 < ‖P * X_r - B‖_F`. -/
theorem rank_constrained_ls_nonvacuity_witness :
    ∃ (P : Matrix (Fin 3) (Fin 2) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
      (S : Unit → Matrix (Fin 3) (Fin 3) ℝ) (X_r : Matrix (Fin 2) (Fin 2) ℝ) (δ ε : ℝ),
      P.IsOrthonormalCols ∧ S () ≠ 1 ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 < ε ∧ ε ≤ 1 ∧
      IsAccurateSketchingMatrix (Measure.dirac ()) S P (1 / 2) δ ε ∧
      IsRankConstrainedLSSol P B 1 X_r ∧
      0 < ‖P * (Pᵀ * B) - B‖ ∧ 0 < ‖X_r - Pᵀ * B‖ ∧ 0 < ‖P * X_r - B‖ ∧
      (1 - δ ≤ (Measure.dirac ()).real {ω |
        ‖P * ((S ω * P).pinv * (S ω * B)).truncatedSVD 1 - B‖ ^ 2 ≤
          (1 + 24 * ε) * ‖P * X_r - B‖ ^ 2}) := by
  let P : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let B : Matrix (Fin 3) (Fin 2) ℝ := !![3, 0; 0, 2; 1, 0]
  let S : Unit → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ (4 / 5 : ℝ) • 1
  let X_r : Matrix (Fin 2) (Fin 2) ℝ := (Pᵀ * B).truncatedSVD 1
  have hP : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hS_ne : S () ≠ 1 := by
    intro h; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [S] at h00; norm_num at h00
  have hacc : IsAccurateSketchingMatrix (Measure.dirac ()) S P (1 / 2) 0 (9 / 25) := by
    rw [isAccurateSketchingMatrix_iff_of_orthonormal_basis hP rfl]
    refine ⟨measurable_const, ?_, ?_⟩
    · have hemb : (S ()).IsSubspaceEmbedding (LinearMap.range P.toEuclideanLin) (1 / 2) := by
        refine ⟨by norm_num, by norm_num, fun y _ ↦ ?_⟩
        have hSy : (S ()).toEuclideanLin y = (4 / 5 : ℝ) • y :=
          WithLp.ofLp_injective 2 (by simp [S])
        rw [hSy, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5), mul_pow]
        exact ⟨by nlinarith [sq_nonneg ‖y‖], by nlinarith [sq_nonneg ‖y‖]⟩
      have hσ := ((isSubspaceEmbedding_iff_singularValue_sq_bounds hP).mp hemb).2.2
      have huniv : {ω : Unit | ∀ i : Fin 2,
          1 - 1 / 2 ≤ (S ω * P).singularValue i ^ 2 ∧
            (S ω * P).singularValue i ^ 2 ≤ 1 + 1 / 2} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ hσ
      rw [huniv, probReal_univ]; norm_num
    · intro n' B'
      have hbd : ‖Pᵀ * (S ())ᵀ * S () * B' - Pᵀ * B'‖ ^ 2 ≤ (9 / 25 : ℝ) ^ 2 * ‖B'‖ ^ 2 := by
        have hmat : Pᵀ * (S ())ᵀ * S () * B' - Pᵀ * B' = (-9 / 25 : ℝ) • (Pᵀ * B') := by
          ext a b; simp [S, Matrix.mul_apply, Matrix.smul_apply]; ring
        have hPt_le : ‖Pᵀ * B'‖ ^ 2 ≤ ‖B'‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
            Fin.sum_univ_two, Fin.sum_univ_three]
          have hrow0 : ∀ c : Fin n', (Pᵀ * B') 0 c = B' 0 c := fun c ↦ by simp [P, Matrix.mul_apply]
          have hrow1 : ∀ c : Fin n', (Pᵀ * B') 1 c = B' 1 c := fun c ↦ by
            rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [P]
          simp_rw [hrow0, hrow1]
          have hrow2 : 0 ≤ ∑ c : Fin n', B' 2 c * B' 2 c :=
            Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _
          linarith
        rw [hmat, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; nlinarith
      have huniv : {ω : Unit | ‖Pᵀ * (S ω)ᵀ * S ω * B' - Pᵀ * B'‖ ^ 2 ≤
          (9 / 25 : ℝ) ^ 2 * ‖B'‖ ^ 2} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ hbd
      rw [huniv, probReal_univ]; norm_num
  have hX_r : IsRankConstrainedLSSol P B 1 X_r := isRankConstrainedLSSol_truncatedSVD hP B 1
  have hB_perp_pos : 0 < ‖P * (Pᵀ * B) - B‖ := by
    rw [norm_pos_iff]; intro h0
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 2 0) h0
    simp [P, B, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] at h20
  have htrunc_pos : 0 < ‖X_r - Pᵀ * B‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    have hPtB : Pᵀ * B = !![3, 0; 0, 2] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, B, Matrix.mul_apply, Fin.sum_univ_three]
    have hdet : (Pᵀ * B).det ≠ 0 := by rw [hPtB, Matrix.det_fin_two_of]; norm_num
    have hrank2 : (Pᵀ * B).rank = 2 := by
      have hu : IsUnit (Pᵀ * B) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
      simpa using Matrix.rank_of_isUnit (Pᵀ * B) hu
    have hrank1 : X_r.rank ≤ 1 := (Pᵀ * B).rank_truncatedSVD_le 1
    rw [heq, hrank2] at hrank1; omega
  have hres_pos : 0 < ‖P * X_r - B‖ := by
    have hpy := orthonormal_ls_pythagoras hP
      (isMatrixLeastSquaresSol_transpose_mul_of_isOrthonormalCols hP B) X_r
    have hpos_sq : 0 < ‖P * X_r - B‖ ^ 2 := by nlinarith [sq_pos_of_pos hB_perp_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using hpos_sq)
  exact ⟨P, B, S, X_r, 0, 9 / 25, hP, hS_ne, by norm_num, by norm_num, by norm_num, by norm_num,
    hacc, hX_r, hB_perp_pos, htrunc_pos, hres_pos,
    rank_constrained_ls_truncatedSVD_of_accurateSketch hP B 1 (by norm_num) (by norm_num)
      hacc hX_r⟩

end Papers.arxiv_2104_01101
