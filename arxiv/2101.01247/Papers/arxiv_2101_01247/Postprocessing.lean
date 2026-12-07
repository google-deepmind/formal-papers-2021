module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, "A Block Bidiagonalization
   Method for Fixed-Accuracy Low-Rank Matrix Approximation", arXiv:2101.01247 (v1, SIMAX 2022,
   https://doi.org/10.1137/21m1397866), https://arxiv.org/abs/2101.01247. Copyright (c) 2021
   Eric Hallman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2101_01247.Defs

/-!
# Truncated-SVD Postprocessing and Asymptotic Cost Analysis (`arXiv:2101.01247v2`)

Truncated-SVD postprocessing error and rank guarantees, subspace Eckart–Young optimality under
exact projection `Uᵀ * A = B * Vᵀ`, two-stage oversampling stopping bounds, and asymptotic
floating-point operation cost models for `randQB`, `randQB_EI`, `bGKL`, and `randUBV` from Eric
Hallman, *A Block Bidiagonalization Method for Fixed-Accuracy Low-Rank Matrix Approximation*
(`arXiv:2101.01247v2`).

## Main declarations

- `rank_randUBVPostprocessed_le`, `frobenius_norm_sub_randUBVPostprocessed_le`,
  `frobenius_norm_sub_randUBVPostprocessed_le_of_isOrthonormalCols`,
  `frobenius_norm_sub_randUBVPostprocessed_le_of_stop_tol`: rank cap `≤ t`, triangle-bound
  Frobenius postprocessing guarantees with general `U` (under `V.IsOrthonormalCols`) or doubly
  orthonormal `(U, V)`, and the two-stage oversampling criterion `(τ_stop, τ_err)`.
- `frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj`,
  `frobenius_norm_sq_sub_randUBVPostprocessed_eq_of_proj`,
  `frobenius_norm_sub_randUBVPostprocessed_le_of_rank_le`: exact Pythagorean residual splitting,
  singular-value tail and `‖A‖_F^2 - ‖B.truncatedSVD t‖_F^2` identities, and best rank-`≤ t`
  optimality within the `(U, V)` subspace when `Uᵀ * A = B * Vᵀ`.
- `randQBCost`, `randQBEICost`, `bgklCost`, `randUBVCost`, `randUBVCost_eq_bgklCost_add`,
  `randUBVCost_le_randQBEICost`, `randUBVCost_lt_randQBEICost`: asymptotic dense-multiplication
  and QR operation cost models and non-strict / strict `randUBV` vs. `randQB_EI` dominance for
  `m ≥ n`.
- `exists_randUBVPostprocessed_witness_fin_two`: concrete rank-2 diagonal witness `diag(3, 1)` on
  `Matrix (Fin 2) (Fin 2) ℝ` attaining rank at most `1` and exact squared Frobenius truncation
  error `1` at `t = 1`.

## Source correspondence

- `main.tex`:
  - Section 1 (`alg:randqb`, `alg:rbl`) & Section 2.1 (`cost:randqb`, `cost:qb`): `randQBCost`,
    `randQBEICost`.
  - Section 2.2 (`cost:bgkl`): `bgklCost`.
  - Section 4 (`sec:algorithm`, `cost:randubv`): `randUBVCost`, `randUBVCost_eq_bgklCost_add`,
    `randUBVCost_le_randQBEICost`, `randUBVCost_lt_randQBEICost`.
  - Section 4.2 (`Postprocessing of B`) & Section 5.4 (`sec:experiments`, `Stopping tolerance`):
    `rank_randUBVPostprocessed_le`, `frobenius_norm_sub_randUBVPostprocessed_le`,
    `frobenius_norm_sub_randUBVPostprocessed_le_of_isOrthonormalCols`,
    `frobenius_norm_sub_randUBVPostprocessed_le_of_stop_tol`,
    `frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj`,
    `frobenius_norm_sq_sub_randUBVPostprocessed_eq_of_proj`,
    `frobenius_norm_sub_randUBVPostprocessed_le_of_rank_le`,
    `exists_randUBVPostprocessed_witness_fin_two`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for the separate error-indicator bound
discrepancy in `Accuracy.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01247

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Truncated-SVD postprocessing of `B` and subspace Eckart–Young optimality -/

section Postprocessing

private lemma isUnitaryCols_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) : Q.IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
  exact isOrthonormalCols_iff.mp hQ

private lemma frobenius_norm_sq_eq_sum_sq_fin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma sum_sq_singularValues_tail_fin {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (t : ℕ) :
    (∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin q)) (Fintype.card (Fin p))) ↦ t ≤ (j : ℕ)),
        ((toEuclideanLin B).singularValues j) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
        ((toEuclideanLin B).singularValues j) ^ 2 := by
  have hcard : min (Fintype.card (Fin q)) (Fintype.card (Fin p)) = min q p := by simp
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) ?_ ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro _ _ _ _ h
    exact (Fin.castOrderIso hcard).injective h
  · intro j hj
    exact ⟨Fin.cast hcard.symm j, by simpa using hj, by simp⟩
  · intro _ _
    rfl

private lemma frobenius_norm_sq_eq_add_truncatedSVD {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (t : ℕ) :
    ‖B‖ ^ 2 = ‖B.truncatedSVD t‖ ^ 2 + ‖B - B.truncatedSVD t‖ ^ 2 := by
  let L := B.toEuclideanLin
  let v := L.rightSingularBasis
  let W := v.spanIndices {i | (i : ℕ) < t}
  have hW_inv : ∀ u ∈ W, L.adjoint (L u) ∈ W := by
    intro u hu
    have hu' : u ∈ v.spanIndices {i | (i : ℕ) < t} := hu
    rw [OrthonormalBasis.spanIndices_eq_span] at hu'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu'
    · rintro _ ⟨i, hi, rfl⟩
      have hmem : v i ∈ W := v.mem_spanIndices_of_mem hi
      have heig : L.adjoint (L (v i)) = ((L.singularValues i ^ 2 : ℝ)) • v i := by
        simpa [L] using L.adjoint_comp_self_rightSingularBasis i
      rw [heig]
      exact W.smul_mem _ hmem
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul, map_smul]
      exact W.smul_mem c hx
  have hcol_vec (M : Matrix (Fin p) (Fin q) ℝ) (j : Fin q) :
      WithLp.toLp 2 (fun i : Fin p ↦ M i j) = M.toEuclideanLin (EuclideanSpace.single j 1) :=
    WithLp.ofLp_injective 2 (funext fun i ↦ by simp [toLpLin_apply])
  have hcol (j : Fin q) :
      ‖WithLp.toLp 2 (fun i : Fin p ↦ B i j)‖ ^ 2 =
        ‖WithLp.toLp 2 (fun i : Fin p ↦ (B.truncatedSVD t) i j)‖ ^ 2 +
          ‖WithLp.toLp 2 (fun i : Fin p ↦ (B - B.truncatedSVD t) i j)‖ ^ 2 := by
    let x : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single j 1
    let u : EuclideanSpace ℝ (Fin q) := W.starProjection x
    let w : EuclideanSpace ℝ (Fin q) := x - u
    have hu : u ∈ W := Submodule.starProjection_apply_mem W x
    have hw : w ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have htr : (B.truncatedSVD t).toEuclideanLin x = L u := by
      rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
      rfl
    have hrem : (B - B.truncatedSVD t).toEuclideanLin x = L w := by
      rw [map_sub, LinearMap.sub_apply, htr, ← map_sub]
    have horth : ⟪L u, L w⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal W w).mp hw _ (hW_inv u hu)
    have hsum : B.toEuclideanLin x = L u + L w := by
      change L x = L u + L (x - u)
      rw [← map_add, add_sub_cancel]
    rw [hcol_vec B j, hcol_vec (B.truncatedSVD t) j, hcol_vec (B - B.truncatedSVD t) j]
    change ‖B.toEuclideanLin x‖ ^ 2 =
      ‖(B.truncatedSVD t).toEuclideanLin x‖ ^ 2 + ‖(B - B.truncatedSVD t).toEuclideanLin x‖ ^ 2
    rw [hsum, htr, hrem, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq]
  rw [frobenius_norm_sq_eq_sum_col_norm_sq B,
    frobenius_norm_sq_eq_sum_col_norm_sq (B.truncatedSVD t),
    frobenius_norm_sq_eq_sum_col_norm_sq (B - B.truncatedSVD t), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hcol j

/-- Truncated-SVD postprocessing `randUBVPostprocessed U B V t = U * B.truncatedSVD t * Vᵀ` has
matrix rank at most `t` for any factors `(U, B, V)` and target rank `t : ℕ`. -/
theorem rank_randUBVPostprocessed_le {m n p q : ℕ} (U : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) (t : ℕ) :
    (randUBVPostprocessed U B V t).rank ≤ t := by
  rw [randUBVPostprocessed_def]
  exact (rank_mul_le_left _ Vᵀ).trans ((rank_mul_le_right U _).trans (B.rank_truncatedSVD_le t))

/-- When `V` has orthonormal columns (`V.IsOrthonormalCols`) and `U` is arbitrary (allowing
finite-precision loss of orthogonality in one-sided reorthogonalization), the Frobenius error after
rank-`t` postprocessing of `B` is bounded by `‖A - U * B * Vᵀ‖_F` plus `‖U‖_{2→2}` times the
Euclidean norm of the singular-value tail `(σ_j(B))_{j ≥ t}`. -/
theorem frobenius_norm_sub_randUBVPostprocessed_le {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) {V : Matrix (Fin n) (Fin q) ℝ}
    (hV : V.IsOrthonormalCols) (t : ℕ) :
    ‖A - randUBVPostprocessed U B V t‖ ≤
      ‖A - U * B * Vᵀ‖ +
        ‖U.toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt
            (∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
              ((toEuclideanLin B).singularValues j) ^ 2) := by
  have hsplit : A - randUBVPostprocessed U B V t =
      (A - U * B * Vᵀ) + U * (B - B.truncatedSVD t) * Vᵀ := by
    rw [randUBVPostprocessed_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have htail : ‖B - B.truncatedSVD t‖ =
      Real.sqrt
        (∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
          ((toEuclideanLin B).singularValues j) ^ 2) := by
    rw [← sum_sq_singularValues_tail_fin B t, ← B.frobenius_norm_sub_truncatedSVD_sq t,
      Real.sqrt_sq (norm_nonneg _)]
  calc ‖A - randUBVPostprocessed U B V t‖
      = ‖(A - U * B * Vᵀ) + U * (B - B.truncatedSVD t) * Vᵀ‖ := by rw [hsplit]
    _ ≤ ‖A - U * B * Vᵀ‖ + ‖U * (B - B.truncatedSVD t) * Vᵀ‖ := norm_add_le _ _
    _ = ‖A - U * B * Vᵀ‖ + ‖U * (B - B.truncatedSVD t)‖ := by
          rw [hV.frobenius_norm_mul_transpose_right]
    _ ≤ ‖A - U * B * Vᵀ‖ +
          ‖U.toEuclideanLin.toContinuousLinearMap‖ * ‖B - B.truncatedSVD t‖ :=
        add_le_add_right (frobenius_norm_mul_le_opNorm_mul U _) _
    _ = ‖A - U * B * Vᵀ‖ +
          ‖U.toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt
              (∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
                ((toEuclideanLin B).singularValues j) ^ 2) := by rw [htail]

/-- When both `U` and `V` have orthonormal columns, the Frobenius error of
`randUBVPostprocessed U B V t` is bounded by `‖A - U * B * Vᵀ‖_F + ‖B - B.truncatedSVD t‖_F`. -/
theorem frobenius_norm_sub_randUBVPostprocessed_le_of_isOrthonormalCols {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin p) ℝ}
    (B : Matrix (Fin p) (Fin q) ℝ) {V : Matrix (Fin n) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (t : ℕ) :
    ‖A - randUBVPostprocessed U B V t‖ ≤ ‖A - U * B * Vᵀ‖ + ‖B - B.truncatedSVD t‖ := by
  have hsplit : A - randUBVPostprocessed U B V t =
      (A - U * B * Vᵀ) + U * (B - B.truncatedSVD t) * Vᵀ := by
    rw [randUBVPostprocessed_def, Matrix.mul_sub, Matrix.sub_mul]
    abel
  calc ‖A - randUBVPostprocessed U B V t‖
      = ‖(A - U * B * Vᵀ) + U * (B - B.truncatedSVD t) * Vᵀ‖ := by rw [hsplit]
    _ ≤ ‖A - U * B * Vᵀ‖ + ‖U * (B - B.truncatedSVD t) * Vᵀ‖ := norm_add_le _ _
    _ = ‖A - U * B * Vᵀ‖ + ‖B - B.truncatedSVD t‖ := by
          rw [hV.frobenius_norm_mul_transpose_right,
            (isUnitaryCols_of_isOrthonormalCols hU).frobenius_norm_mul_left]

/-- **Two-stage oversampling stopping-and-truncation guarantee**: if `U` and `V` have orthonormal
columns, the stage-1 factorization meets stopping tolerance `‖A - U * B * Vᵀ‖_F ≤ τ_stop`, and the
stage-2 truncated SVD of `B` satisfies `‖B - B.truncatedSVD t‖_F ≤ τ_err - τ_stop`, then
`randUBVPostprocessed U B V t` has rank at most `t` and Frobenius error at most `τ_err`. -/
theorem frobenius_norm_sub_randUBVPostprocessed_le_of_stop_tol {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {V : Matrix (Fin n) (Fin q) ℝ}
    {t : ℕ} {τ_stop τ_err : ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hstop : ‖A - U * B * Vᵀ‖ ≤ τ_stop)
    (htrunc : ‖B - B.truncatedSVD t‖ ≤ τ_err - τ_stop) :
    (randUBVPostprocessed U B V t).rank ≤ t ∧
      ‖A - randUBVPostprocessed U B V t‖ ≤ τ_err := by
  refine ⟨rank_randUBVPostprocessed_le U B V t, ?_⟩
  have htri := frobenius_norm_sub_randUBVPostprocessed_le_of_isOrthonormalCols A B hU hV t
  linarith

/-- **Exact Pythagorean subspace identity**: when `U` and `V` have orthonormal columns and
`Uᵀ * A = B * Vᵀ`, replacing `B` by any `C : Matrix (Fin p) (Fin q) ℝ` splits the squared
Frobenius residual orthogonally as `‖A - U * C * Vᵀ‖_F^2 = ‖A - U * B * Vᵀ‖_F^2 + ‖B - C‖_F^2`. -/
theorem frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {V : Matrix (Fin n) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hproj : Uᵀ * A = B * Vᵀ) (C : Matrix (Fin p) (Fin q) ℝ) :
    ‖A - U * C * Vᵀ‖ ^ 2 = ‖A - U * B * Vᵀ‖ ^ 2 + ‖B - C‖ ^ 2 := by
  let R : Matrix (Fin m) (Fin n) ℝ := A - U * B * Vᵀ
  let Δ : Matrix (Fin m) (Fin n) ℝ := U * (B - C) * Vᵀ
  have hsplit : A - U * C * Vᵀ = R + Δ := by
    dsimp [R, Δ]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hUtR : Uᵀ * R = 0 := by
    dsimp [R]
    rw [Matrix.mul_sub, hproj, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ U,
      isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self]
  have horth : ⟪R, Δ⟫_ℝ = 0 := by
    rw [real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
    have hprod : Δᵀ * R = 0 := by
      dsimp [Δ]
      rw [transpose_mul, transpose_transpose, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        hUtR, Matrix.mul_zero, Matrix.mul_zero]
    rw [hprod, trace_zero]
  have hΔ : ‖Δ‖ = ‖B - C‖ := by
    dsimp [Δ]
    rw [hV.frobenius_norm_mul_transpose_right,
      (isUnitaryCols_of_isOrthonormalCols hU).frobenius_norm_mul_left]
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) R Δ horth,
    ← sq, ← sq, hΔ]

/-- **Exact Pythagorean postprocessing identities**: when `U` and `V` have orthonormal columns and
`Uᵀ * A = B * Vᵀ`, the squared Frobenius error of `randUBVPostprocessed U B V t` equals both
`‖A - U * B * Vᵀ‖_F^2 + ∑_{j ≥ t} σ_j(B)^2` and `‖A‖_F^2 - ‖B.truncatedSVD t‖_F^2`. -/
theorem frobenius_norm_sq_sub_randUBVPostprocessed_eq_of_proj {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {V : Matrix (Fin n) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hproj : Uᵀ * A = B * Vᵀ) (t : ℕ) :
    ‖A - randUBVPostprocessed U B V t‖ ^ 2 =
        ‖A - U * B * Vᵀ‖ ^ 2 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
            ((toEuclideanLin B).singularValues j) ^ 2 ∧
      ‖A - randUBVPostprocessed U B V t‖ ^ 2 = ‖A‖ ^ 2 - ‖B.truncatedSVD t‖ ^ 2 := by
  have hpyth := frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj hU hV hproj (B.truncatedSVD t)
  rw [← randUBVPostprocessed_def] at hpyth
  have htail : ‖B - B.truncatedSVD t‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
        ((toEuclideanLin B).singularValues j) ^ 2 :=
    (B.frobenius_norm_sub_truncatedSVD_sq t).trans (sum_sq_singularValues_tail_fin B t)
  have hzero := frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj hU hV hproj 0
  simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hzero
  have hBsplit := frobenius_norm_sq_eq_add_truncatedSVD B t
  exact ⟨by rw [hpyth, htail], by linarith⟩

/-- **Subspace Eckart–Young optimality of `randUBVPostprocessed`**: when `U` and `V` have
orthonormal columns and `Uᵀ * A = B * Vᵀ`, `randUBVPostprocessed U B V t` minimizes the Frobenius
distance `‖A - U * C * Vᵀ‖_F` over all `C : Matrix (Fin p) (Fin q) ℝ` of rank at most `t`. -/
theorem frobenius_norm_sub_randUBVPostprocessed_le_of_rank_le {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin p) ℝ}
    {B : Matrix (Fin p) (Fin q) ℝ} {V : Matrix (Fin n) (Fin q) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hproj : Uᵀ * A = B * Vᵀ) {C : Matrix (Fin p) (Fin q) ℝ} {t : ℕ} (hC : C.rank ≤ t) :
    ‖A - randUBVPostprocessed U B V t‖ ≤ ‖A - U * C * Vᵀ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [(frobenius_norm_sq_sub_randUBVPostprocessed_eq_of_proj hU hV hproj t).1,
    frobenius_norm_sq_sub_mul_mul_transpose_eq_of_proj hU hV hproj C]
  have hmey : (∑ j ∈ Finset.univ.filter (fun j : Fin (min q p) ↦ t ≤ (j : ℕ)),
      ((toEuclideanLin B).singularValues j) ^ 2) ≤ ‖B - C‖ ^ 2 := by
    rw [← sum_sq_singularValues_tail_fin B t]
    exact B.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hC
  linarith

end Postprocessing

/-! ### 2. Asymptotic FLOP cost models and comparisons -/

section CostModels

/-- Asymptotic operation cost model for prototype fixed-rank randomized subspace iteration
`randQB` on an `m × n` matrix with target column count `l` and power parameter `p`:
`2 * (p + 1) * C_mul * m * n * l + C_qr * m * l ^ 2`. -/
noncomputable def randQBCost (C_mul C_qr : ℝ) (m n l p : ℕ) : ℝ :=
  2 * (p + 1 : ℝ) * C_mul * m * n * l + C_qr * m * (l : ℝ) ^ 2

/-- Definitional formula for `Matrix.randQBCost`. -/
theorem randQBCost_def (C_mul C_qr : ℝ) (m n l p : ℕ) :
    randQBCost C_mul C_qr m n l p =
      2 * (p + 1 : ℝ) * C_mul * m * n * l + C_qr * m * (l : ℝ) ^ 2 := rfl

@[simp, grind =]
theorem randQBCost_zero (C_mul C_qr : ℝ) (m n p : ℕ) :
    randQBCost C_mul C_qr m n 0 p = 0 := by
  simp [randQBCost_def]

/-- Asymptotic operation cost model for incremental fixed-accuracy `randQB_EI` after `t`
iterations with accumulated dimension `l = t * b` and power parameter `p`. -/
noncomputable def randQBEICost (C_mul C_qr : ℝ) (m n t l p : ℕ) : ℝ :=
  2 * C_mul * m * n * l + (1 / 2 : ℝ) * C_mul * (3 * (m : ℝ) + n) * (l : ℝ) ^ 2 +
    (2 / (t : ℝ)) * C_qr * m * (l : ℝ) ^ 2 +
    (p : ℝ) * (2 * C_mul * m * n * l + C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
      (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2)

/-- Definitional formula for `Matrix.randQBEICost`. -/
theorem randQBEICost_def (C_mul C_qr : ℝ) (m n t l p : ℕ) :
    randQBEICost C_mul C_qr m n t l p =
      2 * C_mul * m * n * l + (1 / 2 : ℝ) * C_mul * (3 * (m : ℝ) + n) * (l : ℝ) ^ 2 +
        (2 / (t : ℝ)) * C_qr * m * (l : ℝ) ^ 2 +
        (p : ℝ) * (2 * C_mul * m * n * l + C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
          (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2) := rfl

@[simp, grind =]
theorem randQBEICost_zero (C_mul C_qr : ℝ) (m n t p : ℕ) :
    randQBEICost C_mul C_qr m n t 0 p = 0 := by
  simp [randQBEICost_def]

/-- Asymptotic operation cost model for unstabilized `t`-step block Golub–Kahan bidiagonalization
`bGKL` with accumulated dimension `l = t * b`. -/
noncomputable def bgklCost (C_mul C_qr : ℝ) (m n t l : ℕ) : ℝ :=
  2 * C_mul * m * n * l + (1 / (2 * (t : ℝ))) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
    (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2

/-- Definitional formula for `Matrix.bgklCost`. -/
theorem bgklCost_def (C_mul C_qr : ℝ) (m n t l : ℕ) :
    bgklCost C_mul C_qr m n t l =
      2 * C_mul * m * n * l + (1 / (2 * (t : ℝ))) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
        (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2 := rfl

@[simp, grind =]
theorem bgklCost_zero (C_mul C_qr : ℝ) (m n t : ℕ) :
    bgklCost C_mul C_qr m n t 0 = 0 := by
  simp [bgklCost_def]

/-- Asymptotic operation cost model for one-sided reorthogonalized `randUBV` after `t` iterations
with accumulated dimension `l = t * b` (without deflation augmentation). -/
noncomputable def randUBVCost (C_mul C_qr : ℝ) (m n t l : ℕ) : ℝ :=
  2 * C_mul * m * n * l + C_mul * n * (l : ℝ) ^ 2 +
    (1 / (2 * (t : ℝ))) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
    (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2

/-- Definitional formula for `Matrix.randUBVCost`. -/
theorem randUBVCost_def (C_mul C_qr : ℝ) (m n t l : ℕ) :
    randUBVCost C_mul C_qr m n t l =
      2 * C_mul * m * n * l + C_mul * n * (l : ℝ) ^ 2 +
        (1 / (2 * (t : ℝ))) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
        (1 / (t : ℝ)) * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2 := rfl

@[simp, grind =]
theorem randUBVCost_zero (C_mul C_qr : ℝ) (m n t : ℕ) :
    randUBVCost C_mul C_qr m n t 0 = 0 := by
  simp [randUBVCost_def]

/-- `randUBVCost` equals `bgklCost` plus the `C_mul * n * l ^ 2` cost of full one-sided
reorthogonalization of `V`. -/
theorem randUBVCost_eq_bgklCost_add (C_mul C_qr : ℝ) (m n t l : ℕ) :
    randUBVCost C_mul C_qr m n t l = bgklCost C_mul C_qr m n t l + C_mul * n * (l : ℝ) ^ 2 := by
  rw [randUBVCost_def, bgklCost_def]
  ring

/-- When `n ≤ m`, `1 ≤ t`, and cost constants `C_mul, C_qr ≥ 0`, `randUBVCost` never exceeds
`randQBEICost` at the same `(m, n, t, l)` for any power parameter `p : ℕ`. -/
theorem randUBVCost_le_randQBEICost {C_mul C_qr : ℝ} {m n t : ℕ} (l p : ℕ)
    (hmn : n ≤ m) (ht : 1 ≤ t) (hCmul : 0 ≤ C_mul) (hCqr : 0 ≤ C_qr) :
    randUBVCost C_mul C_qr m n t l ≤ randQBEICost C_mul C_qr m n t l p := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hmn_sub : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
  have ht_sub : (0 : ℝ) ≤ (t : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast ht)
  refine (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ))).mp ?_
  have hdiff :
      (2 * (t : ℝ)) * (randQBEICost C_mul C_qr m n t l p - randUBVCost C_mul C_qr m n t l) =
        C_mul * (2 * (t : ℝ) * ((m : ℝ) - n) + ((t : ℝ) - 1) * ((m : ℝ) + n)) * (l : ℝ) ^ 2 +
          2 * C_qr * ((m : ℝ) - n) * (l : ℝ) ^ 2 +
          (p : ℝ) * (4 * (t : ℝ) * C_mul * m * n * l +
            2 * (t : ℝ) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
            2 * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2) := by
    rw [randQBEICost_def, randUBVCost_def]
    field_simp [ht_ne]
    ring
  have hnn :
      0 ≤ (2 * (t : ℝ)) * (randQBEICost C_mul C_qr m n t l p - randUBVCost C_mul C_qr m n t l) := by
    rw [hdiff]
    positivity
  linarith

/-- Strict FLOP dominance of `randUBV` over `randQB_EI` (even at `p = 0`): when `n ≤ m`,
`2 ≤ t`, `0 < n`, `0 < l`, `0 < C_mul`, and `0 ≤ C_qr`,
`randUBVCost C_mul C_qr m n t l < randQBEICost C_mul C_qr m n t l p`. -/
theorem randUBVCost_lt_randQBEICost {C_mul C_qr : ℝ} {m n t l : ℕ} (p : ℕ)
    (hmn : n ≤ m) (ht : 2 ≤ t) (hn : 0 < n) (hl : 0 < l)
    (hCmul : 0 < C_mul) (hCqr : 0 ≤ C_qr) :
    randUBVCost C_mul C_qr m n t l < randQBEICost C_mul C_qr m n t l p := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ht)
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hmn_sub : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) := sub_nonneg.mpr (by exact_mod_cast hmn)
  have ht_sub : (1 : ℝ) ≤ (t : ℝ) - 1 := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  have hl_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by
    have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    positivity
  refine (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ))).mp ?_
  have hdiff :
      (2 * (t : ℝ)) * (randQBEICost C_mul C_qr m n t l p - randUBVCost C_mul C_qr m n t l) =
        C_mul * (((t : ℝ) - 1) * ((m : ℝ) + n)) * (l : ℝ) ^ 2 +
          (2 * (t : ℝ) * C_mul * ((m : ℝ) - n) * (l : ℝ) ^ 2 +
            2 * C_qr * ((m : ℝ) - n) * (l : ℝ) ^ 2 +
            (p : ℝ) * (4 * (t : ℝ) * C_mul * m * n * l +
              2 * (t : ℝ) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
              2 * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2)) := by
    rw [randQBEICost_def, randUBVCost_def]
    field_simp [ht_ne]
    ring
  have hpos_main : 0 < C_mul * (((t : ℝ) - 1) * ((m : ℝ) + n)) * (l : ℝ) ^ 2 := by
    have ht_pos' : 0 < (t : ℝ) - 1 := lt_of_lt_of_le zero_lt_one ht_sub
    positivity
  have hnn_rest :
      0 ≤ 2 * (t : ℝ) * C_mul * ((m : ℝ) - n) * (l : ℝ) ^ 2 +
            2 * C_qr * ((m : ℝ) - n) * (l : ℝ) ^ 2 +
            (p : ℝ) * (4 * (t : ℝ) * C_mul * m * n * l +
              2 * (t : ℝ) * C_mul * ((m : ℝ) + n) * (l : ℝ) ^ 2 +
              2 * C_qr * ((m : ℝ) + n) * (l : ℝ) ^ 2) := by
    positivity
  linarith

end CostModels

/-! ### 3. Concrete intended-domain witness on `Matrix (Fin 2) (Fin 2) ℝ` -/

section Witness

/-- Concrete intended-domain postprocessing witness on the rank-2 diagonal matrix
`A = diag(3, 1)` (`U = 1`, `B = A`, `V = 1`, `t = 1`): `A` has full rank `2`, while
`randUBVPostprocessed U B V 1` has rank at most `1` and attains exact squared Frobenius error
`‖A - randUBVPostprocessed U B V 1‖_F^2 = 1`. -/
theorem exists_randUBVPostprocessed_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := A
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    A.rank = 2 ∧
      (randUBVPostprocessed U B V 1).rank ≤ 1 ∧
      ‖A - randUBVPostprocessed U B V 1‖ ^ 2 = 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := A
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hArank : A.rank = 2 := by
    have hAdet : A.det ≠ 0 := by simp [A, Matrix.det_fin_two]
    have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A (IsUnit.mk0 _ hAdet)
    have hle1 : 2 ≤ A.rank := by
      calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := isOrthonormalCols_one.rank_eq.symm
        _ = (A⁻¹ * A).rank := by rw [hinv]
        _ ≤ A.rank := rank_mul_le_right A⁻¹ A
    have hle2 : A.rank ≤ 2 := by simpa using A.rank_le_card_width
    omega
  let M : Matrix (Fin 2) (Fin 2) ℝ := randUBVPostprocessed U B V 1
  have hMrank : M.rank ≤ 1 := rank_randUBVPostprocessed_le U B V 1
  refine ⟨hArank, hMrank, le_antisymm ?_ ?_⟩
  · let C₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3], ![0]]
    let C₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := C₁ * C₂
    have hCrank : C.rank ≤ 1 := by
      calc C.rank ≤ C₂.rank := rank_mul_le_right C₁ C₂
        _ ≤ Fintype.card (Fin 1) := C₂.rank_le_card_height
        _ = 1 := Fintype.card_fin 1
    have hU : U.IsOrthonormalCols := isOrthonormalCols_one
    have hV : V.IsOrthonormalCols := isOrthonormalCols_one
    have hproj : Uᵀ * A = B * Vᵀ := by simp [U, B, V]
    have hopt := frobenius_norm_sub_randUBVPostprocessed_le_of_rank_le hU hV hproj hCrank
    have hle_sq : ‖A - M‖ ^ 2 ≤ ‖A - U * C * Vᵀ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hopt 2
    have hUCV : U * C * Vᵀ = C := by simp [U, V]
    have hAC : ‖A - C‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq_fin, Fin.sum_univ_two]
      simp [A, C, C₁, C₂]
    rwa [hUCV, hAC] at hle_sq
  · have hMdet : M.det = 0 := by
      by_contra hdet
      have hinv : M⁻¹ * M = 1 := nonsing_inv_mul M (IsUnit.mk0 _ hdet)
      have h2 : 2 ≤ 1 := by
        calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := isOrthonormalCols_one.rank_eq.symm
          _ = (M⁻¹ * M).rank := by rw [hinv]
          _ ≤ M.rank := rank_mul_le_right M⁻¹ M
          _ ≤ 1 := hMrank
      omega
    rw [Matrix.det_fin_two] at hMdet
    rw [frobenius_norm_sq_eq_sum_sq_fin, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_sub, neg_sq]
    rcases le_or_gt (M 1 1) 0 with hy | hy
    · nlinarith [sq_nonneg (3 - M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
    · nlinarith [sq_nonneg (M 0 0 + M 1 1 - 3), sq_nonneg (M 0 1 - M 1 0)]

end Witness

end Papers.arxiv_2101_01247
