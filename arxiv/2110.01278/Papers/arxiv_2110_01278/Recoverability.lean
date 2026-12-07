module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Roald, Carla Schenker, Vince D.
   Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar, "An AO-ADMM approach to
   constraining PARAFAC2 on all modes", arXiv:2110.01278 (v3), https://arxiv.org/abs/2110.01278,
   DOI: https://doi.org/10.1137/21M1450033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01278.AdmmSubproblems
public import Papers.arxiv_2110_01278.ConstraintGeometry

/-!
# Recoverability, ALS Reformulation, Flexible Coupling, and Evaluation Metrics

Component sign indeterminacy, noisy normal-equation slice estimation and column-wise signal-to-noise
ratio (`cwSNR`) error bounds, alternating least squares (ALS) orthogonal Procrustes and CP
projection identities, flexible-coupling penalty properties, structural PARAFAC2 invariances, and
relative SSE, factor match score, and triple-cosine bounds.

## Main declarations

* `Papers.arxiv_2110_01278.parafac2Slice_sign_indeterminacy`,
  `Papers.arxiv_2110_01278.crossProd_mul_diagonal_sign_eq_iff`,
  `Papers.arxiv_2110_01278.normalEqEstimator_noisy_slice`,
  `Papers.arxiv_2110_01278.normalEqEstimator_exact_slice`,
  `Papers.arxiv_2110_01278.normalEqEstimator_unique_minimizer`,
  `Papers.arxiv_2110_01278.normalEqEstimator_col_error_le_inv_cwSNR` — sign indeterminacy,
  least-squares normal-equation recoverability, and `cwSNR` column-recovery error bound.
* `Papers.arxiv_2110_01278.alsProcrustes_isMinOn_stiefelSet`,
  `Papers.arxiv_2110_01278.alsSliceLoss_eq_cpSlice_add_orthResidual`,
  `Papers.arxiv_2110_01278.flexCouplingObj_eq_parafac2DataLoss_of_kiersParamMap`,
  `Papers.arxiv_2110_01278.flexCouplingObj_coupling_gap_le` — unregularized PARAFAC2 ALS
  Procrustes / CP reduction and flexible-coupling penalty bounds.
* `Papers.arxiv_2110_01278.cyclicShift_mem_parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.orthonormalSubspace_mem_parafac2ConstraintSet`,
  `Papers.arxiv_2110_01278.relSSE_eq_parafac2DataLoss_div`,
  `Papers.arxiv_2110_01278.relSSE_nonneg`,
  `Papers.arxiv_2110_01278.relSSE_eq_zero_iff`,
  `Papers.arxiv_2110_01278.modeFMS_bounds`,
  `Papers.arxiv_2110_01278.parafac2FMS_bounds`,
  `Papers.arxiv_2110_01278.tripleCosine_bounds` — cyclic-shift and subspace invariances and
  bounds on `relSSE`, `modeFMS`, `parafac2FMS`, and `tripleCosine`.

## Source correspondence

`arXiv:2110.01278v3` (`main.tex`):
* `` (lines 116–129): `parafac2Slice_sign_indeterminacy` through
  `normalEqEstimator_col_error_le_inv_cwSNR`.
* ``, ``, `` (lines 131–156):
  `alsProcrustes_isMinOn_stiefelSet`, `alsSliceLoss_eq_cpSlice_add_orthResidual`.
* Subsection 3.4 (lines 158–168): `flexCouplingObj_eq_parafac2DataLoss_of_kiersParamMap`,
  `flexCouplingObj_coupling_gap_le`.
* ``, ``, ``, Setup 2 & Setup 4
  (lines 487–509, 574–579, 650–656): `cyclicShift_mem_parafac2ConstraintSet` through
  `tripleCosine_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01278

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius

private theorem frobenius_norm_sq_eq_trace_transpose_mul_self {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem frobenius_norm_transpose_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_transpose,
    Matrix.trace_mul_comm, ← frobenius_norm_sq_eq_trace_transpose_mul_self]

/-! ### 1. Sign Indeterminacy, Noisy Normal Equations, and `cwSNR` Error Bound -/

/-- Simultaneously multiplying diagonal slice weights `d_k` and columns of `B_k` by signs
`s r ∈ {1, -1}` leaves the PARAFAC2 slice `parafac2Slice A d_k B_k` unchanged. -/
theorem parafac2Slice_sign_indeterminacy {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) {s : Fin R → ℝ}
    (hs : ∀ r : Fin R, s r = 1 ∨ s r = -1) :
    parafac2Slice A (fun r ↦ s r * d_k r) (B_k * diagonal s) = parafac2Slice A d_k B_k := by
  ext i j
  simp only [parafac2Slice_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases hs r with h | h <;> rw [h] <;> ring

/-- Right-multiplying `B_k` by a sign matrix `diagonal s` (`s r ∈ {1, -1}`) preserves the cross
product `B_kᵀ * B_k` if and only if every pair of non-orthogonal columns receives the same sign. -/
theorem crossProd_mul_diagonal_sign_eq_iff {J_k R : ℕ} (B_k : Matrix (Fin J_k) (Fin R) ℝ)
    {s : Fin R → ℝ} (hs : ∀ r : Fin R, s r = 1 ∨ s r = -1) :
    (B_k * diagonal s)ᵀ * (B_k * diagonal s) = B_kᵀ * B_k ↔
      ∀ r₁ r₂ : Fin R, (B_kᵀ * B_k) r₁ r₂ ≠ 0 → s r₁ = s r₂ := by
  have hEntry : ∀ r₁ r₂ : Fin R, ((B_k * diagonal s)ᵀ * (B_k * diagonal s)) r₁ r₂ =
      (s r₁ * s r₂) * (B_kᵀ * B_k) r₁ r₂ := fun r₁ r₂ ↦ by
    have hAssoc : (B_k * diagonal s)ᵀ * (B_k * diagonal s) =
        diagonal s * (B_kᵀ * B_k) * diagonal s := by
      simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hAssoc]; simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring
  refine ⟨fun hEq r₁ r₂ hNe ↦ ?_, fun hSame ↦ ?_⟩
  · have hVal : (s r₁ * s r₂) * (B_kᵀ * B_k) r₁ r₂ = 1 * (B_kᵀ * B_k) r₁ r₂ := by
      rw [← hEntry r₁ r₂, hEq, one_mul]
    have hProd : s r₁ * s r₂ = 1 := mul_right_cancel₀ hNe hVal
    rcases hs r₁ with h1 | h1 <;> rcases hs r₂ with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hProd; norm_num at hProd
    · rw [h1, h2] at hProd; norm_num at hProd
    · rw [h1, h2]
  · ext r₁ r₂; rw [hEntry r₁ r₂]
    by_cases hZero : (B_kᵀ * B_k) r₁ r₂ = 0
    · simp [hZero]
    · have hSq : s r₂ * s r₂ = 1 := by rcases hs r₂ with h2 | h2 <;> rw [h2] <;> ring
      rw [hSame r₁ r₂ hZero, hSq, one_mul]

private theorem inv_diagonal_mul_self_of_ne_zero {R : ℕ} {d_k : Fin R → ℝ}
    (hd : ∀ r : Fin R, d_k r ≠ 0) : (diagonal d_k)⁻¹ * diagonal d_k = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun r _ ↦ hd r

/-- Under full column rank of `A` (`IsUnit (Aᵀ * A)`) and nonzero slice weights `d_k r ≠ 0`, the
transposed normal-equation estimator on a noisy PARAFAC2 slice decomposes into the exact factor
`B_kᵀ` plus the noise term `(diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * E_k`. -/
theorem normalEqEstimator_noisy_slice {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) (E_k : Matrix (Fin I) (Fin J_k) ℝ)
    (hA : IsUnit (Aᵀ * A)) (hd : ∀ r : Fin R, d_k r ≠ 0) :
    (normalEqEstimator A d_k (parafac2Slice A d_k B_k + E_k))ᵀ =
      B_kᵀ + (diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * E_k := by
  have hInvAtA : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 :=
    Matrix.nonsing_inv_mul (Aᵀ * A) ((Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hA)
  have hInvD : (diagonal d_k)⁻¹ * diagonal d_k = 1 := inv_diagonal_mul_self_of_ne_zero hd
  rw [normalEqEstimator_def, Matrix.transpose_transpose, parafac2Slice_def, Matrix.mul_add]
  congr 1
  calc
    (diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * (A * diagonal d_k * B_kᵀ)
        = (diagonal d_k)⁻¹ * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * diagonal d_k * B_kᵀ := by
          simp [Matrix.mul_assoc]
    _ = B_kᵀ := by rw [hInvAtA, Matrix.mul_one, hInvD, Matrix.one_mul]

/-- In the noiseless case `E_k = 0`, `normalEqEstimator` recovers `B_k` exactly whenever
`IsUnit (Aᵀ * A)` and `∀ r, d_k r ≠ 0`. -/
theorem normalEqEstimator_exact_slice {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) (B_k : Matrix (Fin J_k) (Fin R) ℝ) (hA : IsUnit (Aᵀ * A))
    (hd : ∀ r : Fin R, d_k r ≠ 0) :
    normalEqEstimator A d_k (parafac2Slice A d_k B_k) = B_k := by
  have h := normalEqEstimator_noisy_slice A d_k B_k 0 hA hd
  simp only [add_zero, Matrix.mul_zero] at h
  simpa using congrArg Matrix.transpose h

/-- When `IsUnit (Aᵀ * A)` and `∀ r, d_k r ≠ 0`, `normalEqEstimator A d_k X_tilde` is the unique
global minimizer of `B ↦ ‖X_tilde - parafac2Slice A d_k B‖ ^ 2`. -/
theorem normalEqEstimator_unique_minimizer {I J_k R : ℕ} (A : Matrix (Fin I) (Fin R) ℝ)
    (d_k : Fin R → ℝ) (X_tilde : Matrix (Fin I) (Fin J_k) ℝ) (hA : IsUnit (Aᵀ * A))
    (hd : ∀ r : Fin R, d_k r ≠ 0) :
    let B_hat := normalEqEstimator A d_k X_tilde
    (∀ B : Matrix (Fin J_k) (Fin R) ℝ,
      ‖X_tilde - parafac2Slice A d_k B‖ ^ 2 =
        ‖X_tilde - parafac2Slice A d_k B_hat‖ ^ 2 + ‖A * diagonal d_k * (B_hat - B)ᵀ‖ ^ 2) ∧
    (∀ B : Matrix (Fin J_k) (Fin R) ℝ,
      ‖X_tilde - parafac2Slice A d_k B‖ ^ 2 ≤
        ‖X_tilde - parafac2Slice A d_k B_hat‖ ^ 2 ↔ B = B_hat) := by
  intro B_hat
  have hAtA_det : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp hA
  have hMulInvAtA : (Aᵀ * A) * (Aᵀ * A)⁻¹ = 1 := Matrix.mul_nonsing_inv (Aᵀ * A) hAtA_det
  have hInvAtA : (Aᵀ * A)⁻¹ * (Aᵀ * A) = 1 := Matrix.nonsing_inv_mul (Aᵀ * A) hAtA_det
  have hInvD : (diagonal d_k)⁻¹ * diagonal d_k = 1 := inv_diagonal_mul_self_of_ne_zero hd
  have hMulInvD : diagonal d_k * (diagonal d_k)⁻¹ = 1 := mul_eq_one_comm.mp hInvD
  let G : Matrix (Fin I) (Fin R) ℝ := A * diagonal d_k
  have hNormal : Gᵀ * (X_tilde - G * B_hatᵀ) = 0 := by
    have hGtG : Gᵀ * G * B_hatᵀ = Gᵀ * X_tilde := by
      dsimp [G, B_hat]
      rw [normalEqEstimator_def, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.diagonal_transpose]
      calc
        diagonal d_k * Aᵀ * (A * diagonal d_k) * ((diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * X_tilde)
            = diagonal d_k * (Aᵀ * A) * (diagonal d_k * (diagonal d_k)⁻¹) *
                (Aᵀ * A)⁻¹ * Aᵀ * X_tilde := by simp [Matrix.mul_assoc]
        _ = diagonal d_k * ((Aᵀ * A) * (Aᵀ * A)⁻¹) * Aᵀ * X_tilde := by
              rw [hMulInvD, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = diagonal d_k * Aᵀ * X_tilde := by rw [hMulInvAtA, Matrix.mul_one]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hGtG, sub_self]
  have hPythag : ∀ B : Matrix (Fin J_k) (Fin R) ℝ,
      ‖X_tilde - parafac2Slice A d_k B‖ ^ 2 =
        ‖X_tilde - parafac2Slice A d_k B_hat‖ ^ 2 + ‖G * (B_hat - B)ᵀ‖ ^ 2 := fun B ↦ by
    let R₁ : Matrix (Fin I) (Fin J_k) ℝ := X_tilde - G * B_hatᵀ
    let R₂ : Matrix (Fin I) (Fin J_k) ℝ := G * (B_hat - B)ᵀ
    have hSplit : X_tilde - parafac2Slice A d_k B = R₁ + R₂ := by
      dsimp [R₁, R₂, G]; rw [parafac2Slice_def, Matrix.transpose_sub, Matrix.mul_sub]; abel
    have hOrth₂₁ : R₂ᵀ * R₁ = 0 := by
      dsimp [R₂, R₁]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hNormal,
        Matrix.mul_zero]
    have hOrth₁₂ : R₁ᵀ * R₂ = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hOrth₂₁
    rw [hSplit, parafac2Slice_def]
    change ‖R₁ + R₂‖ ^ 2 = ‖R₁‖ ^ 2 + ‖R₂‖ ^ 2
    repeat rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hOrth₁₂, hOrth₂₁]
  refine ⟨hPythag, fun B ↦ ⟨fun hLe ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩⟩
  have hZeroNorm : ‖G * (B_hat - B)ᵀ‖ = 0 :=
    le_antisymm (by nlinarith [hPythag B, norm_nonneg (G * (B_hat - B)ᵀ)]) (norm_nonneg _)
  have hLeftInv : (diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * G = 1 := by
    dsimp [G]
    calc
      (diagonal d_k)⁻¹ * (Aᵀ * A)⁻¹ * Aᵀ * (A * diagonal d_k)
          = (diagonal d_k)⁻¹ * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * diagonal d_k := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hInvAtA, Matrix.mul_one, hInvD]
  have hSubT : (B_hat - B)ᵀ = 0 := by
    rw [← Matrix.one_mul (B_hat - B)ᵀ, ← hLeftInv, Matrix.mul_assoc, norm_eq_zero.mp hZeroNorm,
      Matrix.mul_zero]
  exact (sub_eq_zero.mp (by simpa using congrArg Matrix.transpose hSubT)).symm

/-- For orthonormal-column `A ∈ stiefelSet I R`, nonzero weights `d_k`, and nonzero noise `E_k`,
`cwSNR d_k E_k r` is strictly positive and the squared Euclidean estimation error of column `r` of
`normalEqEstimator A d_k (parafac2Slice A d_k B_k + E_k)` is bounded above by
`(cwSNR d_k E_k r)⁻¹`. -/
theorem normalEqEstimator_col_error_le_inv_cwSNR {I J_k R : ℕ}
    {A : Matrix (Fin I) (Fin R) ℝ} (hA : A ∈ stiefelSet I R)
    (d_k : Fin R → ℝ) (hd : ∀ s : Fin R, d_k s ≠ 0)
    (B_k : Matrix (Fin J_k) (Fin R) ℝ) {E_k : Matrix (Fin I) (Fin J_k) ℝ} (hE : E_k ≠ 0)
    (r : Fin R) :
    let B_hat := normalEqEstimator A d_k (parafac2Slice A d_k B_k + E_k)
    0 < cwSNR d_k E_k r ∧
      ∑ j : Fin J_k, (B_hat j r - B_k j r) ^ 2 ≤ (cwSNR d_k E_k r)⁻¹ := by
  intro B_hat
  have hAtA : Aᵀ * A = 1 := mem_stiefelSet_iff.mp hA
  have hUnitA : IsUnit (Aᵀ * A) := hAtA ▸ isUnit_one
  have hE_pos : 0 < ‖E_k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hE)
  have hdr_pos : 0 < (d_k r) ^ 2 := sq_pos_of_ne_zero (hd r)
  have hsnr_pos : 0 < cwSNR d_k E_k r := by rw [cwSNR_def]; exact div_pos hdr_pos hE_pos
  have hNoisy := normalEqEstimator_noisy_slice A d_k B_k E_k hUnitA hd
  rw [hAtA, inv_one, Matrix.mul_one] at hNoisy
  have hInvDiag : (diagonal d_k)⁻¹ = diagonal (fun s ↦ (d_k s)⁻¹) := by
    have hMul : diagonal d_k * diagonal (fun s ↦ (d_k s)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext s₁ s₂
      by_cases hs : s₁ = s₂
      · subst hs; simp [mul_inv_cancel₀ (hd s₁)]
      · simp [Matrix.diagonal_apply_ne _ hs, Matrix.one_apply_ne hs]
    rw [← Matrix.mul_one (diagonal d_k)⁻¹, ← hMul, ← Matrix.mul_assoc,
      inv_diagonal_mul_self_of_ne_zero hd, Matrix.one_mul]
  let Q : Matrix (Fin R) (Fin J_k) ℝ := Aᵀ * E_k
  have hEntry : ∀ j : Fin J_k, B_hat j r - B_k j r = (d_k r)⁻¹ * Q r j := fun j ↦ by
    have hT := congrFun (congrFun hNoisy r) j
    rw [hInvDiag] at hT
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_assoc,
      Matrix.diagonal_mul] at hT
    change B_hat j r - B_k j r = (d_k r)⁻¹ * (Aᵀ * E_k) r j
    linarith
  have hColSq : ∑ j : Fin J_k, (B_hat j r - B_k j r) ^ 2 ≤ ((d_k r) ^ 2)⁻¹ * ‖Q‖ ^ 2 := by
    have hEq : ∑ j : Fin J_k, (B_hat j r - B_k j r) ^ 2 =
        ((d_k r) ^ 2)⁻¹ * ∑ j : Fin J_k, (Q r j) ^ 2 := by
      simp_rw [hEntry, mul_pow, ← inv_pow, ← Finset.mul_sum]
    rw [hEq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    have hNormQ : ‖Q‖ ^ 2 = ∑ s : Fin R, ∑ j : Fin J_k, (Q s j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [sq]
    rw [hNormQ]
    exact Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r)
  have hProjLe : ‖Q‖ ^ 2 ≤ ‖E_k‖ ^ 2 := by
    have hAQ : ‖A * Q‖ = ‖Q‖ := frobenius_norm_mul_of_mem_stiefelSet hA Q
    have hOrth : ⟪E_k - A * Q, A * Q⟫_ℝ = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.sub_mul,
        Matrix.transpose_mul, Matrix.mul_assoc Qᵀ Aᵀ (A * Q), ← Matrix.mul_assoc Aᵀ A Q,
        hAtA, Matrix.one_mul]
      change (E_kᵀ * (A * Q) - Qᵀ * Q).trace = 0
      rw [← Matrix.mul_assoc E_kᵀ A Q, show E_kᵀ * A = Qᵀ by simp [Q, Matrix.transpose_mul],
        sub_self, Matrix.trace_zero]
    have hPyth : ‖(E_k - A * Q) + A * Q‖ ^ 2 = ‖E_k - A * Q‖ ^ 2 + ‖Q‖ ^ 2 := by
      rw [norm_add_sq_real, hOrth, hAQ]; ring
    rw [sub_add_cancel] at hPyth
    linarith [sq_nonneg ‖E_k - A * Q‖]
  refine ⟨hsnr_pos, hColSq.trans ?_⟩
  rw [cwSNR_def, inv_div, div_eq_mul_inv, mul_comm (‖E_k‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left hProjLe (inv_nonneg.mpr (sq_nonneg _))

/-! ### 2. Unregularized PARAFAC2 ALS Reduction and Flexible Coupling -/

/-- Given any compact SVD `D` of `X_kᵀ * A * diagonal d_k * Δ_Bᵀ`, `procrustesStep D` lies in
`stiefelSet J_k R` and globally minimizes `P_k ↦ ‖X_k - A * diagonal d_k * Δ_Bᵀ * P_kᵀ‖ ^ 2` over
`stiefelSet J_k R`. -/
theorem alsProcrustes_isMinOn_stiefelSet {I J_k R : ℕ}
    (X_k : Matrix (Fin I) (Fin J_k) ℝ) (A : Matrix (Fin I) (Fin R) ℝ) (d_k : Fin R → ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) {D : CompactSVD J_k R R}
    (hD : D.IsCompactSVD (X_kᵀ * A * diagonal d_k * Δ_Bᵀ)) :
    procrustesStep D ∈ stiefelSet J_k R ∧
      IsMinOn (fun P_k ↦ ‖X_k - A * diagonal d_k * Δ_Bᵀ * P_kᵀ‖ ^ 2)
        (stiefelSet J_k R) (procrustesStep D) := by
  let W : Matrix (Fin J_k) (Fin R) ℝ := X_kᵀ * A * diagonal d_k * Δ_Bᵀ
  let B₀ : Matrix (Fin I) (Fin R) ℝ := A * diagonal d_k * Δ_Bᵀ
  let I_R : Matrix (Fin R) (Fin R) ℝ := 1
  have hW : W * I_Rᵀ = W := by simp [I_R]
  have hD₁ : D.IsCompactSVD (W * I_Rᵀ) := hW.symm ▸ hD
  have hPs : procrustesStep D ∈ stiefelSet J_k R := procrustesStep_mem_stiefelSet hD
  refine ⟨hPs, isMinOn_iff.mpr fun P_k hPk ↦ ?_⟩
  have hStep := isMinOn_iff.mp (procrustesStep_isMinOn_stiefelSet W I_R hD₁) P_k hPk
  have hExpand : ∀ Q : Matrix (Fin J_k) (Fin R) ℝ, Q ∈ stiefelSet J_k R →
      ‖X_k - B₀ * Qᵀ‖ ^ 2 - ‖W - Q * I_R‖ ^ 2 =
        ‖X_k‖ ^ 2 + ‖B₀‖ ^ 2 - ‖W‖ ^ 2 - ‖I_R‖ ^ 2 := fun Q hQ ↦ by
    have hMB₀ : ‖B₀ * Qᵀ‖ ^ 2 = ‖B₀‖ ^ 2 := by
      rw [← frobenius_norm_transpose_sq (B₀ * Qᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, frobenius_norm_mul_of_mem_stiefelSet hQ,
        frobenius_norm_transpose_sq]
    have hMQ : ‖Q * I_R‖ ^ 2 = ‖I_R‖ ^ 2 := by
      rw [frobenius_norm_mul_of_mem_stiefelSet hQ]
    have hInn : ⟪X_k, B₀ * Qᵀ⟫_ℝ = ⟪W, Q * I_R⟫_ℝ := by
      have hWB₀ : X_kᵀ * B₀ = W := by simp [W, B₀, Matrix.mul_assoc]
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        show Q * I_R = Q by simp [I_R], ← Matrix.mul_assoc X_kᵀ B₀ Qᵀ, hWB₀,
        ← Matrix.trace_transpose (Wᵀ * Q), Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [norm_sub_sq_real, norm_sub_sq_real, hMB₀, hMQ, hInn]
    ring
  linarith [hExpand (procrustesStep D) hPs, hExpand P_k hPk]

/-- Orthogonal projection identity for the CP step of PARAFAC2 alternating least squares: for
`P_k ∈ stiefelSet J_k R` and `T_k = X_k * P_k`, the slice residual splits orthogonally into the
`(A, Δ_B, C)`-independent projection error `‖X_k - T_k * P_kᵀ‖ ^ 2` plus the CP slice error
`‖T_k - cpSlice A Δ_B C k‖ ^ 2`. -/
theorem alsSliceLoss_eq_cpSlice_add_orthResidual {I K J_k R : ℕ}
    (X_k : Matrix (Fin I) (Fin J_k) ℝ) {P_k : Matrix (Fin J_k) (Fin R) ℝ}
    (hPk : P_k ∈ stiefelSet J_k R) (A : Matrix (Fin I) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) (C : Matrix (Fin K) (Fin R) ℝ) (k : Fin K) :
    let T_k := X_k * P_k
    ‖X_k - A * diagonal (fun r ↦ C k r) * Δ_Bᵀ * P_kᵀ‖ ^ 2 =
      ‖X_k - T_k * P_kᵀ‖ ^ 2 + ‖T_k - cpSlice A Δ_B C k‖ ^ 2 := by
  intro T_k
  let M_k : Matrix (Fin I) (Fin R) ℝ := cpSlice A Δ_B C k
  have hP_orth : P_kᵀ * P_k = 1 := mem_stiefelSet_iff.mp hPk
  have hSplit : X_k - A * diagonal (fun r ↦ C k r) * Δ_Bᵀ * P_kᵀ =
      (X_k - T_k * P_kᵀ) + (T_k - M_k) * P_kᵀ := by
    rw [show A * diagonal (fun r ↦ C k r) * Δ_Bᵀ = M_k from (cpSlice_def A Δ_B C k).symm,
      Matrix.sub_mul]
    abel
  have hZero : P_kᵀ * (X_k - T_k * P_kᵀ)ᵀ = 0 := by
    have hR : (X_k - T_k * P_kᵀ) * P_k = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hP_orth, Matrix.mul_one]
      exact sub_self T_k
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hR
  have hOrth : ⟪X_k - T_k * P_kᵀ, (T_k - M_k) * P_kᵀ⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_assoc (X_k - T_k * P_kᵀ)ᵀ (T_k - M_k) P_kᵀ,
      Matrix.trace_mul_comm ((X_k - T_k * P_kᵀ)ᵀ * (T_k - M_k)) P_kᵀ,
      ← Matrix.mul_assoc P_kᵀ (X_k - T_k * P_kᵀ)ᵀ (T_k - M_k),
      hZero, Matrix.zero_mul, Matrix.trace_zero]
  have hNormR : ‖(T_k - M_k) * P_kᵀ‖ ^ 2 = ‖T_k - M_k‖ ^ 2 := by
    rw [← frobenius_norm_transpose_sq ((T_k - M_k) * P_kᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, frobenius_norm_mul_of_mem_stiefelSet hPk,
      frobenius_norm_transpose_sq]
  rw [hSplit, norm_add_sq_real, hOrth, hNormR]; ring

/-- When `B = kiersParamMap (P, Δ_B)`, `flexCouplingObj` coincides with `parafac2DataLoss`. -/
theorem flexCouplingObj_eq_parafac2DataLoss_of_kiersParamMap {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) (μ_t : ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    flexCouplingObj X μ_t A d (kiersParamMap (P, Δ_B)) P Δ_B =
      parafac2DataLoss X A (kiersParamMap (P, Δ_B)) d := by
  rw [flexCouplingObj_def, parafac2DataLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kiersParamMap_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    norm_sub_rev]

/-- For positive coupling weight `0 < μ_t`, the total squared PARAFAC2 coupling gap
`∑ k, ‖B k - P k * Δ_B‖ ^ 2` is bounded above by `flexCouplingObj X μ_t A d B P Δ_B / μ_t`. -/
theorem flexCouplingObj_coupling_gap_le {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ) {μ_t : ℝ} (hμ : 0 < μ_t)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B P : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ)
    (Δ_B : Matrix (Fin R) (Fin R) ℝ) :
    ∑ k : Fin K, ‖B k - P k * Δ_B‖ ^ 2 ≤ flexCouplingObj X μ_t A d B P Δ_B / μ_t := by
  rw [le_div_iff₀ hμ, mul_comm, flexCouplingObj_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ by linarith [sq_nonneg ‖X k - parafac2Slice A (d k) (B k)‖]

/-! ### 3. Cyclic-Shift and Subspace Invariances and Evaluation Metric Bounds -/

/-- Cyclically shifting the row index of a template matrix `B_tilde` by `k` mod `J` produces a
slice family in `parafac2ConstraintSet (fun _ ↦ J) R` that preserves entrywise nonnegativity. -/
theorem cyclicShift_mem_parafac2ConstraintSet {K J R : ℕ} (B_tilde : Matrix (Fin J) (Fin R) ℝ) :
    let B : (k : Fin K) → Matrix (Fin J) (Fin R) ℝ := fun k ↦
      Matrix.of fun j r ↦
        B_tilde ⟨(j.1 + k.1) % J, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ r
    (∀ k : Fin K, (B k)ᵀ * B k = B_tildeᵀ * B_tilde) ∧
      B ∈ parafac2ConstraintSet (fun _ ↦ J) R ∧
      ((∀ j r, 0 ≤ B_tilde j r) → ∀ k j r, 0 ≤ B k j r) := by
  intro B
  have hGram : ∀ k : Fin K, (B k)ᵀ * B k = B_tildeᵀ * B_tilde := fun k ↦ by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · ext r₁ r₂; simp [Matrix.mul_apply]
    · have _ : NeZero J := ⟨hJ.ne'⟩
      let shiftEquiv : Fin J ≃ Fin J := Equiv.addRight ⟨k.1 % J, Nat.mod_lt k.1 hJ⟩
      have hShiftVal : ∀ j : Fin J, (shiftEquiv j : Fin J) =
          ⟨(j.1 + k.1) % J, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := fun j ↦
        Fin.ext (Nat.add_mod_mod j.1 k.1 J)
      ext r₁ r₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, ← hShiftVal]
      exact Equiv.sum_comp shiftEquiv fun j ↦ B_tilde j r₁ * B_tilde j r₂
  refine ⟨hGram, mem_parafac2ConstraintSet_iff.mpr fun k₁ k₂ ↦ ?_, fun hNN k j r ↦ hNN _ r⟩
  rw [hGram k₁, hGram k₂]

/-- Left-multiplying every slice of `B_tilde ∈ parafac2ConstraintSet (fun _ ↦ D) R` by a fixed
column-orthonormal basis matrix `M ∈ stiefelSet J D` preserves membership in the PARAFAC2
constraint set. -/
theorem orthonormalSubspace_mem_parafac2ConstraintSet {K J D R : ℕ}
    {M : Matrix (Fin J) (Fin D) ℝ} (hM : M ∈ stiefelSet J D)
    {B_tilde : (k : Fin K) → Matrix (Fin D) (Fin R) ℝ}
    (hB : B_tilde ∈ parafac2ConstraintSet (fun _ ↦ D) R) :
    (fun k ↦ M * B_tilde k) ∈ parafac2ConstraintSet (fun _ ↦ J) R := by
  rw [mem_parafac2ConstraintSet_iff]
  have hId : ∀ k : Fin K, (M * B_tilde k)ᵀ * (M * B_tilde k) = (B_tilde k)ᵀ * B_tilde k :=
    fun k ↦ by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ,
        mem_stiefelSet_iff.mp hM, Matrix.one_mul]
  intro k₁ k₂; rw [hId k₁, hId k₂, mem_parafac2ConstraintSet_iff.mp hB k₁ k₂]

/-- The relative sum of squared errors `relSSE X A d B` equals `parafac2DataLoss X A B d` divided
by `∑ k, ‖X k‖ ^ 2`. -/
theorem relSSE_eq_parafac2DataLoss_div {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    relSSE X A d B = parafac2DataLoss X A B d / ∑ k : Fin K, ‖X k‖ ^ 2 := by
  rw [relSSE_def, parafac2DataLoss_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]

/-- Nonnegativity of `relSSE`. -/
theorem relSSE_nonneg {I K R : ℕ} {J : Fin K → ℕ}
    (X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    0 ≤ relSSE X A d B := by
  rw [relSSE_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For any nonzero data tensor `X ≠ 0`, `relSSE X A d B = 0` holds if and only if every slice
`X k` equals `parafac2Slice A (d k) (B k)`. -/
theorem relSSE_eq_zero_iff {I K R : ℕ} {J : Fin K → ℕ}
    {X : (k : Fin K) → Matrix (Fin I) (Fin (J k)) ℝ} (hX : X ≠ 0)
    (A : Matrix (Fin I) (Fin R) ℝ) (d : Fin K → Fin R → ℝ)
    (B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ) :
    relSSE X A d B = 0 ↔ ∀ k : Fin K, X k = parafac2Slice A (d k) (B k) := by
  have hDenPos : 0 < ∑ k : Fin K, ‖X k‖ ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, X k₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hX (funext hall)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
  rw [relSSE_def, div_eq_zero_iff, or_iff_left hDenPos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h k ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))),
    fun h k _ ↦ by simp [h k]⟩

private theorem abs_sum_mul_le_one {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∑ i : ι, u i ^ 2 = 1) (hv : ∑ i : ι, v i ^ 2 = 1) :
    |∑ i : ι, u i * v i| ≤ 1 := by
  have h2 : 2 * |∑ i : ι, u i * v i| ≤ ∑ i : ι, (u i ^ 2 + v i ^ 2) := by
    calc
      2 * |∑ i : ι, u i * v i| ≤ 2 * ∑ i : ι, |u i * v i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ i : ι, 2 * |u i| * |v i| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_assoc]
      _ ≤ ∑ i : ι, (u i ^ 2 + v i ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by simpa [sq_abs] using two_mul_le_add_sq |u i| |v i|
  rw [Finset.sum_add_distrib, hu, hv] at h2; linarith

private theorem mul_three_abs_le_one {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b * c| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have hab : |a| * |b| ≤ 1 := by nlinarith [abs_nonneg a, abs_nonneg b]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b), abs_nonneg c]

/-- For factor matrices `U` and `U_hat` with unit-norm columns, the single-mode factor match score
`modeFMS U U_hat` lies in `[0, 1]`. -/
theorem modeFMS_bounds {N R : ℕ} {U U_hat : Matrix (Fin N) (Fin R) ℝ}
    (hU : ∀ r : Fin R, ∑ i : Fin N, U i r ^ 2 = 1)
    (hU_hat : ∀ r : Fin R, ∑ i : Fin N, U_hat i r ^ 2 = 1) :
    0 ≤ modeFMS U U_hat ∧ modeFMS U U_hat ≤ 1 := by
  rw [modeFMS_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · have hSumLe : ∑ r : Fin R, |∑ i : Fin N, U i r * U_hat i r| ≤ (R : ℝ) := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
        abs_sum_mul_le_one (hU r) (hU_hat r)
    exact (mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr (Nat.cast_nonneg R))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR.ne'))

/-- For `0 < R` and unit-norm columns of `U`, `modeFMS U U = 1`. -/
theorem modeFMS_self {N R : ℕ} (hR : 0 < R) {U : Matrix (Fin N) (Fin R) ℝ}
    (hU : ∀ r : Fin R, ∑ i : Fin N, U i r ^ 2 = 1) : modeFMS U U = 1 := by
  rw [modeFMS_def]
  have hTerm : ∀ r : Fin R, |∑ i : Fin N, U i r * U i r| = 1 := fun r ↦ by
    have hSq : (∑ i : Fin N, U i r * U i r) = 1 := by simpa [sq] using hU r
    rw [hSq, abs_one]
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR.ne')

/-- For normalized columns across all three modes (with concatenated evolving columns normalized
across slices), `parafac2FMS A A_hat B B_hat C C_hat` lies in `[0, 1]`. -/
theorem parafac2FMS_bounds {I K R : ℕ} {J : Fin K → ℕ}
    {A A_hat : Matrix (Fin I) (Fin R) ℝ}
    {B B_hat : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ}
    {C C_hat : Matrix (Fin K) (Fin R) ℝ}
    (hA : ∀ r : Fin R, ∑ i : Fin I, A i r ^ 2 = 1)
    (hA_hat : ∀ r : Fin R, ∑ i : Fin I, A_hat i r ^ 2 = 1)
    (hB : ∀ r : Fin R, ∑ k : Fin K, ∑ j : Fin (J k), B k j r ^ 2 = 1)
    (hB_hat : ∀ r : Fin R, ∑ k : Fin K, ∑ j : Fin (J k), B_hat k j r ^ 2 = 1)
    (hC : ∀ r : Fin R, ∑ k : Fin K, C k r ^ 2 = 1)
    (hC_hat : ∀ r : Fin R, ∑ k : Fin K, C_hat k r ^ 2 = 1) :
    0 ≤ parafac2FMS A A_hat B B_hat C C_hat ∧ parafac2FMS A A_hat B B_hat C C_hat ≤ 1 := by
  rw [parafac2FMS_def]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · have hB_cs : ∀ r : Fin R, |∑ k : Fin K, ∑ j : Fin (J k), B k j r * B_hat k j r| ≤ 1 :=
      fun r ↦ by
        have hu : ∑ p : Σ k : Fin K, Fin (J k), (B p.1 p.2 r) ^ 2 = 1 := by
          simpa [Fintype.sum_sigma] using hB r
        have hv : ∑ p : Σ k : Fin K, Fin (J k), (B_hat p.1 p.2 r) ^ 2 = 1 := by
          simpa [Fintype.sum_sigma] using hB_hat r
        simpa [Fintype.sum_sigma] using abs_sum_mul_le_one hu hv
    have hSumLe : ∑ r : Fin R,
        |(∑ i : Fin I, A i r * A_hat i r) *
          (∑ k : Fin K, ∑ j : Fin (J k), B k j r * B_hat k j r) *
          (∑ k : Fin K, C k r * C_hat k r)| ≤ (R : ℝ) := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
        mul_three_abs_le_one (abs_sum_mul_le_one (hA r) (hA_hat r)) (hB_cs r)
          (abs_sum_mul_le_one (hC r) (hC_hat r))
    exact (mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr (Nat.cast_nonneg R))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR.ne'))

/-- For `0 < R` and normalized columns in all three modes, `parafac2FMS A A B B C C = 1`. -/
theorem parafac2FMS_self {I K R : ℕ} {J : Fin K → ℕ} (hR : 0 < R)
    {A : Matrix (Fin I) (Fin R) ℝ} {B : (k : Fin K) → Matrix (Fin (J k)) (Fin R) ℝ}
    {C : Matrix (Fin K) (Fin R) ℝ}
    (hA : ∀ r : Fin R, ∑ i : Fin I, A i r ^ 2 = 1)
    (hB : ∀ r : Fin R, ∑ k : Fin K, ∑ j : Fin (J k), B k j r ^ 2 = 1)
    (hC : ∀ r : Fin R, ∑ k : Fin K, C k r ^ 2 = 1) :
    parafac2FMS A A B B C C = 1 := by
  rw [parafac2FMS_def]
  have hTerm : ∀ r : Fin R,
      |(∑ i : Fin I, A i r * A i r) *
        (∑ k : Fin K, ∑ j : Fin (J k), B k j r * B k j r) *
        (∑ k : Fin K, C k r * C k r)| = 1 := fun r ↦ by
    have h1 : (∑ i : Fin I, A i r * A i r) = 1 := by simpa [sq] using hA r
    have h2 : (∑ k : Fin K, ∑ j : Fin (J k), B k j r * B k j r) = 1 := by simpa [sq] using hB r
    have h3 : (∑ k : Fin K, C k r * C k r) = 1 := by simpa [sq] using hC r
    rw [h1, h2, h3]; norm_num
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hR.ne')

/-- For unit-norm component columns, the pairwise triple-cosine degeneracy metric lies in
`[-1, 1]`. -/
theorem tripleCosine_bounds {I J K R : ℕ} {A : Matrix (Fin I) (Fin R) ℝ}
    {B₁ B₂ : Matrix (Fin J) (Fin R) ℝ} {C : Matrix (Fin K) (Fin R) ℝ} {r s : Fin R}
    (hAr : ∑ i : Fin I, A i r ^ 2 = 1) (hAs : ∑ i : Fin I, A i s ^ 2 = 1)
    (hB₁ : ∑ j : Fin J, B₁ j r ^ 2 = 1) (hB₂ : ∑ j : Fin J, B₂ j s ^ 2 = 1)
    (hCr : ∑ k : Fin K, C k r ^ 2 = 1) (hCs : ∑ k : Fin K, C k s ^ 2 = 1) :
    -1 ≤ tripleCosine A B₁ B₂ C r s ∧ tripleCosine A B₁ B₂ C r s ≤ 1 := by
  rw [← abs_le, tripleCosine_def]
  exact mul_three_abs_le_one (abs_sum_mul_le_one hAr hAs) (abs_sum_mul_le_one hB₁ hB₂)
    (abs_sum_mul_le_one hCr hCs)

end

end Papers.arxiv_2110_01278
