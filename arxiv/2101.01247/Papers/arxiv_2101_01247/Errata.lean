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
# Domain-Sharpness Counterexamples for `randUBV` Error Bounds (`arXiv:2101.01247v2`)

Explicit `2 × 2` real matrix counterexamples clarifying the domain hypotheses required by the
Frobenius accuracy bound in Section 4.1 of Eric Hallman, *A Block Bidiagonalization Method for
Fixed-Accuracy Low-Rank Matrix Approximation* (`arXiv:2101.01247v2`).

All three witnesses live on `Matrix (Fin 2) (Fin 2) ℝ` (`m = n = 2`) with nonzero `A`, block size
`b = 1`, step `k = 1`, globally orthonormal right basis `(blockCols V).IsOrthonormalCols`, and the
deflated Golub–Kahan relation holding at every iteration `j = 1, 2`. Together they show why the
displayed accuracy inequality requires a small local-orthogonality-loss regime
(`localOrthLoss U < 1 / 2`, or `localOrthLoss U ≤ 1 / 8` for linear-coefficient bounds) and why
replacing `‖B_k‖_F` and `‖U_{(k)} B_k‖_F` by `‖A‖_F` rather than `‖A‖_F + δ √d` omits quadratic
`O(δ^2 d)` deflation contributions when `δ √d` is non-negligible relative to `‖A‖_F`.

## Main declarations

- `exists_counterexample_thm_accuracy_identity_fin_two`: on `A = 1` with `δ = 0`, `d = 0`, `D = 0`,
  and zero residuals across both `U`-steps and the reorthogonalized `V`-step, non-unit left
  scaling with `Matrix.localOrthLoss U = 8 / 9` yields `1 / 9 < 1`, strictly violating the
  unguarded bound.
- `exists_counterexample_thm_accuracy_unit_cols_deflQR_fin_two`: on nonsingular
  `A = ![![1, 1], ![0, 3]]` with `δ = 0`, `d = 0`, `D = 0`, exact unit-column blocks
  `(U i).IsOrthonormalCols`, and `IsDeflQR` holding at both steps `i = 0, 1`, adjacent
  orthogonality loss `Matrix.localOrthLoss U = 4 / 5` yields `101 / 5 < 25`, strictly violating
  the unguarded bound.
- `exists_counterexample_thm_accuracy_deflation_fin_two`: on nonzero rank-1
  `A = ![![1, 0], ![0, 0]]` with globally orthonormal `U` and `V` (`Matrix.localOrthLoss U = 0`),
  tolerance `δ = 2`, and `d = 1`, a valid cumulative deflation residual `D`
  (`‖D‖_F = 2 ≤ δ √d`) yields `-4 < 4`, strictly violating the bound when `‖A‖_F + δ √d` is
  replaced by `‖A‖_F`.

## Source correspondence

- `main.tex`, Section 4.1:
  - Definition 4.1 and Lemma 4.2: `Matrix.localOrthLoss` distortion regime.
  - Eq. (4.5), Theorem 4.3, Eq. (4.6), Eq. (4.9), and Eq. (4.10): domain sharpness for local
    orthogonality loss and deflation norm growth formalized by the three `2 × 2` counterexamples
    above.

## Formalization notes

In `arXiv:2101.01247v2`, Section 4.1 (Theorem 4.3, Eq. (4.6)),
the proof steps in Eq. (4.9) and the subsequent norm-substitution step (`main.tex`, lines 425 and
439) bound `‖R_{k+1}‖_F ‖L_{k+1}‖_F`,
`‖B_k‖_F^2`, and `‖U_{(k)} B_k‖_F` using `‖A‖_F` in place of `(‖A‖_F + δ √d) / √(1 - 2 ε_{k+1})`.
Without restricting `ε_{k+1} = Matrix.localOrthLoss U < 1 / 2` and retaining `‖A‖_F + δ √d`
(including the `O(δ^2 d)` deflation term), the verbatim inequality fails on `2 × 2` instances
satisfying all stated hypotheses, as shown here and repaired in
`Papers/arxiv-2101.01247/Accuracy.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01247

open Matrix
open scoped Matrix Matrix.Norms.Frobenius NNReal

/-! ### Private `2 × 2` and `1 × 1` evaluation helpers -/

private def stdCol0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun row _ ↦ if row = 0 then 1 else 0

private def stdCol1 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun row _ ↦ if row = 1 then 1 else 0

private def stdBlockV : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ :=
  fun j ↦ if j = 0 then stdCol0 else stdCol1

private lemma isOrthonormalCols_blockCols_stdBlockV :
    (blockCols stdBlockV).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [stdBlockV, stdCol0, stdCol1, Matrix.mul_apply]

private lemma frobenius_norm_sq_eq_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ x : α, ∑ y : β, (M x y) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma frobenius_norm_sq_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖M‖ ^ 2 = (M 0 0) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one]

private lemma opNorm_fin_one_eq_abs (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ = |M 0 0| := by
  have hsmul : ∀ x : EuclideanSpace ℝ (Fin 1),
      M.toEuclideanLin.toContinuousLinearMap x = M 0 0 • x := fun x ↦ by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_) ?_
  · rw [hsmul x, norm_smul, Real.norm_eq_abs]
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hle := ContinuousLinearMap.le_opNorm M.toEuclideanLin.toContinuousLinearMap e
    rw [hsmul e, norm_smul, Real.norm_eq_abs, he, mul_one, mul_one] at hle
    exact hle

private lemma blockCol_zero (j : Fin 2) :
    blockCol (0 : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ) j = 0 := by
  ext row b; rfl

private lemma localOrthLoss_fin_two_eq (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ) :
    localOrthLoss U =
      max (max |((U 0)ᵀ * U 0) 0 0 - 1| |((U 1)ᵀ * U 1) 0 0 - 1|)
        |((U 0)ᵀ * U 1) 0 0| := by
  rw [localOrthLoss_def]
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have huniv1 : (Finset.univ : Finset (Fin (2 - 1))) = {0} := by decide
  rw [huniv2, huniv1, Finset.sup_insert, Finset.sup_singleton, Finset.sup_singleton,
    NNReal.coe_max, coe_nnNorm, coe_nnNorm, coe_nnNorm,
    opNorm_fin_one_eq_abs, opNorm_fin_one_eq_abs, opNorm_fin_one_eq_abs]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq]
  rfl

private lemma randUBVErrorEst_prefix_fin_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
    (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ) :
    randUBVErrorEst A (randUBVPrefixB R_blk L_blk) =
      ‖A‖ ^ 2 - ((R_blk 0 0 0) ^ 2 + (L_blk 0 0 0) ^ 2) := by
  rw [randUBVErrorEst_def, randUBVPrefixB_def, frobenius_norm_sq_blockUpperBidiag,
    Fin.sum_univ_one, Fin.sum_univ_one, frobenius_norm_sq_fin_one, frobenius_norm_sq_fin_one]
  rfl

private lemma approx_prefix_stdBlockV_eq (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
    (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
    (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ) :
    blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
        (blockCols stdBlockV)ᵀ =
      Matrix.of fun row col ↦
        if col = 0 then U 0 row 0 * R_blk 0 0 0 else U 0 row 0 * L_blk 0 0 0 := by
  ext row col
  rw [randUBVPrefixB_def, blockUpperBidiag_def]
  fin_cases row <;> fin_cases col <;>
    simp [stdBlockV, stdCol0, stdCol1, Matrix.mul_apply, Fintype.sum_sigma]

private lemma isRandUBVApproxState_stdBlockV_of_cols (A : Matrix (Fin 2) (Fin 2) ℝ)
    {δ : ℝ} {d : ℕ} (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
    (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
    (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)
    (D : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ)
    (hδ : 0 ≤ δ) (hD : ‖D‖ ≤ δ * Real.sqrt d)
    (hcol0 : A * stdCol0 = U 0 * R_blk 0 + blockCol D 0)
    (hcol1 : A * stdCol1 = U 0 * L_blk 0 + U 1 * R_blk 1 + blockCol D 1) :
    IsRandUBVApproxState A δ d U stdBlockV R_blk L_blk D := by
  rw [isRandUBVApproxState_def]
  refine ⟨hδ, isOrthonormalCols_blockCols_stdBlockV, hD, ?_⟩
  rw [randUBVFullB_def]
  ext row ⟨q, b⟩
  fin_cases b
  fin_cases q
  · have hc := congrFun (congrFun hcol0 row) 0
    simpa [stdBlockV, Matrix.mul_apply, Fintype.sum_sigma] using hc
  · have hc := congrFun (congrFun hcol1 row) 0
    simpa [stdBlockV, Matrix.mul_apply, Fintype.sum_sigma, add_assoc] using hc

/-! ### 1. Identity-matrix non-unit left block counterexample (`localOrthLoss U = 8 / 9`) -/

/-- Counterexample on the nonsingular `2 × 2` identity matrix `A = 1` with zero deflation
(`δ = 0`, `d = 0`, `D = 0`): when `U 0 = (1 / 3) • e₀`, `U 1 = (1 / 3) • e₁`, `V 0 = e₀`,
`V 1 = e₁`, `R_blk 0 = R_blk 1 = [3]`, and `L_blk 0 = 0`, both `U`-step recurrences and the
one-sided reorthogonalized `V`-step recurrence
`(1 - V 0 * (V 0)ᵀ) * (Aᵀ * U 0 - V 0 * (R_blk 0)ᵀ) = V 1 * (L_blk 0)ᵀ` hold with zero
residual, `localOrthLoss U = 8 / 9`, and the unguarded Frobenius bound evaluates to `1 / 9`
while the actual squared approximation error is `1`. -/
theorem exists_counterexample_thm_accuracy_identity_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (V : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ),
      IsUnit A ∧ A ≠ 0 ∧
      IsRandUBVApproxState A 0 0 U V R_blk L_blk 0 ∧
      A * V 0 = U 0 * R_blk 0 ∧
      A * V 1 = U 0 * L_blk 0 + U 1 * R_blk 1 ∧
      (1 - V 0 * (V 0)ᵀ) * (Aᵀ * U 0 - V 0 * (R_blk 0)ᵀ) = V 1 * (L_blk 0)ᵀ ∧
      localOrthLoss U = 8 / 9 ∧
      randUBVErrorEst A (randUBVPrefixB R_blk L_blk) +
          4 * localOrthLoss U * ‖A‖ ^ 2 +
          2 * (0 : ℝ) * Real.sqrt (0 : ℕ) * (1 + 2 * localOrthLoss U) * ‖A‖ <
        ‖A - blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
            (blockCols V)ᵀ‖ ^ 2 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ :=
    fun i ↦ if i = 0 then (1 / 3 : ℝ) • stdCol0 else (1 / 3 : ℝ) • stdCol1
  let R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 3
  let L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  have hrec0 : A * stdCol0 = U 0 * R_blk 0 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, U, R_blk, stdCol0, Matrix.mul_apply]
  have hrec1 : A * stdCol1 = U 0 * L_blk 0 + U 1 * R_blk 1 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, U, R_blk, L_blk, stdCol0, stdCol1, Matrix.mul_apply]
  have hrecV :
      (1 - stdCol0 * stdCol0ᵀ) * (Aᵀ * U 0 - stdCol0 * (R_blk 0)ᵀ) =
        stdCol1 * (L_blk 0)ᵀ := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, U, R_blk, L_blk, stdCol0, stdCol1, Matrix.mul_apply, Matrix.one_apply]
  have hloss : localOrthLoss U = 8 / 9 := by
    rw [localOrthLoss_fin_two_eq]
    simp [U, stdCol0, stdCol1, Matrix.mul_apply, Function.swap]
    norm_num
  have hA2 : ‖A‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_fin_two]
    simp [A]
    norm_num
  have herr :
      ‖A - blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
          (blockCols stdBlockV)ᵀ‖ ^ 2 = 1 := by
    rw [approx_prefix_stdBlockV_eq, frobenius_norm_sq_fin_two]
    simp [A, U, R_blk, L_blk, stdCol0]
  refine ⟨U, stdBlockV, R_blk, L_blk, isUnit_one, one_ne_zero, ?_, hrec0, hrec1, hrecV, hloss, ?_⟩
  · refine isRandUBVApproxState_stdBlockV_of_cols A U R_blk L_blk 0 le_rfl (by simp) ?_ ?_
    · rw [blockCol_zero, add_zero]; exact hrec0
    · rw [blockCol_zero, add_zero]; exact hrec1
  · rw [randUBVErrorEst_prefix_fin_one, hA2, hloss, herr]
    simp [R_blk, L_blk]
    norm_num

/-! ### 2. Exact unit-column `deflQR` counterexample (`localOrthLoss U = 4 / 5`) -/

/-- Counterexample with exact unit-column `deflQR` blocks at every iteration and zero deflation
(`δ = 0`, `d = 0`, `D = 0`): on the nonsingular matrix `A = ![![1, 1], ![0, 3]]`, every block
`U i` has exact orthonormal columns and satisfies `IsDeflQR` at both `i = 0` and `i = 1`, yet
adjacent loss of orthogonality `localOrthLoss U = 4 / 5` makes the unguarded Frobenius bound
equal `101 / 5` while the actual squared approximation error is `25`. -/
theorem exists_counterexample_thm_accuracy_unit_cols_deflQR_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (V : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ),
      IsUnit A ∧ A ≠ 0 ∧
      (∀ i : Fin 2, (U i).IsOrthonormalCols) ∧
      IsDeflQR (A * V 0) 0 (U 0) (R_blk 0) ∧
      IsDeflQR (A * V 1 - U 0 * L_blk 0) 0 (U 1) (R_blk 1) ∧
      A * V 0 = U 0 * R_blk 0 ∧
      IsRandUBVApproxState A 0 0 U V R_blk L_blk 0 ∧
      localOrthLoss U = 4 / 5 ∧
      randUBVErrorEst A (randUBVPrefixB R_blk L_blk) +
          4 * localOrthLoss U * ‖A‖ ^ 2 +
          2 * (0 : ℝ) * Real.sqrt (0 : ℕ) * (1 + 2 * localOrthLoss U) * ‖A‖ <
        ‖A - blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
            (blockCols V)ᵀ‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 3]]
  let u1 : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ if row = 0 then (-4 / 5 : ℝ) else (3 / 5 : ℝ)
  let U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ := fun i ↦ if i = 0 then stdCol0 else u1
  let R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ if i = 0 then Matrix.of (fun _ _ ↦ 1) else Matrix.of (fun _ _ ↦ 5)
  let L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 5
  have hA_unit : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    have hdet : A.det = 3 := by simp [A, det_fin_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  have hU_orth : ∀ i : Fin 2, (U i).IsOrthonormalCols := fun i ↦ by
    rw [isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b; fin_cases i <;>
      simp [U, stdCol0, u1, Matrix.mul_apply]; norm_num
  have hrec0 : A * stdCol0 = U 0 * R_blk 0 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, U, R_blk, stdCol0, Matrix.mul_apply]
  have hrec1 : A * stdCol1 = U 0 * L_blk 0 + U 1 * R_blk 1 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, U, R_blk, L_blk, stdCol0, stdCol1, u1, Matrix.mul_apply]; norm_num
  have hqr0 : IsDeflQR (A * stdCol0) 0 (U 0) (R_blk 0) := by
    rw [isDeflQR_def]
    refine ⟨by decide, by decide, Equiv.refl _, 1, A * stdCol0, le_rfl, Submonoid.one_mem _,
      ?_, fun _ ↦ abs_nonneg _, fun j hj ↦ absurd hj (by omega), by simp, ?_, ?_⟩
    · rw [isUpperTrapezoidal_iff]
      intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [A, stdCol0, Matrix.mul_apply]
    · ext row b; fin_cases row <;> fin_cases b <;> simp [U, stdCol0, Matrix.one_apply]
    · ext a b; fin_cases a; fin_cases b; simp [A, stdCol0, R_blk, Matrix.mul_apply]
  have hqr1 : IsDeflQR (A * stdCol1 - U 0 * L_blk 0) 0 (U 1) (R_blk 1) := by
    rw [isDeflQR_def]
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-4 / 5, 3 / 5], ![3 / 5, 4 / 5]]
    let Rf : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun row _ ↦ if row = 0 then 5 else 0
    have hQf : Qf ∈ unitaryGroup (Fin 2) ℝ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Qf, Matrix.mul_apply] <;> norm_num
    refine ⟨by decide, by decide, Equiv.refl _, Qf, Rf, le_rfl, hQf,
      ?_, fun _ ↦ abs_nonneg _, fun j hj ↦ absurd hj (by omega), ?_, ?_, ?_⟩
    · rw [isUpperTrapezoidal_iff]
      intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [Rf]
    · ext row b; fin_cases row <;> fin_cases b <;>
        simp [A, U, L_blk, stdCol0, stdCol1, Qf, Rf, Matrix.mul_apply,
          Matrix.vecHead, Matrix.vecTail]; norm_num
    · ext row b; fin_cases row <;> fin_cases b <;> simp [U, u1, Qf]
    · ext a b; fin_cases a; fin_cases b; simp [R_blk, Rf]
  have hloss : localOrthLoss U = 4 / 5 := by
    rw [localOrthLoss_fin_two_eq]
    simp [U, stdCol0, u1, Matrix.mul_apply, Function.swap]
    norm_num
  have hA2 : ‖A‖ ^ 2 = 11 := by
    rw [frobenius_norm_sq_fin_two]
    simp [A]
    norm_num
  have herr :
      ‖A - blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
          (blockCols stdBlockV)ᵀ‖ ^ 2 = 25 := by
    rw [approx_prefix_stdBlockV_eq, frobenius_norm_sq_fin_two]
    simp [A, U, R_blk, L_blk, stdCol0]
    norm_num
  refine ⟨A, U, stdBlockV, R_blk, L_blk, hA_unit, hA_ne, hU_orth, hqr0, hqr1, hrec0, ?_, hloss, ?_⟩
  · refine isRandUBVApproxState_stdBlockV_of_cols A U R_blk L_blk 0 le_rfl (by simp) ?_ ?_
    · rw [blockCol_zero, add_zero]; exact hrec0
    · rw [blockCol_zero, add_zero]; exact hrec1
  · rw [randUBVErrorEst_prefix_fin_one, hA2, hloss, herr]
    simp [R_blk, L_blk]
    norm_num

/-! ### 3. Exact-orthogonality quadratic-deflation counterexample (`localOrthLoss U = 0`) -/

/-- Counterexample with globally orthonormal `U` and `V` (`localOrthLoss U = 0`) and nontrivial
deflation (`δ = 2`, `d = 1`): on nonzero `A = ![![1, 0], ![0, 0]]`, both iterations `j = 1, 2`
satisfy the deflated Golub–Kahan relation with `‖D‖_F = 2 ≤ δ √d`, yet omitting the quadratic
`O(δ^2 d)` deflation term (by replacing `‖A‖_F + δ √d` with `‖A‖_F`) makes the unguarded bound
evaluate to `-4` while the actual squared approximation error is `4`. -/
theorem exists_counterexample_thm_accuracy_deflation_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (U : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (V : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 1) ℝ)
      (R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ),
      A ≠ 0 ∧
      (blockCols U).IsOrthonormalCols ∧
      localOrthLoss U = 0 ∧
      A * V 0 = U 0 * R_blk 0 + blockCol D 0 ∧
      ‖blockCol D 0‖ ≤ 2 ∧
      IsRandUBVApproxState A 2 1 U V R_blk L_blk D ∧
      randUBVErrorEst A (randUBVPrefixB R_blk L_blk) +
          4 * localOrthLoss U * ‖A‖ ^ 2 +
          2 * (2 : ℝ) * Real.sqrt (1 : ℕ) * (1 + 2 * localOrthLoss U) * ‖A‖ <
        ‖A - blockCols (fun i : Fin 1 ↦ U i.castSucc) * randUBVPrefixB R_blk L_blk *
            (blockCols V)ᵀ‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let R_blk : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ if i = 0 then Matrix.of (fun _ _ ↦ 3) else 0
  let L_blk : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let D : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun row col ↦ if row = 0 ∧ col.1 = 0 then (-2 : ℝ) else 0
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  have hloss : localOrthLoss stdBlockV = 0 :=
    localOrthLoss_eq_zero_of_isOrthonormalCols isOrthonormalCols_blockCols_stdBlockV
  have hcol0 : A * stdCol0 = stdBlockV 0 * R_blk 0 + blockCol D 0 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, stdBlockV, stdCol0, R_blk, D, Matrix.mul_apply]; norm_num
  have hcol1 : A * stdCol1 = stdBlockV 0 * L_blk 0 + stdBlockV 1 * R_blk 1 + blockCol D 1 := by
    ext row b; fin_cases row <;> fin_cases b <;>
      simp [A, stdBlockV, stdCol0, stdCol1, R_blk, L_blk, D, Matrix.mul_apply]
  have hD0_norm : ‖blockCol D 0‖ ≤ 2 := by
    have hsq : ‖blockCol D 0‖ ^ 2 = 2 ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [D]
    exact ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq).le
  have hD_norm : ‖D‖ ≤ 2 * Real.sqrt (1 : ℕ) := by
    have hsq : ‖D‖ ^ 2 = 2 ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fintype.sum_sigma,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [D]
    have hD_eq : ‖D‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    simp [hD_eq]
  have hA2 : ‖A‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_fin_two]
    simp [A]
  have hA_norm : ‖A‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hA2]; norm_num)
  have herr :
      ‖A - blockCols (fun i : Fin 1 ↦ stdBlockV i.castSucc) * randUBVPrefixB R_blk L_blk *
          (blockCols stdBlockV)ᵀ‖ ^ 2 = 4 := by
    rw [approx_prefix_stdBlockV_eq, frobenius_norm_sq_fin_two]
    simp [A, stdBlockV, stdCol0, R_blk, L_blk]
    norm_num
  refine ⟨A, stdBlockV, stdBlockV, R_blk, L_blk, D, hA_ne,
    isOrthonormalCols_blockCols_stdBlockV, hloss, hcol0, hD0_norm,
    isRandUBVApproxState_stdBlockV_of_cols A stdBlockV R_blk L_blk D
      (by norm_num) hD_norm hcol0 hcol1, ?_⟩
  rw [randUBVErrorEst_prefix_fin_one, hA2, hA_norm, hloss, herr]
  simp [R_blk, L_blk]
  norm_num

end Papers.arxiv_2101_01247
