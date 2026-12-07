module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "A note on the parallel sum",
   arXiv:2107.07935, https://arxiv.org/abs/2107.07935, DOI:
   https://doi.org/10.1016/j.laa.2021.11.013. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07935.Means

/-!
# Counterexamples, Domain Sharpness, and Statement Discrepancy Witnesses

Formal counterexamples, domain-sharpness witnesses, and machine-checked counterexamples for
unstated side conditions in Frank Hansen, *"A note on the parallel sum"* (`arXiv:2107.07935`,
revised November 16, 2021 / `arXiv:2107.07935v3`):

1. **Failure of the `p = 1 / 4` harmonic-mean power conjecture**
   (`main.tex`, Eq. (6), `\label{conjecture}` at lines 365–368):
   explicit `2 × 2` real positive definite matrices `A = diag(1, 3)^4` and
   `B = [[4, 1], [1, 3]]^4` satisfy `¬ (H_2(A, B) ≤ H_2(A ^ (1 / 4), B ^ (1 / 4)) ^ 4)`
   (checked at `v = ![2, -1]`, where the quadratic form of the difference equals
   `-28143356060 / 29881914969 < 0`), together with the `EuclideanSpace ℝ (Fin 2)` operator
   counterpart, negated universal forms, and direct refutations of
   `Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) (1 / 4)` and
   `HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 4)`.
2. **Failure of `A : B ≤ M_{1/2}(A, B)`** (`main.tex`,
   Example 3.2 at lines 384–404): Hansen's exact `2 × 2` positive definite matrices `A₀` and `B₀`
   satisfy `¬ (A₀ : B₀ ≤ M_{1/2}(A₀, B₀))` and `M_{1/2}(A₀, B₀) - (A₀ : B₀)` has a strictly
   negative eigenvalue (certified via exact `2 × 2` Cayley–Hamilton square roots and rigorous
   rational interval bounds at `v = ![4, 7]`), together with the `EuclideanSpace ℝ (Fin 2)`
   operator version.
3. **Nontriviality sharpness and statement discrepancy counterexamples**:
   - **Zero-dimensional sharpness for strict inequalities** (`main.tex:380`): on
     `EuclideanSpace ℝ (Fin 0)` and `Matrix (Fin 0) (Fin 0) ℝ`, `A = B = 1` is strictly positive /
     positive definite and `p = 1 ≥ 1`, yet `1 : 1 < M_1(1, 1)` does not hold, confirming that the
     standing `[Nontrivial E]` / `[Nonempty n]` assumption cannot be omitted.
   - **Spectrum nonnegativity without similarity** (`main.tex:250, 259`): for `A = B = 1` and
     `H = 1 : 1` on `EuclideanSpace ℝ (Fin 2)`, the canonical square root `0` of
     `(A + B)⁻¹ (H - (A : B)) = 0` has `0 ∈ spectrum ℝ 0` (refuting literal positive spectrum),
     while the nonzero `2 × 2` nilpotent `R` induced by `[[0, 1], [0, 0]]` satisfies
     `R ∘L R = (A + B)⁻¹ (H - (A : B))` and `spectrum ℝ R ⊆ [0, ∞)`, yet
     `parallelSumGen A B ((A + B)⁻¹ B + R) ≠ H`.
   - **Fréchet derivative without self-adjointness** (`main.tex:102`): for the skew-symmetric
     operator `skewFinTwo` on `EuclideanSpace ℝ (Fin 2)`, `y ↦ re ⟪skewFinTwo y, y⟫` vanishes
     identically so its Fréchet derivative is `0`, whereas `2 * re ⟪skewFinTwo x, ξ⟫ = 2 ≠ 0` at
     `x = (1, 0)`, `ξ = (0, 1)`.

## Main declarations

* `Papers.arxiv_2107_07935.Matrices.not_harmonicMean_le_harmonicMean_rpow_four_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_harmonicMeanRpowConjectureAt_quarter_finTwo`,
  `Papers.arxiv_2107_07935.not_harmonicMean_le_harmonicMean_rpow_four_finTwo`,
  `Papers.arxiv_2107_07935.not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo`,
  `Papers.arxiv_2107_07935.not_harmonicMeanRpowConjectureAt_quarter_finTwo`.
* `Papers.arxiv_2107_07935.Matrices.not_parallelSum_le_powerMean_half_hansen_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_forall_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.not_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.not_forall_parallelSum_le_powerMean_half_finTwo`.
* `Papers.arxiv_2107_07935.Matrices.finZero_posDef_not_parallelSum_lt_powerMean`,
  `Papers.arxiv_2107_07935.finZero_strictlyPositive_not_parallelSum_lt_powerMean`.
* `Papers.arxiv_2107_07935.Matrices.exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero`,
  `Papers.arxiv_2107_07935.exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero`.
* `Papers.arxiv_2107_07935.skewFinTwo_fderiv_ne_two_re_inner`.

## Source correspondence

* Eq. (6) / `\label{conjecture}` (`main.tex:365-368`):
  `Papers.arxiv_2107_07935.Matrices.not_harmonicMean_le_harmonicMean_rpow_four_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_harmonicMeanRpowConjectureAt_quarter_finTwo`,
  `Papers.arxiv_2107_07935.not_harmonicMean_le_harmonicMean_rpow_four_finTwo`,
  `Papers.arxiv_2107_07935.not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo`,
  `Papers.arxiv_2107_07935.not_harmonicMeanRpowConjectureAt_quarter_finTwo`.
* Example 3.2 (`main.tex:384-404`):
  `Papers.arxiv_2107_07935.Matrices.not_parallelSum_le_powerMean_half_hansen_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.Matrices.not_forall_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.not_parallelSum_le_powerMean_half_finTwo`,
  `Papers.arxiv_2107_07935.not_forall_parallelSum_le_powerMean_half_finTwo`.

## Formalization Notes

* `main.tex:250, 259`: at `H = A : B`, the canonical square root `0` does not have strictly
  positive spectrum (`0 ∈ spectrum ℝ 0`), and nonnegative real spectrum alone does not isolate the
  similarity square root needed to solve `F(C) = H`
  (`exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero`).
* `main.tex:102`: the formula `d_x (Ax | x) ξ = 2 Re (Ax | ξ)` requires self-adjointness of `A`
  (`skewFinTwo_fderiv_ne_two_re_inner`).
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2107_07935

/-! ### Shared `2 × 2` Matrix Helpers and Counterexamples -/

namespace Matrices

open Matrix

private lemma posDef_finTwo_of_sylvester {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, c]]
  have hsymm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  have hquad : a * (star x ⬝ᵥ (M *ᵥ x)) =
      (a * x 0 + b * x 1) ^ 2 + (a * c - b ^ 2) * (x 1) ^ 2 := by
    simp only [M, dotProduct, mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  by_contra! hle
  have hmul : a * (star x ⬝ᵥ (M *ᵥ x)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le hle
  have hsq1 : (a * c - b ^ 2) * (x 1) ^ 2 ≤ 0 := by
    linarith [hquad, hmul, sq_nonneg (a * x 0 + b * x 1)]
  have hx1 : x 1 = 0 := by
    by_contra hx1_ne
    have hpos : 0 < (a * c - b ^ 2) * (x 1) ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hx1_ne)
    linarith
  have hsq0 : (a * x 0) ^ 2 ≤ 0 := by
    have h0 : (a * x 0 + b * x 1) ^ 2 ≤ 0 := by
      linarith [hquad, hmul, mul_nonneg hdet.le (sq_nonneg (x 1))]
    simpa [hx1] using h0
  have hx0 : x 0 = 0 := by
    have hax0 : a * x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact (mul_eq_zero.mp hax0).resolve_left ha.ne'
  apply hx
  ext i
  fin_cases i <;> simp [hx0, hx1]

private lemma finTwo_inv_eq {M N : Matrix (Fin 2) (Fin 2) ℝ} (h : M * N = 1) :
    M⁻¹ = N :=
  Matrix.inv_eq_right_inv h

private lemma posDef_finTwo_rpow_four_rpow_quarter {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) : (M ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = M := by
  have hM4 : (M ^ (4 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow M (4 : ℝ) hM.isStrictlyPositive)
  have hMe : IsStrictlyPositive (toEuclideanCLM (𝕜 := ℝ) M) :=
    (toEuclideanCLM_isStrictlyPositive_iff M).mpr hM
  have heq : toEuclideanCLM (𝕜 := ℝ) ((M ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) =
      toEuclideanCLM (𝕜 := ℝ) M := by
    rw [← toEuclideanCLM_rpow hM4 (1 / 4 : ℝ), ← toEuclideanCLM_rpow hM (4 : ℝ),
      one_div, CFC.rpow_rpow_inv _ (4 : ℝ) (by norm_num) hMe]
  exact (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective heq

private lemma posDef_finTwo_cfcSqrt_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    let d := Real.sqrt M.det
    let s := Real.sqrt (M.trace + 2 * d)
    CFC.sqrt M = s⁻¹ • (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro d s
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d * d = M.det := Real.mul_self_sqrt hM.det_pos.le
  have htr : 0 < M.trace := hM.trace_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s * s = M.trace + 2 * d := Real.mul_self_sqrt (by linarith)
  let R : Matrix (Fin 2) (Fin 2) ℝ := s⁻¹ • (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hch : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;>
      ring
  have hRR : R * R = M := by
    have h1 : (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (M.trace + 2 * d) • M := by
      calc (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          = M * M + (2 * d) • M + (d * d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
            rw [two_mul, add_smul]
            abel
        _ = (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) + (2 * d) • M +
              M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [hch, hd_sq]
        _ = (M.trace + 2 * d) • M := by
            rw [add_smul]
            abel
    calc R * R
        = (s⁻¹ * s⁻¹) • ((M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            (M + d • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (s⁻¹ * s⁻¹ * (M.trace + 2 * d)) • M := by rw [h1, smul_smul]
      _ = M := by
          rw [← hs_sq, mul_assoc s⁻¹ s⁻¹ (s * s), ← mul_assoc s⁻¹ s s,
            inv_mul_cancel₀ hs_pos.ne', one_mul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hR_nn : 0 ≤ R := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (hM.posSemidef.add (Matrix.PosSemidef.one.smul hd_nn)).smul
      (inv_nonneg.mpr hs_pos.le)
  have hMe : 0 ≤ toEuclideanCLM (𝕜 := ℝ) M :=
    (toEuclideanCLM_nonneg_iff M).mpr hM.posSemidef.nonneg
  have hRe : 0 ≤ toEuclideanCLM (𝕜 := ℝ) R := (toEuclideanCLM_nonneg_iff R).mpr hR_nn
  have hRe_sq : toEuclideanCLM (𝕜 := ℝ) R ∘L toEuclideanCLM (𝕜 := ℝ) R =
      toEuclideanCLM (𝕜 := ℝ) M := by
    change toEuclideanCLM (𝕜 := ℝ) R * toEuclideanCLM (𝕜 := ℝ) R = toEuclideanCLM (𝕜 := ℝ) M
    rw [← map_mul, hRR]
  have heq : toEuclideanCLM (𝕜 := ℝ) R = CFC.sqrt (toEuclideanCLM (𝕜 := ℝ) M) :=
    (ContinuousLinearMap.eq_cfcSqrt_iff hMe).mpr ⟨hRe, hRe_sq⟩
  rw [CFC.sqrt_eq_rpow, toEuclideanCLM_rpow_half hM] at heq
  exact ((toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective heq).symm

/-! ### Counterexample 1: Failure of Eq. (6) at `p = 1 / 4` -/

section CounterexampleOne

private def ce1R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
private def ce1S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 3]]

private lemma ce1R_posDef : ce1R.PosDef := by
  rw [ce1R, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private lemma ce1S_posDef : ce1S.PosDef :=
  posDef_finTwo_of_sylvester (by norm_num) (by norm_num)

private lemma finTwo_pow_four (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ (4 : ℕ) = (M * M) * (M * M) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]

private lemma ce1_harmonicMean_rpow_four :
    Matrices.harmonicMean ce1R ce1S ^ (4 : ℝ) =
      Matrix.of ![![5239504 / 707281, 7210320 / 707281],
        ![7210320 / 707281, 50904864 / 707281]] := by
  have hRS_inv : (ce1R + ce1S)⁻¹ = Matrix.of ![![6 / 29, -1 / 29], ![-1 / 29, 5 / 29]] := by
    refine finTwo_inv_eq ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ce1R, ce1S, Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
        Fin.sum_univ_two]; norm_num)
  have hHRS : Matrices.harmonicMean ce1R ce1S =
      Matrix.of ![![46 / 29, 6 / 29], ![6 / 29, 84 / 29]] := by
    rw [Matrices.harmonicMean_def, Matrix.parallelSum_def, hRS_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ce1R, ce1S, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        smul_eq_mul]; norm_num)
  have hHRS_nn : 0 ≤ Matrices.harmonicMean ce1R ce1S :=
    (posDef_harmonicMean ce1R_posDef ce1S_posDef).posSemidef.nonneg
  have hpow : Matrices.harmonicMean ce1R ce1S ^ (4 : ℝ) =
      Matrices.harmonicMean ce1R ce1S ^ (4 : ℕ) := by
    simpa using CFC.rpow_natCast (Matrices.harmonicMean ce1R ce1S) 4 hHRS_nn
  rw [hpow, finTwo_pow_four, hHRS]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num)

private lemma ce1_harmonicMean_pows :
    Matrices.harmonicMean (ce1R ^ (4 : ℝ)) (ce1S ^ (4 : ℝ)) =
      Matrix.of ![![84038 / 42249, 10206 / 14083], ![10206 / 14083, 798660 / 14083]] := by
  have hA_eq : ce1R ^ (4 : ℝ) = Matrix.of ![![1, 0], ![0, 81]] := by
    have hpow : ce1R ^ (4 : ℝ) = ce1R ^ (4 : ℕ) := by
      simpa using CFC.rpow_natCast ce1R 4 ce1R_posDef.posSemidef.nonneg
    rw [hpow, finTwo_pow_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ce1R, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have hB_eq : ce1S ^ (4 : ℝ) = Matrix.of ![![338, 189], ![189, 149]] := by
    have hpow : ce1S ^ (4 : ℝ) = ce1S ^ (4 : ℕ) := by
      simpa using CFC.rpow_natCast ce1S 4 ce1S_posDef.posSemidef.nonneg
    rw [hpow, finTwo_pow_four]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ce1S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
  have hAB_inv : (ce1R ^ (4 : ℝ) + ce1S ^ (4 : ℝ))⁻¹ =
      Matrix.of ![![230 / 42249, -63 / 14083], ![-63 / 14083, 113 / 14083]] := by
    refine finTwo_inv_eq ?_
    rw [hA_eq, hB_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two]; norm_num)
  rw [Matrices.harmonicMean_def, Matrix.parallelSum_def, hAB_inv, hA_eq, hB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]; norm_num)

/-- Failure of the `p = 1 / 4` harmonic-mean power inequality on `2 × 2` real matrices: for
`A = diag(1, 3)^4` and `B = [[4, 1], [1, 3]]^4`, both `A` and `B` are positive definite yet
`¬ (harmonicMean A B ≤ harmonicMean (A ^ (1 / 4 : ℝ)) (B ^ (1 / 4 : ℝ)) ^ (4 : ℝ))`. -/
theorem not_harmonicMean_le_harmonicMean_rpow_four_finTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef ∧ B.PosDef ∧
      ¬ (Matrices.harmonicMean A B ≤
        Matrices.harmonicMean (A ^ (1 / 4 : ℝ)) (B ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) := by
  let A := ce1R ^ (4 : ℝ)
  let B := ce1S ^ (4 : ℝ)
  have hA : A.PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow ce1R (4 : ℝ) ce1R_posDef.isStrictlyPositive)
  have hB : B.PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow ce1S (4 : ℝ) ce1S_posDef.isStrictlyPositive)
  refine ⟨A, B, hA, hB, fun hle ↦ ?_⟩
  have hAr : A ^ (1 / 4 : ℝ) = ce1R := posDef_finTwo_rpow_four_rpow_quarter ce1R_posDef
  have hBr : B ^ (1 / 4 : ℝ) = ce1S := posDef_finTwo_rpow_four_rpow_quarter ce1S_posDef
  rw [hAr, hBr, ce1_harmonicMean_rpow_four, ce1_harmonicMean_pows] at hle
  have hv := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![2, -1]
  simp only [RCLike.re_to_real, star_trivial, dotProduct, mulVec, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  norm_num at hv

/-- Negated universal formulation of the `p = 1 / 4` harmonic-mean inequality on
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef → B.PosDef →
      Matrices.harmonicMean A B ≤
        Matrices.harmonicMean (A ^ (1 / 4 : ℝ)) (B ^ (1 / 4 : ℝ)) ^ (1 / 4 : ℝ)⁻¹ := by
  intro h
  obtain ⟨A, B, hA, hB, hnot⟩ := not_harmonicMean_le_harmonicMean_rpow_four_finTwo
  have hAB := h A B hA hB
  rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hAB
  exact hnot hAB

/-- Refutation of `Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) (1 / 4)`. -/
theorem not_harmonicMeanRpowConjectureAt_quarter_finTwo :
    ¬ Matrices.HarmonicMeanRpowConjectureAt ℝ (Fin 2) (1 / 4) :=
  (Matrices.harmonicMeanRpowConjectureAt_iff ℝ (Fin 2) (1 / 4)).not.mpr
    not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo

end CounterexampleOne

/-! ### Counterexample 2: Hansen's Example at `p = 1 / 2` -/

section CounterexampleTwo

private def hansenMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![14623 / 100000, -7525 / 100000], ![-7525 / 100000, 3873 / 100000]]

private def hansenMatB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![733 / 1000, -43 / 100], ![-43 / 100, 2525 / 10000]]

private lemma hansenMatA_posDef : hansenMatA.PosDef :=
  posDef_finTwo_of_sylvester (by norm_num) (by norm_num)

private lemma hansenMatB_posDef : hansenMatB.PosDef :=
  posDef_finTwo_of_sylvester (by norm_num) (by norm_num)

private lemma le_sqrt_of_nonneg_sq_le {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) :
    a ≤ Real.sqrt x :=
  Real.sqrt_sq ha ▸ Real.sqrt_le_sqrt h

private lemma sqrt_le_of_nonneg_le_sq {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b ^ 2) :
    Real.sqrt x ≤ b :=
  Real.sqrt_sq hb ▸ Real.sqrt_le_sqrt h

private lemma inv_mul_bound_of_pos_neg (s sLo sHi b bLo bHi : ℝ)
    (hsLo_pos : 0 < sLo) (hsLo : sLo ≤ s) (hsHi : s ≤ sHi)
    (hb_neg : bHi ≤ 0) (hbLo : bLo ≤ b) (hbHi : b ≤ bHi) :
    sLo⁻¹ * bLo ≤ s⁻¹ * b ∧ s⁻¹ * b ≤ sHi⁻¹ * bHi := by
  have hs_pos : 0 < s := lt_of_lt_of_le hsLo_pos hsLo
  have hinvLo : sHi⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos hsHi
  have hinvHi : s⁻¹ ≤ sLo⁻¹ := inv_anti₀ hsLo_pos hsLo
  have hneg1 : sHi⁻¹ * (-bHi) ≤ s⁻¹ * (-b) :=
    mul_le_mul hinvLo (by linarith) (by linarith) (inv_nonneg.mpr hs_pos.le)
  have hneg2 : s⁻¹ * (-b) ≤ sLo⁻¹ * (-bLo) :=
    mul_le_mul hinvHi (by linarith) (by linarith) (inv_nonneg.mpr hsLo_pos.le)
  exact ⟨by linarith, by linarith⟩

private lemma parallelSum_hansenMatA_hansenMatB_quad :
    let v : Fin 2 → ℝ := ![4, 7]
    star v ⬝ᵥ (Matrix.parallelSum hansenMatA hansenMatB *ᵥ v) = 42985957 / 7805904000 := by
  intro v
  have hinv : (hansenMatA + hansenMatB)⁻¹ =
      Matrix.of ![![182018750 / 487869, 315781250 / 487869],
        ![315781250 / 487869, 549518750 / 487869]] := by
    refine finTwo_inv_eq ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [hansenMatA, hansenMatB, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.sum_univ_two]; norm_num)
  rw [Matrix.parallelSum_def, hinv]
  simp only [v, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hansenMatA, hansenMatB,
    Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma powerMean_half_hansenMatA_hansenMatB_quad_lt :
    let v : Fin 2 → ℝ := ![4, 7]
    star v ⬝ᵥ (Matrices.powerMean hansenMatA hansenMatB (1 / 2) *ᵥ v) <
      42985957 / 7805904000 := by
  intro v
  let dA := Real.sqrt hansenMatA.det
  let sA := Real.sqrt (hansenMatA.trace + 2 * dA)
  let dB := Real.sqrt hansenMatB.det
  let sB := Real.sqrt (hansenMatB.trace + 2 * dB)
  have hdetA : hansenMatA.det = 4627 / 5000000000 := by
    simp only [hansenMatA, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have htrA : hansenMatA.trace = 578 / 3125 := by
    simp only [hansenMatA, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hdetB : hansenMatB.det = 73 / 400000 := by
    simp only [hansenMatB, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have htrB : hansenMatB.trace = 1971 / 2000 := by
    simp only [hansenMatB, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hdA_lo : (9619 / 10000000 : ℝ) ≤ dA :=
    le_sqrt_of_nonneg_sq_le (by norm_num) (by rw [hdetA]; norm_num)
  have hdA_hi : dA ≤ 9620 / 10000000 :=
    sqrt_le_of_nonneg_le_sq (by norm_num) (by rw [hdetA]; norm_num)
  have hsA_lo : (43229 / 100000 : ℝ) ≤ sA :=
    le_sqrt_of_nonneg_sq_le (by norm_num) (by rw [htrA]; linarith)
  have hsA_hi : sA ≤ 43231 / 100000 :=
    sqrt_le_of_nonneg_le_sq (by norm_num) (by rw [htrA]; linarith)
  have hdB_lo : (13509 / 1000000 : ℝ) ≤ dB :=
    le_sqrt_of_nonneg_sq_le (by norm_num) (by rw [hdetB]; norm_num)
  have hdB_hi : dB ≤ 13510 / 1000000 :=
    sqrt_le_of_nonneg_le_sq (by norm_num) (by rw [hdetB]; norm_num)
  have hsB_lo : (10062 / 10000 : ℝ) ≤ sB :=
    le_sqrt_of_nonneg_sq_le (by norm_num) (by rw [htrB]; linarith)
  have hsB_hi : sB ≤ 10063 / 10000 :=
    sqrt_le_of_nonneg_le_sq (by norm_num) (by rw [htrB]; linarith)
  have hsqrtA : hansenMatA ^ (1 / 2 : ℝ) =
      sA⁻¹ • (hansenMatA + dA • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hEq := (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective
      ((toEuclideanCLM_rpow hansenMatA_posDef (1 / 2 : ℝ)).symm.trans
        (toEuclideanCLM_rpow_half hansenMatA_posDef))
    exact hEq.trans (posDef_finTwo_cfcSqrt_eq hansenMatA_posDef)
  have hsqrtB : hansenMatB ^ (1 / 2 : ℝ) =
      sB⁻¹ • (hansenMatB + dB • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hEq := (toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective
      ((toEuclideanCLM_rpow hansenMatB_posDef (1 / 2 : ℝ)).symm.trans
        (toEuclideanCLM_rpow_half hansenMatB_posDef))
    exact hEq.trans (posDef_finTwo_cfcSqrt_eq hansenMatB_posDef)
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / 2 : ℝ) • (hansenMatA ^ (1 / 2 : ℝ) + hansenMatB ^ (1 / 2 : ℝ))
  have hH_psd : H.PosSemidef := by
    have hAs : (hansenMatA ^ (1 / 2 : ℝ)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
    have hBs : (hansenMatB ^ (1 / 2 : ℝ)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg
    exact (hAs.add hBs).smul (by norm_num)
  have hPM_eq : Matrices.powerMean hansenMatA hansenMatB (1 / 2) = H * H := by
    rw [Matrices.powerMean_def]
    change H ^ (1 / 2 : ℝ)⁻¹ = H * H
    have h2 : (1 / 2 : ℝ)⁻¹ = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, CFC.rpow_natCast H 2 hH_psd.nonneg, pow_two]
  have hquad_eq : star v ⬝ᵥ (Matrices.powerMean hansenMatA hansenMatB (1 / 2) *ᵥ v) =
      (H *ᵥ v) 0 ^ 2 + (H *ᵥ v) 1 ^ 2 := by
    rw [hPM_eq]
    have hHerm : Hᴴ = H := hH_psd.isHermitian.eq
    calc star v ⬝ᵥ ((H * H) *ᵥ v)
        = star v ⬝ᵥ ((Hᴴ * H) *ᵥ v) := by rw [hHerm]
      _ = star (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
            star_star]
      _ = (H *ᵥ v) 0 ^ 2 + (H *ᵥ v) 1 ^ 2 := by
          simp only [dotProduct, star_trivial, Fin.sum_univ_two, pow_two]
  have hw0_eq : (H *ᵥ v) 0 =
      (1 / 2 : ℝ) * (sA⁻¹ * (5817 / 100000 + 4 * dA) + sB⁻¹ * (-39 / 500 + 4 * dB)) := by
    dsimp only [H]
    rw [hsqrtA, hsqrtB]
    simp only [v, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, hansenMatA, hansenMatB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  have hw1_eq : (H *ᵥ v) 1 =
      (1 / 2 : ℝ) * (sA⁻¹ * (-2989 / 100000 + 7 * dA) + sB⁻¹ * (19 / 400 + 7 * dB)) := by
    dsimp only [H]
    rw [hsqrtA, hsqrtB]
    simp only [v, mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, hansenMatA, hansenMatB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  have hsA_inv_lo : (43231 / 100000 : ℝ)⁻¹ ≤ sA⁻¹ :=
    inv_anti₀ (by linarith : 0 < sA) hsA_hi
  have hsA_inv_hi : sA⁻¹ ≤ (43229 / 100000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hsA_lo
  have hsB_inv_lo : (10063 / 10000 : ℝ)⁻¹ ≤ sB⁻¹ :=
    inv_anti₀ (by linarith : 0 < sB) hsB_hi
  have hsB_inv_hi : sB⁻¹ ≤ (10062 / 10000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hsB_lo
  have hqA0_lo : (43231 / 100000 : ℝ)⁻¹ * (5817 / 100000 + 4 * (9619 / 10000000)) ≤
      sA⁻¹ * (5817 / 100000 + 4 * dA) :=
    mul_le_mul hsA_inv_lo (by linarith) (by norm_num) (inv_nonneg.mpr (by linarith : 0 ≤ sA))
  have hqA0_hi : sA⁻¹ * (5817 / 100000 + 4 * dA) ≤
      (43229 / 100000 : ℝ)⁻¹ * (5817 / 100000 + 4 * (9620 / 10000000)) :=
    mul_le_mul hsA_inv_hi (by linarith) (by linarith) (by norm_num)
  have hqB0 := inv_mul_bound_of_pos_neg sB (10062 / 10000) (10063 / 10000)
    (-39 / 500 + 4 * dB) (-39 / 500 + 4 * (13509 / 1000000)) (-39 / 500 + 4 * (13510 / 1000000))
    (by norm_num) hsB_lo hsB_hi (by norm_num) (by linarith) (by linarith)
  have hqA1 := inv_mul_bound_of_pos_neg sA (43229 / 100000) (43231 / 100000)
    (-2989 / 100000 + 7 * dA) (-2989 / 100000 + 7 * (9619 / 10000000))
    (-2989 / 100000 + 7 * (9620 / 10000000))
    (by norm_num) hsA_lo hsA_hi (by norm_num) (by linarith) (by linarith)
  have hqB1_lo : (10063 / 10000 : ℝ)⁻¹ * (19 / 400 + 7 * (13509 / 1000000)) ≤
      sB⁻¹ * (19 / 400 + 7 * dB) :=
    mul_le_mul hsB_inv_lo (by linarith) (by norm_num) (inv_nonneg.mpr (by linarith : 0 ≤ sB))
  have hqB1_hi : sB⁻¹ * (19 / 400 + 7 * dB) ≤
      (10062 / 10000 : ℝ)⁻¹ * (19 / 400 + 7 * (13510 / 1000000)) :=
    mul_le_mul hsB_inv_hi (by linarith) (by linarith) (by norm_num)
  have hnum0_lo : (0 : ℝ) ≤
      (1 / 2 : ℝ) * ((43231 / 100000 : ℝ)⁻¹ * (5817 / 100000 + 4 * (9619 / 10000000)) +
        (10062 / 10000 : ℝ)⁻¹ * (-39 / 500 + 4 * (13509 / 1000000))) := by norm_num
  have hnum0_hi :
      (1 / 2 : ℝ) * ((43229 / 100000 : ℝ)⁻¹ * (5817 / 100000 + 4 * (9620 / 10000000)) +
        (10063 / 10000 : ℝ)⁻¹ * (-39 / 500 + 4 * (13510 / 1000000))) ≤ 5983 / 100000 := by
    norm_num
  have hnum1_lo : (0 : ℝ) ≤
      (1 / 2 : ℝ) * ((43229 / 100000 : ℝ)⁻¹ * (-2989 / 100000 + 7 * (9619 / 10000000)) +
        (10063 / 10000 : ℝ)⁻¹ * (19 / 400 + 7 * (13509 / 1000000))) := by norm_num
  have hnum1_hi :
      (1 / 2 : ℝ) * ((43231 / 100000 : ℝ)⁻¹ * (-2989 / 100000 + 7 * (9620 / 10000000)) +
        (10062 / 10000 : ℝ)⁻¹ * (19 / 400 + 7 * (13510 / 1000000))) ≤ 4382 / 100000 := by
    norm_num
  have hw0_nn : 0 ≤ (H *ᵥ v) 0 := by rw [hw0_eq]; linarith [hqB0.1]
  have hw0_hi : (H *ᵥ v) 0 ≤ 5983 / 100000 := by rw [hw0_eq]; linarith [hqB0.2]
  have hw1_nn : 0 ≤ (H *ᵥ v) 1 := by rw [hw1_eq]; linarith [hqA1.1]
  have hw1_hi : (H *ᵥ v) 1 ≤ 4382 / 100000 := by rw [hw1_eq]; linarith [hqA1.2]
  have hw0_sq : (H *ᵥ v) 0 ^ 2 ≤ (5983 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hw0_nn hw0_hi 2
  have hw1_sq : (H *ᵥ v) 1 ^ 2 ≤ (4382 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hw1_nn hw1_hi 2
  have hgap : (5983 / 100000 : ℝ) ^ 2 + (4382 / 100000 : ℝ) ^ 2 < 42985957 / 7805904000 := by
    norm_num
  rw [hquad_eq]
  linarith

/-- Hansen's `p = 1 / 2` power-mean counterexample on `2 × 2` real matrices: for the explicit
positive definite matrices `A` and `B`, `¬ (A : B ≤ M_{1/2}(A, B))`, and the Hermitian
difference `M_{1/2}(A, B) - (A : B)` has a strictly negative eigenvalue. -/
theorem not_parallelSum_le_powerMean_half_hansen_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![14623 / 100000, -7525 / 100000], ![-7525 / 100000, 3873 / 100000]]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![733 / 1000, -43 / 100], ![-43 / 100, 2525 / 10000]]
    A.PosDef ∧ B.PosDef ∧
      ¬ (Matrix.parallelSum A B ≤ Matrices.powerMean A B (1 / 2)) ∧
      ∃ hDiff : (Matrices.powerMean A B (1 / 2) - Matrix.parallelSum A B).IsHermitian,
        ∃ i : Fin 2, hDiff.eigenvalues i < 0 := by
  change hansenMatA.PosDef ∧ hansenMatB.PosDef ∧
    ¬ (Matrix.parallelSum hansenMatA hansenMatB ≤
        Matrices.powerMean hansenMatA hansenMatB (1 / 2)) ∧
    ∃ hDiff : (Matrices.powerMean hansenMatA hansenMatB (1 / 2) -
        Matrix.parallelSum hansenMatA hansenMatB).IsHermitian,
      ∃ i : Fin 2, hDiff.eigenvalues i < 0
  have hnot :
      ¬ (Matrix.parallelSum hansenMatA hansenMatB ≤
        Matrices.powerMean hansenMatA hansenMatB (1 / 2)) := by
    intro hle
    have hv := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![4, 7]
    simp only [RCLike.re_to_real, Matrix.sub_mulVec, dotProduct_sub] at hv
    linarith [parallelSum_hansenMatA_hansenMatB_quad, powerMean_half_hansenMatA_hansenMatB_quad_lt]
  have hDiff : (Matrices.powerMean hansenMatA hansenMatB (1 / 2) -
      Matrix.parallelSum hansenMatA hansenMatB).IsHermitian :=
    (posDef_powerMean hansenMatA_posDef hansenMatB_posDef _).isHermitian.sub
      (hansenMatA_posDef.posDef_parallelSum hansenMatB_posDef).isHermitian
  have heig : ∃ i : Fin 2, hDiff.eigenvalues i < 0 := by
    by_contra! hnn
    exact hnot (Matrix.le_iff.mpr (hDiff.posSemidef_iff_eigenvalues_nonneg.mpr hnn))
  exact ⟨hansenMatA_posDef, hansenMatB_posDef, hnot, hDiff, heig⟩

/-- Existential failure of `parallelSum A B ≤ powerMean A B (1 / 2)` for `2 × 2` real positive
definite matrices. -/
theorem not_parallelSum_le_powerMean_half_finTwo :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef ∧ B.PosDef ∧
      ¬ (Matrix.parallelSum A B ≤ Matrices.powerMean A B (1 / 2)) :=
  ⟨_, _, not_parallelSum_le_powerMean_half_hansen_finTwo.1,
    not_parallelSum_le_powerMean_half_hansen_finTwo.2.1,
    not_parallelSum_le_powerMean_half_hansen_finTwo.2.2.1⟩

/-- Negated universal formulation of `parallelSum A B ≤ powerMean A B (1 / 2)` on
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem not_forall_parallelSum_le_powerMean_half_finTwo :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef → B.PosDef →
      Matrix.parallelSum A B ≤ Matrices.powerMean A B (1 / 2) := by
  intro h
  obtain ⟨A, B, hA, hB, hnot⟩ := not_parallelSum_le_powerMean_half_finTwo
  exact hnot (h A B hA hB)

end CounterexampleTwo

/-! ### Matrix Sharpness and Statement Discrepancy Witnesses -/

section SharpnessMatrix

/-- Domain-sharpness witness for `[Nonempty n]` in the strict power-mean inequality: on
`Matrix (Fin 0) (Fin 0) ℝ`, `A = B = 1` is positive definite and `p = 1 ≥ 1`, yet
`¬ (parallelSum 1 1 < powerMean 1 1 1)` since the empty-index matrix algebra is a subsingleton. -/
theorem finZero_posDef_not_parallelSum_lt_powerMean :
    (1 : Matrix (Fin 0) (Fin 0) ℝ).PosDef ∧ (1 : ℝ) ≤ 1 ∧
      ¬ (Matrix.parallelSum (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 <
        Matrices.powerMean (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 1) := by
  refine ⟨Matrix.PosDef.one, le_rfl, fun hlt ↦ ?_⟩
  have heq : Matrix.parallelSum (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 =
      Matrices.powerMean (1 : Matrix (Fin 0) (Fin 0) ℝ) 1 1 := Subsingleton.elim _ _
  exact lt_irrefl _ (heq ▸ hlt)

/-- Spectrum nonnegativity alone does not imply square-root uniqueness on matrices: the
nonzero nilpotent matrix `R = [[0, 1], [0, 0]]` satisfies `R * R = 0 = 0 * 0` and has real
spectrum contained in `[0, ∞)`. -/
theorem exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R * R = 0 ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) * 0 = 0 ∧
      spectrum ℝ R ⊆ Set.Ici 0 ∧
      spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℝ) ⊆ Set.Ici 0 ∧
      R ≠ 0 := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hRR : R * R = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec : spectrum ℝ R ⊆ Set.Ici 0 := by
    intro r hr
    by_contra hr_neg
    have hr0 : r ≠ 0 := fun h ↦ hr_neg (by simp [h])
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      { val := algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r - R
        inv := r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (r⁻¹ ^ 2) • R
        val_inv := by
          rw [Algebra.algebraMap_eq_smul_one]
          calc (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R) *
                (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (r⁻¹ ^ 2) • R)
              = (r⁻¹ * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
                  (r⁻¹ ^ 2 * r - r⁻¹) • R - (r⁻¹ ^ 2) • (R * R) := by
                simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, sub_smul]
                abel
            _ = 1 := by
                rw [hRR, smul_zero, sub_zero, inv_mul_cancel₀ hr0, one_smul]
                have hcoeff : r⁻¹ ^ 2 * r - r⁻¹ = 0 := by field_simp; ring
                rw [hcoeff, zero_smul, add_zero]
        inv_val := by
          rw [Algebra.algebraMap_eq_smul_one]
          calc (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (r⁻¹ ^ 2) • R) *
                (r • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R)
              = (r * r⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
                  (r * r⁻¹ ^ 2 - r⁻¹) • R - (r⁻¹ ^ 2) • (R * R) := by
                simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                  Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, sub_smul]
                abel
            _ = 1 := by
                rw [hRR, smul_zero, sub_zero, mul_inv_cancel₀ hr0, one_smul]
                have hcoeff : r * r⁻¹ ^ 2 - r⁻¹ = 0 := by field_simp; ring
                rw [hcoeff, zero_smul, add_zero] }
    exact hr u.isUnit
  have hR_ne : R ≠ 0 := by
    intro h0
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
    norm_num [R] at hentry
  exact ⟨R, hRR, mul_zero 0, hspec, spectrum_nonneg_of_nonneg le_rfl, hR_ne⟩

end SharpnessMatrix

end Matrices

/-! ### Operator Counterexamples and Statement Discrepancy Witnesses on `EuclideanSpace` -/

section OperatorCounterexamples

open ContinuousLinearMap

/-- Operator failure of the `p = 1 / 4` harmonic-mean power inequality on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_harmonicMean_le_harmonicMean_rpow_four_finTwo :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧
      ¬ (harmonicMean A B ≤
        harmonicMean (A ^ (1 / 4 : ℝ)) (B ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hnot⟩ := Matrices.not_harmonicMean_le_harmonicMean_rpow_four_finTwo
  have hA₀_q : (A₀ ^ (1 / 4 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow A₀ (1 / 4 : ℝ) hA₀.isStrictlyPositive)
  have hB₀_q : (B₀ ^ (1 / 4 : ℝ)).PosDef :=
    Matrix.isStrictlyPositive_iff_posDef.mp
      (IsStrictlyPositive.rpow B₀ (1 / 4 : ℝ) hB₀.isStrictlyPositive)
  have hH_pd : (Matrices.harmonicMean (A₀ ^ (1 / 4 : ℝ)) (B₀ ^ (1 / 4 : ℝ))).PosDef :=
    Matrices.posDef_harmonicMean hA₀_q hB₀_q
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) A₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr hA₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr hB₀, fun hle ↦ ?_⟩
  rw [← Matrices.toEuclideanCLM_harmonicMean A₀ B₀,
    Matrix.toEuclideanCLM_rpow hA₀ (1 / 4 : ℝ), Matrix.toEuclideanCLM_rpow hB₀ (1 / 4 : ℝ),
    ← Matrices.toEuclideanCLM_harmonicMean _ _, Matrix.toEuclideanCLM_rpow hH_pd (4 : ℝ),
    Matrix.toEuclideanCLM_le_iff] at hle
  exact hnot hle

/-- Negated universal operator formulation of the `p = 1 / 4` harmonic-mean power inequality on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo :
    ¬ ∀ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A → IsStrictlyPositive B →
      harmonicMean A B ≤
        harmonicMean (A ^ (1 / 4 : ℝ)) (B ^ (1 / 4 : ℝ)) ^ (1 / 4 : ℝ)⁻¹ := by
  intro h
  obtain ⟨A, B, hA, hB, hnot⟩ := not_harmonicMean_le_harmonicMean_rpow_four_finTwo
  have hAB := h A B hA hB
  rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hAB
  exact hnot hAB

/-- Refutation of `HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 4)`. -/
theorem not_harmonicMeanRpowConjectureAt_quarter_finTwo :
    ¬ HarmonicMeanRpowConjectureAt ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 4) :=
  (harmonicMeanRpowConjectureAt_iff ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 4)).not.mpr
    not_forall_harmonicMean_le_harmonicMean_rpow_inv_finTwo

/-- Operator failure of `A : B ≤ M_{1/2}(A, B)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_parallelSum_le_powerMean_half_finTwo :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A ∧ IsStrictlyPositive B ∧
      ¬ (ContinuousLinearMap.parallelSum A B ≤ powerMean A B (1 / 2)) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hnot⟩ := Matrices.not_parallelSum_le_powerMean_half_finTwo
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) A₀, Matrix.toEuclideanCLM (𝕜 := ℝ) B₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff A₀).mpr hA₀,
    (Matrix.toEuclideanCLM_isStrictlyPositive_iff B₀).mpr hB₀, fun hle ↦ ?_⟩
  rw [← Matrix.toEuclideanCLM_parallelSum A₀ B₀,
    ← Matrices.toEuclideanCLM_powerMean hA₀ hB₀ (1 / 2 : ℝ),
    Matrix.toEuclideanCLM_le_iff] at hle
  exact hnot hle

/-- Negated universal operator formulation of `parallelSum A B ≤ powerMean A B (1 / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_forall_parallelSum_le_powerMean_half_finTwo :
    ¬ ∀ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive A → IsStrictlyPositive B →
      ContinuousLinearMap.parallelSum A B ≤ powerMean A B (1 / 2) := by
  intro h
  obtain ⟨A, B, hA, hB, hnot⟩ := not_parallelSum_le_powerMean_half_finTwo
  exact hnot (h A B hA hB)

end OperatorCounterexamples

section DiscrepancyAndSharpnessWitnesses

open ContinuousLinearMap

/-- Domain-sharpness witness for `[Nontrivial E]`: on `EuclideanSpace ℝ (Fin 0)`, `A = B = 1`
satisfies `IsStrictlyPositive (1 : E →L[ℝ] E)` and `p = 1 ≥ 1`, yet strict inequality
`parallelSum 1 1 < powerMean 1 1 1` fails because all operators on `E` coincide. -/
theorem finZero_strictlyPositive_not_parallelSum_lt_powerMean :
    let E := EuclideanSpace ℝ (Fin 0)
    IsStrictlyPositive (1 : E →L[ℝ] E) ∧ (1 : ℝ) ≤ 1 ∧
      ¬ (ContinuousLinearMap.parallelSum (1 : E →L[ℝ] E) 1 <
        powerMean (1 : E →L[ℝ] E) 1 1) := by
  intro E
  refine ⟨isStrictlyPositive_one, le_rfl, fun hlt ↦ ?_⟩
  have heq : ContinuousLinearMap.parallelSum (1 : E →L[ℝ] E) 1 =
      powerMean (1 : E →L[ℝ] E) 1 1 := Subsingleton.elim _ _
  exact lt_irrefl _ (heq ▸ hlt)

/-- Operator spectrum nonnegativity without similarity on `EuclideanSpace ℝ (Fin 2)`: with
`A = B = 1` and `H = parallelSum 1 1`, the canonical square root `0` of
`Ring.inverse (A + B) ∘L (H - parallelSum A B) = 0` has `0 ∈ spectrum ℝ 0` (so literal
positive-spectrum uniqueness fails), and the nonzero nilpotent `R` induced by `[[0, 1], [0, 0]]`
satisfies `R ∘L R = Ring.inverse (A + B) ∘L (H - parallelSum A B)` and `spectrum ℝ R ⊆ Set.Ici 0`,
yet `parallelSumGen A B (Ring.inverse (A + B) ∘L B + R) ≠ H`. -/
theorem exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := 1
    let B : E →L[ℝ] E := 1
    let H : E →L[ℝ] E := ContinuousLinearMap.parallelSum A B
    IsStrictlyPositive A ∧ IsStrictlyPositive B ∧ IsStrictlyPositive H ∧
      ContinuousLinearMap.parallelSum A B ≤ H ∧
      (0 : ℝ) ∈ spectrum ℝ (0 : E →L[ℝ] E) ∧
      ¬ spectrum ℝ (0 : E →L[ℝ] E) ⊆ Set.Ioi 0 ∧
      ∃ R : E →L[ℝ] E,
        R ∘L R = 0 ∧
        (0 : E →L[ℝ] E) ∘L (0 : E →L[ℝ] E) = 0 ∧
        R ∘L R = Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) ∧
        spectrum ℝ R ⊆ Set.Ici 0 ∧
        spectrum ℝ (0 : E →L[ℝ] E) ⊆ Set.Ici 0 ∧
        R ≠ 0 ∧
        parallelSumGen A B (Ring.inverse (A + B) ∘L B + R) ≠ H := by
  intro E A B H
  have hH_sp : IsStrictlyPositive H :=
    isStrictlyPositive_parallelSum isStrictlyPositive_one isStrictlyPositive_one
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ (0 : E →L[ℝ] E) := by
    intro hu
    change IsUnit (algebraMap ℝ (E →L[ℝ] E) 0 - 0) at hu
    rw [map_zero, sub_zero, isUnit_zero_iff] at hu
    have hv := congrArg (fun v : E ↦ v 0) (DFunLike.congr_fun hu (WithLp.toLp 2 ![1, 0]))
    simp at hv
  have h0_not_pos : ¬ spectrum ℝ (0 : E →L[ℝ] E) ⊆ Set.Ioi 0 := fun hsub ↦
    lt_irrefl (0 : ℝ) (hsub h0_mem)
  obtain ⟨M, hMM, -, hspecM, -, hM_ne⟩ :=
    Matrices.exists_nilpotent_sq_eq_zero_spectrum_nonneg_ne_zero
  let R : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hRR : R ∘L R = 0 := by
    change R * R = 0
    rw [← map_mul, hMM, map_zero]
  have hRR_eq : R ∘L R = Ring.inverse (A + B) ∘L (H - ContinuousLinearMap.parallelSum A B) := by
    rw [hRR, sub_self, comp_zero]
  have hspecR : spectrum ℝ R ⊆ Set.Ici 0 := by
    intro r hr
    apply hspecM
    intro hu
    apply hr
    have huR : IsUnit (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r - M)) :=
      hu.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
    rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_one,
      ← Algebra.algebraMap_eq_smul_one] at huR
    exact huR
  have hR_ne : R ≠ 0 := fun h0 ↦
    hM_ne ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective (by simpa [R] using h0))
  have hinv_AB : Ring.inverse (A + B) = (1 / 2 : ℝ) • (1 : E →L[ℝ] E) := by
    have hAB : A + B = (2 : ℝ) • (1 : E →L[ℝ] E) := by
      simp only [A, B, two_smul]
    let u : (E →L[ℝ] E)ˣ :=
      { val := (2 : ℝ) • (1 : E →L[ℝ] E)
        inv := (1 / 2 : ℝ) • (1 : E →L[ℝ] E)
        val_inv := by rw [smul_mul_smul_comm, mul_one]; norm_num
        inv_val := by rw [smul_mul_smul_comm, mul_one]; norm_num }
    rw [hAB]
    exact Ring.inverse_unit u
  have hgen_ne : parallelSumGen A B (Ring.inverse (A + B) ∘L B + R) ≠ H := by
    intro heq
    have hx_ne : ∃ x : E, R x ≠ 0 := by
      by_contra! hall
      exact hR_ne (ContinuousLinearMap.ext hall)
    obtain ⟨x, hx⟩ := hx_ne
    let C : E →L[ℝ] E := Ring.inverse (A + B) ∘L B + R
    have hval := congrArg (fun T : E →L[ℝ] E ↦ RCLike.re ⟪x, T x⟫_ℝ) heq
    change RCLike.re ⟪x, parallelSumGen A B C x⟫_ℝ = RCLike.re ⟪x, H x⟫_ℝ at hval
    rw [re_inner_parallelSumGen_eq] at hval
    have hC_apply : C x = (1 / 2 : ℝ) • x + R x := by
      simp only [C, B, hinv_AB, add_apply, comp_apply, one_apply_eq_self, smul_apply]
    have hsub_apply : x - C x = (1 / 2 : ℝ) • x - R x := by
      rw [hC_apply]
      module
    have hH_self : H = (1 / 2 : ℝ) • (1 : E →L[ℝ] E) :=
      ContinuousLinearMap.parallelSum_self isStrictlyPositive_one
    have hlhs :
        RCLike.re ⟪C x, A (C x)⟫_ℝ + RCLike.re ⟪x - C x, B (x - C x)⟫_ℝ =
          (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * ‖R x‖ ^ 2 := by
      simp only [A, B, one_apply_eq_self, RCLike.re_to_real, real_inner_self_eq_norm_sq]
      rw [hsub_apply, hC_apply, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs]
      norm_num
      ring
    have hrhs : RCLike.re ⟪x, H x⟫_ℝ = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      simp only [hH_self, RCLike.re_to_real, smul_apply, one_apply_eq_self, inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hRx_pos : 0 < ‖R x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    linarith
  exact ⟨isStrictlyPositive_one, isStrictlyPositive_one, hH_sp, le_rfl, h0_mem, h0_not_pos,
    R, hRR, comp_zero (0 : E →L[ℝ] E), hRR_eq, hspecR, spectrum_nonneg_of_nonneg le_rfl, hR_ne,
    hgen_ne⟩

/-- Quadratic-form Fréchet derivative formula fails without self-adjointness: for `skewFinTwo` on
`EuclideanSpace ℝ (Fin 2)`, `y ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ` vanishes identically, so its
Fréchet derivative at `x = (1, 0)` along `ξ = (0, 1)` is `0`, whereas
`2 * RCLike.re ⟪skewFinTwo x, ξ⟫_ℝ = 2 ≠ 0`. -/
theorem skewFinTwo_fderiv_ne_two_re_inner :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ) x ξ = 0 ∧
      2 * RCLike.re ⟪skewFinTwo x, ξ⟫_ℝ = 2 ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ) x ξ ≠
        2 * RCLike.re ⟪skewFinTwo x, ξ⟫_ℝ := by
  intro x ξ
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    simp only [RCLike.re_to_real, skewFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hfderiv :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ) x = 0 := by
    rw [hfun]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hval : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ RCLike.re ⟪skewFinTwo y, y⟫_ℝ) x ξ =
      0 := by
    rw [hfderiv]
    rfl
  have hrhs : 2 * RCLike.re ⟪skewFinTwo x, ξ⟫_ℝ = 2 := by
    simp only [x, ξ, RCLike.re_to_real, skewFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hval, hrhs, by rw [hval, hrhs]; norm_num⟩

end DiscrepancyAndSharpnessWitnesses

end Papers.arxiv_2107_07935
