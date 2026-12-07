module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Torokhti, "Interpolation Estimator
   for Infinite Sets of Random Vectors", arXiv:2111.02141 (v1),
   https://arxiv.org/abs/2111.02141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2111_02141.ErrorAnalysis
public import Papers.arxiv_2111_02141.FilterDetermination

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Section 2.3 Counterexamples, Transform Choices, and Signal-Processing Applications

This module formalizes:
1. Explicit finite-probability counterexamples on `empiricalMeasure 4` disproving the unamended
   forms of Theorem 3, Theorem 2, and Corollary 1
   in Section 2.3 of Anatoli Torokhti, "Interpolation Estimator for Infinite Sets of Random
   Vectors" (`arXiv:2111.02141v1`).
2. Transform operator choices `Q_i` (distinctness / redundancy collapse, zero-error exactness, and
   parameter-shift operators on `L²(Ω × ℝ^g, ℝ^n)`) and parameter-space `ε`-net transfer via
   Lipschitz continuity from Section 2.4.
3. Finite-sequence window-shift operators and maximum-likelihood sample
   covariance estimators from the signal-processing application in Section 3.

## Main declarations

- `Papers.arxiv_2111_02141.not_sourceTheorem3_bound`,
  `Papers.arxiv_2111_02141.not_sourceTheorem3_bound_nonzeroSlack`,
  `Papers.arxiv_2111_02141.not_sourceTheorem2_asymptoticOptimality_multiPoint`,
  `Papers.arxiv_2111_02141.not_sourceTheorem2_asymptoticOptimality_singular`,
  `Papers.arxiv_2111_02141.not_sourceCorollary1_errorFormula`: disproofs of unamended
  Section 2.3 claims.
- `Papers.arxiv_2111_02141.sum_applyMatrixLp_collapse_of_eq`,
  `Papers.arxiv_2111_02141.norm_sq_sub_interpolationFilter_eq_zero_of_eq`,
  `Papers.arxiv_2111_02141.paramShiftOperator`,
  `Papers.arxiv_2111_02141.paramShiftOperator_apply_ae`: Section 2.4.1 operator properties and
  parameter-shift transforms.
- `Papers.arxiv_2111_02141.IsSquaredEuclideanNet`,
  `Papers.arxiv_2111_02141.exists_isSquaredEuclideanNet_of_isCompact`,
  `Papers.arxiv_2111_02141.isSquaredL2Net_image_of_lipschitz`: Section 2.4.2 Lipschitz transfer of
  finite `ε`-nets from compact parameter domains to signal sets.
- `Papers.arxiv_2111_02141.windowShiftIdx`, `Papers.arxiv_2111_02141.windowShiftSignal`,
  `Papers.arxiv_2111_02141.sampleCovMat`,
  `Papers.arxiv_2111_02141.sampleCovMat_eq_crossMoment`: Section 3.1 window-shift transforms and
  sample covariance matrices.

## Source correspondence

- `interpolation_filter_signal_process_rev.tex`:
  - Section 2.3 (Theorem 2, Theorem 3, Corollary 1 / Eq. (26)):
    `not_sourceTheorem3_bound`, `not_sourceTheorem3_bound_nonzeroSlack`,
    `not_sourceTheorem2_asymptoticOptimality_multiPoint`,
    `not_sourceTheorem2_asymptoticOptimality_singular`, `not_sourceCorollary1_errorFormula`.
  - Section 2.4 (Subsections 2.4.1 and 2.4.2):
    `sum_applyMatrixLp_collapse_of_eq`, `norm_sq_sub_interpolationFilter_eq_zero_of_eq`,
    `paramShiftOperator`, `IsSquaredEuclideanNet`,
    `exists_isSquaredEuclideanNet_of_isCompact`, `isSquaredL2Net_image_of_lipschitz`.
  - Section 3 (`Example of application`, Subsection 3.1, Eq. (38)):
    `windowShiftIdx`, `windowShiftSignal`, `sampleCovMat`, `sampleCovMat_eq_crossMoment`.

## Formalization Notes

- Section 2.3, Theorem 3 (Eq. (20)): disproved in the zero-slack case
  (`not_sourceTheorem3_bound`) and nonzero-slack case (`not_sourceTheorem3_bound_nonzeroSlack`).
- Section 2.3, Theorem 2 (Eq. (17)): disproved for fixed `p ≥ 2` on
  multi-point compact sets (`not_sourceTheorem2_asymptoticOptimality_multiPoint`) and for `p = 1`
  at singular `E_{w_1 w_1}` (`not_sourceTheorem2_asymptoticOptimality_singular`).
- Section 2.3, Corollary 1 (Eq. (26)): disproved when `w_{jj} ≠ w_{jk}`
  (`not_sourceCorollary1_errorFormula`).
- Section 3.1, Eq. (38): for `i = 1, 2` (0-indexed `i < p - 1`), the source formula
  `Q_j(Y_i) = Y_{1-(j-1)}` produces non-positive indices for `j ≥ 2`; `windowShiftIdx` clamps
  boundary indices `i < p - 1` to `0` (`Y_1` in 1-based indexing).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02141

local instance instNonUnitalCFCMatrixRealCA (n : Type*) [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### Explicit finite-probability counterexamples to unamended Section 2.3 claims -/

section Counterexamples

private lemma integral_sampleSignalLp_eq_zero {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℝ) (hsum : ∀ i : Fin m, ∑ s : Fin N, M i s = 0) :
    ∫ s : Fin N, sampleSignalLp M s ∂(empiricalMeasure N) = 0 := by
  ext i
  have hint : Integrable (fun s : Fin N ↦ sampleSignalLp M s) (empiricalMeasure N) :=
    MemLp.integrable one_le_two (Lp.memLp (sampleSignalLp M))
  have hcomm :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm hint
  change ∫ s : Fin N, sampleSignalLp M s i ∂(empiricalMeasure N) =
      (∫ s : Fin N, sampleSignalLp M s ∂(empiricalMeasure N)) i at hcomm
  have hzero : (0 : EuclideanSpace ℝ (Fin m)) i = 0 := rfl
  rw [hzero, ← hcomm]
  have hcongr : ∫ s : Fin N, sampleSignalLp M s i ∂(empiricalMeasure N) =
      ∫ s : Fin N, M i s ∂(empiricalMeasure N) := by
    refine integral_congr_ae ?_
    filter_upwards [sampleSignalLp_apply_ae M] with s hs
    rw [hs]
  rw [hcongr, empiricalMeasure_def, integral_smul_measure,
    integral_fintype (μ := Measure.count) Integrable.of_finite]
  simp [Measure.real, hsum i]

private lemma norm_sq_sub_sampleSignalLp {m N : ℕ}
    (A B : Matrix (Fin m) (Fin N) ℝ) :
    ‖sampleSignalLp A - sampleSignalLp B‖ ^ 2 =
      (N : ℝ)⁻¹ * ‖A - B‖ ^ 2 := by
  have hsub : sampleSignalLp A - sampleSignalLp B = sampleSignalLp (A - B) := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [Lp.coeFn_sub (sampleSignalLp A) (sampleSignalLp B),
      sampleSignalLp_apply_ae A, sampleSignalLp_apply_ae B,
      sampleSignalLp_apply_ae (A - B)] with s hs hA hB hAB
    ext i
    have hs' : (sampleSignalLp A - sampleSignalLp B) s i =
        sampleSignalLp A s i - sampleSignalLp B s i :=
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hs
    rw [hs', hA, hB, hAB]
    simp
  rw [hsub, norm_sq_sampleSignalLp]

/-- Counterexample to the unamended Theorem 3 error bound (`arXiv:2111.02141v1`, Eq. (20))
in the zero-slack (`A = 0`) and positive-definite regime: on `empiricalMeasure 4` with zero-mean
signals `x = x₁ = (1, 1, -1, -1)` and `y₁ = (1, 1, -1, -1)`, `y = (1, -1, 1, -1)` (`Q = R = id`),
the Lipschitz hypotheses hold with `λ_E = 1 / 4 > 0`, `λ_Q = 1`, `Rhat = 1`, `ε_X = 0`, `ε_Y = 2`,
and `C = 0`, giving `‖x - F_{(1)}(y)‖ ^ 2 = 2` while the paper's RHS evaluates to `3 / 2`. -/
theorem not_sourceTheorem3_bound :
    ∃ (x x₁ y y₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4)),
      ∫ s, x s ∂(empiricalMeasure 4) = 0 ∧
      ∫ s, y s ∂(empiricalMeasure 4) = 0 ∧
      ∫ s, y₁ s ∂(empiricalMeasure 4) = 0 ∧
      x ∈ ({x₁} : Set _) ∧
      y ∈ ({y₁, y} : Set _) ∧
      IsSquaredL2Net (empiricalMeasure 4) 0 {x₁} (fun _ : Fin 1 ↦ x₁) ∧
      IsSquaredL2Net (empiricalMeasure 4) 2 {y₁, y} (fun _ : Fin 1 ↦ y₁) ∧
      (crossMoment (empiricalMeasure 4) y y).PosDef ∧
      ‖(crossMoment (empiricalMeasure 4) y₁ y₁).pinv -
        (crossMoment (empiricalMeasure 4) y y).pinv‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖y₁ - y‖ ^ 2 ∧
      let Q : Fin 1 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := fun _ ↦ id
      let R : Fin 1 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4)) :=
        fun _ ↦ ContinuousLinearMap.id ℝ _
      let T : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
        fun _ ↦ interpGain (empiricalMeasure 4) x₁ y₁ 0
      let w : Fin 1 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := fun _ ↦ y
      let Sw := crossMoment (empiricalMeasure 4) (w 0) (w 0)
      let Rw := CFC.sqrt Sw
      let Ek := ‖Rw.pinv‖ ^ 2
      let Dk := (1 / 4 : ℝ) * 1 * 1 *
        (‖x‖ ^ 2 * Ek + ‖crossMoment (empiricalMeasure 4) x₁ (w 0)‖ ^ 2) * ‖Rw‖ ^ 2
      let C : ℝ := 0
      ‖x - wienerFilterLp (empiricalMeasure 4) x w‖ ^ 2 +
        (0 * ‖w 0‖ ^ 2 * Ek + 2 * Dk) + C <
        ‖x - interpEstimator (empiricalMeasure 4) Q R T y‖ ^ 2 := by
  let μ₄ := empiricalMeasure 4
  let Xmat : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val < 2 then 1 else -1
  let Ymat : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val = 0 ∨ s.val = 2 then 1 else -1
  let x : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp Xmat
  let y : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp Ymat
  have hx_mean : ∫ s, x s ∂μ₄ = 0 :=
    integral_sampleSignalLp_eq_zero Xmat fun i ↦ by
      fin_cases i; simp [Xmat, Fin.sum_univ_four]
  have hy_mean : ∫ s, y s ∂μ₄ = 0 :=
    integral_sampleSignalLp_eq_zero Ymat fun i ↦ by
      fin_cases i; simp [Ymat, Fin.sum_univ_four]
  have hExx : crossMoment μ₄ x x = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [Xmat, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hEyy : crossMoment μ₄ y y = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [Ymat, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hExy : crossMoment μ₄ x y = 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [Xmat, Ymat, Matrix.mul_apply, Fin.sum_univ_four]
  have hy_pos : (crossMoment μ₄ y y).PosDef := by
    rw [hEyy]
    exact Matrix.PosDef.one
  have hyx_norm : ‖x - y‖ ^ 2 = 2 := by
    rw [norm_sq_sub_sampleSignalLp]
    have hmat : ‖Xmat - Ymat‖ ^ 2 = 8 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Xmat, Ymat, Fin.sum_univ_four]
      norm_num
    rw [hmat]
    norm_num
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    rw [norm_sq_eq_trace_crossMoment, hExx, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    rw [norm_sq_eq_trace_crossMoment, hEyy, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨x, x, y, x, hx_mean, hy_mean, hx_mean, rfl, Or.inr rfl, ?_, ?_, hy_pos, ?_, ?_⟩
  · intro u hu
    refine ⟨0, ?_⟩
    rw [Set.mem_singleton_iff.mp hu, sub_self, norm_zero, sq]
    norm_num
  · intro u hu
    rcases hu with rfl | rfl
    · exact ⟨0, by simp [x]⟩
    · exact ⟨0, by rw [norm_sub_rev, hyx_norm]⟩
  · rw [hExx, hEyy, sub_self, norm_zero, sq, zero_mul]
    positivity
  · intro Q R T w Sw Rw Ek Dk C
    have horth : MutuallyOrthogonalVec μ₄ w := fun i j hij ↦
      False.elim (hij (Subsingleton.elim i j))
    have hT0 : T 0 = 1 := by
      dsimp only [T]
      rw [interpGain_zero, hExx, Matrix.pinv_one, Matrix.mul_one]
    have hFest : interpEstimator μ₄ Q R T y = y := by
      rw [interpEstimator_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hT0, applyMatrixLp_one]
      rfl
    have hJ0 : ‖x - wienerFilterLp μ₄ x w‖ ^ 2 = 1 := by
      rw [norm_sq_sub_wienerFilterLp_eq μ₄ x horth]
      have h1 : ‖CFC.sqrt (crossMoment μ₄ x x)‖ ^ 2 = 1 := by
        rw [← norm_sq_eq_frobenius_norm_sq_sqrt, hx_norm]
      have h2 : crossMoment μ₄ x (w 0) = 0 := hExy
      simp [h1, h2]
    have hRw_norm : ‖Rw‖ ^ 2 = 1 := by
      rw [← norm_sq_eq_frobenius_norm_sq_sqrt]
      exact hy_norm
    have hEk : Ek = 1 := by
      have hSw1 : Sw = 1 := hEyy
      have hRw1 : Rw = 1 := by
        dsimp only [Rw]
        rw [hSw1]
        exact CFC.sqrt_one
      dsimp only [Ek]
      rw [hRw1, Matrix.pinv_one, ← hRw1, hRw_norm]
    have hDk : Dk = 1 / 4 := by
      dsimp only [Dk]
      rw [hx_norm, hEk, hExy, norm_zero, hRw_norm]
      norm_num
    rw [hFest, hyx_norm, hJ0, hDk]
    norm_num

/-- Counterexample to the unamended Theorem 3 error bound (`arXiv:2111.02141v1`, Eq. (20))
when slack `A ≠ 0` and `z₁ = 0` while `w₁ ≠ 0`: replacing `I - E_{z_1 z_1} E_{z_1 z_1}⁺` by
`I - E_{w_1 w_1} E_{w_1 w_1}⁺` makes `C = 0`, `J₀ = 0`, `D₁ = 0`, and `ε_X = 0` (RHS `= 0`),
while `T₁ = A₁ = 2` yields `‖x - F_{(1)}(y)‖ ^ 2 = 4`. -/
theorem not_sourceTheorem3_bound_nonzeroSlack :
    ∃ (y : Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4)),
      ∫ s, y s ∂(empiricalMeasure 4) = 0 ∧
      let x : Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := 0
      let y₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := 0
      let Q : Fin 1 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := fun _ ↦ id
      let R : Fin 1 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4)) :=
        fun _ ↦ ContinuousLinearMap.id ℝ _
      let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
      let T : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
        fun _ ↦ interpGain (empiricalMeasure 4) x y₁ A
      let w : Fin 1 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := fun _ ↦ y
      let Sw := crossMoment (empiricalMeasure 4) (w 0) (w 0)
      let Rw := CFC.sqrt Sw
      let Ek := ‖Rw.pinv‖ ^ 2
      let Dk := 1 * 1 * 1 *
        (‖x‖ ^ 2 * Ek + ‖crossMoment (empiricalMeasure 4) x (w 0)‖ ^ 2) * ‖Rw‖ ^ 2
      let C : ℝ := ‖A * (1 - Sw * Sw.pinv)‖ ^ 2 * ‖Rw‖ ^ 2
      ‖(crossMoment (empiricalMeasure 4) y₁ y₁).pinv - Sw.pinv‖ ^ 2 ≤ 1 * ‖y₁ - y‖ ^ 2 ∧
      ‖x - wienerFilterLp (empiricalMeasure 4) x w‖ ^ 2 +
        (0 * ‖w 0‖ ^ 2 * Ek + 1 * Dk) + C <
        ‖x - interpEstimator (empiricalMeasure 4) Q R T y‖ ^ 2 := by
  let μ₄ := empiricalMeasure 4
  let Ymat : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val < 2 then 1 else -1
  let y : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp Ymat
  have hy_mean : ∫ s, y s ∂μ₄ = 0 :=
    integral_sampleSignalLp_eq_zero Ymat fun i ↦ by
      fin_cases i; simp [Ymat, Fin.sum_univ_four]
  have hEyy : crossMoment μ₄ y y = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [Ymat, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    rw [norm_sq_eq_trace_crossMoment, hEyy, Matrix.trace_one, Fintype.card_fin]
    norm_num
  refine ⟨y, hy_mean, ?_⟩
  intro x y₁ Q R A T w Sw Rw Ek Dk C
  have hSw1 : Sw = 1 := hEyy
  have hSw_pinv : Sw.pinv = 1 := by rw [hSw1, Matrix.pinv_one]
  have hy_sub_norm : ‖y₁ - y‖ ^ 2 = 1 := by
    simp [y₁, hy_norm]
  refine ⟨?_, ?_⟩
  · have h0 : crossMoment μ₄ y₁ y₁ = 0 := by simp [y₁]
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = CFC.sqrt (crossMoment μ₄ y y) := by
        rw [hEyy, CFC.sqrt_one]
      rw [h1, ← norm_sq_eq_frobenius_norm_sq_sqrt, hy_norm]
    rw [h0, Matrix.pinv_zero, hSw_pinv, hy_sub_norm, zero_sub, norm_neg, hnorm1, one_mul]
  · have hC : C = 0 := by
      simp [C, hSw1]
    have hDk : Dk = 0 := by
      simp [Dk, x]
    have hJ0 : ‖x - wienerFilterLp μ₄ x w‖ ^ 2 = 0 := by
      simp [x, wienerFilterLp_def, wienerGain_def]
    have hT0 : T 0 = A := by
      simp [T, interpGain_def, x, y₁]
    have hFest : interpEstimator μ₄ Q R T y = (2 : ℝ) • y := by
      rw [interpEstimator_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hT0]
      dsimp only [A]
      rw [applyMatrixLp_smul, applyMatrixLp_one]
      rfl
    have hLHS : ‖x - interpEstimator μ₄ Q R T y‖ ^ 2 = 4 := by
      rw [hFest]
      simp only [x, zero_sub, norm_neg, norm_smul, Real.norm_ofNat, mul_pow]
      rw [hy_norm]
      norm_num
    rw [hJ0, hDk, hC, hLHS]
    norm_num

/-- Counterexample to unamended Theorem 2 (`arXiv:2111.02141v1`, Eq. (17)) for fixed
`p = 2` on a multi-point compact set: with `K_X = {0, s₁}` and `K_Y = {s₀, s₁}` on
`empiricalMeasure 4`, `S_X = ![0, s₁]` and `S_Y = ![s₀, s₁]` form `ε`-nets for every `ε ≥ 0`,
`wjk` is mutually orthogonal, and `‖s₁ - P_2(s₁)‖ ^ 2 = 0`, yet `‖s₁ - F_{(2)}(s₁)‖ ^ 2 = 1`
identically as `ε → 0`. -/
theorem not_sourceTheorem2_asymptoticOptimality_multiPoint :
    ∃ (K_X K_Y : Set (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4)))
      (xSample ySample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))
      (Q : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))
      (R : Fin 2 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))),
      IsCompact K_X ∧ IsCompact K_Y ∧
      (∀ x ∈ K_X, HasZeroMean (empiricalMeasure 4) x) ∧
      (∀ y ∈ K_Y, HasZeroMean (empiricalMeasure 4) y) ∧
      (∀ ε ≥ (0 : ℝ), IsSquaredL2Net (empiricalMeasure 4) ε K_X xSample) ∧
      (∀ ε ≥ (0 : ℝ), IsSquaredL2Net (empiricalMeasure 4) ε K_Y ySample) ∧
      MutuallyOrthogonalSignals (empiricalMeasure 4) (fun j k ↦ R j (Q j (ySample k))) ∧
      ∃ x ∈ K_X, ∃ y ∈ K_Y,
        let w : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) := fun j ↦ R j (Q j y)
        let T : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
          fun j ↦ interpGain (empiricalMeasure 4) (xSample j) (R j (Q j (ySample j))) 0
        MutuallyOrthogonalVec (empiricalMeasure 4) w ∧
        ‖x - wienerFilterLp (empiricalMeasure 4) x w‖ ^ 2 = 0 ∧
        ‖x - interpEstimator (empiricalMeasure 4) Q R T y‖ ^ 2 = 1 := by
  let μ₄ := empiricalMeasure 4
  let S₀ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val < 2 then 1 else -1
  let S₁ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val = 0 ∨ s.val = 2 then 1 else -1
  let s₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp S₀
  let s₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp S₁
  have hs₀_mean : HasZeroMean μ₄ s₀ := by
    rw [hasZeroMean_iff]
    exact integral_sampleSignalLp_eq_zero S₀ fun i ↦ by
      fin_cases i; simp [S₀, Fin.sum_univ_four]
  have hs₁_mean : HasZeroMean μ₄ s₁ := by
    rw [hasZeroMean_iff]
    exact integral_sampleSignalLp_eq_zero S₁ fun i ↦ by
      fin_cases i; simp [S₁, Fin.sum_univ_four]
  have hEs₁₁ : crossMoment μ₄ s₁ s₁ = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [S₁, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hs₁_norm : ‖s₁‖ ^ 2 = 1 := by
    rw [norm_sq_eq_trace_crossMoment, hEs₁₁, Matrix.trace_one, Fintype.card_fin]
    norm_num
  let K_X : Set (Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄) := {0, s₁}
  let K_Y : Set (Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄) := {s₀, s₁}
  let xSample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := ![0, s₁]
  let ySample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := ![s₀, s₁]
  let Q : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ :=
    fun j y ↦ if j = 0 then y else 0
  let R : Fin 2 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄) :=
    fun _ ↦ ContinuousLinearMap.id ℝ _
  refine ⟨K_X, K_Y, xSample, ySample, Q, R,
    (Set.finite_singleton s₁).insert 0 |>.isCompact,
    (Set.finite_singleton s₁).insert s₀ |>.isCompact,
    ?_, ?_, ?_, ?_, ?_, s₁, Or.inr rfl, s₁, Or.inr rfl, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl
    · exact hasZeroMean_zero μ₄
    · exact hs₁_mean
  · intro y hy
    rcases hy with rfl | rfl
    · exact hs₀_mean
    · exact hs₁_mean
  · intro ε hε x hx
    rcases hx with rfl | rfl
    · exact ⟨0, by simp [xSample, hε]⟩
    · exact ⟨1, by simp [xSample, hε]⟩
  · intro ε hε y hy
    rcases hy with rfl | rfl
    · exact ⟨0, by simp [ySample, hε]⟩
    · exact ⟨1, by simp [ySample, hε]⟩
  · intro k i j hij
    change crossMoment μ₄ (R i (Q i (ySample k))) (R j (Q j (ySample k))) = 0
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [Q, R]
    · simp [Q, R]
    · exact False.elim (hij rfl)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [Q, R]
    · simp [Q, R]
    · exact False.elim (hij rfl)
  · have hw0 : R 0 (Q 0 s₁) = s₁ := by simp [Q, R]
    have hw1 : R 1 (Q 1 s₁) = 0 := by simp [Q, R]
    have hG0 : wienerGain μ₄ s₁ (R 0 (Q 0 s₁)) = 1 := by
      rw [hw0, wienerGain_def, hEs₁₁, Matrix.pinv_one, Matrix.mul_one]
    have hG1 : wienerGain μ₄ s₁ (R 1 (Q 1 s₁)) = 0 := by
      rw [hw1, wienerGain_def, crossMoment_zero_right, Matrix.zero_mul]
    rw [wienerFilterLp_def, Fin.sum_univ_two, hG0, hG1, hw0, hw1, applyMatrixLp_one,
      applyMatrixLp_zero, zero_apply, add_zero, sub_self, norm_zero, sq,
      zero_mul]
  · have hT0 : interpGain μ₄ (xSample 0) (R 0 (Q 0 (ySample 0))) 0 = 0 := by
      simp [xSample, interpGain_zero]
    have hT1 : interpGain μ₄ (xSample 1) (R 1 (Q 1 (ySample 1))) 0 = 0 := by
      simp [Q, R, interpGain_zero]
    rw [interpEstimator_apply, Fin.sum_univ_two, hT0, hT1, applyMatrixLp_zero,
      zero_apply, zero_apply, add_zero, sub_zero, hs₁_norm]

/-- Counterexample to unamended Theorem 2 (`arXiv:2111.02141v1`, Eq. (17)) even for
`p = 1` when `E_{w_1 w_1}` is singular: on `empiricalMeasure 4` (`ℝ^2`), taking zero-mean
`x = (0, σ₁ - σ₂)` and `y = (σ₁ + σ₂, 0)` (where `E_{yy} = diag(2, 0)` is singular and
`E_{xy} = 0`, so `‖x - P_1(y)‖ ^ 2 = 2`) with `y_k = (σ₁ + σ₂, (k+1)⁻¹ σ₂) → y` and `x_k = x`
yields `‖x - F_{(1), k}(y)‖ ^ 2 = 4` for every `k : ℕ` even though `‖y - y_k‖ ^ 2 = (k+1)⁻² → 0`.
-/
theorem not_sourceTheorem2_asymptoticOptimality_singular :
    ∃ (x y : Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4))
      (ySeq : ℕ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4)),
      HasZeroMean (empiricalMeasure 4) x ∧
      HasZeroMean (empiricalMeasure 4) y ∧
      (∀ k : ℕ, HasZeroMean (empiricalMeasure 4) (ySeq k)) ∧
      (crossMoment (empiricalMeasure 4) y y).det = 0 ∧
      Tendsto (fun k : ℕ ↦ ‖y - ySeq k‖ ^ 2) atTop (𝓝 0) ∧
      ‖x - wienerFilterLp (empiricalMeasure 4) x (fun _ : Fin 1 ↦ y)‖ ^ 2 = 2 ∧
      ∀ k : ℕ,
        let Q : Fin 1 → Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4) →
          Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4) := fun _ ↦ id
        let R : Fin 1 → (Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4) →L[ℝ]
          Lp (EuclideanSpace ℝ (Fin 2)) 2 (empiricalMeasure 4)) :=
          fun _ ↦ ContinuousLinearMap.id ℝ _
        let T : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
          fun _ ↦ interpGain (empiricalMeasure 4) x (ySeq k) 0
        ‖x - interpEstimator (empiricalMeasure 4) Q R T y‖ ^ 2 = 4 := by
  let μ₄ := empiricalMeasure 4
  let Xmat : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then 0 else (if s = 1 then 2 else if s = 2 then -2 else 0)
  let Ymat : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    if i = 0 then (if s = 0 then 2 else if s = 3 then -2 else 0) else 0
  let YkMat : ℕ → Matrix (Fin 2) (Fin 4) ℝ := fun k ↦
    let d : ℝ := ((k : ℝ) + 1)⁻¹
    Matrix.of fun i s ↦
      if i = 0 then (if s = 0 then 2 else if s = 3 then -2 else 0)
      else (if s = 0 ∨ s = 2 then d else -d)
  let x : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ₄ := sampleSignalLp Xmat
  let y : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ₄ := sampleSignalLp Ymat
  let ySeq : ℕ → Lp (EuclideanSpace ℝ (Fin 2)) 2 μ₄ := fun k ↦ sampleSignalLp (YkMat k)
  have hx_mean : HasZeroMean μ₄ x := by
    rw [hasZeroMean_iff]
    exact integral_sampleSignalLp_eq_zero Xmat fun i ↦ by
      fin_cases i <;> simp [Xmat, Fin.sum_univ_four]
  have hy_mean : HasZeroMean μ₄ y := by
    rw [hasZeroMean_iff]
    exact integral_sampleSignalLp_eq_zero Ymat fun i ↦ by
      fin_cases i <;> simp [Ymat, Fin.sum_univ_four]
  have hySeq_mean : ∀ k : ℕ, HasZeroMean μ₄ (ySeq k) := fun k ↦ by
    rw [hasZeroMean_iff]
    exact integral_sampleSignalLp_eq_zero (YkMat k) fun i ↦ by
      fin_cases i <;> simp [YkMat, Fin.sum_univ_four]
  have hEyy : crossMoment μ₄ y y = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ymat, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hExy : crossMoment μ₄ x y = 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Xmat, Ymat, Matrix.mul_apply, Fin.sum_univ_four]
  have hExx : crossMoment μ₄ x x = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Xmat, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hy_norm_diff : ∀ k : ℕ, ‖y - ySeq k‖ ^ 2 = (((k : ℝ) + 1)⁻¹) ^ 2 := by
    intro k
    rw [norm_sq_sub_sampleSignalLp]
    have hmat : ‖Ymat - YkMat k‖ ^ 2 = 4 * (((k : ℝ) + 1)⁻¹) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.sub_apply, Ymat, YkMat,
        Matrix.of_apply]
      norm_num
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
      norm_num
    rw [hmat]
    ring
  have htend : Tendsto (fun k : ℕ ↦ ‖y - ySeq k‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hy_norm_diff]
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.pow 2
  have hJ0 : ‖x - wienerFilterLp μ₄ x (fun _ : Fin 1 ↦ y)‖ ^ 2 = 2 := by
    have horth : MutuallyOrthogonalVec μ₄ (fun _ : Fin 1 ↦ y) := fun i j hij ↦
      False.elim (hij (Subsingleton.elim i j))
    rw [norm_sq_sub_wienerFilterLp_eq μ₄ x horth]
    have h1 : ‖CFC.sqrt (crossMoment μ₄ x x)‖ ^ 2 = 2 := by
      rw [← norm_sq_eq_frobenius_norm_sq_sqrt, norm_sq_eq_trace_crossMoment, hExx]
      simp [Matrix.trace]
    simp [h1, hExy]
  refine ⟨x, y, ySeq, hx_mean, hy_mean, hySeq_mean, ?_, htend, hJ0, ?_⟩
  · rw [Matrix.det_fin_two, hEyy]
    simp
  · intro k Q R T
    let d : ℝ := ((k : ℝ) + 1)⁻¹
    have hd_pos : 0 < d := by positivity
    have hd_ne : d ≠ 0 := hd_pos.ne'
    let Syk : Matrix (Fin 2) (Fin 2) ℝ := crossMoment μ₄ (ySeq k) (ySeq k)
    let SykTarget : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else d) else (if j = 0 then d else d ^ 2)
    let SykInvTarget : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -d⁻¹) else (if j = 0 then -d⁻¹ else 2 * d⁻¹ ^ 2)
    let ExykTarget : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 1 ∧ j = 1 then -d else 0
    let T0Target : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 1 then (if j = 0 then 1 else -2 * d⁻¹) else 0
    have hSyk : Syk = SykTarget := by
      dsimp only [Syk, ySeq]
      rw [crossMoment_sampleSignalLp]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [YkMat, SykTarget, Matrix.mul_apply, Fin.sum_univ_four, d] <;>
        field_simp [hd_ne] <;> norm_num
    have hdet : Syk.det = d ^ 2 := by
      rw [hSyk, Matrix.det_fin_two]
      simp [SykTarget]
      ring
    have hdet_ne : Syk.det ≠ 0 := by
      rw [hdet]
      exact pow_ne_zero 2 hd_ne
    have hSyk_inv : Syk⁻¹ = SykInvTarget := by
      rw [Matrix.inv_def, hdet, hSyk, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [SykTarget, SykInvTarget, Matrix.smul_apply, smul_eq_mul] <;>
        field_simp [hd_ne]
    have hSyk_pinv : Syk.pinv = SykInvTarget := by
      rw [Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det Syk).mpr (Ne.isUnit hdet_ne)),
        hSyk_inv]
    have hExyk : crossMoment μ₄ x (ySeq k) = ExykTarget := by
      dsimp only [x, ySeq]
      rw [crossMoment_sampleSignalLp]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Xmat, YkMat, ExykTarget, Matrix.mul_apply, Fin.sum_univ_four, d]; ring
    have hT0 : T 0 = T0Target := by
      dsimp only [T]
      rw [interpGain_zero]
      change crossMoment μ₄ x (ySeq k) * Syk.pinv = T0Target
      rw [hExyk, hSyk_pinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ExykTarget, SykInvTarget, T0Target, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hd_ne]
    have hFest : interpEstimator μ₄ Q R T y = sampleSignalLp (T 0 * Ymat) := by
      have hae : interpEstimator μ₄ Q R T y = applyMatrixLp μ₄ (T 0) (sampleSignalLp Ymat) := by
        rw [interpEstimator_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rfl
      rw [hae]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [applyMatrixLp_apply_ae μ₄ (T 0) (sampleSignalLp Ymat),
        sampleSignalLp_apply_ae Ymat, sampleSignalLp_apply_ae (T 0 * Ymat)] with s h1 h2 h3
      ext i
      rw [h1 i, h3]
      simp only [WithLp.ofLp_toLp, Matrix.mul_apply, h2]
    rw [hFest, norm_sq_sub_sampleSignalLp]
    have hmat : ‖Xmat - T 0 * Ymat‖ ^ 2 = 16 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, hT0]
      simp only [Fin.sum_univ_two, Fin.sum_univ_four, Matrix.sub_apply, Matrix.mul_apply, Xmat,
        Ymat, T0Target, Matrix.of_apply]
      norm_num
    rw [hmat]
    norm_num

/-- Counterexample to unamended Corollary 1 (`arXiv:2111.02141v1`, Eq. (26)) when
`w_{jj} ≠ w_{jk}`: on `empiricalMeasure 4`, with `xSample = ![s₀, 0]` and `ySample = ![s₀, s₁]`
(`Q = ![id, 0]`, `R = ![id, id]`), at `k = 1` we have `‖x₁ - F_{(2)}(y₁)‖ ^ 2 = 1` while the
paper's formula evaluates to `0`. -/
theorem not_sourceCorollary1_errorFormula :
    ∃ (xSample ySample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))
      (Q : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))
      (R : Fin 2 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4))),
      MutuallyOrthogonalSignals (empiricalMeasure 4) (fun j k ↦ R j (Q j (ySample k))) ∧
      let T : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
        fun j ↦ interpGain (empiricalMeasure 4) (xSample j) (R j (Q j (ySample j))) 0
      let w : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 (empiricalMeasure 4) :=
        fun j ↦ R j (Q j (ySample 1))
      ‖xSample 1 - wienerFilterLp (empiricalMeasure 4) (xSample 1) w‖ ^ 2 +
        ∑ j : Fin 2,
          ‖(crossMoment (empiricalMeasure 4) (xSample j) (w j) -
              crossMoment (empiricalMeasure 4) (xSample 1) (w j)) *
            (CFC.sqrt (crossMoment (empiricalMeasure 4) (w j) (w j))).pinv‖ ^ 2 ≠
        ‖xSample 1 - interpEstimator (empiricalMeasure 4) Q R T (ySample 1)‖ ^ 2 := by
  let μ₄ := empiricalMeasure 4
  let S₀ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val < 2 then 1 else -1
  let S₁ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s.val = 0 ∨ s.val = 2 then 1 else -1
  let s₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp S₀
  let s₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := sampleSignalLp S₁
  have hEs₀₀ : crossMoment μ₄ s₀ s₀ = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [S₀, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hEs₁₁ : crossMoment μ₄ s₁ s₁ = 1 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [S₁, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hEs₀₁ : crossMoment μ₄ s₀ s₁ = 0 := by
    rw [crossMoment_sampleSignalLp]
    ext i j; fin_cases i; fin_cases j
    simp [S₀, S₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hs₁_norm : ‖s₁‖ ^ 2 = 1 := by
    rw [norm_sq_eq_trace_crossMoment, hEs₁₁, Matrix.trace_one, Fintype.card_fin]
    norm_num
  let xSample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := ![s₀, 0]
  let ySample : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ := ![s₀, s₁]
  let Q : Fin 2 → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ → Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ :=
    fun j y ↦ if j = 0 then y else 0
  let R : Fin 2 → (Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 μ₄) :=
    fun _ ↦ ContinuousLinearMap.id ℝ _
  refine ⟨xSample, ySample, Q, R, ?_, ?_⟩
  · intro k i j hij
    change crossMoment μ₄ (R i (Q i (ySample k))) (R j (Q j (ySample k))) = 0
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [Q, R]
    · simp [Q, R]
    · exact False.elim (hij rfl)
  · let T : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun j ↦ interpGain μ₄ (xSample j) (R j (Q j (ySample j))) 0
    have hT0 : T 0 = 1 := by
      simp [T, xSample, ySample, Q, R, interpGain_zero, hEs₀₀, Matrix.pinv_one]
    have hT1 : T 1 = 0 := by
      simp [T, xSample, interpGain_zero]
    have hRHS : ‖xSample 1 - interpEstimator μ₄ Q R T (ySample 1)‖ ^ 2 = 1 := by
      rw [interpEstimator_apply, Fin.sum_univ_two, hT0, hT1]
      simp [xSample, ySample, Q, R, hs₁_norm]
    have hLHS : ‖xSample 1 - wienerFilterLp μ₄ (xSample 1) (fun j ↦ R j (Q j (ySample 1)))‖ ^ 2 +
        ∑ j : Fin 2,
          ‖(crossMoment μ₄ (xSample j) (R j (Q j (ySample 1))) -
              crossMoment μ₄ (xSample 1) (R j (Q j (ySample 1)))) *
            (CFC.sqrt (crossMoment μ₄ (R j (Q j (ySample 1)))
              (R j (Q j (ySample 1))))).pinv‖ ^ 2 = 0 := by
      rw [Fin.sum_univ_two]
      simp [xSample, ySample, Q, R, wienerFilterLp_def, wienerGain_def, hEs₀₁]
    change _ ≠ ‖xSample 1 - interpEstimator μ₄ Q R T (ySample 1)‖ ^ 2
    rw [hLHS, hRHS]
    norm_num

end Counterexamples

/-! ### Operator choices `Q_i` and parameter-space `ε`-net transfer (Section 2.4) -/

section OperatorAndNetChoices

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- Redundancy collapse (`arXiv:2111.02141v1`, Section 2.4.1): if two indices `i ≠ j` produce
identical transformed signals `v i = v j`, then the linear filter sum
`∑ r : Fin p, applyMatrixLp μ (T r) (v r)` reduces to a sum over `Finset.univ.erase j` of
cardinality `p - 1` by absorbing `T j` into `T i`. -/
theorem sum_applyMatrixLp_collapse_of_eq {p : ℕ}
    (T : Fin p → Matrix m n ℝ)
    (v : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    {i j : Fin p} (hij : i ≠ j) (hv : v i = v j) :
    ∑ r : Fin p, applyMatrixLp μ (T r) (v r) =
      ∑ r ∈ Finset.univ.erase j,
        applyMatrixLp μ (if r = i then T i + T j else T r) (v r) := by
  classical
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem,
    ← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
  simp only [↓reduceIte, applyMatrixLp_add, hv]
  have hcongr : ∑ x ∈ (Finset.univ.erase j).erase i,
      applyMatrixLp μ (if x = i then T i + T j else T x) (v x) =
      ∑ x ∈ (Finset.univ.erase j).erase i, applyMatrixLp μ (T x) (v x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
    simp [hxi]
  rw [hcongr]
  abel

/-- Zero-error exactness (`arXiv:2111.02141v1`, Section 2.4.1): when `Q 0 y = x`, choosing `p = 1`,
`R 0 = id`, and `T 0 = 1` achieves zero estimation error
`‖x - interpolationFilter μ Q R T y‖ ^ 2 = 0`. -/
theorem norm_sq_sub_interpolationFilter_eq_zero_of_eq [DecidableEq n]
    (Q : Fin 1 → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (x y : Lp (EuclideanSpace ℝ n) 2 μ) (hQy : Q 0 y = x) :
    ‖x - interpolationFilter μ Q (fun _ ↦ ContinuousLinearMap.id ℝ _) (fun _ ↦ 1) y‖ ^ 2 = 0 := by
  simp [interpolationFilter_def, hQy]

/-- Parameter-shift operator on `L²(μ.prod ν, ℝ^n)` (`arXiv:2111.02141v1`, Eq. (29)):
given a measure-preserving shift `φ : (Fin g → ℝ) → (Fin g → ℝ)` on the parameter space (such as
`α ↦ α - α_j` under Lebesgue measure), `paramShiftOperator μ hφ` acts on `y(ω, α)` by
`(ω, α) ↦ y(ω, φ α)` as a continuous linear operator. -/
@[expose]
def paramShiftOperator [SFinite μ] {g : ℕ} {ν : Measure (Fin g → ℝ)} [SFinite ν]
    {φ : (Fin g → ℝ) → (Fin g → ℝ)} (hφ : MeasurePreserving φ ν ν) :
    Lp (EuclideanSpace ℝ n) 2 (μ.prod ν) →L[ℝ] Lp (EuclideanSpace ℝ n) 2 (μ.prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Prod.map id φ)
    ((MeasurePreserving.id μ).prod hφ)).toContinuousLinearMap

/-- Almost-everywhere evaluation of `paramShiftOperator`. -/
theorem paramShiftOperator_apply_ae [SFinite μ] {g : ℕ} {ν : Measure (Fin g → ℝ)} [SFinite ν]
    {φ : (Fin g → ℝ) → (Fin g → ℝ)} (hφ : MeasurePreserving φ ν ν)
    (y : Lp (EuclideanSpace ℝ n) 2 (μ.prod ν)) :
    ∀ᵐ p ∂(μ.prod ν),
      paramShiftOperator μ hφ y p = y (p.1, φ p.2) :=
  Lp.coeFn_compMeasurePreserving y ((MeasurePreserving.id μ).prod hφ)

/-- A finite tuple `αNet : Fin p → EuclideanSpace ℝ (Fin g)` is an `ε`-net in squared Euclidean
norm for a parameter set `Δ : Set (EuclideanSpace ℝ (Fin g))` if every `α ∈ Δ` satisfies
`‖α - αNet k‖ ^ 2 ≤ ε` for some `k`. (Section 2.4.2 of `arXiv:2111.02141v1`.) -/
@[expose]
def IsSquaredEuclideanNet {g p : ℕ} (ε : ℝ) (Δ : Set (EuclideanSpace ℝ (Fin g)))
    (αNet : Fin p → EuclideanSpace ℝ (Fin g)) : Prop :=
  ∀ α ∈ Δ, ∃ k : Fin p, ‖α - αNet k‖ ^ 2 ≤ ε

/-- Definitional characterization of `IsSquaredEuclideanNet`. -/
theorem isSquaredEuclideanNet_def {g p : ℕ} (ε : ℝ) (Δ : Set (EuclideanSpace ℝ (Fin g)))
    (αNet : Fin p → EuclideanSpace ℝ (Fin g)) :
    IsSquaredEuclideanNet ε Δ αNet ↔ ∀ α ∈ Δ, ∃ k : Fin p, ‖α - αNet k‖ ^ 2 ≤ ε := Iff.rfl

/-- Simp characterization of `IsSquaredEuclideanNet`. -/
@[simp, grind =]
theorem isSquaredEuclideanNet_iff {g p : ℕ} (ε : ℝ) (Δ : Set (EuclideanSpace ℝ (Fin g)))
    (αNet : Fin p → EuclideanSpace ℝ (Fin g)) :
    IsSquaredEuclideanNet ε Δ αNet ↔ ∀ α ∈ Δ, ∃ k : Fin p, ‖α - αNet k‖ ^ 2 ≤ ε := Iff.rfl

/-- Every compact parameter domain `Δ ⊆ EuclideanSpace ℝ (Fin g)` (in particular any closed
coordinate box `∏ i, [0, β_i]`) admits a finite squared-Euclidean `ε`-net for every `ε > 0`. -/
theorem exists_isSquaredEuclideanNet_of_isCompact {g : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin g))} (hΔ : IsCompact Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (αNet : Fin p → EuclideanSpace ℝ (Fin g)),
      (∀ k : Fin p, αNet k ∈ Δ) ∧ IsSquaredEuclideanNet ε Δ αNet := by
  classical
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨s, hsΔ, hs_fin, hcov⟩ := Metric.finite_approx_of_totallyBounded hΔ.totallyBounded _ hr
  let sFin : Finset (EuclideanSpace ℝ (Fin g)) := hs_fin.toFinset
  let e := sFin.equivFin
  refine ⟨sFin.card, fun k ↦ (e.symm k).1,
    fun k ↦ hsΔ (hs_fin.mem_toFinset.mp (e.symm k).2), fun α hα ↦ ?_⟩
  have hα' : α ∈ ⋃ β ∈ s, Metric.ball β (Real.sqrt ε) := hcov hα
  rw [Set.mem_iUnion₂] at hα'
  obtain ⟨β : EuclideanSpace ℝ (Fin g), hβ, hdist⟩ := hα'
  let βSub : sFin := ⟨β, hs_fin.mem_toFinset.mpr hβ⟩
  refine ⟨e βSub, ?_⟩
  have hsymm : e.symm (e βSub) = βSub := e.symm_apply_apply βSub
  dsimp only
  rw [hsymm]
  have hle : ‖α - β‖ ≤ Real.sqrt ε := (dist_eq_norm α β ▸ Metric.mem_ball.mp hdist).le
  have hsq : ‖α - β‖ ^ 2 ≤ Real.sqrt ε ^ 2 := pow_le_pow_left₀ (norm_nonneg (α - β)) hle 2
  rwa [Real.sq_sqrt hε.le] at hsq

/-- Lipschitz `ε`-net transfer (`arXiv:2111.02141v1`, Section 2.4.2): if `{αNet k}_{k : Fin p}` is
an `ε_Δ`-net for `Δ`, `sig : EuclideanSpace ℝ (Fin g) → L²(μ, ℝ^m)` satisfies
`‖sig α - sig β‖ ^ 2 ≤ lam * ‖α - β‖ ^ 2` with `0 ≤ lam`, and `lam * ε_Δ ≤ ε_X`, then
`fun k ↦ sig (αNet k)` is an `ε_X`-net for `sig '' Δ`. -/
theorem isSquaredL2Net_image_of_lipschitz {g p : ℕ}
    {Δ : Set (EuclideanSpace ℝ (Fin g))}
    {αNet : Fin p → EuclideanSpace ℝ (Fin g)}
    {εΔ εX lam : ℝ}
    (hnet : IsSquaredEuclideanNet εΔ Δ αNet)
    (sig : EuclideanSpace ℝ (Fin g) → Lp (EuclideanSpace ℝ m) 2 μ)
    (hlip : ∀ α ∈ Δ, ∀ k : Fin p, ‖sig α - sig (αNet k)‖ ^ 2 ≤ lam * ‖α - αNet k‖ ^ 2)
    (hlam : 0 ≤ lam)
    (hrad : lam * εΔ ≤ εX) :
    IsSquaredL2Net μ εX (sig '' Δ) (fun k ↦ sig (αNet k)) := by
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨k, hk⟩ := hnet α hα
  refine ⟨k, ?_⟩
  exact (hlip α hα k).trans ((mul_le_mul_of_nonneg_left hk hlam).trans hrad)

end OperatorAndNetChoices

/-! ### Finite-sequence window-shift operators and sample covariance estimation (Section 3) -/

section ApplicationModel

/-- Clamped causal window-shift index from Section 3 (`arXiv:2111.02141v1`, Eq. (38)):
for `p ≥ 1`, `j : Fin p`, and `i : Fin N`, returns `0` when `i.val < p - 1`, and
`i.val - (p - 1 - j.val)` when `p - 1 ≤ i.val`. -/
@[expose]
def windowShiftIdx (N p : ℕ) [NeZero N] (j : Fin p) (i : Fin N) : Fin N :=
  if i.val < p - 1 then
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  else
    ⟨i.val - (p - 1 - j.val), lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

/-- Evaluation of `windowShiftIdx` in the boundary regime `i.val < p - 1`. -/
theorem windowShiftIdx_of_lt {N p : ℕ} [NeZero N] (j : Fin p) {i : Fin N} (hi : i.val < p - 1) :
    (windowShiftIdx N p j i).val = 0 := by
  simp [windowShiftIdx, hi]

/-- Evaluation of `windowShiftIdx` in the interior regime `p - 1 ≤ i.val`. -/
theorem windowShiftIdx_of_ge {N p : ℕ} [NeZero N] (j : Fin p) {i : Fin N} (hi : p - 1 ≤ i.val) :
    (windowShiftIdx N p j i).val = i.val - (p - 1 - j.val) := by
  have hnot : ¬ i.val < p - 1 := not_lt.mpr hi
  simp [windowShiftIdx, hnot]

/-- Window-shifted signal `V_{j,i} = Y_{windowShiftIdx N p j i}` for a discrete-time signal
sequence `Y : Fin N → L²(μ, ℝ^n)` (`arXiv:2111.02141v1`, Section 3.1). -/
@[expose]
def windowShiftSignal {Ω n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype n]
    {N p : ℕ} [NeZero N] (Y : Fin N → Lp (EuclideanSpace ℝ n) 2 μ)
    (j : Fin p) (i : Fin N) : Lp (EuclideanSpace ℝ n) 2 μ :=
  Y (windowShiftIdx N p j i)

/-- Maximum-likelihood sample covariance matrix `(N : ℝ)⁻¹ • (X * Yᵀ)` from `N` sample
realizations `X : Matrix m (Fin N) ℝ` and `Y : Matrix n (Fin N) ℝ` (`arXiv:2111.02141v1`,
Section 3.1). -/
@[expose]
def sampleCovMat {m n : Type*} {N : ℕ}
    (X : Matrix m (Fin N) ℝ) (Y : Matrix n (Fin N) ℝ) : Matrix m n ℝ :=
  (N : ℝ)⁻¹ • (X * Yᵀ)

/-- Definitional characterization of `sampleCovMat`. -/
theorem sampleCovMat_def {m n : Type*} {N : ℕ}
    (X : Matrix m (Fin N) ℝ) (Y : Matrix n (Fin N) ℝ) :
    sampleCovMat X Y = (N : ℝ)⁻¹ • (X * Yᵀ) := rfl

/-- Exact equality between the empirical sample covariance matrix `sampleCovMat X Y` and the
population cross-moment matrix
`crossMoment (empiricalMeasure N) (sampleSignalLp X) (sampleSignalLp Y)`. -/
theorem sampleCovMat_eq_crossMoment {m n : Type*} [Fintype m] [Fintype n] {N : ℕ}
    (X : Matrix m (Fin N) ℝ) (Y : Matrix n (Fin N) ℝ) :
    sampleCovMat X Y =
      crossMoment (empiricalMeasure N) (sampleSignalLp X) (sampleSignalLp Y) :=
  (crossMoment_sampleSignalLp X Y).symm

end ApplicationModel

end Papers.arxiv_2111_02141
