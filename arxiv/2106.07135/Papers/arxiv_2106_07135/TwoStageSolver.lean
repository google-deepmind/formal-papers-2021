module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoqi Yang, Navjot Singh, Cao Xiao, Cheng
   Qian, Edgar Solomonik, Jimeng Sun, "MTC: Multiresolution Tensor Completion from Partial and
   Coarse Observations", arXiv:2106.07135 (v1), https://arxiv.org/abs/2106.07135. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07135.Multiresolution
public import Papers.arxiv_2106_07135.Optimization
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Monoid

/-!
# Two-Stage Multigrid Solver, Recursive MTC Algorithm, and Rank-2 Benchmark

This module formalizes Stage 1 (Jacobi and weighted Jacobi iterative smoothing) and Stage 2
(Cholesky triangular factorization and back-substitution) of the Coupled-ALS solver in
`arXiv:2106.07135v2`, assembles the concrete Stage 1 and Stage 2 five-factor sweeps, the
two-stage single-resolution Coupled-ALS optimizer, and the end-to-end recursive multiresolution
tensor completion (`MTC`) algorithm, and verifies an explicit rank-`2` `4 × 4 × 3` benchmark.

## Main declarations

* `Papers.arxiv_2106_07135.offDiagPart`, `Papers.arxiv_2106_07135.diagPart_add_offDiagPart`,
  `Papers.arxiv_2106_07135.diagPart_add_offDiagPart_mul_eq_iff`,
  `Papers.arxiv_2106_07135.jacobiMatStep`, `Papers.arxiv_2106_07135.jacobiMatStep_fixed_iff`,
  `Papers.arxiv_2106_07135.jacobiMatStep_iterate_sub_inv_mul`: matrix splitting and Jacobi
  iteration step for `A * X = B`.
* `Papers.arxiv_2106_07135.weightedJacobiMatStep`,
  `Papers.arxiv_2106_07135.weightedJacobiMatStep_eq`,
  `Papers.arxiv_2106_07135.weightedJacobiMatStep_fixed_iff`,
  `Papers.arxiv_2106_07135.weightedJacobiMatStep_iterate_sub_inv_mul`,
  `Papers.arxiv_2106_07135.tendsto_jacobiMatStep_of_spectralRadius_lt_one`,
  `Papers.arxiv_2106_07135.im_eq_zero_and_re_mem_spectrum_of_mem_spectrum_jacobi`,
  `Papers.arxiv_2106_07135.spectralRadius_diagPart_inv_mul_offDiagPart_lt_one_iff`,
  `Papers.arxiv_2106_07135.tendsto_weightedJacobiMatStep_of_spectralRadius_lt_one`,
  `Papers.arxiv_2106_07135.exists_pos_weightedJacobi_spectralRadius_lt_one`,
  `Papers.arxiv_2106_07135.tendsto_weightedJacobiMatStep_of_posDef`: spectral-radius
  convergence of Jacobi and weighted Jacobi, real-eigenvalue localization on `(-1, 1)`, and
  guaranteed positive-definite step-size intervals.
* `Papers.arxiv_2106_07135.choleskyLowerOfPosDef`,
  `Papers.arxiv_2106_07135.choleskyLowerOfPosDef_mul_transpose`,
  `Papers.arxiv_2106_07135.cholesky_triangular_solve_iff`,
  `Papers.arxiv_2106_07135.stage1JacobiSolve`,
  `Papers.arxiv_2106_07135.stage1JacobiSolve_eq_of_mul_transpose_eq`,
  `Papers.arxiv_2106_07135.choleskySolve`,
  `Papers.arxiv_2106_07135.mul_choleskySolve_transpose`,
  `Papers.arxiv_2106_07135.tendsto_stage1JacobiSolve_choleskySolve`,
  `Papers.arxiv_2106_07135.choleskySolve_isGlobalMin_coupledLoss_U`,
  `Papers.arxiv_2106_07135.choleskySolve_isGlobalMin_coupledLoss_V`,
  `Papers.arxiv_2106_07135.choleskySolve_isGlobalMin_coupledLoss_W`,
  `Papers.arxiv_2106_07135.choleskySolve_isGlobalMin_coupledLoss_Q₁`: Stage 1 weighted Jacobi
  factor smoother, Stage 2 Cholesky factor solver, asymptotic Stage 1-to-Stage 2 convergence, and
  global-minimum optimality across all four unconstrained factor subproblems.
* `Papers.arxiv_2106_07135.stage1CoupledSweep`, `Papers.arxiv_2106_07135.stage2CoupledSweep`,
  `Papers.arxiv_2106_07135.exactCholeskyUnconstrainedSweep`,
  `Papers.arxiv_2106_07135.coupledLoss_exactCholeskyUnconstrainedSweep_le`,
  `Papers.arxiv_2106_07135.twoStageCoupledALS`,
  `Papers.arxiv_2106_07135.isKnownAggConsistent_twoStageCoupledALS`,
  `Papers.arxiv_2106_07135.isKnownAggConsistent_twoStageCoupledALS_of_pos`,
  `Papers.arxiv_2106_07135.mtcSolve`, `Papers.arxiv_2106_07135.isKnownAggConsistent_mtcSolve`,
  `Papers.arxiv_2106_07135.stage1CoupledSweep_zero_eq_self`: concrete Stage 1 and Stage 2
  Coupled-ALS sweeps, undamped Cholesky sweep descent, two-stage Coupled-ALS optimizer, recursive
  multiresolution `mtcSolve` hierarchy, and unconditional known-aggregation consistency.
* `Papers.arxiv_2106_07135.exists_rankTwo_coupledCompletion_benchmark`: explicit `4 × 4 × 3`
  rank-`2` joint non-vacuity and exact-recovery witness.

## Source correspondence

Corresponds to the compiled LaTeX source of `arXiv:2106.07135v2`:
* `problem.tex` §3.4.2 Fig. 1 (``) & `method.tex` §4.1 Steps (1)–(4):
  `mtcSolve`, `mtcSolve_zero`, `mtcSolve_succ`, `isKnownAggConsistent_mtcSolve`.
* `multigrid.tex` §5.2.1–§5.2.3, `experiment.tex` §6.2.1 & §6.2.3, and `appendix.tex` §B
  Eqs. (31)–(35) (``, ``, ``,
  ``):
  `offDiagPart`, `diagPart_add_offDiagPart`, `diagPart_add_offDiagPart_mul_eq_iff`,
  `jacobiMatStep`, `jacobiMatStep_fixed_iff`, `jacobiMatStep_iterate_sub_inv_mul`,
  `weightedJacobiMatStep`, `weightedJacobiMatStep_eq`, `weightedJacobiMatStep_fixed_iff`,
  `weightedJacobiMatStep_iterate_sub_inv_mul`, `tendsto_jacobiMatStep_of_spectralRadius_lt_one`,
  `im_eq_zero_and_re_mem_spectrum_of_mem_spectrum_jacobi`,
  `spectralRadius_diagPart_inv_mul_offDiagPart_lt_one_iff`,
  `tendsto_weightedJacobiMatStep_of_spectralRadius_lt_one`,
  `exists_pos_weightedJacobi_spectralRadius_lt_one`, `tendsto_weightedJacobiMatStep_of_posDef`,
  `choleskyLowerOfPosDef`, `choleskyLowerOfPosDef_mul_transpose`,
  `cholesky_triangular_solve_iff`, `stage1JacobiSolve`,
  `stage1JacobiSolve_eq_of_mul_transpose_eq`, `choleskySolve`, `mul_choleskySolve_transpose`,
  `tendsto_stage1JacobiSolve_choleskySolve`, `choleskySolve_isGlobalMin_coupledLoss_U`,
  `choleskySolve_isGlobalMin_coupledLoss_V`, `choleskySolve_isGlobalMin_coupledLoss_W`,
  `choleskySolve_isGlobalMin_coupledLoss_Q₁`, `stage1CoupledSweep`,
  `isKnownAggConsistent_stage1CoupledSweep`, `stage2CoupledSweep`,
  `isKnownAggConsistent_stage2CoupledSweep`, `exactCholeskyUnconstrainedSweep`,
  `coupledLoss_exactCholeskyUnconstrainedSweep_le`, `twoStageCoupledALS`,
  `isKnownAggConsistent_twoStageCoupledALS`, `isKnownAggConsistent_twoStageCoupledALS_of_pos`,
  `stage1CoupledSweep_zero_eq_self`.
* `appendix.tex` §C.4: `exists_rankTwo_coupledCompletion_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07135

open Filter
open scoped Matrix Topology Matrix.Norms.L2Operator NNReal ENNReal

/-! ### 1. Matrix splitting, Jacobi, and weighted Jacobi convergence -/

section JacobiAndWeightedJacobi
variable {R I₁ : ℕ}

/-- Off-diagonal part `A - A.diagPart` of a square matrix `A`. -/
def offDiagPart (A : Matrix (Fin R) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ := A - A.diagPart

/-- Definitional expansion of `offDiagPart`. -/
theorem offDiagPart_def (A : Matrix (Fin R) (Fin R) ℝ) : offDiagPart A = A - A.diagPart := rfl

/-- Entrywise evaluation of `offDiagPart A`. -/
@[simp, grind =] theorem offDiagPart_apply (A : Matrix (Fin R) (Fin R) ℝ) (i j : Fin R) :
    offDiagPart A i j = A i j - A.diagPart i j := rfl

/-- Splitting identity `A.diagPart + offDiagPart A = A`. -/
theorem diagPart_add_offDiagPart (A : Matrix (Fin R) (Fin R) ℝ) :
    A.diagPart + offDiagPart A = A := add_sub_cancel _ _

/-- Matrix-splitting equivalence `(A.diagPart + offDiagPart A) * X = B ↔`
`A.diagPart * X = B - offDiagPart A * X`. -/
theorem diagPart_add_offDiagPart_mul_eq_iff (A : Matrix (Fin R) (Fin R) ℝ)
    (X B : Matrix (Fin R) (Fin I₁) ℝ) :
    (A.diagPart + offDiagPart A) * X = B ↔ A.diagPart * X = B - offDiagPart A * X := by
  rw [Matrix.add_mul, eq_sub_iff_add_eq]

/-- Symmetry of `offDiagPart A` when `A` is symmetric. -/
theorem isSymm_offDiagPart {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.IsSymm) :
    (offDiagPart A).IsSymm := by
  have hAh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hDh : A.diagPart.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.diagPart_conjTranspose, hAh.eq]
  exact Matrix.isHermitian_iff_isSymm.mp (hAh.sub hDh)

/-- One Jacobi matrix iteration step `X ↦ D⁻¹ B - D⁻¹ R X` for `A * X = B`. -/
noncomputable def jacobiMatStep (A : Matrix (Fin R) (Fin R) ℝ)
    (B X : Matrix (Fin R) (Fin I₁) ℝ) : Matrix (Fin R) (Fin I₁) ℝ :=
  A.diagPart⁻¹ * B - A.diagPart⁻¹ * offDiagPart A * X

/-- Definitional expansion of `jacobiMatStep`. -/
theorem jacobiMatStep_def (A : Matrix (Fin R) (Fin R) ℝ) (B X : Matrix (Fin R) (Fin I₁) ℝ) :
    jacobiMatStep A B X = A.diagPart⁻¹ * B - A.diagPart⁻¹ * offDiagPart A * X := rfl

private lemma diagPart_inv_mul (A : Matrix (Fin R) (Fin R) ℝ) (hdiag : ∀ r, A r r ≠ 0) :
    A.diagPart⁻¹ * A.diagPart = 1 :=
  Matrix.nonsing_inv_mul A.diagPart
    (A.diagPart.isUnit_iff_isUnit_det.mp (Matrix.isUnit_diagPart_iff.mpr hdiag))

/-- Fixed points of `jacobiMatStep A B` coincide with solutions of `A * X = B`. -/
theorem jacobiMatStep_fixed_iff {A : Matrix (Fin R) (Fin R) ℝ} (hdiag : ∀ r, A r r ≠ 0)
    (B X : Matrix (Fin R) (Fin I₁) ℝ) :
    jacobiMatStep A B X = X ↔ A * X = B := by
  have hD : IsUnit A.diagPart := Matrix.isUnit_diagPart_iff.mpr hdiag
  have hDdet : IsUnit A.diagPart.det := A.diagPart.isUnit_iff_isUnit_det.mp hD
  constructor
  · intro hfix
    have hmul := congr_arg (A.diagPart * ·) hfix
    dsimp only [jacobiMatStep] at hmul
    rw [Matrix.mul_sub, ← Matrix.mul_assoc A.diagPart A.diagPart⁻¹ B,
      Matrix.mul_nonsing_inv _ hDdet, Matrix.one_mul,
      ← Matrix.mul_assoc A.diagPart (A.diagPart⁻¹ * offDiagPart A) X,
      ← Matrix.mul_assoc A.diagPart A.diagPart⁻¹ (offDiagPart A),
      Matrix.mul_nonsing_inv _ hDdet, Matrix.one_mul] at hmul
    rw [← diagPart_add_offDiagPart A, Matrix.add_mul, sub_eq_iff_eq_add.mp hmul, add_comm]
  · intro hAX
    rw [jacobiMatStep_def, ← hAX]
    have hsplit : A * X = A.diagPart * X + offDiagPart A * X := by
      have hadd := diagPart_add_offDiagPart A
      calc A * X = (A.diagPart + offDiagPart A) * X := by rw [hadd]
        _ = A.diagPart * X + offDiagPart A * X := Matrix.add_mul _ _ _
    rw [hsplit, Matrix.mul_add, ← Matrix.mul_assoc A.diagPart⁻¹ A.diagPart X,
      Matrix.nonsing_inv_mul _ hDdet, Matrix.one_mul,
      Matrix.mul_assoc A.diagPart⁻¹ (offDiagPart A) X, add_sub_cancel_right]

/-- Exact error recurrence for `k` steps of `jacobiMatStep A B`. -/
theorem jacobiMatStep_iterate_sub_inv_mul {A : Matrix (Fin R) (Fin R) ℝ}
    (hdiag : ∀ r, A r r ≠ 0) (hA : IsUnit A)
    (B X₀ : Matrix (Fin R) (Fin I₁) ℝ) (k : ℕ) :
    (jacobiMatStep A B)^[k] X₀ - A⁻¹ * B =
      (-(A.diagPart⁻¹ * offDiagPart A)) ^ k * (X₀ - A⁻¹ * B) := by
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hfix : jacobiMatStep A B (A⁻¹ * B) = A⁻¹ * B :=
    (jacobiMatStep_fixed_iff hdiag B (A⁻¹ * B)).mpr
      (by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul])
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Matrix.mul_assoc, ← ih]
    conv_lhs => rw [← hfix]
    rw [jacobiMatStep_def, jacobiMatStep_def, sub_sub_sub_cancel_left,
      Matrix.neg_mul, ← Matrix.mul_sub, ← Matrix.mul_neg, neg_sub]

/-- One weighted Jacobi step `(1 - w) • X + w • jacobiMatStep A B X`. -/
noncomputable def weightedJacobiMatStep (w : ℝ) (A : Matrix (Fin R) (Fin R) ℝ)
    (B X : Matrix (Fin R) (Fin I₁) ℝ) : Matrix (Fin R) (Fin I₁) ℝ :=
  (1 - w) • X + w • jacobiMatStep A B X

/-- Definitional expansion of `weightedJacobiMatStep`. -/
theorem weightedJacobiMatStep_def (w : ℝ) (A : Matrix (Fin R) (Fin R) ℝ)
    (B X : Matrix (Fin R) (Fin I₁) ℝ) :
    weightedJacobiMatStep w A B X = (1 - w) • X + w • jacobiMatStep A B X := rfl

/-- First-order momentum identity for weighted Jacobi:
`weightedJacobiMatStep w A B X = w • (A.diagPart⁻¹ * B) + (1 - w • (A.diagPart⁻¹ * A)) * X`. -/
theorem weightedJacobiMatStep_eq {w : ℝ} {A : Matrix (Fin R) (Fin R) ℝ}
    (hdiag : ∀ r, A r r ≠ 0) (B X : Matrix (Fin R) (Fin I₁) ℝ) :
    weightedJacobiMatStep w A B X =
      w • (A.diagPart⁻¹ * B) + (1 - w • (A.diagPart⁻¹ * A)) * X := by
  have hD_inv : A.diagPart⁻¹ * offDiagPart A = A.diagPart⁻¹ * A - 1 := by
    rw [offDiagPart_def, Matrix.mul_sub, diagPart_inv_mul A hdiag]
  rw [weightedJacobiMatStep_def, jacobiMatStep_def, Matrix.mul_assoc A.diagPart⁻¹ (offDiagPart A) X,
    ← Matrix.mul_assoc A.diagPart⁻¹ (offDiagPart A) X, hD_inv, Matrix.sub_mul, Matrix.one_mul,
    smul_sub, smul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_smul, one_smul]
  abel

/-- Fixed points of `weightedJacobiMatStep w A B` (for `w ≠ 0`) coincide with solutions of
`A * X = B`. -/
theorem weightedJacobiMatStep_fixed_iff {w : ℝ} (hw : w ≠ 0) {A : Matrix (Fin R) (Fin R) ℝ}
    (hdiag : ∀ r, A r r ≠ 0) (B X : Matrix (Fin R) (Fin I₁) ℝ) :
    weightedJacobiMatStep w A B X = X ↔ A * X = B := by
  rw [weightedJacobiMatStep_def, ← jacobiMatStep_fixed_iff hdiag B X]
  have hlin : (1 - w) • X + w • jacobiMatStep A B X = X ↔
      w • (jacobiMatStep A B X - X) = 0 := by
    constructor
    · intro h
      have h1 : w • (jacobiMatStep A B X - X) =
          ((1 - w) • X + w • jacobiMatStep A B X) - X := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [h1, h, sub_self]
    · intro h
      have h1 : (1 - w) • X + w • jacobiMatStep A B X - X =
          w • (jacobiMatStep A B X - X) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      exact sub_eq_zero.mp (h1.trans h)
  rw [hlin, smul_eq_zero, or_iff_right hw, sub_eq_zero]

/-- Exact error recurrence for `k` steps of `weightedJacobiMatStep w A B`. -/
theorem weightedJacobiMatStep_iterate_sub_inv_mul (w : ℝ) {A : Matrix (Fin R) (Fin R) ℝ}
    (hdiag : ∀ r, A r r ≠ 0) (hA : IsUnit A)
    (B X₀ : Matrix (Fin R) (Fin I₁) ℝ) (k : ℕ) :
    (weightedJacobiMatStep w A B)^[k] X₀ - A⁻¹ * B =
      (1 - w • (A.diagPart⁻¹ * A)) ^ k * (X₀ - A⁻¹ * B) := by
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hfix : weightedJacobiMatStep w A B (A⁻¹ * B) = A⁻¹ * B := by
    rw [weightedJacobiMatStep_eq hdiag, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_assoc (A.diagPart⁻¹) A (A⁻¹ * B), ← Matrix.mul_assoc A A⁻¹ B,
      Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul]
    abel
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Matrix.mul_assoc, ← ih]
    conv_lhs => rw [← hfix]
    rw [weightedJacobiMatStep_eq hdiag, weightedJacobiMatStep_eq hdiag, add_sub_add_left_eq_sub,
      ← Matrix.mul_sub]

private lemma tendsto_matrix_map_ofReal_zero {R₁ : ℕ} {T : Matrix (Fin R₁) (Fin R₁) ℝ}
    (hT : Tendsto (fun k : ℕ ↦ (T.map Complex.ofReal) ^ k) atTop (nhds 0)) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) := by
  have hre : Tendsto (fun k : ℕ ↦ (T ^ k).map Complex.ofReal) atTop (nhds 0) := by
    have hmap : ∀ k : ℕ, (T ^ k).map Complex.ofReal = (T.map Complex.ofReal) ^ k := fun k ↦ by
      induction k with
      | zero => ext i j; by_cases hij : i = j <;> simp [hij]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext i j; simp [Matrix.mul_apply]
    simpa [hmap] using hT
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcoord := ((continuous_apply j).comp (continuous_apply i)).tendsto 0 |>.comp hre
  have hre_coord := Complex.continuous_re.tendsto 0 |>.comp hcoord
  have hre_coord' : Tendsto (fun k : ℕ ↦ (((T ^ k).map Complex.ofReal) i j).re) atTop (nhds 0) :=
    hre_coord
  have hfn : (fun k : ℕ ↦ (T ^ k) i j) = (fun k : ℕ ↦ (((T ^ k).map Complex.ofReal) i j).re) :=
    funext fun k ↦ by simp [Matrix.map_apply]
  exact hfn ▸ hre_coord'

private lemma tendsto_mul_const_atTop {R₁ I₁ : ℕ} {M : ℕ → Matrix (Fin R₁) (Fin R₁) ℝ}
    (hM : Tendsto M atTop (nhds 0)) (C : Matrix (Fin R₁) (Fin I₁) ℝ) :
    Tendsto (fun k ↦ M k * C) atTop (nhds 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcont : Continuous (fun A : Matrix (Fin R₁) (Fin R₁) ℝ ↦ ∑ r : Fin R₁, A i r * C r j) := by
    fun_prop
  have h0 : (∑ r : Fin R₁, (0 : Matrix (Fin R₁) (Fin R₁) ℝ) i r * C r j) = 0 := by simp
  have ht : Tendsto (fun k ↦ ∑ r : Fin R₁, M k i r * C r j) atTop (nhds 0) := by
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hM
  simpa only [Matrix.mul_apply, Matrix.zero_apply] using ht

private lemma matrix_complex_nonempty_spectrum {R₁ : ℕ} (hR : 0 < R₁)
    (M : Matrix (Fin R₁) (Fin R₁) ℂ) : (spectrum ℂ M).Nonempty := by
  have : Nonempty (Fin R₁) := ⟨⟨0, hR⟩⟩
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    simp [hR.ne']
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits M.charpoly).exists_eval_eq_zero hdeg
  exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩

/-- **Jacobi spectral-radius convergence theorem**: if `∀ r, A r r ≠ 0`, `IsUnit A`, and
`spectralRadius ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) < 1`, then `jacobiMatStep A B`
converges to `A⁻¹ * B` from every starting matrix `X₀`. -/
theorem tendsto_jacobiMatStep_of_spectralRadius_lt_one {A : Matrix (Fin R) (Fin R) ℝ}
    (hdiag : ∀ r, A r r ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) < 1)
    (B X₀ : Matrix (Fin R) (Fin I₁) ℝ) :
    Tendsto (fun k : ℕ ↦ (jacobiMatStep A B)^[k] X₀) atTop (nhds (A⁻¹ * B)) := by
  have hneg_rho : spectralRadius ℂ ((-(A.diagPart⁻¹ * offDiagPart A)).map Complex.ofReal) < 1 := by
    have hmap : (-(A.diagPart⁻¹ * offDiagPart A)).map Complex.ofReal =
        -((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) := by ext; simp
    have hneg_spec : ∀ z ∈ spectrum ℂ (-((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal)),
        -z ∈ spectrum ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) := fun z hz ↦ by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
      have heq : (-z) • (1 : Matrix (Fin R) (Fin R) ℂ) -
          (A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal =
          -(z • (1 : Matrix (Fin R) (Fin R) ℂ) -
            (-(A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal)) := by
        rw [neg_smul, sub_neg_eq_add]; abel
      rwa [heq, IsUnit.neg_iff]
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [spectrum.SpectralRadius.of_subsingleton]
    · rw [hmap]
      refine spectrum.spectralRadius_lt_of_forall_lt_of_nonempty
        (matrix_complex_nonempty_spectrum hR _) fun z hz ↦ ?_
      have hle : (‖-z‖₊ : ℝ≥0∞) ≤
          spectralRadius ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ℝ≥0∞)) (-z) (hneg_spec z hz)
      rw [← nnNorm_neg]
      exact ENNReal.coe_lt_one_iff.mp (hle.trans_lt hrho)
  have hpowC := (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr hneg_rho
  have hpowR := tendsto_matrix_map_ofReal_zero hpowC
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [jacobiMatStep_iterate_sub_inv_mul hdiag hA B X₀]
  exact tendsto_mul_const_atTop hpowR (X₀ - A⁻¹ * B)

private noncomputable def sqrtDiag (A : Matrix (Fin R) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.diagonal fun r ↦ Real.sqrt (A r r)

private noncomputable def invSqrtDiag (A : Matrix (Fin R) (Fin R) ℝ) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.diagonal fun r ↦ (Real.sqrt (A r r))⁻¹

private lemma invSqrtDiag_mul_sqrtDiag {A : Matrix (Fin R) (Fin R) ℝ} (hpos : ∀ r, 0 < A r r) :
    invSqrtDiag A * sqrtDiag A = 1 := by
  rw [invSqrtDiag, sqrtDiag, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [(Real.sqrt_pos.mpr (hpos i)).ne']
  · simp [hij]

private lemma sqrtDiag_mul_invSqrtDiag {A : Matrix (Fin R) (Fin R) ℝ} (hpos : ∀ r, 0 < A r r) :
    sqrtDiag A * invSqrtDiag A = 1 := by
  rw [sqrtDiag, invSqrtDiag, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [(Real.sqrt_pos.mpr (hpos i)).ne']
  · simp [hij]

private lemma invSqrtDiag_mul_invSqrtDiag {A : Matrix (Fin R) (Fin R) ℝ} (hpos : ∀ r, 0 < A r r) :
    invSqrtDiag A * invSqrtDiag A = A.diagPart⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [Matrix.diagPart_def, invSqrtDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij
    have hs : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    calc A i i * ((Real.sqrt (A i i))⁻¹ * (Real.sqrt (A i i))⁻¹)
        = (Real.sqrt (A i i) * Real.sqrt (A i i)) *
            ((Real.sqrt (A i i))⁻¹ * (Real.sqrt (A i i))⁻¹) := by
          rw [Real.mul_self_sqrt (hpos i).le]
      _ = 1 := by field_simp
  · simp [hij]

private lemma isUnit_invSqrtDiag {A : Matrix (Fin R) (Fin R) ℝ} (hpos : ∀ r, 0 < A r r) :
    IsUnit (invSqrtDiag A) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [invSqrtDiag, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro r _; exact inv_ne_zero (Real.sqrt_pos.mpr (hpos r)).ne'

private lemma jacobi_conj_eq_symm {A : Matrix (Fin R) (Fin R) ℝ} (hpos : ∀ r, 0 < A r r) :
    A.diagPart⁻¹ * offDiagPart A =
      invSqrtDiag A * (invSqrtDiag A * offDiagPart A * invSqrtDiag A) * sqrtDiag A := by
  calc A.diagPart⁻¹ * offDiagPart A
      = (invSqrtDiag A * invSqrtDiag A) * offDiagPart A * (invSqrtDiag A * sqrtDiag A) := by
        rw [invSqrtDiag_mul_invSqrtDiag hpos, invSqrtDiag_mul_sqrtDiag hpos, Matrix.mul_one]
    _ = invSqrtDiag A * (invSqrtDiag A * offDiagPart A * invSqrtDiag A) * sqrtDiag A := by
        simp only [Matrix.mul_assoc]

private lemma diagPart_inv_mul_conj_eq_symm {A : Matrix (Fin R) (Fin R) ℝ}
    (hpos : ∀ r, 0 < A r r) :
    A.diagPart⁻¹ * A = invSqrtDiag A * (invSqrtDiag A * A * invSqrtDiag A) * sqrtDiag A := by
  calc A.diagPart⁻¹ * A
      = (invSqrtDiag A * invSqrtDiag A) * A * (invSqrtDiag A * sqrtDiag A) := by
        rw [invSqrtDiag_mul_invSqrtDiag hpos, invSqrtDiag_mul_sqrtDiag hpos, Matrix.mul_one]
    _ = invSqrtDiag A * (invSqrtDiag A * A * invSqrtDiag A) * sqrtDiag A := by
        simp only [Matrix.mul_assoc]

private lemma isUnit_conj_iff_of_mul_eq_one {α : Type*} [Ring α] (M U Uinv : α)
    (hU : Uinv * U = 1) (hU' : U * Uinv = 1) :
    IsUnit (Uinv * M * U) ↔ IsUnit M := by
  let u : αˣ := ⟨U, Uinv, hU', hU⟩
  have h1 : (Uinv * M * U) = (↑u⁻¹ : α) * M * (↑u : α) := rfl
  rw [h1]
  refine ⟨fun h ↦ ?_, fun h ↦ (u⁻¹.isUnit.mul h).mul u.isUnit⟩
  have hmul : IsUnit ((↑u : α) * ((↑u⁻¹ : α) * M * (↑u : α)) * (↑u⁻¹ : α)) :=
    (u.isUnit.mul h).mul u⁻¹.isUnit
  simpa only [Units.val_inv_eq_inv_val, mul_assoc, Units.mul_inv, mul_one,
    ← mul_assoc (↑u : α) (↑u⁻¹ : α) M, Units.inv_mul, one_mul] using hmul

private lemma matrix_map_ofReal_one {R₁ : ℕ} :
    ((1 : Matrix (Fin R₁) (Fin R₁) ℝ).map Complex.ofReal) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma spectrum_conj_ofReal_eq {R₁ : ℕ} (M U Uinv : Matrix (Fin R₁) (Fin R₁) ℝ)
    (hU : Uinv * U = 1) (hU' : U * Uinv = 1) :
    spectrum ℂ ((Uinv * M * U).map Complex.ofReal) = spectrum ℂ (M.map Complex.ofReal) := by
  let UC := U.map Complex.ofReal
  let UinvC := Uinv.map Complex.ofReal
  have hC1 : UinvC * UC = 1 := by
    have hmap : UinvC * UC = (Uinv * U).map Complex.ofReal := by
      ext i j; simp [UinvC, UC, Matrix.mul_apply]
    rw [hmap, hU, matrix_map_ofReal_one]
  have hC2 : UC * UinvC = 1 := by
    have hmap : UC * UinvC = (U * Uinv).map Complex.ofReal := by
      ext i j; simp [UinvC, UC, Matrix.mul_apply]
    rw [hmap, hU', matrix_map_ofReal_one]
  have hmapM : (Uinv * M * U).map Complex.ofReal = UinvC * M.map Complex.ofReal * UC := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, UinvC, UC, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, hmapM, Algebra.algebraMap_eq_smul_one]
  have hsub : z • (1 : Matrix (Fin R₁) (Fin R₁) ℂ) - UinvC * M.map Complex.ofReal * UC =
      UinvC * (z • (1 : Matrix (Fin R₁) (Fin R₁) ℂ) - M.map Complex.ofReal) * UC := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hZ : UinvC * (z • (1 : Matrix (Fin R₁) (Fin R₁) ℂ)) * UC =
        z • (1 : Matrix (Fin R₁) (Fin R₁) ℂ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hC1]
    rw [hZ]
  rw [hsub, not_iff_not]
  exact isUnit_conj_iff_of_mul_eq_one _ UC UinvC hC1 hC2

private lemma spectrum_real_conj_eq {R₁ : ℕ} (M U Uinv : Matrix (Fin R₁) (Fin R₁) ℝ)
    (hU : Uinv * U = 1) (hU' : U * Uinv = 1) :
    spectrum ℝ (Uinv * M * U) = spectrum ℝ M := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hsub : z • (1 : Matrix (Fin R₁) (Fin R₁) ℝ) - Uinv * M * U =
      Uinv * (z • (1 : Matrix (Fin R₁) (Fin R₁) ℝ) - M) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hZ : Uinv * (z • (1 : Matrix (Fin R₁) (Fin R₁) ℝ)) * U =
        z • (1 : Matrix (Fin R₁) (Fin R₁) ℝ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    rw [hZ]
  rw [hsub, not_iff_not]
  exact isUnit_conj_iff_of_mul_eq_one _ U Uinv hU hU'

private lemma map_ofReal_det {R₁ : ℕ} (M : Matrix (Fin R₁) (Fin R₁) ℝ) :
    (M.map Complex.ofReal).det = (M.det : ℂ) := by
  have h1 : M.map Complex.ofReal = RingHom.mapMatrix Complex.ofRealHom M := rfl
  rw [h1, ← RingHom.map_det Complex.ofRealHom M]
  rfl

/-- **Real-eigenvalue property for symmetric Jacobi iteration matrices**: when `A` is symmetric with
strictly positive diagonal, every complex eigenvalue of `(A.diagPart⁻¹ * offDiagPart A)` is real
and lies in `spectrum ℝ (A.diagPart⁻¹ * offDiagPart A)`. -/
theorem im_eq_zero_and_re_mem_spectrum_of_mem_spectrum_jacobi {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.IsSymm) (hpos : ∀ r, 0 < A r r) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal)) :
    z.im = 0 ∧ z.re ∈ spectrum ℝ (A.diagPart⁻¹ * offDiagPart A) := by
  let S : Matrix (Fin R) (Fin R) ℝ := invSqrtDiag A * offDiagPart A * invSqrtDiag A
  have hS_symm : S.IsSymm := by
    have hD_symm : (invSqrtDiag A).IsSymm := Matrix.isSymm_diagonal _
    change Sᵀ = S
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hD_symm.eq, (isSymm_offDiagPart hA).eq,
      Matrix.mul_assoc]
  have hS_herm : (S.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hS_symm.apply j i]
  have hspecC : spectrum ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) =
      spectrum ℂ (S.map Complex.ofReal) := by
    rw [jacobi_conj_eq_symm hpos]
    exact spectrum_conj_ofReal_eq S (sqrtDiag A) (invSqrtDiag A)
      (invSqrtDiag_mul_sqrtDiag hpos) (sqrtDiag_mul_invSqrtDiag hpos)
  rw [hspecC, hS_herm.spectrum_eq_image_range] at hz
  rcases hz with ⟨r, hr⟩
  have hre : z = ((r : ℝ) : ℂ) := hr.2.symm
  refine ⟨by rw [hre]; simp, ?_⟩
  have hmemS : z.re ∈ spectrum ℝ S := by
    rw [hre, Complex.ofReal_re]
    have hmemC : (r : ℂ) ∈ spectrum ℂ (S.map Complex.ofReal) := by
      rw [hS_herm.spectrum_eq_image_range]; exact ⟨r, hr.1, rfl⟩
    have hspec_pre : spectrum ℝ S = Complex.ofReal ⁻¹' spectrum ℂ (S.map Complex.ofReal) := by
      ext x
      simp only [Set.mem_preimage, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      have hmap : (((x : ℂ) • (1 : Matrix (Fin R) (Fin R) ℂ) - S.map Complex.ofReal)) =
          (x • (1 : Matrix (Fin R) (Fin R) ℝ) - S).map Complex.ofReal := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hmap, not_iff_not, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
        map_ofReal_det]
      simp [isUnit_iff_ne_zero]
    rw [hspec_pre]
    exact hmemC
  rw [jacobi_conj_eq_symm hpos,
    spectrum_real_conj_eq S (sqrtDiag A) (invSqrtDiag A)
      (invSqrtDiag_mul_sqrtDiag hpos) (sqrtDiag_mul_invSqrtDiag hpos)]
  exact hmemS

/-- **Exact spectral-radius interval characterization for symmetric Jacobi iteration**: when
`0 < R`, `A.IsSymm`, and `∀ r, 0 < A r r`,
`spectralRadius ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) < 1`
if and only if every real eigenvalue of `A.diagPart⁻¹ * offDiagPart A` lies in `(-1, 1)`. -/
theorem spectralRadius_diagPart_inv_mul_offDiagPart_lt_one_iff (hR : 0 < R)
    {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.IsSymm) (hpos : ∀ r, 0 < A r r) :
    spectralRadius ℂ ((A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal) < 1 ↔
      ∀ μ ∈ spectrum ℝ (A.diagPart⁻¹ * offDiagPart A), μ ∈ Set.Ioo (-1 : ℝ) 1 := by
  let JC := (A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal
  have hne : (spectrum ℂ JC).Nonempty := matrix_complex_nonempty_spectrum hR JC
  constructor
  · intro hrho μ hμ
    have hμC : (μ : ℂ) ∈ spectrum ℂ JC := by
      have hmap : (((μ : ℂ) • (1 : Matrix (Fin R) (Fin R) ℂ) - JC)) =
          (μ • (1 : Matrix (Fin R) (Fin R) ℝ) -
            A.diagPart⁻¹ * offDiagPart A).map Complex.ofReal := by
        ext i j; by_cases hij : i = j <;> simp [JC, hij]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hmap,
        Matrix.isUnit_iff_isUnit_det, map_ofReal_det]
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hμ
      simpa [isUnit_iff_ne_zero] using hμ
    have hle : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ JC := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ JC) ↦ (‖k‖₊ : ℝ≥0∞)) (μ : ℂ) hμC
    have hlt : ‖(μ : ℂ)‖ < 1 := ENNReal.coe_lt_one_iff.mp (hle.trans_lt hrho)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at hlt
    exact hlt
  · intro hall
    refine spectrum.spectralRadius_lt_of_forall_lt_of_nonempty hne fun z hz ↦ ?_
    have hre := im_eq_zero_and_re_mem_spectrum_of_mem_spectrum_jacobi hA hpos hz
    have hbox := hall z.re hre.2
    have hznorm : ‖z‖ = |z.re| := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hre.1
      conv_lhs => rw [hz_eq, Complex.norm_real, Real.norm_eq_abs]
    have hlt : ‖z‖ < 1 := by rw [hznorm, abs_lt]; exact hbox
    exact_mod_cast hlt

/-- **Weighted Jacobi spectral-radius convergence theorem**: if `∀ r, A r r ≠ 0`, `IsUnit A`, and
`spectralRadius ℂ ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) < 1`, then
`weightedJacobiMatStep w A B` converges to `A⁻¹ * B` from every `X₀`. -/
theorem tendsto_weightedJacobiMatStep_of_spectralRadius_lt_one (w : ℝ)
    {A : Matrix (Fin R) (Fin R) ℝ} (hdiag : ∀ r, A r r ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) < 1)
    (B X₀ : Matrix (Fin R) (Fin I₁) ℝ) :
    Tendsto (fun k : ℕ ↦ (weightedJacobiMatStep w A B)^[k] X₀) atTop (nhds (A⁻¹ * B)) := by
  have hpowC := (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr hrho
  have hpowR := tendsto_matrix_map_ofReal_zero hpowC
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [weightedJacobiMatStep_iterate_sub_inv_mul w hdiag hA B X₀]
  exact tendsto_mul_const_atTop hpowR (X₀ - A⁻¹ * B)

/-- **Guaranteed SPD step-size interval for weighted Jacobi**: for any positive-definite
matrix `A : Matrix (Fin R) (Fin R) ℝ`, there exists `w_max > 0` such that for every
`w ∈ Set.Ioo 0 w_max`, the complexified iteration matrix
`(1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal` has spectral radius strictly less than `1`. -/
theorem exists_pos_weightedJacobi_spectralRadius_lt_one {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.PosDef) :
    ∃ w_max : ℝ, 0 < w_max ∧ ∀ w ∈ Set.Ioo 0 w_max,
      spectralRadius ℂ ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) < 1 := by
  have hpos : ∀ r, 0 < A r r := fun _ ↦ hA.diag_pos
  let S : Matrix (Fin R) (Fin R) ℝ := invSqrtDiag A * A * invSqrtDiag A
  have hS_inj : Function.Injective (invSqrtDiag A).mulVec :=
    Matrix.mulVec_injective_of_isUnit (isUnit_invSqrtDiag hpos)
  have hS_posDef : S.PosDef := by
    have hD_symm : (invSqrtDiag A).IsSymm := Matrix.isSymm_diagonal _
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial, hD_symm.eq] using
      hA.conjTranspose_mul_mul_same hS_inj
  rcases isEmpty_or_nonempty (Fin R) with hE | hN
  · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
    simp [spectrum.SpectralRadius.of_subsingleton]
  · let eigs : Fin R → ℝ := hS_posDef.isHermitian.eigenvalues
    let μ := Finset.univ.inf' Finset.univ_nonempty eigs
    let L := Finset.univ.sup' Finset.univ_nonempty eigs
    have hμ : 0 < μ := by
      rw [Finset.lt_inf'_iff]; intro r _; exact hS_posDef.eigenvalues_pos r
    have hμL : μ ≤ L :=
      (Finset.inf'_le eigs (Finset.mem_univ (Classical.arbitrary (Fin R)))).trans
        (Finset.le_sup' eigs (Finset.mem_univ (Classical.arbitrary (Fin R))))
    have hspecS : spectrum ℝ S ⊆ Set.Icc μ L := fun x hx ↦ by
      rw [hS_posDef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨r, rfl⟩
      exact ⟨Finset.inf'_le eigs (Finset.mem_univ r), Finset.le_sup' eigs (Finset.mem_univ r)⟩
    have hL_pos : 0 < L := hμ.trans_le hμL
    refine ⟨2 / L, div_pos two_pos hL_pos, fun w hw ↦ ?_⟩
    have hnorm := (hS_posDef.l2_opNorm_one_sub_smul_lt_one (𝕜 := ℝ) hμ hμL hspecS hw).2.2
    have hconj : 1 - w • (A.diagPart⁻¹ * A) = invSqrtDiag A * (1 - w • S) * sqrtDiag A := by
      rw [diagPart_inv_mul_conj_eq_symm hpos, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        invSqrtDiag_mul_sqrtDiag hpos, Matrix.mul_smul, Matrix.smul_mul]
    have hpow_conj : ∀ k : ℕ, (1 - w • (A.diagPart⁻¹ * A)) ^ k =
        invSqrtDiag A * (1 - w • S) ^ k * sqrtDiag A := fun k ↦ by
      induction k with
      | zero => simp [invSqrtDiag_mul_sqrtDiag hpos]
      | succ k ih =>
        rw [pow_succ, ih, hconj]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sqrtDiag A) (invSqrtDiag A), sqrtDiag_mul_invSqrtDiag hpos,
          Matrix.one_mul, ← Matrix.mul_assoc ((1 - w • S) ^ k) (1 - w • S) (sqrtDiag A),
          ← pow_succ]
    have hpow_S : Tendsto (fun k : ℕ ↦ (1 - w • S) ^ k) atTop (nhds 0) := by
      rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm))
        (fun _ ↦ norm_nonneg _) (fun k ↦ norm_pow_le' _ (Nat.succ_pos k))
    have hpow_R : Tendsto (fun k : ℕ ↦ (1 - w • (A.diagPart⁻¹ * A)) ^ k) atTop (nhds 0) := by
      simp_rw [hpow_conj]
      have hleft : Tendsto (fun k : ℕ ↦ invSqrtDiag A * (1 - w • S) ^ k) atTop (nhds 0) := by
        have hcont : Continuous (fun M : Matrix (Fin R) (Fin R) ℝ ↦ invSqrtDiag A * M) := by
          refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
          simp only [Matrix.mul_apply]; fun_prop
        simpa [Function.comp_def] using (hcont.tendsto 0).comp hpow_S
      simpa [Matrix.mul_assoc] using tendsto_mul_const_atTop hleft (sqrtDiag A)
    have hpow_C : Tendsto (fun k : ℕ ↦ ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) ^ k)
        atTop (nhds 0) := by
      have hmap : ∀ k : ℕ, ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) ^ k =
          ((1 - w • (A.diagPart⁻¹ * A)) ^ k).map Complex.ofReal := fun k ↦ by
        induction k with
        | zero => ext i j; by_cases hij : i = j <;> simp [hij]
        | succ k ih =>
          rw [pow_succ, ih, pow_succ]
          ext i j; simp [Matrix.mul_apply]
      simp_rw [hmap]
      have hcont : Continuous (fun M : Matrix (Fin R) (Fin R) ℝ ↦ M.map Complex.ofReal) := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.map_apply]; fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hpow_R
    exact (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mp hpow_C

/-- **Weighted Jacobi convergence for arbitrary positive-definite matrices**: for every
`A.PosDef`, there exists `w_max > 0` such that for all `w ∈ Set.Ioo 0 w_max`, `B`, and `X₀`,
`(weightedJacobiMatStep w A B)^[k] X₀ → A⁻¹ * B`. -/
theorem tendsto_weightedJacobiMatStep_of_posDef {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    ∃ w_max : ℝ, 0 < w_max ∧ ∀ w ∈ Set.Ioo 0 w_max, ∀ B X₀ : Matrix (Fin R) (Fin I₁) ℝ,
      Tendsto (fun k : ℕ ↦ (weightedJacobiMatStep w A B)^[k] X₀) atTop (nhds (A⁻¹ * B)) := by
  obtain ⟨w_max, hw_pos, hw_spec⟩ := exists_pos_weightedJacobi_spectralRadius_lt_one hA
  exact ⟨w_max, hw_pos, fun w hw B X₀ ↦
    tendsto_weightedJacobiMatStep_of_spectralRadius_lt_one w (fun _ ↦ hA.diag_pos.ne') hA.isUnit
      (hw_spec w hw) B X₀⟩

end JacobiAndWeightedJacobi

/-! ### 2. Stage 2 Cholesky triangular solve and two-stage global optimality -/

section CholeskyAndTwoStageSolver
variable {I₁ I₂ I₃ J₁ J₂ R : ℕ}

/-- Lower-triangular Cholesky factor `L` of a real positive-definite matrix `A`, extracted from
`TauCeti.cholesky`. -/
noncomputable def choleskyLowerOfPosDef {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    Matrix (Fin R) (Fin R) ℝ :=
  (TauCeti.cholesky ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩).1

/-- Definitional expansion of `choleskyLowerOfPosDef`. -/
theorem choleskyLowerOfPosDef_def {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    choleskyLowerOfPosDef hA =
      (TauCeti.cholesky ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩).1 :=
  rfl

/-- `choleskyLowerOfPosDef hA` is lower triangular. -/
theorem choleskyLowerOfPosDef_isLowerTriangular {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    (choleskyLowerOfPosDef hA).IsLowerTriangular :=
  (TauCeti.cholesky ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩).2.1

/-- Every diagonal entry of `choleskyLowerOfPosDef hA` is strictly positive. -/
theorem choleskyLowerOfPosDef_diag_pos {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) (r : Fin R) :
    0 < choleskyLowerOfPosDef hA r r :=
  (TauCeti.cholesky ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩).2.2 r

/-- `choleskyLowerOfPosDef hA` is invertible. -/
theorem choleskyLowerOfPosDef_isUnit {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    IsUnit (choleskyLowerOfPosDef hA) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isLowerTriangular _ (choleskyLowerOfPosDef_isLowerTriangular hA)]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (choleskyLowerOfPosDef_diag_pos hA r).ne'

/-- The transpose `(choleskyLowerOfPosDef hA)ᵀ` is invertible. -/
theorem choleskyLowerOfPosDef_transpose_isUnit {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef) :
    IsUnit (choleskyLowerOfPosDef hA)ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (choleskyLowerOfPosDef_isUnit hA)

/-- Exact Cholesky factorization identity `L * Lᵀ = A` for `L = choleskyLowerOfPosDef hA`. -/
@[simp, grind =] theorem choleskyLowerOfPosDef_mul_transpose {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.PosDef) : choleskyLowerOfPosDef hA * (choleskyLowerOfPosDef hA)ᵀ = A :=
  TauCeti.cholesky_mul_transpose
    ⟨⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian⟩, hA⟩

/-- Forward/backward triangular Cholesky solve equivalence: solving `L * Y = B` and `Lᵀ * X = Y`
is equivalent to `(Y = L⁻¹ * B ∧ X = A⁻¹ * B)` (and implies `A * X = B`). -/
theorem cholesky_triangular_solve_iff {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef)
    (B Y X : Matrix (Fin R) (Fin I₁) ℝ) :
    (choleskyLowerOfPosDef hA * Y = B ∧ (choleskyLowerOfPosDef hA)ᵀ * X = Y) ↔
      (Y = (choleskyLowerOfPosDef hA)⁻¹ * B ∧ X = A⁻¹ * B) := by
  set L := choleskyLowerOfPosDef hA
  have hLdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp (choleskyLowerOfPosDef_isUnit hA)
  have hLtdet : IsUnit Lᵀ.det :=
    Lᵀ.isUnit_iff_isUnit_det.mp (choleskyLowerOfPosDef_transpose_isUnit hA)
  have hAinv : A⁻¹ = (Lᵀ)⁻¹ * L⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * ((Lᵀ)⁻¹ * L⁻¹)
        = (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) := by rw [choleskyLowerOfPosDef_mul_transpose hA]
      _ = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * L⁻¹ := by rw [Matrix.mul_nonsing_inv _ hLtdet, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hLdet
  constructor
  · rintro ⟨hLY, hLtX⟩
    have hY : Y = L⁻¹ * B := by
      rw [← hLY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mul]
    have hX : X = (Lᵀ)⁻¹ * Y := by
      rw [← hLtX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLtdet, Matrix.one_mul]
    refine ⟨hY, ?_⟩
    rw [hX, hY, ← Matrix.mul_assoc, ← hAinv]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul]
    · rw [hAinv, ← Matrix.mul_assoc Lᵀ, ← Matrix.mul_assoc Lᵀ,
        Matrix.mul_nonsing_inv _ hLtdet, Matrix.one_mul]

/-- If `(L * Y = B ∧ Lᵀ * X = Y)` for `L = choleskyLowerOfPosDef hA`, then `A * X = B`. -/
theorem mul_eq_of_cholesky_triangular_solve {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef)
    {B Y X : Matrix (Fin R) (Fin I₁) ℝ}
    (hsol : choleskyLowerOfPosDef hA * Y = B ∧ (choleskyLowerOfPosDef hA)ᵀ * X = Y) :
    A * X = B := by
  have hEq := ((cholesky_triangular_solve_iff hA B Y X).mp hsol).2
  rw [hEq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA.isUnit),
    Matrix.one_mul]

/-- Stage 1 weighted Jacobi factor smoother for `A * Fᵀ = B`: applies `rounds` weighted Jacobi
iterations starting from `F₀ᵀ` and transposes back to `Matrix (Fin I) (Fin R) ℝ`. -/
noncomputable def stage1JacobiSolve {I : ℕ} (rounds : ℕ) (w : ℝ)
    (A : Matrix (Fin R) (Fin R) ℝ) (B : Matrix (Fin R) (Fin I) ℝ)
    (F₀ : Matrix (Fin I) (Fin R) ℝ) : Matrix (Fin I) (Fin R) ℝ :=
  ((weightedJacobiMatStep w A B)^[rounds] F₀ᵀ)ᵀ

/-- Definitional expansion of `stage1JacobiSolve`. -/
theorem stage1JacobiSolve_def {I : ℕ} (rounds : ℕ) (w : ℝ) (A : Matrix (Fin R) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin I) ℝ) (F₀ : Matrix (Fin I) (Fin R) ℝ) :
    stage1JacobiSolve rounds w A B F₀ = ((weightedJacobiMatStep w A B)^[rounds] F₀ᵀ)ᵀ := rfl

@[simp, grind =] theorem stage1JacobiSolve_zero {I : ℕ} (w : ℝ) (A : Matrix (Fin R) (Fin R) ℝ)
    (B : Matrix (Fin R) (Fin I) ℝ) (F₀ : Matrix (Fin I) (Fin R) ℝ) :
    stage1JacobiSolve 0 w A B F₀ = F₀ :=
  Matrix.transpose_transpose F₀

/-- Fixed-point invariance of `stage1JacobiSolve`: any factor `F` solving `A * Fᵀ = B` on a matrix
`A` with nonzero diagonal is preserved for all `rounds` and relaxation weights `w`. -/
theorem stage1JacobiSolve_eq_of_mul_transpose_eq {I : ℕ} (rounds : ℕ) (w : ℝ)
    {A : Matrix (Fin R) (Fin R) ℝ} (hdiag : ∀ r, A r r ≠ 0)
    {B : Matrix (Fin R) (Fin I) ℝ} {F : Matrix (Fin I) (Fin R) ℝ} (hAF : A * Fᵀ = B) :
    stage1JacobiSolve rounds w A B F = F := by
  have hstep : weightedJacobiMatStep w A B Fᵀ = Fᵀ := by
    rw [weightedJacobiMatStep_def, (jacobiMatStep_fixed_iff hdiag B Fᵀ).mpr hAF,
      ← add_smul, sub_add_cancel, one_smul]
  have hiter : (weightedJacobiMatStep w A B)^[rounds] Fᵀ = Fᵀ := by
    induction rounds with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep]
  rw [stage1JacobiSolve_def, hiter, Matrix.transpose_transpose]

/-- Stage 2 Cholesky triangular solver for `A * Fᵀ = B`: given `hA : A.PosDef` with
lower-triangular Cholesky factor `L = choleskyLowerOfPosDef hA`, solves `L * Y = B` and
`Lᵀ * X = Y` and returns `Xᵀ : Matrix (Fin I) (Fin R) ℝ`. -/
noncomputable def choleskySolve {I : ℕ} {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin R) (Fin I) ℝ) : Matrix (Fin I) (Fin R) ℝ :=
  (((choleskyLowerOfPosDef hA)ᵀ)⁻¹ * ((choleskyLowerOfPosDef hA)⁻¹ * B))ᵀ

/-- Definitional expansion of `choleskySolve`. -/
theorem choleskySolve_def {I : ℕ} {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin R) (Fin I) ℝ) :
    choleskySolve hA B =
      (((choleskyLowerOfPosDef hA)ᵀ)⁻¹ * ((choleskyLowerOfPosDef hA)⁻¹ * B))ᵀ := rfl

/-- `choleskySolve hA B` solves the transposed factor normal system
`A * (choleskySolve hA B)ᵀ = B`. -/
@[simp, grind =] theorem mul_choleskySolve_transpose {I : ℕ} {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin R) (Fin I) ℝ) :
    A * (choleskySolve hA B)ᵀ = B := by
  rw [choleskySolve_def, Matrix.transpose_transpose]
  refine mul_eq_of_cholesky_triangular_solve hA (Y := (choleskyLowerOfPosDef hA)⁻¹ * B) ?_
  have hLdet : IsUnit (choleskyLowerOfPosDef hA).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (choleskyLowerOfPosDef_isUnit hA)
  have hLtdet : IsUnit (choleskyLowerOfPosDef hA)ᵀ.det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (choleskyLowerOfPosDef_transpose_isUnit hA)
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLdet, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLtdet, Matrix.one_mul]

/-- Explicit inverse identity `(choleskySolve hA B)ᵀ = A⁻¹ * B`. -/
theorem choleskySolve_transpose_eq_inv_mul {I : ℕ} {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin R) (Fin I) ℝ) :
    (choleskySolve hA B)ᵀ = A⁻¹ * B := by
  have hmul := mul_choleskySolve_transpose hA B
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hleft := congr_arg (A⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul] at hleft
  exact hleft

/-- Exact recovery of any normal-equation solution: if `A * Fᵀ = B`, then
`choleskySolve hA B = F`. -/
theorem choleskySolve_eq_of_mul_transpose_eq {I : ℕ} {A : Matrix (Fin R) (Fin R) ℝ}
    (hA : A.PosDef) {B : Matrix (Fin R) (Fin I) ℝ} {F : Matrix (Fin I) (Fin R) ℝ}
    (hAF : A * Fᵀ = B) :
    choleskySolve hA B = F := by
  have hT : (choleskySolve hA B)ᵀ = Fᵀ := by
    rw [choleskySolve_transpose_eq_inv_mul, ← hAF, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mul]
  exact (Matrix.transpose_transpose _).symm.trans
    ((congr_arg Matrix.transpose hT).trans (Matrix.transpose_transpose F))

/-- Asymptotic convergence from Stage 1 to Stage 2: whenever `A.PosDef` and the complexified
weighted Jacobi iteration matrix `(1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal` has spectral
radius `< 1`, `stage1JacobiSolve rounds w A B F₀` converges as `rounds → ∞` to the exact Stage 2
Cholesky solution `choleskySolve hA B`. -/
theorem tendsto_stage1JacobiSolve_choleskySolve {I : ℕ} (w : ℝ)
    {A : Matrix (Fin R) (Fin R) ℝ} (hA : A.PosDef)
    (hrho : spectralRadius ℂ ((1 - w • (A.diagPart⁻¹ * A)).map Complex.ofReal) < 1)
    (B : Matrix (Fin R) (Fin I) ℝ) (F₀ : Matrix (Fin I) (Fin R) ℝ) :
    Tendsto (fun rounds : ℕ ↦ stage1JacobiSolve rounds w A B F₀) atTop
      (nhds (choleskySolve hA B)) := by
  have ht := tendsto_weightedJacobiMatStep_of_spectralRadius_lt_one w
    (fun _ ↦ hA.diag_pos.ne') hA.isUnit hrho B F₀ᵀ
  rw [← choleskySolve_transpose_eq_inv_mul hA B] at ht
  have hcont : Continuous (Matrix.transpose : Matrix (Fin R) (Fin I) ℝ →
      Matrix (Fin I) (Fin R) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun r ↦
      ((continuous_apply i).comp (continuous_apply r))
  simpa [stage1JacobiSolve_def, Function.comp_def, Matrix.transpose_transpose] using
    (hcont.tendsto (choleskySolve hA B)ᵀ).comp ht

/-- **Global-minimizer optimality of `choleskySolve` for `U`**: whenever `0 ≤ lam₂` and
`hA : (jointGramU V W Q₂ lam₂).PosDef`, `choleskySolve hA (jointRhsU Xtilde C₂ V W Q₂ lam₂)`
globally minimizes `U ↦ coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂`. -/
theorem choleskySolve_isGlobalMin_coupledLoss_U
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    (lam₁ : ℝ) {lam₂ : ℝ} (hlam₂ : 0 ≤ lam₂)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hA : (jointGramU V W Q₂ lam₂).PosDef) :
    ∀ U : Matrix (Fin I₁) (Fin R) ℝ,
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂
          (choleskySolve hA (jointRhsU Xtilde C₂ V W Q₂ lam₂)) V W Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ := by
  rw [isGlobalMin_coupledLoss_U_iff Xtilde C₁ C₂ lam₁ hlam₂]
  exact mul_choleskySolve_transpose hA (jointRhsU Xtilde C₂ V W Q₂ lam₂)

/-- **Global-minimizer optimality of `choleskySolve` for `V`**: whenever `0 ≤ lam₁` and
`hA : (jointGramV U W Q₁ lam₁).PosDef`, `choleskySolve hA (jointRhsV Xtilde C₁ U W Q₁ lam₁)`
globally minimizes `V ↦ coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂`. -/
theorem choleskySolve_isGlobalMin_coupledLoss_V
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hA : (jointGramV U W Q₁ lam₁).PosDef) :
    ∀ V : Matrix (Fin I₂) (Fin R) ℝ,
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂
          U (choleskySolve hA (jointRhsV Xtilde C₁ U W Q₁ lam₁)) W Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ := by
  rw [isGlobalMin_coupledLoss_V_iff Xtilde C₁ C₂ hlam₁ lam₂]
  exact mul_choleskySolve_transpose hA (jointRhsV Xtilde C₁ U W Q₁ lam₁)

/-- **Global-minimizer optimality of `choleskySolve` for `W`**: whenever `0 ≤ lam₁`, `0 ≤ lam₂`,
and `hA : (jointGramW U V Q₁ Q₂ lam₁ lam₂).PosDef`,
`choleskySolve hA (jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂)` globally minimizes
`W ↦ coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂`. -/
theorem choleskySolve_isGlobalMin_coupledLoss_W
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hA : (jointGramW U V Q₁ Q₂ lam₁ lam₂).PosDef) :
    ∀ W : Matrix (Fin I₃) (Fin R) ℝ,
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂
          U V (choleskySolve hA (jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂)) Q₁ Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ := by
  rw [isGlobalMin_coupledLoss_W_iff Xtilde C₁ C₂ hlam₁ hlam₂]
  exact mul_choleskySolve_transpose hA (jointRhsW Xtilde C₁ C₂ U V Q₁ Q₂ lam₁ lam₂)

/-- **Global-minimizer optimality of `choleskySolve` for `Q₁`**: whenever `0 ≤ lam₁` and
`hA : (jointGramQ₁ V W).PosDef`, `choleskySolve hA (jointRhsQ₁ C₁ V W)` globally minimizes
`Q₁ ↦ coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂`. -/
theorem choleskySolve_isGlobalMin_coupledLoss_Q₁
    (Xtilde : Tensor3 I₁ I₂ I₃) (C₁ : Tensor3 J₁ I₂ I₃) (C₂ : Tensor3 I₁ J₂ I₃)
    {lam₁ : ℝ} (hlam₁ : 0 ≤ lam₁) (lam₂ : ℝ)
    (U : Matrix (Fin I₁) (Fin R) ℝ) (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ)
    (hA : (jointGramQ₁ V W).PosDef) :
    ∀ Q₁ : Matrix (Fin J₁) (Fin R) ℝ,
      coupledLoss Xtilde C₁ C₂ lam₁ lam₂
          U V W (choleskySolve hA (jointRhsQ₁ C₁ V W)) Q₂ ≤
        coupledLoss Xtilde C₁ C₂ lam₁ lam₂ U V W Q₁ Q₂ :=
  coupledLoss_le_of_jointNormalEq_Q₁ Xtilde C₁ C₂ hlam₁ lam₂ U V W _ Q₂
    (mul_choleskySolve_transpose hA (jointRhsQ₁ C₁ V W))

/-! ### 3. Concrete Stage 1 & Stage 2 Coupled-ALS sweeps and recursive `mtcSolve` -/

/-- Stage 1 Coupled-ALS sweep: forms `Xtilde := resolutionInterim inst cur`, sequentially updates
`W → Q₁ → U → V` via `rounds` iterations of `ε`-damped weighted Jacobi smoothing
`stage1JacobiSolve`, and propagates `Q₂ = inst.knownP2 * V'`. -/
noncomputable def stage1CoupledSweep (rounds : ℕ) (w ε : ℝ)
    (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  let Xtilde := resolutionInterim inst cur
  let W' := stage1JacobiSolve rounds w
    (jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂ + ε • 1)
    (jointRhsW Xtilde inst.coarse1 inst.coarse2 cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂)
    cur.W
  let Q₁' := stage1JacobiSolve rounds w
    (jointGramQ₁ cur.V W' + ε • 1) (jointRhsQ₁ inst.coarse1 cur.V W') cur.Q₁
  let U' := stage1JacobiSolve rounds w
    (jointGramU cur.V W' cur.Q₂ inst.lam₂ + ε • 1)
    (jointRhsU Xtilde inst.coarse2 cur.V W' cur.Q₂ inst.lam₂) cur.U
  let V' := stage1JacobiSolve rounds w
    (jointGramV U' W' Q₁' inst.lam₁ + ε • 1)
    (jointRhsV Xtilde inst.coarse1 U' W' Q₁' inst.lam₁) cur.V
  withPropagatedQ₂ inst.knownP2 U' V' W' Q₁'

/-- Definitional expansion of `stage1CoupledSweep`. -/
theorem stage1CoupledSweep_def (rounds : ℕ) (w ε : ℝ)
    (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    stage1CoupledSweep rounds w ε inst cur =
      let Xtilde := resolutionInterim inst cur
      let W' := stage1JacobiSolve rounds w
        (jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂ + ε • 1)
        (jointRhsW Xtilde inst.coarse1 inst.coarse2 cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂)
        cur.W
      let Q₁' := stage1JacobiSolve rounds w
        (jointGramQ₁ cur.V W' + ε • 1) (jointRhsQ₁ inst.coarse1 cur.V W') cur.Q₁
      let U' := stage1JacobiSolve rounds w
        (jointGramU cur.V W' cur.Q₂ inst.lam₂ + ε • 1)
        (jointRhsU Xtilde inst.coarse2 cur.V W' cur.Q₂ inst.lam₂) cur.U
      let V' := stage1JacobiSolve rounds w
        (jointGramV U' W' Q₁' inst.lam₁ + ε • 1)
        (jointRhsV Xtilde inst.coarse1 U' W' Q₁' inst.lam₁) cur.V
      withPropagatedQ₂ inst.knownP2 U' V' W' Q₁' := rfl

/-- `stage1CoupledSweep` unconditionally enforces `IsKnownAggConsistent`. -/
theorem isKnownAggConsistent_stage1CoupledSweep (rounds : ℕ) (w ε : ℝ)
    (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    IsKnownAggConsistent inst.knownP2 (stage1CoupledSweep rounds w ε inst cur) :=
  isKnownAggConsistent_withPropagatedQ₂ inst.knownP2 _ _ _ _

/-- Stage 2 Coupled-ALS sweep: forms `Xtilde := resolutionInterim inst cur`, sequentially updates
`W → Q₁ → U → V` via exact Cholesky triangular solves on the `ε`-damped joint normal equations
(`0 < ε`), and propagates `Q₂ = inst.knownP2 * V'`. -/
noncomputable def stage2CoupledSweep {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  let Xtilde := resolutionInterim inst cur
  let W' := choleskySolve
    (posDef_jointGramW_add_smul_one cur.U cur.V cur.Q₁ cur.Q₂ hlam₁ hlam₂ hε)
    (jointRhsW Xtilde inst.coarse1 inst.coarse2 cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂)
  let Q₁' := choleskySolve
    (posDef_jointGramQ₁_add_smul_one cur.V W' hε)
    (jointRhsQ₁ inst.coarse1 cur.V W')
  let U' := choleskySolve
    (posDef_jointGramU_add_smul_one cur.V W' cur.Q₂ hlam₂ hε)
    (jointRhsU Xtilde inst.coarse2 cur.V W' cur.Q₂ inst.lam₂)
  let V' := choleskySolve
    (posDef_jointGramV_add_smul_one U' W' Q₁' hlam₁ hε)
    (jointRhsV Xtilde inst.coarse1 U' W' Q₁' inst.lam₁)
  withPropagatedQ₂ inst.knownP2 U' V' W' Q₁'

/-- Definitional expansion of `stage2CoupledSweep`. -/
theorem stage2CoupledSweep_def {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    stage2CoupledSweep hε hlam₁ hlam₂ cur =
      let Xtilde := resolutionInterim inst cur
      let W' := choleskySolve
        (posDef_jointGramW_add_smul_one cur.U cur.V cur.Q₁ cur.Q₂ hlam₁ hlam₂ hε)
        (jointRhsW Xtilde inst.coarse1 inst.coarse2 cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂)
      let Q₁' := choleskySolve
        (posDef_jointGramQ₁_add_smul_one cur.V W' hε)
        (jointRhsQ₁ inst.coarse1 cur.V W')
      let U' := choleskySolve
        (posDef_jointGramU_add_smul_one cur.V W' cur.Q₂ hlam₂ hε)
        (jointRhsU Xtilde inst.coarse2 cur.V W' cur.Q₂ inst.lam₂)
      let V' := choleskySolve
        (posDef_jointGramV_add_smul_one U' W' Q₁' hlam₁ hε)
        (jointRhsV Xtilde inst.coarse1 U' W' Q₁' inst.lam₁)
      withPropagatedQ₂ inst.knownP2 U' V' W' Q₁' := rfl

/-- `stage2CoupledSweep` unconditionally enforces `IsKnownAggConsistent`. -/
theorem isKnownAggConsistent_stage2CoupledSweep {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    IsKnownAggConsistent inst.knownP2 (stage2CoupledSweep hε hlam₁ hlam₂ cur) :=
  isKnownAggConsistent_withPropagatedQ₂ inst.knownP2 _ _ _ _

/-- Mode-3 factor update `W'` from the undamped Cholesky step on `jointGramW`. -/
noncomputable abbrev choleskyStepW (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R)
    (hW : (jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂).PosDef) :
    Matrix (Fin I₃) (Fin R) ℝ :=
  choleskySolve hW (jointRhsW (resolutionInterim inst cur) inst.coarse1 inst.coarse2
    cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂)

/-- Undamped (`ε = 0`) unconstrained Coupled-ALS Cholesky sweep (`W → Q₁ → U → V`, holding `Q₂`
fixed across the four unconstrained least-squares subproblems) when the four sequential joint Gram
matrices are positive definite. -/
noncomputable def exactCholeskyUnconstrainedSweep
    (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂) (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R)
    (hW : (jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂).PosDef)
    (hQ₁ : (jointGramQ₁ cur.V (choleskyStepW inst cur hW)).PosDef)
    (hU : (jointGramU cur.V (choleskyStepW inst cur hW) cur.Q₂ inst.lam₂).PosDef)
    (hV : (jointGramV
      (choleskySolve hU (jointRhsU (resolutionInterim inst cur) inst.coarse2 cur.V
        (choleskyStepW inst cur hW) cur.Q₂ inst.lam₂))
      (choleskyStepW inst cur hW)
      (choleskySolve hQ₁ (jointRhsQ₁ inst.coarse1 cur.V (choleskyStepW inst cur hW)))
      inst.lam₁).PosDef) :
    CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  let Xtilde := resolutionInterim inst cur
  let W' := choleskyStepW inst cur hW
  let Q₁' := choleskySolve hQ₁ (jointRhsQ₁ inst.coarse1 cur.V W')
  let U' := choleskySolve hU (jointRhsU Xtilde inst.coarse2 cur.V W' cur.Q₂ inst.lam₂)
  let V' := choleskySolve hV (jointRhsV Xtilde inst.coarse1 U' W' Q₁' inst.lam₁)
  { U := U', V := V', W := W', Q₁ := Q₁', Q₂ := cur.Q₂ }

/-- Monotonic non-increase of `coupledLoss` (equivalently `resolutionLoss inst cur`) across an
undamped Cholesky Coupled-ALS sweep `W → Q₁ → U → V`. -/
theorem coupledLoss_exactCholeskyUnconstrainedSweep_le
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R)
    (hW : (jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂).PosDef)
    (hQ₁ : (jointGramQ₁ cur.V (choleskyStepW inst cur hW)).PosDef)
    (hU : (jointGramU cur.V (choleskyStepW inst cur hW) cur.Q₂ inst.lam₂).PosDef)
    (hV : (jointGramV
      (choleskySolve hU (jointRhsU (resolutionInterim inst cur) inst.coarse2 cur.V
        (choleskyStepW inst cur hW) cur.Q₂ inst.lam₂))
      (choleskyStepW inst cur hW)
      (choleskySolve hQ₁ (jointRhsQ₁ inst.coarse1 cur.V (choleskyStepW inst cur hW)))
      inst.lam₁).PosDef) :
    let nxt := exactCholeskyUnconstrainedSweep inst cur hW hQ₁ hU hV
    coupledLoss (resolutionInterim inst cur) inst.coarse1 inst.coarse2 inst.lam₁ inst.lam₂
        nxt.U nxt.V nxt.W nxt.Q₁ nxt.Q₂ ≤
      coupledLoss (resolutionInterim inst cur) inst.coarse1 inst.coarse2 inst.lam₁ inst.lam₂
        cur.U cur.V cur.W cur.Q₁ cur.Q₂ :=
  coupledLoss_nonincrease_sweep (resolutionInterim inst cur) inst.coarse1 inst.coarse2
    hlam₁ hlam₂ cur.U _ cur.V _ cur.W _ cur.Q₁ _ cur.Q₂
    (mul_choleskySolve_transpose hW _)
    (mul_choleskySolve_transpose hQ₁ _)
    (mul_choleskySolve_transpose hU _)
    (mul_choleskySolve_transpose hV _)

private lemma isKnownAggConsistent_iterate_stage1 (epochs rounds : ℕ) (w ε : ℝ)
    (inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂) {init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R}
    (hInit : IsKnownAggConsistent inst.knownP2 init) :
    IsKnownAggConsistent inst.knownP2 ((stage1CoupledSweep rounds w ε inst)^[epochs] init) := by
  cases epochs with
  | zero => exact hInit
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact isKnownAggConsistent_stage1CoupledSweep rounds w ε inst _

private lemma isKnownAggConsistent_iterate_stage2 (epochs : ℕ) {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    {init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R} (hInit : IsKnownAggConsistent inst.knownP2 init) :
    IsKnownAggConsistent inst.knownP2 ((stage2CoupledSweep hε hlam₁ hlam₂)^[epochs] init) := by
  cases epochs with
  | zero => exact hInit
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact isKnownAggConsistent_stage2CoupledSweep hε hlam₁ hlam₂ _

/-- Two-stage Coupled-ALS single-resolution optimizer: runs `stage1Epochs` iterations of
`stage1CoupledSweep jacobiRounds w ε inst` starting from `init` (Stage 1), followed from iteration
`stage1Epochs + 1` by `stage2Epochs` iterations of `stage2CoupledSweep hε hlam₁ hlam₂` (Stage 2). -/
noncomputable def twoStageCoupledALS
    (stage1Epochs stage2Epochs jacobiRounds : ℕ) (w : ℝ) {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) : CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  (stage2CoupledSweep hε hlam₁ hlam₂)^[stage2Epochs]
    ((stage1CoupledSweep jacobiRounds w ε inst)^[stage1Epochs] init)

/-- Definitional expansion of `twoStageCoupledALS`. -/
theorem twoStageCoupledALS_def
    (stage1Epochs stage2Epochs jacobiRounds : ℕ) (w : ℝ) {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂ init =
      (stage2CoupledSweep hε hlam₁ hlam₂)^[stage2Epochs]
        ((stage1CoupledSweep jacobiRounds w ε inst)^[stage1Epochs] init) := rfl

/-- `twoStageCoupledALS` preserves `IsKnownAggConsistent` across arbitrary epoch counts
`stage1Epochs, stage2Epochs : ℕ`. -/
theorem isKnownAggConsistent_twoStageCoupledALS
    (stage1Epochs stage2Epochs jacobiRounds : ℕ) (w : ℝ) {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    {init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R} (hInit : IsKnownAggConsistent inst.knownP2 init) :
    IsKnownAggConsistent inst.knownP2
      (twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂ init) :=
  isKnownAggConsistent_iterate_stage2 stage2Epochs hε hlam₁ hlam₂
    (isKnownAggConsistent_iterate_stage1 stage1Epochs jacobiRounds w ε inst hInit)

/-- Whenever `0 < stage1Epochs + stage2Epochs`, `twoStageCoupledALS` establishes
`IsKnownAggConsistent` unconditionally from any initializer `init`. -/
theorem isKnownAggConsistent_twoStageCoupledALS_of_pos
    {stage1Epochs stage2Epochs : ℕ} (hpos : 0 < stage1Epochs + stage2Epochs)
    (jacobiRounds : ℕ) (w : ℝ) {ε : ℝ} (hε : 0 < ε)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂)
    (init : CoupledFactors I₁ I₂ I₃ J₁ J₂ R) :
    IsKnownAggConsistent inst.knownP2
      (twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂ init) := by
  rw [twoStageCoupledALS_def]
  cases stage2Epochs with
  | succ k₂ =>
    rw [Function.iterate_succ_apply']
    exact isKnownAggConsistent_stage2CoupledSweep hε hlam₁ hlam₂ _
  | zero =>
    cases stage1Epochs with
    | zero => omega
    | succ k₁ =>
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply']
      exact isKnownAggConsistent_stage1CoupledSweep jacobiRounds w ε inst _

/-- Concrete end-to-end recursive multiresolution tensor completion algorithm (`MTC`):
at `levels = 0`, initializes `(fill I₁, fill I₂, fill I₃, fill J₁)` with propagated
`Q₂ = inst.knownP2 * fill I₂` and refines via `twoStageCoupledALS`;
at `levels = t + 1`, subsamples `inst` via `subsampleResolutionInstance`, solves recursively at
depth `t`, interpolates via `interpolateCoupledFactors`, and refines via `twoStageCoupledALS`. -/
noncomputable def mtcSolve (levels stage1Epochs stage2Epochs jacobiRounds : ℕ)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) (fill : ∀ I : ℕ, Matrix (Fin I) (Fin R) ℝ)
    {I₁ I₂ I₃ J₁ J₂ : ℕ} {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂) :
    CoupledFactors I₁ I₂ I₃ J₁ J₂ R :=
  match levels with
  | 0 =>
    twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂
      (withPropagatedQ₂ inst.knownP2 (fill I₁) (fill I₂) (fill I₃) (fill J₁))
  | t + 1 =>
    let coarseSol := mtcSolve t stage1Epochs stage2Epochs jacobiRounds w hε fill
      (inst := subsampleResolutionInstance inst)
      (by simpa using hlam₁) (by simpa using hlam₂)
    twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂
      (interpolateCoupledFactors inst coarseSol (fill I₁) (fill I₂) (fill J₁))

@[simp, grind =] theorem mtcSolve_zero (stage1Epochs stage2Epochs jacobiRounds : ℕ)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) (fill : ∀ I : ℕ, Matrix (Fin I) (Fin R) ℝ)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂) :
    mtcSolve 0 stage1Epochs stage2Epochs jacobiRounds w hε fill hlam₁ hlam₂ =
      twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂
        (withPropagatedQ₂ inst.knownP2 (fill I₁) (fill I₂) (fill I₃) (fill J₁)) := rfl

@[simp, grind =] theorem mtcSolve_succ (t stage1Epochs stage2Epochs jacobiRounds : ℕ)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) (fill : ∀ I : ℕ, Matrix (Fin I) (Fin R) ℝ)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂) :
    mtcSolve (t + 1) stage1Epochs stage2Epochs jacobiRounds w hε fill hlam₁ hlam₂ =
      twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε hlam₁ hlam₂
        (interpolateCoupledFactors inst
          (mtcSolve t stage1Epochs stage2Epochs jacobiRounds w hε fill
            (inst := subsampleResolutionInstance inst)
            (by simpa using hlam₁) (by simpa using hlam₂))
          (fill I₁) (fill I₂) (fill J₁)) := rfl

/-- **Unconditional known-aggregation consistency of `mtcSolve`**: for every hierarchy depth
`levels : ℕ`, epoch configuration, relaxation weight `w`, damping `hε : 0 < ε`, and fill family
`fill`, the returned fine-resolution factors satisfy `Q₂ = inst.knownP2 * V`. -/
theorem isKnownAggConsistent_mtcSolve (levels stage1Epochs stage2Epochs jacobiRounds : ℕ)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) (fill : ∀ I : ℕ, Matrix (Fin I) (Fin R) ℝ)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂}
    (hlam₁ : 0 ≤ inst.lam₁) (hlam₂ : 0 ≤ inst.lam₂) :
    IsKnownAggConsistent inst.knownP2
      (mtcSolve levels stage1Epochs stage2Epochs jacobiRounds w hε fill hlam₁ hlam₂) := by
  cases levels with
  | zero =>
    rw [mtcSolve_zero]
    exact isKnownAggConsistent_twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε
      hlam₁ hlam₂ (isKnownAggConsistent_withPropagatedQ₂ inst.knownP2 _ _ _ _)
  | succ t =>
    rw [mtcSolve_succ]
    exact isKnownAggConsistent_twoStageCoupledALS stage1Epochs stage2Epochs jacobiRounds w hε
      hlam₁ hlam₂ (isKnownAggConsistent_interpolateCoupledFactors inst _ _ _ _)

private lemma jointNormalEq_W_of_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₁ lam₂ : ℝ) :
    jointGramW U V Q₁ Q₂ lam₁ lam₂ * Wᵀ =
      jointRhsW (kruskal U V W) (kruskal Q₁ V W) (kruskal U Q₂ W) U V Q₁ Q₂ lam₁ lam₂ := by
  rw [jointGramW_eq_gram_sum, jointRhsW_def, transpose_unfold3_kruskal, transpose_unfold3_kruskal,
    transpose_unfold3_kruskal, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma jointNormalEq_Q₁_of_kruskal (V : Matrix (Fin I₂) (Fin R) ℝ)
    (W : Matrix (Fin I₃) (Fin R) ℝ) (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) :
    jointGramQ₁ V W * Q₁ᵀ = jointRhsQ₁ (kruskal Q₁ V W) V W := by
  rw [jointGramQ₁_eq_gram, jointRhsQ₁_def, transpose_unfold1_kruskal, Matrix.mul_assoc]

private lemma jointNormalEq_U_of_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₂ : Matrix (Fin J₂) (Fin R) ℝ) (lam₂ : ℝ) :
    jointGramU V W Q₂ lam₂ * Uᵀ =
      jointRhsU (kruskal U V W) (kruskal U Q₂ W) V W Q₂ lam₂ := by
  rw [jointGramU_eq_gram_sum, jointRhsU_def, transpose_unfold1_kruskal, transpose_unfold1_kruskal,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma jointNormalEq_V_of_kruskal (U : Matrix (Fin I₁) (Fin R) ℝ)
    (V : Matrix (Fin I₂) (Fin R) ℝ) (W : Matrix (Fin I₃) (Fin R) ℝ)
    (Q₁ : Matrix (Fin J₁) (Fin R) ℝ) (lam₁ : ℝ) :
    jointGramV U W Q₁ lam₁ * Vᵀ =
      jointRhsV (kruskal U V W) (kruskal Q₁ V W) U W Q₁ lam₁ := by
  rw [jointGramV_eq_gram_sum, jointRhsV_def, transpose_unfold2_kruskal, transpose_unfold2_kruskal,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Exact fixed-point preservation of `stage1CoupledSweep` at `ε = 0`: any consistent coupled
factorization matching the partial and coarse observations with nonzero joint-Gram diagonals is an
exact fixed point of `stage1CoupledSweep rounds w 0 inst` for all `rounds` and `w`. -/
theorem stage1CoupledSweep_zero_eq_self (rounds : ℕ) (w : ℝ)
    {inst : ResolutionInstance I₁ I₂ I₃ J₁ J₂} {cur : CoupledFactors I₁ I₂ I₃ J₁ J₂ R}
    (hObs : inst.partialObs = inst.mask * kruskal cur.U cur.V cur.W)
    (hC₁ : inst.coarse1 = kruskal cur.Q₁ cur.V cur.W)
    (hC₂ : inst.coarse2 = kruskal cur.U cur.Q₂ cur.W)
    (hCons : IsKnownAggConsistent inst.knownP2 cur)
    (hDiagW : ∀ r, jointGramW cur.U cur.V cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂ r r ≠ 0)
    (hDiagQ₁ : ∀ r, jointGramQ₁ cur.V cur.W r r ≠ 0)
    (hDiagU : ∀ r, jointGramU cur.V cur.W cur.Q₂ inst.lam₂ r r ≠ 0)
    (hDiagV : ∀ r, jointGramV cur.U cur.W cur.Q₁ inst.lam₁ r r ≠ 0) :
    stage1CoupledSweep rounds w 0 inst cur = cur := by
  have hXt : resolutionInterim inst cur = kruskal cur.U cur.V cur.W := by
    rw [resolutionInterim_def, hObs, sub_mul, one_mul, add_sub_cancel]
  rw [stage1CoupledSweep_def]
  simp only [zero_smul, add_zero, hXt, hC₁, hC₂]
  rw [stage1JacobiSolve_eq_of_mul_transpose_eq rounds w hDiagW
      (jointNormalEq_W_of_kruskal cur.U cur.V cur.W cur.Q₁ cur.Q₂ inst.lam₁ inst.lam₂),
    stage1JacobiSolve_eq_of_mul_transpose_eq rounds w hDiagQ₁
      (jointNormalEq_Q₁_of_kruskal cur.V cur.W cur.Q₁),
    stage1JacobiSolve_eq_of_mul_transpose_eq rounds w hDiagU
      (jointNormalEq_U_of_kruskal cur.U cur.V cur.W cur.Q₂ inst.lam₂),
    stage1JacobiSolve_eq_of_mul_transpose_eq rounds w hDiagV
      (jointNormalEq_V_of_kruskal cur.U cur.V cur.W cur.Q₁ inst.lam₁)]
  cases cur
  rw [withPropagatedQ₂_def, ← isKnownAggConsistent_iff.mp hCons]

end CholeskyAndTwoStageSolver

/-! ### 4. Intended-domain rank-2 `4 × 4 × 3` joint non-vacuity benchmark -/

section BenchmarkWitness

private def uBench : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if r = 0 then (if i.1 < 2 then 1 else 0) else (if 2 ≤ i.1 then 1 else 0)
private def vBench : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i r ↦ if r = 0 then (if i.1 = 0 then 2 else 0) else (if i.1 = 2 then 3 else 0)
private def wBench : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.1 = 1 then 2 else 1
private def mBench : Tensor3 4 4 3 :=
  of3 fun i₁ _ _ ↦ if i₁.1 < 2 then 1 else 0
private def phi1Bench : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
private def phi2Bench : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1

private lemma cpRank_kruskal_bench_eq_two :
    Matrix.cpRank (kruskal uBench vBench wBench) = 2 := by
  have hle : Matrix.cpRank (kruskal uBench vBench wBench) ≤ 2 :=
    cpRank_kruskal_le uBench vBench wBench
  have hge : 2 ≤ Matrix.cpRank (kruskal uBench vBench wBench) := by
    let X := kruskal uBench vBench wBench
    let U₁ : Matrix (Fin 4) ((j : {j : Fin 3 // j ≠ 0}) → Fin (![4, 4, 3] j)) ℝ :=
      Matrix.modeUnfold 0 X
    let c0 : (j : {j : Fin 3 // j ≠ 0}) → Fin (![4, 4, 3] j)
      | ⟨1, _⟩ => (0 : Fin 4) | ⟨2, _⟩ => (0 : Fin 3) | ⟨0, h⟩ => False.elim (h rfl)
    let c1 : (j : {j : Fin 3 // j ≠ 0}) → Fin (![4, 4, 3] j)
      | ⟨1, _⟩ => (2 : Fin 4) | ⟨2, _⟩ => (1 : Fin 3) | ⟨0, h⟩ => False.elim (h rfl)
    let rowFn : Fin 2 → Fin 4 | 0 => 0 | 1 => 2
    let colFn : Fin 2 → ((j : {j : Fin 3 // j ≠ 0}) → Fin (![4, 4, 3] j)) | 0 => c0 | 1 => c1
    let S : Matrix (Fin 2) (Fin 2) ℝ := U₁.submatrix rowFn colFn
    have hSeval (i : Fin 4) (j₂ : Fin 4) (j₃ : Fin 3)
        (c : (j : {j : Fin 3 // j ≠ 0}) → Fin (![4, 4, 3] j))
        (hc1 : c ⟨1, by decide⟩ = j₂) (hc2 : c ⟨2, by decide⟩ = j₃) :
        U₁ i c = eval3 X i j₂ j₃ := by
      rw [eval3_def]
      refine (Matrix.modeUnfold_apply (0 : Fin 3) X i c).trans (congr_arg X (funext fun m ↦ ?_))
      fin_cases m
      · rfl
      · exact hc1
      · exact hc2
    have hS00 : S 0 0 = 2 := by
      change U₁ 0 c0 = 2; rw [hSeval 0 0 0 c0 rfl rfl]; simp [X, uBench, vBench, wBench]
    have hS01 : S 0 1 = 0 := by
      change U₁ 0 c1 = 0; rw [hSeval 0 2 1 c1 rfl rfl]; simp [X, uBench, vBench, wBench]
    have hS10 : S 1 0 = 0 := by
      change U₁ 2 c0 = 0; rw [hSeval 2 0 0 c0 rfl rfl]; simp [X, uBench, vBench, wBench]
    have hS11 : S 1 1 = 6 := by
      change U₁ 2 c1 = 6; rw [hSeval 2 2 1 c1 rfl rfl]; simp [X, uBench, vBench, wBench]; norm_num
    have hdet : S.det ≠ 0 := by rw [Matrix.det_fin_two, hS00, hS01, hS10, hS11]; norm_num
    exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
      ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_modeUnfold_le_cpRank 0 X))
  exact le_antisymm hle hge

private lemma khatriRao_vBench_wBench_injective :
    Function.Injective (khatriRao vBench wBench).mulVec := by
  intro x y hxy
  have h0 := congr_fun hxy ((0 : Fin 4), (0 : Fin 3))
  have h1 := congr_fun hxy ((2 : Fin 4), (1 : Fin 3))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, khatriRao_apply, vBench, wBench,
    Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  ext r; fin_cases r <;> simp [h0, h1]

private lemma khatriRao_uBench_wBench_injective :
    Function.Injective (khatriRao uBench wBench).mulVec := by
  intro x y hxy
  have h0 := congr_fun hxy ((0 : Fin 4), (0 : Fin 3))
  have h1 := congr_fun hxy ((2 : Fin 4), (1 : Fin 3))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, khatriRao_apply, uBench, wBench,
    Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  ext r; fin_cases r <;> simp [h0, h1]

private lemma khatriRao_uBench_vBench_injective :
    Function.Injective (khatriRao uBench vBench).mulVec := by
  intro x y hxy
  have h0 := congr_fun hxy ((0 : Fin 4), (0 : Fin 4))
  have h1 := congr_fun hxy ((2 : Fin 4), (2 : Fin 4))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, khatriRao_apply, uBench, vBench,
    Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  ext r; fin_cases r <;> simp [h0, h1]

/-- **Joint intended-domain rank-`2` benchmark on `4 × 4 × 3`**: exhibits an explicit tensor `X`
of exact CP rank `2` (`Matrix.cpRank X = 2`), a strict partial binary mask (`M ≠ 0`, `M ≠ 1`),
`2 × 4` surjective one-hot aggregation matrices `P₁, P₂` (`2 < 4`, singular `P₂ᵀ * P₂`),
full-column-rank Khatri–Rao factors across all three mode pairs so all four undamped joint Gram
matrices are positive definite, exact Stage 2 recovery via `choleskySolve`, exact Stage 1
fixed-point preservation under `stage1JacobiSolve` and `stage1CoupledSweep` for all `(rounds, w)`,
zero `originalProblemLoss` and `relativeStandardError`, and unit `percentageOfFitness`. -/
theorem exists_rankTwo_coupledCompletion_benchmark :
    ∃ (M X : Tensor3 4 4 3) (P₁ P₂ : Matrix (Fin 2) (Fin 4) ℝ)
      (U V : Matrix (Fin 4) (Fin 2) ℝ) (W : Matrix (Fin 3) (Fin 2) ℝ),
      let inst : ResolutionInstance 4 4 3 2 2 :=
        ⟨M, M * X, mode1Prod P₁ X, mode2Prod P₂ X, P₂, 1, 1⟩
      let sol : CoupledFactors 4 4 3 2 2 2 := withPropagatedQ₂ P₂ U V W (P₁ * U)
      Matrix.cpRank X = 2 ∧ X = kruskal U V W ∧
      IsBinaryMask M ∧ M ≠ 0 ∧ M ≠ 1 ∧
      IsOneHotCols P₁ ∧ IsOneHotCols P₂ ∧
      Function.Surjective P₁.mulVec ∧ Function.Surjective P₂.mulVec ∧
      ¬ IsUnit (P₂ᵀ * P₂) ∧
      Function.Injective (khatriRao V W).mulVec ∧
      Function.Injective (khatriRao U W).mulVec ∧
      Function.Injective (khatriRao U V).mulVec ∧
      ∃ hA : (jointGramU V W (P₂ * V) 1).PosDef,
        choleskySolve hA
          (jointRhsU (interimTensor M X U V W) (mode2Prod P₂ X) V W (P₂ * V) 1) = U ∧
        (∀ (rounds : ℕ) (w : ℝ),
          stage1JacobiSolve rounds w (jointGramU V W (P₂ * V) 1)
            (jointRhsU (interimTensor M X U V W) (mode2Prod P₂ X) V W (P₂ * V) 1) U = U) ∧
        (∀ (rounds : ℕ) (w : ℝ), stage1CoupledSweep rounds w 0 inst sol = sol) ∧
        originalProblemLoss M X (mode1Prod P₁ X) (mode2Prod P₂ X) P₂ 1 1 U V W P₁ = 0 ∧
        relativeStandardError X (kruskal U V W) = 0 ∧
        percentageOfFitness X (kruskal U V W) = 1 := by
  let P₁ : Matrix (Fin 2) (Fin 4) ℝ := oneHotOfMap phi1Bench
  let P₂ : Matrix (Fin 2) (Fin 4) ℝ := oneHotOfMap phi2Bench
  let X : Tensor3 4 4 3 := kruskal uBench vBench wBench
  let inst : ResolutionInstance 4 4 3 2 2 :=
    ⟨mBench, mBench * X, mode1Prod P₁ X, mode2Prod P₂ X, P₂, 1, 1⟩
  let sol : CoupledFactors 4 4 3 2 2 2 :=
    withPropagatedQ₂ P₂ uBench vBench wBench (P₁ * uBench)
  have hM : IsBinaryMask mBench := fun x ↦ by dsimp [mBench]; split_ifs <;> simp
  have hM0 : mBench ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h; simp [mBench] at hval
  have hM1 : mBench ≠ 1 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 2 0 0) h; simp [mBench] at hval
  have hsurj1 : Function.Surjective P₁.mulVec := fun y ↦ by
    refine ⟨fun i ↦ if i = 0 then y 0 else if i = 2 then y 1 else 0, ?_⟩
    ext j; fin_cases j <;> simp [P₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four, phi1Bench]
  have hsurj2 : Function.Surjective P₂.mulVec := fun y ↦ by
    refine ⟨fun i ↦ if i = 0 then y 0 else if i = 2 then y 1 else 0, ?_⟩
    ext j; fin_cases j <;> simp [P₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four, phi2Bench]
  have hAU : (jointGramU vBench wBench (P₂ * vBench) 1).PosDef :=
    posDef_jointGramU_of_khatriRao_injective vBench wBench (P₂ * vBench) zero_le_one
      khatriRao_vBench_wBench_injective
  have hAV : (jointGramV uBench wBench (P₁ * uBench) 1).PosDef :=
    posDef_jointGramV_of_khatriRao_injective uBench wBench (P₁ * uBench) zero_le_one
      khatriRao_uBench_wBench_injective
  have hAW : (jointGramW uBench vBench (P₁ * uBench) (P₂ * vBench) 1 1).PosDef :=
    posDef_jointGramW_of_khatriRao_injective uBench vBench (P₁ * uBench) (P₂ * vBench)
      zero_le_one zero_le_one khatriRao_uBench_vBench_injective
  have hAQ₁ : (jointGramQ₁ vBench wBench).PosDef :=
    posDef_jointGramQ₁_of_khatriRao_injective vBench wBench khatriRao_vBench_wBench_injective
  have hX0 : X ≠ 0 := fun h ↦ by
    have hval := congr_arg (fun T ↦ eval3 T 0 0 0) h; simp [X, uBench, vBench, wBench] at hval
  have hIntSelf : interimTensor mBench X uBench vBench wBench = X := by
    rw [interimTensor_def]; dsimp only [X]; rw [sub_mul, one_mul, add_sub_cancel]
  have hEqU : jointGramU vBench wBench (P₂ * vBench) 1 * uBenchᵀ =
      jointRhsU (interimTensor mBench X uBench vBench wBench) (mode2Prod P₂ X)
        vBench wBench (P₂ * vBench) 1 := by
    rw [hIntSelf]; dsimp only [X]; rw [mode2Prod_kruskal]
    exact jointNormalEq_U_of_kruskal uBench vBench wBench (P₂ * vBench) 1
  refine ⟨mBench, X, P₁, P₂, uBench, vBench, wBench, ?_⟩
  dsimp only
  refine ⟨cpRank_kruskal_bench_eq_two, rfl, hM, hM0, hM1,
    isOneHotCols_oneHotOfMap phi1Bench, isOneHotCols_oneHotOfMap phi2Bench,
    hsurj1, hsurj2, not_isUnit_transpose_mul_self_of_lt P₂ (by decide),
    khatriRao_vBench_wBench_injective, khatriRao_uBench_wBench_injective,
    khatriRao_uBench_vBench_injective, hAU,
    choleskySolve_eq_of_mul_transpose_eq hAU hEqU,
    fun rounds w ↦ stage1JacobiSolve_eq_of_mul_transpose_eq rounds w
      (fun _ ↦ hAU.diag_pos.ne') hEqU,
    fun rounds w ↦ stage1CoupledSweep_zero_eq_self rounds w
      (inst := inst) (cur := sol) rfl
      (by dsimp only [inst, sol, X]; rw [withPropagatedQ₂_Q₁, mode1Prod_kruskal]; rfl)
      (by dsimp only [inst, sol, X]; rw [withPropagatedQ₂_Q₂, mode2Prod_kruskal]; rfl)
      (isKnownAggConsistent_withPropagatedQ₂ P₂ uBench vBench wBench (P₁ * uBench))
      (fun _ ↦ hAW.diag_pos.ne') (fun _ ↦ hAQ₁.diag_pos.ne')
      (fun _ ↦ hAU.diag_pos.ne') (fun _ ↦ hAV.diag_pos.ne'),
    ?_, ?_, ?_⟩
  · dsimp only [X]; rw [originalProblemLoss_def, mode1Prod_kruskal, mode2Prod_kruskal]; simp
  · exact (relativeStandardError_eq_zero_iff hX0).mpr rfl
  · exact (percentageOfFitness_eq_one_iff hX0).mpr rfl

end BenchmarkWitness

end Papers.arxiv_2106_07135
