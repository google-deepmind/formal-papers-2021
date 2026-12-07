module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Carvalho, Claudia Soares, Pedro
   Lourenço, Rodrigo Ventura, "COSMIC: fast closed-form identification from large-scale data for
   LTV systems", arXiv:2112.04355 (v1), https://arxiv.org/abs/2112.04355. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04355.Identifiability
public import Papers.arxiv_2112_04355.BlockTridiagonalLU
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed-Form Synthesis, Operation Complexity, Validation Metrics, and Intended-Domain Witnesses

This module completes the formalization of the COSMIC closed-form identification framework for
discrete-time linear time-variant (LTV) systems under standard Lean axioms, uniting the
empirical-covariance identifiability theory (`Identifiability`) with the block-tridiagonal $LU$
solver (`BlockTridiagonalLU`) and establishing:

- end-to-end global optimality and uniqueness of `cosmicAlg` directly from positive definiteness of
  the empirical covariance `empiricalCov` or from `p + q` linearly independent joint state-control
  samples;
- recovery of the estimated state-transition and control matrices `(cosmicEstA, cosmicEstB)` and
  exact noiseless recovery of time-invariant systems `(A₀, B₀)` for arbitrary positive
  regularization schedules;
- dense scalar-multiplication operation-count models for the paper's pass formulas, the exact
  data-preparation and block-$LU$ sweep steps, and diagonal block preconditioning, together with
  linear-in-`N` complexity bounds, strict boundary overcount inequalities, post-aggregation
  trajectory-count invariance, and a raw-dataset trajectory-sensitivity counterexample;
- Frobenius estimation-error and Euclidean `ℓ_2` next-state prediction-error metrics and their
  one-step Cauchy–Schwarz propagation bound;
- a non-degenerate multi-step controlled LTV intended-domain witness (`N = 3, L = 3, p = 2, q = 1`)
  jointly inhabiting all standing hypotheses with genuinely time-varying dynamics, active control,
  time-varying regularization weights, positive-definite pivots, and a nonzero optimal estimate.

## Main declarations

- **End-to-end closed-form synthesis and parameter extraction**:
  `posDef_cosmicLambda_of_posDef_empiricalCov`, `systemMat_mul_cosmicAlg_of_posDef_empiricalCov`,
  `costGrad_cosmicAlg_eq_zero_of_posDef_empiricalCov`,
  `cosmicAlg_isMinOn_iff_of_posDef_empiricalCov`,
  `cosmicAlg_isMinOn_costCompact_iff_of_posDef_empiricalCov`,
  `cosmicAlg_isMinOn_fidelity_add_smoothness_iff_of_posDef_empiricalCov`,
  `existsUnique_cosmicAlg_of_posDef_empiricalCov`,
  `cosmicAlg_isMinOn_iff_of_exists_linearIndependent_pairs`,
  `existsUnique_cosmicAlg_of_exists_linearIndependent_pairs`,
  `cosmicEstA`, `cosmicEstA_def`, `cosmicEstA_apply`,
  `cosmicEstB`, `cosmicEstB_def`, `cosmicEstB_apply`,
  `paramBlock_cosmicEstA_cosmicEstB`, `stackBlocks_paramBlock_cosmicEst`,
  `cosmicAlg_eq_paramBlock_of_timeInvariant`, `cosmicEstA_eq_of_timeInvariant`,
  `cosmicEstB_eq_of_timeInvariant`.
- **Operation-count complexity, preconditioning, and trajectory-dependence analysis**:
  `paperFwdMulCount`, `paperBwdMulCount`, `paperCosmicMulCount`,
  `paperFwdMulCount_add_paperBwdMulCount`, `paperCosmicMulCount_add`, `paperCosmicMulCount_mul`,
  `cosmicDataPrepMulCount`, `cosmicDataPrepMulCount_eq_factored`, `cosmicDataPrepMulCount_add`,
  `cosmicDataPrepMulCount_mul`, `cosmicSweepMulCount`, `cosmicSweepMulCount_zero`,
  `cosmicSweepMulCount_one`, `cosmicSweepMulCount_succ`, `cosmicTotalMulCount`,
  `precondTotalMulCount`, `cosmicSweepMulCount_le_paperCosmicMulCount`,
  `cosmicSweepMulCount_lt_paperCosmicMulCount`, `cosmicSweepMulCount_one_lt_paperCosmicMulCount`,
  `cosmicSweepMulCount_linear_upper_bound_general`, `cosmicTotalMulCount_linear_upper_bound`,
  `cosmicTotalMulCount_linear_upper_bound_general`, `precondTotalMulCount_linear_upper_bound`,
  `precondTotalMulCount_linear_upper_bound_general`, `cosmicTotalMulCount_strictMono_L`,
  `cosmicDiagPrecond`, `precondOffDiagSubBlock`, `precondOffDiagSuperBlock`, `diagPrecondStepRHS`,
  `cosmicDiagPrecond_mul_systemMat_mul_eq_iff`, `cosmicAlg_congr_of_stepGram_and_stepRHS`,
  `cosmicAlg_trajectory_sensitivity_counterexample`.
- **Validation metrics and prediction-error bounds**:
  `estimationError`, `estimationError_nonneg`, `estimationError_eq_zero_iff`,
  `stepEstimationError`, `stepEstimationError_nonneg`, `stepEstimationError_eq_zero_iff`,
  `estimationError_sq_eq_sum_stepEstimationError_sq`, `stepEstimationError_le_estimationError`,
  `stepEstimationError_paramBlock_sq`, `predictionError`, `predictionError_nonneg`,
  `predictionError_eq_zero_iff`, `predictionError_sq_eq_sum`,
  `predictionError_le_stepEstimationError_mul`, `predictionError_le_estimationError_mul`,
  `predictionError_eq_zero_of_estimationError_eq_zero`.
- **Multi-step controlled LTV intended-domain witness**:
  `cosmic_multistep_ltv_nonvacuity`.

## Source correspondence

In `autosam.tex`:
-  and  (lines 603–726): closed-form optimality
  synthesis (`cosmicAlg_isMinOn_iff_of_posDef_empiricalCov`,
  `existsUnique_cosmicAlg_of_posDef_empiricalCov`,
  `cosmicAlg_isMinOn_iff_of_exists_linearIndependent_pairs`), parameter recovery (`cosmicEstA`,
  `cosmicEstB`, `cosmicAlg_eq_paramBlock_of_timeInvariant`), and multiplication-count complexity
  (`paperFwdMulCount`, `paperBwdMulCount`, `paperCosmicMulCount`, `cosmicDataPrepMulCount`,
  `cosmicSweepMulCount`, `cosmicTotalMulCount`, `cosmicTotalMulCount_linear_upper_bound`).
- Section 3.1,  (lines 728–736): diagonal block preconditioning
  (`cosmicDiagPrecond`, `precondOffDiagSubBlock`, `precondOffDiagSuperBlock`,
  `diagPrecondStepRHS`, `cosmicDiagPrecond_mul_systemMat_mul_eq_iff`) and linear-in-`N`
  preconditioned complexity (`precondTotalMulCount`, `precondTotalMulCount_linear_upper_bound`).
- Section 3.2 (lines 738–759): Frobenius estimation error (`estimationError`,
  `stepEstimationError`) and Euclidean `ℓ_2` prediction error (`predictionError`,
  `predictionError_le_stepEstimationError_mul`,
  `predictionError_eq_zero_of_estimationError_eq_zero`).

## Formalization Notes

In `autosam.tex` (arXiv:2112.04355v2):
1.  (lines 652–657) states that the total number of multiplications
   performed by  is `c = N ((p + q)^3 + (2p + 3)(p + q)^2)` and does not depend
   on the dataset trajectory count `L`. In , lines 1–8 form `D(k)ᵀ D(k)` and
   `D(k)ᵀ X'(k)ᵀ` from the `L`-trajectory matrices `(D, X')`, requiring
   `N (L (p + q)^2 + L (p + q) p)` multiplications strictly increasing in `L` when `0 < N` and
   `0 < p + q` (`cosmicTotalMulCount_strictMono_L`), and `cosmicAlg` depends nontrivially on
   trajectories `ℓ ≥ 1` (`cosmicAlg_trajectory_sensitivity_counterexample`). Only the
   post-aggregation block-$LU$ sweep starting from `(D(k)ᵀ D(k), Θ_k)` (lines 9–17) is independent
   of `L` (`cosmicAlg_congr_of_stepGram_and_stepRHS`).
2. In the proof of  (lines 719–726), the pass counts
   `c_fwd = N ((p + q)^3 + (p + 2)(p + q)^2)` and `c_bwd = N ((p + 1)(p + q)^2)` multiply the
   interior coupling operations by `N` rather than `N - 1`, overcounting the boundary steps `k = 0`
   and `k = N - 1` (where `C(N - 1) ← Y_{N - 1}` uses zero multiplications), and replace
   `1 + (p + q)^2 + p(p + q)` scalar-multiplication operations per interior forward step by
   `2(p + q)^2`. Whenever `0 < N` and `1 ≤ q`, the exact sweep count satisfies
   `cosmicSweepMulCount N p q < paperCosmicMulCount N p q`
   (`cosmicSweepMulCount_lt_paperCosmicMulCount`), so `paperCosmicMulCount N p q` is a strict linear
   upper bound on the sweep count.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2112_04355

/-! ### 1. End-to-End Closed-Form Optimality Synthesis and Parameter Extraction -/

section OptimalitySynthesisAndExtraction

variable {N L p q : ℕ}

/-- Every COSMIC Schur-complement pivot `cosmicLambda (stepDataMat x u) lam k` is positive definite
whenever `0 < N`, `∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`. -/
theorem posDef_cosmicLambda_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) (k : Fin N) :
    (cosmicLambda (stepDataMat x u) lam k).PosDef := by
  have hsys := (posDef_systemMat_iff_posDef_empiricalCov hN x u hlam).mpr hcov
  exact (posDef_systemMat_iff_forall_posDef_cosmicLambda (stepDataMat x u) hlam).mpr hsys k

/-- On any multi-trajectory dataset `(x, u)` with `0 < N`, `∀ r, 0 < lam r`, and
`(empiricalCov x u).PosDef`, `cosmicAlg` satisfies the normal equations
`systemMat (stepDataMat x u) lam * cosmicAlg ... = stackedRHS ...`. -/
theorem systemMat_mul_cosmicAlg_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) :
    systemMat (stepDataMat x u) lam *
        cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam =
      stackedRHS (stepDataMat x u) (nextStateDataMat x) :=
  systemMat_mul_cosmicAlg (stepDataMat x u) (nextStateDataMat x) hlam
    ((isUnit_systemMat_iff_posDef_empiricalCov hN x u hlam).mpr hcov)

/-- Vanishing of the regularized least-squares gradient at `cosmicAlg` when `0 < N`,
`∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`. -/
theorem costGrad_cosmicAlg_eq_zero_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) :
    costGrad (blockDataMat (stepDataMat x u)) (stackedNextState (nextStateDataMat x)) lam
        (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) = 0 :=
  costGrad_cosmicAlg_eq_zero (stepDataMat x u) (nextStateDataMat x) hlam
    ((isUnit_systemMat_iff_posDef_empiricalCov hN x u hlam).mpr hcov)

/-- End-to-end closed-form global optimality from positive-definite empirical covariance: under
`0 < N`, `∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`, a stacked parameter matrix `C`
globally minimizes `costWithSum` on `Set.univ` if and only if `C = cosmicAlg ...`. -/
theorem cosmicAlg_isMinOn_iff_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ C ↔
      C = cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam :=
  isMinOn_costWithSum_univ_iff_eq_cosmicAlg (stepDataMat x u) (nextStateDataMat x) hlam
    ((isUnit_systemMat_iff_posDef_empiricalCov hN x u hlam).mpr hcov) C

/-- Equivalent closed-form optimality characterization for the compact matrix objective
`costCompact` under `0 < N`, `∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`. -/
theorem cosmicAlg_isMinOn_costCompact_iff_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costCompact (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ C ↔
      C = cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam := by
  rw [show costCompact (blockDataMat (stepDataMat x u))
      (stackedNextState (nextStateDataMat x)) lam =
    costWithSum (blockDataMat (stepDataMat x u))
      (stackedNextState (nextStateDataMat x)) lam from
    funext fun M ↦ (costWithSum_eq_costCompact _ _ _ M).symm]
  exact cosmicAlg_isMinOn_iff_of_posDef_empiricalCov hN x u hlam hcov C

/-- Equivalent closed-form optimality characterization for the decomposed objective
`costFidelity + costSmoothness` under `0 < N`, `∀ r, 0 < lam r`, and
`(empiricalCov x u).PosDef`. -/
theorem cosmicAlg_isMinOn_fidelity_add_smoothness_iff_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef)
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (fun M ↦
        costFidelity (stepDataMat x u) (nextStateDataMat x) M + costSmoothness lam M)
        Set.univ C ↔
      C = cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam := by
  rw [funext (costFidelity_add_costSmoothness_eq_costWithSum (stepDataMat x u)
    (nextStateDataMat x) lam)]
  exact cosmicAlg_isMinOn_iff_of_posDef_empiricalCov hN x u hlam hcov C

/-- Complete closed-form existence, uniqueness, objective equivalence, pivot positive definiteness,
and normal-equation synthesis for `cosmicAlg` under `0 < N`, `∀ r, 0 < lam r`, and
`(empiricalCov x u).PosDef`. -/
theorem existsUnique_cosmicAlg_of_posDef_empiricalCov (hN : 0 < N)
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) :
    (∃! C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
        IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
          (stackedNextState (nextStateDataMat x)) lam) Set.univ C) ∧
      IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ
        (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) ∧
      IsMinOn (costCompact (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ
        (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) ∧
      IsMinOn (fun M ↦
        costFidelity (stepDataMat x u) (nextStateDataMat x) M + costSmoothness lam M)
        Set.univ (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) ∧
      (∀ k : Fin N, (cosmicLambda (stepDataMat x u) lam k).PosDef) ∧
      systemMat (stepDataMat x u) lam *
        cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam =
        stackedRHS (stepDataMat x u) (nextStateDataMat x) := by
  let C_star := cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam
  have hiff := cosmicAlg_isMinOn_iff_of_posDef_empiricalCov hN x u hlam hcov
  exact ⟨⟨C_star, (hiff C_star).mpr rfl, fun C hC ↦ (hiff C).mp hC⟩,
    (hiff C_star).mpr rfl,
    (cosmicAlg_isMinOn_costCompact_iff_of_posDef_empiricalCov hN x u hlam hcov C_star).mpr rfl,
    (cosmicAlg_isMinOn_fidelity_add_smoothness_iff_of_posDef_empiricalCov
      hN x u hlam hcov C_star).mpr rfl,
    posDef_cosmicLambda_of_posDef_empiricalCov hN x u hlam hcov,
    systemMat_mul_cosmicAlg_of_posDef_empiricalCov hN x u hlam hcov⟩

/-- Full-rank sample closed-form optimality criterion: whenever `∀ r, 0 < lam r` and the dataset
contains `p + q` linearly independent joint state-control sample vectors `[x_ℓ(k); u_ℓ(k)]`, `C`
globally minimizes `costWithSum` on `Set.univ` if and only if `C = cosmicAlg ...` (without
requiring a separate `0 < N` hypothesis). -/
theorem cosmicAlg_isMinOn_iff_of_exists_linearIndependent_pairs
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hli : ∃ S : Finset (Fin L × Fin N), S.card = p + q ∧
      LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ C ↔
      C = cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam :=
  isMinOn_costWithSum_univ_iff_eq_cosmicAlg (stepDataMat x u) (nextStateDataMat x)
    hlam (isUnit_systemMat_of_exists_linearIndependent_pairs x u hlam hli) C

/-- Unique global solvability from `p + q` linearly independent joint sample vectors. -/
theorem existsUnique_cosmicAlg_of_exists_linearIndependent_pairs
    (x : Fin L → Fin (N + 1) → Fin p → ℝ) (u : Fin L → Fin N → Fin q → ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hli : ∃ S : Finset (Fin L × Fin N), S.card = p + q ∧
      LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2)) :
    ∃! C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ,
      IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ C := by
  have hiff := cosmicAlg_isMinOn_iff_of_exists_linearIndependent_pairs x u hlam hli
  exact ⟨cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam,
    (hiff _).mpr rfl, fun C hC ↦ (hiff C).mp hC⟩

/-- Estimated state-transition matrix `Â(k) ∈ ℝ^{p × p}` extracted from the top `p × p` transposed
subblock of `cosmicBlock D Xnext lam k`. -/
def cosmicEstA (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p) (Fin p) ℝ :=
  (paramBlockLinearEquiv.symm (cosmicBlock D Xnext lam k)).1

/-- Definitional unfolding of `cosmicEstA`. -/
theorem cosmicEstA_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicEstA D Xnext lam k = (paramBlockLinearEquiv.symm (cosmicBlock D Xnext lam k)).1 := rfl

/-- Entrywise evaluation of `cosmicEstA`. -/
@[simp, grind =]
lemma cosmicEstA_apply (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin N) (i j : Fin p) :
    cosmicEstA D Xnext lam k i j = cosmicBlock D Xnext lam k (Sum.inl j) i := rfl

/-- Estimated control-input matrix `B̂(k) ∈ ℝ^{p × q}` extracted from the bottom `q × p` transposed
subblock of `cosmicBlock D Xnext lam k`. -/
def cosmicEstB (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p) (Fin q) ℝ :=
  (paramBlockLinearEquiv.symm (cosmicBlock D Xnext lam k)).2

/-- Definitional unfolding of `cosmicEstB`. -/
theorem cosmicEstB_def (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    cosmicEstB D Xnext lam k = (paramBlockLinearEquiv.symm (cosmicBlock D Xnext lam k)).2 := rfl

/-- Entrywise evaluation of `cosmicEstB`. -/
@[simp, grind =]
lemma cosmicEstB_apply (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ)
    (k : Fin N) (i : Fin p) (s : Fin q) :
    cosmicEstB D Xnext lam k i s = cosmicBlock D Xnext lam k (Sum.inr s) i := rfl

/-- Reassembling `cosmicEstA` and `cosmicEstB` via `paramBlock` recovers `cosmicBlock` at step `k`.
-/
@[simp, grind =]
theorem paramBlock_cosmicEstA_cosmicEstB (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    paramBlock (cosmicEstA D Xnext lam) (cosmicEstB D Xnext lam) k =
      cosmicBlock D Xnext lam k := by
  rw [paramBlock_eq_paramBlockLinearEquiv, cosmicEstA_def, cosmicEstB_def, Prod.mk.eta,
    LinearEquiv.apply_symm_apply]

/-- Stacking the parameter blocks formed from `(cosmicEstA, cosmicEstB)` recovers `cosmicAlg`. -/
@[simp, grind =]
theorem stackBlocks_paramBlock_cosmicEst (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) :
    stackBlocks (paramBlock (cosmicEstA D Xnext lam) (cosmicEstB D Xnext lam)) =
      cosmicAlg D Xnext lam := by
  rw [cosmicAlg_def]; congr 1; ext k : 1; exact paramBlock_cosmicEstA_cosmicEstB D Xnext lam k

/-- Exact noiseless constant-system recovery: if every trajectory `(x ℓ, u ℓ)` evolves according to
a time-invariant linear system `(A₀, B₀)` and `(empiricalCov x u).PosDef` with `0 < N` and
`∀ r, 0 < lam r`, then `cosmicAlg` recovers `stackBlocks (paramBlock (fun _ ↦ A₀) (fun _ ↦ B₀))`
exactly for arbitrary positive regularization weights `lam`. -/
theorem cosmicAlg_eq_paramBlock_of_timeInvariant (hN : 0 < N)
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (B₀ : Matrix (Fin p) (Fin q) ℝ)
    {x : Fin L → Fin (N + 1) → Fin p → ℝ} {u : Fin L → Fin N → Fin q → ℝ}
    (htraj : ∀ ℓ : Fin L, IsLTVTrajectory (fun _ ↦ A₀) (fun _ ↦ B₀) (x ℓ) (u ℓ))
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) :
    cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam =
      stackBlocks (paramBlock (fun _ ↦ A₀) (fun _ ↦ B₀)) := by
  let C₀ := stackBlocks (paramBlock (N := N) (fun _ ↦ A₀) (fun _ ↦ B₀))
  have hVC₀ := blockDataMat_mul_stackBlocks_paramBlock_eq_stackedNextState htraj
  have hFC₀ : diffMat N p q * C₀ = 0 := by
    ext ⟨r, z⟩ j; rw [diffMat_mul_apply]; simp [C₀, paramBlock_def]
  have hgrad :
      costGrad (blockDataMat (stepDataMat x u)) (stackedNextState (nextStateDataMat x))
        lam C₀ = 0 := by
    rw [costGrad_def, hVC₀, sub_self, Matrix.mul_zero, zero_add, Matrix.mul_assoc, hFC₀,
      Matrix.mul_zero]
  have hmin := (isMinOn_costWithSum_univ_iff_costGrad_eq_zero _ _
    (fun r ↦ (hlam r).le) C₀).mpr hgrad
  exact ((cosmicAlg_isMinOn_iff_of_posDef_empiricalCov hN x u hlam hcov C₀).mp hmin).symm

/-- Exact noiseless recovery of `A₀` at every step `k` by `cosmicEstA` for a time-invariant system
under `0 < N`, `∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`. -/
theorem cosmicEstA_eq_of_timeInvariant (hN : 0 < N)
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (B₀ : Matrix (Fin p) (Fin q) ℝ)
    {x : Fin L → Fin (N + 1) → Fin p → ℝ} {u : Fin L → Fin N → Fin q → ℝ}
    (htraj : ∀ ℓ : Fin L, IsLTVTrajectory (fun _ ↦ A₀) (fun _ ↦ B₀) (x ℓ) (u ℓ))
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) (k : Fin N) :
    cosmicEstA (stepDataMat x u) (nextStateDataMat x) lam k = A₀ := by
  have hblk :
      cosmicBlock (stepDataMat x u) (nextStateDataMat x) lam k =
        paramBlockLinearEquiv (A₀, B₀) := by
    rw [← unstackBlocks_cosmicAlg,
      cosmicAlg_eq_paramBlock_of_timeInvariant hN A₀ B₀ htraj hlam hcov,
      unstackBlocks_stackBlocks, paramBlock_eq_paramBlockLinearEquiv]
  rw [cosmicEstA_def, hblk, LinearEquiv.symm_apply_apply]

/-- Exact noiseless recovery of `B₀` at every step `k` by `cosmicEstB` for a time-invariant system
under `0 < N`, `∀ r, 0 < lam r`, and `(empiricalCov x u).PosDef`. -/
theorem cosmicEstB_eq_of_timeInvariant (hN : 0 < N)
    (A₀ : Matrix (Fin p) (Fin p) ℝ) (B₀ : Matrix (Fin p) (Fin q) ℝ)
    {x : Fin L → Fin (N + 1) → Fin p → ℝ} {u : Fin L → Fin N → Fin q → ℝ}
    (htraj : ∀ ℓ : Fin L, IsLTVTrajectory (fun _ ↦ A₀) (fun _ ↦ B₀) (x ℓ) (u ℓ))
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hcov : (empiricalCov x u).PosDef) (k : Fin N) :
    cosmicEstB (stepDataMat x u) (nextStateDataMat x) lam k = B₀ := by
  have hblk :
      cosmicBlock (stepDataMat x u) (nextStateDataMat x) lam k =
        paramBlockLinearEquiv (A₀, B₀) := by
    rw [← unstackBlocks_cosmicAlg,
      cosmicAlg_eq_paramBlock_of_timeInvariant hN A₀ B₀ htraj hlam hcov,
      unstackBlocks_stackBlocks, paramBlock_eq_paramBlockLinearEquiv]
  rw [cosmicEstB_def, hblk, LinearEquiv.symm_apply_apply]

end OptimalitySynthesisAndExtraction

/-! ### 2. Multiplication-Count Model, Preconditioning, and Trajectory-Dependence Analysis -/

section ComplexityAndPreconditioning

/-- Closed-form forward-pass scalar multiplication count formula
`N * ((p + q)^3 + (p + 2) * (p + q)^2)` stated in the source complexity derivation. -/
def paperFwdMulCount (N p q : ℕ) : ℕ :=
  N * ((p + q) ^ 3 + (p + 2) * (p + q) ^ 2)

/-- Definitional unfolding of `paperFwdMulCount`. -/
theorem paperFwdMulCount_def (N p q : ℕ) :
    paperFwdMulCount N p q = N * ((p + q) ^ 3 + (p + 2) * (p + q) ^ 2) := rfl

/-- Closed-form backward-pass scalar multiplication count formula `N * ((p + 1) * (p + q)^2)`
stated in the source complexity derivation. -/
def paperBwdMulCount (N p q : ℕ) : ℕ :=
  N * ((p + 1) * (p + q) ^ 2)

/-- Definitional unfolding of `paperBwdMulCount`. -/
theorem paperBwdMulCount_def (N p q : ℕ) :
    paperBwdMulCount N p q = N * ((p + 1) * (p + q) ^ 2) := rfl

/-- Total closed-form multiplication count formula
`N * ((p + q)^3 + (2 * p + 3) * (p + q)^2)` stated in the source complexity theorem. -/
def paperCosmicMulCount (N p q : ℕ) : ℕ :=
  N * ((p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2)

/-- Definitional unfolding of `paperCosmicMulCount`. -/
theorem paperCosmicMulCount_def (N p q : ℕ) :
    paperCosmicMulCount N p q = N * ((p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2) := rfl

/-- Sum of `paperFwdMulCount` and `paperBwdMulCount` equals `paperCosmicMulCount`. -/
theorem paperFwdMulCount_add_paperBwdMulCount (N p q : ℕ) :
    paperFwdMulCount N p q + paperBwdMulCount N p q = paperCosmicMulCount N p q := by
  rw [paperFwdMulCount_def, paperBwdMulCount_def, paperCosmicMulCount_def]; ring

/-- Evaluation of `paperCosmicMulCount` at `N = 0`. -/
@[simp, grind =]
lemma paperCosmicMulCount_zero (p q : ℕ) : paperCosmicMulCount 0 p q = 0 := by
  simp [paperCosmicMulCount]

/-- Exact additivity (homogeneity) of `paperCosmicMulCount` in the horizon length `N`. -/
theorem paperCosmicMulCount_add (N₁ N₂ p q : ℕ) :
    paperCosmicMulCount (N₁ + N₂) p q =
      paperCosmicMulCount N₁ p q + paperCosmicMulCount N₂ p q := by
  rw [paperCosmicMulCount_def, paperCosmicMulCount_def, paperCosmicMulCount_def]; ring

/-- Exact scalar linearity of `paperCosmicMulCount` in the horizon length `N`. -/
theorem paperCosmicMulCount_mul (c N p q : ℕ) :
    paperCosmicMulCount (c * N) p q = c * paperCosmicMulCount N p q := by
  rw [paperCosmicMulCount_def, paperCosmicMulCount_def]; ring

/-- Exact scalar multiplication count for the data-aggregation phase forming all `N` Gram products
`D(k)ᵀ D(k)` (`(p + q) × L` by `L × (p + q)`) and right-hand sides `D(k)ᵀ X'(k)ᵀ` (`(p + q) × L`
by `L × p`). -/
def cosmicDataPrepMulCount (N L p q : ℕ) : ℕ :=
  N * (L * (p + q) ^ 2 + L * (p + q) * p)

/-- Definitional unfolding of `cosmicDataPrepMulCount`. -/
theorem cosmicDataPrepMulCount_def (N L p q : ℕ) :
    cosmicDataPrepMulCount N L p q = N * (L * (p + q) ^ 2 + L * (p + q) * p) := rfl

/-- Factored form `cosmicDataPrepMulCount N L p q = N * (L * (p + q) * (2 * p + q))`. -/
theorem cosmicDataPrepMulCount_eq_factored (N L p q : ℕ) :
    cosmicDataPrepMulCount N L p q = N * (L * (p + q) * (2 * p + q)) := by
  rw [cosmicDataPrepMulCount_def]; ring

/-- Exact additivity of `cosmicDataPrepMulCount` in the horizon length `N`. -/
theorem cosmicDataPrepMulCount_add (N₁ N₂ L p q : ℕ) :
    cosmicDataPrepMulCount (N₁ + N₂) L p q =
      cosmicDataPrepMulCount N₁ L p q + cosmicDataPrepMulCount N₂ L p q := by
  rw [cosmicDataPrepMulCount_def, cosmicDataPrepMulCount_def, cosmicDataPrepMulCount_def]; ring

/-- Exact scalar linearity of `cosmicDataPrepMulCount` in the horizon length `N`. -/
theorem cosmicDataPrepMulCount_mul (c N L p q : ℕ) :
    cosmicDataPrepMulCount (c * N) L p q = c * cosmicDataPrepMulCount N L p q := by
  rw [cosmicDataPrepMulCount_def, cosmicDataPrepMulCount_def]; ring

/-- Exact scalar multiplication count for the post-aggregation block-$LU$ forward and backward
sweeps: for `N > 0`, `k = 0` computes `Λ_0⁻¹` and `Λ_0⁻¹ Θ_0`; each of the `N - 1` interior
forward steps computes `λ_k^2`, `λ_k^2 • Λ_{k-1}⁻¹`, `λ_k • Y_{k-1}`, `Λ_k⁻¹`, and
`Λ_k⁻¹ (Θ_k + λ_k Y_{k-1})`; `C(N - 1) ← Y_{N - 1}` performs zero multiplications; and each of
the `N - 1` backward steps computes `(λ_{k+1} • Λ_k⁻¹) * C(k + 1)`. -/
def cosmicSweepMulCount (N p q : ℕ) : ℕ :=
  if N = 0 then 0
  else
    ((p + q) ^ 3 + p * (p + q) ^ 2) +
      (N - 1) * (1 + (p + q) ^ 2 + p * (p + q) + (p + q) ^ 3 + p * (p + q) ^ 2) +
      (N - 1) * ((p + q) ^ 2 + p * (p + q) ^ 2)

/-- Definitional unfolding of `cosmicSweepMulCount`. -/
theorem cosmicSweepMulCount_def (N p q : ℕ) :
    cosmicSweepMulCount N p q =
      if N = 0 then 0
      else
        ((p + q) ^ 3 + p * (p + q) ^ 2) +
          (N - 1) * (1 + (p + q) ^ 2 + p * (p + q) + (p + q) ^ 3 + p * (p + q) ^ 2) +
          (N - 1) * ((p + q) ^ 2 + p * (p + q) ^ 2) := rfl

/-- Evaluation of `cosmicSweepMulCount` at `N = 0`. -/
@[simp, grind =]
lemma cosmicSweepMulCount_zero (p q : ℕ) : cosmicSweepMulCount 0 p q = 0 := rfl

/-- Single-step (`N = 1`) sweep count: only `Λ_0⁻¹` and `Λ_0⁻¹ Θ_0` are performed, with zero
forward or backward coupling steps. -/
@[simp, grind =]
lemma cosmicSweepMulCount_one (p q : ℕ) :
    cosmicSweepMulCount 1 p q = (p + q) ^ 3 + p * (p + q) ^ 2 := by
  simp [cosmicSweepMulCount]

/-- Evaluation of `cosmicSweepMulCount` at `m + 1`. -/
theorem cosmicSweepMulCount_succ (m p q : ℕ) :
    cosmicSweepMulCount (m + 1) p q =
      ((p + q) ^ 3 + p * (p + q) ^ 2) +
        m * (1 + (p + q) ^ 2 + p * (p + q) + (p + q) ^ 3 + p * (p + q) ^ 2) +
        m * ((p + q) ^ 2 + p * (p + q) ^ 2) := by
  simp [cosmicSweepMulCount]

/-- Total scalar multiplication count of the complete COSMIC procedure from raw trajectory matrices
`(D, X')`, summing data preparation and the block-$LU$ forward/backward sweeps. -/
def cosmicTotalMulCount (N L p q : ℕ) : ℕ :=
  cosmicDataPrepMulCount N L p q + cosmicSweepMulCount N p q

/-- Definitional unfolding of `cosmicTotalMulCount`. -/
theorem cosmicTotalMulCount_def (N L p q : ℕ) :
    cosmicTotalMulCount N L p q = cosmicDataPrepMulCount N L p q + cosmicSweepMulCount N p q := rfl

/-- Total scalar multiplication count with diagonal block preconditioning, adding `N` inversions
`S_{kk}⁻¹`, `N` right-hand-side products `S_{kk}⁻¹ Θ_k`, and `2 * (N - 1)` off-diagonal scalings
`S_{ii}⁻¹ (-λ I)` before the block-$LU$ sweep. -/
def precondTotalMulCount (N L p q : ℕ) : ℕ :=
  cosmicDataPrepMulCount N L p q + N * ((p + q) ^ 3 + p * (p + q) ^ 2) +
    2 * (N - 1) * (p + q) ^ 2 + cosmicSweepMulCount N p q

/-- Definitional unfolding of `precondTotalMulCount`. -/
theorem precondTotalMulCount_def (N L p q : ℕ) :
    precondTotalMulCount N L p q =
      cosmicDataPrepMulCount N L p q + N * ((p + q) ^ 3 + p * (p + q) ^ 2) +
        2 * (N - 1) * (p + q) ^ 2 + cosmicSweepMulCount N p q := rfl

/-- For any controlled LTV system (`1 ≤ q`) and positive horizon `0 < N`, the exact post-aggregation
sweep count `cosmicSweepMulCount N p q` is strictly smaller than `paperCosmicMulCount N p q` because
the boundary steps `k = 0` and `k = N - 1` omit interior coupling multiplications. -/
theorem cosmicSweepMulCount_lt_paperCosmicMulCount {N : ℕ} (p : ℕ) {q : ℕ}
    (hN : 0 < N) (hq : 1 ≤ q) :
    cosmicSweepMulCount N p q < paperCosmicMulCount N p q := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
  rw [cosmicSweepMulCount_succ, paperCosmicMulCount_def]
  have hexcess :
      ((p + (q' + 1)) ^ 3 + p * (p + (q' + 1)) ^ 2) +
        m * (1 + (p + (q' + 1)) ^ 2 + p * (p + (q' + 1)) +
          (p + (q' + 1)) ^ 3 + p * (p + (q' + 1)) ^ 2) +
        m * ((p + (q' + 1)) ^ 2 + p * (p + (q' + 1)) ^ 2) +
        ((p + 3) * (p + (q' + 1)) ^ 2 + m * (p * q' + p + q' ^ 2 + 2 * q')) =
      (m + 1) * ((p + (q' + 1)) ^ 3 + (2 * p + 3) * (p + (q' + 1)) ^ 2) := by ring
  have hpos : 0 < (p + 3) * (p + (q' + 1)) ^ 2 := Nat.mul_pos (by omega) (by positivity)
  omega

/-- For any controlled LTV system (`1 ≤ q`), `paperCosmicMulCount N p q` upper-bounds the exact
post-aggregation sweep count `cosmicSweepMulCount N p q` for every `N` and `p`. -/
theorem cosmicSweepMulCount_le_paperCosmicMulCount (N p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    cosmicSweepMulCount N p q ≤ paperCosmicMulCount N p q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact le_of_lt (cosmicSweepMulCount_lt_paperCosmicMulCount p hN hq)

/-- At `N = 1`, `cosmicSweepMulCount 1 p q < paperCosmicMulCount 1 p q` holds whenever
`0 < p + q` (even for autonomous systems `q = 0`), witnessing the boundary overcount in isolation.
-/
theorem cosmicSweepMulCount_one_lt_paperCosmicMulCount {p q : ℕ} (hpq : 0 < p + q) :
    cosmicSweepMulCount 1 p q < paperCosmicMulCount 1 p q := by
  rw [cosmicSweepMulCount_one, paperCosmicMulCount_def, one_mul]
  have hex : ((p + q) ^ 3 + p * (p + q) ^ 2) + (p + 3) * (p + q) ^ 2 =
      (p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2 := by ring
  have hpos : 0 < (p + 3) * (p + q) ^ 2 := Nat.mul_pos (by omega) (by positivity)
  omega

/-- Unconditional linear-in-`N` upper bound on `cosmicSweepMulCount` valid for all `N, p, q : ℕ`
(including `q = 0`). -/
theorem cosmicSweepMulCount_linear_upper_bound_general (N p q : ℕ) :
    cosmicSweepMulCount N p q ≤
      N * ((p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 + p * (p + q) + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
    rw [cosmicSweepMulCount_succ]
    have hid :
        ((p + q) ^ 3 + p * (p + q) ^ 2) +
          m * (1 + (p + q) ^ 2 + p * (p + q) + (p + q) ^ 3 + p * (p + q) ^ 2) +
          m * ((p + q) ^ 2 + p * (p + q) ^ 2) +
          ((p + 2) * (p + q) ^ 2 + p * (p + q) + 1) =
        (m + 1) * ((p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 + p * (p + q) + 1) := by ring
    omega

/-- Linear-in-`N` upper bound on the full COSMIC operation count (including data aggregation from
`L` trajectories) for any controlled LTV system (`1 ≤ q`). -/
theorem cosmicTotalMulCount_linear_upper_bound (N L p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    cosmicTotalMulCount N L p q ≤
      N * (L * (p + q) * (2 * p + q) + (p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2) := by
  rw [cosmicTotalMulCount_def, cosmicDataPrepMulCount_eq_factored]
  have hsweep := cosmicSweepMulCount_le_paperCosmicMulCount N p hq
  rw [paperCosmicMulCount_def] at hsweep
  have hdist :
      N * (L * (p + q) * (2 * p + q)) + N * ((p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2) =
        N * (L * (p + q) * (2 * p + q) + (p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2) := by ring
  omega

/-- Unconditional linear-in-`N` upper bound on `cosmicTotalMulCount` valid for all `N, L, p, q : ℕ`
without requiring `1 ≤ q`. -/
theorem cosmicTotalMulCount_linear_upper_bound_general (N L p q : ℕ) :
    cosmicTotalMulCount N L p q ≤
      N * (L * (p + q) * (2 * p + q) + (p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 +
        p * (p + q) + 1) := by
  rw [cosmicTotalMulCount_def, cosmicDataPrepMulCount_eq_factored]
  have hsweep := cosmicSweepMulCount_linear_upper_bound_general N p q
  have hdist :
      N * (L * (p + q) * (2 * p + q)) +
          N * ((p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 + p * (p + q) + 1) =
        N * (L * (p + q) * (2 * p + q) + (p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 +
          p * (p + q) + 1) := by ring
  omega

/-- Linear-in-`N` upper bound on the preconditioned total multiplication count
`precondTotalMulCount` for any controlled LTV system (`1 ≤ q`), confirming that diagonal block
preconditioning preserves `O(N)` scaling in the horizon length. -/
theorem precondTotalMulCount_linear_upper_bound (N L p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    precondTotalMulCount N L p q ≤
      N * (L * (p + q) * (2 * p + q) + 2 * (p + q) ^ 3 + (3 * p + 5) * (p + q) ^ 2) := by
  rw [precondTotalMulCount_def, cosmicDataPrepMulCount_eq_factored]
  have hsweep := cosmicSweepMulCount_le_paperCosmicMulCount N p hq
  rw [paperCosmicMulCount_def] at hsweep
  have hsub : 2 * (N - 1) * (p + q) ^ 2 ≤ 2 * N * (p + q) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le N 1))
  have hdist :
      N * (L * (p + q) * (2 * p + q)) + N * ((p + q) ^ 3 + p * (p + q) ^ 2) +
          2 * N * (p + q) ^ 2 + N * ((p + q) ^ 3 + (2 * p + 3) * (p + q) ^ 2) =
        N * (L * (p + q) * (2 * p + q) + 2 * (p + q) ^ 3 + (3 * p + 5) * (p + q) ^ 2) := by ring
  omega

/-- Unconditional linear-in-`N` upper bound on `precondTotalMulCount` valid for all
`N, L, p, q : ℕ` without requiring `1 ≤ q`. -/
theorem precondTotalMulCount_linear_upper_bound_general (N L p q : ℕ) :
    precondTotalMulCount N L p q ≤
      N * (L * (p + q) * (2 * p + q) + 2 * (p + q) ^ 3 + (3 * p + 4) * (p + q) ^ 2 +
        p * (p + q) + 1) := by
  rw [precondTotalMulCount_def, cosmicDataPrepMulCount_eq_factored]
  have hsweep := cosmicSweepMulCount_linear_upper_bound_general N p q
  have hsub : 2 * (N - 1) * (p + q) ^ 2 ≤ 2 * N * (p + q) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le N 1))
  have hdist :
      N * (L * (p + q) * (2 * p + q)) + N * ((p + q) ^ 3 + p * (p + q) ^ 2) +
          2 * N * (p + q) ^ 2 +
          N * ((p + q) ^ 3 + (2 * p + 2) * (p + q) ^ 2 + p * (p + q) + 1) =
        N * (L * (p + q) * (2 * p + q) + 2 * (p + q) ^ 3 + (3 * p + 4) * (p + q) ^ 2 +
          p * (p + q) + 1) := by ring
  omega

/-- Strict monotonicity of `cosmicTotalMulCount` in the trajectory count `L` whenever `0 < N` and
`0 < p + q`, witnessing that the raw-data aggregation phase strictly depends on `L`. -/
theorem cosmicTotalMulCount_strictMono_L {N p q L₁ L₂ : ℕ}
    (hN : 0 < N) (hpq : 0 < p + q) (hL : L₁ < L₂) :
    cosmicTotalMulCount N L₁ p q < cosmicTotalMulCount N L₂ p q := by
  rw [cosmicTotalMulCount_def, cosmicTotalMulCount_def]
  refine Nat.add_lt_add_right ?_ _
  rw [cosmicDataPrepMulCount_eq_factored, cosmicDataPrepMulCount_eq_factored]
  have hcoef : 0 < (p + q) * (2 * p + q) := Nat.mul_pos hpq (by omega)
  have hmul : L₁ * (p + q) * (2 * p + q) < L₂ * (p + q) * (2 * p + q) := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hL hcoef
  exact Nat.mul_lt_mul_of_pos_left hmul hN

/-- Block-diagonal preconditioner `\mathrm{diag}(S_{kk}⁻¹)` formed from the inverses of the
diagonal blocks `cosmicDiagBlock D lam k`. -/
def cosmicDiagPrecond {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin N × (Fin p ⊕ Fin q)) ℝ :=
  Matrix.of fun iz jw ↦
    if iz.1 = jw.1 then (cosmicDiagBlock D lam iz.1)⁻¹ iz.2 jw.2 else 0

/-- Definitional unfolding of `cosmicDiagPrecond`. -/
theorem cosmicDiagPrecond_def {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) :
    cosmicDiagPrecond D lam = Matrix.of fun iz jw ↦
      if iz.1 = jw.1 then (cosmicDiagBlock D lam iz.1)⁻¹ iz.2 jw.2 else 0 := rfl

/-- Preconditioned subdiagonal block `S^{PC}_{r+1,r} = S_{r+1,r+1}⁻¹ S_{r+1,r}`. -/
def precondOffDiagSubBlock {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (cosmicDiagBlock D lam ⟨r.1 + 1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r

/-- Definitional unfolding of `precondOffDiagSubBlock`. -/
theorem precondOffDiagSubBlock_def {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    precondOffDiagSubBlock D lam r =
      (cosmicDiagBlock D lam ⟨r.1 + 1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r := rfl

/-- Preconditioned superdiagonal block `S^{PC}_{r,r+1} = S_{rr}⁻¹ S_{r,r+1}`. -/
def precondOffDiagSuperBlock {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  (cosmicDiagBlock D lam ⟨r.1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r

/-- Definitional unfolding of `precondOffDiagSuperBlock`. -/
theorem precondOffDiagSuperBlock_def {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (lam : Fin (N - 1) → ℝ) (r : Fin (N - 1)) :
    precondOffDiagSuperBlock D lam r =
      (cosmicDiagBlock D lam ⟨r.1, by omega⟩)⁻¹ * cosmicOffDiagBlock lam r := rfl

/-- Preconditioned right-hand-side block `Θ^{PC}_k = S_{kk}⁻¹ Θ_k`. -/
def diagPrecondStepRHS {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
  (cosmicDiagBlock D lam k)⁻¹ * stepRHS D Xnext k

/-- Definitional unfolding of `diagPrecondStepRHS`. -/
theorem diagPrecondStepRHS_def {N L p q : ℕ} (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ) (lam : Fin (N - 1) → ℝ) (k : Fin N) :
    diagPrecondStepRHS D Xnext lam k = (cosmicDiagBlock D lam k)⁻¹ * stepRHS D Xnext k := rfl

private lemma cosmicDiagPrecond_mul_apply_block {N L p q : ℕ} {β : Type*}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ) (lam : Fin (N - 1) → ℝ)
    (M : Matrix (Fin N × (Fin p ⊕ Fin q)) β ℝ) (k : Fin N) :
    unstackBlocks (cosmicDiagPrecond D lam * M) k =
      (cosmicDiagBlock D lam k)⁻¹ * unstackBlocks M k := by
  ext z j
  rw [unstackBlocks_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k,
    Matrix.mul_apply]
  · simp [cosmicDiagPrecond_def]
  · intro k' _ hk'; simp [cosmicDiagPrecond_def, hk'.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Left-multiplying `systemMat D lam` and `stackedRHS D Xnext` by `cosmicDiagPrecond D lam`
produces unit identity diagonal blocks, `precondOffDiagSubBlock` and `precondOffDiagSuperBlock`
off-diagonal blocks, and `stackBlocks (diagPrecondStepRHS D Xnext lam)`, and yields an equivalent
linear system whenever `∀ r, 0 < lam r` and `IsUnit (systemMat D lam)`. -/
theorem cosmicDiagPrecond_mul_systemMat_mul_eq_iff {N L p q : ℕ}
    (D : Fin N → Matrix (Fin L) (Fin p ⊕ Fin q) ℝ)
    (Xnext : Fin N → Matrix (Fin p) (Fin L) ℝ)
    {lam : Fin (N - 1) → ℝ} (hlam : ∀ r : Fin (N - 1), 0 < lam r)
    (hunit : IsUnit (systemMat D lam))
    (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    cosmicDiagPrecond D lam * stackedRHS D Xnext =
        stackBlocks (diagPrecondStepRHS D Xnext lam) ∧
      (∀ k : Fin N, ∀ z₁ z₂ : Fin p ⊕ Fin q,
        (cosmicDiagPrecond D lam * systemMat D lam) (k, z₁) (k, z₂) =
          (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) z₁ z₂) ∧
      (∀ r : Fin (N - 1), ∀ z₁ z₂ : Fin p ⊕ Fin q,
        (cosmicDiagPrecond D lam * systemMat D lam)
          (⟨r.1 + 1, by omega⟩, z₁) (⟨r.1, by omega⟩, z₂) =
          precondOffDiagSubBlock D lam r z₁ z₂) ∧
      (∀ r : Fin (N - 1), ∀ z₁ z₂ : Fin p ⊕ Fin q,
        (cosmicDiagPrecond D lam * systemMat D lam)
          (⟨r.1, by omega⟩, z₁) (⟨r.1 + 1, by omega⟩, z₂) =
          precondOffDiagSuperBlock D lam r z₁ z₂) ∧
      ((cosmicDiagPrecond D lam * systemMat D lam) * C =
        cosmicDiagPrecond D lam * stackedRHS D Xnext ↔
        systemMat D lam * C = stackedRHS D Xnext) := by
  have hdiag_unit : ∀ k : Fin N, IsUnit (cosmicDiagBlock D lam k).det := fun k ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cosmicDiagBlock_of_isUnit_systemMat D hlam hunit k)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← stackBlocks_unstackBlocks (cosmicDiagPrecond D lam * stackedRHS D Xnext)]
    congr 1; ext k : 1
    rw [cosmicDiagPrecond_mul_apply_block, unstackBlocks_stackedRHS]; rfl
  · intro k z₁ z₂
    have hentry := congr_fun (congr_fun
      (cosmicDiagPrecond_mul_apply_block D lam (systemMat D lam) k) z₁) (k, z₂)
    rw [unstackBlocks_apply] at hentry
    rw [hentry, Matrix.mul_apply]
    have hsame :
        (∑ w : Fin p ⊕ Fin q, (cosmicDiagBlock D lam k)⁻¹ z₁ w *
          unstackBlocks (systemMat D lam) k w (k, z₂)) =
        ((cosmicDiagBlock D lam k)⁻¹ * cosmicDiagBlock D lam k) z₁ z₂ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [unstackBlocks_apply, systemMat_apply_same]
    rw [hsame, Matrix.nonsing_inv_mul _ (hdiag_unit k)]
  · intro r z₁ z₂
    have hentry := congr_fun (congr_fun
      (cosmicDiagPrecond_mul_apply_block D lam (systemMat D lam) ⟨r.1 + 1, by omega⟩) z₁)
      (⟨r.1, by omega⟩, z₂)
    rw [unstackBlocks_apply] at hentry
    rw [hentry, precondOffDiagSubBlock_def, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [unstackBlocks_apply, systemMat_apply_succ_left D lam r w z₂]
  · intro r z₁ z₂
    have hentry := congr_fun (congr_fun
      (cosmicDiagPrecond_mul_apply_block D lam (systemMat D lam) ⟨r.1, by omega⟩) z₁)
      (⟨r.1 + 1, by omega⟩, z₂)
    rw [unstackBlocks_apply] at hentry
    rw [hentry, precondOffDiagSuperBlock_def, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [unstackBlocks_apply, systemMat_apply_succ_right D lam r w z₂]
  · refine ⟨fun h ↦ ?_, fun h ↦ by rw [Matrix.mul_assoc, h]⟩
    rw [Matrix.mul_assoc] at h
    rw [← stackBlocks_unstackBlocks (systemMat D lam * C),
      ← stackBlocks_unstackBlocks (stackedRHS D Xnext)]
    congr 1; ext k : 1
    have hk := congr_arg (fun M ↦ unstackBlocks M k) h
    rw [cosmicDiagPrecond_mul_apply_block, cosmicDiagPrecond_mul_apply_block] at hk
    have hmul := congr_arg (fun B ↦ cosmicDiagBlock D lam k * B) hk
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdiag_unit k), Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdiag_unit k), Matrix.one_mul] at hmul

/-- Post-aggregation trajectory-count invariance: once the step Gram matrices `(D k)ᵀ * D k` and
step right-hand sides `stepRHS D Xnext k` are formed, `cosmicAlg` depends solely on those
`(p + q) × (p + q)` and `(p + q) × p` summary blocks and is invariant even across datasets with
different trajectory counts `L₁` and `L₂`. -/
theorem cosmicAlg_congr_of_stepGram_and_stepRHS {N L₁ L₂ p q : ℕ}
    (D₁ : Fin N → Matrix (Fin L₁) (Fin p ⊕ Fin q) ℝ)
    (Xnext₁ : Fin N → Matrix (Fin p) (Fin L₁) ℝ)
    (D₂ : Fin N → Matrix (Fin L₂) (Fin p ⊕ Fin q) ℝ)
    (Xnext₂ : Fin N → Matrix (Fin p) (Fin L₂) ℝ)
    (lam : Fin (N - 1) → ℝ)
    (hgram : ∀ k : Fin N, (D₁ k)ᵀ * D₁ k = (D₂ k)ᵀ * D₂ k)
    (hrhs : ∀ k : Fin N, stepRHS D₁ Xnext₁ k = stepRHS D₂ Xnext₂ k) :
    cosmicAlg D₁ Xnext₁ lam = cosmicAlg D₂ Xnext₂ lam := by
  have hdiag : ∀ k : Fin N, cosmicDiagBlock D₁ lam k = cosmicDiagBlock D₂ lam k := fun k ↦ by
    rw [cosmicDiagBlock_def, cosmicDiagBlock_def, hgram k]
  have hlam_piv : cosmicLambda D₁ lam = cosmicLambda D₂ lam := by
    ext ⟨j, hj⟩ : 1
    induction j with
    | zero => rw [cosmicLambda_zero hj, cosmicLambda_zero hj, hdiag]
    | succ j ih => rw [cosmicLambda_succ, cosmicLambda_succ, hdiag, ih (by omega)]
  have hY : cosmicY D₁ Xnext₁ lam = cosmicY D₂ Xnext₂ lam := by
    ext ⟨j, hj⟩ : 1
    induction j with
    | zero => rw [cosmicY_zero hj, cosmicY_zero hj, hlam_piv, hrhs]
    | succ j ih => rw [cosmicY_succ, cosmicY_succ, hlam_piv, hrhs, ih (by omega)]
  have hblk : cosmicBlock D₁ Xnext₁ lam = cosmicBlock D₂ Xnext₂ lam := by
    ext k : 1; simp only [cosmicBlock_def, hY, hlam_piv]
  rw [cosmicAlg_def, cosmicAlg_def, hblk]

/-- Compiling sensitivity counterexample on genuine noiseless LTV trajectories (`N = 2`, `L = 2`,
`p = 1`, `q = 1`, `λ = 1`): two datasets `(x, u)` and `(x', u)` with identical first trajectory
`x 0 = x' 0`, identical controls `u`, positive-definite empirical covariances
`(empiricalCov x u).PosDef` and `(empiricalCov x' u).PosDef`, and genuinely time-varying dynamics
produce distinct COSMIC estimates `cosmicAlg ... x ... ≠ cosmicAlg ... x' ...`, demonstrating that
`cosmicAlg` from raw `(D, X')` depends nontrivially on trajectory `ℓ = 1`. -/
theorem cosmicAlg_trajectory_sensitivity_counterexample :
    let A_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) • 1
    let B₁ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else 0
    let B₂ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x₀ : Fin 2 → Fin 1 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
    let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 1 then 1 else 0
    let x : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B₁ (x₀ ℓ) (u ℓ)
    let x' : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B₂ (x₀ ℓ) (u ℓ)
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    x 0 = x' 0 ∧
      (∀ ℓ : Fin 2, IsLTVTrajectory A_gt B₁ (x ℓ) (u ℓ)) ∧
      (∀ ℓ : Fin 2, IsLTVTrajectory A_gt B₂ (x' ℓ) (u ℓ)) ∧
      (empiricalCov x u).PosDef ∧
      (empiricalCov x' u).PosDef ∧
      cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam ≠
        cosmicAlg (stepDataMat x' u) (nextStateDataMat x') lam := by
  dsimp only
  let A_gt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else (2 : ℝ) • 1
  let B₁ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else 0
  let B₂ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let x₀ : Fin 2 → Fin 1 → ℝ := fun ℓ _ ↦ if ℓ = 0 then 1 else 0
  let u : Fin 2 → Fin 2 → Fin 1 → ℝ := fun ℓ k _ ↦ if ℓ = 1 ∧ k = 1 then 1 else 0
  let x : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B₁ (x₀ ℓ) (u ℓ)
  let x' : Fin 2 → Fin 3 → Fin 1 → ℝ := fun ℓ ↦ ltvRollout A_gt B₂ (x₀ ℓ) (u ℓ)
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  have htraj₁ : ∀ ℓ : Fin 2, IsLTVTrajectory A_gt B₁ (x ℓ) (u ℓ) := fun ℓ ↦
    (isLTVTrajectory_iff_eq_ltvRollout A_gt B₁ (x ℓ) (u ℓ)).mpr (by simp [x])
  have htraj₂ : ∀ ℓ : Fin 2, IsLTVTrajectory A_gt B₂ (x' ℓ) (u ℓ) := fun ℓ ↦
    (isLTVTrajectory_iff_eq_ltvRollout A_gt B₂ (x' ℓ) (u ℓ)).mpr (by simp [x'])
  have hu0 : ∀ k : Fin 2, u 0 k = 0 := fun k ↦ by ext i; simp [u]
  have hx0_eq : x 0 = x' 0 := by
    ext k : 1
    refine Fin.induction ?_ ?_ k
    · simp [x, x']
    · intro j ih
      change ltvRollout A_gt B₁ (x₀ 0) (u 0) j.succ = ltvRollout A_gt B₂ (x₀ 0) (u 0) j.succ
      rw [ltvRollout_succ, ltvRollout_succ, ltvStep_apply, ltvStep_apply, hu0 j,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]
      exact congr_arg _ ih
  have hx00 : x 0 0 = fun _ ↦ 1 := by ext i; simp [x, x₀]
  have hx10 : x 1 0 = 0 := by ext i; simp [x, x₀]
  have hx'10 : x' 1 0 = 0 := by ext i; simp [x', x₀]
  have hu10 : u 1 0 = 0 := by ext i; simp [u]
  have hx11 : x 1 1 = 0 := by
    change ltvRollout A_gt B₁ (x₀ 1) (u 1) (Fin.succ 0) = 0
    rw [ltvRollout_succ, Fin.castSucc_zero, ltvRollout_zero]
    have h0 : x₀ 1 = 0 := by ext i; simp [x₀]
    rw [h0, hu10, ltvStep_apply, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hx'11 : x' 1 1 = 0 := by
    change ltvRollout A_gt B₂ (x₀ 1) (u 1) (Fin.succ 0) = 0
    rw [ltvRollout_succ, Fin.castSucc_zero, ltvRollout_zero]
    have h0 : x₀ 1 = 0 := by ext i; simp [x₀]
    rw [h0, hu10, ltvStep_apply, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hstep_eq : stepDataMat x u = stepDataMat x' u := by
    ext k ℓ z
    fin_cases ℓ
    · simp [stepDataMat_apply, jointSampleVec_def, hx0_eq]
    · fin_cases k
      · rcases z with i | j <;> simp [stepDataMat_apply, hx10, hx'10]
      · rcases z with i | j <;> simp [stepDataMat_apply, Fin.castSucc_one, hx11, hx'11]
  have hcov_eq : empiricalCov x u = empiricalCov x' u := by
    have hns1 := nsmul_empiricalCov_eq_sum_transpose_mul x u
    have hns2 := nsmul_empiricalCov_eq_sum_transpose_mul x' u
    rw [hstep_eq] at hns1
    have heq2 : (2 : ℝ) • empiricalCov x u = (2 : ℝ) • empiricalCov x' u := hns1.trans hns2.symm
    ext z₁ z₂
    have hij := congr_fun (congr_fun heq2 z₁) z₂
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    linarith
  have hcov_pd : (empiricalCov x u).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalCov x u) fun v hv ↦ ?_
    have hns := nsmul_dotProduct_mulVec_empiricalCov x u v
    change (2 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) =
      ∑ k : Fin 2, ∑ ℓ : Fin 2, (dotProduct (jointSampleVec x u ℓ k) v) ^ 2 at hns
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hns
    have hd00 : dotProduct (jointSampleVec x u 0 0) v = v (Sum.inl 0) := by
      simp [jointSampleVec_def, dotProduct, hx00, u]
    have hd11 : dotProduct (jointSampleVec x u 1 1) v = v (Sum.inr 0) := by
      simp [jointSampleVec_def, dotProduct, Fin.castSucc_one, hx11, u]
    have hpos2 : 0 < (2 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) := by
      rw [hns, hd00, hd11]
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
      rcases z with i | j
      · fin_cases i
        simp only [Fin.zero_eta, Pi.zero_apply] at hz
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (dotProduct (jointSampleVec x u 1 0) v),
          sq_nonneg (dotProduct (jointSampleVec x u 0 1) v), sq_nonneg (v (Sum.inr 0))]
      · fin_cases j
        simp only [Fin.zero_eta, Pi.zero_apply] at hz
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (dotProduct (jointSampleVec x u 1 0) v),
          sq_nonneg (dotProduct (jointSampleVec x u 0 1) v), sq_nonneg (v (Sum.inl 0))]
    simp only [star_trivial]
    linarith
  have hcov'_pd : (empiricalCov x' u).PosDef := hcov_eq ▸ hcov_pd
  have hne :
      cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam ≠
        cosmicAlg (stepDataMat x' u) (nextStateDataMat x') lam := by
    intro heq
    have hlam_pos : ∀ r : Fin 1, 0 < lam r := fun _ ↦ zero_lt_one
    have hsys1 := systemMat_mul_cosmicAlg_of_posDef_empiricalCov (by omega) x u hlam_pos hcov_pd
    have hsys2 :=
      systemMat_mul_cosmicAlg_of_posDef_empiricalCov (by omega) x' u hlam_pos hcov'_pd
    rw [← heq, ← hstep_eq, hsys1] at hsys2
    have hent := congr_fun (congr_fun hsys2 (1, Sum.inr 0)) 0
    have hx12 : x 1 2 0 = 0 := by
      have h := congr_fun (htraj₁ 1 1) 0
      rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, Fin.castSucc_one, hx11, ltvStep_apply,
        Matrix.mulVec_zero, zero_add] at h
      simpa [B₁, Matrix.mulVec, dotProduct] using h
    have hx'12 : x' 1 2 0 = 1 := by
      have h := congr_fun (htraj₂ 1 1) 0
      rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, Fin.castSucc_one, hx'11, ltvStep_apply,
        Matrix.mulVec_zero, zero_add] at h
      simpa [B₂, u, Matrix.mulVec, dotProduct] using h
    have hL : stackedRHS (stepDataMat x u) (nextStateDataMat x) (1, Sum.inr 0) 0 = 0 := by
      rw [stackedRHS_def, stackBlocks_apply, stepRHS_def, Matrix.mul_apply, Fin.sum_univ_two]
      simp [u, show (Fin.succ 1 : Fin 3) = 2 from rfl, hx12]
    have hR : stackedRHS (stepDataMat x u) (nextStateDataMat x') (1, Sum.inr 0) 0 = 1 := by
      rw [stackedRHS_def, stackBlocks_apply, stepRHS_def, Matrix.mul_apply, Fin.sum_univ_two]
      simp [u, show (Fin.succ 1 : Fin 3) = 2 from rfl, hx'12]
    rw [hL, hR] at hent
    norm_num at hent
  exact ⟨hx0_eq, htraj₁, htraj₂, hcov_pd, hcov'_pd, hne⟩

end ComplexityAndPreconditioning

/-! ### 3. Validation Metrics: Estimation Error and Prediction Error -/

section ValidationMetrics

variable {N p q : ℕ}

/-- Frobenius estimation error `‖C_hat - C_gt‖_F` between an estimated stacked parameter matrix
`C_hat` and a ground-truth stacked parameter matrix `C_gt`. -/
def estimationError (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) : ℝ :=
  ‖C_hat - C_gt‖

/-- Definitional unfolding of `estimationError`. -/
theorem estimationError_def (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    estimationError C_hat C_gt = ‖C_hat - C_gt‖ := rfl

/-- Nonnegativity of `estimationError`. -/
theorem estimationError_nonneg (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    0 ≤ estimationError C_hat C_gt := norm_nonneg _

/-- Self-error vanishes: `estimationError C C = 0`. -/
@[simp, grind =]
lemma estimationError_self (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    estimationError C C = 0 := by simp [estimationError]

/-- Symmetry of `estimationError`. -/
theorem estimationError_comm (C₁ C₂ : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    estimationError C₁ C₂ = estimationError C₂ C₁ := norm_sub_rev C₁ C₂

/-- `estimationError C_hat C_gt = 0` holds if and only if `C_hat = C_gt`. -/
@[simp, grind =]
theorem estimationError_eq_zero_iff
    (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    estimationError C_hat C_gt = 0 ↔ C_hat = C_gt := by
  rw [estimationError_def, norm_eq_zero, sub_eq_zero]

/-- Single-step Frobenius estimation error `‖C_hat(k) - C_gt(k)‖_F` at time step `k`. -/
def stepEstimationError (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (k : Fin N) : ℝ :=
  ‖unstackBlocks C_hat k - unstackBlocks C_gt k‖

/-- Definitional unfolding of `stepEstimationError`. -/
theorem stepEstimationError_def (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (k : Fin N) :
    stepEstimationError C_hat C_gt k = ‖unstackBlocks C_hat k - unstackBlocks C_gt k‖ := rfl

/-- Nonnegativity of `stepEstimationError`. -/
theorem stepEstimationError_nonneg (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ)
    (k : Fin N) :
    0 ≤ stepEstimationError C_hat C_gt k := norm_nonneg _

/-- Self-error vanishes at every step `k`. -/
@[simp, grind =]
lemma stepEstimationError_self (C : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (k : Fin N) :
    stepEstimationError C C k = 0 := by simp [stepEstimationError]

/-- `stepEstimationError C_hat C_gt k = 0` holds if and only if the `k`-th blocks coincide. -/
@[simp, grind =]
theorem stepEstimationError_eq_zero_iff
    (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (k : Fin N) :
    stepEstimationError C_hat C_gt k = 0 ↔ unstackBlocks C_hat k = unstackBlocks C_gt k := by
  rw [stepEstimationError_def, norm_eq_zero, sub_eq_zero]

/-- Squared global Frobenius estimation error equals the sum of squared stepwise estimation errors
across the `N` time steps. -/
theorem estimationError_sq_eq_sum_stepEstimationError_sq
    (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) :
    estimationError C_hat C_gt ^ 2 = ∑ k : Fin N, stepEstimationError C_hat C_gt k ^ 2 := by
  rw [estimationError_def, frobenius_norm_sq_eq_sum_unstackBlocks (C_hat - C_gt)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [unstackBlocks_sub, stepEstimationError_def]

/-- Every single-step estimation error is bounded above by the full-horizon `estimationError`. -/
theorem stepEstimationError_le_estimationError
    (C_hat C_gt : Matrix (Fin N × (Fin p ⊕ Fin q)) (Fin p) ℝ) (k : Fin N) :
    stepEstimationError C_hat C_gt k ≤ estimationError C_hat C_gt := by
  have hsq : stepEstimationError C_hat C_gt k ^ 2 ≤ estimationError C_hat C_gt ^ 2 := by
    rw [estimationError_sq_eq_sum_stepEstimationError_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hnn1 := stepEstimationError_nonneg C_hat C_gt k
  have hnn2 := estimationError_nonneg C_hat C_gt
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  nlinarith

private lemma frobenius_norm_sq_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]

/-- Decomposition of squared stepwise estimation error into squared Frobenius errors of the state
matrix `Â(k) - A_gt(k)` and control matrix `B̂(k) - B_gt(k)`. -/
theorem stepEstimationError_paramBlock_sq
    (A_hat A_gt : Fin N → Matrix (Fin p) (Fin p) ℝ)
    (B_hat B_gt : Fin N → Matrix (Fin p) (Fin q) ℝ) (k : Fin N) :
    stepEstimationError (stackBlocks (paramBlock A_hat B_hat))
        (stackBlocks (paramBlock A_gt B_gt)) k ^ 2 =
      ‖A_hat k - A_gt k‖ ^ 2 + ‖B_hat k - B_gt k‖ ^ 2 := by
  rw [stepEstimationError_def, unstackBlocks_stackBlocks, unstackBlocks_stackBlocks,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_sum_type]
  congr 1 <;> rw [Finset.sum_comm] <;> rfl

/-- Euclidean `ℓ_2` next-state prediction error `‖x̂(k + 1) - x(k + 1)‖_2` on
`EuclideanSpace ℝ (Fin p)` at time step `k`. -/
def predictionError (x_hat x_true : Fin (N + 1) → Fin p → ℝ) (k : Fin N) : ℝ :=
  ‖WithLp.toLp 2 (x_hat k.succ - x_true k.succ)‖

/-- Definitional unfolding of `predictionError`. -/
theorem predictionError_def (x_hat x_true : Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    predictionError x_hat x_true k = ‖WithLp.toLp 2 (x_hat k.succ - x_true k.succ)‖ := rfl

/-- Nonnegativity of `predictionError`. -/
theorem predictionError_nonneg (x_hat x_true : Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    0 ≤ predictionError x_hat x_true k := norm_nonneg _

/-- Self-prediction error vanishes at every step `k`. -/
@[simp, grind =]
lemma predictionError_self (x : Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    predictionError x x k = 0 := by simp [predictionError]

private lemma euclidean_toLp_norm_sq {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : α, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp [dotProduct, sq]

/-- Squared Euclidean prediction error equals `∑ i : Fin p, (x_hat (k + 1) i - x_true (k + 1) i)^2`.
-/
theorem predictionError_sq_eq_sum (x_hat x_true : Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    predictionError x_hat x_true k ^ 2 =
      ∑ i : Fin p, (x_hat k.succ i - x_true k.succ i) ^ 2 := by
  rw [predictionError_def, euclidean_toLp_norm_sq]; rfl

/-- `predictionError x_hat x_true k = 0` holds if and only if `x_hat (k + 1) = x_true (k + 1)`. -/
@[simp, grind =]
theorem predictionError_eq_zero_iff (x_hat x_true : Fin (N + 1) → Fin p → ℝ) (k : Fin N) :
    predictionError x_hat x_true k = 0 ↔ x_hat k.succ = x_true k.succ := by
  rw [predictionError_def, norm_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (congr_arg WithLp.ofLp h), fun h ↦ by simp [h]⟩

/-- One-step Cauchy–Schwarz prediction-error bound: if `x_hat` and `x_true` follow estimated
dynamics `(A_hat, B_hat)` and ground-truth dynamics `(A_gt, B_gt)` under input `u` and agree at
step `k`, then `‖x̂(k + 1) - x(k + 1)‖_2` is bounded by `‖C_hat(k) - C_gt(k)‖_F` times the
Euclidean norm `‖[x(k); u(k)]‖_2` of the joint state-control vector. -/
theorem predictionError_le_stepEstimationError_mul
    {A_hat A_gt : Fin N → Matrix (Fin p) (Fin p) ℝ}
    {B_hat B_gt : Fin N → Matrix (Fin p) (Fin q) ℝ}
    {x_hat x_true : Fin (N + 1) → Fin p → ℝ} {u : Fin N → Fin q → ℝ}
    (h_hat : IsLTVTrajectory A_hat B_hat x_hat u)
    (h_true : IsLTVTrajectory A_gt B_gt x_true u)
    {k : Fin N} (hxk : x_hat k.castSucc = x_true k.castSucc) :
    predictionError x_hat x_true k ≤
      stepEstimationError (stackBlocks (paramBlock A_hat B_hat))
        (stackBlocks (paramBlock A_gt B_gt)) k *
        ‖WithLp.toLp 2 (Sum.elim (x_true k.castSucc) (u k))‖ := by
  let ΔC : Matrix (Fin p ⊕ Fin q) (Fin p) ℝ :=
    paramBlock A_hat B_hat k - paramBlock A_gt B_gt k
  let z : Fin p ⊕ Fin q → ℝ := Sum.elim (x_true k.castSucc) (u k)
  let z_lp : EuclideanSpace ℝ (Fin p ⊕ Fin q) := WithLp.toLp 2 z
  have hcoord : ∀ i : Fin p,
      x_hat k.succ i - x_true k.succ i =
        ⟪(WithLp.toLp 2 fun w ↦ ΔC w i : EuclideanSpace ℝ (Fin p ⊕ Fin q)), z_lp⟫_ℝ := by
    intro i
    have h1 := congr_fun (h_hat k) i
    have h2 := congr_fun (h_true k) i
    rw [h1, h2, hxk, ltvStep_apply, ltvStep_apply, Pi.add_apply, Pi.add_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    dsimp only [z_lp, z]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ΔC, Matrix.sub_apply,
      paramBlock_apply_inl, paramBlock_apply_inr, Sum.elim_inl, Sum.elim_inr]
    have hA :
        (∑ r : Fin p, A_hat k i r * x_true k.castSucc r) -
            (∑ r : Fin p, A_gt k i r * x_true k.castSucc r) =
          ∑ r : Fin p, x_true k.castSucc r * (A_hat k i r - A_gt k i r) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hB :
        (∑ s : Fin q, B_hat k i s * u k s) - (∑ s : Fin q, B_gt k i s * u k s) =
          ∑ s : Fin q, u k s * (B_hat k i s - B_gt k i s) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    linarith [hA, hB]
  have hcs_sq : ∀ i : Fin p,
      (x_hat k.succ i - x_true k.succ i) ^ 2 ≤
        ‖(WithLp.toLp 2 fun w ↦ ΔC w i : EuclideanSpace ℝ (Fin p ⊕ Fin q))‖ ^ 2 *
          ‖z_lp‖ ^ 2 := by
    intro i
    rw [hcoord i, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hsum_le :
      predictionError x_hat x_true k ^ 2 ≤
        (stepEstimationError (stackBlocks (paramBlock A_hat B_hat))
          (stackBlocks (paramBlock A_gt B_gt)) k * ‖z_lp‖) ^ 2 := by
    rw [predictionError_sq_eq_sum]
    calc
      ∑ i : Fin p, (x_hat k.succ i - x_true k.succ i) ^ 2
        ≤ ∑ i : Fin p,
            ‖(WithLp.toLp 2 fun w ↦ ΔC w i : EuclideanSpace ℝ (Fin p ⊕ Fin q))‖ ^ 2 *
              ‖z_lp‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hcs_sq i
      _ = (∑ i : Fin p,
            ‖(WithLp.toLp 2 fun w ↦ ΔC w i : EuclideanSpace ℝ (Fin p ⊕ Fin q))‖ ^ 2) *
            ‖z_lp‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ‖ΔC‖ ^ 2 * ‖z_lp‖ ^ 2 := by
          congr 1; simp_rw [euclidean_toLp_norm_sq]; rw [Finset.sum_comm, frobenius_norm_sq_eq_sum]
      _ = (stepEstimationError (stackBlocks (paramBlock A_hat B_hat))
            (stackBlocks (paramBlock A_gt B_gt)) k * ‖z_lp‖) ^ 2 := by
          rw [stepEstimationError_def, unstackBlocks_stackBlocks, unstackBlocks_stackBlocks,
            mul_pow]
  have hnnL := predictionError_nonneg x_hat x_true k
  have hnnR :
      0 ≤ stepEstimationError (stackBlocks (paramBlock A_hat B_hat))
        (stackBlocks (paramBlock A_gt B_gt)) k * ‖z_lp‖ :=
    mul_nonneg (stepEstimationError_nonneg _ _ k) (norm_nonneg _)
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  nlinarith

/-- Global-error corollary of the one-step Cauchy–Schwarz bound replacing `stepEstimationError`
with the full-horizon `estimationError`. -/
theorem predictionError_le_estimationError_mul
    {A_hat A_gt : Fin N → Matrix (Fin p) (Fin p) ℝ}
    {B_hat B_gt : Fin N → Matrix (Fin p) (Fin q) ℝ}
    {x_hat x_true : Fin (N + 1) → Fin p → ℝ} {u : Fin N → Fin q → ℝ}
    (h_hat : IsLTVTrajectory A_hat B_hat x_hat u)
    (h_true : IsLTVTrajectory A_gt B_gt x_true u)
    {k : Fin N} (hxk : x_hat k.castSucc = x_true k.castSucc) :
    predictionError x_hat x_true k ≤
      estimationError (stackBlocks (paramBlock A_hat B_hat))
        (stackBlocks (paramBlock A_gt B_gt)) *
        ‖WithLp.toLp 2 (Sum.elim (x_true k.castSucc) (u k))‖ :=
  (predictionError_le_stepEstimationError_mul h_hat h_true hxk).trans
    (mul_le_mul_of_nonneg_right (stepEstimationError_le_estimationError _ _ k) (norm_nonneg _))

/-- Zero estimation error implies zero prediction error across the entire horizon when the
estimated and true trajectories start from the same initial state `x_hat 0 = x_true 0`. -/
theorem predictionError_eq_zero_of_estimationError_eq_zero
    {A_hat A_gt : Fin N → Matrix (Fin p) (Fin p) ℝ}
    {B_hat B_gt : Fin N → Matrix (Fin p) (Fin q) ℝ}
    {x_hat x_true : Fin (N + 1) → Fin p → ℝ} {u : Fin N → Fin q → ℝ}
    (h_hat : IsLTVTrajectory A_hat B_hat x_hat u)
    (h_true : IsLTVTrajectory A_gt B_gt x_true u)
    (hx0 : x_hat 0 = x_true 0)
    (herr : estimationError (stackBlocks (paramBlock A_hat B_hat))
      (stackBlocks (paramBlock A_gt B_gt)) = 0) :
    ∀ k : Fin N, predictionError x_hat x_true k = 0 := by
  have hC := (estimationError_eq_zero_iff _ _).mp herr
  have hAB : ∀ k : Fin N, (A_hat k, B_hat k) = (A_gt k, B_gt k) := fun k ↦
    paramBlockLinearEquiv.injective (by
      simpa [paramBlock_eq_paramBlockLinearEquiv] using congr_arg (fun M ↦ unstackBlocks M k) hC)
  have hA : A_hat = A_gt := funext fun k ↦ congr_arg Prod.fst (hAB k)
  have hB : B_hat = B_gt := funext fun k ↦ congr_arg Prod.snd (hAB k)
  have hx_eq : x_hat = x_true := by
    rw [(isLTVTrajectory_iff_eq_ltvRollout A_hat B_hat x_hat u).mp h_hat,
      (isLTVTrajectory_iff_eq_ltvRollout A_gt B_gt x_true u).mp h_true, hA, hB, hx0]
  intro k; rw [hx_eq, predictionError_self]

end ValidationMetrics

/-! ### 4. Non-Degenerate Multi-Step Controlled LTV Intended-Domain Witness -/

section IntendedDomainWitness

/-- Non-degenerate multi-step controlled LTV intended-domain witness (`N = 3`, `L = 3`, `p = 2`,
`q = 1`) simultaneously inhabiting all standing assumptions of the identifiability and COSMIC
closed-form optimality theorems: genuinely time-varying state matrices `A_gt 0 ≠ A_gt 1`, active
control channel `B_gt 0 ≠ 0`, non-constant positive regularization schedule `lam 0 ≠ lam 1` with
`∀ r, 0 < lam r`, positive-definite empirical covariance, `p + q = 3` linearly independent joint
state-control sample vectors, positive-definite `systemMat` and COSMIC Schur pivots `cosmicLambda`,
and a unique nonzero closed-form global minimizer `cosmicAlg ... ≠ 0`. -/
theorem cosmic_multistep_ltv_nonvacuity :
    let A_gt : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      if k = 0 then Matrix.of fun i j ↦ if i = j then 1 else 0
      else if k = 1 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 2 else 0
      else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
    let B_gt : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
      if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 1 else 0
      else Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let lam : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 2
    let x₀ : Fin 3 → Fin 2 → ℝ := fun ℓ i ↦
      if ℓ = 0 ∧ i = 0 then 1 else if ℓ = 1 ∧ i = 1 then 1 else 0
    let u : Fin 3 → Fin 3 → Fin 1 → ℝ := fun ℓ k _ ↦
      if ℓ = 2 ∧ k = 0 then 1 else 0
    let x : Fin 3 → Fin 4 → Fin 2 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
    ((∀ ℓ : Fin 3, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ)) ∧
        A_gt 0 ≠ A_gt 1 ∧ B_gt 0 ≠ 0 ∧ lam 0 ≠ lam 1 ∧ (∀ r : Fin 2, 0 < lam r)) ∧
      ((empiricalCov x u).PosDef ∧
        ∃ S : Finset (Fin 3 × Fin 3), S.card = 3 ∧
          LinearIndependent ℝ (fun s : S ↦ jointSampleVec x u s.1.1 s.1.2)) ∧
      ((systemMat (stepDataMat x u) lam).PosDef ∧
        ∀ k : Fin 3, (cosmicLambda (stepDataMat x u) lam k).PosDef) ∧
      (IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
          (stackedNextState (nextStateDataMat x)) lam) Set.univ
          (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) ∧
        cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam ≠ 0) := by
  dsimp only
  let A_gt : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = j then 1 else 0
    else if k = 1 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 2 else 0
    else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0
  let B_gt : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    else Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let lam : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 2
  let x₀ : Fin 3 → Fin 2 → ℝ := fun ℓ i ↦
    if ℓ = 0 ∧ i = 0 then 1 else if ℓ = 1 ∧ i = 1 then 1 else 0
  let u : Fin 3 → Fin 3 → Fin 1 → ℝ := fun ℓ k _ ↦
    if ℓ = 2 ∧ k = 0 then 1 else 0
  let x : Fin 3 → Fin 4 → Fin 2 → ℝ := fun ℓ ↦ ltvRollout A_gt B_gt (x₀ ℓ) (u ℓ)
  have htraj : ∀ ℓ : Fin 3, IsLTVTrajectory A_gt B_gt (x ℓ) (u ℓ) := fun ℓ ↦
    (isLTVTrajectory_iff_eq_ltvRollout A_gt B_gt (x ℓ) (u ℓ)).mpr (by simp [x])
  have hA_ne : A_gt 0 ≠ A_gt 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; norm_num [A_gt] at h00
  have hB_ne : B_gt 0 ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; norm_num [B_gt] at h00
  have hlam_ne : lam 0 ≠ lam 1 := by norm_num [lam]
  have hlam_pos : ∀ r : Fin 2, 0 < lam r := fun r ↦ by fin_cases r <;> norm_num [lam]
  have hx00 : x 0 0 = fun i ↦ if i = 0 then 1 else 0 := by ext i; simp [x, x₀]
  have hx10 : x 1 0 = fun i ↦ if i = 1 then 1 else 0 := by ext i; simp [x, x₀]
  have hx20 : x 2 0 = 0 := by ext i; simp [x, x₀]
  have hcov : (empiricalCov x u).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_empiricalCov x u) fun v hv ↦ ?_
    have hns := nsmul_dotProduct_mulVec_empiricalCov x u v
    change (3 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) =
      ∑ k : Fin 3, ∑ ℓ : Fin 3, (dotProduct (jointSampleVec x u ℓ k) v) ^ 2 at hns
    rw [Fin.sum_univ_three] at hns
    have hk0 :
        ∑ ℓ : Fin 3, (dotProduct (jointSampleVec x u ℓ 0) v) ^ 2 =
          v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2 + v (Sum.inr 0) ^ 2 := by
      rw [Fin.sum_univ_three]
      have hd0 : dotProduct (jointSampleVec x u 0 0) v = v (Sum.inl 0) := by
        simp [jointSampleVec_def, dotProduct, hx00, u]
      have hd1 : dotProduct (jointSampleVec x u 1 0) v = v (Sum.inl 1) := by
        simp [jointSampleVec_def, dotProduct, hx10, u]
      have hd2 : dotProduct (jointSampleVec x u 2 0) v = v (Sum.inr 0) := by
        simp [jointSampleVec_def, dotProduct, hx20, u]
      rw [hd0, hd1, hd2]
    have hnn1 : 0 ≤ ∑ ℓ : Fin 3, (dotProduct (jointSampleVec x u ℓ 1) v) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ ℓ : Fin 3, (dotProduct (jointSampleVec x u ℓ 2) v) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos3 : 0 < (3 : ℝ) * dotProduct v (empiricalCov x u *ᵥ v) := by
      rw [hns, hk0]
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
      rcases z with i | j
      · fin_cases i
        · simp only [Fin.zero_eta, Pi.zero_apply] at hz
          nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
        · simp only [Fin.mk_one, Pi.zero_apply] at hz
          nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inr 0))]
      · fin_cases j
        simp only [Fin.zero_eta, Pi.zero_apply] at hz
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v (Sum.inl 0)), sq_nonneg (v (Sum.inl 1))]
    simp only [star_trivial]; linarith
  have hli := (posDef_empiricalCov_iff_exists_linearIndependent_pairs (by omega) x u).mp hcov
  have hsys_pd := (posDef_systemMat_iff_posDef_empiricalCov (by omega) x u hlam_pos).mpr hcov
  have hpiv_pd := posDef_cosmicLambda_of_posDef_empiricalCov (by omega) x u hlam_pos hcov
  have hmin :
      IsMinOn (costWithSum (blockDataMat (stepDataMat x u))
        (stackedNextState (nextStateDataMat x)) lam) Set.univ
        (cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam) :=
    (cosmicAlg_isMinOn_iff_of_posDef_empiricalCov (by omega) x u hlam_pos hcov _).mpr rfl
  have hcosmic_ne : cosmicAlg (stepDataMat x u) (nextStateDataMat x) lam ≠ 0 := by
    intro hzero
    have hsys := systemMat_mul_cosmicAlg_of_posDef_empiricalCov (by omega) x u hlam_pos hcov
    rw [hzero, Matrix.mul_zero] at hsys
    have hent := congr_fun (congr_fun hsys (0, Sum.inl 0)) 0
    rw [Matrix.zero_apply] at hent
    have hx01 : x 0 1 0 = 1 := by
      change ltvRollout A_gt B_gt (x₀ 0) (u 0) (Fin.succ 0) 0 = 1
      rw [ltvRollout_succ, Fin.castSucc_zero, ltvRollout_zero, ltvStep_apply]
      simp [A_gt, B_gt, x₀, u, Matrix.mulVec, dotProduct]
    have hrhs : stackedRHS (stepDataMat x u) (nextStateDataMat x) (0, Sum.inl 0) 0 = 1 := by
      rw [stackedRHS_def, stackBlocks_apply, stepRHS_def, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.transpose_apply, stepDataMat_apply, jointSampleVec_inl,
        nextStateDataMat_apply, Fin.castSucc_zero, show (Fin.succ 0 : Fin 4) = 1 from rfl,
        hx00, hx10, hx20, hx01]
      norm_num
    linarith
  exact ⟨⟨htraj, hA_ne, hB_ne, hlam_ne, hlam_pos⟩, ⟨hcov, hli⟩,
    ⟨hsys_pd, hpiv_pd⟩, ⟨hmin, hcosmic_ne⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2112_04355
