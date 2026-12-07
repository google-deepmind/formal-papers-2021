module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14002.SeparableVarPro
public import Papers.arxiv_2109_14002.KroneckerLayer
public import PaperLib.NumericalAnalysis.LinearAlgebra.SampledTikhonov
public import PaperLib.Optimization.FirstOrder.Adam

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Stochastic VarPro Challenges, Kronecker `sTik` Exactness, and `sGCV` Multi-Target Analysis

Formalization of Sections 2.3 and 3.1 of
Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):
1. **Sample moments, SAA equivalence, and gradient bias**: `sampleMomentWeights` equals
   `optimalLinearWeights` under `uniformSampleMeasure` and `Matrix.ridgeLeastSquares`; VarPro SAA
   optimality; bilinear expansion, Frobenius bound, and `Fin 2` nonzero bias witness.
2. **Separable-DNN `sTik` one-epoch exactness and ADAM contrast**: initial-iterate independence and
   matrix Tikhonov exactness on Kronecker batches, constant schedule `Λ_i = lam / K`, and a `Fin 2`
   Figure 1 contrast against `Optimization.adamRollout`.
3. **Multi-target `sGCV` discrepancy, repair, and compact minimizers**: scalar-target (`card = 1`)
   agreement, scaling `featureSGCVObj = card nTarget * repairedKroneckerSGCVObj`, `IsMinOn`
   equivalence, `Fin 2` counterexamples (`Λ = 4, 3`), and minimizer existence on `Icc Λ_min Λ_max`.

## Main declarations

- `Papers.arxiv_2109_14002.uniformSampleMeasure`, `Papers.arxiv_2109_14002.sampleMomentWeights`,
  `Papers.arxiv_2109_14002.optimalLinearWeights_uniformSampleMeasure_eq_ridgeLeastSquares`,
  `Papers.arxiv_2109_14002.separableLSObj_uniformSampleMeasure_eq_batchLSObj`,
  `Papers.arxiv_2109_14002.reducedBatchLSObj_uniformSampleMeasure_eq_reducedLSObj`,
  `Papers.arxiv_2109_14002.forall_batchLSObj_le_iff_reducedBatchLSObj_saa`.
- `Papers.arxiv_2109_14002.batchThetaGradBias`,
  `Papers.arxiv_2109_14002.batchThetaGradBias_eq_sum_inner`,
  `Papers.arxiv_2109_14002.abs_batchThetaGradBias_apply_le`,
  `Papers.arxiv_2109_14002.exists_inexact_weights_gradient_bias_fin_two`.
- `Papers.arxiv_2109_14002.sTikTrajectory_batchKronecker_last_unvec`,
  `Papers.arxiv_2109_14002.sTikTrajectory_batchKronecker_indep_init`,
  `Papers.arxiv_2109_14002.sTikTrajectory_batchKronecker_last_const_schedule`,
  `Papers.arxiv_2109_14002.exists_sTik_one_epoch_exact_vs_adam_fin_two`.
- `Papers.arxiv_2109_14002.literalKroneckerSGCVDenom`,
  `Papers.arxiv_2109_14002.literalKroneckerSGCVObj`,
  `Papers.arxiv_2109_14002.repairedKroneckerSGCVObj`, `Papers.arxiv_2109_14002.featureSGCVObj`,
  `Papers.arxiv_2109_14002.literalKroneckerSGCVObj_eq_repaired_of_card_one`,
  `Papers.arxiv_2109_14002.featureSGCVObj_eq_card_mul_repaired`,
  `Papers.arxiv_2109_14002.isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj`,
  `Papers.arxiv_2109_14002.literalKroneckerSGCV_erratum_counterexample`,
  `Papers.arxiv_2109_14002.literalKroneckerSGCV_argmin_reversal_counterexample`,
  `Papers.arxiv_2109_14002.continuousOn_sGcvObj`,
  `Papers.arxiv_2109_14002.exists_isMinOn_sGcvObj_Icc`,
  `Papers.arxiv_2109_14002.exists_isMinOn_repairedKroneckerSGCVObj_Icc`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 2.3 (lines 250–254): `uniformSampleMeasure` through
  `exists_inexact_weights_gradient_bias_fin_two`.
- Section 3.1 (lines 290–337; linear `r = 0` dual equivalence
  in `NumericalAnalysis.slimTikStepAt_zero_eq_dual`): `sTikTrajectory_batchKronecker_last_unvec`
  through `exists_isMinOn_repairedKroneckerSGCVObj_Icc`.

## Formalization Notes

- **Section 3.1, Eq. (3.4) (`arXiv:2109.14002v1`, lines 308–314)**: For `nTarget` targets,
  `A_k = Z_kᵀ ⊗ I_{nTarget}` has `|T_k| * nTarget` rows and influence trace
  `tr(A_k T_k(Λ) A_kᵀ) = nTarget * tr(Z_kᵀ T_k^{(0)}(Λ) Z_k)`. Pairing unscaled `|T_k|` with
  `tr(A_k T_k(Λ) A_kᵀ)` agrees when `nTarget = 1`
  (`literalKroneckerSGCVObj_eq_repaired_of_card_one`), but for `nTarget ≥ 2` the denominator can
  vanish or become negative under `0 < Λ + ∑_{i < k} Λ_i`
  (`literalKroneckerSGCV_erratum_counterexample` at `Λ = 4, 3`). Using full row count
  `|T_k| * nTarget` (`repairedKroneckerSGCVObj`) or the feature trace (`featureSGCVObj`) restores
  strict positivity and proportional objectives with identical minimizers.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_14002

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory
open scoped ENNReal InnerProductSpace Kronecker Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Sample Moments, Variable-Projection SAA Equivalence, and Gradient Bias -/

section SampleMoments
/-- Uniform empirical measure `M⁻¹ • Measure.count` on `Fin M` (`0` when `M = 0`). -/
def uniformSampleMeasure (M : ℕ) : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count

@[simp, grind =] theorem uniformSampleMeasure_zero : uniformSampleMeasure 0 = 0 := by
  rw [uniformSampleMeasure, Measure.eq_zero_of_isEmpty Measure.count, smul_zero]

/-- For `0 < M`, `uniformSampleMeasure M` is a probability measure on `Fin M`. -/
theorem isProbabilityMeasure_uniformSampleMeasure {M : ℕ} (hM : 0 < M) :
    IsProbabilityMeasure (uniformSampleMeasure M) := ⟨by
  rw [uniformSampleMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top M)⟩

/-- Expectation under `uniformSampleMeasure M` equals `(M : ℝ)⁻¹ * ∑ k : Fin M, g k`. -/
@[simp, grind =] theorem integral_uniformSampleMeasure {M : ℕ} (g : Fin M → ℝ) :
    ∫ k, g k ∂uniformSampleMeasure M = (M : ℝ)⁻¹ * ∑ k : Fin M, g k := by
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  · rw [uniformSampleMeasure, integral_smul_measure, integral_fintype Integrable.of_finite]
    simp [Measure.real]

section SamplePlugIn
variable {Y Θ nTarget nOut : Type*} [Fintype nOut] [DecidableEq nOut] {M : ℕ}
  (F : Y → Θ → EuclideanSpace ℝ nOut) (y_s : Fin M → Y) (c_s : Fin M → EuclideanSpace ℝ nTarget)

/-- Plug-in sample-moment linear-weight estimator on `Fin M`. -/
def sampleMomentWeights (lam : ℝ) (θ : Θ) : Matrix nTarget nOut ℝ :=
  let mean_s : nOut → ℝ := fun j ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, F (y_s k) θ j
  let cov_s : Matrix nOut nOut ℝ := Matrix.of fun i j ↦ (M : ℝ)⁻¹ * ∑ k : Fin M,
    (F (y_s k) θ i - mean_s i) * (F (y_s k) θ j - mean_s j)
  Matrix.empCross (fun k ↦ F (y_s k) θ) c_s *
    (cov_s + Matrix.vecMulVec mean_s mean_s + lam • (1 : Matrix nOut nOut ℝ))⁻¹

/-- `optimalLinearWeights` under `uniformSampleMeasure M` equals `sampleMomentWeights`. -/
theorem optimalLinearWeights_uniformSampleMeasure_eq_sampleMomentWeights (lam : ℝ) (θ : Θ) :
    optimalLinearWeights (uniformSampleMeasure M) F y_s c_s lam θ =
      sampleMomentWeights F y_s c_s lam θ := by
  have hm : featureMean (uniformSampleMeasure M) F y_s θ =
      fun j ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, F (y_s k) θ j := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · ext j; simp [featureMean_def]
    · have := isProbabilityMeasure_uniformSampleMeasure hM
      ext j; rw [featureMean_apply Integrable.of_finite, integral_uniformSampleMeasure]
  have hc : featureCov (uniformSampleMeasure M) F y_s θ = Matrix.of fun i j ↦ (M : ℝ)⁻¹ *
      ∑ k : Fin M, (F (y_s k) θ i - (M : ℝ)⁻¹ * ∑ l : Fin M, F (y_s l) θ i) *
        (F (y_s k) θ j - (M : ℝ)⁻¹ * ∑ l : Fin M, F (y_s l) θ j) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · ext i j; simp [featureCov_apply]
    · have := isProbabilityMeasure_uniformSampleMeasure hM
      ext i j
      rw [featureCov_apply_eq_integral MemLp.of_discrete, integral_uniformSampleMeasure, hm]
      rfl
  have hx : targetFeatureCross (uniformSampleMeasure M) F y_s c_s θ =
      Matrix.empCross (fun k ↦ F (y_s k) θ) c_s := by
    ext i j; simp [targetFeatureCross_apply, Matrix.empCross_apply]
  rw [optimalLinearWeights_def, featureRegularizedGram_def, sampleMomentWeights, hx, hc, hm]

/-- `optimalLinearWeights` under `uniformSampleMeasure M` equals `Matrix.ridgeLeastSquares`. -/
theorem optimalLinearWeights_uniformSampleMeasure_eq_ridgeLeastSquares (lam : ℝ) (θ : Θ) :
    optimalLinearWeights (uniformSampleMeasure M) F y_s c_s lam θ =
      Matrix.ridgeLeastSquares (fun k ↦ F (y_s k) θ) c_s lam := by
  have hx : targetFeatureCross (uniformSampleMeasure M) F y_s c_s θ =
      Matrix.empCross (fun k ↦ F (y_s k) θ) c_s := by
    ext i j; simp [targetFeatureCross_apply, Matrix.empCross_apply]
  have hg : featureRegularizedGram (uniformSampleMeasure M) F y_s θ lam =
      Matrix.empGram (fun k ↦ F (y_s k) θ) + lam • (1 : Matrix nOut nOut ℝ) := by
    rw [featureRegularizedGram_def]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · ext i j; simp [featureCov_apply, featureMean_apply, Matrix.vecMulVec_apply]
    · have := isProbabilityMeasure_uniformSampleMeasure hM
      rw [featureCov_add_vecMulVec_featureMean_eq_popGram MemLp.of_discrete]
      ext i j; simp [popGram_apply, Matrix.empGram_apply]
  rw [optimalLinearWeights_def, Matrix.ridgeLeastSquares_def, hx, hg]

/-- The plug-in sample-moment estimator `sampleMomentWeights` equals `Matrix.ridgeLeastSquares`. -/
theorem sampleMomentWeights_eq_ridgeLeastSquares (lam : ℝ) (θ : Θ) :
    sampleMomentWeights F y_s c_s lam θ = Matrix.ridgeLeastSquares (fun k ↦ F (y_s k) θ) c_s lam :=
  by rw [← optimalLinearWeights_uniformSampleMeasure_eq_sampleMomentWeights,
    optimalLinearWeights_uniformSampleMeasure_eq_ridgeLeastSquares]
end SamplePlugIn

section SAAEquivalence
variable {Y nTarget nOut nTheta nReg : Type*} [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
  [Fintype nReg] {M : ℕ} (y_s : Fin M → Y) (c_s : Fin M → EuclideanSpace ℝ nTarget)
  (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
  (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)

/-- **SAA Objective Equivalence**: `separableLSObj` on `uniformSampleMeasure M` is `batchLSObj`. -/
theorem separableLSObj_uniformSampleMeasure_eq_batchLSObj (lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    separableLSObj (uniformSampleMeasure M) y_s c_s F L α lam W θ =
      batchLSObj y_s c_s F L α lam W θ := by
  rw [separableLSObj_def, batchLSObj_def, integral_uniformSampleMeasure, Fintype.card_fin]

/-- **VarPro SAA Reduced Objective Equivalence** when inner and outer samples coincide. -/
theorem reducedBatchLSObj_uniformSampleMeasure_eq_reducedLSObj (lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) :
    reducedBatchLSObj (uniformSampleMeasure M) y_s c_s y_s c_s F L α lam θ =
      reducedLSObj (uniformSampleMeasure M) y_s c_s F L α lam θ := by
  rw [reducedBatchLSObj_def, reducedLSObj_def,
    separableLSObj_uniformSampleMeasure_eq_batchLSObj y_s c_s F L α lam]

/-- **VarPro SAA Joint-versus-Reduced Optimality** for `0 < M` and `0 < lam`. -/
theorem forall_batchLSObj_le_iff_reducedBatchLSObj_saa (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    (W_star : Matrix nTarget nOut ℝ) (θ_star : EuclideanSpace ℝ nTheta) :
    (∀ W' θ', batchLSObj y_s c_s F L α lam W_star θ_star ≤ batchLSObj y_s c_s F L α lam W' θ') ↔
      (∀ θ', reducedBatchLSObj (uniformSampleMeasure M) y_s c_s y_s c_s F L α lam θ_star ≤
        reducedBatchLSObj (uniformSampleMeasure M) y_s c_s y_s c_s F L α lam θ') ∧
      W_star = Matrix.ridgeLeastSquares (fun k ↦ F (y_s k) θ_star) c_s lam := by
  have := isProbabilityMeasure_uniformSampleMeasure hM
  simp_rw [← separableLSObj_uniformSampleMeasure_eq_batchLSObj y_s c_s F L α lam,
    reducedBatchLSObj_uniformSampleMeasure_eq_reducedLSObj y_s c_s F L α lam,
    ← optimalLinearWeights_uniformSampleMeasure_eq_ridgeLeastSquares F y_s c_s lam θ_star]
  exact forall_separableLSObj_le_iff_reducedLSObj L α lam W_star θ_star
    (fun _ ↦ MemLp.of_discrete) MemLp.of_discrete
    (fun _ ↦ posDef_featureRegularizedGram MemLp.of_discrete hlam)
end SAAEquivalence
end SampleMoments

section GradientBias
variable {Y batch nTarget nOut nTheta nReg : Type*} [Fintype batch]
  [Fintype nTarget] [Fintype nOut] [DecidableEq nOut] [Fintype nReg]
  (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
  (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
  (dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
  (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)

/-- Mini-batch `θ`-gradient bias continuous linear functional `g(W_approx) - g(W_exact)`. -/
def batchThetaGradBias (W_approx W_exact : Matrix nTarget nOut ℝ)
    (θ : EuclideanSpace ℝ nTheta) : EuclideanSpace ℝ nTheta →L[ℝ] ℝ :=
  batchLSGradThetaCLM y_b c_b F dF L α W_approx θ - batchLSGradThetaCLM y_b c_b F dF L α W_exact θ

@[simp, grind =] theorem batchThetaGradBias_apply (W_approx W_exact : Matrix nTarget nOut ℝ)
    (θ δθ : EuclideanSpace ℝ nTheta) : batchThetaGradBias y_b c_b F dF L α W_approx W_exact θ δθ =
      batchLSGradThetaCLM y_b c_b F dF L α W_approx θ δθ -
        batchLSGradThetaCLM y_b c_b F dF L α W_exact θ δθ := by rfl

/-- When `W_approx = W`, the mini-batch `θ`-gradient bias vanishes identically. -/
@[simp, grind =] theorem batchThetaGradBias_self (W : Matrix nTarget nOut ℝ)
    (θ : EuclideanSpace ℝ nTheta) : batchThetaGradBias y_b c_b F dF L α W W θ = 0 := sub_self _

/-- **Exact Bilinear Expansion of `batchThetaGradBias`** (with `α * ⟪L θ, L δθ⟫_ℝ` cancelling). -/
theorem batchThetaGradBias_eq_sum_inner (W_approx W_exact : Matrix nTarget nOut ℝ)
    (θ δθ : EuclideanSpace ℝ nTheta) : batchThetaGradBias y_b c_b F dF L α W_approx W_exact θ δθ =
      ((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch,
        (⟪(W_approx - W_exact).toEuclideanLin (F (y_b i) θ),
            W_approx.toEuclideanLin (dF i δθ)⟫_ℝ + ⟪W_exact.toEuclideanLin (F (y_b i) θ) - c_b i,
            (W_approx - W_exact).toEuclideanLin (dF i δθ)⟫_ℝ) := by
  rw [batchThetaGradBias_apply, batchLSGradThetaCLM_apply, batchLSGradThetaCLM_apply]
  have hsum : (∑ i : batch, ⟪W_approx.toEuclideanLin (F (y_b i) θ) - c_b i,
        W_approx.toEuclideanLin (dF i δθ)⟫_ℝ) -
      (∑ i : batch, ⟪W_exact.toEuclideanLin (F (y_b i) θ) - c_b i,
        W_exact.toEuclideanLin (dF i δθ)⟫_ℝ) =
      ∑ i : batch, (⟪(W_approx - W_exact).toEuclideanLin (F (y_b i) θ),
          W_approx.toEuclideanLin (dF i δθ)⟫_ℝ + ⟪W_exact.toEuclideanLin (F (y_b i) θ) - c_b i,
          (W_approx - W_exact).toEuclideanLin (dF i δθ)⟫_ℝ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show W_approx.toEuclideanLin (F (y_b i) θ) - c_b i =
      (W_approx - W_exact).toEuclideanLin (F (y_b i) θ) +
        (W_exact.toEuclideanLin (F (y_b i) θ) - c_b i) by rw [map_sub, LinearMap.sub_apply]; abel,
      inner_add_left, show (W_approx - W_exact).toEuclideanLin (dF i δθ) =
        W_approx.toEuclideanLin (dF i δθ) - W_exact.toEuclideanLin (dF i δθ) by
        rw [map_sub, LinearMap.sub_apply], inner_sub_right]; ring
  linarith [congrArg ((Fintype.card batch : ℝ)⁻¹ * ·) hsum]

/-- **Quantitative Frobenius Perturbation Bound for `batchThetaGradBias`**. -/
theorem abs_batchThetaGradBias_apply_le (W_approx W_exact : Matrix nTarget nOut ℝ)
    (θ δθ : EuclideanSpace ℝ nTheta) :
    |batchThetaGradBias y_b c_b F dF L α W_approx W_exact θ δθ| ≤
      ‖W_approx - W_exact‖ * (((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch,
        (‖W_approx‖ * ‖F (y_b i) θ‖ +
          ‖W_exact.toEuclideanLin (F (y_b i) θ) - c_b i‖) * ‖dF i δθ‖) := by
  rw [batchThetaGradBias_eq_sum_inner, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card batch))), ← mul_assoc,
    mul_comm ‖W_approx - W_exact‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card batch)))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set Δn := ‖W_approx - W_exact‖; set fn := ‖F (y_b i) θ‖; set wn := ‖W_approx‖
  set rn := ‖W_exact.toEuclideanLin (F (y_b i) θ) - c_b i‖; set dn := ‖dF i δθ‖
  have h1 := (abs_real_inner_le_norm ((W_approx - W_exact).toEuclideanLin (F (y_b i) θ))
    (W_approx.toEuclideanLin (dF i δθ))).trans <|
    mul_le_mul (Matrix.norm_toEuclideanLin_le_frobenius_mul _ _)
      (Matrix.norm_toEuclideanLin_le_frobenius_mul _ _) (norm_nonneg _) (by positivity)
  have h2 := (abs_real_inner_le_norm (W_exact.toEuclideanLin (F (y_b i) θ) - c_b i)
    ((W_approx - W_exact).toEuclideanLin (dF i δθ))).trans <|
    mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_frobenius_mul _ _) (norm_nonneg _)
  have hring : (Δn * fn) * (wn * dn) + rn * (Δn * dn) = Δn * ((wn * fn + rn) * dn) := by ring
  exact (abs_add_le _ _).trans (by linarith)
end GradientBias

/-- **Concrete `Fin 2` Witness of Strictly Nonzero Expected Gradient Bias** at `W_approx = 0`. -/
theorem exists_inexact_weights_gradient_bias_fin_two :
    let vec2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ (EuclideanSpace.equiv _ ℝ).symm ![a, b]
    let μ : Measure (Fin 2) := uniformSampleMeasure 2
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 1 0
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω θ ↦ vec2 (θ 0) (if ω = 0 then 1 else -1)
    let dF₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ vec2 (u 0) 0
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [vec2]
          map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp [vec2] }
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    let θ₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 0
    let W_hat := optimalLinearWeights μ F id c 1
    (∀ ω : Fin 2, HasFDerivAt (F ω) dF₀ θ₀) ∧ (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ W_hat θ₀ ∧
      (∫ ω : Fin 2, batchLSGradThetaCLM (fun _ : Unit ↦ ω) (fun _ ↦ c ω)
          F (fun _ ↦ dF₀) L 0 0 θ₀ θ₀ ∂μ ≠
        ∫ ω : Fin 2, batchLSGradThetaCLM (fun _ : Unit ↦ ω) (fun _ ↦ c ω)
          F (fun _ ↦ dF₀) L 0 (W_hat θ₀) θ₀ θ₀ ∂μ) := by
  intro vec2 μ c F dF₀ L θ₀ W_hat
  have hfd (ω : Fin 2) : HasFDerivAt (F ω) dF₀ θ₀ := by
    rw [show F ω = fun θ ↦ dF₀ θ + vec2 0 (if ω = 0 then 1 else -1) by
      ext θ i; fin_cases i <;> simp [F, dF₀, vec2]]
    exact dF₀.hasFDerivAt.add_const _
  have hWhat : W_hat θ₀ = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else 0 := by
    dsimp only [W_hat, μ]
    rw [optimalLinearWeights_uniformSampleMeasure_eq_ridgeLeastSquares,
      Matrix.ridgeLeastSquares_def]
    have hGinv : (Matrix.empGram (fun k : Fin 2 ↦ F (id k) θ₀) +
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 0 :=
      Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.empGram_apply, Matrix.mul_apply, Fin.sum_univ_two, F, θ₀, vec2] <;> norm_num)
    rw [hGinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.empCross_apply, Matrix.mul_apply, Fin.sum_univ_two, F, c, θ₀, vec2]
    norm_num
  refine ⟨hfd, fun h0 ↦ by simpa [hWhat] using congrFun (congrFun h0 0) 0, ?_⟩
  have hR : (∫ ω : Fin 2, batchLSGradThetaCLM (fun _ : Unit ↦ ω) (fun _ ↦ c ω)
      F (fun _ ↦ dF₀) L 0 (W_hat θ₀) θ₀ θ₀ ∂μ) = -1 / 4 := by
    dsimp only [μ]; rw [integral_uniformSampleMeasure]
    simp only [Fin.sum_univ_two, batchLSGradThetaCLM_apply, Fintype.card_unit, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton, L, zero_apply, inner_zero_left,
      mul_zero, add_zero, hWhat, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.sub_apply]
    simp only [F, c, θ₀, dF₀, vec2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]; norm_num
  rw [show (∫ ω : Fin 2, batchLSGradThetaCLM (fun _ : Unit ↦ ω) (fun _ ↦ c ω)
    F (fun _ ↦ dF₀) L 0 0 θ₀ θ₀ ∂μ) = 0 by simp [μ, batchLSGradThetaCLM_apply, L], hR]; norm_num

/-! ### 2. Separable-DNN `sTik` One-Epoch Exactness and ADAM Contrast -/

section SeparableSTikAndAdam
private lemma sum_kronecker_one {ι m n t : Type*} [DecidableEq t]
    (s : Finset ι) (M : ι → Matrix m n ℝ) :
    (∑ i ∈ s, (M i ⊗ₖ (1 : Matrix t t ℝ))) = (∑ i ∈ s, M i) ⊗ₖ (1 : Matrix t t ℝ) := by
  ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩; by_cases hr : r₁ = r₂ <;> simp [Matrix.sum_apply, hr]

private lemma inv_kronecker_one_of_isUnit {n t : Type*} [Fintype n] [DecidableEq n]
    [Fintype t] [DecidableEq t] {N : Matrix n n ℝ} (hN : IsUnit N) :
    (N ⊗ₖ (1 : Matrix t t ℝ))⁻¹ = N⁻¹ ⊗ₖ (1 : Matrix t t ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hN),
      Matrix.mul_one, Matrix.one_kronecker_one]

section KroneckerTrajectory
variable {nTarget nOut batch : Type*} [Fintype nTarget] [DecidableEq nTarget]
  [Fintype nOut] [DecidableEq nOut] [Fintype batch]

/-- **Separable-DNN `sTik` One-Epoch Exactness**: for `0 < K` mini-batches with positive prefix
regularization sums, unstacking the `K`-th `sTik` iterate started from any `W₀` equals
`(∑ i, C i * (Z i)ᵀ) * ((∑ i, Λ i) • 1 + ∑ i, Z i * (Z i)ᵀ)⁻¹`. -/
theorem sTikTrajectory_batchKronecker_last_unvec {K : ℕ} (hk : 0 < K)
    (Z : Fin K → Matrix nOut batch ℝ) (C : Fin K → Matrix nTarget batch ℝ) (Λ : Fin K → ℝ)
    (hpos : ∀ j : Fin K, 0 < ∑ i : Fin K with i ≤ j, Λ i) (W₀ : Matrix nTarget nOut ℝ) :
    (Matrix.vecLinearEquiv ℝ nTarget nOut).symm
      (NumericalAnalysis.sTikTrajectory (fun i ↦ batchKroneckerMatrix (nTarget := nTarget) (Z i))
        (fun i ↦ batchTargetVec (C i)) Λ W₀.vec ⟨K, Nat.lt_succ_self K⟩) =
      (∑ i : Fin K, C i * (Z i)ᵀ) *
        ((∑ i : Fin K, Λ i) • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ)⁻¹ := by
  rw [NumericalAnalysis.sTikTrajectory_last_eq_full_tikhonov _ _ Λ W₀.vec hk hpos]
  let idx : Fin K := ⟨K - 1, Nat.sub_lt hk zero_lt_one⟩
  have hsum_pos : 0 < ∑ i : Fin K, Λ i := by
    simpa [show Finset.univ.filter (· ≤ idx) = Finset.univ by
      ext i; simp [idx, Fin.le_def, Nat.le_sub_one_of_lt i.2]] using hpos idx
  set N : Matrix nOut nOut ℝ :=
    (∑ i : Fin K, Λ i) • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ
  have hN_symm : N.IsSymm := by
    rw [Matrix.IsSymm]; simp [N, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sum,
      Matrix.transpose_mul]
  have hN_pd : N.PosDef := (Matrix.PosDef.one.smul hsum_pos).add_posSemidef <|
    Matrix.posSemidef_sum _ fun i _ ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (Z i)
  have hgram : ((∑ i : Fin K, Λ i) • (1 : Matrix (nOut × nTarget) (nOut × nTarget) ℝ) +
      ∑ i : Fin K, (batchKroneckerMatrix (nTarget := nTarget) (Z i))ᵀ *
        batchKroneckerMatrix (nTarget := nTarget) (Z i)) = N ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by
    have hterm (i : Fin K) : (batchKroneckerMatrix (nTarget := nTarget) (Z i))ᵀ *
        batchKroneckerMatrix (nTarget := nTarget) (Z i) =
        (Z i * (Z i)ᵀ) ⊗ₖ (1 : Matrix nTarget nTarget ℝ) := by
      rw [batchKroneckerMatrix_def, Matrix.transpose_kronecker, Matrix.transpose_transpose,
        Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp_rw [hterm]; rw [sum_kronecker_one, ← Matrix.one_kronecker_one, ← Matrix.smul_kronecker,
      ← Matrix.add_kronecker]
  have hrhs : (∑ i : Fin K, (batchKroneckerMatrix (nTarget := nTarget) (Z i))ᵀ *ᵥ
      batchTargetVec (C i)) = (∑ i : Fin K, C i * (Z i)ᵀ).vec := by
    have hterm (i : Fin K) : (batchKroneckerMatrix (nTarget := nTarget) (Z i))ᵀ *ᵥ
        batchTargetVec (C i) = (C i * (Z i)ᵀ).vec := by
      rw [batchKroneckerMatrix_def, batchTargetVec_def, Matrix.transpose_kronecker,
        Matrix.transpose_transpose, Matrix.transpose_one, Matrix.kronecker_mulVec_vec,
        Matrix.one_mul]
    simp_rw [hterm]; ext ⟨l, r⟩; simp [Matrix.sum_apply, Matrix.vec]
  rw [hgram, inv_kronecker_one_of_isUnit hN_pd.isUnit, hrhs, Matrix.kronecker_mulVec_vec,
    Matrix.one_mul, Matrix.transpose_nonsing_inv, hN_symm.eq, Matrix.vecLinearEquiv_symm_vec]

/-- **Initial-Iterate Independence** of the unstacked one-epoch `sTik` solution. -/
theorem sTikTrajectory_batchKronecker_indep_init {K : ℕ} (hk : 0 < K)
    (Z : Fin K → Matrix nOut batch ℝ) (C : Fin K → Matrix nTarget batch ℝ) (Λ : Fin K → ℝ)
    (hpos : ∀ j : Fin K, 0 < ∑ i : Fin K with i ≤ j, Λ i) (W₀ W₀' : Matrix nTarget nOut ℝ) :
    (Matrix.vecLinearEquiv ℝ nTarget nOut).symm
      (NumericalAnalysis.sTikTrajectory (fun i ↦ batchKroneckerMatrix (nTarget := nTarget) (Z i))
        (fun i ↦ batchTargetVec (C i)) Λ W₀.vec ⟨K, Nat.lt_succ_self K⟩) =
    (Matrix.vecLinearEquiv ℝ nTarget nOut).symm
      (NumericalAnalysis.sTikTrajectory (fun i ↦ batchKroneckerMatrix (nTarget := nTarget) (Z i))
        (fun i ↦ batchTargetVec (C i)) Λ W₀'.vec ⟨K, Nat.lt_succ_self K⟩) := by
  rw [sTikTrajectory_batchKronecker_last_unvec hk Z C Λ hpos W₀,
    sTikTrajectory_batchKronecker_last_unvec hk Z C Λ hpos W₀']

/-- **Constant-Schedule One-Epoch Exactness (`Λ_i = lam / K`)** for `0 < K` and `0 < lam`. -/
theorem sTikTrajectory_batchKronecker_last_const_schedule {K : ℕ} (hk : 0 < K) {lam : ℝ}
    (hlam : 0 < lam) (Z : Fin K → Matrix nOut batch ℝ) (C : Fin K → Matrix nTarget batch ℝ)
    (W₀ : Matrix nTarget nOut ℝ) :
    (Matrix.vecLinearEquiv ℝ nTarget nOut).symm
      (NumericalAnalysis.sTikTrajectory (fun i ↦ batchKroneckerMatrix (nTarget := nTarget) (Z i))
        (fun i ↦ batchTargetVec (C i)) (fun _ ↦ lam / (K : ℝ)) W₀.vec ⟨K, Nat.lt_succ_self K⟩) =
      (∑ i : Fin K, C i * (Z i)ᵀ) *
        (lam • (1 : Matrix nOut nOut ℝ) + ∑ i : Fin K, Z i * (Z i)ᵀ)⁻¹ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hk
  have hpos (j : Fin K) : 0 < ∑ i : Fin K with i ≤ j, (lam / (K : ℝ)) :=
    Finset.sum_pos (fun _ _ ↦ div_pos hlam hKpos) ⟨j, by simp⟩
  rw [sTikTrajectory_batchKronecker_last_unvec hk Z C _ hpos W₀, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hKpos.ne']
end KroneckerTrajectory

/-- **Concrete `Fin 2` Figure 1 Witness (`sTik` One-Epoch Exactness vs. `ADAM`)**. -/
theorem exists_sTik_one_epoch_exact_vs_adam_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]]]
    let b : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 2]]
    let Λ : Fin 2 → ℝ := ![1, 1]
    let w_hat := (((∑ i : Fin 2, Λ i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ i : Fin 2, (A i)ᵀ * A i)⁻¹) *ᵥ (∑ i : Fin 2, (A i)ᵀ *ᵥ b i)
    let grad : ℕ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t w ↦
      Matrix.sampledTikBatchGrad (A ⟨t % 2, Nat.mod_lt t (by decide)⟩)
        (b ⟨t % 2, Nat.mod_lt t (by decide)⟩) w (Λ ⟨t % 2, Nat.mod_lt t (by decide)⟩)
    let w_sTik := NumericalAnalysis.sTikTrajectory A b Λ 0 ⟨2, by decide⟩
    let w_adam := (Optimization.adamRollout Optimization.adamDefaultParams grad 2
      (Optimization.AdamState.init 0)).params
    w_hat = ![2 / 3, 2 / 3] ∧ w_sTik = w_hat ∧ ‖WithLp.toLp 2 (w_sTik - w_hat)‖ = 0 ∧
      w_adam ≠ w_hat ∧ (1 / 2 : ℝ) < ‖WithLp.toLp 2 (w_adam - w_hat)‖ := by
  intro A b Λ w_hat grad w_sTik w_adam
  have hwhat : w_hat = ![2 / 3, 2 / 3] := by
    have hNinv : ((∑ i : Fin 2, Λ i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ∑ i : Fin 2, (A i)ᵀ * A i)⁻¹ = Matrix.of ![![(1 / 3 : ℝ), 0], ![0, 1 / 3]] :=
      Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [A, Λ, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num)
    dsimp only [w_hat]; rw [hNinv]; ext i
    fin_cases i <;> simp [A, b, Fin.sum_univ_two, Matrix.mulVec, dotProduct] <;> norm_num
  have hsTik : w_sTik = w_hat :=
    NumericalAnalysis.sTikTrajectory_last_eq_full_tikhonov_of_pos A b Λ 0 (by decide) fun i ↦ by
      fin_cases i <;> simp [Λ]
  set st₁ := Optimization.adamRollout Optimization.adamDefaultParams grad 1
    (Optimization.AdamState.init 0)
  have hg₀_1 : grad 0 0 1 = 0 := by
    simp [grad, Matrix.sampledTikBatchGrad_def, A, b, Λ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hst₁_p1 : st₁.params 1 = 0 := by simp [st₁, hg₀_1]
  have hg₁_1 : grad 1 st₁.params 1 = -2 := by
    simp [grad, Matrix.sampledTikBatchGrad_def, A, b, Λ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hst₁_p1]
  have hadam_1 : w_adam 1 < 2 / 1000 := by
    change (Optimization.adamStep Optimization.adamDefaultParams st₁
      (grad st₁.step st₁.params)).params 1 < 2 / 1000
    rw [Optimization.adamStep_params, show st₁.step = 1 by simp [st₁], hst₁_p1,
      show st₁.firstMoment 1 = 0 by simp [st₁, hg₀_1],
      show st₁.secondMoment 1 = 0 by simp [st₁, hg₀_1], hg₁_1,
      Optimization.adamDefaultParams_lr, Optimization.adamDefaultParams_beta1,
      Optimization.adamDefaultParams_beta2, Optimization.adamDefaultParams_eps,
      show ((9 / 10 : ℝ) * 0 + (1 - 9 / 10) * -2) / (1 - (9 / 10) ^ (1 + 1)) = -20 / 19 by norm_num,
      show ((999 / 1000 : ℝ) * 0 + (1 - 999 / 1000) * (-2) ^ 2) / (1 - (999 / 1000) ^ (1 + 1)) =
        4000 / 1999 by norm_num]
    have hden : (1 : ℝ) < Real.sqrt (4000 / 1999) + 1 / 100000000 := by
      linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 4000 / 1999)]
    have hpos_d : (0 : ℝ) < Real.sqrt (4000 / 1999) + 1 / 100000000 := by linarith
    rw [show (0 : ℝ) - 1 / 1000 * (-20 / 19 / (Real.sqrt (4000 / 1999) + 1 / 100000000)) =
      (1 / 950) / (Real.sqrt (4000 / 1999) + 1 / 100000000) by field_simp [hpos_d.ne']; ring]
    linarith [div_lt_self (by norm_num : (0 : ℝ) < 1 / 950) hden]
  have hnorm_gt : (1 / 2 : ℝ) < ‖WithLp.toLp 2 (w_adam - w_hat)‖ := by
    have hw1 : w_hat 1 = 2 / 3 := by rw [hwhat]; rfl
    exact (show (1 / 2 : ℝ) < |w_adam 1 - w_hat 1| by
      rw [hw1, abs_of_neg (by linarith)]; linarith).trans_le (by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        PiLp.norm_apply_le (WithLp.toLp 2 (w_adam - w_hat)) 1)
  exact ⟨hwhat, hsTik, by simp [hsTik],
    fun heq ↦ by linarith [show ‖WithLp.toLp 2 (w_adam - w_hat)‖ = 0 by simp [heq]], hnorm_gt⟩
end SeparableSTikAndAdam

/-! ### 3. Multi-Target `sGCV` Discrepancy, Kronecker Repair, and Compact Minimizer Existence -/

section MultiTargetSGCV
section Definitions
variable {nTarget nOut memBatch batch : Type*}
  [Fintype nTarget] [DecidableEq nTarget] [Fintype nOut] [DecidableEq nOut]
  [Fintype memBatch] [Fintype batch] (Z_M : Matrix nOut memBatch ℝ) (Z_k : Matrix nOut batch ℝ)

/-- Literal multi-target denominator `|T_k| - tr(A_k T_k(Λ) A_kᵀ)`. -/
def literalKroneckerSGCVDenom (Λ Λ_prev : ℝ) : ℝ :=
  (Fintype.card batch : ℝ) - (Matrix.sampledTikInfluence
    (batchKroneckerMatrix (nTarget := nTarget) Z_M)
    (batchKroneckerMatrix (nTarget := nTarget) Z_k) Λ Λ_prev).trace

/-- Literal multi-target `sGCV` objective dividing `|T_k| * ‖A_k w_k(Λ) - b_k‖₂²` by
`(literalKroneckerSGCVDenom Z_M Z_k Λ Λ_prev) ^ 2`. -/
def literalKroneckerSGCVObj (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ)
    (Λ Λ_prev : ℝ) : ℝ :=
  (Fintype.card batch : ℝ) * ‖WithLp.toLp 2 (batchKroneckerMatrix Z_k *ᵥ
    Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
      (batchTargetVec C_k) W_prev.vec Λ Λ_prev - batchTargetVec C_k)‖ ^ 2 /
    (literalKroneckerSGCVDenom (nTarget := nTarget) Z_M Z_k Λ Λ_prev) ^ 2

/-- Repaired full-row-count Kronecker `sGCV` objective `Matrix.sGcvObj`. -/
def repairedKroneckerSGCVObj (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ)
    (Λ Λ_prev : ℝ) : ℝ :=
  Matrix.sGcvObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
    (batchTargetVec C_k) W_prev.vec Λ Λ_prev

theorem repairedKroneckerSGCVObj_def (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ Λ_prev : ℝ) :
    repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev =
      Matrix.sGcvObj (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
        (batchTargetVec C_k) W_prev.vec Λ Λ_prev := by rfl

/-- Un-replicated feature-space `sGCV` objective with denominator `Matrix.sGcvDenom Z_Mᵀ Z_kᵀ`. -/
def featureSGCVObj (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ)
    (Λ Λ_prev : ℝ) : ℝ :=
  (Fintype.card batch : ℝ) * ‖(Matrix.vecLinearEquiv ℝ nTarget nOut).symm
    (Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
      (batchTargetVec C_k) W_prev.vec Λ Λ_prev) * Z_k - C_k‖ ^ 2 /
    (Matrix.sGcvDenom Z_Mᵀ Z_kᵀ Λ Λ_prev) ^ 2

private lemma residual_norm_sq_eq_feature_frobenius (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ Λ_prev : ℝ) :
    ‖WithLp.toLp 2 (batchKroneckerMatrix Z_k *ᵥ
        Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) W_prev.vec Λ Λ_prev - batchTargetVec C_k)‖ ^ 2 =
      ‖(Matrix.vecLinearEquiv ℝ nTarget nOut).symm
        (Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) W_prev.vec Λ Λ_prev) * Z_k - C_k‖ ^ 2 := by
  set w := Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
    (batchTargetVec C_k) W_prev.vec Λ Λ_prev
  conv_lhs => rw [show w = ((Matrix.vecLinearEquiv ℝ nTarget nOut).symm w).vec by ext ⟨l, r⟩; simp]
  exact norm_sq_batchKroneckerMatrix_sub_eq_frobenius Z_k C_k _

/-- **Multi-Target Kronecker Scaling Identity**: `featureSGCVObj = card nTarget * repaired`. -/
theorem featureSGCVObj_eq_card_mul_repaired (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ Λ_prev : ℝ) :
    featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev =
      (Fintype.card nTarget : ℝ) * repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev := by
  rw [featureSGCVObj, repairedKroneckerSGCVObj, Matrix.sGcvObj_def,
    residual_norm_sq_eq_feature_frobenius, batchKroneckerMatrix_def Z_M,
    batchKroneckerMatrix_def Z_k, Matrix.sGcvDenom_kronecker_one, Fintype.card_prod, Nat.cast_mul]
  rcases isEmpty_or_nonempty nTarget with _ | _
  · have h0 (M : Matrix nTarget batch ℝ) : ‖M‖ ^ 2 = 0 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_sq]; simp
    simp [Fintype.card_eq_zero, h0]
  · have hT : (Fintype.card nTarget : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    set B : ℝ := (Fintype.card batch : ℝ); set T : ℝ := (Fintype.card nTarget : ℝ)
    set R : ℝ := ‖(Matrix.vecLinearEquiv ℝ nTarget nOut).symm
      (Matrix.sampledTikStep (Z_Mᵀ ⊗ₖ (1 : Matrix nTarget nTarget ℝ))
        (Z_kᵀ ⊗ₖ (1 : Matrix nTarget nTarget ℝ)) (batchTargetVec C_k) W_prev.vec Λ Λ_prev) *
        Z_k - C_k‖ ^ 2
    set D : ℝ := Matrix.sGcvDenom Z_Mᵀ Z_kᵀ Λ Λ_prev
    calc B * R / D ^ 2 = T ^ 2 * (B * R) / (T ^ 2 * D ^ 2) :=
          (mul_div_mul_left (B * R) (D ^ 2) (pow_ne_zero 2 hT)).symm
      _ = T * (B * T * R / (T * D) ^ 2) := by ring

/-- **Scalar-Target (`Fintype.card nTarget = 1`) Exact Agreement**. -/
theorem literalKroneckerSGCVObj_eq_repaired_of_card_one (hcard : Fintype.card nTarget = 1)
    (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ) (Λ Λ_prev : ℝ) :
    literalKroneckerSGCVDenom (nTarget := nTarget) Z_M Z_k Λ Λ_prev =
        Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := nTarget) Z_M)
          (batchKroneckerMatrix (nTarget := nTarget) Z_k) Λ Λ_prev ∧
      literalKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev =
        repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev ∧
      repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev =
        featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev := by
  have hprod : Fintype.card (batch × nTarget) = Fintype.card batch := by
    rw [Fintype.card_prod, hcard, mul_one]
  have hden : literalKroneckerSGCVDenom (nTarget := nTarget) Z_M Z_k Λ Λ_prev =
      Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) Λ Λ_prev := by
    rw [literalKroneckerSGCVDenom, Matrix.sGcvDenom_def, hprod]
  exact ⟨hden, by rw [literalKroneckerSGCVObj, repairedKroneckerSGCVObj, Matrix.sGcvObj_def, hden,
      hprod], by rw [featureSGCVObj_eq_card_mul_repaired, hcard, Nat.cast_one, one_mul]⟩

/-- Strict positivity of both `sGCV` denominators when `batch`, `nTarget` are nonempty. -/
theorem sGcvDenom_batchKronecker_pos [Nonempty batch] [Nonempty nTarget] {Λ Λ_prev : ℝ}
    (hlam : 0 < Λ + Λ_prev) : 0 < Matrix.sGcvDenom Z_Mᵀ Z_kᵀ Λ Λ_prev ∧
      0 < Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := nTarget) Z_M)
        (batchKroneckerMatrix (nTarget := nTarget) Z_k) Λ Λ_prev :=
  ⟨Matrix.sGcvDenom_pos Z_Mᵀ Z_kᵀ hlam, Matrix.sGcvDenom_pos _ _ hlam⟩

/-- **`argmin` Equivalence of `repairedKroneckerSGCVObj` and `featureSGCVObj`**. -/
theorem isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj [Nonempty nTarget]
    (C_k : Matrix nTarget batch ℝ) (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ)
    (S : Set ℝ) (Λ_star : ℝ) :
    IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev) S Λ_star ↔
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev) S Λ_star := by
  have hT : (0 : ℝ) < Fintype.card nTarget := by exact_mod_cast Fintype.card_pos (α := nTarget)
  simp only [IsMinOn, IsMinFilter, eventually_principal, featureSGCVObj_eq_card_mul_repaired]
  exact ⟨fun h Λ hΛ ↦ mul_le_mul_of_nonneg_left (h Λ hΛ) hT.le,
    fun h Λ hΛ ↦ le_of_mul_le_mul_left (h Λ hΛ) hT⟩
end Definitions

/-- **Compiling Multi-Target Singularity & Sign Counterexample for `literalKroneckerSGCVDenom`
(`nTarget = Fin 2`)** at `Λ = 4` (vanishing denominator with strictly positive numerator
`1 / 4 > 0`) and `Λ = 3` (strictly negative effective degrees-of-freedom term `-1 / 7 < 0`). -/
theorem literalKroneckerSGCV_erratum_counterexample :
    let Z_M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z_k : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let C_k : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    let W_prev : Matrix (Fin 2) (Fin 1) ℝ := 0
    literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 4 0 = 0 ∧
      0 < ‖WithLp.toLp 2 (batchKroneckerMatrix Z_k *ᵥ
        Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
          (batchTargetVec C_k) W_prev.vec 4 0 - batchTargetVec C_k)‖ ^ 2 ∧
      0 < Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
        (batchKroneckerMatrix (nTarget := Fin 2) Z_k) 4 0 ∧
      0 < repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 4 0 ∧
      literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 3 0 = -1 / 7 ∧
      literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 3 0 < 0 := by
  intro Z_M Z_k C_k W_prev
  have hcurv {Λ : ℝ} (hΛ : 0 < Λ) :
      Matrix.sampledTikInvCurvature Z_Mᵀ Z_kᵀ Λ 0 = Matrix.of fun _ _ ↦ (Λ + 4)⁻¹ := by
    rw [Matrix.sampledTikInvCurvature_def]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta, Matrix.sampledTikNormal_apply,
      reduceIte, add_zero, Z_M, Z_k, Matrix.transpose_zero, Matrix.zero_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    field_simp [(by linarith : Λ + 4 ≠ 0)]; ring
  have htr {Λ : ℝ} (hΛ : 0 < Λ) :
      (Matrix.sampledTikInfluence (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
        (batchKroneckerMatrix (nTarget := Fin 2) Z_k) Λ 0).trace = 8 / (Λ + 4) := by
    rw [batchKroneckerMatrix_def, batchKroneckerMatrix_def,
      Matrix.trace_sampledTikInfluence_kronecker_one, Matrix.sampledTikInfluence_def, hcurv hΛ]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Z_k, Matrix.of_apply]; ring
  have hden4 : literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 4 0 = 0 := by
    rw [literalKroneckerSGCVDenom, htr (by norm_num)]; simp; norm_num
  have hden3 : literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 3 0 = -1 / 7 := by
    rw [literalKroneckerSGCVDenom, htr (by norm_num)]; simp; norm_num
  have hres4 : ‖WithLp.toLp 2 (batchKroneckerMatrix Z_k *ᵥ
      Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
        (batchTargetVec C_k) W_prev.vec 4 0 - batchTargetVec C_k)‖ ^ 2 = 1 / 4 := by
    rw [residual_norm_sq_eq_feature_frobenius, batchKroneckerMatrix_def, batchKroneckerMatrix_def,
      batchTargetVec_def, Matrix.sampledTikStep_kronecker_one_vec, Matrix.vecLinearEquiv_symm_vec,
      hcurv (by norm_num), Matrix.frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, W_prev, Matrix.zero_mul, zero_sub, smul_zero,
      add_zero, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Z_k,
      C_k, Matrix.of_apply, reduceIte]; norm_num
  have hsGcvDen4 : 0 < Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
      (batchKroneckerMatrix (nTarget := Fin 2) Z_k) 4 0 :=
    (sGcvDenom_batchKronecker_pos Z_M Z_k (by norm_num)).2
  have hrep4 : 0 < repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 4 0 := by
    rw [repairedKroneckerSGCVObj, Matrix.sGcvObj_def, hres4]
    exact div_pos (by simp) (sq_pos_of_pos hsGcvDen4)
  exact ⟨hden4, by rw [hres4]; norm_num, hsGcvDen4, hrep4, hden3, by rw [hden3]; norm_num⟩

/-- **Compiling Multi-Target `argmin`-Reversal Counterexample (`nTarget = Fin 2`)** on `{4, 5}`
with `Λ_prev = 1`, where **all** denominators are strictly positive (`0 < literalKroneckerSGCVDenom`
and `0 < sGcvDenom`), yet `repairedKroneckerSGCVObj` (and `featureSGCVObj`) strictly prefers `Λ = 4`
over `Λ = 5` while `literalKroneckerSGCVObj` strictly prefers `Λ = 5` over `Λ = 4`. -/
theorem literalKroneckerSGCV_argmin_reversal_counterexample :
    let Z_M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z_k : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let C_k : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
    let W_prev : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then (1 / 4 : ℝ) else 0
    0 < literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 4 1 ∧
      0 < literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 5 1 ∧
      repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 4 1 <
        repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 5 1 ∧
      literalKroneckerSGCVObj Z_M Z_k C_k W_prev 5 1 <
        literalKroneckerSGCVObj Z_M Z_k C_k W_prev 4 1 ∧
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ 1) ({4, 5} : Set ℝ) 4 ∧
      ¬ IsMinOn (fun Λ ↦ literalKroneckerSGCVObj Z_M Z_k C_k W_prev Λ 1) ({4, 5} : Set ℝ) 4 := by
  intro Z_M Z_k C_k W_prev
  have hcurv {Λ : ℝ} (hΛ : 0 < Λ) :
      Matrix.sampledTikInvCurvature Z_Mᵀ Z_kᵀ Λ 1 = Matrix.of fun _ _ ↦ (Λ + 5)⁻¹ := by
    rw [Matrix.sampledTikInvCurvature_def]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta, Matrix.sampledTikNormal_apply,
      reduceIte, Z_M, Z_k, Matrix.transpose_zero, Matrix.zero_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply]
    field_simp [(by linarith : Λ + 5 ≠ 0)]; ring
  have htr {Λ : ℝ} (hΛ : 0 < Λ) :
      (Matrix.sampledTikInfluence (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
        (batchKroneckerMatrix (nTarget := Fin 2) Z_k) Λ 1).trace = 8 / (Λ + 5) := by
    rw [batchKroneckerMatrix_def, batchKroneckerMatrix_def,
      Matrix.trace_sampledTikInfluence_kronecker_one, Matrix.sampledTikInfluence_def, hcurv hΛ]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Z_k, Matrix.of_apply]; ring
  have hres {Λ : ℝ} (hΛ : 0 < Λ) : ‖WithLp.toLp 2 (batchKroneckerMatrix Z_k *ᵥ
      Matrix.sampledTikStep (batchKroneckerMatrix Z_M) (batchKroneckerMatrix Z_k)
        (batchTargetVec C_k) W_prev.vec Λ 1 - batchTargetVec C_k)‖ ^ 2 =
      ((1 / 4 - ((1 / 4 * 2 - 1) * 2 + Λ * (1 / 4)) * (Λ + 5)⁻¹) * 2 - 1) ^ 2 := by
    rw [residual_norm_sq_eq_feature_frobenius, batchKroneckerMatrix_def, batchKroneckerMatrix_def,
      batchTargetVec_def, Matrix.sampledTikStep_kronecker_one_vec, Matrix.vecLinearEquiv_symm_vec,
      hcurv hΛ, Matrix.frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, W_prev, Z_k, C_k,
      Matrix.of_apply, reduceIte, one_ne_zero]
    ring
  have hlden4 : literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 4 1 = 1 / 9 := by
    rw [literalKroneckerSGCVDenom, htr (by norm_num)]; simp; norm_num
  have hlden5 : literalKroneckerSGCVDenom (nTarget := Fin 2) Z_M Z_k 5 1 = 1 / 5 := by
    rw [literalKroneckerSGCVDenom, htr (by norm_num)]; simp; norm_num
  have hsden4 : Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
      (batchKroneckerMatrix (nTarget := Fin 2) Z_k) 4 1 = 10 / 9 := by
    rw [Matrix.sGcvDenom_def, htr (by norm_num)]; simp; norm_num
  have hsden5 : Matrix.sGcvDenom (batchKroneckerMatrix (nTarget := Fin 2) Z_M)
      (batchKroneckerMatrix (nTarget := Fin 2) Z_k) 5 1 = 6 / 5 := by
    rw [Matrix.sGcvDenom_def, htr (by norm_num)]; simp; norm_num
  have hrep_lt : repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 4 1 <
      repairedKroneckerSGCVObj Z_M Z_k C_k W_prev 5 1 := by
    rw [repairedKroneckerSGCVObj, repairedKroneckerSGCVObj, Matrix.sGcvObj_def, Matrix.sGcvObj_def,
      hres (by norm_num), hres (by norm_num), hsden4, hsden5]
    simp; norm_num
  have hlit_lt : literalKroneckerSGCVObj Z_M Z_k C_k W_prev 5 1 <
      literalKroneckerSGCVObj Z_M Z_k C_k W_prev 4 1 := by
    rw [literalKroneckerSGCVObj, literalKroneckerSGCVObj, hres (by norm_num), hres (by norm_num),
      hlden4, hlden5]
    simp; norm_num
  refine ⟨by linarith, by linarith, hrep_lt, hlit_lt, isMinOn_iff.mpr ?_, ?_⟩
  · intro Λ hΛ; rcases hΛ with rfl | rfl
    · exact le_rfl
    · exact hrep_lt.le
  · intro hmin
    have hle := isMinOn_iff.mp hmin 5 (by simp)
    linarith

section ContinuityAndExistence
/-- **Continuity of `Matrix.sGcvObj`** on `{Λ : ℝ | 0 < Λ + Λ_prev}` for nonempty `q`. -/
theorem continuousOn_sGcvObj {p q n : Type*} [Fintype p] [Fintype q] [Nonempty q]
    [Fintype n] [DecidableEq n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (b : q → ℝ) (w_prev : n → ℝ) (Λ_prev : ℝ) :
    ContinuousOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) {Λ : ℝ | 0 < Λ + Λ_prev} := by
  set U : Set ℝ := {Λ : ℝ | 0 < Λ + Λ_prev}
  have hcontN : Continuous fun Λ : ℝ ↦ Matrix.sampledTikNormal M A Λ Λ_prev :=
    continuous_matrix fun i j ↦ by simp only [Matrix.sampledTikNormal_apply]; split_ifs <;> fun_prop
  have hinv : ContinuousOn (fun Λ : ℝ ↦ Matrix.sampledTikInvCurvature M A Λ Λ_prev) U := by
    rw [show (fun Λ : ℝ ↦ Matrix.sampledTikInvCurvature M A Λ Λ_prev) = fun Λ ↦
      ((Matrix.sampledTikNormal M A Λ Λ_prev).det)⁻¹ •
        (Matrix.sampledTikNormal M A Λ Λ_prev).adjugate by
      ext Λ i j; rw [Matrix.sampledTikInvCurvature_def, Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (hcontN.matrix_det.continuousOn.inv₀ fun Λ hΛ ↦ isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_sampledTikNormal M A hΛ))).smul
      hcontN.matrix_adjugate.continuousOn
  have hcont_num : ContinuousOn (fun Λ ↦ (Fintype.card q : ℝ) *
      ‖WithLp.toLp 2 (A *ᵥ Matrix.sampledTikStep M A b w_prev Λ Λ_prev - b)‖ ^ 2) U := by
    rw [show (fun Λ ↦ (Fintype.card q : ℝ) *
      ‖WithLp.toLp 2 (A *ᵥ Matrix.sampledTikStep M A b w_prev Λ Λ_prev - b)‖ ^ 2) =
      (fun p : ℝ × Matrix n n ℝ ↦ (Fintype.card q : ℝ) * ∑ r : q, ((∑ j : n, A r j *
        (w_prev j - ∑ l : n, p.2 j l * ((Aᵀ *ᵥ (A *ᵥ w_prev - b)) l + p.1 * w_prev l))) - b r) ^ 2)
        ∘ fun Λ ↦ (Λ, Matrix.sampledTikInvCurvature M A Λ Λ_prev) by
      ext Λ; simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq,
        Matrix.sampledTikStep_def, Matrix.sampledTikBatchGrad_apply, Matrix.mulVec, dotProduct,
        Pi.sub_apply]]
    exact (by fun_prop : Continuous _).comp_continuousOn (continuousOn_id.prodMk hinv)
  have hcont_den : ContinuousOn (fun Λ ↦ Matrix.sGcvDenom M A Λ Λ_prev) U := by
    rw [show (fun Λ ↦ Matrix.sGcvDenom M A Λ Λ_prev) =
      (fun B : Matrix n n ℝ ↦
        (Fintype.card q : ℝ) - ∑ r : q, ∑ l : n, (∑ j : n, A r j * B j l) * A r l) ∘
        fun Λ ↦ Matrix.sampledTikInvCurvature M A Λ Λ_prev by
      ext Λ; simp only [Function.comp_apply, Matrix.sGcvDenom_def, Matrix.sampledTikInfluence_def,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]]
    exact (by fun_prop : Continuous _).comp_continuousOn hinv
  simp_rw [Matrix.sGcvObj_def]
  exact hcont_num.div (hcont_den.pow 2) fun Λ hΛ ↦
    pow_ne_zero 2 (Matrix.sGcvDenom_pos M A hΛ).ne'

/-- **Existence of Global `sGCV` Minimizers on Compact Intervals** `Set.Icc Λ_min Λ_max`. -/
theorem exists_isMinOn_sGcvObj_Icc {p q n : Type*} [Fintype p] [Fintype q] [Nonempty q]
    [Fintype n] [DecidableEq n] (M : Matrix p n ℝ) (A : Matrix q n ℝ) (b : q → ℝ)
    (w_prev : n → ℝ) (Λ_prev : ℝ) {Λ_min Λ_max : ℝ} (hle : Λ_min ≤ Λ_max)
    (hpos : 0 < Λ_min + Λ_prev) :
    ContinuousOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) (Set.Icc Λ_min Λ_max) ∧
      ∃ Λ_star ∈ Set.Icc Λ_min Λ_max,
        IsMinOn (fun Λ ↦ Matrix.sGcvObj M A b w_prev Λ Λ_prev) (Set.Icc Λ_min Λ_max) Λ_star := by
  have hcont := (continuousOn_sGcvObj M A b w_prev Λ_prev).mono
    fun Λ (hΛ : Λ ∈ Set.Icc Λ_min Λ_max) ↦ (by linarith [hΛ.1] : 0 < Λ + Λ_prev)
  exact ⟨hcont, isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle) hcont⟩

/-- **Existence of Simultaneous Multi-Target `sGCV` Minimizers** on `Set.Icc Λ_min Λ_max`. -/
theorem exists_isMinOn_repairedKroneckerSGCVObj_Icc {nTarget nOut memBatch batch : Type*}
    [Fintype nTarget] [DecidableEq nTarget] [Nonempty nTarget]
    [Fintype nOut] [DecidableEq nOut] [Fintype memBatch] [Fintype batch] [Nonempty batch]
    (Z_M : Matrix nOut memBatch ℝ) (Z_k : Matrix nOut batch ℝ) (C_k : Matrix nTarget batch ℝ)
    (W_prev : Matrix nTarget nOut ℝ) (Λ_prev : ℝ) {Λ_min Λ_max : ℝ}
    (hle : Λ_min ≤ Λ_max) (hpos : 0 < Λ_min + Λ_prev) :
    ∃ Λ_star ∈ Set.Icc Λ_min Λ_max,
      IsMinOn (fun Λ ↦ repairedKroneckerSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev)
        (Set.Icc Λ_min Λ_max) Λ_star ∧
      IsMinOn (fun Λ ↦ featureSGCVObj Z_M Z_k C_k W_prev Λ Λ_prev)
        (Set.Icc Λ_min Λ_max) Λ_star := by
  obtain ⟨Λ_star, hmem, hmin⟩ := (exists_isMinOn_sGcvObj_Icc
    (batchKroneckerMatrix (nTarget := nTarget) Z_M) (batchKroneckerMatrix (nTarget := nTarget) Z_k)
    (batchTargetVec C_k) W_prev.vec Λ_prev hle hpos).2
  exact ⟨Λ_star, hmem, hmin, (isMinOn_repairedKroneckerSGCVObj_iff_featureSGCVObj Z_M Z_k C_k
    W_prev Λ_prev (Set.Icc Λ_min Λ_max) Λ_star).mp hmin⟩
end ContinuityAndExistence
end MultiTargetSGCV
end Papers.arxiv_2109_14002
