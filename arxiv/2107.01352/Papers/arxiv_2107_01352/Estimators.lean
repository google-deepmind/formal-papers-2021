module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Moments.SampleMean

/-!
# Covariance Matrix Estimators, Shrinkage, and Oracle Rotationally-Invariant Estimators

This module formalizes Sections I and II.A–II.D of Z. Burda and A. Jarosz, *"Cleaning
large-dimensional covariance matrices for correlated samples"* (`arXiv:2107.01352`,
DOI `10.1103/PhysRevE.105.034136`), under standard Lean axioms.

Starting from centered random vectors $Y \in \mathbb{R}^N$ and rectangular $N \times T$ data
matrices, we formalize:
1. **Population and sample covariance matrices**: two-point population covariance
   $C_{ij} = \langle Y_i Y_j \rangle$, empirical sample covariance $E = \frac{1}{T} Y Y^{\top}$
   bridged to `Matrix.sampleCovariance`, symmetry, Hermitianness, positive semidefiniteness, and
   unbiasedness.
2. **Frobenius MSE loss, classical consistency, and big-data inconsistency**: squared Frobenius
   error $\| \Xi - C \|^2 = \mathrm{Tr}\,(\Xi - C)^2$, strong almost-sure consistency and
   $O(1/T)$ MSE convergence to zero in the classical fixed-$N$, $T \to \infty$ regime, the
   proportional big-data regime $N, T \to \infty$ with $N / T \to q > 0$, and exact isotropic
   Gaussian sample-covariance MSE $L(E) = N(N + 1)/T$ showing non-vanishing normalized loss
   $N^{-1} L(E) \to q$ and diverging total MSE $L(E) \to +\infty$.
3. **Bayesian / James–Stein mean shrinkage and Ledoit–Wolf linear covariance shrinkage**:
   least-squares and James–Stein mean estimators bridged to `ProbabilityTheory.jamesSteinEstimator`
   with strict total-MSE dominance in dimension $N \ge 3$ for $\sigma > 0$, Empirical Bayes
   conjugate Gaussian joint-MSE optimal linear shrinkage, and Ledoit–Wolf linear shrinkage
   $\Xi = \alpha_s E + (1 - \alpha_s) \mathbb{I}$ bridged to `ProbabilityTheory.covShrinkage`
   with strict positive definiteness and exact quadratic Frobenius-loss minimization.
4. **Rotationally-invariant estimators (RIE) and the oracle RIE**: rank-one eigenprojectors,
   spectral decompositions of $E$ and $C$, RIE matrices $\Xi = \sum_i \xi_i |\lambda_i\rangle
   \langle\lambda_i|$, inclusion of Ledoit–Wolf shrinkage in the RIE class, oracle eigenvalues
   $\xi_i = \langle \lambda_i | C | \lambda_i \rangle$, exact orthogonal decomposition and unique
   minimization of the Frobenius loss, eigenvector overlaps $\mathcal{O}(\lambda_i, c_j) =
   N |\langle \lambda_i | c_j \rangle|^2$, and the unconditional integral representation against
   the empirical spectral measure `Matrix.spectralMeasure`.

## Main declarations

* `Papers.arxiv_2107_01352.populationCovariance`, `Papers.arxiv_2107_01352.sampleEstimator`,
  `Papers.arxiv_2107_01352.sampleEstimator_eq_sampleCovariance`,
  `Papers.arxiv_2107_01352.posSemidef_populationCovariance`,
  `Papers.arxiv_2107_01352.posSemidef_sampleEstimator`,
  `Papers.arxiv_2107_01352.integral_sampleEstimator_apply`.
* `Papers.arxiv_2107_01352.frobeniusSqError`, `Papers.arxiv_2107_01352.mseLoss`,
  `Papers.arxiv_2107_01352.frobeniusSqError_eq_norm_sq`,
  `Papers.arxiv_2107_01352.frobeniusSqError_eq_trace_sq`,
  `Papers.arxiv_2107_01352.mseLoss_eq_integral_trace_sq`,
  `Papers.arxiv_2107_01352.tendsto_sampleEstimator_ae`,
  `Papers.arxiv_2107_01352.tendsto_mseLoss_sampleEstimator_zero`,
  `Papers.arxiv_2107_01352.IsBigDataRegime`,
  `Papers.arxiv_2107_01352.mseLoss_sampleEstimator_stdGaussian`,
  `Papers.arxiv_2107_01352.tendsto_inv_mul_mseLoss_bigDataRegime`,
  `Papers.arxiv_2107_01352.tendsto_mseLoss_atTop_bigDataRegime`.
* `Papers.arxiv_2107_01352.leastSquaresMean`, `Papers.arxiv_2107_01352.jamesSteinMean`,
  `Papers.arxiv_2107_01352.jamesSteinMean_eq_smul_jamesSteinEstimator`,
  `Papers.arxiv_2107_01352.jamesSteinMean_mse_lt_leastSquaresMean`,
  `Papers.arxiv_2107_01352.bayesLinearShrinkage_mse_min_iff`,
  `Papers.arxiv_2107_01352.linearShrinkage`, `Papers.arxiv_2107_01352.linearShrinkageTarget`,
  `Papers.arxiv_2107_01352.posDef_linearShrinkage`,
  `Papers.arxiv_2107_01352.mseLoss_linearShrinkage_unbiased_min_iff`.
* `Papers.arxiv_2107_01352.rankOneProj`,
  `Papers.arxiv_2107_01352.spectralDecomp_eq_sum_rankOneProj`,
  `Papers.arxiv_2107_01352.rieEstimator`,
  `Papers.arxiv_2107_01352.linearShrinkage_eq_rieEstimator`,
  `Papers.arxiv_2107_01352.oracleEigenvalues`, `Papers.arxiv_2107_01352.oracleRIE`,
  `Papers.arxiv_2107_01352.frobeniusSqError_rieEstimator`,
  `Papers.arxiv_2107_01352.trace_sq_rieEstimator_sub`,
  `Papers.arxiv_2107_01352.eigenvectorOverlap`,
  `Papers.arxiv_2107_01352.oracleEigenvalues_eq_sum_overlap`,
  `Papers.arxiv_2107_01352.spectralOverlap`,
  `Papers.arxiv_2107_01352.oracleEigenvalues_eq_integral_spectralMeasure`.

## Source correspondence

Corresponds to `main.tex` lines 39–144 (Sections I and II.A–II.D):
* Eq. (1): `populationCovariance`, `posSemidef_populationCovariance`.
* Eq. (2): `tendsto_sampleEstimator_ae`, `tendsto_mseLoss_sampleEstimator_zero`.
* Eq. (3): `sampleEstimator`, `sampleEstimator_eq_sampleCovariance`,
  `integral_sampleEstimator_apply`.
* Eq. (4): `frobeniusSqError`, `mseLoss`, `frobeniusSqError_eq_norm_sq`,
  `frobeniusSqError_eq_trace_sq`, `mseLoss_eq_integral_trace_sq`.
* Eq. (5): `IsBigDataRegime`, `mseLoss_sampleEstimator_stdGaussian`,
  `tendsto_inv_mul_mseLoss_bigDataRegime`, `tendsto_mseLoss_atTop_bigDataRegime`.
* Eq. (6), Eq. (7), line 105: `leastSquaresMean`, `jamesSteinMean`,
  `jamesSteinMean_mse_lt_leastSquaresMean`, `bayesLinearShrinkage_mse_min_iff`.
* Eq. (8): `linearShrinkage`, `linearShrinkageTarget`, `posDef_linearShrinkage`,
  `mseLoss_linearShrinkage_unbiased_min_iff`.
* Eq. (9), Eq. (10), line 125: `rankOneProj`,
  `spectralDecomp_eq_sum_rankOneProj`, `rieEstimator`, `linearShrinkage_eq_rieEstimator`.
* Eq. (11), Eq. (12), Eq. (13), Eq. (14),
  Eq. (15): `oracleEigenvalues`, `oracleRIE`,
  `frobeniusSqError_rieEstimator`, `eigenvectorOverlap`, `oracleEigenvalues_eq_sum_overlap`,
  `spectralOverlap`, `oracleEigenvalues_eq_integral_spectralMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix PaperLib ProbabilityTheory Real
open scoped ENNReal Function MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_01352

/-! ### 1. Population Covariance and Sample Covariance Estimator -/

/-- Population (true/signal) two-point second-moment covariance matrix
$C_{ij} = \langle Y_i Y_j \rangle$ of a centered $N$-dimensional random vector $Y$. -/
def populationCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Y : Ω → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Y ω i * Y ω j ∂μ

theorem populationCovariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Y : Ω → Fin N → ℝ) :
    populationCovariance μ Y = Matrix.of fun i j ↦ ∫ ω, Y ω i * Y ω j ∂μ := by
  rw [populationCovariance]

@[simp, grind =]
theorem populationCovariance_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Y : Ω → Fin N → ℝ) (i j : Fin N) :
    populationCovariance μ Y i j = ∫ ω, Y ω i * Y ω j ∂μ := by
  rw [populationCovariance_def]; rfl

theorem isSymm_populationCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Y : Ω → Fin N → ℝ) : (populationCovariance μ Y).IsSymm := by
  ext i j; simp only [transpose_apply, populationCovariance_apply, mul_comm (Y _ j)]

theorem isHermitian_populationCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Y : Ω → Fin N → ℝ) : (populationCovariance μ Y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_populationCovariance μ Y)

/-- Under pairwise product integrability, `populationCovariance μ Y` is positive semidefinite. -/
theorem posSemidef_populationCovariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    {Y : Ω → Fin N → ℝ} (hint : ∀ i j, Integrable (fun ω ↦ Y ω i * Y ω j) μ) :
    (populationCovariance μ Y).PosSemidef := by
  refine ⟨isHermitian_populationCovariance μ Y, fun x ↦ ?_⟩
  have hsum_eq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * populationCovariance μ Y i j * xj) =
        ∑ i : Fin N, ∑ j : Fin N, x i * x j * ∫ ω, Y ω i * Y ω j ∂μ := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [star_trivial, populationCovariance_apply]; ring
  rw [hsum_eq]
  have hterm (i j : Fin N) : Integrable (fun ω ↦ x i * x j * (Y ω i * Y ω j)) μ :=
    (hint i j).const_mul (x i * x j)
  have hrow (i : Fin N) :
      (∑ j : Fin N, x i * x j * ∫ ω, Y ω i * Y ω j ∂μ) =
        ∫ ω, ∑ j : Fin N, x i * x j * (Y ω i * Y ω j) ∂μ := by
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum Finset.univ fun j _ ↦ hterm i j).symm
  have hpull :
      (∑ i : Fin N, ∑ j : Fin N, x i * x j * ∫ ω, Y ω i * Y ω j ∂μ) =
        ∫ ω, (∑ i : Fin N, x i * Y ω i) ^ 2 ∂μ := by
    simp_rw [hrow]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull]; exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Coordinatewise $L^2$ integrability implies positive semidefiniteness of
`populationCovariance`. -/
theorem posSemidef_populationCovariance_of_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} {Y : Ω → Fin N → ℝ} (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ) :
    (populationCovariance μ Y).PosSemidef :=
  posSemidef_populationCovariance μ fun i j ↦ (hY i).integrable_mul (hY j)

/-- Sample covariance matrix estimator $E = \frac{1}{T} Y Y^{\top}$ of an $N \times T$ data
matrix $Y$. -/
def sampleEstimator {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / (T : ℝ)) • (Y * Yᵀ)

theorem sampleEstimator_def {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    sampleEstimator Y = (1 / (T : ℝ)) • (Y * Yᵀ) := by rw [sampleEstimator]

@[simp, grind =]
theorem sampleEstimator_apply {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) (i j : Fin N) :
    sampleEstimator Y i j = (1 / (T : ℝ)) * ∑ t : Fin T, Y i t * Y j t := by
  simp [sampleEstimator_def, Matrix.mul_apply]

theorem sampleEstimator_eq_sampleCovariance {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    sampleEstimator Y = Matrix.sampleCovariance Y := by
  simp [sampleEstimator_def, Matrix.sampleCovariance_def, conjTranspose_eq_transpose_of_trivial]

theorem isHermitian_sampleEstimator {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    (sampleEstimator Y).IsHermitian := by
  rw [sampleEstimator_eq_sampleCovariance]; exact Matrix.isHermitian_sampleCovariance Y

theorem isSymm_sampleEstimator {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    (sampleEstimator Y).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_sampleEstimator Y)

/-- The sample covariance estimator is positive semidefinite. -/
theorem posSemidef_sampleEstimator {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    (sampleEstimator Y).PosSemidef := by
  rw [sampleEstimator_eq_sampleCovariance]; exact Matrix.posSemidef_sampleCovariance Y

/-- Trace of `sampleEstimator` as column-normalized sum of squared entries. -/
theorem trace_sampleEstimator {N T : ℕ} (Y : Matrix (Fin N) (Fin T) ℝ) :
    (sampleEstimator Y).trace = (1 / (T : ℝ)) * ∑ i : Fin N, ∑ t : Fin T, Y i t ^ 2 := by
  simpa [sampleEstimator_eq_sampleCovariance, Real.norm_eq_abs, sq_abs] using
    Matrix.re_trace_sampleCovariance Y

/-- Entrywise unbiasedness of `sampleEstimator` for `1 ≤ T` when every sample column has two-point
covariance `C`. -/
theorem integral_sampleEstimator_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N T : ℕ}
    (hT : 1 ≤ T) {Y : Ω → Matrix (Fin N) (Fin T) ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hint : ∀ i j t, Integrable (fun ω ↦ Y ω i t * Y ω j t) μ)
    (hcov : ∀ i j t, ∫ ω, Y ω i t * Y ω j t ∂μ = C i j) (i j : Fin N) :
    ∫ ω, sampleEstimator (Y ω) i j ∂μ = C i j := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [sampleEstimator_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hint i j t]
  simp_rw [hcov i j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hT_ne]

/-- Entrywise unbiasedness of `sampleEstimator` when every column `t` has population covariance
matrix `C`. -/
theorem integral_sampleEstimator_apply_of_populationCovariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N T : ℕ} (hT : 1 ≤ T) {Y : Ω → Matrix (Fin N) (Fin T) ℝ}
    {C : Matrix (Fin N) (Fin N) ℝ}
    (hint : ∀ i j t, Integrable (fun ω ↦ Y ω i t * Y ω j t) μ)
    (hcov : ∀ t, populationCovariance μ (fun ω i ↦ Y ω i t) = C) (i j : Fin N) :
    ∫ ω, sampleEstimator (Y ω) i j ∂μ = C i j :=
  integral_sampleEstimator_apply μ hT hint
    (fun i' j' t ↦ by simpa using congrArg (fun M ↦ M i' j') (hcov t)) i j

/-! ### 2. Frobenius MSE Loss, Classical Consistency, and the Big-Data Regime -/

/-- Squared Frobenius estimation error $\sum_{i,j} (\Xi_{ij} - C_{ij})^2$ between an estimator
$\Xi$ and a population covariance matrix $C$. -/
def frobeniusSqError {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (Ξ i j - C i j) ^ 2

theorem frobeniusSqError_def {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusSqError Ξ C = ∑ i : Fin N, ∑ j : Fin N, (Ξ i j - C i j) ^ 2 := by
  rw [frobeniusSqError]

theorem frobeniusSqError_nonneg {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ frobeniusSqError Ξ C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem frobeniusSqError_eq_zero_iff {N : ℕ} {Ξ C : Matrix (Fin N) (Fin N) ℝ} :
    frobeniusSqError Ξ C = 0 ↔ Ξ = C := by
  rw [frobeniusSqError_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)))

theorem frobeniusSqError_comm {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusSqError Ξ C = frobeniusSqError C Ξ := by
  simp_rw [frobeniusSqError_def, sub_sq_comm]

open scoped Matrix.Norms.Frobenius in
/-- Identification of `frobeniusSqError Ξ C` with the squared Frobenius norm `‖Ξ - C‖ ^ 2`. -/
theorem frobeniusSqError_eq_norm_sq {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusSqError Ξ C = ‖Ξ - C‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, frobeniusSqError_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply, sq]

/-- Trace representation `frobeniusSqError Ξ C = ((Ξ - C)ᵀ * (Ξ - C)).trace`. -/
theorem frobeniusSqError_eq_trace_transpose_mul {N : ℕ} (Ξ C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusSqError Ξ C = ((Ξ - C)ᵀ * (Ξ - C)).trace := by
  open scoped Matrix.Norms.Frobenius in
  have h := Matrix.frobenius_inner_eq_trace_conjTranspose_mul (Ξ - C) (Ξ - C)
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusSqError_eq_norm_sq, ← real_inner_self_eq_norm_sq, h,
    conjTranspose_eq_transpose_of_trivial]

/-- For symmetric matrices `Ξ` and `C`, `frobeniusSqError Ξ C = ((Ξ - C) ^ 2).trace`. -/
theorem frobeniusSqError_eq_trace_sq {N : ℕ} {Ξ C : Matrix (Fin N) (Fin N) ℝ}
    (hΞ : Ξ.IsSymm) (hC : C.IsSymm) :
    frobeniusSqError Ξ C = ((Ξ - C) ^ 2).trace := by
  rw [frobeniusSqError_eq_trace_transpose_mul, (hΞ.sub hC).eq, sq]

/-- Mean-squared error (MSE) loss $L(\Xi) = \langle \| \Xi - C \|^2 \rangle$ of a random covariance
matrix estimator $\Xi$ relative to $C$. -/
def mseLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Ξ : Ω → Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∫ ω, frobeniusSqError (Ξ ω) C ∂μ

theorem mseLoss_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Ξ : Ω → Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    mseLoss μ Ξ C = ∫ ω, frobeniusSqError (Ξ ω) C ∂μ := by rw [mseLoss]

open scoped Matrix.Norms.Frobenius in
/-- Representation of `mseLoss` as the expected squared Frobenius norm `∫ ω, ‖Ξ ω - C‖ ^ 2 ∂μ`. -/
theorem mseLoss_eq_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (Ξ : Ω → Matrix (Fin N) (Fin N) ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    mseLoss μ Ξ C = ∫ ω, ‖Ξ ω - C‖ ^ 2 ∂μ := by
  simp_rw [mseLoss_def, frobeniusSqError_eq_norm_sq]

/-- Representation of `mseLoss` as `∫ ω, ((Ξ ω - C) ^ 2).trace ∂μ` for symmetric estimators and
targets. -/
theorem mseLoss_eq_integral_trace_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    {Ξ : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hΞ : ∀ ω, (Ξ ω).IsSymm) (hC : C.IsSymm) :
    mseLoss μ Ξ C = ∫ ω, ((Ξ ω - C) ^ 2).trace ∂μ :=
  integral_congr_ae (ae_of_all _ fun ω ↦ frobeniusSqError_eq_trace_sq (hΞ ω) hC)

/-- Entrywise decomposition of `mseLoss` under square-error integrability. -/
theorem mseLoss_eq_sum_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    {Ξ : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hint : ∀ i j, Integrable (fun ω ↦ (Ξ ω i j - C i j) ^ 2) μ) :
    mseLoss μ Ξ C = ∑ i : Fin N, ∑ j : Fin N, ∫ ω, (Ξ ω i j - C i j) ^ 2 ∂μ := by
  rw [mseLoss_def]; simp_rw [frobeniusSqError_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint i j

/-- Entrywise strong consistency in the classical regime: for pairwise independent identically
distributed samples with finite second moments, the `(i, j)` entry of `sampleEstimator` converges
almost surely to `populationCovariance μ (Y 0) i j` as `T → ∞`. -/
theorem tendsto_sampleEstimator_apply_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} {Y : ℕ → Ω → Fin N → ℝ}
    (hLp : ∀ k, MemLp (fun ω ↦ Y 0 ω k) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) μ μ) (i j : Fin N) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k) i j)
      atTop (𝓝 (populationCovariance μ (Y 0) i j)) := by
  let g : (Fin N → ℝ) → ℝ := fun v ↦ v i * v j
  have hg_meas : Measurable g := (measurable_pi_apply i).mul (measurable_pi_apply j)
  let Z : ℕ → Ω → ℝ := fun t ω ↦ g (Y t ω)
  filter_upwards [ProbabilityTheory.strong_law_ae_real Z ((hLp i).integrable_mul (hLp j))
    (fun s t hst ↦ (hindep hst).comp hg_meas hg_meas) fun t ↦ (hident t).comp hg_meas] with ω hω
  refine hω.congr fun T ↦ ?_
  simp only [Z, g, sampleEstimator_apply, of_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ Y t ω i * Y t ω j) T]; ring

/-- **Strong consistency in the classical regime** (`N` fixed, `T → ∞`): for pairwise independent
identically distributed samples in $L^2$, the sample covariance matrix `sampleEstimator` converges
almost surely to `populationCovariance μ (Y 0)`. -/
theorem tendsto_sampleEstimator_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} {Y : ℕ → Ω → Fin N → ℝ}
    (hLp : ∀ k, MemLp (fun ω ↦ Y 0 ω k) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun T : ℕ ↦ sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k))
      atTop (𝓝 (populationCovariance μ (Y 0))) := by
  have hall : ∀ᵐ ω ∂μ, ∀ i j : Fin N,
      Tendsto (fun T : ℕ ↦ sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k) i j)
        atTop (𝓝 (populationCovariance μ (Y 0) i j)) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      tendsto_sampleEstimator_apply_ae μ hLp hindep hident i j
  filter_upwards [hall] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω i j

/-- Exact non-asymptotic MSE formula for `sampleEstimator` on `1 ≤ T` pairwise independent
identically distributed samples with finite fourth-order cross-moments:
$L(E) = \frac{1}{T} \sum_{i,j} \mathbb{E}[(Y_{0,i} Y_{0,j} - C_{ij})^2]$. -/
theorem mseLoss_sampleEstimator_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N T : ℕ} (hT : 1 ≤ T) {Y : ℕ → Ω → Fin N → ℝ}
    (hLp : ∀ i j, MemLp (fun ω ↦ Y 0 ω i * Y 0 ω j) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) μ μ) :
    mseLoss μ (fun ω ↦ sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k))
      (populationCovariance μ (Y 0)) =
      (∑ i : Fin N, ∑ j : Fin N,
        ∫ ω, (Y 0 ω i * Y 0 ω j - populationCovariance μ (Y 0) i j) ^ 2 ∂μ) / (T : ℝ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (by omega)
  let c : Fin N → Fin N → ℝ := fun i j ↦ populationCovariance μ (Y 0) i j
  have hg_meas (i j : Fin N) : Measurable (fun v : Fin N → ℝ ↦ v i * v j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hZ_Lp (i j : Fin N) (t : Fin T) : MemLp (fun ω ↦ Y t ω i * Y t ω j) 2 μ :=
    ((hident t).comp (hg_meas i j)).symm.memLp_snd (hLp i j)
  have hZ_mean (i j : Fin N) (t : Fin T) : ∫ ω, Y t ω i * Y t ω j ∂μ = c i j :=
    ((hident t).comp (hg_meas i j)).integral_eq
  have hZ_indep (i j : Fin N) :
      Pairwise fun s t : Fin T ↦ (fun ω ↦ Y s ω i * Y s ω j) ⟂ᵢ[μ] (fun ω ↦ Y t ω i * Y t ω j) :=
    fun _ _ hst ↦ (hindep (Fin.val_ne_of_ne hst)).comp (hg_meas i j) (hg_meas i j)
  have hZ_err (i j : Fin N) (t : Fin T) :
      ∫ ω, (Y t ω i * Y t ω j - c i j) ^ 2 ∂μ = ∫ ω, (Y 0 ω i * Y 0 ω j - c i j) ^ 2 ∂μ :=
    ((hident t).comp (((hg_meas i j).sub measurable_const).pow_const 2)).integral_eq
  have hsample_eq (ω : Ω) (i j : Fin N) :
      sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k) i j =
        TauCeti.finiteMean ℝ (fun t : Fin T ↦ Y t ω i * Y t ω j) := by
    simp [sampleEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum]
  have hint_sq (i j : Fin N) :
      Integrable (fun ω ↦
        (sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k) i j - c i j) ^ 2) μ := by
    simp_rw [hsample_eq]
    have hsum_Lp := memLp_finsetSum Finset.univ fun t _ ↦ hZ_Lp i j t
    have hfm : (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ Y t ω i * Y t ω j)) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, Y t ω i * Y t ω j := by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum]
    have hmean_Lp :
        MemLp (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ Y t ω i * Y t ω j) - c i j) 2 μ :=
      ((hfm ▸ hsum_Lp.const_mul (T : ℝ)⁻¹ :
        MemLp (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ Y t ω i * Y t ω j)) 2 μ)).sub
          (memLp_const (c i j))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmean_Lp.aestronglyMeasurable).mp hmean_Lp
  rw [mseLoss_eq_sum_integral μ hint_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [hsample_eq]
  have hmse := TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq (hZ_Lp i j) (hZ_mean i j)
    (hZ_indep i j) (γ := ∫ ω, (Y 0 ω i * Y 0 ω j - c i j) ^ 2 ∂μ)
    (fun t ↦ by simpa [Real.norm_eq_abs, sq_abs] using hZ_err i j t)
  simpa [Real.norm_eq_abs, sq_abs, c] using hmse

/-- **MSE consistency in the classical regime**: for fixed `N` and pairwise independent identically
distributed samples with square-integrable two-point products, the Frobenius MSE loss of
`sampleEstimator` tends to `0` as `T → ∞`. -/
theorem tendsto_mseLoss_sampleEstimator_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {Y : ℕ → Ω → Fin N → ℝ}
    (hLp : ∀ i j, MemLp (fun ω ↦ Y 0 ω i * Y 0 ω j) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on Y))
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) μ μ) :
    Tendsto (fun T : ℕ ↦ mseLoss μ
      (fun ω ↦ sampleEstimator (Matrix.of fun k (t : Fin T) ↦ Y t ω k))
      (populationCovariance μ (Y 0))) atTop (𝓝 0) := by
  let V : ℝ := ∑ i : Fin N, ∑ j : Fin N,
    ∫ ω, (Y 0 ω i * Y 0 ω j - populationCovariance μ (Y 0) i j) ^ 2 ∂μ
  have hinv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun T : ℕ ↦ V / (T : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using (tendsto_const_nhds (x := V)).mul hinv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
  exact (mseLoss_sampleEstimator_eq_div μ hT hLp hindep hident).symm

/-- Proportional **big-data asymptotic regime** (Eq. (5)): $N_n \to \infty$,
$T_n \to \infty$, and $N_n / T_n \to q$ with $q > 0$. -/
def IsBigDataRegime (N_seq T_seq : ℕ → ℕ) (q : ℝ) : Prop :=
  0 < q ∧ Tendsto N_seq atTop atTop ∧ Tendsto T_seq atTop atTop ∧
    Tendsto (fun n ↦ (N_seq n : ℝ) / (T_seq n : ℝ)) atTop (𝓝 q)

theorem isBigDataRegime_def (N_seq T_seq : ℕ → ℕ) (q : ℝ) :
    IsBigDataRegime N_seq T_seq q ↔
      0 < q ∧ Tendsto N_seq atTop atTop ∧ Tendsto T_seq atTop atTop ∧
        Tendsto (fun n ↦ (N_seq n : ℝ) / (T_seq n : ℝ)) atTop (𝓝 q) := Iff.rfl

@[simp, grind =]
theorem isBigDataRegime_iff {N_seq T_seq : ℕ → ℕ} {q : ℝ} :
    IsBigDataRegime N_seq T_seq q ↔
      0 < q ∧ Tendsto N_seq atTop atTop ∧ Tendsto T_seq atTop atTop ∧
        Tendsto (fun n ↦ (N_seq n : ℝ) / (T_seq n : ℝ)) atTop (𝓝 q) := Iff.rfl

/-- Concrete inhabitation witness for `IsBigDataRegime`: for positive integers `a` and `b`,
`N_n = a * (n + 1)` and `T_n = b * (n + 1)` satisfy `IsBigDataRegime` with aspect ratio `a / b`. -/
theorem isBigDataRegime_linear {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsBigDataRegime (fun n ↦ a * (n + 1)) (fun n ↦ b * (n + 1)) ((a : ℝ) / (b : ℝ)) := by
  have hadd : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  refine ⟨by positivity, hadd.const_mul_atTop' ha, hadd.const_mul_atTop' hb,
    tendsto_const_nhds.congr fun n ↦ ?_⟩
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hn]

private lemma integral_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) : ∫ ω, Z ω ^ 2 ∂μ = 1 := by
  have h := hZ.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simpa [Function.comp_def, TauCeti.Probability.integral_sq_gaussianReal] using h

private lemma integral_pow_four_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) : ∫ ω, Z ω ^ 4 ∂μ = 3 := by
  have h := hZ.integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 4) (by fun_prop)
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h h4
  exact h.trans h4

private lemma memLp_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp Z p μ := hZ.memLp (memLp_id_gaussianReal' p hp)

private lemma integrable_pow_four_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    Integrable (fun ω ↦ Z ω ^ 4) μ := by
  have hg : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    refine ((memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr (ae_of_all _ fun x ↦ ?_)
    have habs : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    simpa [Real.norm_eq_abs] using habs
  exact hZ.integrable_comp hg

private lemma quad_min_iff {a b : ℝ} (ha : 0 < a) (x : ℝ) :
    (∀ y : ℝ, a * x ^ 2 - 2 * b * x ≤ a * y ^ 2 - 2 * b * y) ↔ x = b / a := by
  let x₀ := b / a
  have hident (u : ℝ) : a * u ^ 2 - 2 * b * u = a * (u - x₀) ^ 2 - b ^ 2 / a := by
    dsimp [x₀]; have hne : a ≠ 0 := ha.ne'; field_simp [hne]; ring
  constructor
  · intro h
    have hle := h x₀
    rw [hident x, hident x₀, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub] at hle
    have h0 : a * (x - x₀) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h0 ha) (sq_nonneg _)))
  · rintro rfl y
    rw [hident x₀, hident y, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub]
    have hnn : 0 ≤ a * (y - x₀) ^ 2 := by positivity
    linarith

/-- Exact Frobenius MSE of `sampleEstimator` on an $N \times T$ matrix of independent standard
Gaussian $\mathcal{N}(0, 1)$ entries (`1 ≤ N`, `1 ≤ T`):
$L(E) = \frac{N(N + 1)}{T}$. -/
theorem mseLoss_sampleEstimator_stdGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) {X : Ω → Matrix (Fin N) (Fin T) ℝ}
    (hindep : iIndepFun (fun p : Fin N × Fin T ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hlaw : ∀ i t, HasLaw (fun ω ↦ X ω i t) (gaussianReal 0 1) μ) :
    mseLoss μ (fun ω ↦ sampleEstimator (X ω)) (1 : Matrix (Fin N) (Fin N) ℝ) =
      (N : ℝ) * ((N : ℝ) + 1) / (T : ℝ) := by
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp (by omega)
  have : IsProbabilityMeasure μ := (hlaw ⟨0, by omega⟩ ⟨0, by omega⟩).isProbabilityMeasure
  let d : Fin N → Fin N → ℝ := fun i j ↦ (1 : Matrix (Fin N) (Fin N) ℝ) i j
  have hZ_Lp (i j : Fin N) (t : Fin T) : MemLp (fun ω ↦ X ω i t * X ω j t) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ X ω i t * X ω j t) μ :=
      ((hlaw i t).aemeasurable.mul (hlaw j t).aemeasurable).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (((integrable_pow_four_stdGaussian (hlaw i t)).add
      (integrable_pow_four_stdGaussian (hlaw j t))).const_mul 2⁻¹).mono' (by fun_prop)
      (ae_of_all _ fun ω ↦ ?_)
    have hnorm : ‖‖X ω i t * X ω j t‖ ^ 2‖ = (X ω i t * X ω j t) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    change (X ω i t * X ω j t) ^ 2 ≤ 2⁻¹ * (X ω i t ^ 4 + X ω j t ^ 4)
    nlinarith [sq_nonneg (X ω i t ^ 2 - X ω j t ^ 2)]
  have hZ_mean (i j : Fin N) (t : Fin T) : ∫ ω, X ω i t * X ω j t ∂μ = d i j := by
    by_cases hij : i = j
    · subst hij; simpa [d, sq] using integral_sq_stdGaussian (hlaw i t)
    · have hind : (fun ω ↦ X ω i t) ⟂ᵢ[μ] (fun ω ↦ X ω j t) :=
        hindep.indepFun (fun h ↦ hij (Prod.mk.inj h).1)
      have hmul := hind.integral_mul_eq_mul_integral
        ((hlaw i t).aemeasurable.aestronglyMeasurable)
        ((hlaw j t).aemeasurable.aestronglyMeasurable)
      have h0 : ∫ ω, X ω i t ∂μ = 0 := by rw [(hlaw i t).integral_eq, integral_id_gaussianReal]
      dsimp only [d]; rw [Matrix.one_apply_ne hij]; simpa [Pi.mul_apply, h0] using hmul
  have hZ_indep (i j : Fin N) :
      Pairwise fun s t : Fin T ↦ (fun ω ↦ X ω i s * X ω j s) ⟂ᵢ[μ] (fun ω ↦ X ω i t * X ω j t) :=
    fun s t hst ↦ hindep.indepFun_mul_mul₀ (fun p ↦ (hlaw p.1 p.2).aemeasurable)
      (i, s) (j, s) (i, t) (j, t) (fun h ↦ hst (Prod.mk.inj h).2) (fun h ↦ hst (Prod.mk.inj h).2)
      (fun h ↦ hst (Prod.mk.inj h).2) (fun h ↦ hst (Prod.mk.inj h).2)
  have hZ_var (i j : Fin N) (t : Fin T) :
      ∫ ω, (X ω i t * X ω j t - d i j) ^ 2 ∂μ = if i = j then 2 else 1 := by
    by_cases hij : i = j
    · subst hij; simp only [d, Matrix.one_apply_eq, ↓reduceIte]
      have hint4 := integrable_pow_four_stdGaussian (hlaw i t)
      have hint2 : Integrable (fun ω ↦ X ω i t ^ 2) μ := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (memLp_two_iff_integrable_sq_norm (hlaw i t).aemeasurable.aestronglyMeasurable).mp
            (memLp_stdGaussian (hlaw i t) 2 (by norm_num))
      simp_rw [show ∀ ω, (X ω i t * X ω i t - 1) ^ 2 = (X ω i t ^ 4 - 2 * X ω i t ^ 2) + 1
        from fun _ ↦ by ring]
      rw [integral_add (f := fun ω ↦ X ω i t ^ 4 - 2 * X ω i t ^ 2) (g := fun _ ↦ (1 : ℝ))
          (hint4.sub (hint2.const_mul 2)) (integrable_const 1),
        integral_sub (f := fun ω ↦ X ω i t ^ 4) (g := fun ω ↦ 2 * X ω i t ^ 2)
          hint4 (hint2.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_pow_four_stdGaussian (hlaw i t), integral_sq_stdGaussian (hlaw i t)]
      norm_num
    · simp only [d, Matrix.one_apply_ne hij, hij, ↓reduceIte, sub_zero, mul_pow]
      have hind_sq : (fun ω ↦ X ω i t ^ 2) ⟂ᵢ[μ] (fun ω ↦ X ω j t ^ 2) :=
        (hindep.indepFun (show (i, t) ≠ (j, t) from fun h ↦ hij (Prod.mk.inj h).1)).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      simpa [Pi.mul_apply, integral_sq_stdGaussian (hlaw i t),
        integral_sq_stdGaussian (hlaw j t)] using hind_sq.integral_mul_eq_mul_integral
          (((hlaw i t).aemeasurable.pow_const 2).aestronglyMeasurable)
          (((hlaw j t).aemeasurable.pow_const 2).aestronglyMeasurable)
  have hsample_eq (ω : Ω) (i j : Fin N) :
      sampleEstimator (X ω) i j = TauCeti.finiteMean ℝ (fun t : Fin T ↦ X ω i t * X ω j t) := by
    simp [sampleEstimator_apply, TauCeti.finiteMean_eq_inv_smul_sum]
  have hint_sq (i j : Fin N) :
      Integrable (fun ω ↦ (sampleEstimator (X ω) i j - d i j) ^ 2) μ := by
    simp_rw [hsample_eq]
    have hsum_Lp := memLp_finsetSum Finset.univ fun t _ ↦ hZ_Lp i j t
    have hfm : (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ X ω i t * X ω j t)) =
        fun ω ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, X ω i t * X ω j t := by
      ext ω; simp [TauCeti.finiteMean_eq_inv_smul_sum]
    have hmean_Lp :
        MemLp (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ X ω i t * X ω j t) - d i j) 2 μ :=
      ((hfm ▸ hsum_Lp.const_mul (T : ℝ)⁻¹ :
        MemLp (fun ω ↦ TauCeti.finiteMean ℝ (fun t : Fin T ↦ X ω i t * X ω j t)) 2 μ)).sub
          (memLp_const (d i j))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmean_Lp.aestronglyMeasurable).mp hmean_Lp
  rw [mseLoss_eq_sum_integral μ hint_sq]
  have hentry (i j : Fin N) :
      ∫ ω, (sampleEstimator (X ω) i j - d i j) ^ 2 ∂μ =
        (if i = j then (2 : ℝ) else 1) / (T : ℝ) := by
    simp_rw [hsample_eq]
    have hmse := TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq (hZ_Lp i j) (hZ_mean i j)
      (hZ_indep i j) (γ := if i = j then (2 : ℝ) else 1) (fun t ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using hZ_var i j t)
    simpa [Real.norm_eq_abs, sq_abs] using hmse
  have hsum_div :
      (∑ i : Fin N, ∑ j : Fin N,
        ∫ ω, (sampleEstimator (X ω) i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) ^ 2 ∂μ) =
        (∑ i : Fin N, ∑ j : Fin N, (if i = j then (2 : ℝ) else 1)) / (T : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ hentry i j
  rw [hsum_div]
  have hinner (i : Fin N) : (∑ j : Fin N, (if i = j then (2 : ℝ) else 1)) = (N : ℝ) + 1 := by
    have hsplit (j : Fin N) :
        (if i = j then (2 : ℝ) else 1) = (1 : ℝ) + if j = i then 1 else 0 := by
      by_cases hji : j = i
      · subst hji; norm_num
      · simp [hji, Ne.symm hji]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- In `IsBigDataRegime N_seq T_seq q`, the dimension-normalized isotropic Gaussian
sample-covariance MSE `(N_seq n : ℝ)⁻¹ * L(E_n)` converges to `q > 0` rather than vanishing. -/
theorem tendsto_inv_mul_mseLoss_bigDataRegime
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {N_seq T_seq : ℕ → ℕ} {q : ℝ} (hreg : IsBigDataRegime N_seq T_seq q)
    (X : ∀ n, Ω n → Matrix (Fin (N_seq n)) (Fin (T_seq n)) ℝ)
    (hindep : ∀ n, iIndepFun (fun p : Fin (N_seq n) × Fin (T_seq n) ↦ fun ω ↦ X n ω p.1 p.2) (μ n))
    (hlaw : ∀ n i t, HasLaw (fun ω ↦ X n ω i t) (gaussianReal 0 1) (μ n)) :
    Tendsto (fun n ↦ (N_seq n : ℝ)⁻¹ *
      mseLoss (μ n) (fun ω ↦ sampleEstimator (X n ω)) 1) atTop (𝓝 q) := by
  rcases hreg with ⟨_, hN_top, hT_top, hratio⟩
  have h1T : Tendsto (fun n ↦ (1 : ℝ) / (T_seq n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hT_top)
  refine (show Tendsto (fun n ↦ (N_seq n : ℝ) / (T_seq n : ℝ) + (1 : ℝ) / (T_seq n : ℝ))
    atTop (𝓝 q) by simpa using hratio.add h1T).congr' ?_
  filter_upwards [hN_top.eventually_ge_atTop 1, hT_top.eventually_ge_atTop 1] with n hNn hTn
  rw [mseLoss_sampleEstimator_stdGaussian (μ n) hNn hTn (hindep n) (hlaw n)]
  have hN_ne : (N_seq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : (T_seq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne, hT_ne]

/-- In `IsBigDataRegime N_seq T_seq q`, the unnormalized isotropic Gaussian sample-covariance MSE
`L(E_n)` diverges to `+∞`. -/
theorem tendsto_mseLoss_atTop_bigDataRegime
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {N_seq T_seq : ℕ → ℕ} {q : ℝ} (hreg : IsBigDataRegime N_seq T_seq q)
    (X : ∀ n, Ω n → Matrix (Fin (N_seq n)) (Fin (T_seq n)) ℝ)
    (hindep : ∀ n, iIndepFun (fun p : Fin (N_seq n) × Fin (T_seq n) ↦ fun ω ↦ X n ω p.1 p.2) (μ n))
    (hlaw : ∀ n i t, HasLaw (fun ω ↦ X n ω i t) (gaussianReal 0 1) (μ n)) :
    Tendsto (fun n ↦ mseLoss (μ n) (fun ω ↦ sampleEstimator (X n ω)) 1) atTop atTop := by
  have hnorm := tendsto_inv_mul_mseLoss_bigDataRegime μ hreg X hindep hlaw
  rcases hreg with ⟨hq, hN_top, _, _⟩
  have hN_real : Tendsto (fun n ↦ (N_seq n : ℝ)) atTop atTop := by
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.comp hN_top
  refine (Tendsto.pos_mul_atTop hq hnorm hN_real).congr' ?_
  filter_upwards [hN_top.eventually_ge_atTop 1] with n hNn
  have hN_ne : (N_seq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

/-! ### 3. Bayesian / James–Stein Mean Shrinkage and Ledoit–Wolf Linear Shrinkage -/

/-- Standard least-squares (maximum-likelihood) estimator $\vec{\mu}_{\mathrm{LS}} = \vec{y}$ of
the mean vector of an $N$-dimensional Gaussian observation (Eq. (6)). -/
def leastSquaresMean {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) := y

theorem leastSquaresMean_def {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : leastSquaresMean y = y := by
  rw [leastSquaresMean]

@[simp, grind =]
theorem leastSquaresMean_apply {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    leastSquaresMean y i = y i := by rw [leastSquaresMean_def]

/-- James–Stein shrinkage estimator
$\vec{\mu}_{\mathrm{JS}} = \left(1 - \frac{(N - 2) \sigma^2}{\| \vec{y} \|^2}\right) \vec{y}$
for an $N$-dimensional Gaussian observation with covariance $\sigma^2 \mathbb{I}$
(Eq. (7)). -/
def jamesSteinMean {N : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (1 - ((N : ℝ) - 2) * σ ^ 2 / ‖y‖ ^ 2) • y

theorem jamesSteinMean_def {N : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    jamesSteinMean σ y = (1 - ((N : ℝ) - 2) * σ ^ 2 / ‖y‖ ^ 2) • y := by rw [jamesSteinMean]

@[simp, grind =]
theorem jamesSteinMean_apply {N : ℕ} (σ : ℝ) (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    jamesSteinMean σ y i = (1 - ((N : ℝ) - 2) * σ ^ 2 / ‖y‖ ^ 2) * y i := by
  rw [jamesSteinMean_def]; rfl

@[simp, grind =]
theorem jamesSteinMean_zero {N : ℕ} (σ : ℝ) :
    jamesSteinMean σ (0 : EuclideanSpace ℝ (Fin N)) = 0 := by ext i; simp [jamesSteinMean_apply]

/-- Exact scale-equivariance bridge between `jamesSteinMean σ y` and
`ProbabilityTheory.jamesSteinEstimator` for `σ ≠ 0`. -/
theorem jamesSteinMean_eq_smul_jamesSteinEstimator {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    jamesSteinMean σ y = σ • ProbabilityTheory.jamesSteinEstimator (σ⁻¹ • y) := by
  rw [jamesSteinMean_def, ProbabilityTheory.jamesSteinEstimator_def,
    smul_comm σ _ (σ⁻¹ • y), smul_smul σ σ⁻¹ y, mul_inv_cancel₀ hσ, one_smul]
  congr 1
  by_cases hy : y = 0
  · simp [hy]
  · have hy_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    rw [Fintype.card_fin, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hy_ne, hσ2, hσ]

/-- Total MSE of `leastSquaresMean` under $Y = \vec{\mu}_0 + \sigma Z$,
$Z \sim \mathcal{N}(0, \mathbb{I}_N)$, equals $N \sigma^2$. -/
theorem mse_leastSquaresMean_gaussian {N : ℕ} (μ₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin N),
      ‖leastSquaresMean (μ₀ + σ • z) - μ₀‖ ^ 2 ∂(multivariateGaussian 0 1) =
      (N : ℝ) * σ ^ 2 := by
  simp_rw [leastSquaresMean_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul]
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ))
    IsGaussian.memLp_two_id 0
  rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
    Matrix.trace_one, Fintype.card_fin] at hcov
  simp only [sub_zero] at hcov; rw [hcov, mul_comm]

/-- **James–Stein strict total-MSE dominance** (Eq. (7)): in dimension `3 ≤ N`, for
every true mean `μ₀` and noise scale `0 < σ`, `jamesSteinMean σ` achieves strictly smaller total
MSE than `leastSquaresMean` under $Y = \vec{\mu}_0 + \sigma Z$, $Z \sim \mathcal{N}(0, \mathbb{I})$.
-/
theorem jamesSteinMean_mse_lt_leastSquaresMean {N : ℕ} (hN : 3 ≤ N)
    (μ₀ : EuclideanSpace ℝ (Fin N)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin N),
      ‖jamesSteinMean σ (μ₀ + σ • z) - μ₀‖ ^ 2 ∂(multivariateGaussian 0 1) <
    ∫ z : EuclideanSpace ℝ (Fin N),
      ‖leastSquaresMean (μ₀ + σ • z) - μ₀‖ ^ 2 ∂(multivariateGaussian 0 1) := by
  rw [mse_leastSquaresMean_gaussian]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hpoint (z : EuclideanSpace ℝ (Fin N)) :
      ‖jamesSteinMean σ (μ₀ + σ • z) - μ₀‖ ^ 2 =
        σ ^ 2 * ‖ProbabilityTheory.jamesSteinEstimator (σ⁻¹ • μ₀ + z) - σ⁻¹ • μ₀‖ ^ 2 := by
    have hdiff : jamesSteinMean σ (μ₀ + σ • z) - μ₀ =
        σ • (ProbabilityTheory.jamesSteinEstimator (σ⁻¹ • μ₀ + z) - σ⁻¹ • μ₀) := by
      rw [jamesSteinMean_eq_smul_jamesSteinEstimator hσ_ne, smul_add, smul_smul,
        inv_mul_cancel₀ hσ_ne, one_smul, smul_sub, smul_smul, mul_inv_cancel₀ hσ_ne, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpoint]; rw [integral_const_mul]
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1).map
      (fun z ↦ σ⁻¹ • μ₀ + z) = multivariateGaussian (σ⁻¹ • μ₀) 1 := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin N)) Matrix.PosSemidef.one (σ⁻¹ • μ₀) 1
  let g : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ ‖ProbabilityTheory.jamesSteinEstimator y - σ⁻¹ • μ₀‖ ^ 2
  have hg_meas : Measurable g :=
    ((ProbabilityTheory.measurable_jamesSteinEstimator.sub measurable_const).norm).pow_const 2
  change σ ^ 2 * ∫ z, g (σ⁻¹ • μ₀ + z) ∂(multivariateGaussian 0 1) < (N : ℝ) * σ ^ 2
  rw [show ∫ z, g (σ⁻¹ • μ₀ + z) ∂(multivariateGaussian 0 1) =
    ∫ y, g y ∂(multivariateGaussian (σ⁻¹ • μ₀) 1) by
      rw [← hmap, integral_map (measurable_const_add (σ⁻¹ • μ₀)).aemeasurable
        hg_meas.aestronglyMeasurable]]
  have hlt := ProbabilityTheory.jamesStein_mse_lt_ml (by simpa using hN) (σ⁻¹ • μ₀)
  rw [Fintype.card_fin] at hlt; nlinarith [sq_pos_of_pos hσ, hlt]

/-- **Empirical Bayes conjugate Gaussian joint MSE** (Section II.C, line 105): when the prior on
$\vec{\mu}$ is $\mathcal{N}(0, \tau_0^2 \mathbb{I}_N)$ and the observation noise is independent
$\vec{\varepsilon} = \sigma Z$ with $Z \sim \mathcal{N}(0, \mathbb{I}_N)$, the joint MSE of a
linear shrinkage estimator $c (\vec{\mu} + \vec{\varepsilon})$ equals
$N \left((c - 1)^2 \tau_0^2 + c^2 \sigma^2\right)$. -/
theorem bayesLinearShrinkage_joint_mse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {μ_rv Z : Ω → EuclideanSpace ℝ (Fin N)} {τ₀ σ : ℝ}
    (hindep : μ_rv ⟂ᵢ[P] Z)
    (hμ_law : HasLaw μ_rv (multivariateGaussian 0 (τ₀ ^ 2 • 1)) P)
    (hZ_law : HasLaw Z (multivariateGaussian 0 1) P) (c : ℝ) :
    ∫ ω, ‖c • (μ_rv ω + σ • Z ω) - μ_rv ω‖ ^ 2 ∂P =
      (N : ℝ) * ((c - 1) ^ 2 * τ₀ ^ 2 + c ^ 2 * σ ^ 2) := by
  have : IsProbabilityMeasure P := hZ_law.isProbabilityMeasure
  have hμ_Lp : MemLp μ_rv 2 P := hμ_law.memLp IsGaussian.memLp_two_id
  have hZ_Lp : MemLp Z 2 P := hZ_law.memLp IsGaussian.memLp_two_id
  have hμ_int2 := (memLp_two_iff_integrable_sq_norm hμ_Lp.aestronglyMeasurable).mp hμ_Lp
  have hZ_int2 := (memLp_two_iff_integrable_sq_norm hZ_Lp.aestronglyMeasurable).mp hZ_Lp
  have hi_int (i : Fin N) : Integrable (fun ω ↦ μ_rv ω i * Z ω i) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ_Lp).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ_Lp)
  have hsum_inner : (fun ω ↦ ⟪μ_rv ω, Z ω⟫) = fun ω ↦ ∑ i : Fin N, μ_rv ω i * Z ω i := by
    ext ω; simp [PiLp.inner_apply, mul_comm]
  have hcross_int : Integrable (fun ω ↦ ⟪μ_rv ω, Z ω⟫) P :=
    hsum_inner ▸ integrable_finsetSum Finset.univ fun i _ ↦ hi_int i
  have hcross_zero : ∫ ω, ⟪μ_rv ω, Z ω⟫ ∂P = 0 := by
    rw [hsum_inner, integral_finsetSum Finset.univ fun i _ ↦ hi_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmul := (hindep.comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
      (EuclideanSpace.proj (𝕜 := ℝ) i).measurable).integral_mul_eq_mul_integral
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ_Lp).aestronglyMeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hZ_Lp).aestronglyMeasurable
    have hc := hZ_law.integral_comp (f := fun x : EuclideanSpace ℝ (Fin N) ↦ x i) (by fun_prop)
    have hev := TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin N)) (1 : Matrix (Fin N) (Fin N) ℝ) i
    simp only [Function.comp_def] at hc
    have h0 : ∫ ω, Z ω i ∂P = 0 := by rw [hc]; simpa using hev
    simpa [Pi.mul_apply, h0] using hmul
  have hμ_norm : ∫ ω, ‖μ_rv ω‖ ^ 2 ∂P = (N : ℝ) * τ₀ ^ 2 := by
    have hpsd := (Matrix.PosSemidef.one : (1 : Matrix (Fin N) (Fin N) ℝ).PosSemidef).smul
      (sq_nonneg τ₀)
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (τ₀ ^ 2 • 1)) IsGaussian.memLp_two_id 0
    rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hpsd, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at hcov
    simpa [Function.comp_def, sub_zero] using
      (hμ_law.integral_comp (f := fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - 0‖ ^ 2)
        (by fun_prop)).trans hcov
  have hZ_norm : ∫ ω, ‖Z ω‖ ^ 2 ∂P = (N : ℝ) := by
    have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) 1) IsGaussian.memLp_two_id 0
    rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
      Matrix.trace_one, Fintype.card_fin] at hcov
    simpa [Function.comp_def, sub_zero] using
      (hZ_law.integral_comp (f := fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - 0‖ ^ 2)
        (by fun_prop)).trans hcov
  simp_rw [show ∀ ω, ‖c • (μ_rv ω + σ • Z ω) - μ_rv ω‖ ^ 2 =
      ((c - 1) ^ 2 * ‖μ_rv ω‖ ^ 2 + 2 * (c - 1) * (c * σ) * ⟪μ_rv ω, Z ω⟫) +
        (c * σ) ^ 2 * ‖Z ω‖ ^ 2 from fun ω ↦ by
    have hvec : c • (μ_rv ω + σ • Z ω) - μ_rv ω = (c - 1) • μ_rv ω + (c * σ) • Z ω := by
      rw [smul_add, sub_smul, one_smul, smul_smul]; abel
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring]
  rw [integral_add
      (f := fun ω ↦ (c - 1) ^ 2 * ‖μ_rv ω‖ ^ 2 + 2 * (c - 1) * (c * σ) * ⟪μ_rv ω, Z ω⟫)
      (g := fun ω ↦ (c * σ) ^ 2 * ‖Z ω‖ ^ 2)
      ((hμ_int2.const_mul _).add (hcross_int.const_mul _)) (hZ_int2.const_mul _),
    integral_add (f := fun ω ↦ (c - 1) ^ 2 * ‖μ_rv ω‖ ^ 2)
      (g := fun ω ↦ 2 * (c - 1) * (c * σ) * ⟪μ_rv ω, Z ω⟫)
      (hμ_int2.const_mul _) (hcross_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hμ_norm, hcross_zero, hZ_norm]
  ring

/-- Unique minimization of the Empirical Bayes conjugate Gaussian joint MSE at the posterior-mean
shrinkage factor $c^* = \frac{\tau_0^2}{\sigma^2 + \tau_0^2}$. -/
theorem bayesLinearShrinkage_mse_min_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (hN : 1 ≤ N) {μ_rv Z : Ω → EuclideanSpace ℝ (Fin N)} {τ₀ σ : ℝ}
    (hpos : 0 < σ ^ 2 + τ₀ ^ 2) (hindep : μ_rv ⟂ᵢ[P] Z)
    (hμ_law : HasLaw μ_rv (multivariateGaussian 0 (τ₀ ^ 2 • 1)) P)
    (hZ_law : HasLaw Z (multivariateGaussian 0 1) P) (c : ℝ) :
    (∀ c' : ℝ,
      ∫ ω, ‖c • (μ_rv ω + σ • Z ω) - μ_rv ω‖ ^ 2 ∂P ≤
        ∫ ω, ‖c' • (μ_rv ω + σ • Z ω) - μ_rv ω‖ ^ 2 ∂P) ↔
      c = τ₀ ^ 2 / (σ ^ 2 + τ₀ ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrw (x : ℝ) :
      ∫ ω, ‖x • (μ_rv ω + σ • Z ω) - μ_rv ω‖ ^ 2 ∂P =
        ((N : ℝ) * (σ ^ 2 + τ₀ ^ 2) * x ^ 2 - 2 * ((N : ℝ) * τ₀ ^ 2) * x) +
          (N : ℝ) * τ₀ ^ 2 := by
    rw [bayesLinearShrinkage_joint_mse P hindep hμ_law hZ_law x]; ring
  simp_rw [hrw, add_le_add_iff_right]
  rw [quad_min_iff (mul_pos hN_pos hpos) c]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hne : σ ^ 2 + τ₀ ^ 2 ≠ 0 := hpos.ne'
  exact iff_of_eq (congrArg (c = ·) (by field_simp [hN_ne, hne]))

/-- Ledoit–Wolf linear covariance shrinkage estimator
$\Xi = \alpha_s E + (1 - \alpha_s) \mathbb{I}$ interpolating between the sample estimator $E$ and
the identity matrix (Eq. (8)). -/
def linearShrinkage {N : ℕ} (α_s : ℝ) (E : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  α_s • E + (1 - α_s) • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem linearShrinkage_def {N : ℕ} (α_s : ℝ) (E : Matrix (Fin N) (Fin N) ℝ) :
    linearShrinkage α_s E = α_s • E + (1 - α_s) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [linearShrinkage]

@[simp, grind =]
theorem linearShrinkage_apply {N : ℕ} (α_s : ℝ) (E : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    linearShrinkage α_s E i j =
      α_s * E i j + (1 - α_s) * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  simp [linearShrinkage_def]

/-- Generalized Ledoit–Wolf linear shrinkage estimator
$\Xi = \alpha_s E + (1 - \alpha_s) C_0$ shrinking toward an arbitrary prior covariance matrix $C_0$
(Section II.C, line 111). -/
def linearShrinkageTarget {N : ℕ} (α_s : ℝ) (E C₀ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  α_s • E + (1 - α_s) • C₀

theorem linearShrinkageTarget_def {N : ℕ} (α_s : ℝ) (E C₀ : Matrix (Fin N) (Fin N) ℝ) :
    linearShrinkageTarget α_s E C₀ = α_s • E + (1 - α_s) • C₀ := by
  rw [linearShrinkageTarget]

@[simp, grind =]
theorem linearShrinkageTarget_apply {N : ℕ} (α_s : ℝ) (E C₀ : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    linearShrinkageTarget α_s E C₀ i j = α_s * E i j + (1 - α_s) * C₀ i j := by
  simp [linearShrinkageTarget_def]

@[simp, grind =]
theorem linearShrinkageTarget_one {N : ℕ} (α_s : ℝ) (E : Matrix (Fin N) (Fin N) ℝ) :
    linearShrinkageTarget α_s E 1 = linearShrinkage α_s E := by
  rw [linearShrinkageTarget_def, linearShrinkage_def]

/-- Exact bridge between `linearShrinkageTarget` and `ProbabilityTheory.covShrinkage`. -/
theorem linearShrinkageTarget_eq_covShrinkage {N : ℕ} (α_s : ℝ)
    (E C₀ : Matrix (Fin N) (Fin N) ℝ) :
    linearShrinkageTarget α_s E C₀ = ProbabilityTheory.covShrinkage (1 - α_s) E C₀ := by
  rw [linearShrinkageTarget_def, ProbabilityTheory.covShrinkage_def, sub_sub_cancel]

/-- Exact bridge between `linearShrinkage` and `ProbabilityTheory.covShrinkage`. -/
theorem linearShrinkage_eq_covShrinkage {N : ℕ} (α_s : ℝ) (E : Matrix (Fin N) (Fin N) ℝ) :
    linearShrinkage α_s E = ProbabilityTheory.covShrinkage (1 - α_s) E 1 :=
  linearShrinkageTarget_eq_covShrinkage α_s E 1

theorem isSymm_linearShrinkageTarget {N : ℕ} (α_s : ℝ) {E C₀ : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsSymm) (hC₀ : C₀.IsSymm) : (linearShrinkageTarget α_s E C₀).IsSymm := by
  rw [linearShrinkageTarget_eq_covShrinkage]
  exact ProbabilityTheory.isSymm_covShrinkage (1 - α_s) hE hC₀

theorem isSymm_linearShrinkage {N : ℕ} (α_s : ℝ) {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsSymm) :
    (linearShrinkage α_s E).IsSymm :=
  isSymm_linearShrinkageTarget α_s hE isSymm_one

/-- Strict positive definiteness of `linearShrinkageTarget` when `E.PosSemidef`, `C₀.PosDef`, and
`α_s ∈ [0, 1)`. -/
theorem posDef_linearShrinkageTarget {N : ℕ} {α_s : ℝ} {E C₀ : Matrix (Fin N) (Fin N) ℝ}
    (hα : α_s ∈ Set.Ico (0 : ℝ) 1) (hE : E.PosSemidef) (hC₀ : C₀.PosDef) :
    (linearShrinkageTarget α_s E C₀).PosDef := by
  rw [linearShrinkageTarget_eq_covShrinkage]
  exact ProbabilityTheory.PosSemidef.posDef_covShrinkage_right
    (sub_pos.mpr hα.2) (by linarith [hα.1]) hE hC₀

/-- Strict positive definiteness of `linearShrinkage α_s E` for `E.PosSemidef` and
`α_s ∈ [0, 1)`. -/
theorem posDef_linearShrinkage {N : ℕ} {α_s : ℝ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hα : α_s ∈ Set.Ico (0 : ℝ) 1) (hE : E.PosSemidef) :
    (linearShrinkage α_s E).PosDef :=
  posDef_linearShrinkageTarget hα hE Matrix.PosDef.one

section FrobeniusShrinkage
open scoped Matrix.Norms.Frobenius

/-- Exact quadratic expansion of `frobeniusSqError (linearShrinkageTarget α_s E C₀) C` in `α_s`. -/
theorem frobeniusSqError_linearShrinkageTarget {N : ℕ} (α_s : ℝ)
    (E C₀ C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusSqError (linearShrinkageTarget α_s E C₀) C =
      α_s ^ 2 * frobeniusSqError E C₀ + 2 * α_s * ⟪E - C₀, C₀ - C⟫ + frobeniusSqError C₀ C := by
  have hdiff : linearShrinkageTarget α_s E C₀ - C = α_s • (E - C₀) + (C₀ - C) := by
    ext i j; simp only [linearShrinkageTarget_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [frobeniusSqError_eq_norm_sq, frobeniusSqError_eq_norm_sq, frobeniusSqError_eq_norm_sq,
    hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Matrix.frobenius_inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]; ring

/-- Deterministic Frobenius-loss optimal shrinkage weight
$\alpha_s^* = \frac{\langle E - C_0, C - C_0 \rangle_F}{\| E - C_0 \|_F^2}$ when `E ≠ C₀`. -/
theorem frobeniusSqError_linearShrinkageTarget_min_iff {N : ℕ}
    {E C₀ : Matrix (Fin N) (Fin N) ℝ} (hEC₀ : E ≠ C₀) (C : Matrix (Fin N) (Fin N) ℝ)
    (α_s : ℝ) :
    (∀ α' : ℝ,
      frobeniusSqError (linearShrinkageTarget α_s E C₀) C ≤
        frobeniusSqError (linearShrinkageTarget α' E C₀) C) ↔
      α_s = (∑ i : Fin N, ∑ j : Fin N, (E i j - C₀ i j) * (C i j - C₀ i j)) /
        frobeniusSqError E C₀ := by
  have hpos : 0 < frobeniusSqError E C₀ :=
    (frobeniusSqError_nonneg E C₀).lt_of_ne' (frobeniusSqError_eq_zero_iff.not.mpr hEC₀)
  let num : ℝ := ∑ i : Fin N, ∑ j : Fin N, (E i j - C₀ i j) * (C i j - C₀ i j)
  have hinner : ⟪E - C₀, C₀ - C⟫ = -num := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]; dsimp [num]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (E i j - C₀ i j) * (C₀ i j - C i j) = -((E i j - C₀ i j) * (C i j - C₀ i j)); ring
  have hrw (x : ℝ) : frobeniusSqError (linearShrinkageTarget x E C₀) C =
      (frobeniusSqError E C₀ * x ^ 2 - 2 * num * x) + frobeniusSqError C₀ C := by
    rw [frobeniusSqError_linearShrinkageTarget, hinner]; ring
  simp_rw [hrw, add_le_add_iff_right]; exact quad_min_iff hpos α_s

end FrobeniusShrinkage

/-- Expected Frobenius MSE of `linearShrinkageTarget α_s (E ω) C₀` for an unbiased estimator `E` of
`C`:
$L(\alpha_s E + (1 - \alpha_s) C_0) = \alpha_s^2 L(E) + (1 - \alpha_s)^2 \| C_0 - C \|_F^2$. -/
theorem mseLoss_linearShrinkageTarget_of_unbiased {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    {E : Ω → Matrix (Fin N) (Fin N) ℝ} {C₀ C : Matrix (Fin N) (Fin N) ℝ}
    (hLp : ∀ i j, MemLp (fun ω ↦ E ω i j) 2 μ)
    (hunbiased : ∀ i j, ∫ ω, E ω i j ∂μ = C i j) (α_s : ℝ) :
    mseLoss μ (fun ω ↦ linearShrinkageTarget α_s (E ω) C₀) C =
      α_s ^ 2 * mseLoss μ E C + (1 - α_s) ^ 2 * frobeniusSqError C₀ C := by
  have hint_E (i j : Fin N) : Integrable (fun ω ↦ (E ω i j - C i j) ^ 2) μ := by
    have hsub := (hLp i j).sub (memLp_const (C i j))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hint_lin (i j : Fin N) :
      Integrable (fun ω ↦ (linearShrinkageTarget α_s (E ω) C₀ i j - C i j) ^ 2) μ := by
    have hsub := (((hLp i j).const_mul α_s).add (memLp_const ((1 - α_s) * C₀ i j))).sub
      (memLp_const (C i j))
    exact ((memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub).congr
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs, linearShrinkageTarget_apply])
  rw [mseLoss_eq_sum_integral μ hint_lin, mseLoss_eq_sum_integral μ hint_E,
    frobeniusSqError_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint1 : Integrable (fun ω ↦ E ω i j - C i j) μ :=
    ((hLp i j).integrable one_le_two).sub (integrable_const (C i j))
  have hzero : ∫ ω, (E ω i j - C i j) ∂μ = 0 := by
    rw [integral_sub ((hLp i j).integrable one_le_two) (integrable_const (C i j)),
      hunbiased i j, integral_const, probReal_univ, one_smul, sub_self]
  simp_rw [show ∀ ω, (linearShrinkageTarget α_s (E ω) C₀ i j - C i j) ^ 2 =
    (α_s ^ 2 * (E ω i j - C i j) ^ 2 +
      2 * α_s * (1 - α_s) * (C₀ i j - C i j) * (E ω i j - C i j)) +
      (1 - α_s) ^ 2 * (C₀ i j - C i j) ^ 2 from fun _ ↦ by simp [linearShrinkageTarget_apply]; ring]
  rw [integral_add
      (f := fun ω ↦ α_s ^ 2 * (E ω i j - C i j) ^ 2 +
        2 * α_s * (1 - α_s) * (C₀ i j - C i j) * (E ω i j - C i j))
      (g := fun _ ↦ (1 - α_s) ^ 2 * (C₀ i j - C i j) ^ 2)
      (((hint_E i j).const_mul _).add (hint1.const_mul _)) (integrable_const _),
    integral_add (f := fun ω ↦ α_s ^ 2 * (E ω i j - C i j) ^ 2)
      (g := fun ω ↦ 2 * α_s * (1 - α_s) * (C₀ i j - C i j) * (E ω i j - C i j))
      ((hint_E i j).const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, hzero]
  ring

/-- Unique MSE-optimal Ledoit–Wolf shrinkage weight
$\alpha_s^* = \frac{\| \mathbb{I} - C \|_F^2}{L(E) + \| \mathbb{I} - C \|_F^2}$ for an unbiased
estimator `E` with `0 < mseLoss μ E C + frobeniusSqError 1 C`. -/
theorem mseLoss_linearShrinkage_unbiased_min_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    {E : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hLp : ∀ i j, MemLp (fun ω ↦ E ω i j) 2 μ)
    (hunbiased : ∀ i j, ∫ ω, E ω i j ∂μ = C i j)
    (hpos : 0 < mseLoss μ E C + frobeniusSqError 1 C) (α_s : ℝ) :
    (∀ α' : ℝ,
      mseLoss μ (fun ω ↦ linearShrinkage α_s (E ω)) C ≤
        mseLoss μ (fun ω ↦ linearShrinkage α' (E ω)) C) ↔
      α_s = frobeniusSqError 1 C / (mseLoss μ E C + frobeniusSqError 1 C) := by
  have hrw (x : ℝ) : mseLoss μ (fun ω ↦ linearShrinkage x (E ω)) C =
      ((mseLoss μ E C + frobeniusSqError 1 C) * x ^ 2 - 2 * frobeniusSqError 1 C * x) +
        frobeniusSqError 1 C := by
    simp_rw [← linearShrinkageTarget_one x]
    rw [mseLoss_linearShrinkageTarget_of_unbiased μ hLp hunbiased x]; ring
  simp_rw [hrw, add_le_add_iff_right]; exact quad_min_iff hpos α_s

/-! ### 4. Rotationally-Invariant Estimators (RIE) and the Oracle RIE -/

/-- Rank-one self-adjoint projector $|v\rangle\langle v|$ associated with a vector
`v : EuclideanSpace ℝ (Fin N)`. -/
def rankOneProj {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l ↦ v k * v l

theorem rankOneProj_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    rankOneProj v = Matrix.of fun k l ↦ v k * v l := by rw [rankOneProj]

@[simp, grind =]
theorem rankOneProj_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (k l : Fin N) :
    rankOneProj v k l = v k * v l := by rw [rankOneProj_def]; rfl

theorem isSymm_rankOneProj {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) : (rankOneProj v).IsSymm := by
  ext k l; simp [mul_comm]

theorem isHermitian_rankOneProj {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (rankOneProj v).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_rankOneProj v)

@[simp, grind =]
theorem trace_rankOneProj {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    (rankOneProj v).trace = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Matrix.trace, sq]

/-- Product of two rank-one projectors:
`rankOneProj u * rankOneProj v = ⟪u, v⟫ • Matrix.of fun k l ↦ u k * v l`. -/
theorem rankOneProj_mul_rankOneProj {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    rankOneProj u * rankOneProj v = ⟪u, v⟫ • Matrix.of fun k l ↦ u k * v l := by
  ext k l
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul,
    of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring

theorem rankOneProj_mul_self {N : ℕ} {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    rankOneProj u * rankOneProj u = rankOneProj u := by
  rw [rankOneProj_mul_rankOneProj, real_inner_self_eq_norm_sq, hu, one_pow, one_smul]; rfl

theorem rankOneProj_mul_of_inner_eq_zero {N : ℕ} {u v : EuclideanSpace ℝ (Fin N)}
    (huv : ⟪u, v⟫ = 0) : rankOneProj u * rankOneProj v = 0 := by
  rw [rankOneProj_mul_rankOneProj, huv, zero_smul]

@[simp, grind =]
theorem trace_rankOneProj_mul {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    (rankOneProj u * rankOneProj v).trace = ⟪u, v⟫ ^ 2 := by
  rw [rankOneProj_mul_rankOneProj, Matrix.trace_smul, smul_eq_mul, sq]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Spectral decomposition of a Hermitian (symmetric) $N \times N$ real matrix $A$ into a sum of
rank-one eigenprojectors `∑ i, eigenvalues i • rankOneProj (eigenvectorBasis i)`
(Eq. (9), Eq. (12)). -/
theorem spectralDecomp_eq_sum_rankOneProj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    A = ∑ i : Fin N, hA.eigenvalues i • rankOneProj (hA.eigenvectorBasis i) := by
  ext k l
  rw [hA.apply_eq_sum_eigenvalues k l, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, rankOneProj_apply, star_trivial,
    hA.eigenvectorUnitary_apply, mul_assoc, RCLike.ofReal_real_eq_id, id_eq]

/-- Resolution of the identity into rank-one eigenprojectors of any orthonormal basis
`b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))`. -/
theorem one_eq_sum_rankOneProj_orthonormalBasis {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ i : Fin N, rankOneProj (b i) := by
  ext k l; rw [Matrix.sum_apply]; simp only [rankOneProj_apply]
  let e : Fin N → EuclideanSpace ℝ (Fin N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v l) (b.sum_repr' (e k)).symm
  have hsum_apply : ∀ s : Finset (Fin N), ∀ g : Fin N → EuclideanSpace ℝ (Fin N),
      (∑ i ∈ s, g i) l = ∑ i ∈ s, g i l := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply] at hcoord
  have hinner (i : Fin N) : ⟪b i, e k⟫ = b i k := by
    rw [real_inner_comm]
    simpa [e] using (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin N) (b i) k)
  have hcoord' : e k l = ∑ i : Fin N, b i k * b i l :=
    hcoord.trans (Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.smul_apply, smul_eq_mul, hinner])
  have he_val : e k l = (1 : Matrix (Fin N) (Fin N) ℝ) k l := by
    by_cases hkl : k = l
    · subst hkl; simp [e, EuclideanSpace.basisFun_apply]
    · simp [e, EuclideanSpace.basisFun_apply, Matrix.one_apply_ne hkl, Ne.symm hkl]
  rw [← he_val, hcoord']

theorem one_eq_sum_rankOneProj {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) :
    (1 : Matrix (Fin N) (Fin N) ℝ) = ∑ i : Fin N, rankOneProj (hE.eigenvectorBasis i) :=
  one_eq_sum_rankOneProj_orthonormalBasis hE.eigenvectorBasis

/-- Quadratic form $\langle u | A | u \rangle$ of a real symmetric matrix $A$ in `Fin N`. -/
def quadForm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪u, A.toEuclideanLin u⟫

theorem quadForm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    quadForm A u = ⟪u, A.toEuclideanLin u⟫ := by rw [quadForm]

@[simp, grind =]
theorem quadForm_eq_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    quadForm A u = ∑ k : Fin N, ∑ l : Fin N, u k * A k l * u l := by
  simp only [quadForm_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Rotationally-invariant estimator (RIE)** (Eq. (10)): a symmetric matrix
$\Xi(\xi) = \sum_{i} \xi_i |\lambda_i\rangle\langle\lambda_i|$ sharing the sample eigenbasis
`hE.eigenvectorBasis` of a Hermitian sample matrix `E` with modified eigenvalues `ξ : Fin N → ℝ`. -/
def rieEstimator {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ i : Fin N, ξ i • rankOneProj (hE.eigenvectorBasis i)

theorem rieEstimator_def {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) :
    rieEstimator hE ξ = ∑ i : Fin N, ξ i • rankOneProj (hE.eigenvectorBasis i) := by
  rw [rieEstimator]

@[simp, grind =]
theorem rieEstimator_apply {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) (k l : Fin N) :
    rieEstimator hE ξ k l =
      ∑ i : Fin N, ξ i * (hE.eigenvectorBasis i k * hE.eigenvectorBasis i l) := by
  simp [rieEstimator_def, Matrix.sum_apply, rankOneProj_apply]

theorem isSymm_rieEstimator {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) : (rieEstimator hE ξ).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, rieEstimator_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem isHermitian_rieEstimator {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) : (rieEstimator hE ξ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_rieEstimator hE ξ)

@[simp, grind =]
theorem rieEstimator_eigenvalues {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) :
    rieEstimator hE hE.eigenvalues = E := (spectralDecomp_eq_sum_rankOneProj hE).symm

@[simp, grind =]
theorem rieEstimator_one {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) :
    rieEstimator hE (fun _ ↦ 1) = 1 := by
  simp_rw [rieEstimator_def, one_smul]; exact (one_eq_sum_rankOneProj hE).symm

/-- **Ledoit–Wolf linear shrinkage lies in the RIE class** (Section II.D, line 125):
$\alpha_s E + (1 - \alpha_s) \mathbb{I} = \sum_i (\alpha_s \lambda_i + 1 - \alpha_s)
|\lambda_i\rangle\langle\lambda_i|$. -/
theorem linearShrinkage_eq_rieEstimator {N : ℕ} (α_s : ℝ) {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) :
    linearShrinkage α_s E = rieEstimator hE (fun i ↦ α_s * hE.eigenvalues i + (1 - α_s)) := by
  rw [linearShrinkage_def, rieEstimator_def]
  conv_lhs =>
    rw [spectralDecomp_eq_sum_rankOneProj hE, one_eq_sum_rankOneProj hE,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul, ← add_smul]

@[simp, grind =]
theorem trace_rieEstimator {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) : (rieEstimator hE ξ).trace = ∑ i : Fin N, ξ i := by
  rw [rieEstimator_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, trace_rankOneProj, hE.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one]

/-- Squared trace of `rieEstimator hE ξ` and `rieEstimator hE η` equals `∑ i, ξ i * η i`. -/
theorem trace_rieEstimator_mul {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ η : Fin N → ℝ) :
    (rieEstimator hE ξ * rieEstimator hE η).trace = ∑ i : Fin N, ξ i * η i := by
  rw [rieEstimator_def, rieEstimator_def, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single (a := i)
    (f := fun j ↦ ((ξ i • rankOneProj (hE.eigenvectorBasis i)) *
      (η j • rankOneProj (hE.eigenvectorBasis j))).trace)]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_rankOneProj_mul, real_inner_self_eq_norm_sq, hE.eigenvectorBasis.orthonormal.1 i,
      one_pow, one_pow, smul_eq_mul, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_rankOneProj_mul, hE.eigenvectorBasis.orthonormal.2 hji.symm]
    simp
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Trace inner product of `rieEstimator hE ξ` with any matrix `C`:
`((rieEstimator hE ξ) * C).trace = ∑ i, ξ i * quadForm C (hE.eigenvectorBasis i)`. -/
theorem trace_rieEstimator_mul_right {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (ξ : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ) :
    (rieEstimator hE ξ * C).trace = ∑ i : Fin N, ξ i * quadForm C (hE.eigenvectorBasis i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rieEstimator_apply, quadForm_eq_sum]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hreord (m : Fin N) :
      (∑ k : Fin N, ∑ i : Fin N,
          ξ i * (hE.eigenvectorBasis i k * hE.eigenvectorBasis i m) * C m k) =
        ∑ i : Fin N, ξ i * ∑ k : Fin N,
          hE.eigenvectorBasis i m * C m k * hE.eigenvectorBasis i k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hreord]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]

/-- **Oracle RIE eigenvalues** (Eq. (11)):
$\xi_i^{\mathrm{oracle}} = \langle \lambda_i | C | \lambda_i \rangle$ for $i = 1, \dots, N$. -/
def oracleEigenvalues {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  quadForm C (hE.eigenvectorBasis i)

theorem oracleEigenvalues_def {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    oracleEigenvalues hE C i = quadForm C (hE.eigenvectorBasis i) := by rw [oracleEigenvalues]

/-- **Oracle rotationally-invariant estimator** (Eq. (10), Eq. (11)):
$\Xi_{\mathrm{oracle}} = \sum_i \langle \lambda_i | C | \lambda_i \rangle
|\lambda_i\rangle\langle\lambda_i|$. -/
def oracleRIE {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rieEstimator hE (oracleEigenvalues hE C)

theorem oracleRIE_def {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    oracleRIE hE C = rieEstimator hE (oracleEigenvalues hE C) := by rw [oracleRIE]

/-- **Exact orthogonal Frobenius decomposition for RIE** (Eq. (11)): for every
symmetric matrix `C` and any RIE eigenvalue vector `ξ`,
$\| \Xi(\xi) - C \|_F^2 = \mathrm{Tr}(C^2) - \sum_i (\xi_i^{\mathrm{oracle}})^2 +
\sum_i (\xi_i - \xi_i^{\mathrm{oracle}})^2$. -/
theorem frobeniusSqError_rieEstimator {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.IsSymm) (ξ : Fin N → ℝ) :
    frobeniusSqError (rieEstimator hE ξ) C =
      (C ^ 2).trace - ∑ i : Fin N, oracleEigenvalues hE C i ^ 2 +
        ∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2 := by
  rw [frobeniusSqError_eq_trace_sq (isSymm_rieEstimator hE ξ) hC]
  have hsq : (rieEstimator hE ξ - C) ^ 2 =
      rieEstimator hE ξ * rieEstimator hE ξ - rieEstimator hE ξ * C - C * rieEstimator hE ξ +
        C * C := by rw [sq, sub_mul, mul_sub, mul_sub]; abel
  have hsym_tr : (C * rieEstimator hE ξ).trace = (rieEstimator hE ξ * C).trace :=
    Matrix.trace_mul_comm C (rieEstimator hE ξ)
  rw [hsq, ← sq C, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hsym_tr,
    trace_rieEstimator_mul, trace_rieEstimator_mul_right]
  have hsum_sq :
      (∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2) =
        ∑ i : Fin N, ξ i * ξ i - 2 * ∑ i : Fin N, ξ i * oracleEigenvalues hE C i +
          ∑ i : Fin N, oracleEigenvalues hE C i ^ 2 := by
    calc (∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2)
        = ∑ i : Fin N, (ξ i * ξ i - 2 * (ξ i * oracleEigenvalues hE C i) +
            oracleEigenvalues hE C i ^ 2) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_sq]; dsimp [oracleEigenvalues]; ring

/-- **Pythagorean / orthogonality identity for RIE Frobenius loss**:
$\mathrm{Tr}\,(\Xi(\xi) - C)^2 = \| \Xi(\xi) - \Xi_{\mathrm{oracle}} \|_F^2 +
\| \Xi_{\mathrm{oracle}} - C \|_F^2$. -/
theorem trace_sq_rieEstimator_sub {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.IsSymm) (ξ : Fin N → ℝ) :
    ((rieEstimator hE ξ - C) ^ 2).trace =
      frobeniusSqError (rieEstimator hE ξ) (oracleRIE hE C) +
        frobeniusSqError (oracleRIE hE C) C := by
  have horac : frobeniusSqError (oracleRIE hE C) C =
      (C ^ 2).trace - ∑ i : Fin N, oracleEigenvalues hE C i ^ 2 := by
    simpa [oracleRIE_def] using frobeniusSqError_rieEstimator hE hC (oracleEigenvalues hE C)
  have hdiff : frobeniusSqError (rieEstimator hE ξ) (oracleRIE hE C) =
      ∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2 := by
    rw [oracleRIE_def, frobeniusSqError_eq_trace_sq (isSymm_rieEstimator hE ξ)
      (isSymm_rieEstimator hE _)]
    have hsub_sq : (rieEstimator hE ξ - rieEstimator hE (oracleEigenvalues hE C)) ^ 2 =
        rieEstimator hE ξ * rieEstimator hE ξ -
          rieEstimator hE ξ * rieEstimator hE (oracleEigenvalues hE C) -
          rieEstimator hE (oracleEigenvalues hE C) * rieEstimator hE ξ +
          rieEstimator hE (oracleEigenvalues hE C) * rieEstimator hE (oracleEigenvalues hE C) := by
      rw [sq, sub_mul, mul_sub, mul_sub]; abel
    rw [hsub_sq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      trace_rieEstimator_mul, trace_rieEstimator_mul, trace_rieEstimator_mul,
      trace_rieEstimator_mul]
    rw [show (∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2) =
        ∑ i : Fin N, ξ i * ξ i - ∑ i : Fin N, ξ i * oracleEigenvalues hE C i -
          ∑ i : Fin N, oracleEigenvalues hE C i * ξ i +
          ∑ i : Fin N, oracleEigenvalues hE C i * oracleEigenvalues hE C i from by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
  rw [← frobeniusSqError_eq_trace_sq (isSymm_rieEstimator hE ξ) hC,
    frobeniusSqError_rieEstimator hE hC ξ, horac, hdiff, add_comm]

/-- **Unique optimality of the oracle RIE** (Eq. (11)): within the RIE class
sharing the sample eigenvectors `hE.eigenvectorBasis`, `oracleEigenvalues hE C` uniquely minimizes
the Frobenius squared error against symmetric `C`. -/
theorem frobeniusSqError_rieEstimator_min_iff {N : ℕ} {E : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsHermitian) {C : Matrix (Fin N) (Fin N) ℝ} (hC : C.IsSymm) (ξ : Fin N → ℝ) :
    (∀ ξ' : Fin N → ℝ,
      frobeniusSqError (rieEstimator hE ξ) C ≤ frobeniusSqError (rieEstimator hE ξ') C) ↔
      ξ = oracleEigenvalues hE C := by
  simp_rw [frobeniusSqError_rieEstimator hE hC]
  refine ⟨fun hmin ↦ ?_, fun h _ ↦ ?_⟩
  · have hle := hmin (oracleEigenvalues hE C)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero] at hle
    have hsum0 : ∑ i : Fin N, (ξ i - oracleEigenvalues hE C i) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _] at hsum0
    ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i)))
  · subst h; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Normalized squared **eigenvector overlap** (Eq. (13)):
$\mathcal{O}(\lambda_i, c_j) = N |\langle \lambda_i | c_j \rangle|^2$. -/
def eigenvectorOverlap {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) : ℝ := (N : ℝ) * ⟪u, v⟫ ^ 2

theorem eigenvectorOverlap_def {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    eigenvectorOverlap u v = (N : ℝ) * ⟪u, v⟫ ^ 2 := by rw [eigenvectorOverlap]

theorem eigenvectorOverlap_comm {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    eigenvectorOverlap u v = eigenvectorOverlap v u := by
  simp [eigenvectorOverlap_def, real_inner_comm]

theorem eigenvectorOverlap_nonneg {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    0 ≤ eigenvectorOverlap u v := by rw [eigenvectorOverlap_def]; positivity

/-- Doubly-stochastic row sum of eigenvector overlaps over an orthonormal basis `b`
for any unit vector `u` (`‖u‖ = 1`): $\frac{1}{N} \sum_j \mathcal{O}(u, b_j) = 1$. -/
theorem sum_eigenvectorOverlap_eq {N : ℕ}
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    ∑ j : Fin N, eigenvectorOverlap u (b j) = (N : ℝ) := by
  simp_rw [eigenvectorOverlap_def, ← Finset.mul_sum]
  rw [show (∑ j : Fin N, ⟪u, b j⟫ ^ 2) = 1 from by
    simpa [hu, real_inner_comm] using b.sum_sq_inner_right u]
  ring

/-- Exact overlap representation of oracle eigenvalues (Eq. (11), Eq. (13)): for `1 ≤ N`,
$\xi_i^{\mathrm{oracle}} = \frac{1}{N} \sum_{j=1}^N c_j \mathcal{O}(\lambda_i, c_j)$. -/
theorem oracleEigenvalues_eq_sum_overlap {N : ℕ} (hN : 1 ≤ N)
    {E C : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hC : C.IsHermitian) (i : Fin N) :
    oracleEigenvalues hE C i =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        hC.eigenvalues j * eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis j) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hquad : oracleEigenvalues hE C i =
      ∑ j : Fin N, hC.eigenvalues j * ⟪hC.eigenvectorBasis j, hE.eigenvectorBasis i⟫ ^ 2 := by
    rw [oracleEigenvalues_def, quadForm_def]
    conv_lhs =>
      rw [← hC.eigenvectorBasis.sum_repr' (hE.eigenvectorBasis i),
        hC.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eigenvectorOverlap_def, real_inner_comm (hE.eigenvectorBasis i) (hC.eigenvectorBasis j)]
  field_simp [hN_ne]

/-- **Spectral overlap function** (Eq. (14), Eq. (15)):
average eigenvector overlap over the `c`-eigenspace of `C`. -/
def spectralOverlap {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (hC : C.IsHermitian) (i : Fin N) (c : ℝ) : ℝ := by
  classical
  exact (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ hC.eigenvalues j = c),
      eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis j)) /
    ((Finset.univ.filter (fun j : Fin N ↦ hC.eigenvalues j = c)).card : ℝ)

theorem spectralOverlap_def {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (hC : C.IsHermitian) (i : Fin N) (c : ℝ) :
    spectralOverlap hE hC i c =
      let _ := Classical.decEq ℝ
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ hC.eigenvalues j = c),
          eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis j)) /
        ((Finset.univ.filter (fun j : Fin N ↦ hC.eigenvalues j = c)).card : ℝ) := by
  classical rfl

/-- At a simple eigenvalue `c = hC.eigenvalues k`, `spectralOverlap` equals the pointwise overlap
`eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis k)`. -/
theorem spectralOverlap_of_injective {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian)
    (hC : C.IsHermitian) (hinj : Function.Injective hC.eigenvalues) (i k : Fin N) :
    spectralOverlap hE hC i (hC.eigenvalues k) =
      eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis k) := by
  classical
  rw [spectralOverlap_def]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ hC.eigenvalues j = hC.eigenvalues k) = {k} := by
    ext j; simp [hinj.eq_iff]
  simp [hfilt]

/-- **Integral representation of oracle eigenvalues** (Eq. (14),
Eq. (15)): for `[NeZero N]`, integrating $c \cdot \mathcal{O}(\lambda_i, c)$
against `C.spectralMeasure hC` unconditionally recovers `oracleEigenvalues hE C i`. -/
theorem oracleEigenvalues_eq_integral_spectralMeasure {N : ℕ} [NeZero N]
    {E C : Matrix (Fin N) (Fin N) ℝ} (hE : E.IsHermitian) (hC : C.IsHermitian) (i : Fin N) :
    oracleEigenvalues hE C i =
      ∫ c : ℝ, c * spectralOverlap hE hC i c ∂(C.spectralMeasure hC : Measure ℝ) := by
  classical
  rw [oracleEigenvalues_eq_sum_overlap (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) hE hC i,
    Matrix.spectralMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, smul_eq_mul]; congr 1
  let f : Fin N → ℝ := hC.eigenvalues
  let w : Fin N → ℝ := fun j ↦ eigenvectorOverlap (hE.eigenvectorBasis i) (hC.eigenvectorBasis j)
  let s₀ : Finset ℝ := Finset.univ.image f
  have hfiber_sum :
      (∑ k : Fin N, f k * ((∑ j ∈ Finset.univ.filter (fun j ↦ f j = f k), w j) /
        ((Finset.univ.filter (fun j ↦ f j = f k)).card : ℝ))) =
      ∑ j : Fin N, f j * w j := by
    rw [(Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ k))
        (fun k ↦ f k * ((∑ j ∈ Finset.univ.filter (fun j ↦ f j = f k), w j) /
          ((Finset.univ.filter (fun j ↦ f j = f k)).card : ℝ)))).symm,
      (Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ j))
        (fun j ↦ f j * w j)).symm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hc
    have hcard_ne : ((Finset.univ.filter (fun j ↦ f j = c)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨k₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ k₀, hk₀⟩⟩).ne'
    have hconst :
        ∑ k ∈ Finset.univ.filter (fun k ↦ f k = c),
          f k * ((∑ j ∈ Finset.univ.filter (fun j ↦ f j = f k), w j) /
            ((Finset.univ.filter (fun j ↦ f j = f k)).card : ℝ)) =
        ∑ _k ∈ Finset.univ.filter (fun k ↦ f k = c),
          c * ((∑ j ∈ Finset.univ.filter (fun j ↦ f j = c), w j) /
            ((Finset.univ.filter (fun j ↦ f j = c)).card : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    have hrhs_c : ∑ j ∈ Finset.univ.filter (fun j ↦ f j = c), f j * w j =
        c * ∑ j ∈ Finset.univ.filter (fun j ↦ f j = c), w j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hrhs_c]; field_simp [hcard_ne]
  simpa [f, w, spectralOverlap_def] using hfiber_sum.symm

end Papers.arxiv_2107_01352
