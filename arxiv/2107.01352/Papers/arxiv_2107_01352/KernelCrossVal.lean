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

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Statistics.IsotonicRegression.Basic
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Cdf.Density

/-!
# Epanechnikov Kernel Hilbert Transform, Moving-Window Cross-Validation, and Isotonic Cleaning

This module formalizes under standard Lean axioms the numerical spectral estimation, oracle
cross-validation, isotonic regression cleaning, and Frobenius-ratio evaluation procedures for
large-dimensional covariance matrix cleaning:

* **Unit-variance Epanechnikov kernel and its exact Cauchy principal-value Hilbert transform**:
  `epanechnikovKernel` and `epanechnikovHilbert`, proving nonnegativity, even/odd symmetries,
  support cutoff at `±√5`, global continuity, `(3/10)`-Lipschitz regularity, exact zeroth, first,
  and unit second moments (`IsDensityKernel` and `IsSecondOrderKernel`), and exact pointwise
  convergence of the Cauchy principal-value integral (`hilbertTransformPV_epanechnikovKernel`)
  across all `x : ℝ`, including the parabolic endpoints `x = ±√5`.
* **Adaptive sample eigenvalue KDE, bandwidth scaling, and Hilbert transform equivariance**:
  `ledoitWolfBandwidth`, `kernelSpectralDensity`, and `kernelHilbertTransform`, establishing
  mass-one density preservation, connection to `ProbabilityTheory.parzenRosenblattKDE` under
  constant scale, and exact principal-value Hilbert transform linearity for adaptive local scales.
* **Inverse QuEST mean-squared error objective**:
  `questQuantileGrid` and `inverseQuestObjective`, with nonnegativity, exact zero characterization,
  and existence of global minimizers over nonempty compact spectral parameter sets.
* **Moving-window cross-validation (MWCV) and isotonic regression cleaning**:
  `mwcvFoldCount`, `mwcvTrainSlice`, `mwcvTestSlice`, `mwcvTrainCov`, `mwcvTestCov`,
  `sortedEigenvalues`, `sortedEigenvectorBasis`, `mwcvOracleEigenvalues`, and
  `isotonicCleanedEigenvalues`, proving temporal window index bounds, ascending eigenvalue ordering,
  nonnegativity, trace preservation across folds, conditional out-of-sample quadratic unbiasedness,
  and unique order-preserving least-squares projection on `ProbabilityTheory.isotoneCone`.
* **Frobenius ratio**:
  `frobeniusRatio`, establishing nonnegativity on symmetric estimators and strict denominator
  positivity whenever `E ≠ C`.

## Main declarations

* `Papers.arxiv_2107_01352.epanechnikovKernel`,
  `Papers.arxiv_2107_01352.isDensityKernel_epanechnikovKernel`,
  `Papers.arxiv_2107_01352.isSecondOrderKernel_epanechnikovKernel`
* `Papers.arxiv_2107_01352.epanechnikovHilbert`,
  `Papers.arxiv_2107_01352.continuous_epanechnikovHilbert`,
  `Papers.arxiv_2107_01352.tendsto_epanechnikovKernel_cauchyPV`,
  `Papers.arxiv_2107_01352.hilbertTransformPV_epanechnikovKernel`
* `Papers.arxiv_2107_01352.ledoitWolfBandwidth`,
  `Papers.arxiv_2107_01352.kernelSpectralDensity`,
  `Papers.arxiv_2107_01352.kernelHilbertTransform`,
  `Papers.arxiv_2107_01352.isDensityKernel_kernelSpectralDensity`,
  `Papers.arxiv_2107_01352.hilbertTransformPV_kernelSpectralDensity_epanechnikov`
* `Papers.arxiv_2107_01352.questQuantileGrid`, `Papers.arxiv_2107_01352.measureQuestGrid`,
  `Papers.arxiv_2107_01352.cdf_eq_intervalIntegral_of_withDensity`,
  `Papers.arxiv_2107_01352.inverseQuestObjective`,
  `Papers.arxiv_2107_01352.exists_isMinOn_inverseQuestObjective`
* `Papers.arxiv_2107_01352.mwcvFoldCount`,
  `Papers.arxiv_2107_01352.mwcvTrainCov`, `Papers.arxiv_2107_01352.mwcvTestCov`,
  `Papers.arxiv_2107_01352.sortedEigenvalues`, `Papers.arxiv_2107_01352.sortedEigenvectorBasis`,
  `Papers.arxiv_2107_01352.mwcvOracleEigenvalues`,
  `Papers.arxiv_2107_01352.integral_inner_sampleCovariance_eq`
* `Papers.arxiv_2107_01352.isotonicCleanedEigenvalues`,
  `Papers.arxiv_2107_01352.frobeniusRatio`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`, lines 424–510):
* Section IV.D (Eq. (56)): `cdf_eq_intervalIntegral_of_withDensity`,
  `questQuantileGrid`, `measureQuestGrid`, `cdf_measureQuestGrid`, `inverseQuestObjective`,
  `inverseQuestObjective_nonneg`, `inverseQuestObjective_eq_zero_iff`,
  `exists_isMinOn_inverseQuestObjective`.
* Section IV.D (Eq. (57), Eq. (58), Eq. (59), Eq. (60), Eq. (61)):
  `epanechnikovKernel`, `epanechnikovHilbert`, `hilbertTransformPV_epanechnikovKernel`,
  `ledoitWolfBandwidth`, `kernelSpectralDensity`, `kernelHilbertTransform`,
  `hilbertTransformPV_kernelSpectralDensity_epanechnikov`.
* Section V.A (Eq. (62)): `mwcvFoldCount`, `mwcvTrainSlice`, `mwcvTestSlice`,
  `mwcvTrainCov`, `mwcvTestCov`, `sortedEigenvalues`, `sortedEigenvectorBasis`,
  `mwcvOracleEigenvalues`, `mwcvOracleEigenvalues_nonneg`,
  `sum_mwcvOracleEigenvalues`, `integral_inner_sampleCovariance_eq`.
* Section V.B: `isotonicCleanedEigenvalues`, `isotonicCleanedEigenvalues_mem_isotoneCone`,
  `eq_isotonicCleanedEigenvalues_iff_isMinOn`, `sum_isotonicCleanedEigenvalues`,
  `isotonicCleanedEigenvalues_nonneg`.
* Section VI (Eq. (63)): `frobeniusRatio`, `frobeniusRatio_nonneg`,
  `trace_sub_sq_pos_iff_ne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped Real InnerProductSpace

namespace Papers.arxiv_2107_01352

/-! ### Unit-variance Epanechnikov kernel and exact moments -/

/-- The unit-variance Epanechnikov smoothing kernel
$\mathfrak{r}(x) = \frac{3}{4\sqrt{5}} \max(1 - x^2 / 5, 0)$ on $\mathbb{R}$. -/
def epanechnikovKernel (x : ℝ) : ℝ := (3 / (4 * Real.sqrt 5)) * max (1 - x ^ 2 / 5) 0
/-- Definitional formula for `epanechnikovKernel`. -/
theorem epanechnikovKernel_def (x : ℝ) :
    epanechnikovKernel x = (3 / (4 * Real.sqrt 5)) * max (1 - x ^ 2 / 5) 0 := by
  rw [epanechnikovKernel]

private lemma sqrt_five_pos : (0 : ℝ) < Real.sqrt 5 := by positivity
private lemma sq_sqrt_five : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pow_three_sqrt_five : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
  calc (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
    _ = 5 * Real.sqrt 5 := by rw [sq_sqrt_five]

private lemma one_sub_sq_div_five_nonneg_iff {x : ℝ} :
    0 ≤ 1 - x ^ 2 / 5 ↔ |x| ≤ Real.sqrt 5 := by
  have h1 : 0 ≤ 1 - x ^ 2 / 5 ↔ x ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
    rw [sq_sqrt_five]; constructor <;> intro h <;> linarith
  rw [h1, sq_le_sq, abs_of_pos sqrt_five_pos]

private lemma one_sub_sq_div_five_pos_iff {x : ℝ} :
    0 < 1 - x ^ 2 / 5 ↔ |x| < Real.sqrt 5 := by
  have h1 : 0 < 1 - x ^ 2 / 5 ↔ x ^ 2 < (Real.sqrt 5) ^ 2 := by
    rw [sq_sqrt_five]; constructor <;> intro h <;> linarith
  rw [h1, sq_lt_sq, abs_of_pos sqrt_five_pos]

/-- Value of `epanechnikovKernel` at the origin. -/
@[simp, grind =] theorem epanechnikovKernel_zero :
    epanechnikovKernel 0 = 3 / (4 * Real.sqrt 5) := by simp [epanechnikovKernel_def]

/-- `epanechnikovKernel` vanishes at `√5`. -/
@[simp, grind =] theorem epanechnikovKernel_sqrt_five :
    epanechnikovKernel (Real.sqrt 5) = 0 := by rw [epanechnikovKernel_def, sq_sqrt_five]; norm_num

/-- Reflection symmetry `epanechnikovKernel (-x) = epanechnikovKernel x`. -/
@[simp, grind =] theorem epanechnikovKernel_neg (x : ℝ) :
    epanechnikovKernel (-x) = epanechnikovKernel x := by simp [epanechnikovKernel_def]

/-- `epanechnikovKernel` vanishes at `-√5`. -/
theorem epanechnikovKernel_neg_sqrt_five : epanechnikovKernel (-Real.sqrt 5) = 0 := by
  rw [epanechnikovKernel_neg, epanechnikovKernel_sqrt_five]

/-- `epanechnikovKernel` is an even function on `ℝ`. -/
theorem epanechnikovKernel_even : Function.Even epanechnikovKernel := epanechnikovKernel_neg

/-- `epanechnikovKernel` is pointwise nonnegative on `ℝ`. -/
theorem epanechnikovKernel_nonneg (x : ℝ) : 0 ≤ epanechnikovKernel x := by
  rw [epanechnikovKernel_def]; positivity

/-- Parabolic formula for `epanechnikovKernel` on its support interval `[-√5, √5]`. -/
theorem epanechnikovKernel_of_abs_le {x : ℝ} (hx : |x| ≤ Real.sqrt 5) :
    epanechnikovKernel x = (3 / (4 * Real.sqrt 5)) * (1 - x ^ 2 / 5) := by
  rw [epanechnikovKernel_def, max_eq_left (one_sub_sq_div_five_nonneg_iff.mpr hx)]

/-- `epanechnikovKernel x = 0` whenever `√5 ≤ |x|`. -/
theorem epanechnikovKernel_eq_zero_of_le_abs {x : ℝ} (hx : Real.sqrt 5 ≤ |x|) :
    epanechnikovKernel x = 0 := by
  rw [epanechnikovKernel_def, max_eq_right, mul_zero]
  have hsq : (Real.sqrt 5) ^ 2 ≤ x ^ 2 := by rwa [sq_le_sq, abs_of_pos sqrt_five_pos]
  rw [sq_sqrt_five] at hsq; linarith

/-- Strict positivity characterization of `epanechnikovKernel`. -/
@[simp, grind =] theorem epanechnikovKernel_pos_iff {x : ℝ} :
    0 < epanechnikovKernel x ↔ |x| < Real.sqrt 5 := by
  rw [epanechnikovKernel_def, mul_pos_iff_of_pos_left (by positivity)]
  refine ⟨fun h ↦ ?_, fun hx ↦ lt_max_of_lt_left (one_sub_sq_div_five_pos_iff.mpr hx)⟩
  rcases le_or_gt (1 - x ^ 2 / 5) 0 with hle | hgt
  · rw [max_eq_right hle] at h; exact absurd h (lt_irrefl 0)
  · exact one_sub_sq_div_five_pos_iff.mp hgt

/-- Vanishing characterization of `epanechnikovKernel`. -/
@[simp, grind =] theorem epanechnikovKernel_eq_zero_iff {x : ℝ} :
    epanechnikovKernel x = 0 ↔ Real.sqrt 5 ≤ |x| :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ (epanechnikovKernel_pos_iff.mpr hlt).ne' h,
    epanechnikovKernel_eq_zero_of_le_abs⟩

/-- Global upper bound `epanechnikovKernel x ≤ 3 / (4 * √5)`. -/
theorem epanechnikovKernel_le_at_zero (x : ℝ) :
    epanechnikovKernel x ≤ 3 / (4 * Real.sqrt 5) := by
  rw [epanechnikovKernel_def]
  calc (3 / (4 * Real.sqrt 5)) * max (1 - x ^ 2 / 5) 0
      ≤ (3 / (4 * Real.sqrt 5)) * 1 := by
        gcongr; exact max_le (by nlinarith [sq_nonneg x]) (by norm_num)
    _ = 3 / (4 * Real.sqrt 5) := mul_one _

/-- Global continuity of `epanechnikovKernel` on `ℝ`. -/
@[fun_prop] theorem continuous_epanechnikovKernel : Continuous epanechnikovKernel := by
  unfold epanechnikovKernel; fun_prop

/-- `epanechnikovKernel` has compact support (contained in `[-√5, √5]`). -/
theorem hasCompactSupport_epanechnikovKernel : HasCompactSupport epanechnikovKernel := by
  refine HasCompactSupport.intro (K := Icc (-Real.sqrt 5) (Real.sqrt 5)) isCompact_Icc fun x hx ↦ ?_
  apply epanechnikovKernel_eq_zero_of_le_abs
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hlt | hgt <;> [rw [abs_of_neg (by linarith [sqrt_five_pos])];
    rw [abs_of_pos (by linarith [sqrt_five_pos])]] <;> linarith

/-- Global `(3 / 10)`-Lipschitz regularity of `epanechnikovKernel` on `ℝ`. -/
theorem lipschitzWith_epanechnikovKernel :
    LipschitzWith (3 / 10 : NNReal) epanechnikovKernel := by
  let clamp : ℝ → ℝ := fun x ↦ max (-Real.sqrt 5) (min x (Real.sqrt 5))
  have hclamp_abs : ∀ x : ℝ, |clamp x| ≤ Real.sqrt 5 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [sqrt_five_pos]) (min_le_right _ _)⟩
  have hclamp_eq : ∀ x : ℝ, max (1 - x ^ 2 / 5) 0 = 1 - (clamp x) ^ 2 / 5 := fun x ↦ by
    rcases le_or_gt x (-Real.sqrt 5) with hle1 | hgt1
    · have hc : clamp x = -Real.sqrt 5 := by
        simp only [clamp, min_eq_left (by linarith [sqrt_five_pos] : x ≤ Real.sqrt 5),
          max_eq_left hle1]
      have hsq : (Real.sqrt 5) ^ 2 ≤ x ^ 2 := by
        rw [sq_le_sq, abs_of_pos sqrt_five_pos, abs_of_nonpos (by linarith [sqrt_five_pos])]
        linarith
      rw [max_eq_right (by linarith [sq_sqrt_five]), hc, neg_sq, sq_sqrt_five]; norm_num
    · rcases le_or_gt x (Real.sqrt 5) with hle2 | hgt2
      · have hc : clamp x = x := by simp only [clamp, min_eq_left hle2, max_eq_right hgt1.le]
        rw [hc, max_eq_left (one_sub_sq_div_five_nonneg_iff.mpr (abs_le.mpr ⟨hgt1.le, hle2⟩))]
      · have hc : clamp x = Real.sqrt 5 := by
          simp only [clamp, min_eq_right hgt2.le]
          exact max_eq_right (by linarith [sqrt_five_pos])
        have hsq : (Real.sqrt 5) ^ 2 ≤ x ^ 2 := by
          rw [sq_le_sq, abs_of_pos sqrt_five_pos, abs_of_pos (by linarith [sqrt_five_pos])]
          exact hgt2.le
        rw [max_eq_right (by linarith [sq_sqrt_five]), hc, sq_sqrt_five]; norm_num
  have hclamp_lip : LipschitzWith 1 clamp :=
    (LipschitzWith.id.min_const (Real.sqrt 5)).const_max (-Real.sqrt 5)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [show ((3 / 10 : NNReal) : ℝ) = 3 / 10 by norm_num, Real.dist_eq, Real.dist_eq,
    epanechnikovKernel_def, epanechnikovKernel_def, hclamp_eq x, hclamp_eq y]
  have hdiff : (3 / (4 * Real.sqrt 5)) * (1 - clamp x ^ 2 / 5) -
      (3 / (4 * Real.sqrt 5)) * (1 - clamp y ^ 2 / 5) =
      -(3 / (20 * Real.sqrt 5)) * (clamp x + clamp y) * (clamp x - clamp y) := by ring
  have hsum : |clamp x + clamp y| ≤ 2 * Real.sqrt 5 :=
    (abs_add_le _ _).trans (by linarith [hclamp_abs x, hclamp_abs y])
  have hclip : |clamp x - clamp y| ≤ |x - y| := by
    simpa [Real.dist_eq] using hclamp_lip.dist_le_mul x y
  rw [hdiff, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 3 / (20 * Real.sqrt 5))]
  calc (3 / (20 * Real.sqrt 5)) * |clamp x + clamp y| * |clamp x - clamp y|
      ≤ (3 / (20 * Real.sqrt 5)) * (2 * Real.sqrt 5) * |x - y| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity))
          hclip (abs_nonneg _) (by positivity)
    _ = (3 / 10) * |x - y| := by
        have h5 : Real.sqrt 5 ≠ 0 := sqrt_five_pos.ne'
        field_simp; ring

private lemma integral_mul_epanechnikovKernel_eq (g : ℝ → ℝ) :
    ∫ x, g x * epanechnikovKernel x =
      ∫ x in (-Real.sqrt 5)..(Real.sqrt 5),
        g x * ((3 / (4 * Real.sqrt 5)) * (1 - x ^ 2 / 5)) := by
  have hind : (fun x ↦ g x * epanechnikovKernel x) =
      (Icc (-Real.sqrt 5) (Real.sqrt 5)).indicator
        (fun x ↦ g x * ((3 / (4 * Real.sqrt 5)) * (1 - x ^ 2 / 5))) := by
    ext x; by_cases hx : x ∈ Icc (-Real.sqrt 5) (Real.sqrt 5)
    · rw [indicator_of_mem hx, epanechnikovKernel_of_abs_le (abs_le.mpr hx)]
    · rw [indicator_of_notMem hx, epanechnikovKernel_eq_zero_of_le_abs, mul_zero]
      rw [mem_Icc, not_and_or] at hx
      rcases hx with hlt | hgt <;> [rw [abs_of_neg (by linarith [sqrt_five_pos])];
        rw [abs_of_pos (by linarith [sqrt_five_pos])]] <;> linarith
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [sqrt_five_pos])]

/-- `epanechnikovKernel` is Lebesgue integrable on `ℝ`. -/
theorem integrable_epanechnikovKernel : Integrable epanechnikovKernel volume :=
  continuous_epanechnikovKernel.integrable_of_hasCompactSupport
    hasCompactSupport_epanechnikovKernel

/-- `x ↦ x * epanechnikovKernel x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_id_mul_epanechnikovKernel :
    Integrable (fun x ↦ x * epanechnikovKernel x) volume :=
  (continuous_id.mul continuous_epanechnikovKernel).integrable_of_hasCompactSupport
    hasCompactSupport_epanechnikovKernel.mul_left

/-- `x ↦ x ^ 2 * epanechnikovKernel x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sq_mul_epanechnikovKernel :
    Integrable (fun x ↦ x ^ 2 * epanechnikovKernel x) volume :=
  ((continuous_pow 2).mul continuous_epanechnikovKernel).integrable_of_hasCompactSupport
    hasCompactSupport_epanechnikovKernel.mul_left

/-- Total mass normalization `∫ x, epanechnikovKernel x = 1`. -/
@[simp, grind =] theorem integral_epanechnikovKernel : ∫ x, epanechnikovKernel x = 1 := by
  rw [show (∫ x, epanechnikovKernel x) = ∫ x, 1 * epanechnikovKernel x by simp,
    integral_mul_epanechnikovKernel_eq]
  simp only [one_mul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,
    show (fun x : ℝ ↦ x ^ 2 / 5) = fun x ↦ (1 / 5 : ℝ) * x ^ 2 from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_pow]
  have hnpow : (-Real.sqrt 5) ^ (2 + 1) = -(5 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 3 = -((Real.sqrt 5) ^ 3) := by ring
      _ = -(5 * Real.sqrt 5) := by rw [pow_three_sqrt_five]
  rw [pow_three_sqrt_five, hnpow]
  have h5 : Real.sqrt 5 ≠ 0 := sqrt_five_pos.ne'
  simp only [smul_eq_mul]; field_simp; ring

/-- Centered first moment `∫ x, x * epanechnikovKernel x = 0`. -/
@[simp, grind =] theorem integral_id_mul_epanechnikovKernel :
    ∫ x, x * epanechnikovKernel x = 0 :=
  (isSecondOrderKernel_of_even epanechnikovKernel_neg integrable_epanechnikovKernel
    integral_epanechnikovKernel integrable_id_mul_epanechnikovKernel
    integrable_sq_mul_epanechnikovKernel).integral_id_mul_eq_zero

/-- Unit second moment (unit width) `∫ x, x ^ 2 * epanechnikovKernel x = 1`. -/
@[simp, grind =] theorem integral_sq_mul_epanechnikovKernel :
    ∫ x, x ^ 2 * epanechnikovKernel x = 1 := by
  rw [integral_mul_epanechnikovKernel_eq (fun x ↦ x ^ 2)]
  have hrew : (fun x : ℝ ↦ x ^ 2 * ((3 / (4 * Real.sqrt 5)) * (1 - x ^ 2 / 5))) =
      fun x ↦ (3 / (4 * Real.sqrt 5)) * (x ^ 2 - (1 / 5 : ℝ) * x ^ 4) := funext fun _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have hnpow3 : (-Real.sqrt 5) ^ (2 + 1) = -(5 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 3 = -((Real.sqrt 5) ^ 3) := by ring
      _ = -(5 * Real.sqrt 5) := by rw [pow_three_sqrt_five]
  have hpow5 : (Real.sqrt 5) ^ (4 + 1) = 25 * Real.sqrt 5 := by
    calc (Real.sqrt 5) ^ 5 = ((Real.sqrt 5) ^ 2) ^ 2 * Real.sqrt 5 := by ring
      _ = 25 * Real.sqrt 5 := by rw [sq_sqrt_five]; ring
  have hnpow5 : (-Real.sqrt 5) ^ (4 + 1) = -(25 * Real.sqrt 5) := by
    calc (-Real.sqrt 5) ^ 5 = -((Real.sqrt 5) ^ 5) := by ring
      _ = -(25 * Real.sqrt 5) := by rw [hpow5]
  rw [pow_three_sqrt_five, hnpow3, hpow5, hnpow5]
  have h5 : Real.sqrt 5 ≠ 0 := sqrt_five_pos.ne'
  field_simp; ring

/-- `epanechnikovKernel` is a probability density kernel (`ProbabilityTheory.IsDensityKernel`). -/
theorem isDensityKernel_epanechnikovKernel : IsDensityKernel epanechnikovKernel :=
  ⟨integrable_epanechnikovKernel, epanechnikovKernel_nonneg, integral_epanechnikovKernel⟩

/-- `epanechnikovKernel` is a second-order smoothing kernel
(`ProbabilityTheory.IsSecondOrderKernel`). -/
theorem isSecondOrderKernel_epanechnikovKernel : IsSecondOrderKernel epanechnikovKernel :=
  ⟨integrable_epanechnikovKernel, integral_epanechnikovKernel,
    integrable_id_mul_epanechnikovKernel, integral_id_mul_epanechnikovKernel,
    integrable_sq_mul_epanechnikovKernel⟩

/-! ### Closed-form Hilbert transform of the Epanechnikov kernel and principal-value theorem -/

/-- Closed-form Hilbert transform of the unit-variance Epanechnikov kernel:
$\mathfrak{h}(x) = \frac{3 x}{10 \pi}
  - \frac{3}{4 \sqrt{5} \pi} \left(1 - \frac{x^2}{5}\right)
    \log\left|\frac{x - \sqrt{5}}{x + \sqrt{5}}\right|$,
where at $x = \pm\sqrt{5}$ the prefactor $1 - x^2 / 5 = 0$ (and `Real.log 0 = 0`) makes the
logarithmic term vanish identically. -/
def epanechnikovHilbert (x : ℝ) : ℝ :=
  3 * x / (10 * Real.pi) -
    (3 / (4 * Real.sqrt 5 * Real.pi)) * (1 - x ^ 2 / 5) *
      Real.log |(x - Real.sqrt 5) / (x + Real.sqrt 5)|
/-- Definitional formula for `epanechnikovHilbert`. -/
theorem epanechnikovHilbert_def (x : ℝ) :
    epanechnikovHilbert x =
      3 * x / (10 * Real.pi) -
        (3 / (4 * Real.sqrt 5 * Real.pi)) * (1 - x ^ 2 / 5) *
          Real.log |(x - Real.sqrt 5) / (x + Real.sqrt 5)| := by rw [epanechnikovHilbert]

/-- `epanechnikovHilbert` vanishes at the origin. -/
@[simp, grind =] theorem epanechnikovHilbert_zero : epanechnikovHilbert 0 = 0 := by
  rw [epanechnikovHilbert_def]
  have hdiv : (0 - Real.sqrt 5) / (0 + Real.sqrt 5) = -1 := by
    have h5 : Real.sqrt 5 ≠ 0 := sqrt_five_pos.ne'
    field_simp; ring
  rw [hdiv, abs_neg, abs_one, Real.log_one]; ring

/-- Odd reflection symmetry `epanechnikovHilbert (-x) = -epanechnikovHilbert x`. -/
@[simp, grind =] theorem epanechnikovHilbert_neg (x : ℝ) :
    epanechnikovHilbert (-x) = -epanechnikovHilbert x := by
  rw [epanechnikovHilbert_def, epanechnikovHilbert_def]
  have hlog : Real.log |(-x - Real.sqrt 5) / (-x + Real.sqrt 5)| =
      -Real.log |(x - Real.sqrt 5) / (x + Real.sqrt 5)| := by
    rw [Real.log_abs, Real.log_abs]
    have h1 : (-x - Real.sqrt 5) / (-x + Real.sqrt 5) =
        (x + Real.sqrt 5) / (x - Real.sqrt 5) := by
      calc (-x - Real.sqrt 5) / (-x + Real.sqrt 5)
          = (-(x + Real.sqrt 5)) / (-(x - Real.sqrt 5)) := by ring_nf
        _ = (x + Real.sqrt 5) / (x - Real.sqrt 5) := neg_div_neg_eq _ _
    rw [h1, ← inv_div, Real.log_inv]
  rw [neg_sq, hlog]; ring

/-- `epanechnikovHilbert` is an odd function on `ℝ`. -/
theorem epanechnikovHilbert_odd : Function.Odd epanechnikovHilbert := epanechnikovHilbert_neg

/-- Endpoint value `epanechnikovHilbert (√5) = 3 √5 / (10 π)`. -/
@[simp, grind =] theorem epanechnikovHilbert_sqrt_five :
    epanechnikovHilbert (Real.sqrt 5) = 3 * Real.sqrt 5 / (10 * Real.pi) := by
  rw [epanechnikovHilbert_def, sq_sqrt_five]; ring

/-- Endpoint value `epanechnikovHilbert (-√5) = -(3 √5 / (10 π))`. -/
theorem epanechnikovHilbert_neg_sqrt_five :
    epanechnikovHilbert (-Real.sqrt 5) = -(3 * Real.sqrt 5 / (10 * Real.pi)) := by
  rw [epanechnikovHilbert_neg, epanechnikovHilbert_sqrt_five]

private lemma mul_log_ratio_eq (x : ℝ) :
    (1 - x ^ 2 / 5) * Real.log |(x - Real.sqrt 5) / (x + Real.sqrt 5)| =
      -(x + Real.sqrt 5) / 5 * ((x - Real.sqrt 5) * Real.log |x - Real.sqrt 5|) +
        (x - Real.sqrt 5) / 5 * ((x + Real.sqrt 5) * Real.log |x + Real.sqrt 5|) := by
  by_cases h1 : x = Real.sqrt 5
  · subst h1; simp
  · by_cases h2 : x = -Real.sqrt 5
    · subst h2; simp
    · have hsub : x - Real.sqrt 5 ≠ 0 := sub_ne_zero.mpr h1
      have hadd : x + Real.sqrt 5 ≠ 0 := fun h ↦ h2 (by linarith)
      rw [Real.log_abs, Real.log_abs, Real.log_abs, Real.log_div hsub hadd]
      have hfact : 1 - x ^ 2 / 5 = -(x + Real.sqrt 5) * (x - Real.sqrt 5) / 5 := by
        rw [show (1 : ℝ) = (Real.sqrt 5) ^ 2 / 5 by rw [sq_sqrt_five]; ring]; ring
      rw [hfact]; ring

/-- Global continuity of `epanechnikovHilbert` on all of `ℝ`, including across the logarithmic
branch endpoints `x = ±√5`. -/
@[fun_prop] theorem continuous_epanechnikovHilbert : Continuous epanechnikovHilbert := by
  have hmul_abs : Continuous fun t : ℝ ↦ t * Real.log |t| := by
    simpa [Real.log_abs] using Real.continuous_mul_log
  have hrew : epanechnikovHilbert = fun x : ℝ ↦
      3 * x / (10 * Real.pi) - (3 / (4 * Real.sqrt 5 * Real.pi)) *
        (-(x + Real.sqrt 5) / 5 * ((x - Real.sqrt 5) * Real.log |x - Real.sqrt 5|) +
          (x - Real.sqrt 5) / 5 * ((x + Real.sqrt 5) * Real.log |x + Real.sqrt 5|)) := by
    ext x; rw [epanechnikovHilbert_def, mul_assoc, mul_log_ratio_eq]
  rw [hrew]
  refine (by fun_prop : Continuous fun x : ℝ ↦ 3 * x / (10 * Real.pi)).sub ?_
  exact continuous_const.mul <|
    ((by fun_prop : Continuous fun x : ℝ ↦ -(x + Real.sqrt 5) / 5).mul
        (hmul_abs.comp (continuous_id.sub continuous_const))).add
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - Real.sqrt 5) / 5).mul
        (hmul_abs.comp (continuous_id.add continuous_const)))

private lemma intervalIntegral_epanechnikov_div_sub {x a b : ℝ}
    (hmem : ∀ t ∈ uIcc a b, t ≠ x) :
    (∫ t in a..b, (3 / (4 * Real.sqrt 5)) * (1 - t ^ 2 / 5) / (x - t)) =
      (3 / (4 * Real.sqrt 5)) *
        ((1 - x ^ 2 / 5) * (Real.log |x - a| - Real.log |x - b|) +
          (x * (b - a) + (b ^ 2 - a ^ 2) / 2) / 5) := by
  have hne : ∀ t ∈ uIcc a b, x - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (hmem t ht).symm
  have hrew : ∀ t ∈ uIcc a b,
      (3 / (4 * Real.sqrt 5)) * (1 - t ^ 2 / 5) / (x - t) =
        (3 / (4 * Real.sqrt 5)) * ((1 - x ^ 2 / 5) * (x - t)⁻¹ + (x + t) / 5) := by
    intro t ht; have hxt : x - t ≠ 0 := hne t ht; field_simp; ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]; congr 1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - x ^ 2 / 5) * (x - t)⁻¹) volume a b :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ hne)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (x + t) / 5) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hlog : (∫ t in a..b, (x - t)⁻¹) = Real.log |x - a| - Real.log |x - b| := by
    have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ -Real.log (x - s)) ((x - t)⁻¹) t := by
      intro t ht
      have hsub := HasDerivAt.sub (hasDerivAt_const t x) (hasDerivAt_id t)
      convert (HasDerivAt.comp t (Real.hasDerivAt_log (hne t ht)) hsub).neg using 1
      · rfl
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuousOn_const.sub continuousOn_id).inv₀ hne).intervalIntegrable),
      Real.log_abs, Real.log_abs]; ring
  have hlin : (∫ t in a..b, (x + t) / 5) = (x * (b - a) + (b ^ 2 - a ^ 2) / 2) / 5 := by
    rw [show (fun t : ℝ ↦ (x + t) / 5) = fun t ↦ (x / 5) + (1 / 5 : ℝ) * t ^ 1 from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_const a b)
        (Continuous.intervalIntegrable (by fun_prop) a b),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]; ring
  rw [hlog, hlin]

private lemma setIntegral_epanechnikov_trunc_eq (x δ : ℝ) :
    (∫ t in {t : ℝ | δ ≤ |x - t|}, epanechnikovKernel t / (x - t)) =
      ∫ t in Icc (-Real.sqrt 5) (Real.sqrt 5) ∩ {t : ℝ | δ ≤ |x - t|},
        (3 / (4 * Real.sqrt 5)) * (1 - t ^ 2 / 5) / (x - t) := by
  let S : Set ℝ := {t : ℝ | δ ≤ |x - t|}
  let K : Set ℝ := Icc (-Real.sqrt 5) (Real.sqrt 5)
  have hmS : MeasurableSet S :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  change (∫ t in S, _) = ∫ t in K ∩ S, _
  rw [← integral_indicator hmS, ← integral_indicator (measurableSet_Icc.inter hmS)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht1 : t ∈ S
  · by_cases ht2 : t ∈ K
    · rw [indicator_of_mem ht1, indicator_of_mem (⟨ht2, ht1⟩ : t ∈ K ∩ S),
        epanechnikovKernel_of_abs_le (abs_le.mpr ht2)]
    · rw [indicator_of_mem ht1, indicator_of_notMem (fun (h : t ∈ K ∩ S) ↦ ht2 h.1),
        epanechnikovKernel_eq_zero_of_le_abs, zero_div]
      rw [mem_Icc, not_and_or] at ht2
      rcases ht2 with hlt | hgt <;> [rw [abs_of_neg (by linarith [sqrt_five_pos])];
        rw [abs_of_pos (by linarith [sqrt_five_pos])]] <;> linarith
  · rw [indicator_of_notMem ht1, indicator_of_notMem (fun (h : t ∈ K ∩ S) ↦ ht1 h.2)]

private lemma setIntegral_epanechnikov_trunc_neg (x δ : ℝ) :
    (∫ t in {t : ℝ | δ ≤ |-x - t|}, epanechnikovKernel t / (-x - t)) =
      -(∫ t in {t : ℝ | δ ≤ |x - t|}, epanechnikovKernel t / (x - t)) := by
  have hm (c : ℝ) : MeasurableSet {t : ℝ | δ ≤ |c - t|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  rw [← integral_indicator (hm (-x)), ← integral_indicator (hm x), ← integral_neg,
    ← integral_neg_eq_self _ volume]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hmem : -t ∈ {s : ℝ | δ ≤ |-x - s|} ↔ t ∈ {s : ℝ | δ ≤ |x - s|} := by
    simp only [mem_ofPred_eq]; rw [show -x - -t = -(x - t) by ring, abs_neg]
  dsimp only
  by_cases ht : t ∈ {s : ℝ | δ ≤ |x - s|}
  · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, epanechnikovKernel_neg,
      show -x - -t = -(x - t) by ring, div_neg]
  · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht, neg_zero]

private lemma tendsto_epanechnikovKernel_cauchyPV_sqrt_five :
    Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ *
        ∫ t in {t : ℝ | δ ≤ |Real.sqrt 5 - t|}, epanechnikovKernel t / (Real.sqrt 5 - t))
      (𝓝[>] 0) (𝓝 (epanechnikovHilbert (Real.sqrt 5))) := by
  let a := Real.sqrt 5
  have ha : 0 < a := sqrt_five_pos
  have ha_sq : a ^ 2 = 5 := sq_sqrt_five
  have hev : ∀ δ ∈ Ioo (0 : ℝ) (2 * a),
      Real.pi⁻¹ * (∫ t in {t : ℝ | δ ≤ |a - t|}, epanechnikovKernel t / (a - t)) =
        (3 / (20 * a * Real.pi)) * (a * (a - δ + a) + ((a - δ) ^ 2 - a ^ 2) / 2) := by
    intro δ ⟨hδ_pos, hδ_lt⟩
    rw [setIntegral_epanechnikov_trunc_eq a δ]
    have hset : Icc (-a) a ∩ {t : ℝ | δ ≤ |a - t|} = Icc (-a) (a - δ) := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
      refine ⟨fun ⟨⟨ht1, ht2⟩, hδt⟩ ↦ ?_, fun ⟨ht1, ht2⟩ ↦ ⟨⟨ht1, by linarith⟩, ?_⟩⟩
      · rw [abs_of_nonneg (by linarith)] at hδt; exact ⟨ht1, by linarith⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
    change Real.pi⁻¹ *
      (∫ t in Icc (-a) a ∩ {t : ℝ | δ ≤ |a - t|},
        (3 / (4 * a)) * (1 - t ^ 2 / 5) / (a - t)) = _
    rw [hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ a - δ),
      intervalIntegral_epanechnikov_div_sub (fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; linarith [ht.2])]
    change Real.pi⁻¹ * ((3 / (4 * a)) *
      ((1 - a ^ 2 / 5) * _ + (a * (a - δ - -a) + ((a - δ) ^ 2 - (-a) ^ 2) / 2) / 5)) = _
    rw [neg_sq, ha_sq]; ring
  have hlim : Tendsto
      (fun δ : ℝ ↦ (3 / (20 * a * Real.pi)) * (a * (a - δ + a) + ((a - δ) ^ 2 - a ^ 2) / 2))
      (𝓝 0) (𝓝 (epanechnikovHilbert a)) := by
    have hval : (3 / (20 * a * Real.pi)) *
        (a * (a - 0 + a) + ((a - 0) ^ 2 - a ^ 2) / 2) = epanechnikovHilbert a := by
      rw [epanechnikovHilbert_sqrt_five]
      change _ = 3 * a / (10 * Real.pi)
      have ha_ne : a ≠ 0 := ha.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    rw [← hval]; exact Continuous.tendsto (by fun_prop) 0
  exact (hlim.mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * a)] with δ hδ
        exact (hev δ hδ).symm)

/-- **Exact Cauchy principal-value theorem for the Epanechnikov kernel**:
for **every** $x \in \mathbb{R}$ (outside, on the boundary $\pm\sqrt{5}$ of, and strictly inside
the support $[-\sqrt{5}, \sqrt{5}]$), the symmetrically truncated Cauchy principal-value integral
$\pi^{-1} \int_{|x - t| \ge \delta} \frac{\mathfrak{r}(t)}{x - t}\,\mathrm{d}t$ converges as
$\delta \to 0^+$ to `epanechnikovHilbert x`. -/
theorem tendsto_epanechnikovKernel_cauchyPV (x : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ * ∫ t in {t : ℝ | δ ≤ |x - t|}, epanechnikovKernel t / (x - t))
      (𝓝[>] 0) (𝓝 (epanechnikovHilbert x)) := by
  let a := Real.sqrt 5
  have ha : 0 < a := sqrt_five_pos
  rcases lt_trichotomy |x| a with hin | hbd | hout
  · -- Case 1: |x| < √5 (interior of support; genuine principal-value cancellation of ± log δ)
    have hx_lt : -a < x ∧ x < a := abs_lt.mp hin
    let δ₀ := min (a - x) (x + a)
    have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
    have hev : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        Real.pi⁻¹ * (∫ t in {t : ℝ | δ ≤ |x - t|}, epanechnikovKernel t / (x - t)) =
          3 * x / (10 * Real.pi) - 3 * δ * x / (5 * a * Real.pi) -
          (3 / (4 * a * Real.pi)) * (1 - x ^ 2 / 5) *
            (Real.log |x - a| - Real.log |x + a|) := by
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hδ1 : δ < a - x := hδ_lt.trans_le (min_le_left _ _)
      have hδ2 : δ < x + a := hδ_lt.trans_le (min_le_right _ _)
      rw [setIntegral_epanechnikov_trunc_eq x δ]
      have hset : Icc (-a) a ∩ {t : ℝ | δ ≤ |x - t|} =
          Icc (-a) (x - δ) ∪ Icc (x + δ) a := by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_union, le_abs]
        exact ⟨fun ⟨⟨ht1, ht2⟩, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨ht1, by linarith⟩)
            (fun h2 ↦ Or.inr ⟨by linarith, ht2⟩),
          fun h ↦ h.elim (fun ⟨ht1, ht2⟩ ↦ ⟨⟨ht1, by linarith⟩, Or.inl (by linarith)⟩)
            (fun ⟨ht1, ht2⟩ ↦ ⟨⟨by linarith, ht2⟩, Or.inr (by linarith)⟩)⟩
      have hdisj : Disjoint (Icc (-a) (x - δ)) (Icc (x + δ) a) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have hcont_L : ContinuousOn
          (fun t : ℝ ↦ (3 / (4 * a)) * (1 - t ^ 2 / 5) / (x - t)) (Icc (-a) (x - δ)) :=
        (continuousOn_const.mul (continuousOn_const.sub
          ((continuous_pow 2).continuousOn.div_const 5))).div
          (continuousOn_const.sub continuousOn_id) fun _ ht ↦ by linarith [ht.2]
      have hcont_R : ContinuousOn
          (fun t : ℝ ↦ (3 / (4 * a)) * (1 - t ^ 2 / 5) / (x - t)) (Icc (x + δ) a) :=
        (continuousOn_const.mul (continuousOn_const.sub
          ((continuous_pow 2).continuousOn.div_const 5))).div
          (continuousOn_const.sub continuousOn_id) fun _ ht ↦ by linarith [ht.1]
      change Real.pi⁻¹ *
        (∫ t in Icc (-a) a ∩ {t : ℝ | δ ≤ |x - t|},
          (3 / (4 * a)) * (1 - t ^ 2 / 5) / (x - t)) = _
      rw [hset, setIntegral_union hdisj measurableSet_Icc hcont_L.integrableOn_Icc
          hcont_R.integrableOn_Icc,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ x - δ),
        ← intervalIntegral.integral_of_le (by linarith : x + δ ≤ a),
        intervalIntegral_epanechnikov_div_sub (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; linarith [ht.2]),
        intervalIntegral_epanechnikov_div_sub (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; linarith [ht.1])]
      have habs1 : |x - (x - δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ_pos]
      have habs2 : |x - (x + δ)| = δ := by
        rw [show x - (x + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      have habs3 : |x - (-a)| = |x + a| := by rw [sub_neg_eq_add]
      change Real.pi⁻¹ * ((3 / (4 * a)) * _ + (3 / (4 * a)) * _) = _
      rw [habs1, habs2, habs3]
      have ha_ne : a ≠ 0 := ha.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    have hlim : Tendsto
        (fun δ : ℝ ↦ 3 * x / (10 * Real.pi) - 3 * δ * x / (5 * a * Real.pi) -
          (3 / (4 * a * Real.pi)) * (1 - x ^ 2 / 5) *
            (Real.log |x - a| - Real.log |x + a|))
        (𝓝 0) (𝓝 (epanechnikovHilbert x)) := by
      have hval : 3 * x / (10 * Real.pi) - 3 * (0 : ℝ) * x / (5 * a * Real.pi) -
          (3 / (4 * a * Real.pi)) * (1 - x ^ 2 / 5) *
            (Real.log |x - a| - Real.log |x + a|) = epanechnikovHilbert x := by
        rw [epanechnikovHilbert_def, Real.log_abs, Real.log_abs, Real.log_abs,
          Real.log_div (by linarith) (by linarith)]
        change _ = 3 * x / (10 * Real.pi) -
          (3 / (4 * a * Real.pi)) * (1 - x ^ 2 / 5) * (Real.log (x - a) - Real.log (x + a))
        ring
      rw [← hval]; exact Continuous.tendsto (by fun_prop) 0
    exact (hlim.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ; exact (hev δ hδ).symm)
  · -- Case 2: |x| = √5 (support endpoints x = ±√5)
    rcases abs_eq ha.le |>.mp hbd with rfl | rfl
    · exact tendsto_epanechnikovKernel_cauchyPV_sqrt_five
    · rw [epanechnikovHilbert_neg]
      refine tendsto_epanechnikovKernel_cauchyPV_sqrt_five.neg.congr'
        (.of_forall fun δ ↦ ?_)
      dsimp only
      rw [setIntegral_epanechnikov_trunc_neg (Real.sqrt 5) δ, mul_neg]
  · -- Case 3: |x| > √5 (strictly outside support; integral is constant for small δ)
    let δ₀ := |x| - a
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hout
    have hev : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        Real.pi⁻¹ * (∫ t in {t : ℝ | δ ≤ |x - t|}, epanechnikovKernel t / (x - t)) =
          epanechnikovHilbert x := by
      intro δ ⟨_, hδ_lt⟩
      rw [setIntegral_epanechnikov_trunc_eq x δ]
      have hsub : Icc (-a) a ⊆ {t : ℝ | δ ≤ |x - t|} := fun t ht ↦ by
        simp only [mem_ofPred_eq]; linarith [abs_le.mpr ht, abs_sub_abs_le_abs_sub x t]
      have hne_Icc : ∀ t ∈ uIcc (-a) a, t ≠ x := fun t ht htx ↦ by
        rw [uIcc_of_le (by linarith)] at ht; linarith [htx ▸ abs_le.mpr ht]
      change Real.pi⁻¹ *
        (∫ t in Icc (-a) a ∩ {t : ℝ | δ ≤ |x - t|},
          (3 / (4 * a)) * (1 - t ^ 2 / 5) / (x - t)) = _
      rw [inter_eq_left.mpr hsub, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
        intervalIntegral_epanechnikov_div_sub hne_Icc]
      have habs : |x - (-a)| = |x + a| := by rw [sub_neg_eq_add]
      have hlog : Real.log |x + a| - Real.log |x - a| = -Real.log |(x - a) / (x + a)| := by
        have hxm : x - a ≠ 0 := fun h ↦ by
          linarith [show |x| = a by rw [sub_eq_zero.mp h, abs_of_pos ha]]
        have hxp : x + a ≠ 0 := fun h ↦ by
          linarith [show |x| = a by rw [eq_neg_of_add_eq_zero_left h, abs_neg, abs_of_pos ha]]
        rw [Real.log_abs, Real.log_abs, Real.log_abs, Real.log_div hxm hxp]; ring
      change Real.pi⁻¹ * ((3 / (4 * a)) *
        ((1 - x ^ 2 / 5) * (Real.log |x - -a| - Real.log |x - a|) +
          (x * (a - -a) + (a ^ 2 - (-a) ^ 2) / 2) / 5)) = _
      rw [habs, hlog, epanechnikovHilbert_def]
      change _ = 3 * x / (10 * Real.pi) -
        (3 / (4 * a * Real.pi)) * (1 - x ^ 2 / 5) * Real.log |(x - a) / (x + a)|
      have ha_ne : a ≠ 0 := ha.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    exact tendsto_const_nhds.congr'
      (by filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ; exact (hev δ hδ).symm)

private lemma tendsto_complex_epanechnikov_cauchyPV (x : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ t in {t : ℝ | δ ≤ |x - t|}, (epanechnikovKernel t : ℂ) / ((x - t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (epanechnikovHilbert x : ℂ)) := by
  refine (Complex.continuous_ofReal.tendsto _ |>.comp
    (tendsto_epanechnikovKernel_cauchyPV x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_inv]; congr 1
  have hcast : (fun t : ℝ ↦ (epanechnikovKernel t : ℂ) / ((x - t : ℝ) : ℂ)) =
      fun t ↦ ((epanechnikovKernel t / (x - t) : ℝ) : ℂ) := funext fun _ ↦ by simp
  rw [hcast, integral_complex_ofReal]

/-- **Pointwise Hilbert transform of the Epanechnikov kernel** on `Complex.hilbertTransformPV`:
for every $x \in \mathbb{R}$,
`Complex.hilbertTransformPV (fun t ↦ (epanechnikovKernel t : ℂ)) x = (epanechnikovHilbert x : ℂ)`.
-/
@[simp, grind =] theorem hilbertTransformPV_epanechnikovKernel (x : ℝ) :
    Complex.hilbertTransformPV (fun t ↦ (epanechnikovKernel t : ℂ)) x =
      (epanechnikovHilbert x : ℂ) :=
  (tendsto_complex_epanechnikov_cauchyPV x).limUnder_eq

/-! ### Adaptive sample eigenvalue KDE, bandwidth, and Hilbert transform equivariance -/

/-- The heuristic Ledoit–Wolf kernel bandwidth $\mathfrak{b}(T) = T^{-1/3}$ for sample size
$T \in \mathbb{N}$. -/
def ledoitWolfBandwidth (T : ℕ) : ℝ := (T : ℝ) ^ (-(1 / 3 : ℝ))
/-- Definitional formula for `ledoitWolfBandwidth`. -/
theorem ledoitWolfBandwidth_def (T : ℕ) : ledoitWolfBandwidth T = (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rw [ledoitWolfBandwidth]
/-- Pointwise evaluation of `ledoitWolfBandwidth`. -/
@[simp, grind =] theorem ledoitWolfBandwidth_apply (T : ℕ) :
    ledoitWolfBandwidth T = (T : ℝ) ^ (-(1 / 3 : ℝ)) := ledoitWolfBandwidth_def T

/-- Strict positivity `0 < ledoitWolfBandwidth T` for every positive sample length `1 ≤ T`. -/
theorem ledoitWolfBandwidth_pos {T : ℕ} (hT : 1 ≤ T) : 0 < ledoitWolfBandwidth T :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) _

/-- Nonnegativity of `ledoitWolfBandwidth T` for all `T : ℕ`. -/
theorem ledoitWolfBandwidth_nonneg (T : ℕ) : 0 ≤ ledoitWolfBandwidth T :=
  Real.rpow_nonneg (Nat.cast_nonneg T) _

/-- Asymptotic vanishing `ledoitWolfBandwidth T → 0` as `T → ∞`. -/
theorem tendsto_ledoitWolfBandwidth_atTop : Tendsto ledoitWolfBandwidth atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop

/-- Adaptive kernel estimator of the sample eigenvalue density:
$\rho_E(x) = \frac{1}{N} \sum_{i=1}^N \frac{1}{\mathfrak{b}_i \lambda_i}
  \mathfrak{r}\!\left(\frac{x - \lambda_i}{\mathfrak{b}_i \lambda_i}\right)$. -/
def kernelSpectralDensity {N : ℕ} (r : ℝ → ℝ) (b lam : Fin N → ℝ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * r ((x - lam i) / (b i * lam i))
/-- Definitional formula for `kernelSpectralDensity`. -/
theorem kernelSpectralDensity_def {N : ℕ} (r : ℝ → ℝ) (b lam : Fin N → ℝ) :
    kernelSpectralDensity r b lam = fun x ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * r ((x - lam i) / (b i * lam i)) := by
  ext x; rw [kernelSpectralDensity]
/-- Pointwise evaluation of `kernelSpectralDensity`. -/
@[simp, grind =] theorem kernelSpectralDensity_apply {N : ℕ} (r : ℝ → ℝ) (b lam : Fin N → ℝ)
    (x : ℝ) : kernelSpectralDensity r b lam x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * r ((x - lam i) / (b i * lam i)) := by
  rw [kernelSpectralDensity_def]

/-- Representation of `kernelSpectralDensity` in terms of `ProbabilityTheory.scaledKernel`. -/
theorem kernelSpectralDensity_eq_mean_scaledKernel {N : ℕ} (r : ℝ → ℝ) (b lam : Fin N → ℝ)
    (x : ℝ) : kernelSpectralDensity r b lam x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, scaledKernel r (b i * lam i) (x - lam i) := by
  simp only [kernelSpectralDensity_apply, scaledKernel_apply]

/-- When the local scale `b i * lam i = h` is uniform across `i`, `kernelSpectralDensity`
coincides with `ProbabilityTheory.parzenRosenblattKDE r h lam`. -/
theorem kernelSpectralDensity_eq_parzenRosenblattKDE {N : ℕ} (r : ℝ → ℝ) (b lam : Fin N → ℝ)
    {h : ℝ} (hh : ∀ i, b i * lam i = h) (x : ℝ) :
    kernelSpectralDensity r b lam x = parzenRosenblattKDE r h lam x := by
  simp only [kernelSpectralDensity_apply, parzenRosenblattKDE_apply, scaledKernel_apply,
    Fintype.card_fin, hh]

/-- Adaptive kernel estimator of the Hilbert transform of the sample eigenvalue density:
$h_E(x) = \frac{1}{N} \sum_{i=1}^N \frac{1}{\mathfrak{b}_i \lambda_i}
  \mathfrak{h}\!\left(\frac{x - \lambda_i}{\mathfrak{b}_i \lambda_i}\right)$. -/
def kernelHilbertTransform {N : ℕ} (h_ker : ℝ → ℝ) (b lam : Fin N → ℝ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * h_ker ((x - lam i) / (b i * lam i))
/-- Definitional formula for `kernelHilbertTransform`. -/
theorem kernelHilbertTransform_def {N : ℕ} (h_ker : ℝ → ℝ) (b lam : Fin N → ℝ) :
    kernelHilbertTransform h_ker b lam = fun x ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * h_ker ((x - lam i) / (b i * lam i)) := by
  ext x; rw [kernelHilbertTransform]
/-- Pointwise evaluation of `kernelHilbertTransform`. -/
@[simp, grind =] theorem kernelHilbertTransform_apply {N : ℕ} (h_ker : ℝ → ℝ)
    (b lam : Fin N → ℝ) (x : ℝ) : kernelHilbertTransform h_ker b lam x =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (b i * lam i)⁻¹ * h_ker ((x - lam i) / (b i * lam i)) := by
  rw [kernelHilbertTransform_def]

/-- Pointwise nonnegativity of `kernelSpectralDensity` for `0 ≤ r` and `0 ≤ b i * lam i`. -/
theorem kernelSpectralDensity_nonneg {N : ℕ} {r : ℝ → ℝ} (hr : ∀ u, 0 ≤ r u)
    {b lam : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i * lam i) (x : ℝ) :
    0 ≤ kernelSpectralDensity r b lam x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) <|
    Finset.sum_nonneg fun i _ ↦ scaledKernel_nonneg hr (hb i) (x - lam i)

/-- Lebesgue integrability of `kernelSpectralDensity r b lam` for integrable `r` and
`0 < b i * lam i`. -/
theorem integrable_kernelSpectralDensity {N : ℕ} {r : ℝ → ℝ} (hr : Integrable r volume)
    {b lam : Fin N → ℝ} (hb : ∀ i, 0 < b i * lam i) :
    Integrable (kernelSpectralDensity r b lam) volume :=
  (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_scaledKernel hr (hb i)).comp_sub_right (lam i)).const_mul _

/-- Total integral preservation `∫ x, kernelSpectralDensity r b lam x = ∫ u, r u` for `1 ≤ N`
and positive local scales `0 < b i * lam i`. -/
theorem integral_kernelSpectralDensity {N : ℕ} (hN : 1 ≤ N) {r : ℝ → ℝ}
    (hr : Integrable r volume) {b lam : Fin N → ℝ} (hb : ∀ i, 0 < b i * lam i) :
    ∫ x, kernelSpectralDensity r b lam x = ∫ u, r u := by
  simp only [kernelSpectralDensity_eq_mean_scaledKernel]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_scaledKernel hr (hb i)).comp_sub_right (lam i)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ∫ x, scaledKernel r (b i * lam i) (x - lam i) = ∫ u, r u :=
    fun i _ ↦ (integral_sub_right_eq_self (scaledKernel r (b i * lam i)) (lam i)).trans
      (integral_scaledKernel r (hb i))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- When `IsDensityKernel r`, `1 ≤ N`, and `∀ i, 0 < b i * lam i`,
`kernelSpectralDensity r b lam` is itself a probability density kernel (`≥ 0` and integral `1`). -/
theorem isDensityKernel_kernelSpectralDensity {N : ℕ} (hN : 1 ≤ N) {r : ℝ → ℝ}
    (hr : IsDensityKernel r) {b lam : Fin N → ℝ} (hb : ∀ i, 0 < b i * lam i) :
    IsDensityKernel (kernelSpectralDensity r b lam) :=
  ⟨integrable_kernelSpectralDensity hr.integrable hb,
    kernelSpectralDensity_nonneg hr.nonneg (fun i ↦ (hb i).le),
    (integral_kernelSpectralDensity hN hr.integrable hb).trans hr.integral_eq_one⟩

/-- Unit integral of `kernelSpectralDensity r b lam` for `1 ≤ N`, `IsDensityKernel r`, and
positive local scales `0 < b i * lam i`. -/
@[grind =] theorem integral_kernelSpectralDensity_eq_one {N : ℕ} (hN : 1 ≤ N) {r : ℝ → ℝ}
    (hr : IsDensityKernel r) {b lam : Fin N → ℝ} (hb : ∀ i, 0 < b i * lam i) :
    ∫ x, kernelSpectralDensity r b lam x = 1 :=
  (isDensityKernel_kernelSpectralDensity hN hr hb).integral_eq_one

private lemma setIntegral_affine_cauchy_eq {u : ℝ → ℂ} {x h x₀ δ : ℝ} (hh : 0 < h) :
    (∫ t in {t : ℝ | δ ≤ |x - t|},
        (h⁻¹ : ℂ) * u ((t - x₀) / h) / ((x - t : ℝ) : ℂ)) =
      (h⁻¹ : ℂ) * ∫ y in {y : ℝ | δ / h ≤ |(x - x₀) / h - y|},
        u y / ((((x - x₀) / h - y : ℝ)) : ℂ) := by
  have hm (r c : ℝ) : MeasurableSet {z : ℝ | r ≤ |c - z|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  rw [← integral_indicator (hm δ x), ← integral_indicator (hm (δ / h) ((x - x₀) / h))]
  let φ : ℝ → ℂ := ({y : ℝ | δ / h ≤ |(x - x₀) / h - y|}).indicator
    (fun y ↦ u y / ((((x - x₀) / h - y : ℝ)) : ℂ))
  have htr : ∫ t : ℝ, φ ((t - x₀) / h) = h • ∫ y : ℝ, φ y := by
    calc ∫ t : ℝ, φ ((t - x₀) / h)
        = ∫ v : ℝ, φ (v / h) := integral_sub_right_eq_self (fun v ↦ φ (v / h)) x₀
      _ = |h| • ∫ y : ℝ, φ y := Measure.integral_comp_div φ h
      _ = h • ∫ y : ℝ, φ y := by rw [abs_of_pos hh]
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hcancel : (h⁻¹ : ℂ) * ∫ y : ℝ, φ y = h⁻¹ • (h⁻¹ • (h • ∫ y : ℝ, φ y)) := by
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel_left₀ hh_ne]
  rw [hcancel, ← htr, ← integral_smul h⁻¹, ← integral_smul h⁻¹]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hmem : (t - x₀) / h ∈ {y : ℝ | δ / h ≤ |(x - x₀) / h - y|} ↔
      t ∈ {t : ℝ | δ ≤ |x - t|} := by
    simp only [mem_ofPred_eq]
    rw [show (x - x₀) / h - (t - x₀) / h = (x - t) / h by ring,
      abs_div, abs_of_pos hh, div_le_div_iff_of_pos_right hh]
  dsimp only [φ]
  rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
  by_cases ht : t ∈ {t : ℝ | δ ≤ |x - t|}
  · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht),
      show ((x - x₀) / h - (t - x₀) / h : ℝ) = (x - t) / h by ring, Complex.ofReal_div]
    field_simp [hh_ne]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht), mul_zero, mul_zero]

/-- **Exact Hilbert transform equivariance for the Epanechnikov adaptive KDE**:
when every local scale satisfies `0 < b i * lam i`, the principal-value Hilbert transform of
`kernelSpectralDensity epanechnikovKernel b lam` equals
`kernelHilbertTransform epanechnikovHilbert b lam` at **every** point `x : ℝ`. -/
theorem hilbertTransformPV_kernelSpectralDensity_epanechnikov {N : ℕ} {b lam : Fin N → ℝ}
    (hb : ∀ i, 0 < b i * lam i) (x : ℝ) :
    Complex.hilbertTransformPV
        (fun t ↦ (kernelSpectralDensity epanechnikovKernel b lam t : ℂ)) x =
      (kernelHilbertTransform epanechnikovHilbert b lam x : ℂ) := by
  have hterm_lim : ∀ i : Fin N,
      Tendsto
        (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ t in {t : ℝ | δ ≤ |x - t|},
          (((b i * lam i)⁻¹ : ℝ) : ℂ) *
            (epanechnikovKernel ((t - lam i) / (b i * lam i)) : ℂ) / ((x - t : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 ((((b i * lam i)⁻¹ *
            epanechnikovHilbert ((x - lam i) / (b i * lam i)) : ℝ)) : ℂ)) := by
    intro i
    have hhi : 0 < b i * lam i := hb i
    have hscale : Tendsto (fun δ : ℝ ↦ δ / (b i * lam i)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ ↦ δ / (b i * lam i)) (𝓝 0) (𝓝 ((0 : ℝ) / (b i * lam i))) :=
          Continuous.tendsto (by fun_prop) 0
        rw [zero_div] at h0; exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); exact div_pos hδ hhi
    have hmul := ((tendsto_complex_epanechnikov_cauchyPV ((x - lam i) / (b i * lam i))).comp
      hscale).const_mul (((b i * lam i)⁻¹ : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    dsimp only [Function.comp_apply]
    simp_rw [Complex.ofReal_inv]
    rw [setIntegral_affine_cauchy_eq (u := fun t ↦ (epanechnikovKernel t : ℂ))
      (x := x) (x₀ := lam i) (δ := δ) hhi, mul_left_comm]
  have hsum_lim : Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ t in {t : ℝ | δ ≤ |x - t|},
          (kernelSpectralDensity epanechnikovKernel b lam t : ℂ) / ((x - t : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (kernelHilbertTransform epanechnikovHilbert b lam x : ℂ)) := by
    have hfin := (tendsto_finsetSum Finset.univ fun i _ ↦ hterm_lim i).const_mul
      (((N : ℝ)⁻¹ : ℝ) : ℂ)
    rw [kernelHilbertTransform_apply, Complex.ofReal_mul, Complex.ofReal_sum]
    refine hfin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hm : MeasurableSet {t : ℝ | δ ≤ |x - t|} :=
      (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        IntegrableOn
          (fun t : ℝ ↦ (((b i * lam i)⁻¹ : ℝ) : ℂ) *
            (epanechnikovKernel ((t - lam i) / (b i * lam i)) : ℂ) / ((x - t : ℝ) : ℂ))
          {t : ℝ | δ ≤ |x - t|} := by
      intro i _
      let ui : ℝ → ℂ := fun t ↦
        (((b i * lam i)⁻¹ : ℝ) : ℂ) *
          (epanechnikovKernel ((t - lam i) / (b i * lam i)) : ℂ)
      have hui_cont : Continuous ui := by unfold ui; fun_prop
      have hui_supp : HasCompactSupport ui := by
        let e : ℝ ≃ₜ ℝ := (Homeomorph.subRight (lam i)).trans
          (Homeomorph.mulRight₀ (b i * lam i)⁻¹ (inv_ne_zero (hb i).ne'))
        exact ((hasCompactSupport_epanechnikovKernel.comp_homeomorph e).comp_left
          Complex.ofReal_zero).mul_left
      have hdom := ((hui_cont.integrable_of_hasCompactSupport (μ := volume) hui_supp).norm.const_mul
        δ⁻¹).integrableOn (s := {t : ℝ | δ ≤ |x - t|})
      have hc : ContinuousOn (fun t : ℝ ↦ ui t / ((x - t : ℝ) : ℂ)) {t : ℝ | δ ≤ |x - t|} :=
        hui_cont.continuousOn.div
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
          fun _ ht ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le ht))
      refine hdom.mono' (hc.aestronglyMeasurable hm) ?_
      filter_upwards [ae_restrict_mem hm] with t (ht : δ ≤ |x - t|)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht) (norm_nonneg _)
    have hpt : (fun t : ℝ ↦
        (kernelSpectralDensity epanechnikovKernel b lam t : ℂ) / ((x - t : ℝ) : ℂ)) =
        fun t ↦ (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin N,
          (((b i * lam i)⁻¹ : ℝ) : ℂ) *
            (epanechnikovKernel ((t - lam i) / (b i * lam i)) : ℂ) / ((x - t : ℝ) : ℂ) := by
      ext t; simp only [kernelSpectralDensity_apply, Complex.ofReal_mul, Complex.ofReal_sum,
        mul_div_assoc, Finset.sum_div]
    rw [hpt, integral_const_mul, integral_finsetSum Finset.univ hint, ← Finset.mul_sum,
      mul_left_comm]
  exact hsum_lim.limUnder_eq

/-! ### Quantile grid and inverse QuEST mean-squared error objective -/

/-- Discretized quantile grid evaluation $\tilde{\lambda}_i = Q((i + 1) / N)$ (for $0$-based
`i : Fin N`, corresponding to $1$-based $i / N$ for $i = 1, \ldots, N$) of a spectral quantile
function `Q : ℝ → ℝ`. -/
def questQuantileGrid {N : ℕ} (Q : ℝ → ℝ) (i : Fin N) : ℝ := Q (((i : ℕ) + 1 : ℝ) / (N : ℝ))
/-- Definitional formula for `questQuantileGrid`. -/
theorem questQuantileGrid_def {N : ℕ} (Q : ℝ → ℝ) :
    questQuantileGrid Q = fun i : Fin N ↦ Q (((i : ℕ) + 1 : ℝ) / (N : ℝ)) := by
  ext i; rw [questQuantileGrid]
/-- Pointwise evaluation of `questQuantileGrid`. -/
@[simp, grind =] theorem questQuantileGrid_apply {N : ℕ} (Q : ℝ → ℝ) (i : Fin N) :
    questQuantileGrid Q i = Q (((i : ℕ) + 1 : ℝ) / (N : ℝ)) := by rw [questQuantileGrid_def]

/-- Monotonicity of `questQuantileGrid Q` on `Fin N` whenever `Q` is monotone on `[0, 1]`. -/
theorem monotone_questQuantileGrid {N : ℕ} {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Icc 0 1)) :
    Monotone (questQuantileGrid Q : Fin N → ℝ) := by
  intro i j hij
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmem (k : Fin N) : (((k : ℕ) + 1 : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)⟩
  exact hQ (hmem i) (hmem j) <|
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) hN.le

/-- Spectral cumulative distribution formula $\mathrm{CDF}_\mu(\lambda) =
\int_0^\lambda \rho_E(\lambda')\,d\lambda'$ for a probability measure $\mu$ with nonnegative
density $\rho_E$ supported on $(0, \infty)$ (`main.tex` line 432). -/
theorem cdf_eq_intervalIntegral_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ρ_E : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (ρ_E t))
    (hfm : AEMeasurable ρ_E) (hnn : 0 ≤ᵐ[volume] ρ_E) (hsupp : μ (Iic 0) = 0) (lam : ℝ) :
    ProbabilityTheory.cdf μ lam = ∫ t in (0 : ℝ)..lam, ρ_E t := by
  have h0 : ProbabilityTheory.cdf μ 0 = 0 := by
    rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, hsupp, ENNReal.toReal_zero]
  simpa [h0] using TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn 0 lam

/-- Canonical QuEST quantile grid $\tilde{\lambda}_i = Q_\mu((i + 1) / N)$ associated with a
spectral measure $\mu$ via `MeasureTheory.Measure.quantile` (`main.tex` line 432). -/
def measureQuestGrid {N : ℕ} (μ : Measure ℝ) (i : Fin N) : ℝ := questQuantileGrid μ.quantile i
/-- Definitional formula for `measureQuestGrid`. -/
theorem measureQuestGrid_def {N : ℕ} (μ : Measure ℝ) :
    (measureQuestGrid μ : Fin N → ℝ) = questQuantileGrid μ.quantile := by
  ext i; rw [measureQuestGrid]
/-- Pointwise evaluation of `measureQuestGrid`. -/
@[simp, grind =] theorem measureQuestGrid_apply {N : ℕ} (μ : Measure ℝ) (i : Fin N) :
    measureQuestGrid μ i = μ.quantile (((i : ℕ) + 1 : ℝ) / (N : ℝ)) := by
  rw [measureQuestGrid_def, questQuantileGrid_apply]

/-- Lower CDF bound at every interior QuEST grid node `(i : ℕ) + 1 < N`. -/
theorem le_cdf_measureQuestGrid {N : ℕ} (μ : Measure ℝ) {i : Fin N} (hi : (i : ℕ) + 1 < N) :
    (((i : ℕ) + 1 : ℝ) / (N : ℝ)) ≤ ProbabilityTheory.cdf μ (measureQuestGrid μ i) :=
  μ.le_cdf_quantile ((div_lt_one (by exact_mod_cast (by omega : 0 < N))).mpr
    (by exact_mod_cast hi))

/-- Exact CDF inversion $\mathrm{CDF}_\mu(\tilde{\lambda}_i) = (i + 1) / N$ at every interior
QuEST grid node `(i : ℕ) + 1 < N` when `cdf μ` is continuous (`main.tex` line 432). -/
theorem cdf_measureQuestGrid {N : ℕ} (μ : Measure ℝ)
    (hcont : Continuous (ProbabilityTheory.cdf μ)) {i : Fin N} (hi : (i : ℕ) + 1 < N) :
    ProbabilityTheory.cdf μ (measureQuestGrid μ i) = (((i : ℕ) + 1 : ℝ) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact μ.cdf_quantile hcont (by positivity) ((div_lt_one hN).mpr (by exact_mod_cast hi))

/-- The Ledoit–Wolf inverse QuEST mean-squared error objective:
$\mathcal{J}(c_1, \ldots, c_N) = \frac{1}{N} \sum_{i=1}^N (\tilde{\lambda}_i(c) - \lambda_i)^2$. -/
def inverseQuestObjective {N : ℕ} (questMap : (Fin N → ℝ) → (Fin N → ℝ))
    (lam c : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (questMap c i - lam i) ^ 2
/-- Definitional formula for `inverseQuestObjective`. -/
theorem inverseQuestObjective_def {N : ℕ} (questMap : (Fin N → ℝ) → (Fin N → ℝ))
    (lam : Fin N → ℝ) : inverseQuestObjective questMap lam =
      fun c ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (questMap c i - lam i) ^ 2 := by
  ext c; rw [inverseQuestObjective]
/-- Pointwise evaluation of `inverseQuestObjective`. -/
@[simp, grind =] theorem inverseQuestObjective_apply {N : ℕ}
    (questMap : (Fin N → ℝ) → (Fin N → ℝ)) (lam c : Fin N → ℝ) :
    inverseQuestObjective questMap lam c =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (questMap c i - lam i) ^ 2 := by
  rw [inverseQuestObjective_def]

/-- Nonnegativity of `inverseQuestObjective`. -/
theorem inverseQuestObjective_nonneg {N : ℕ} (questMap : (Fin N → ℝ) → (Fin N → ℝ))
    (lam c : Fin N → ℝ) : 0 ≤ inverseQuestObjective questMap lam c :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) <| Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact zero characterization of `inverseQuestObjective` for `1 ≤ N`: the MSE objective vanishes
at `c` if and only if `questMap c = lam`. -/
@[grind =] theorem inverseQuestObjective_eq_zero_iff {N : ℕ} (hN : 1 ≤ N)
    {questMap : (Fin N → ℝ) → (Fin N → ℝ)} {lam c : Fin N → ℝ} :
    inverseQuestObjective questMap lam c = 0 ↔ questMap c = lam := by
  rw [inverseQuestObjective_apply, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by simp [h])⟩
  rcases h with rfl | hsum
  · omega
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum
    ext i; linarith [sq_eq_zero_iff.mp (hsum i (Finset.mem_univ i))]

/-- Continuity of `inverseQuestObjective questMap lam` on any set `K` where `questMap` is
continuous. -/
theorem continuousOn_inverseQuestObjective {N : ℕ} {questMap : (Fin N → ℝ) → (Fin N → ℝ)}
    {K : Set (Fin N → ℝ)} (hq : ContinuousOn questMap K) (lam : Fin N → ℝ) :
    ContinuousOn (inverseQuestObjective questMap lam) K :=
  continuousOn_const.mul <| continuousOn_finsetSum Finset.univ fun i _ ↦
    (((continuous_apply i).comp_continuousOn hq).sub continuousOn_const).pow 2

/-- Existence of a global inverse QuEST minimizer over any nonempty closed subset `K` of a bounded
spectral box `[0, R]^N` whenever `questMap` is continuous on `K`. -/
theorem exists_isMinOn_inverseQuestObjective {N : ℕ} {questMap : (Fin N → ℝ) → (Fin N → ℝ)}
    {K : Set (Fin N → ℝ)} {R : ℝ} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_sub : K ⊆ Set.pi Set.univ (fun _ : Fin N ↦ Icc (0 : ℝ) R))
    (hq : ContinuousOn questMap K) (lam : Fin N → ℝ) :
    ∃ c_hat ∈ K, IsMinOn (inverseQuestObjective questMap lam) K c_hat :=
  ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hK_closed hK_sub).exists_isMinOn
    hK_ne (continuousOn_inverseQuestObjective hq lam)

/-- Existence of a global inverse QuEST minimizer on any nonempty compact parameter set `K`. -/
theorem exists_isMinOn_inverseQuestObjective_of_isCompact {N : ℕ}
    {questMap : (Fin N → ℝ) → (Fin N → ℝ)} {K : Set (Fin N → ℝ)}
    (hK_compact : IsCompact K) (hK_ne : K.Nonempty) (hq : ContinuousOn questMap K)
    (lam : Fin N → ℝ) : ∃ c_hat ∈ K, IsMinOn (inverseQuestObjective questMap lam) K c_hat :=
  hK_compact.exists_isMinOn hK_ne (continuousOn_inverseQuestObjective hq lam)

/-! ### Moving-window cross-validation (MWCV) -/

/-- Number of consecutive moving-window cross-validation folds
$K = \lfloor (T_{\mathrm{total}} - T) / T_{\mathrm{out}} \rfloor$ for training window length $T$,
out-of-sample test window length $T_{\mathrm{out}}$, and total sample count $T_{\mathrm{total}}$. -/
def mwcvFoldCount (T T_out T_total : ℕ) : ℕ := (T_total - T) / T_out
/-- Definitional formula for `mwcvFoldCount`. -/
theorem mwcvFoldCount_def (T T_out T_total : ℕ) :
    mwcvFoldCount T T_out T_total = (T_total - T) / T_out := by rw [mwcvFoldCount]
/-- Pointwise evaluation of `mwcvFoldCount`. -/
@[simp, grind =] theorem mwcvFoldCount_apply (T T_out T_total : ℕ) :
    mwcvFoldCount T T_out T_total = (T_total - T) / T_out := mwcvFoldCount_def T T_out T_total

/-- Strict positivity `0 < mwcvFoldCount T T_out T_total` whenever `0 < T_out` and
`T + T_out ≤ T_total` (at least one full train+test moving window fits in `T_total`). -/
theorem mwcvFoldCount_pos {T T_out T_total : ℕ} (hTout : 0 < T_out)
    (hT : T + T_out ≤ T_total) : 0 < mwcvFoldCount T T_out T_total :=
  Nat.div_pos (by omega) hTout

/-- Exact out-of-sample window bound: for every fold `μ : Fin (mwcvFoldCount T T_out T_total)`,
`(μ.val + 1) * T_out + T ≤ T_total`. -/
theorem mwcv_window_end_le {T T_out T_total : ℕ}
    (μ : Fin (mwcvFoldCount T T_out T_total)) : (μ.val + 1) * T_out + T ≤ T_total := by
  have hm : μ.val < (T_total - T) / T_out := μ.isLt
  have hTout : 0 < T_out := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
  have hmul : (μ.val + 1) * T_out ≤ T_total - T :=
    (Nat.mul_le_mul_right T_out (Nat.succ_le_of_lt hm)).trans
      (Nat.div_mul_le_self (T_total - T) T_out)
  have hpos : 0 < (μ.val + 1) * T_out := Nat.mul_pos (Nat.succ_pos μ.val) hTout
  omega

/-- Training-window temporal index bound: for fold `μ : Fin (mwcvFoldCount T T_out T_total)` and
offset `t : Fin T`, `μ.val * T_out + t.val < T_total` (matching $1$-based indices
$t_\mu - T, \ldots, t_\mu - 1$ with $t_\mu = T + \mu T_{\mathrm{out}} + 1$). -/
theorem mwcv_train_index_lt {T T_out T_total : ℕ}
    (μ : Fin (mwcvFoldCount T T_out T_total)) (t : Fin T) : μ.val * T_out + t.val < T_total := by
  have hend := mwcv_window_end_le μ; have ht := t.isLt
  have hle : (μ.val + 1) * T_out ≥ μ.val * T_out := by nlinarith
  omega

/-- Testing-window temporal index bound: for fold `μ : Fin (mwcvFoldCount T T_out T_total)` and
offset `s : Fin T_out`, `μ.val * T_out + T + s.val < T_total` (matching $1$-based indices
$t_\mu, \ldots, t_\mu + T_{\mathrm{out}} - 1$ with $t_\mu = T + \mu T_{\mathrm{out}} + 1$). -/
theorem mwcv_test_index_lt {T T_out T_total : ℕ}
    (μ : Fin (mwcvFoldCount T T_out T_total)) (s : Fin T_out) :
    μ.val * T_out + T + s.val < T_total := by
  have hend := mwcv_window_end_le μ; have hs := s.isLt
  nlinarith

/-- Strict temporal causality between train and test windows within fold `μ`: every training time
index strictly precedes every testing time index. -/
theorem mwcv_train_index_lt_test_index {T T_out T_total : ℕ}
    (μ : Fin (mwcvFoldCount T T_out T_total)) (t : Fin T) (s : Fin T_out) :
    μ.val * T_out + t.val < μ.val * T_out + T + s.val := by
  have ht := t.isLt; omega

/-- The `N × T` training data slice $Y^{\mathrm{train}, \mu}$ of fold `μ`. -/
def mwcvTrainSlice {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun i t ↦ Y i ⟨μ.val * T_out + t.val, mwcv_train_index_lt μ t⟩
/-- Definitional formula for `mwcvTrainSlice`. -/
theorem mwcvTrainSlice_def {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    mwcvTrainSlice T T_out Y μ =
      Matrix.of (fun i t ↦ Y i ⟨μ.val * T_out + t.val, mwcv_train_index_lt μ t⟩) := by
  rw [mwcvTrainSlice]
/-- Entrywise evaluation of `mwcvTrainSlice`. -/
@[simp, grind =] theorem mwcvTrainSlice_apply {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total))
    (i : Fin N) (t : Fin T) :
    mwcvTrainSlice T T_out Y μ i t = Y i ⟨μ.val * T_out + t.val, mwcv_train_index_lt μ t⟩ := by
  rw [mwcvTrainSlice_def]; rfl

/-- The `N × T_out` out-of-sample testing data slice $Y^{\mathrm{test}, \mu}$ of fold `μ`. -/
def mwcvTestSlice {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    Matrix (Fin N) (Fin T_out) ℝ :=
  Matrix.of fun i s ↦ Y i ⟨μ.val * T_out + T + s.val, mwcv_test_index_lt μ s⟩
/-- Definitional formula for `mwcvTestSlice`. -/
theorem mwcvTestSlice_def {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    mwcvTestSlice T T_out Y μ =
      Matrix.of (fun i s ↦ Y i ⟨μ.val * T_out + T + s.val, mwcv_test_index_lt μ s⟩) := by
  rw [mwcvTestSlice]
/-- Entrywise evaluation of `mwcvTestSlice`. -/
@[simp, grind =] theorem mwcvTestSlice_apply {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total))
    (i : Fin N) (s : Fin T_out) : mwcvTestSlice T T_out Y μ i s =
      Y i ⟨μ.val * T_out + T + s.val, mwcv_test_index_lt μ s⟩ := by
  rw [mwcvTestSlice_def]; rfl

/-- In-sample training covariance estimator
$E^{\mathrm{train}, \mu} = \frac{1}{T} Y^{\mathrm{train}, \mu} (Y^{\mathrm{train}, \mu})^\top$. -/
def mwcvTrainCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.sampleCovariance (mwcvTrainSlice T T_out Y μ)
/-- Definitional formula for `mwcvTrainCov`. -/
theorem mwcvTrainCov_def {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    mwcvTrainCov T T_out Y μ = Matrix.sampleCovariance (mwcvTrainSlice T T_out Y μ) := by
  rw [mwcvTrainCov]

/-- Out-of-sample testing covariance estimator
$E^{\mathrm{test}, \mu} =
  \frac{1}{T_{\mathrm{out}}} Y^{\mathrm{test}, \mu} (Y^{\mathrm{test}, \mu})^\top$. -/
def mwcvTestCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.sampleCovariance (mwcvTestSlice T T_out Y μ)
/-- Definitional formula for `mwcvTestCov`. -/
theorem mwcvTestCov_def {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    mwcvTestCov T T_out Y μ = Matrix.sampleCovariance (mwcvTestSlice T T_out Y μ) := by
  rw [mwcvTestCov]

/-- `mwcvTrainCov` is real symmetric (`IsHermitian`). -/
theorem isHermitian_mwcvTrainCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    (mwcvTrainCov T T_out Y μ).IsHermitian := Matrix.isHermitian_sampleCovariance _
/-- `mwcvTrainCov` is positive semidefinite. -/
theorem posSemidef_mwcvTrainCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    (mwcvTrainCov T T_out Y μ).PosSemidef := Matrix.posSemidef_sampleCovariance _
/-- `mwcvTestCov` is real symmetric (`IsHermitian`). -/
theorem isHermitian_mwcvTestCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    (mwcvTestCov T T_out Y μ).IsHermitian := Matrix.isHermitian_sampleCovariance _
/-- `mwcvTestCov` is positive semidefinite. -/
theorem posSemidef_mwcvTestCov {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (μ : Fin (mwcvFoldCount T T_out T_total)) :
    (mwcvTestCov T T_out Y μ).PosSemidef := Matrix.posSemidef_sampleCovariance _

/-- Ascending eigenvalue enumeration `λ₀ ≤ ⋯ ≤ λ_{N - 1}` of a real symmetric `N × N` matrix. -/
def sortedEigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) : Fin N → ℝ :=
  fun i ↦ hA.eigenvaluesInc ((finCongr (Fintype.card_fin N)).symm i)
/-- Definitional formula for `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    sortedEigenvalues hA =
      fun i ↦ hA.eigenvaluesInc ((finCongr (Fintype.card_fin N)).symm i) := by
  ext i; rw [sortedEigenvalues]
/-- `sortedEigenvalues hA` is monotone nondecreasing in rank `i : Fin N`. -/
theorem monotone_sortedEigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    Monotone (sortedEigenvalues hA) :=
  fun _ _ hij ↦ hA.eigenvaluesInc_mono hij

/-- Orthonormal eigenvector basis of a real symmetric `N × N` matrix `A`, ordered in ascending
eigenvalue rank matching `sortedEigenvalues hA`. -/
def sortedEigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).reindex (Fin.revPerm.trans (finCongr (Fintype.card_fin N)))
/-- Definitional formula for `sortedEigenvectorBasis`. -/
theorem sortedEigenvectorBasis_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    sortedEigenvectorBasis hA = ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
      finrank_euclideanSpace).reindex (Fin.revPerm.trans (finCongr (Fintype.card_fin N))) := by
  rw [sortedEigenvectorBasis]

/-- Eigenvalue equation `toEuclideanLin A (vᵢ) = λᵢ vᵢ` for `sortedEigenvectorBasis`. -/
theorem toEuclideanLin_sortedEigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) : Matrix.toEuclideanLin A (sortedEigenvectorBasis hA i) =
      sortedEigenvalues hA i • sortedEigenvectorBasis hA i := by
  simp only [sortedEigenvectorBasis, sortedEigenvalues_def, OrthonormalBasis.reindex_apply,
    Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    LinearMap.IsSymmetric.apply_eigenvectorBasis]; rfl

/-- Matrix-vector eigenvalue equation `A *ᵥ vᵢ = (sortedEigenvalues hA i) • vᵢ`. -/
theorem mulVec_sortedEigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (i : Fin N) : A *ᵥ ⇑(sortedEigenvectorBasis hA i) =
      sortedEigenvalues hA i • ⇑(sortedEigenvectorBasis hA i) := by
  simpa [Matrix.toLpLin_apply] using
    congrArg WithLp.ofLp (toEuclideanLin_sortedEigenvectorBasis hA i)

/-- Moving-window cross-validation oracle eigenvalue estimator (Eq. (62)):
$\xi^{\mathrm{mwcv}}_i = \frac{1}{K} \sum_{\mu = 0}^{K - 1}
  \langle \lambda^{\mathrm{train}, \mu}_i \mid E^{\mathrm{test}, \mu} \mid
    \lambda^{\mathrm{train}, \mu}_i \rangle$,
where the fold training eigenvectors are indexed by ascending eigenvalue rank `i : Fin N` via
`sortedEigenvectorBasis`. -/
def mwcvOracleEigenvalues {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (i : Fin N) : ℝ :=
  ((mwcvFoldCount T T_out T_total : ℝ))⁻¹ *
    ∑ μ : Fin (mwcvFoldCount T T_out T_total),
      ⟪sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i,
        Matrix.toEuclideanLin (mwcvTestCov T T_out Y μ)
          (sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i)⟫_ℝ
/-- Definitional formula for `mwcvOracleEigenvalues`. -/
theorem mwcvOracleEigenvalues_def {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) : mwcvOracleEigenvalues T T_out Y = fun i ↦
      ((mwcvFoldCount T T_out T_total : ℝ))⁻¹ *
        ∑ μ : Fin (mwcvFoldCount T T_out T_total),
          ⟪sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i,
            Matrix.toEuclideanLin (mwcvTestCov T T_out Y μ)
              (sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i)⟫_ℝ := by
  ext i; rw [mwcvOracleEigenvalues]
/-- Pointwise evaluation of `mwcvOracleEigenvalues`. -/
@[simp, grind =] theorem mwcvOracleEigenvalues_apply {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (i : Fin N) : mwcvOracleEigenvalues T T_out Y i =
      ((mwcvFoldCount T T_out T_total : ℝ))⁻¹ *
        ∑ μ : Fin (mwcvFoldCount T T_out T_total),
          ⟪sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i,
            Matrix.toEuclideanLin (mwcvTestCov T T_out Y μ)
              (sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ) i)⟫_ℝ := by
  rw [mwcvOracleEigenvalues_def]

private lemma inner_toEuclideanLin_eq_dotProduct {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    ⟪u, Matrix.toEuclideanLin M u⟫_ℝ = star (WithLp.ofLp u) ⬝ᵥ (M *ᵥ WithLp.ofLp u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [Matrix.toLpLin_apply]

private lemma sum_inner_toEuclideanLin_eq_trace {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) :
    (∑ i : Fin N, ⟪b i, Matrix.toEuclideanLin M (b i)⟫_ℝ) = M.trace := by
  rw [← LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin M) b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- Pointwise nonnegativity `0 ≤ mwcvOracleEigenvalues T T_out Y i` from positive semidefiniteness
of each out-of-sample covariance matrix `mwcvTestCov`. -/
theorem mwcvOracleEigenvalues_nonneg {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) (i : Fin N) :
    0 ≤ mwcvOracleEigenvalues T T_out Y i := by
  rw [mwcvOracleEigenvalues_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) <| Finset.sum_nonneg fun μ _ ↦ ?_
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact (posSemidef_mwcvTestCov T T_out Y μ).dotProduct_mulVec_nonneg _

/-- Trace identity for `mwcvOracleEigenvalues`: summing over `i : Fin N` recovers the fold-averaged
trace of `mwcvTestCov` (since each rank-sorted training eigenbasis is orthonormal). -/
theorem sum_mwcvOracleEigenvalues {N : ℕ} (T T_out : ℕ) {T_total : ℕ}
    (Y : Matrix (Fin N) (Fin T_total) ℝ) :
    ∑ i : Fin N, mwcvOracleEigenvalues T T_out Y i =
      ((mwcvFoldCount T T_out T_total : ℝ))⁻¹ *
        ∑ μ : Fin (mwcvFoldCount T T_out T_total), (mwcvTestCov T T_out Y μ).trace := by
  simp only [mwcvOracleEigenvalues_apply, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ sum_inner_toEuclideanLin_eq_trace (mwcvTestCov T T_out Y μ)
    (sortedEigenvectorBasis (isHermitian_mwcvTrainCov T T_out Y μ))

/-- **Conditional out-of-sample oracle unbiasedness**: for any deterministic vector `u` (in
particular any training-sample eigenvector conditioned on the training window) and any random test
data matrix `Y_test : Ω → Matrix (Fin N) (Fin T_out) ℝ` (`1 ≤ T_out`) whose columns have second
moment matrix `C` (`∫ ω, Y_test ω j s * Y_test ω k s ∂P = C j k`),
`∫ ω, ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovariance (Y_test ω)) u⟫_ℝ ∂P =
  ⟪u, Matrix.toEuclideanLin C u⟫_ℝ`. -/
theorem integral_inner_sampleCovariance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N T_out : ℕ} (hTout : 1 ≤ T_out) (u : EuclideanSpace ℝ (Fin N))
    (Y_test : Ω → Matrix (Fin N) (Fin T_out) ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (hInt : ∀ (j k : Fin N) (s : Fin T_out),
      Integrable (fun ω ↦ Y_test ω j s * Y_test ω k s) P)
    (hMom : ∀ (j k : Fin N) (s : Fin T_out),
      ∫ ω, Y_test ω j s * Y_test ω k s ∂P = C j k) :
    ∫ ω, ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovariance (Y_test ω)) u⟫_ℝ ∂P =
      ⟪u, Matrix.toEuclideanLin C u⟫_ℝ := by
  have hquad (M : Matrix (Fin N) (Fin N) ℝ) :
      ⟪u, Matrix.toEuclideanLin M u⟫_ℝ = ∑ j : Fin N, ∑ k : Fin N, u.ofLp j * u.ofLp k * M j k := by
    rw [inner_toEuclideanLin_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp : (fun ω ↦ ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovariance (Y_test ω)) u⟫_ℝ) =
      fun ω ↦ (T_out : ℝ)⁻¹ * ∑ s : Fin T_out, ∑ j : Fin N, ∑ k : Fin N,
        (u.ofLp j * u.ofLp k) * (Y_test ω j s * Y_test ω k s) := by
    ext ω; rw [hquad (Matrix.sampleCovariance (Y_test ω)), Finset.mul_sum]
    have hinner (j k : Fin N) :
        u.ofLp j * u.ofLp k * Matrix.sampleCovariance (Y_test ω) j k = ∑ s : Fin T_out,
          (T_out : ℝ)⁻¹ * ((u.ofLp j * u.ofLp k) * (Y_test ω j s * Y_test ω k s)) := by
      rw [Matrix.sampleCovariance_apply]; simp only [Fintype.card_fin, one_div, smul_eq_mul,
        star_trivial]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hinner]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun s _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hInt j k s).const_mul _]
  have hs_eq : ∀ s ∈ (Finset.univ : Finset (Fin T_out)),
      (∫ ω, ∑ j : Fin N, ∑ k : Fin N, (u.ofLp j * u.ofLp k) * (Y_test ω j s * Y_test ω k s) ∂P) =
        ⟪u, Matrix.toEuclideanLin C u⟫_ℝ := fun s _ ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hInt j k s).const_mul _, hquad C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hInt j k s).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hMom j k s]
  rw [Finset.sum_congr rfl hs_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Specialization of `integral_inner_sampleCovariance_eq` to centered $L^2(P)$ columns with
population covariance `ProbabilityTheory.covariance (Y_test · j s) (Y_test · k s) P = C j k`. -/
theorem integral_inner_sampleCovariance_eq_of_centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N T_out : ℕ} (hTout : 1 ≤ T_out)
    (u : EuclideanSpace ℝ (Fin N)) (Y_test : Ω → Matrix (Fin N) (Fin T_out) ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ)
    (hLp : ∀ (j : Fin N) (s : Fin T_out), MemLp (fun ω ↦ Y_test ω j s) 2 P)
    (hZero : ∀ (j : Fin N) (s : Fin T_out), ∫ ω, Y_test ω j s ∂P = 0)
    (hCov : ∀ (j k : Fin N) (s : Fin T_out),
      covariance (fun ω ↦ Y_test ω j s) (fun ω ↦ Y_test ω k s) P = C j k) :
    ∫ ω, ⟪u, Matrix.toEuclideanLin (Matrix.sampleCovariance (Y_test ω)) u⟫_ℝ ∂P =
      ⟪u, Matrix.toEuclideanLin C u⟫_ℝ := by
  refine integral_inner_sampleCovariance_eq hTout u Y_test C
    (fun j k s ↦ (hLp j s).integrable_mul (hLp k s)) fun j k s ↦ ?_
  have hsub := covariance_eq_sub (hLp j s) (hLp k s)
  change covariance _ _ P = (∫ ω, Y_test ω j s * Y_test ω k s ∂P) -
    (∫ ω, Y_test ω j s ∂P) * (∫ ω, Y_test ω k s ∂P) at hsub
  rw [hCov j k s, hZero j s, zero_mul, sub_zero] at hsub; exact hsub.symm

/-! ### Isotonic regression eigenvalue cleaning -/

/-- Isotonic-regression cleaned eigenvalues obtained by unweighted Euclidean projection of the
raw cross-validated oracle eigenvalues `xi` onto `isotoneCone lam`. -/
def isotonicCleanedEigenvalues {N : ℕ} (lam xi : Fin N → ℝ) : Fin N → ℝ :=
  isotoneLSE lam (fun _ ↦ 1) xi
/-- Definitional formula for `isotonicCleanedEigenvalues`. -/
theorem isotonicCleanedEigenvalues_def {N : ℕ} (lam xi : Fin N → ℝ) :
    isotonicCleanedEigenvalues lam xi = isotoneLSE lam (fun _ ↦ 1) xi := by
  rw [isotonicCleanedEigenvalues]
/-- Coordinatewise evaluation of `isotonicCleanedEigenvalues`. -/
@[simp, grind =] theorem isotonicCleanedEigenvalues_apply {N : ℕ} (lam xi : Fin N → ℝ)
    (i : Fin N) : isotonicCleanedEigenvalues lam xi i = isotoneLSE lam (fun _ ↦ 1) xi i := by
  rw [isotonicCleanedEigenvalues_def]

/-- `isotonicCleanedEigenvalues lam xi` belongs to `ProbabilityTheory.isotoneCone lam`. -/
theorem isotonicCleanedEigenvalues_mem_isotoneCone {N : ℕ} (lam xi : Fin N → ℝ) :
    isotonicCleanedEigenvalues lam xi ∈ isotoneCone lam :=
  isotoneLSE_mem_isotoneCone lam (fun _ ↦ 1) xi

/-- Order-preservation property of `isotonicCleanedEigenvalues`. -/
theorem isotonicCleanedEigenvalues_mono {N : ℕ} (lam xi : Fin N → ℝ) {i j : Fin N}
    (hij : lam i ≤ lam j) :
    isotonicCleanedEigenvalues lam xi i ≤ isotonicCleanedEigenvalues lam xi j :=
  isotonicCleanedEigenvalues_mem_isotoneCone lam xi hij

/-- Unique unweighted least-squares optimality of `isotonicCleanedEigenvalues lam xi` over
`isotoneCone lam`. -/
theorem eq_isotonicCleanedEigenvalues_iff_isMinOn {N : ℕ} {lam xi f : Fin N → ℝ} :
    f = isotonicCleanedEigenvalues lam xi ↔ f ∈ isotoneCone lam ∧
      IsMinOn (fun g : Fin N → ℝ ↦ ∑ i, (xi i - g i) ^ 2) (isotoneCone lam) f := by
  have hloss : (fun g : Fin N → ℝ ↦ ∑ i, (xi i - g i) ^ 2) = weightedSqLoss (fun _ ↦ 1) xi := by
    ext g; simp [weightedSqLoss_def]
  rw [isotonicCleanedEigenvalues_def, eq_isotoneLSE_iff_isMinOn (fun _ ↦ one_pos), hloss]

/-- Unweighted least-squares optimality inequality for `isotonicCleanedEigenvalues lam xi`. -/
theorem sum_sub_isotonicCleanedEigenvalues_sq_le {N : ℕ} {lam xi g : Fin N → ℝ}
    (hg : g ∈ isotoneCone lam) : ∑ i : Fin N, (xi i - isotonicCleanedEigenvalues lam xi i) ^ 2 ≤
      ∑ i : Fin N, (xi i - g i) ^ 2 :=
  ((eq_isotonicCleanedEigenvalues_iff_isMinOn (lam := lam) (xi := xi)).mp rfl).2 hg

/-- Trace preservation under isotonic cleaning: `∑ i, isotonicCleanedEigenvalues lam xi i =`
`∑ i, xi i`. -/
@[grind =] theorem sum_isotonicCleanedEigenvalues {N : ℕ} (lam xi : Fin N → ℝ) :
    ∑ i : Fin N, isotonicCleanedEigenvalues lam xi i = ∑ i : Fin N, xi i := by
  have h := sum_mul_antitoneLSE_eq (x := OrderDual.toDual ∘ lam) (fun _ ↦ one_pos) xi
  simp only [isotonicCleanedEigenvalues_apply]
  simpa only [one_mul, ← isotoneLSE_eq_antitoneLSE_toDual] using h

/-- Nonnegativity preservation under isotonic cleaning. -/
theorem isotonicCleanedEigenvalues_nonneg {N : ℕ} {lam xi : Fin N → ℝ}
    (hxi : ∀ k, 0 ≤ xi k) (i : Fin N) : 0 ≤ isotonicCleanedEigenvalues lam xi i := by
  rw [isotonicCleanedEigenvalues_apply, isotoneLSE_eq_antitoneLSE_toDual]
  exact le_antitoneLSE_of_forall_le (fun _ ↦ one_pos) hxi i

/-! ### Frobenius ratio for covariance shrinkage evaluation -/

/-- Frobenius error ratio comparing a candidate covariance estimator `Ξ` against the sample
covariance estimator `E` relative to the population covariance matrix `C`:
$\mathcal{F}(\Xi, E, C) = \frac{\mathrm{Tr}\,((\Xi - C)^2)}{\mathrm{Tr}\,((E - C)^2)}$. -/
def frobeniusRatio {N : ℕ} (Ξ E C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ((Ξ - C) ^ 2).trace / ((E - C) ^ 2).trace
/-- Definitional formula for `frobeniusRatio`. -/
theorem frobeniusRatio_def {N : ℕ} (Ξ E C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusRatio Ξ E C = ((Ξ - C) ^ 2).trace / ((E - C) ^ 2).trace := by rw [frobeniusRatio]
/-- Pointwise evaluation of `frobeniusRatio`. -/
@[simp, grind =] theorem frobeniusRatio_apply {N : ℕ} (Ξ E C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusRatio Ξ E C = ((Ξ - C) ^ 2).trace / ((E - C) ^ 2).trace := frobeniusRatio_def Ξ E C

/-- `frobeniusRatio C E C = 0` when the estimator equals the true covariance matrix `C`. -/
@[grind =] theorem frobeniusRatio_self_left {N : ℕ} (E C : Matrix (Fin N) (Fin N) ℝ) :
    frobeniusRatio C E C = 0 := by simp

/-- `frobeniusRatio E E C = 1` whenever `((E - C) ^ 2).trace ≠ 0`. -/
theorem frobeniusRatio_self_mid {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ}
    (h : ((E - C) ^ 2).trace ≠ 0) : frobeniusRatio E E C = 1 := by
  rw [frobeniusRatio_def, div_self h]

/-- Entrywise sum-of-squares formula `((A - B) ^ 2).trace = ∑ i, ∑ j, (A i j - B i j) ^ 2`. -/
theorem trace_sub_sq_eq_sum_sq {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ((A - B) ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, (A i j - B i j) ^ 2 := by
  rw [sq, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(hA.sub hB).apply i j]; simp [sq]

/-- Nonnegativity `0 ≤ ((A - B) ^ 2).trace` for real symmetric matrices `A, B`. -/
theorem trace_sub_sq_nonneg {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : 0 ≤ ((A - B) ^ 2).trace := by
  rw [trace_sub_sq_eq_sum_sq hA hB]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For real symmetric matrices `E` and `C`, `0 < ((E - C) ^ 2).trace` holds iff `E ≠ C`. -/
theorem trace_sub_sq_pos_iff_ne {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsSymm) (hC : C.IsSymm) : 0 < ((E - C) ^ 2).trace ↔ E ≠ C := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hEC ↦ hne (by simp [hEC]), fun hEC ↦ ⟨trace_sub_sq_nonneg hE hC, ?_⟩⟩
  intro hz; apply hEC; rw [trace_sub_sq_eq_sum_sq hE hC] at hz
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hz.symm
  ext i j; linarith [sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (h0 i (Finset.mem_univ i)) j (Finset.mem_univ j)]

/-- Nonnegativity `0 ≤ frobeniusRatio Ξ E C` for real symmetric matrices `Ξ, E, C`. -/
theorem frobeniusRatio_nonneg {N : ℕ} {Ξ E C : Matrix (Fin N) (Fin N) ℝ}
    (hΞ : Ξ.IsSymm) (hE : E.IsSymm) (hC : C.IsSymm) : 0 ≤ frobeniusRatio Ξ E C :=
  div_nonneg (trace_sub_sq_nonneg hΞ hC) (trace_sub_sq_nonneg hE hC)

/-- Ordering characterization: when `E, C` are real symmetric with `E ≠ C`,
`frobeniusRatio Ξ₁ E C < frobeniusRatio Ξ₂ E C` iff `((Ξ₁ - C) ^ 2).trace < ((Ξ₂ - C) ^ 2).trace`.
-/
theorem frobeniusRatio_lt_iff {N : ℕ} {Ξ₁ Ξ₂ E C : Matrix (Fin N) (Fin N) ℝ}
    (hE : E.IsSymm) (hC : C.IsSymm) (hEC : E ≠ C) :
    frobeniusRatio Ξ₁ E C < frobeniusRatio Ξ₂ E C ↔
      ((Ξ₁ - C) ^ 2).trace < ((Ξ₂ - C) ^ 2).trace :=
  div_lt_div_iff_of_pos_right ((trace_sub_sq_pos_iff_ne hE hC).mpr hEC)

end Papers.arxiv_2107_01352
end
end
