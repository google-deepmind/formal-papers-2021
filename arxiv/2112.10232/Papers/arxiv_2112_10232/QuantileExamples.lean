module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Direct and
   approximately valid probabilistic inference on a class of statistical functionals",
   arXiv:2112.10232 (v2), https://arxiv.org/abs/2112.10232, DOI:
   https://doi.org/10.1016/j.ijar.2022.09.011. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2112_10232.BootstrapDefs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation

/-!
# Generalized Inferential Model Examples: Quantiles, Spatial Median, and Quantile Regression

Formalizes Section 4 (`\label{S:Examples}`, L502–660) of `arXiv:2112.10232v2` under standard Lean
axioms across univariate quantiles, the multivariate spatial median, and linear quantile regression.

## Main declarations & source correspondence

- `Revision1.tex` `\label{SS:quantiles}` (L525–552): `univariateQuantileLoss`, `medianAbsLoss`,
  `isPopulationRiskMinimizer_univariateQuantileLoss`,
  `isEmpiricalRiskMinimizer_univariateQuantileLoss_half_iff`,
  `oracleContour_univariateQuantileLoss_half`, `bootContour_univariateQuantileLoss_half`,
  `mcBootContour_univariateQuantileLoss_half`.
- `Revision1.tex` `\label{SS:mult.median}` (L583–600): `spatialMedianLoss`, `spatialMedianPsi`,
  `spatialMedianPsiCoord`, `isPopulationRiskMinimizer_spatialMedianLoss_iff_isPopulationZTarget`,
  `isPopulationRiskMinimizer_spatialMedianLoss_of_reflection_symm`.
- `Revision1.tex` `\label{ss:quantile}` (L627–641): `quantileRegLoss`,
  `isPopulationRiskMinimizer_quantileRegLoss`, `linearQuantileFeature`,
  `marginalOracleUpperProb_linearQuantileFeature`, `marginalBootUpperProb_linearQuantileFeature`,
  `mem_plausibilityRegion_marginalBootContour_linearQuantileFeature`,
  `quantileRegLoss_twoDim_nonvacuity`.
-/

public section

namespace Papers.arxiv_2112_10232

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

/-- Pinball / check loss $\rho_\tau(u) = u (\tau - \mathbf{1}\{u < 0\})$. -/
noncomputable def quantileLoss (τ u : ℝ) : ℝ :=
  if u < 0 then (τ - 1) * u else τ * u

lemma quantileLoss_of_nonpos (τ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    quantileLoss τ u = (τ - 1) * u := by
  rw [quantileLoss]
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · simp [hlt]

lemma quantileLoss_of_pos (τ : ℝ) {u : ℝ} (hu : 0 < u) :
    quantileLoss τ u = τ * u := by
  rw [quantileLoss, ite_eq_right (not_lt.mpr hu.le)]

lemma quantileLoss_zero (τ : ℝ) : quantileLoss τ 0 = 0 := by
  simp [quantileLoss]

lemma quantileLoss_eq_max (τ u : ℝ) :
    quantileLoss τ u = max (τ * u) ((τ - 1) * u) := by
  rw [quantileLoss]
  split_ifs with h
  · rw [max_eq_right]; nlinarith
  · rw [max_eq_left]; nlinarith [not_lt.mp h]

private lemma integrable_quantileLoss_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (τ ϑ : ℝ) :
    Integrable (fun ω ↦ quantileLoss τ (f ω - ϑ)) P := by
  have hsub : Integrable (fun ω ↦ f ω - ϑ) P := hf.sub (integrable_const ϑ)
  have h1 : Integrable (fun ω ↦ τ * (f ω - ϑ)) P := hsub.const_mul τ
  have h2 : Integrable (fun ω ↦ (τ - 1) * (f ω - ϑ)) P := hsub.const_mul (τ - 1)
  exact (h1.sup h2).congr (ae_of_all P fun ω ↦ (quantileLoss_eq_max τ (f ω - ϑ)).symm)

lemma integrable_quantileLoss_sub {P : Measure ℝ} [IsFiniteMeasure P]
    (hZ : Integrable id P) (τ ϑ : ℝ) :
    Integrable (fun z ↦ quantileLoss τ (z - ϑ)) P :=
  integrable_quantileLoss_comp hZ τ ϑ

private lemma quantileLoss_sub_ge_subgradient_aux (τ c c' y : ℝ) :
    max (c' - c) 0 * ((Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) y - τ) +
      max (c - c') 0 * (τ - (Set.Iio c).indicator (fun _ ↦ (1 : ℝ)) y) ≤
      quantileLoss τ (y - c') - quantileLoss τ (y - c) := by
  rw [quantileLoss_eq_max τ (y - c')]
  rcases le_or_gt c c' with hcc' | hc'c
  · rw [max_eq_left (sub_nonneg.mpr hcc'), max_eq_right (sub_nonpos.mpr hcc'), zero_mul, add_zero]
    rcases le_or_gt y c with hyc | hyc
    · rw [Set.indicator_of_mem (s := Set.Iic c) hyc,
        quantileLoss_of_nonpos τ (sub_nonpos.mpr hyc)]
      linarith [le_max_right (τ * (y - c')) ((τ - 1) * (y - c'))]
    · rw [Set.indicator_of_notMem (s := Set.Iic c) (not_le.mpr hyc),
        quantileLoss_of_pos τ (sub_pos.mpr hyc)]
      linarith [le_max_left (τ * (y - c')) ((τ - 1) * (y - c'))]
  · rw [max_eq_right (sub_nonpos.mpr hc'c.le), max_eq_left (sub_nonneg.mpr hc'c.le), zero_mul,
      zero_add]
    rcases lt_or_ge y c with hyc | hyc
    · rw [Set.indicator_of_mem (s := Set.Iio c) hyc,
        quantileLoss_of_nonpos τ (sub_nonpos.mpr hyc.le)]
      linarith [le_max_right (τ * (y - c')) ((τ - 1) * (y - c'))]
    · rw [Set.indicator_of_notMem (s := Set.Iio c) (not_lt.mpr hyc)]
      have h0 : quantileLoss τ (y - c) = τ * (y - c) := by
        rcases eq_or_lt_of_le hyc with rfl | hgt
        · rw [sub_self, quantileLoss_zero, mul_zero]
        · exact quantileLoss_of_pos τ (sub_pos.mpr hgt)
      rw [h0]; linarith [le_max_left (τ * (y - c')) ((τ - 1) * (y - c'))]

lemma integral_quantileLoss_sub_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hZ : Integrable id P) {τ θ : ℝ}
    (hleft : P.real (Set.Iio θ) ≤ τ) (hright : τ ≤ P.real (Set.Iic θ)) (ϑ : ℝ) :
    ∫ z, quantileLoss τ (z - θ) ∂P ≤ ∫ z, quantileLoss τ (z - ϑ) ∂P := by
  have hint_θ := integrable_quantileLoss_sub hZ τ θ
  have hint_ϑ := integrable_quantileLoss_sub hZ τ ϑ
  have hIic_int : Integrable ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hIio_int : Integrable ((Set.Iio θ).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have h1_int :
      Integrable (fun z ↦ max (ϑ - θ) 0 * ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ)) z - τ)) P :=
    (hIic_int.sub (integrable_const τ)).const_mul _
  have h2_int :
      Integrable (fun z ↦ max (θ - ϑ) 0 * (τ - (Set.Iio θ).indicator (fun _ ↦ (1 : ℝ)) z)) P :=
    ((integrable_const τ).sub hIio_int).const_mul _
  have hle := integral_mono (h1_int.add h2_int) (hint_ϑ.sub hint_θ) fun z ↦
    quantileLoss_sub_ge_subgradient_aux τ θ ϑ z
  have hint_1 : ∫ z, max (ϑ - θ) 0 * ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ)) z - τ) ∂P =
      max (ϑ - θ) 0 * (P.real (Set.Iic θ) - τ) := by
    rw [integral_const_mul, integral_sub hIic_int (integrable_const τ),
      integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_2 : ∫ z, max (θ - ϑ) 0 * (τ - (Set.Iio θ).indicator (fun _ ↦ (1 : ℝ)) z) ∂P =
      max (θ - ϑ) 0 * (τ - P.real (Set.Iio θ)) := by
    rw [integral_const_mul, integral_sub (integrable_const τ) hIio_int,
      integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hnn : 0 ≤ ∫ z, (max (ϑ - θ) 0 * ((Set.Iic θ).indicator (fun _ ↦ (1 : ℝ)) z - τ) +
      max (θ - ϑ) 0 * (τ - (Set.Iio θ).indicator (fun _ ↦ (1 : ℝ)) z)) ∂P := by
    rw [integral_add h1_int h2_int, hint_1, hint_2]
    exact add_nonneg (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hright))
      (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hleft))
  have hle' := hnn.trans hle
  simp only [Pi.sub_apply] at hle'
  rw [integral_sub hint_ϑ hint_θ] at hle'
  linarith

lemma integral_quantileLoss_sub_quantile_le {P : Measure ℝ} [IsProbabilityMeasure P]
    (hZ : Integrable id P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ϑ : ℝ) :
    ∫ z, quantileLoss τ (z - P.quantile τ) ∂(P.map id) ≤
      ∫ z, quantileLoss τ (z - ϑ) ∂(P.map id) := by
  rw [Measure.map_id]
  have hright : τ ≤ P.real (Set.Iic (P.quantile τ)) := by
    rw [← cdf_eq_real]
    exact (Measure.quantile_le_iff P hτ0 hτ1).mp le_rfl
  have hleft : P.real (Set.Iio (P.quantile τ)) ≤ τ := by
    have hU : Set.Iio (P.quantile τ) =
        ⋃ n : ℕ, Set.Iic (P.quantile τ - ((n : ℝ) + 1)⁻¹) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith [show ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) + 1) from (one_div _).symm]⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hmono : Monotone (fun n : ℕ ↦ Set.Iic (P.quantile τ - ((n : ℝ) + 1)⁻¹)) := by
      intro m n hmn
      refine Set.Iic_subset_Iic.mpr (sub_le_sub_left ?_ _)
      gcongr
    have hbound (n : ℕ) : P (Set.Iic (P.quantile τ - ((n : ℝ) + 1)⁻¹)) ≤ ENNReal.ofReal τ := by
      have hlt : P.quantile τ - ((n : ℝ) + 1)⁻¹ < P.quantile τ :=
        sub_lt_self _ (by positivity)
      have hcdf_lt : cdf P (P.quantile τ - ((n : ℝ) + 1)⁻¹) < τ := by
        by_contra! hge
        exact hlt.not_ge ((Measure.quantile_le_iff P hτ0 hτ1).mpr hge)
      rw [cdf_eq_real, Measure.real] at hcdf_lt
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hτ0.le).mpr hcdf_lt.le
    rw [Measure.real, hU, hmono.measure_iUnion]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hbound)).trans_eq
      (ENNReal.toReal_ofReal hτ0.le)
  exact integral_quantileLoss_sub_le hZ hleft hright ϑ

/-! ### Section 4.1: Univariate quantiles and median reduction -/

/-- Univariate $\tau$-quantile loss $\ell_\vartheta(z) = \frac{1}{2}\{(|z - \vartheta| - z) +
(1 - 2\tau)\vartheta\}$. -/
noncomputable def univariateQuantileLoss (τ ϑ z : ℝ) : ℝ :=
  (1 / 2) * ((|z - ϑ| - z) + (1 - 2 * τ) * ϑ)
lemma univariateQuantileLoss_def (τ ϑ : ℝ) :
    univariateQuantileLoss τ ϑ = fun z ↦ (1 / 2) * ((|z - ϑ| - z) + (1 - 2 * τ) * ϑ) := by rfl
@[simp, grind =] lemma univariateQuantileLoss_apply (τ ϑ z : ℝ) :
    univariateQuantileLoss τ ϑ z = (1 / 2) * ((|z - ϑ| - z) + (1 - 2 * τ) * ϑ) := by rfl

/-- Median absolute-deviation loss $\ell_\vartheta(z) = |z - \vartheta|$ on $\mathbb{R}$. -/
noncomputable def medianAbsLoss (ϑ z : ℝ) : ℝ := |z - ϑ|
lemma medianAbsLoss_def (ϑ : ℝ) : medianAbsLoss ϑ = fun z ↦ |z - ϑ| := by rfl
@[simp, grind =] lemma medianAbsLoss_apply (ϑ z : ℝ) : medianAbsLoss ϑ z = |z - ϑ| := by rfl

/-- Exact bridge $\ell_\vartheta(z) = \rho_\tau(z - \vartheta) - \tau z$ to `quantileLoss`. -/
theorem univariateQuantileLoss_eq_quantileLoss (τ ϑ z : ℝ) :
    univariateQuantileLoss τ ϑ z = quantileLoss τ (z - ϑ) - τ * z := by
  rw [univariateQuantileLoss_apply]
  rcases le_or_gt (z - ϑ) 0 with h | h
  · rw [abs_of_nonpos h, quantileLoss_of_nonpos τ h]; ring
  · rw [abs_of_pos h, quantileLoss_of_pos τ h]; ring

/-- At $\tau = 1/2$, `univariateQuantileLoss` equals $\frac{1}{2}|z - \vartheta| - \frac{1}{2}z$. -/
theorem univariateQuantileLoss_half (ϑ z : ℝ) :
    univariateQuantileLoss (1 / 2) ϑ z = (1 / 2) * medianAbsLoss ϑ z - (1 / 2) * z := by
  rw [univariateQuantileLoss_apply, medianAbsLoss_apply]; ring

/-- Under finite first moment, `univariateQuantileLoss` is $P$-integrable. -/
theorem integrable_univariateQuantileLoss {P : Measure ℝ} [IsFiniteMeasure P]
    (hZ : Integrable id P) (τ ϑ : ℝ) : Integrable (univariateQuantileLoss τ ϑ) P := by
  rw [show univariateQuantileLoss τ ϑ = fun z ↦ quantileLoss τ (z - ϑ) - τ * z from
    funext (univariateQuantileLoss_eq_quantileLoss τ ϑ)]
  exact (integrable_quantileLoss_sub hZ τ ϑ).sub (hZ.const_mul τ)

/-- Population risk decomposition $R_P(\vartheta) = \int \rho_\tau(z - \vartheta)\, P(dz) -
\tau \int z\, P(dz)$ under finite first moment. -/
theorem populationRisk_univariateQuantileLoss {P : Measure ℝ} [IsFiniteMeasure P]
    (hZ : Integrable id P) (τ ϑ : ℝ) : populationRisk P (univariateQuantileLoss τ) ϑ =
      (∫ z, quantileLoss τ (z - ϑ) ∂P) - τ * ∫ z, z ∂P := by
  have hint : Integrable (fun z ↦ quantileLoss τ (z - ϑ)) P :=
    integrable_quantileLoss_sub hZ τ ϑ
  have hlin : Integrable (fun z ↦ τ * z) P := hZ.const_mul τ
  rw [populationRisk_apply]; simp_rw [univariateQuantileLoss_eq_quantileLoss]
  rw [integral_sub hint hlin, integral_const_mul]

/-- Any $\theta \in \mathbb{R}$ with $P(-\infty, \theta) \le \tau \le P(-\infty, \theta]$ minimizes
population risk for `univariateQuantileLoss τ`. -/
theorem isPopulationRiskMinimizer_univariateQuantileLoss {P : Measure ℝ} [IsProbabilityMeasure P]
    (hZ : Integrable id P) {τ θ : ℝ}
    (hleft : P.real (Set.Iio θ) ≤ τ) (hright : τ ≤ P.real (Set.Iic θ)) :
    IsPopulationRiskMinimizer P (univariateQuantileLoss τ) θ := by
  rw [isPopulationRiskMinimizer_iff]; refine ⟨integrable_univariateQuantileLoss hZ τ, fun ϑ ↦ ?_⟩
  rw [populationRisk_univariateQuantileLoss hZ τ θ, populationRisk_univariateQuantileLoss hZ τ ϑ]
  exact sub_le_sub_right (integral_quantileLoss_sub_le hZ hleft hright ϑ) _

/-- Any CDF root $F_P(\theta) = \tau$ minimizes population risk under finite first moment. -/
theorem isPopulationRiskMinimizer_univariateQuantileLoss_of_cdf_eq {P : Measure ℝ}
    [IsProbabilityMeasure P] (hZ : Integrable id P) {τ θ : ℝ} (hcdf : cdf P θ = τ) :
    IsPopulationRiskMinimizer P (univariateQuantileLoss τ) θ := by
  have hIic : P.real (Set.Iic θ) = τ := by rwa [← cdf_eq_real P θ]
  exact isPopulationRiskMinimizer_univariateQuantileLoss hZ
    ((measureReal_mono Set.Iio_subset_Iic_self).trans_eq hIic) hIic.symm.le

/-- For $\tau \in (0, 1)$, `P.quantile τ` minimizes risk for `univariateQuantileLoss τ`. -/
theorem isPopulationRiskMinimizer_univariateQuantileLoss_quantile {P : Measure ℝ}
    [IsProbabilityMeasure P] (hZ : Integrable id P) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsPopulationRiskMinimizer P (univariateQuantileLoss τ) (P.quantile τ) := by
  rw [isPopulationRiskMinimizer_iff]; refine ⟨integrable_univariateQuantileLoss hZ τ, fun ϑ ↦ ?_⟩
  rw [populationRisk_univariateQuantileLoss hZ τ (P.quantile τ),
    populationRisk_univariateQuantileLoss hZ τ ϑ]
  have hmin := integral_quantileLoss_sub_quantile_le hZ hτ.1 hτ.2 ϑ
  rw [Measure.map_id] at hmin; exact sub_le_sub_right hmin _

/-- Empirical risk under `univariateQuantileLoss (1 / 2)` equals half that under `medianAbsLoss`
minus half the sample mean. -/
theorem empiricalRisk_univariateQuantileLoss_half {n : ℕ} (z : Fin n → ℝ) (ϑ : ℝ) :
    empiricalRisk (univariateQuantileLoss (1 / 2)) z ϑ =
      (1 / 2) * empiricalRisk medianAbsLoss z ϑ - (1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) := by
  rw [empiricalRisk_apply, empiricalRisk_apply]
  simp_rw [univariateQuantileLoss_half, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Empirical risk minimizers for `univariateQuantileLoss (1 / 2)` coincide with `medianAbsLoss`. -/
theorem isEmpiricalRiskMinimizer_univariateQuantileLoss_half_iff {n : ℕ}
    (z : Fin n → ℝ) (θ_hat : ℝ) :
    IsEmpiricalRiskMinimizer (univariateQuantileLoss (1 / 2)) z θ_hat ↔
      IsEmpiricalRiskMinimizer medianAbsLoss z θ_hat := by
  simp only [isEmpiricalRiskMinimizer_iff, empiricalRisk_univariateQuantileLoss_half]
  exact ⟨fun h ϑ ↦ by linarith [h ϑ], fun h ϑ ↦ by linarith [h ϑ]⟩

/-- `mDiscrepancy` under `univariateQuantileLoss (1 / 2)` equals half that under `medianAbsLoss`. -/
theorem mDiscrepancy_univariateQuantileLoss_half {n : ℕ}
    (θ_hat : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) (ϑ : ℝ) :
    mDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat z ϑ =
      (1 / 2) * mDiscrepancy medianAbsLoss θ_hat z ϑ := by
  rw [mDiscrepancy_apply, mDiscrepancy_apply,
    empiricalRisk_univariateQuantileLoss_half, empiricalRisk_univariateQuantileLoss_half]; ring

/-- Bootstrap risk under `univariateQuantileLoss (1 / 2)` equals half that under `medianAbsLoss`
minus half the weighted sample average. -/
theorem bootRisk_univariateQuantileLoss_half {n : ℕ} (z : Fin n → ℝ) (ξ : Fin n → ℕ) (ϑ : ℝ) :
    bootRisk (univariateQuantileLoss (1 / 2)) z ξ ϑ = (1 / 2) * bootRisk medianAbsLoss z ξ ϑ -
      (1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (ξ i : ℝ) * z i) := by
  rw [bootRisk_apply, bootRisk_apply]
  have hterm : ∀ i : Fin n, (ξ i : ℝ) * univariateQuantileLoss (1 / 2) ϑ (z i) =
      (1 / 2) * ((ξ i : ℝ) * medianAbsLoss ϑ (z i)) - (1 / 2) * ((ξ i : ℝ) * z i) := fun i ↦ by
    rw [univariateQuantileLoss_half]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- `bootMDiscrepancy` under `univariateQuantileLoss (1 / 2)` equals half that under
`medianAbsLoss`. -/
theorem bootMDiscrepancy_univariateQuantileLoss_half {n : ℕ} (θ_hat : (Fin n → ℝ) → ℝ)
    (θ_hat_boot : (Fin n → ℝ) → (Fin n → ℕ) → ℝ) (z : Fin n → ℝ) (ξ : Fin n → ℕ) :
    bootMDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat θ_hat_boot z ξ =
      (1 / 2) * bootMDiscrepancy medianAbsLoss θ_hat θ_hat_boot z ξ := by
  rw [bootMDiscrepancy_apply, bootMDiscrepancy_apply,
    bootRisk_univariateQuantileLoss_half, bootRisk_univariateQuantileLoss_half]; ring

private lemma aemeasurable_mDiscrepancy_medianAbsLoss {n : ℕ} {P : Measure ℝ}
    {θ_hat : (Fin n → ℝ) → ℝ} (hθ_hat : AEMeasurable θ_hat (sampleLaw P n)) (θ : ℝ) :
    AEMeasurable (fun z ↦ mDiscrepancy medianAbsLoss θ_hat z θ) (sampleLaw P n) := by
  simp_rw [mDiscrepancy_apply, empiricalRisk_apply, medianAbsLoss_apply]
  exact (aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    continuous_abs.measurable.comp_aemeasurable
      ((measurable_pi_apply i).aemeasurable.sub aemeasurable_const))).sub
    (aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      continuous_abs.measurable.comp_aemeasurable
        ((measurable_pi_apply i).aemeasurable.sub hθ_hat)))

/-- `oracleContour` under `univariateQuantileLoss (1 / 2)` equals that under `medianAbsLoss`. -/
theorem oracleContour_univariateQuantileLoss_half {n : ℕ} (P : Measure ℝ) [IsProbabilityMeasure P]
    {θ_hat : (Fin n → ℝ) → ℝ} (hθ_hat : AEMeasurable θ_hat (sampleLaw P n))
    (θ : ℝ) (z : Fin n → ℝ) (ϑ : ℝ) :
    oracleContour P (mDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat) θ z ϑ =
      oracleContour P (mDiscrepancy medianAbsLoss θ_hat) θ z ϑ := by
  have hm2 := aemeasurable_mDiscrepancy_medianAbsLoss hθ_hat θ
  have hm1 : AEMeasurable
      (fun w ↦ mDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat w θ) (sampleLaw P n) := by
    simp_rw [mDiscrepancy_univariateQuantileLoss_half]; exact hm2.const_mul (1 / 2)
  have := isProbabilityMeasure_pivotLaw P hm1; have := isProbabilityMeasure_pivotLaw P hm2
  rw [oracleContour_apply, oracleContour_apply, pivotCdf_def, pivotCdf_def, cdf_eq_real,
    cdf_eq_real, pivotLaw_def, pivotLaw_def,
    map_measureReal_apply_of_aemeasurable hm1 measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hm2 measurableSet_Iic]
  congr 2; ext w; simp only [mem_preimage, mem_Iic, mDiscrepancy_univariateQuantileLoss_half]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `bootContour` under `univariateQuantileLoss (1 / 2)` equals that under `medianAbsLoss`. -/
theorem bootContour_univariateQuantileLoss_half {n : ℕ} [NeZero n] (θ_hat : (Fin n → ℝ) → ℝ)
    (θ_hat_boot : (Fin n → ℝ) → (Fin n → ℕ) → ℝ) (z : Fin n → ℝ) (ϑ : ℝ) :
    bootContour (mDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat)
        (bootMDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat θ_hat_boot) z ϑ =
      bootContour (mDiscrepancy medianAbsLoss θ_hat)
        (bootMDiscrepancy medianAbsLoss θ_hat θ_hat_boot) z ϑ := by
  rw [bootContour_eq_measureReal_gt, bootContour_eq_measureReal_gt]; congr 2; ext ξ
  simp only [mDiscrepancy_univariateQuantileLoss_half, bootMDiscrepancy_univariateQuantileLoss_half]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- `mcBootContour` under `univariateQuantileLoss (1 / 2)` equals that under `medianAbsLoss`. -/
theorem mcBootContour_univariateQuantileLoss_half {n B : ℕ} (θ_hat : (Fin n → ℝ) → ℝ)
    (θ_hat_boot : (Fin n → ℝ) → (Fin n → ℕ) → ℝ) (z : Fin n → ℝ) (ξ : Fin B → Fin n → ℕ) (ϑ : ℝ) :
    mcBootContour (mDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat)
        (bootMDiscrepancy (univariateQuantileLoss (1 / 2)) θ_hat θ_hat_boot) z ξ ϑ =
      mcBootContour (mDiscrepancy medianAbsLoss θ_hat)
        (bootMDiscrepancy medianAbsLoss θ_hat θ_hat_boot) z ξ ϑ := by
  rw [mcBootContour_apply, mcBootContour_apply]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hiff : (1 / 2 : ℝ) * mDiscrepancy medianAbsLoss θ_hat z ϑ <
      (1 / 2) * bootMDiscrepancy medianAbsLoss θ_hat θ_hat_boot z (ξ b) ↔
      mDiscrepancy medianAbsLoss θ_hat z ϑ <
        bootMDiscrepancy medianAbsLoss θ_hat θ_hat_boot z (ξ b) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [mDiscrepancy_univariateQuantileLoss_half, bootMDiscrepancy_univariateQuantileLoss_half,
    hiff]

/-! ### Section 4.2: Multivariate spatial median and M/Z equivalence -/

/-- Kemperman's spatial median loss $\ell_\vartheta(z) = \|z - \vartheta\|_2 - \|z\|_2$ on
`EuclideanSpace ℝ (Fin q)`. -/
noncomputable def spatialMedianLoss {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) : ℝ := ‖z - ϑ‖ - ‖z‖
lemma spatialMedianLoss_def {q : ℕ} (ϑ : EuclideanSpace ℝ (Fin q)) :
    spatialMedianLoss ϑ = fun z ↦ ‖z - ϑ‖ - ‖z‖ := by rfl
@[simp, grind =] lemma spatialMedianLoss_apply {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) :
    spatialMedianLoss ϑ z = ‖z - ϑ‖ - ‖z‖ := by rfl

/-- Uniform envelope $|\ell_\vartheta(z)| \le \|\vartheta\|_2$ for `spatialMedianLoss`. -/
theorem abs_spatialMedianLoss_le {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) :
    |spatialMedianLoss ϑ z| ≤ ‖ϑ‖ := by
  rw [spatialMedianLoss_apply]; exact (abs_norm_sub_norm_le (z - ϑ) z).trans_eq (by simp)

private lemma continuous_spatialMedianLoss_right {q : ℕ} (ϑ : EuclideanSpace ℝ (Fin q)) :
    Continuous (spatialMedianLoss ϑ) := by
  rw [spatialMedianLoss_def]; exact (continuous_id.sub continuous_const).norm.sub continuous_norm

/-- `spatialMedianLoss ϑ` is integrable under every finite Borel measure without moment bounds. -/
theorem integrable_spatialMedianLoss {q : ℕ} (P : Measure (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure P] (ϑ : EuclideanSpace ℝ (Fin q)) : Integrable (spatialMedianLoss ϑ) P :=
  Integrable.of_bound (continuous_spatialMedianLoss_right ϑ).measurable.aestronglyMeasurable ‖ϑ‖
    (ae_of_all P fun z ↦ by simpa only [Real.norm_eq_abs] using abs_spatialMedianLoss_le ϑ z)

/-- For every fixed $z$, $\vartheta \mapsto \ell_\vartheta(z)$ is convex on
`EuclideanSpace ℝ (Fin q)`. -/
theorem convexOn_spatialMedianLoss {q : ℕ} (z : EuclideanSpace ℝ (Fin q)) :
    ConvexOn ℝ Set.univ (fun ϑ ↦ spatialMedianLoss ϑ z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [spatialMedianLoss_apply, smul_eq_mul]
  have hdecomp : z - (a • x + b • y) = a • (z - x) + b • (z - y) := by
    rw [show z - (a • x + b • y) = (a + b) • z - (a • x + b • y) by rw [hab, one_smul],
      add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖z - (a • x + b • y)‖ ≤ a * ‖z - x‖ + b * ‖z - y‖ := by
    rw [hdecomp]; exact (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  linarith [show ‖z‖ = (a + b) * ‖z‖ by rw [hab, one_mul]]

/-- Spatial median vector estimating function $\psi_\vartheta(z) = \|z - \vartheta\|_2^{-1}
(z - \vartheta)$. -/
noncomputable def spatialMedianPsi {q : ℕ}
    (ϑ z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) := ‖z - ϑ‖⁻¹ • (z - ϑ)
lemma spatialMedianPsi_def {q : ℕ} (ϑ : EuclideanSpace ℝ (Fin q)) :
    spatialMedianPsi ϑ = fun z ↦ ‖z - ϑ‖⁻¹ • (z - ϑ) := by rfl
@[simp, grind =] lemma spatialMedianPsi_apply {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) :
    spatialMedianPsi ϑ z = ‖z - ϑ‖⁻¹ • (z - ϑ) := by rfl

/-- Coordinate estimating function $\psi_\vartheta(z)_j = (z_j - \vartheta_j) /
\|z - \vartheta\|_2$. -/
noncomputable def spatialMedianPsiCoord {q : ℕ}
    (ϑ z : EuclideanSpace ℝ (Fin q)) (j : Fin q) : ℝ := (z.ofLp j - ϑ.ofLp j) / ‖z - ϑ‖
lemma spatialMedianPsiCoord_def {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) :
    spatialMedianPsiCoord ϑ z = fun j ↦ (z.ofLp j - ϑ.ofLp j) / ‖z - ϑ‖ := by rfl
@[simp, grind =] lemma spatialMedianPsiCoord_apply {q : ℕ}
    (ϑ z : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    spatialMedianPsiCoord ϑ z j = (z.ofLp j - ϑ.ofLp j) / ‖z - ϑ‖ := by rfl

/-- Coordinatewise agreement between `spatialMedianPsi` and `spatialMedianPsiCoord`. -/
theorem spatialMedianPsi_ofLp {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    (spatialMedianPsi ϑ z).ofLp j = spatialMedianPsiCoord ϑ z j := by
  rw [spatialMedianPsi_apply, spatialMedianPsiCoord_apply]; simp [div_eq_inv_mul]

/-- Global unit-ball bound $\|\psi_\vartheta(z)\|_2 \le 1$ for `spatialMedianPsi`. -/
theorem norm_spatialMedianPsi_le {q : ℕ} (ϑ z : EuclideanSpace ℝ (Fin q)) :
    ‖spatialMedianPsi ϑ z‖ ≤ 1 := by
  rw [spatialMedianPsi_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : ‖z - ϑ‖ = 0 <;> simp [h]

private lemma measurable_spatialMedianPsi_right {q : ℕ} (ϑ : EuclideanSpace ℝ (Fin q)) :
    Measurable (spatialMedianPsi ϑ) := by
  rw [spatialMedianPsi_def]
  have hsub : Measurable fun z : EuclideanSpace ℝ (Fin q) ↦ z - ϑ :=
    (continuous_id.sub continuous_const).measurable
  exact hsub.norm.inv.smul hsub

/-- `spatialMedianPsi ϑ` is integrable under every finite Borel measure without moment bounds. -/
theorem integrable_spatialMedianPsi {q : ℕ} (P : Measure (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure P] (ϑ : EuclideanSpace ℝ (Fin q)) : Integrable (spatialMedianPsi ϑ) P :=
  Integrable.of_bound (measurable_spatialMedianPsi_right ϑ).aestronglyMeasurable 1
    (ae_of_all P (norm_spatialMedianPsi_le ϑ))

private lemma inner_spatialMedianPsi_le_loss_sub {q : ℕ}
    {θ ϑ z : EuclideanSpace ℝ (Fin q)} (hne : z ≠ θ) :
    ⟪θ - ϑ, spatialMedianPsi θ z⟫_ℝ ≤ spatialMedianLoss ϑ z - spatialMedianLoss θ z := by
  have hw_pos : 0 < ‖z - θ‖ := norm_sub_pos_iff.mpr hne
  rw [spatialMedianPsi_apply, spatialMedianLoss_apply, spatialMedianLoss_apply, inner_smul_right,
    show θ - ϑ = (z - ϑ) - (z - θ) by abel, inner_sub_left, real_inner_self_eq_norm_mul_norm]
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (real_inner_le_norm (z - ϑ) (z - θ)) (‖z - θ‖ * ‖z - θ‖))
    (inv_nonneg.mpr hw_pos.le)
  linarith [show ‖z - θ‖⁻¹ * (‖z - ϑ‖ * ‖z - θ‖ - ‖z - θ‖ * ‖z - θ‖) = ‖z - ϑ‖ - ‖z - θ‖ by
    field_simp [hw_pos.ne']]

private lemma tendsto_spatialMedianLoss_diffQuot {q : ℕ}
    {θ u z : EuclideanSpace ℝ (Fin q)} (hne : z ≠ θ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) *
        (spatialMedianLoss (θ + ((k : ℝ) + 1)⁻¹ • u) z - spatialMedianLoss θ z))
      atTop (𝓝 (-⟪u, spatialMedianPsi θ z⟫_ℝ)) := by
  let w : EuclideanSpace ℝ (Fin q) := z - θ
  have hw_pos : 0 < ‖w‖ := norm_sub_pos_iff.mpr hne
  have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k : ℕ ↦ (-2 * ⟪w, u⟫_ℝ + ((k : ℝ) + 1)⁻¹ * ‖u‖ ^ 2) /
      (‖w - ((k : ℝ) + 1)⁻¹ • u‖ + ‖w‖)) atTop (𝓝 (-⟪u, spatialMedianPsi θ z⟫_ℝ)) := by
    have hden_ne : ‖w - (0 : ℝ) • u‖ + ‖w‖ ≠ 0 := by simp only [zero_smul, sub_zero]; linarith
    have heq : (-2 * ⟪w, u⟫_ℝ + 0 * ‖u‖ ^ 2) / (‖w - (0 : ℝ) • u‖ + ‖w‖) =
        -⟪u, spatialMedianPsi θ z⟫_ℝ := by
      rw [spatialMedianPsi_apply, inner_smul_right, real_inner_comm u w]
      simp only [zero_mul, add_zero, zero_smul, sub_zero]
      have h2w : ‖w‖ + ‖w‖ ≠ 0 := by linarith
      dsimp only [w] at hw_pos h2w ⊢; field_simp [hw_pos.ne', h2w]; ring
    exact heq ▸ (tendsto_const_nhds.add (ht.mul_const (‖u‖ ^ 2))).div
      (((tendsto_const_nhds.sub (ht.smul_const u)).norm).add tendsto_const_nhds) hden_ne
  refine hlim.congr fun k ↦ ?_
  let c : ℝ := (k : ℝ) + 1; have hc_pos : 0 < c := by positivity
  have hden_pos : 0 < ‖w - c⁻¹ • u‖ + ‖w‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hw_pos
  symm; change c * (spatialMedianLoss (θ + c⁻¹ • u) z - spatialMedianLoss θ z) =
    (-2 * ⟪w, u⟫_ℝ + c⁻¹ * ‖u‖ ^ 2) / (‖w - c⁻¹ • u‖ + ‖w‖)
  rw [spatialMedianLoss_apply, spatialMedianLoss_apply,
    show z - (θ + c⁻¹ • u) = w - c⁻¹ • u by simp [w, sub_add_eq_sub_sub],
    show ‖w - c⁻¹ • u‖ - ‖z‖ - (‖z - θ‖ - ‖z‖) = ‖w - c⁻¹ • u‖ - ‖w‖ by dsimp only [w]; ring,
    eq_div_iff hden_pos.ne', mul_assoc,
    show (‖w - c⁻¹ • u‖ - ‖w‖) * (‖w - c⁻¹ • u‖ + ‖w‖) = ‖w - c⁻¹ • u‖ ^ 2 - ‖w‖ ^ 2 by ring,
    norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  have hc_ne : c ≠ 0 := hc_pos.ne'; field_simp [hc_ne]; ring

/-- Exact M/Z target equivalence for the multivariate spatial median under $P\{\theta\} = 0$. -/
theorem isPopulationRiskMinimizer_spatialMedianLoss_iff_isPopulationZTarget {q : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure P]
    {θ : EuclideanSpace ℝ (Fin q)} (hno_atom : P {θ} = 0) :
    IsPopulationRiskMinimizer P spatialMedianLoss θ ↔
      IsPopulationZTarget P spatialMedianPsi θ := by
  have hae_ne : ∀ᵐ z ∂P, z ≠ θ := by
    rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using hno_atom
  have hint_psi := integrable_spatialMedianPsi P θ
  rw [isPopulationRiskMinimizer_iff, isPopulationZTarget_iff]
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨hint_psi, ext_inner_left ℝ fun u ↦ ?_⟩; rw [inner_zero_right]
    suffices hle : ∀ v : EuclideanSpace ℝ (Fin q), ⟪v, populationPsi P spatialMedianPsi θ⟫_ℝ ≤ 0 by
      have hneg := hle (-u); rw [inner_neg_left] at hneg; exact le_antisymm (hle u) (by linarith)
    intro v
    let F : ℕ → EuclideanSpace ℝ (Fin q) → ℝ := fun k z ↦
      ((k : ℝ) + 1) * (spatialMedianLoss (θ + ((k : ℝ) + 1)⁻¹ • v) z - spatialMedianLoss θ z)
    have hF_meas : ∀ᶠ k in atTop, AEStronglyMeasurable (F k) P := Eventually.of_forall fun _ ↦
      (continuous_const.mul ((continuous_spatialMedianLoss_right _).sub
        (continuous_spatialMedianLoss_right θ))).measurable.aestronglyMeasurable
    have hF_bound : ∀ᶠ k in atTop, ∀ᵐ z ∂P, ‖F k z‖ ≤ ‖v‖ := by
      refine Eventually.of_forall fun k ↦ ae_of_all P fun z ↦ ?_
      let c : ℝ := (k : ℝ) + 1; have hc_pos : 0 < c := by positivity
      change ‖c * (spatialMedianLoss (θ + c⁻¹ • v) z - spatialMedianLoss θ z)‖ ≤ ‖v‖
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos, spatialMedianLoss_apply,
        spatialMedianLoss_apply, show ‖z - (θ + c⁻¹ • v)‖ - ‖z‖ - (‖z - θ‖ - ‖z‖) =
          ‖z - (θ + c⁻¹ • v)‖ - ‖z - θ‖ by ring]
      have hlip : |‖z - (θ + c⁻¹ • v)‖ - ‖z - θ‖| ≤ c⁻¹ * ‖v‖ :=
        (abs_norm_sub_norm_le _ _).trans_eq (by
          rw [show z - (θ + c⁻¹ • v) - (z - θ) = -(c⁻¹ • v) by abel, norm_neg, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)])
      exact (mul_le_mul_of_nonneg_left hlip hc_pos.le).trans_eq
        (by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul])
    have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖v‖) hF_meas hF_bound
      (integrable_const ‖v‖) (hae_ne.mono fun _ hne ↦ tendsto_spatialMedianLoss_diffQuot hne)
    have hnonneg : ∀ k : ℕ, 0 ≤ ∫ z, F k z ∂P := fun k ↦ by
      dsimp only [F]
      rw [integral_const_mul, integral_sub (integrable_spatialMedianLoss P _)
        (integrable_spatialMedianLoss P θ), ← populationRisk_apply, ← populationRisk_apply]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmin _))
    have hlim : 0 ≤ ∫ z, -⟪v, spatialMedianPsi θ z⟫_ℝ ∂P := ge_of_tendsto' htend hnonneg
    rw [integral_neg, integral_inner hint_psi v, ← populationPsi_apply] at hlim; linarith
  · rintro ⟨_, hpsi0⟩
    refine ⟨integrable_spatialMedianLoss P, fun ϑ ↦ ?_⟩
    have hint_in : Integrable (fun z ↦ ⟪θ - ϑ, spatialMedianPsi θ z⟫_ℝ) P :=
      (innerSL ℝ (θ - ϑ)).integrable_comp hint_psi
    have hint_diff : Integrable (fun z ↦ spatialMedianLoss ϑ z - spatialMedianLoss θ z) P :=
      (integrable_spatialMedianLoss P ϑ).sub (integrable_spatialMedianLoss P θ)
    have hle := integral_mono_ae hint_in hint_diff
      (hae_ne.mono fun _ hne ↦ inner_spatialMedianPsi_le_loss_sub hne)
    rw [integral_inner hint_psi (θ - ϑ), ← populationPsi_apply, hpsi0, inner_zero_right,
      integral_sub (integrable_spatialMedianLoss P ϑ) (integrable_spatialMedianLoss P θ),
      ← populationRisk_apply, ← populationRisk_apply] at hle
    linarith

/-- Any probability measure reflection-symmetric around $\theta$ with $P\{\theta\} = 0$ has $\theta$
as both a Z-target for `spatialMedianPsi` and a population risk minimizer for
`spatialMedianLoss`. -/
theorem isPopulationRiskMinimizer_spatialMedianLoss_of_reflection_symm {q : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure P]
    {θ : EuclideanSpace ℝ (Fin q)}
    (hsymm : P.map (fun z ↦ (2 : ℝ) • θ - z) = P) (hno_atom : P {θ} = 0) :
    IsPopulationZTarget P spatialMedianPsi θ ∧ IsPopulationRiskMinimizer P spatialMedianLoss θ := by
  have hz : IsPopulationZTarget P spatialMedianPsi θ := by
    rw [isPopulationZTarget_iff]; refine ⟨integrable_spatialMedianPsi P θ, ?_⟩
    have hr_meas : Measurable (fun z : EuclideanSpace ℝ (Fin q) ↦ (2 : ℝ) • θ - z) :=
      (continuous_const.sub continuous_id).measurable
    have hneg : populationPsi P spatialMedianPsi θ = -populationPsi P spatialMedianPsi θ := by
      calc populationPsi P spatialMedianPsi θ
          = ∫ z, spatialMedianPsi θ z ∂(P.map fun z ↦ (2 : ℝ) • θ - z) := by
            rw [hsymm, populationPsi_apply]
        _ = ∫ z, spatialMedianPsi θ ((2 : ℝ) • θ - z) ∂P :=
            integral_map hr_meas.aemeasurable
              (measurable_spatialMedianPsi_right θ).aestronglyMeasurable
        _ = ∫ z, -spatialMedianPsi θ z ∂P := integral_congr_ae (ae_of_all P fun z ↦ by
            dsimp only; rw [spatialMedianPsi_apply, spatialMedianPsi_apply,
              show (2 : ℝ) • θ - z - θ = -(z - θ) by rw [two_smul]; abel, norm_neg, smul_neg])
        _ = -populationPsi P spatialMedianPsi θ := by rw [integral_neg, populationPsi_apply]
    exact ext_inner_left ℝ fun u ↦ by
      have hu := congr_arg (fun v ↦ ⟪u, v⟫_ℝ) hneg
      rw [inner_neg_right] at hu; rw [inner_zero_right]; linarith
  exact ⟨hz,
    (isPopulationRiskMinimizer_spatialMedianLoss_iff_isPopulationZTarget P hno_atom).mpr hz⟩

/-! ### Section 4.3: Linear quantile regression and marginal plausibility bands -/

/-- Koenker–Bassett linear quantile regression loss $|y - x^\top \vartheta| -
(2\tau - 1) x^\top \vartheta$ on `(Fin p → ℝ) × ℝ`. -/
noncomputable def quantileRegLoss {p : ℕ} (τ : ℝ) (ϑ : Fin p → ℝ) (z : (Fin p → ℝ) × ℝ) : ℝ :=
  |z.2 - dotProduct z.1 ϑ| - (2 * τ - 1) * dotProduct z.1 ϑ
lemma quantileRegLoss_def {p : ℕ} (τ : ℝ) (ϑ : Fin p → ℝ) :
    quantileRegLoss τ ϑ = fun z ↦ |z.2 - dotProduct z.1 ϑ| - (2 * τ - 1) * dotProduct z.1 ϑ := by
  rfl
@[simp, grind =] lemma quantileRegLoss_apply {p : ℕ} (τ : ℝ) (ϑ : Fin p → ℝ)
    (z : (Fin p → ℝ) × ℝ) :
    quantileRegLoss τ ϑ z = |z.2 - dotProduct z.1 ϑ| - (2 * τ - 1) * dotProduct z.1 ϑ := by rfl

/-- Exact bridge $\ell_\vartheta(x, y) = 2\rho_\tau(y - x^\top \vartheta) - (2\tau - 1) y$ to
`quantileLoss`. -/
theorem quantileRegLoss_eq_quantileLoss {p : ℕ} (τ : ℝ) (ϑ : Fin p → ℝ) (z : (Fin p → ℝ) × ℝ) :
    quantileRegLoss τ ϑ z =
      2 * quantileLoss τ (z.2 - dotProduct z.1 ϑ) - (2 * τ - 1) * z.2 := by
  rw [quantileRegLoss_apply]
  rcases le_or_gt (z.2 - dotProduct z.1 ϑ) 0 with h | h
  · rw [abs_of_nonpos h, quantileLoss_of_nonpos τ h]; ring
  · rw [abs_of_pos h, quantileLoss_of_pos τ h]; ring

private lemma continuous_quantileRegLoss {p : ℕ} (τ : ℝ) (ϑ : Fin p → ℝ) :
    Continuous (quantileRegLoss τ ϑ) := by
  rw [quantileRegLoss_def]
  have hdot : Continuous fun z : (Fin p → ℝ) × ℝ ↦ dotProduct z.1 ϑ :=
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_fst).mul continuous_const
  exact (continuous_snd.sub hdot).abs.sub (continuous_const.mul hdot)

private lemma integrable_dotProduct_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → Fin p → ℝ} (hX : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P) (v : Fin p → ℝ) :
    Integrable (fun ω ↦ dotProduct (X ω) v) P := by
  simp only [dotProduct]; refine Finset.univ.induction_on (by simp) fun j s hjs hs ↦ ?_
  simp_rw [Finset.sum_insert hjs]; exact ((hX j).mul_const (v j)).add hs

private lemma integrable_indicator_ae_rel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y c : Ω → ℝ} (hY : AEMeasurable Y P) (hc : Measurable c)
    {r : ℝ → ℝ → Prop}
    (hr : ∀ ⦃f g : Ω → ℝ⦄, Measurable f → Measurable g → MeasurableSet {ω | r (f ω) (g ω)}) :
    Integrable ({ω | r (Y ω) (c ω)}.indicator (fun _ ↦ (1 : ℝ))) P := by
  classical
  have hm' : Measurable ({ω | r (hY.mk Y ω) (c ω)}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hr hY.measurable_mk hc)
  have hae : ({ω | r (hY.mk Y ω) (c ω)}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[P]
      {ω | r (Y ω) (c ω)}.indicator (fun _ ↦ (1 : ℝ)) :=
    hY.ae_eq_mk.mono fun ω hω ↦ by
      by_cases h : r (Y ω) (c ω) <;> [have h' : r (hY.mk Y ω) (c ω) := hω ▸ h;
        have h' : ¬ r (hY.mk Y ω) (c ω) := hω ▸ h] <;> simp [h, h']
  refine Integrable.of_bound (hm'.aestronglyMeasurable.congr hae) 1 (ae_of_all P fun ω ↦ ?_)
  by_cases h : r (Y ω) (c ω) <;> simp [h]

private lemma integrable_and_integral_mul_nonneg_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    {g d : Ω → ℝ} (hg_sm : StronglyMeasurable[m] g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_int : Integrable g P) (hd_int : Integrable d P) {M : ℝ} (hM : ∀ ω, |d ω| ≤ M)
    (hce : 0 ≤ᵐ[P] P[d | m]) : Integrable (g * d) P ∧ 0 ≤ ∫ ω, (g * d) ω ∂P := by
  have hgd_int : Integrable (g * d) P :=
    (hg_int.mul_const (max M 0)).mono'
      ((hg_sm.mono hm).aestronglyMeasurable.mul hd_int.aestronglyMeasurable)
      (ae_of_all P fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn ω)]
        exact mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left M 0)) (hg_nn ω))
  refine ⟨hgd_int, ?_⟩; rw [← integral_condExp hm]; refine integral_nonneg_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm hgd_int hd_int, hce] with ω hp hd
  rw [hp, Pi.mul_apply]; exact mul_nonneg (hg_nn ω) hd

/-- Koenker–Bassett population risk minimization under conditional $\tau$-quantile bounds
$P(Y < X^\top \theta \mid X) \le \tau \le P(Y \le X^\top \theta \mid X)$ almost surely. -/
theorem isPopulationRiskMinimizer_quantileRegLoss {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {X : Ω → Fin p → ℝ} (hX_meas : Measurable X)
    (hX_int : ∀ j : Fin p, Integrable (fun ω ↦ X ω j) P) {Y : Ω → ℝ} (hY_int : Integrable Y P)
    {τ : ℝ} {θ : Fin p → ℝ}
    (hleft : P[{ω | Y ω < dotProduct (X ω) θ}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap X inferInstance] ≤ᵐ[P] fun _ ↦ τ)
    (hright : (fun _ ↦ τ) ≤ᵐ[P] P[{ω | Y ω ≤ dotProduct (X ω) θ}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap X inferInstance]) :
    IsPopulationRiskMinimizer (P.map fun ω ↦ (X ω, Y ω)) (quantileRegLoss τ) θ := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ mΩ := hX_meas.comap_le
  have hfin_trim : IsFiniteMeasure (P.trim hmX) :=
    ⟨by rw [trim_measurableSet_eq hmX MeasurableSet.univ]; exact measure_lt_top P _⟩
  have hY_aem : AEMeasurable Y P := hY_int.aestronglyMeasurable.aemeasurable
  have hXY_aem : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX_meas.aemeasurable.prodMk hY_aem
  have hm_dot : ∀ v : Fin p → ℝ,
      Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ dotProduct (X ω) v) := fun v ↦
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_apply j).mul continuous_const).measurable.comp (Measurable.of_comap_le le_rfl)
  have hint_ql : ∀ v, Integrable (fun ω ↦ quantileLoss τ (Y ω - dotProduct (X ω) v)) P :=
    fun v ↦ by simpa only [Pi.sub_apply, sub_zero] using
      integrable_quantileLoss_comp (hY_int.sub (integrable_dotProduct_comp hX_int v)) τ 0
  have hint_map : ∀ v, Integrable (quantileRegLoss τ v) (P.map fun ω ↦ (X ω, Y ω)) := fun v ↦ by
    refine (integrable_map_measure
      (continuous_quantileRegLoss τ v).measurable.aestronglyMeasurable hXY_aem).mpr ?_
    rw [show quantileRegLoss τ v ∘ (fun ω ↦ (X ω, Y ω)) =
        fun ω ↦ 2 * quantileLoss τ (Y ω - dotProduct (X ω) v) - (2 * τ - 1) * Y ω from
      funext fun ω ↦ quantileRegLoss_eq_quantileLoss τ v (X ω, Y ω)]
    exact ((hint_ql v).const_mul 2).sub (hY_int.const_mul (2 * τ - 1))
  have hrisk_eq : ∀ v : Fin p → ℝ, populationRisk (P.map fun ω ↦ (X ω, Y ω)) (quantileRegLoss τ) v =
      2 * (∫ ω, quantileLoss τ (Y ω - dotProduct (X ω) v) ∂P) -
        (2 * τ - 1) * ∫ ω, Y ω ∂P := fun v ↦ by
    rw [populationRisk_apply, integral_map hXY_aem
      (continuous_quantileRegLoss τ v).measurable.aestronglyMeasurable]
    simp_rw [quantileRegLoss_eq_quantileLoss]
    rw [integral_sub ((hint_ql v).const_mul 2) (hY_int.const_mul (2 * τ - 1)),
      integral_const_mul, integral_const_mul]
  let I_lt : Ω → ℝ := {ω | Y ω < dotProduct (X ω) θ}.indicator (fun _ ↦ (1 : ℝ))
  let I_le : Ω → ℝ := {ω | Y ω ≤ dotProduct (X ω) θ}.indicator (fun _ ↦ (1 : ℝ))
  have hI_lt_int := integrable_indicator_ae_rel hY_aem ((hm_dot θ).mono hmX le_rfl)
    fun _ _ ↦ measurableSet_lt
  have hI_le_int := integrable_indicator_ae_rel hY_aem ((hm_dot θ).mono hmX le_rfl)
    fun _ _ ↦ measurableSet_le
  rw [isPopulationRiskMinimizer_iff]; refine ⟨hint_map, fun ϑ ↦ ?_⟩; rw [hrisk_eq θ, hrisk_eq ϑ]
  suffices hsub : 0 ≤ ∫ ω, (quantileLoss τ (Y ω - dotProduct (X ω) ϑ) -
      quantileLoss τ (Y ω - dotProduct (X ω) θ)) ∂P by
    rw [integral_sub (hint_ql ϑ) (hint_ql θ)] at hsub; linarith
  have hce_le : 0 ≤ᵐ[P] P[I_le - fun _ ↦ τ | MeasurableSpace.comap X inferInstance] := by
    have hs := condExp_sub hI_le_int (integrable_const τ) (MeasurableSpace.comap X inferInstance)
    rw [condExp_const hmX τ] at hs
    filter_upwards [hs, hright] with ω hωs hωr; rw [Pi.zero_apply, hωs, Pi.sub_apply]; linarith
  have hce_lt : 0 ≤ᵐ[P] P[(fun _ ↦ τ) - I_lt | MeasurableSpace.comap X inferInstance] := by
    have hs := condExp_sub (integrable_const τ) hI_lt_int (MeasurableSpace.comap X inferInstance)
    rw [condExp_const hmX τ] at hs
    filter_upwards [hs, hleft] with ω hωs hωl; rw [Pi.zero_apply, hωs, Pi.sub_apply]; linarith
  obtain ⟨hp_int, hp_nn⟩ := integrable_and_integral_mul_nonneg_of_condExp hmX
    (((hm_dot ϑ).sub (hm_dot θ) |>.max measurable_const).stronglyMeasurable)
    (fun _ ↦ le_max_right _ _) (((integrable_dotProduct_comp hX_int ϑ).sub
      (integrable_dotProduct_comp hX_int θ)).sup (integrable_const 0))
    (hI_le_int.sub (integrable_const τ)) (M := 1 + |τ|)
    (fun ω ↦ (abs_sub _ _).trans (by by_cases h : Y ω ≤ dotProduct (X ω) θ <;> simp [h])) hce_le
  obtain ⟨hn_int, hn_nn⟩ := integrable_and_integral_mul_nonneg_of_condExp hmX
    (((hm_dot θ).sub (hm_dot ϑ) |>.max measurable_const).stronglyMeasurable)
    (fun _ ↦ le_max_right _ _) (((integrable_dotProduct_comp hX_int θ).sub
      (integrable_dotProduct_comp hX_int ϑ)).sup (integrable_const 0))
    ((integrable_const τ).sub hI_lt_int) (M := |τ| + 1)
    (fun ω ↦ (abs_sub _ _).trans (by by_cases h : Y ω < dotProduct (X ω) θ <;> simp [h])) hce_lt
  have hle_int := integral_mono (hp_int.add hn_int) ((hint_ql ϑ).sub (hint_ql θ))
    fun ω ↦ quantileLoss_sub_ge_subgradient_aux τ (dotProduct (X ω) θ) (dotProduct (X ω) ϑ) (Y ω)
  have hadd_int := integral_add hp_int hn_int
  simp only [Pi.add_apply, Pi.sub_apply] at hle_int hadd_int hp_nn hn_nn; linarith

/-- Linear conditional-quantile feature $\phi_x(\vartheta) = x^\top \vartheta$. -/
def linearQuantileFeature {p : ℕ} (x : Fin p → ℝ) (ϑ : Fin p → ℝ) : ℝ := dotProduct x ϑ
lemma linearQuantileFeature_def {p : ℕ} (x : Fin p → ℝ) :
    linearQuantileFeature x = fun ϑ ↦ dotProduct x ϑ := by rfl
@[simp, grind =] lemma linearQuantileFeature_apply {p : ℕ} (x ϑ : Fin p → ℝ) :
    linearQuantileFeature x ϑ = dotProduct x ϑ := by rfl

/-- Preimage commutation for `marginalOracleUpperProb` along `linearQuantileFeature x`. -/
theorem marginalOracleUpperProb_linearQuantileFeature {Z : Type*} [MeasurableSpace Z] {n p : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → (Fin p → ℝ) → ℝ) (θ x : Fin p → ℝ)
    (z : Fin n → Z) (C : Set ℝ) :
    marginalOracleUpperProb P T θ (linearQuantileFeature x) z C =
      oracleUpperProb P T θ z (linearQuantileFeature x ⁻¹' C) := by
  rw [marginalOracleUpperProb_apply, marginalOracleContour_def,
    possibilityMeasure_marginalContour (oracleContour_nonneg P T θ z)
      (bddAbove_range_oracleContour P T θ z), oracleUpperProb_apply]

/-- Preimage commutation for `marginalOracleLowerProb` along `linearQuantileFeature x`. -/
theorem marginalOracleLowerProb_linearQuantileFeature {Z : Type*} [MeasurableSpace Z] {n p : ℕ}
    (P : Measure Z) (T : (Fin n → Z) → (Fin p → ℝ) → ℝ) (θ x : Fin p → ℝ)
    (z : Fin n → Z) (C : Set ℝ) :
    marginalOracleLowerProb P T θ (linearQuantileFeature x) z C =
      oracleLowerProb P T θ z (linearQuantileFeature x ⁻¹' C) := by
  rw [marginalOracleLowerProb_apply, marginalOracleContour_def,
    conjugateCapacity_possibilityMeasure_marginalContour (oracleContour_nonneg P T θ z)
      (bddAbove_range_oracleContour P T θ z), oracleLowerProb_apply]

/-- Preimage commutation for `marginalBootUpperProb` along `linearQuantileFeature x`. -/
theorem marginalBootUpperProb_linearQuantileFeature {Z : Type*} {n p : ℕ} [NeZero n]
    (T : (Fin n → Z) → (Fin p → ℝ) → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (x : Fin p → ℝ) (z : Fin n → Z) (C : Set ℝ) :
    marginalBootUpperProb T T_boot (linearQuantileFeature x) z C =
      bootUpperProb T T_boot z (linearQuantileFeature x ⁻¹' C) := by
  rw [marginalBootUpperProb_apply, marginalBootContour_def,
    possibilityMeasure_marginalContour (bootContour_nonneg T T_boot z)
      (bddAbove_range_bootContour T T_boot z), bootUpperProb_apply]

/-- Preimage commutation for `marginalBootLowerProb` along `linearQuantileFeature x`. -/
theorem marginalBootLowerProb_linearQuantileFeature {Z : Type*} {n p : ℕ} [NeZero n]
    (T : (Fin n → Z) → (Fin p → ℝ) → ℝ) (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ)
    (x : Fin p → ℝ) (z : Fin n → Z) (C : Set ℝ) :
    marginalBootLowerProb T T_boot (linearQuantileFeature x) z C =
      bootLowerProb T T_boot z (linearQuantileFeature x ⁻¹' C) := by
  rw [marginalBootLowerProb_apply, marginalBootContour_def,
    conjugateCapacity_possibilityMeasure_marginalContour (bootContour_nonneg T T_boot z)
      (bddAbove_range_bootContour T T_boot z), bootLowerProb_apply]

/-- Simultaneous marginal plausibility-band coverage along `linearQuantileFeature x`. -/
theorem mem_plausibilityRegion_marginalBootContour_linearQuantileFeature {Z : Type*}
    {n p : ℕ} [NeZero n] (T : (Fin n → Z) → (Fin p → ℝ) → ℝ)
    (T_boot : (Fin n → Z) → (Fin n → ℕ) → ℝ) {α : ℝ} {z : Fin n → Z} {θ : Fin p → ℝ}
    (hθ : θ ∈ contourPlausibilityRegion (bootContour T T_boot) α z) (x : Fin p → ℝ) :
    linearQuantileFeature x θ ∈
      contourPlausibilityRegion (marginalBootContour T T_boot (linearQuantileFeature x)) α z := by
  rw [mem_contourPlausibilityRegion_iff, marginalBootContour_apply]
  exact (mem_contourPlausibilityRegion_iff.mp hθ).trans_le
    (le_marginalContour_apply (bddAbove_range_bootContour T T_boot z) (linearQuantileFeature x) θ)

/-- Concrete two-dimensional ($p = 2$) continuous non-vacuity check on $[0, 1]^2$: for every
$\tau \in (0, 1)$, $\theta = (4, 1/10)$ minimizes Koenker–Bassett population risk under
`quantileRegLoss τ` while `linearQuantileFeature` evaluates nontrivially to $21/5$. -/
theorem quantileRegLoss_twoDim_nonvacuity {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (ℝ × ℝ) := μ.prod μ
    let X : ℝ × ℝ → Fin 2 → ℝ := fun ω j ↦ if j = 0 then 1 else max 0 (min 1 ω.1)
    let θ : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 else 1 / 10
    let Y : ℝ × ℝ → ℝ := fun ω ↦ dotProduct (X ω) θ + (max 0 (min 1 ω.2) - τ)
    IsProbabilityMeasure P ∧
      IsPopulationRiskMinimizer (P.map fun ω ↦ (X ω, Y ω)) (quantileRegLoss τ) θ ∧
      linearQuantileFeature (fun j : Fin 2 ↦ if j = 0 then 1 else 2) θ = 21 / 5 := by
  intro μ P X θ Y
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hclamp : Measurable fun u : ℝ ↦ max (0 : ℝ) (min 1 u) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun j ↦ by
    by_cases hj : j = 0 <;> [simp [X, hj]; simpa [X, hj, Function.comp_def] using
      hclamp.comp measurable_fst]
  have hX_int : ∀ j : Fin 2, Integrable (fun ω ↦ X ω j) P := fun j ↦
    Integrable.of_bound ((measurable_pi_apply j).comp hX_meas).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        by_cases hj : j = 0 <;> [simp [X, hj]; simp only [X, hj, ↓reduceIte, Real.norm_eq_abs,
          abs_of_nonneg (le_max_left (0 : ℝ) (min 1 ω.1)),
          max_le (zero_le_one : (0 : ℝ) ≤ 1) (min_le_left 1 ω.1)]])
  have hε_int : Integrable (fun ω : ℝ × ℝ ↦ max 0 (min 1 ω.2) - τ) P :=
    Integrable.of_bound ((hclamp.comp measurable_snd).sub measurable_const).aestronglyMeasurable 2
      (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr
        ⟨by linarith [le_max_left (0 : ℝ) (min 1 ω.2), hτ.2],
         by linarith [max_le (zero_le_one : (0 : ℝ) ≤ 1) (min_le_left 1 ω.2), hτ.1]⟩))
  have hY_int : Integrable Y P := (integrable_dotProduct_comp hX_int θ).add hε_int
  have hm₂ := (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).comap_le
  have hmX := hX_meas.comap_le
  have hfin_trim : IsFiniteMeasure (P.trim hmX) :=
    ⟨by rw [trim_measurableSet_eq hmX MeasurableSet.univ]; exact measure_lt_top P _⟩
  have hindep : Indep (MeasurableSpace.comap (Prod.snd : ℝ × ℝ → ℝ) inferInstance)
      (MeasurableSpace.comap X inferInstance) P := by
    rw [Indep_iff]; rintro _ _ ⟨s₁, _, rfl⟩ ⟨s₂, _, rfl⟩
    let u₂ : Set ℝ := (fun x : ℝ ↦ (fun j : Fin 2 ↦ if j = 0 then 1 else max 0 (min 1 x))) ⁻¹' s₂
    rw [show (Prod.snd ⁻¹' s₁) ∩ (X ⁻¹' s₂) = u₂ ×ˢ s₁ by ext p; simp [X, u₂, and_comm],
      show Prod.snd ⁻¹' s₁ = (Set.univ : Set ℝ) ×ˢ s₁ by ext p; simp,
      show X ⁻¹' s₂ = u₂ ×ˢ (Set.univ : Set ℝ) by ext p; simp [X, u₂],
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, one_mul, mul_one, mul_comm]
  have hce : ∀ s : Set ℝ, MeasurableSet s →
      P[(Prod.snd ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance]
        =ᵐ[P] fun _ ↦ μ.real s := fun s hs ↦
    (condExp_indep_eq hm₂ hmX (stronglyMeasurable_const.indicator ⟨s, hs, rfl⟩) hindep).trans
      (ae_of_all P fun _ ↦ by
        change ∫ ω, (Prod.snd ⁻¹' s).indicator 1 ω ∂P = μ.real s
        rw [integral_indicator_one (measurable_snd hs),
          show Prod.snd ⁻¹' s = (Set.univ : Set ℝ) ×ˢ s by ext p; simp,
          Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl)
  have hlt_eq : {ω : ℝ × ℝ | Y ω < dotProduct (X ω) θ} = Prod.snd ⁻¹' Set.Iio τ := by
    ext ω; change dotProduct (X ω) θ + (max 0 (min 1 ω.2) - τ) < dotProduct (X ω) θ ↔ ω.2 < τ
    refine ⟨fun h ↦ ?_, fun h ↦ by linarith [max_lt hτ.1 ((min_le_right 1 ω.2).trans_lt h)]⟩
    by_contra! hge; linarith [le_max_right (0 : ℝ) (min 1 ω.2), le_min hτ.2.le hge]
  have hle_eq : {ω : ℝ × ℝ | Y ω ≤ dotProduct (X ω) θ} = Prod.snd ⁻¹' Set.Iic τ := by
    ext ω; change dotProduct (X ω) θ + (max 0 (min 1 ω.2) - τ) ≤ dotProduct (X ω) θ ↔ ω.2 ≤ τ
    refine ⟨fun h ↦ ?_, fun h ↦ by linarith [max_le hτ.1.le ((min_le_right 1 ω.2).trans h)]⟩
    by_contra! hgt; linarith [le_max_right (0 : ℝ) (min 1 ω.2), lt_min hτ.2 hgt]
  have hμ_le : μ.real (Set.Iic τ) = τ := by
    rw [measureReal_restrict_apply measurableSet_Iic, show Set.Iic τ ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc 0 τ by ext u; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hτ.2.le⟩⟩,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hτ.1.le]
  have hμ_lt : μ.real (Set.Iio τ) ≤ τ := (measureReal_mono Set.Iio_subset_Iic_self).trans_eq hμ_le
  refine ⟨hP_prob, isPopulationRiskMinimizer_quantileRegLoss hX_meas hX_int hY_int ?_ ?_, ?_⟩
  · rw [hlt_eq]; filter_upwards [hce (Set.Iio τ) measurableSet_Iio] with _ hω; linarith
  · rw [hle_eq]; filter_upwards [hce (Set.Iic τ) measurableSet_Iic] with _ hω; linarith
  · rw [linearQuantileFeature_apply, dotProduct, Fin.sum_univ_two]; norm_num [θ]

end Papers.arxiv_2112_10232
