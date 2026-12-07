module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_13525.ChannelModel
public import Papers.arxiv_2103_13525.EMMixture

/-!
# Outage Probability under the Two-Component Nakagami-m Mixture Model

Formalizes Section III-B (`Lopez_Martinez_WCL2021-0814.tex`, `arXiv:2103.13525v2`): the Shannon
rate outage event and CDF reduction (compiled Eq. (13), `Lopez_Martinez_WCL2021-0814.tex:259-261`),
the closed-form outage probability formula in Proposition 1 (compiled Eq. (12),
`Lopez_Martinez_WCL2021-0814.tex:248-255`, repaired with mixture weights `ω_i`), monotonicity and
asymptotic limits with respect to target rate and transmit power, and joint intended-domain
non-vacuity linking the Section II RIS channel model to the Section III EM mixture and outage law.

## Main declarations

* `Papers.arxiv_2103_13525.achievableRate`, `Papers.arxiv_2103_13525.outageThreshold`,
  `Papers.arxiv_2103_13525.outageProb`: instantaneous spectral efficiency `log_2(1 + γ)`,
  equivalent magnitude threshold `√((2^{R_th} - 1) / (P_T / σ_w²))`, and outage probability.
* `Papers.arxiv_2103_13525.outage_event_iff`, `Papers.arxiv_2103_13525.outageProb_eq_cdf`:
  exact outage event equivalence and CDF characterization (compiled Eq. (13),
  `Lopez_Martinez_WCL2021-0814.tex:259-261`).
* `Papers.arxiv_2103_13525.nakagamiMixtureOP`,
  `Papers.arxiv_2103_13525.proposition_1_outageProbability`: repaired closed-form Proposition 1
  (compiled Eq. (12), `Lopez_Martinez_WCL2021-0814.tex:248-255`) in terms of
  `Real.upperIncompleteGamma` and `Real.regularizedUpperGamma`.
* `Papers.arxiv_2103_13525.nakagamiMixtureOP_nonneg`,
  `Papers.arxiv_2103_13525.nakagamiMixtureOP_le_one`,
  `Papers.arxiv_2103_13525.nakagamiMixtureOP_mono_rate`,
  `Papers.arxiv_2103_13525.nakagamiMixtureOP_anti_power`,
  `Papers.arxiv_2103_13525.tendsto_nakagamiMixtureOP_rate_atTop`,
  `Papers.arxiv_2103_13525.tendsto_nakagamiMixtureOP_power_atTop`: structural bounds,
  monotonicity, and high-rate / high-SNR limits.
* `Papers.arxiv_2103_13525.nonvacuity_ris_em_op_setup`: joint non-degenerate witness combining
  Section II's correlated RIS channel, Section III-A's EM update, and Section III-B's outage law.

## Source correspondence

* Section III-B (`Lopez_Martinez_WCL2021-0814.tex:246-263`): Proposition 1 (lines 248–250),
  compiled Eq. `(12)` (lines 252–255), and compiled Eq. `(13)` (lines 259–261).

## Formalization Notes

* Proposition 1 / compiled Eq. `(12)` (`Lopez_Martinez_WCL2021-0814.tex:248-255`, line 253) omits
  the mixture weights `ω_i` inside the sum; the omission yields `-1 < 0` at `R_th = 0` (see
  `Errata.lean`). `nakagamiMixtureOP` and `proposition_1_outageProbability` include the weights
  `ω_i`, matching `cdf_nakagamiMixtureMeasure_eq` and compiled Eq. `(13)`.
-/

public section

noncomputable section

open Real MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Topology ComplexOrder

namespace Papers.arxiv_2103_13525

/-! ### Outage Event and CDF Characterization (Compiled Eq. (13)) -/

section OutageEvent

/-- Instantaneous achievable spectral efficiency `log_2(1 + (P_T / σSq) h²)`. -/
@[nolint defsWithUnderscore]
def achievableRate (P_T σSq h : ℝ) : ℝ :=
  Real.logb 2 (1 + instSNR P_T σSq h)

/-- Definitional unfolding of `achievableRate`. -/
theorem achievableRate_def (P_T σSq h : ℝ) :
    achievableRate P_T σSq h = Real.logb 2 (1 + instSNR P_T σSq h) :=
  achievableRate.eq_def P_T σSq h

/-- Instantaneous achievable rate is nonnegative whenever `P_T ≥ 0` and `σSq > 0`. -/
theorem achievableRate_nonneg {P_T σSq : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq) (h : ℝ) :
    0 ≤ achievableRate P_T σSq h := by
  rw [achievableRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [instSNR_nonneg hP hσ h])

/-- Maximal-ratio transmission (MRT) maximizes achievable rate over all unit-energy beamformers
`w`, so outage under `mrtBeamformer` implies outage for every unit-energy `w`. -/
theorem achievableRate_le_equivChannelMagnitude {M N : ℕ} {P_T σSq : ℝ}
    (hP : 0 ≤ P_T) (hσ : 0 < σSq) (v h₂ : Fin N → ℂ) (G : Matrix (Fin N) (Fin M) ℂ)
    (h_sd w : Fin M → ℂ) (hw : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin M))‖ ≤ 1) :
    achievableRate P_T σSq ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖ ≤
      achievableRate P_T σSq (equivChannelMagnitude v h₂ G h_sd) := by
  have hmag := norm_effective_dotProduct_le_equivChannelMagnitude v h₂ G h_sd w hw
  have hsq : ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖ ^ 2 ≤ equivChannelMagnitude v h₂ G h_sd ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmag 2
  have hsnr : instSNR P_T σSq ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖ ≤
      instSNR P_T σSq (equivChannelMagnitude v h₂ G h_sd) := by
    rw [instSNR_def, instSNR_def]
    exact mul_le_mul_of_nonneg_left hsq (div_nonneg hP hσ.le)
  have hpos : 0 < 1 + instSNR P_T σSq ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖ := by
    linarith [instSNR_nonneg hP hσ ‖risEffectiveRow v h₂ G h_sd ⬝ᵥ w‖]
  rw [achievableRate_def, achievableRate_def]
  exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)

/-- Equivalent channel magnitude threshold `√((2^{R_th} - 1) / (P_T / σSq))` corresponding to
target spectral efficiency `R_th`. -/
@[nolint defsWithUnderscore]
def outageThreshold (P_T σSq R_th : ℝ) : ℝ :=
  √(((2 : ℝ) ^ R_th - 1) / (P_T / σSq))

/-- Definitional unfolding of `outageThreshold`. -/
theorem outageThreshold_def (P_T σSq R_th : ℝ) :
    outageThreshold P_T σSq R_th = √(((2 : ℝ) ^ R_th - 1) / (P_T / σSq)) :=
  outageThreshold.eq_def P_T σSq R_th

/-- Outage threshold is nonnegative everywhere. -/
theorem outageThreshold_nonneg (P_T σSq R_th : ℝ) :
    0 ≤ outageThreshold P_T σSq R_th := by
  rw [outageThreshold_def]
  exact Real.sqrt_nonneg _

/-- For nonpositive target rates `R_th ≤ 0` and positive `P_T, σSq`, the outage threshold vanishes
because `2^{R_th} - 1 ≤ 0`. -/
theorem outageThreshold_of_nonpos {P_T σSq R_th : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq)
    (hR : R_th ≤ 0) :
    outageThreshold P_T σSq R_th = 0 := by
  rw [outageThreshold_def]
  have hrpow : (2 : ℝ) ^ R_th ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  exact Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrpow)
    (div_nonneg hP hσ.le))

/-- Squared outage threshold for nonnegative target rates `R_th ≥ 0`. -/
theorem outageThreshold_sq {P_T σSq R_th : ℝ} (hP : 0 ≤ P_T) (hσ : 0 < σSq) (hR : 0 ≤ R_th) :
    outageThreshold P_T σSq R_th ^ 2 = ((2 : ℝ) ^ R_th - 1) / (P_T / σSq) := by
  rw [outageThreshold_def]
  have hrpow : 1 ≤ (2 : ℝ) ^ R_th := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hrpow) (div_nonneg hP hσ.le))

/-- Compiled Eq. `(13)` (`Lopez_Martinez_WCL2021-0814.tex:259-261`): for `P_T > 0`, `σSq > 0`, and
nonnegative channel magnitude `h ≥ 0`, the rate outage condition `log_2(1 + (P_T / σSq) h²) < R_th`
holds if and only if `h < outageThreshold P_T σSq R_th`. -/
theorem outage_event_iff {P_T σSq : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) {h : ℝ} (hh : 0 ≤ h)
    (R_th : ℝ) :
    achievableRate P_T σSq h < R_th ↔ h < outageThreshold P_T σSq R_th := by
  by_cases hR : 0 ≤ R_th
  · have hsnr_pos : 0 < P_T / σSq := div_pos hP hσ
    have h1_pos : 0 < 1 + instSNR P_T σSq h := by
      linarith [instSNR_nonneg hP.le hσ h]
    rw [achievableRate_def, Real.logb_lt_iff_lt_rpow one_lt_two h1_pos, instSNR_def]
    calc
      1 + (P_T / σSq) * h ^ 2 < (2 : ℝ) ^ R_th
          ↔ (P_T / σSq) * h ^ 2 < (2 : ℝ) ^ R_th - 1 := by constructor <;> intro h1 <;> linarith
      _ ↔ h ^ 2 < ((2 : ℝ) ^ R_th - 1) / (P_T / σSq) := by
            rw [mul_comm, ← lt_div_iff₀ hsnr_pos]
      _ ↔ h ^ 2 < outageThreshold P_T σSq R_th ^ 2 := by
            rw [outageThreshold_sq hP.le hσ hR]
      _ ↔ h < outageThreshold P_T σSq R_th := by
            simpa [abs_of_nonneg hh, abs_of_nonneg (outageThreshold_nonneg P_T σSq R_th)] using
              (sq_lt_sq (a := h) (b := outageThreshold P_T σSq R_th))
  · have hR_lt : R_th < 0 := lt_of_not_ge hR
    have hnot_lhs : ¬ achievableRate P_T σSq h < R_th :=
      not_lt.mpr (hR_lt.le.trans (achievableRate_nonneg hP.le hσ h))
    have hnot_rhs : ¬ h < outageThreshold P_T σSq R_th := by
      rw [outageThreshold_of_nonpos hP.le hσ hR_lt.le]
      exact not_lt.mpr hh
    exact iff_of_false hnot_lhs hnot_rhs

/-- Outage probability `Pr{ log_2(1 + (P_T / σSq) h²) < R_th }` under the two-component
Nakagami-`m` mixture law `nakagamiMixtureMeasure ω m Ω`. -/
@[nolint defsWithUnderscore]
def outageProb (ω m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) : ℝ :=
  (nakagamiMixtureMeasure ω m Ω).real { r : ℝ | achievableRate P_T σSq r < R_th }

/-- Definitional unfolding of `outageProb`. -/
theorem outageProb_def (ω m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) :
    outageProb ω m Ω P_T σSq R_th =
      (nakagamiMixtureMeasure ω m Ω).real { r : ℝ | achievableRate P_T σSq r < R_th } :=
  outageProb.eq_def ω m Ω P_T σSq R_th

/-- Compiled Eq. `(13)` (`Lopez_Martinez_WCL2021-0814.tex:259-261`): expresses `outageProb` as the
mixture cumulative distribution function evaluated at `outageThreshold P_T σSq R_th`. -/
theorem outageProb_eq_cdf {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P_T σSq : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) (R_th : ℝ) :
    outageProb ω m Ω P_T σSq R_th =
      cdf (nakagamiMixtureMeasure ω m Ω) (outageThreshold P_T σSq R_th) := by
  have _ : IsProbabilityMeasure (nakagamiMixtureMeasure ω m Ω) :=
    isProbabilityMeasure_nakagamiMixtureMeasure hω₀ hω₁ hm hΩ
  have _ : NullSingletonClass (nakagamiMixtureMeasure ω m Ω) :=
    nullSingletonClass_nakagamiMixtureMeasure ω m Ω
  let μ := nakagamiMixtureMeasure ω m Ω
  let E : Set ℝ := { r : ℝ | achievableRate P_T σSq r < R_th }
  let r_th := outageThreshold P_T σSq R_th
  have hE_nonneg : E ∩ Set.Ici (0 : ℝ) = Set.Iio r_th ∩ Set.Ici (0 : ℝ) := by
    ext r
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iio]
    exact and_congr_left fun hr ↦ outage_event_iff hP hσ hr R_th
  have hμ_E_neg : μ (E ∩ Set.Iio (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_right (nakagamiMixtureMeasure_Iio_zero ω m Ω)
  have hμ_Iio_neg : μ (Set.Iio r_th ∩ Set.Iio (0 : ℝ)) = 0 :=
    measure_mono_null Set.inter_subset_right (nakagamiMixtureMeasure_Iio_zero ω m Ω)
  have hμ_E : μ E = μ (E ∩ Set.Ici 0) := by
    have hsplit : E = (E ∩ Set.Ici 0) ∪ (E ∩ Set.Iio 0) := by
      ext r
      rcases le_or_gt (0 : ℝ) r with hr | hr <;> simp [hr]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      μ E = μ ((E ∩ Set.Ici 0) ∪ (E ∩ Set.Iio 0)) := by rw [← hsplit]
      _ ≤ μ (E ∩ Set.Ici 0) + μ (E ∩ Set.Iio 0) := measure_union_le _ _
      _ = μ (E ∩ Set.Ici 0) := by rw [hμ_E_neg, add_zero]
  have hμ_Iio : μ (Set.Iio r_th) = μ (Set.Iio r_th ∩ Set.Ici 0) := by
    have hsplit : Set.Iio r_th = (Set.Iio r_th ∩ Set.Ici 0) ∪ (Set.Iio r_th ∩ Set.Iio 0) := by
      ext r
      rcases le_or_gt (0 : ℝ) r with hr | hr <;> simp [hr]
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      μ (Set.Iio r_th) = μ ((Set.Iio r_th ∩ Set.Ici 0) ∪ (Set.Iio r_th ∩ Set.Iio 0)) := by
            rw [← hsplit]
      _ ≤ μ (Set.Iio r_th ∩ Set.Ici 0) + μ (Set.Iio r_th ∩ Set.Iio 0) := measure_union_le _ _
      _ = μ (Set.Iio r_th ∩ Set.Ici 0) := by rw [hμ_Iio_neg, add_zero]
  have hμ_Iio_Iic : μ (Set.Iio r_th) = μ (Set.Iic r_th) := by
    refine le_antisymm (measure_mono Set.Iio_subset_Iic_self) ?_
    calc
      μ (Set.Iic r_th) ≤ μ (Set.Iio r_th ∪ {r_th}) :=
            measure_mono (fun r hr ↦ lt_or_eq_of_le hr)
      _ ≤ μ (Set.Iio r_th) + μ {r_th} := measure_union_le _ _
      _ = μ (Set.Iio r_th) := by rw [measure_singleton, add_zero]
  have hmeas_eq : μ E = μ (Set.Iic r_th) := by
    rw [hμ_E, hE_nonneg, ← hμ_Iio, hμ_Iio_Iic]
  rw [outageProb_def, cdf_eq_real, Measure.real, Measure.real]
  exact congrArg ENNReal.toReal hmeas_eq

end OutageEvent

/-! ### Closed-Form Outage Probability (Proposition 1 / Compiled Eq. (12)) -/

section Proposition1

/-- Closed-form outage probability expression from Proposition 1 / compiled Eq. `(12)`
(`Lopez_Martinez_WCL2021-0814.tex:248-255`, with restored mixture weights `ω_i`):
`1 - ∑_{i=0}^1 ω_i * Γ(m_i, m_i (2^{R_th} - 1) / (Ω_i (P_T / σSq))) / Γ(m_i)`. -/
@[nolint defsWithUnderscore]
def nakagamiMixtureOP (ω m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) : ℝ :=
  1 - ∑ i : Fin 2,
    ω i *
      (Real.upperIncompleteGamma (m i)
          (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
        Real.Gamma (m i))

/-- Definitional unfolding of `nakagamiMixtureOP`. -/
theorem nakagamiMixtureOP_def (ω m Ω : Fin 2 → ℝ) (P_T σSq R_th : ℝ) :
    nakagamiMixtureOP ω m Ω P_T σSq R_th =
      1 - ∑ i : Fin 2,
        ω i *
          (Real.upperIncompleteGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) /
            Real.Gamma (m i)) :=
  nakagamiMixtureOP.eq_def ω m Ω P_T σSq R_th

/-- Rewriting `nakagamiMixtureOP` in terms of `Real.regularizedUpperGamma`. -/
theorem nakagamiMixtureOP_eq_regularizedUpperGamma {ω m Ω : Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (P_T σSq R_th : ℝ) :
    nakagamiMixtureOP ω m Ω P_T σSq R_th =
      1 - ∑ i : Fin 2,
        ω i *
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) := by
  rw [nakagamiMixtureOP_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.regularizedUpperGamma_of_pos_left (hm i)]

/-- Rewriting `nakagamiMixtureOP` as the convex combination of component regularized lower Gamma
CDFs when weights sum to `1`. -/
theorem nakagamiMixtureOP_eq_sum_regularizedGamma {ω m Ω : Fin 2 → ℝ}
    (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (P_T σSq R_th : ℝ) :
    nakagamiMixtureOP ω m Ω P_T σSq R_th =
      ∑ i : Fin 2,
        ω i *
          TauCeti.regularizedGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) := by
  rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
  have hcomp :
      ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) =
        (∑ i : Fin 2, ω i) -
          ∑ i : Fin 2,
            ω i *
              TauCeti.regularizedGamma (m i)
                (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.regularizedUpperGamma_eq_one_sub (hm i)]
    ring
  rw [hcomp, hω₁]
  ring

/-- **Proposition 1** / compiled Eq. `(12)` (`Lopez_Martinez_WCL2021-0814.tex:248-255`,
`arXiv:2103.13525v2`, restoring the mixture weights `ω_i` omitted at line 253): for simplex weights
`ω`, positive shape and spread parameters `m, Ω`, and positive transmit power and noise variance
`P_T, σSq > 0`, the outage probability under the two-component Nakagami-`m` mixture equals
`nakagamiMixtureOP ω m Ω P_T σSq R_th`. -/
theorem proposition_1_outageProbability {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P_T σSq : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) (R_th : ℝ) :
    outageProb ω m Ω P_T σSq R_th = nakagamiMixtureOP ω m Ω P_T σSq R_th := by
  rw [outageProb_eq_cdf hω₀ hω₁ hm hΩ hP hσ R_th,
    cdf_nakagamiMixtureMeasure_eq hω₀ hω₁ hm hΩ,
    ite_eq_right (not_lt.mpr (outageThreshold_nonneg P_T σSq R_th)),
    nakagamiMixtureOP_eq_sum_regularizedGamma hω₁ hm]
  by_cases hR : 0 ≤ R_th
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [outageThreshold_sq hP.le hσ hR]
    congr 1
    have hΩ_ne : Ω i ≠ 0 := (hΩ i).ne'
    have hsnr_ne : P_T / σSq ≠ 0 := (div_pos hP hσ).ne'
    field_simp
  · have hR_lt : R_th < 0 := lt_of_not_ge hR
    rw [outageThreshold_of_nonpos hP.le hσ hR_lt.le]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrpow_le : (2 : ℝ) ^ R_th ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR_lt.le
    have harg_nonpos : m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hm i).le (sub_nonpos.mpr hrpow_le))
        (mul_pos (hΩ i) (div_pos hP hσ)).le
    rw [sq, mul_zero, mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ harg_nonpos]

/-- For nonpositive target rates `R_th ≤ 0`, `nakagamiMixtureOP` vanishes identically. -/
theorem nakagamiMixtureOP_of_nonpos {ω m Ω : Fin 2 → ℝ}
    (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P_T σSq R_th : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) (hR : R_th ≤ 0) :
    nakagamiMixtureOP ω m Ω P_T σSq R_th = 0 := by
  rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
  have hrpow : (2 : ℝ) ^ R_th ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  have hsum :
      ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) =
        ∑ i : Fin 2, ω i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have harg : m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hm i).le (sub_nonpos.mpr hrpow))
        (mul_pos (hΩ i) (div_pos hP hσ)).le
    rw [Real.regularizedUpperGamma_of_nonpos_right (hm i) harg, mul_one]
  rw [hsum, hω₁, sub_self]

/-- Outage probability lies in `[0, ∞)`: `0 ≤ nakagamiMixtureOP`. -/
theorem nakagamiMixtureOP_nonneg {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i)
    (P_T σSq R_th : ℝ) :
    0 ≤ nakagamiMixtureOP ω m Ω P_T σSq R_th := by
  rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
  have hle :
      ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) ≤
        ∑ i : Fin 2, ω i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_of_le_one_right (hω₀ i) (Real.regularizedUpperGamma_le_one _ _)
  linarith

/-- Outage probability never exceeds `1`: `nakagamiMixtureOP ≤ 1`. -/
theorem nakagamiMixtureOP_le_one {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hm : ∀ i, 0 < m i) (P_T σSq R_th : ℝ) :
    nakagamiMixtureOP ω m Ω P_T σSq R_th ≤ 1 := by
  rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
  have hnonneg :
      0 ≤
        ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hω₀ i) (Real.regularizedUpperGamma_nonneg _ _)
  linarith

/-- Monotonicity in target rate `R_th`: higher rate thresholds increase outage probability. -/
theorem nakagamiMixtureOP_mono_rate {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P_T σSq : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    nakagamiMixtureOP ω m Ω P_T σSq R₁ ≤ nakagamiMixtureOP ω m Ω P_T σSq R₂ := by
  rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm,
    nakagamiMixtureOP_eq_regularizedUpperGamma hm]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) 1
  have hrpow : (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ R₂ := Real.rpow_le_rpow_of_exponent_le one_le_two hR
  have harg :
      m i * ((2 : ℝ) ^ R₁ - 1) / (Ω i * (P_T / σSq)) ≤
        m i * ((2 : ℝ) ^ R₂ - 1) / (Ω i * (P_T / σSq)) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow 1) (hm i).le)
      (mul_pos (hΩ i) (div_pos hP hσ)).le
  exact mul_le_mul_of_nonneg_left
    (Real.antitone_regularizedUpperGamma (m i) harg) (hω₀ i)

/-- Antitonicity in transmit power `P_T`: higher transmit power decreases outage probability. -/
theorem nakagamiMixtureOP_anti_power {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {P₁ P₂ σSq : ℝ} (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) (hσ : 0 < σSq) (R_th : ℝ) :
    nakagamiMixtureOP ω m Ω P₂ σSq R_th ≤ nakagamiMixtureOP ω m Ω P₁ σSq R_th := by
  have hP₂ : 0 < P₂ := hP₁.trans_le hP₁₂
  by_cases hR : 0 ≤ R_th
  · rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm,
      nakagamiMixtureOP_eq_regularizedUpperGamma hm]
    refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) 1
    have hnum_nonneg : 0 ≤ m i * ((2 : ℝ) ^ R_th - 1) := by
      have : 1 ≤ (2 : ℝ) ^ R_th := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
      exact mul_nonneg (hm i).le (sub_nonneg.mpr this)
    have hden_pos : 0 < Ω i * (P₁ / σSq) := mul_pos (hΩ i) (div_pos hP₁ hσ)
    have hden_le : Ω i * (P₁ / σSq) ≤ Ω i * (P₂ / σSq) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP₁₂ hσ.le) (hΩ i).le
    have harg :
        m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P₂ / σSq)) ≤
          m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P₁ / σSq)) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    exact mul_le_mul_of_nonneg_left
      (Real.antitone_regularizedUpperGamma (m i) harg) (hω₀ i)
  · have hR_le : R_th ≤ 0 := le_of_not_ge hR
    rw [nakagamiMixtureOP_of_nonpos hω₁ hm hΩ hP₂ hσ hR_le,
      nakagamiMixtureOP_of_nonpos hω₁ hm hΩ hP₁ hσ hR_le]

/-- High-rate limit: as target rate `R_th → ∞`, `nakagamiMixtureOP` converges to `1`. -/
theorem tendsto_nakagamiMixtureOP_rate_atTop {ω m Ω : Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) {P_T σSq : ℝ} (hP : 0 < P_T) (hσ : 0 < σSq) :
    Tendsto (fun R_th ↦ nakagamiMixtureOP ω m Ω P_T σSq R_th) atTop (𝓝 1) := by
  have hrew : (fun R_th ↦ nakagamiMixtureOP ω m Ω P_T σSq R_th) =
      fun R_th ↦ 1 - ∑ i : Fin 2,
        ω i *
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) :=
    funext fun R_th ↦ nakagamiMixtureOP_eq_regularizedUpperGamma hm P_T σSq R_th
  rw [hrew]
  have hterm : ∀ i : Fin 2,
      Tendsto (fun R_th : ℝ ↦
        ω i *
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
        atTop (𝓝 0) := by
    intro i
    have hrpow : Tendsto (fun R_th : ℝ ↦ (2 : ℝ) ^ R_th) atTop atTop := by
      have hexp : (fun R_th : ℝ ↦ (2 : ℝ) ^ R_th) = fun R_th : ℝ ↦ Real.exp (Real.log 2 * R_th) :=
        funext fun R_th ↦ by rw [Real.rpow_def_of_pos zero_lt_two]
      rw [hexp]
      exact Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_id)
    have hsub : Tendsto (fun R_th : ℝ ↦ (2 : ℝ) ^ R_th - 1) atTop atTop :=
      hrpow.atTop_add tendsto_const_nhds
    have hnum : Tendsto (fun R_th : ℝ ↦ m i * ((2 : ℝ) ^ R_th - 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (hm i) hsub
    have harg :
        Tendsto (fun R_th : ℝ ↦ m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)))
          atTop atTop :=
      Filter.Tendsto.atTop_div_const (mul_pos (hΩ i) (div_pos hP hσ)) hnum
    have hgamma :
        Tendsto (fun R_th : ℝ ↦
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
          atTop (𝓝 0) :=
      (Real.tendsto_regularizedUpperGamma_atTop (m i)).comp harg
    simpa only [mul_zero] using (tendsto_const_nhds (x := ω i)).mul hgamma
  have hsum :
      Tendsto (fun R_th : ℝ ↦
        ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
        atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_two]
    simpa only [add_zero] using (hterm 0).add (hterm 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum

/-- High-SNR limit: as transmit power `P_T → ∞`, `nakagamiMixtureOP` vanishes (`→ 0`). -/
theorem tendsto_nakagamiMixtureOP_power_atTop {ω m Ω : Fin 2 → ℝ}
    (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {σSq : ℝ} (hσ : 0 < σSq) (R_th : ℝ) :
    Tendsto (fun P_T ↦ nakagamiMixtureOP ω m Ω P_T σSq R_th) atTop (𝓝 0) := by
  have hrew : (fun P_T ↦ nakagamiMixtureOP ω m Ω P_T σSq R_th) =
      fun P_T ↦ 1 - ∑ i : Fin 2,
        ω i *
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) :=
    funext fun P_T ↦ nakagamiMixtureOP_eq_regularizedUpperGamma hm P_T σSq R_th
  rw [hrew]
  have hterm : ∀ i : Fin 2,
      Tendsto (fun P_T ↦
        ω i *
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
        atTop (𝓝 (ω i)) := by
    intro i
    have hden : Tendsto (fun P_T : ℝ ↦ Ω i * (P_T / σSq)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (hΩ i) (Filter.Tendsto.atTop_div_const hσ tendsto_id)
    have harg :
        Tendsto (fun P_T : ℝ ↦ m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)))
          atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hcont : ContinuousAt (Real.regularizedUpperGamma (m i)) 0 :=
      (Real.continuous_regularizedUpperGamma (m i)).continuousAt
    have hgamma :
        Tendsto (fun P_T ↦
          Real.regularizedUpperGamma (m i)
            (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
          atTop (𝓝 1) := by
      have hcomp := hcont.tendsto.comp harg
      rwa [Real.regularizedUpperGamma_zero_right (hm i)] at hcomp
    simpa only [mul_one] using (tendsto_const_nhds (x := ω i)).mul hgamma
  have hsum :
      Tendsto (fun P_T : ℝ ↦
        ∑ i : Fin 2,
          ω i *
            Real.regularizedUpperGamma (m i)
              (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))))
        atTop (𝓝 1) := by
    simp_rw [Fin.sum_univ_two]
    have hω_pair : ω 0 + ω 1 = 1 := by simpa [Fin.sum_univ_two] using hω₁
    simpa only [hω_pair] using (hterm 0).add (hterm 1)
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum

end Proposition1

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity check instantiating an `M = 3`, `N = 6 × 6 = 36` RIS
configuration (`d_H = d_V = λ / 8`, `λ = 0.1`, `κ = 1`), non-degenerate correlated covariance
matrices `R`, `A β R`, `β_sd I_M`, a one-step EM parameter update preserving simplex weights and
positivity on distinct samples, and a strictly non-trivial outage probability `0 < OP < 1`. -/
theorem nonvacuity_ris_em_op_setup :
    let N_V : ℕ := 6
    let N_H : ℕ := 6
    let M : ℕ := 3
    let d : ℝ := 1 / 80
    let lam : ℝ := 1 / 10
    let β₁ : ℝ := 1 / 1000
    let β_sd : ℝ := 1 / 1000
    let κ : ℝ := 1
    let P_T : ℝ := 1
    let σSq : ℝ := 1 / 1000
    let R_th : ℝ := 1
    let ω : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let m : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let Ω : Fin 2 → ℝ := ![4 / 5, 7 / 5]
    let samples : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    (risSpatialCorrelation N_V N_H d d lam).PosSemidef ∧
    0 < risSpatialCorrelation N_V N_H d d lam 0 1 ∧
    risSpatialCorrelation N_V N_H d d lam 0 1 < 1 ∧
    (risChannelCovMatrix N_V N_H β₁ d d lam).PosSemidef ∧
    (directChannelCovMatrix M β_sd).PosSemidef ∧
    IsProbabilityMeasure (phaseErrorLaw κ) ∧
    IsProbabilityMeasure (nakagamiMixtureMeasure ω m Ω) ∧
    (∀ i, 0 ≤ (emStep samples ω m Ω).1 i) ∧
    ∑ i, (emStep samples ω m Ω).1 i = 1 ∧
    (∀ i, 0 < (emStep samples ω m Ω).2.1 i) ∧
    (∀ i, 0 < (emStep samples ω m Ω).2.2 i) ∧
    outageProb ω m Ω P_T σSq R_th = nakagamiMixtureOP ω m Ω P_T σSq R_th ∧
    0 < nakagamiMixtureOP ω m Ω P_T σSq R_th ∧
    nakagamiMixtureOP ω m Ω P_T σSq R_th < 1 := by
  intro N_V N_H M d lam β₁ β_sd κ P_T σSq R_th ω m Ω samples
  have hω₀ : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hωpos : ∀ i, 0 < ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hω₁ : ∑ i, ω i = 1 := by norm_num [ω, Fin.sum_univ_two]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hΩ : ∀ i, 0 < Ω i := fun i ↦ by fin_cases i <;> norm_num [Ω]
  have hsamp : ∀ j, 0 < samples j := fun j ↦ by fin_cases j <;> norm_num [samples]
  have hdist : ‖risElementPos N_V N_H d d 0 - risElementPos N_V N_H d d 1‖ = d := by
    rw [risElementPos_def, risElementPos_def, ← WithLp.toLp_sub, EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin 3,
        ‖(![(0 : ℝ), ((0 : ℕ) % N_H : ℕ) * d, ((0 : ℕ) / N_H : ℕ) * d] -
          ![0, ((1 : ℕ) % N_H : ℕ) * d, ((1 : ℕ) / N_H : ℕ) * d]) k‖ ^ 2 = d ^ 2 := by
      simp [N_H, Fin.sum_univ_three, d]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hsq, Real.sqrt_sq (by norm_num [d])]
  have hsinc_pos : 0 < risSpatialCorrelation N_V N_H d d lam 0 1 := by
    rw [risSpatialCorrelation_apply, hdist, risNormalizedSinc_of_ne_zero (by norm_num [d, lam])]
    have harg : 2 * d / lam = 1 / 4 := by norm_num [d, lam]
    rw [harg]
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) (by positivity)
    linarith [Real.pi_pos]
  have hsinc_lt : risSpatialCorrelation N_V N_H d d lam 0 1 < 1 := by
    rw [risSpatialCorrelation_apply, hdist, risNormalizedSinc_of_ne_zero (by norm_num [d, lam])]
    have harg : 2 * d / lam = 1 / 4 := by norm_num [d, lam]
    rw [harg]
    have hpi4 : 0 < Real.pi * (1 / 4) := by positivity
    exact (div_lt_one hpi4).mpr (Real.sin_lt hpi4)
  have hτ_pos : ∀ i j, 0 < emResponsibility ω m Ω samples i j := by
    intro i j
    rw [emResponsibility_def]
    refine div_pos (mul_pos (hωpos i) ((nakagamiPDFReal_pos_iff (hm i) (hΩ i)).mpr (hsamp j))) ?_
    exact lt_of_lt_of_le
      (mul_pos (hωpos 0) ((nakagamiPDFReal_pos_iff (hm 0) (hΩ 0)).mpr (hsamp j)))
      (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hω₀ l) (nakagamiPDFReal_nonneg _ _ _))
        (Finset.mem_univ 0))
  have hτ_nonneg : ∀ i j, 0 ≤ emResponsibility ω m Ω samples i j := fun i j ↦ (hτ_pos i j).le
  have hτ_sum : ∀ i, 0 < ∑ j : Fin 2, emResponsibility ω m Ω samples i j := fun i ↦ by
    rw [Fin.sum_univ_two]
    exact add_pos (hτ_pos i 0) (hτ_pos i 1)
  have hΔ_pos : ∀ i, 0 <
      emDelta (fun i' j ↦ emResponsibility ω m Ω samples i' j)
        (emScaleUpdate (fun i' j ↦ emResponsibility ω m Ω samples i' j) samples i) samples i := by
    intro i
    refine emDelta_pos_of_exists_ne (hτ_nonneg i) (hτ_sum i) hsamp ?_
    refine ⟨0, 1, hτ_pos i 0, hτ_pos i 1, ?_⟩
    norm_num [samples]
  have hstep_sim := emStep_weights_simplex (by decide : 0 < (2 : ℕ)) hsamp hω₀ hω₁ hm hΩ
  have hΩ'_pos : ∀ i, 0 < (emStep samples ω m Ω).2.2 i := by
    intro i
    rw [emStep_def]
    exact emScaleUpdate_pos (hτ_nonneg i) (hτ_sum i) hsamp
  have hm'_pos : ∀ i, 0 < (emStep samples ω m Ω).2.1 i := by
    intro i
    rw [emStep_def]
    exact emShapeUpdate_pos (hΔ_pos i)
  have hP_pos : 0 < P_T := by norm_num [P_T]
  have hσ_pos : 0 < σSq := by norm_num [σSq]
  have hop_eq := proposition_1_outageProbability hω₀ hω₁ hm hΩ hP_pos hσ_pos R_th
  have hx_pos : ∀ i, 0 < m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq)) := by
    intro i
    have hnum : (2 : ℝ) ^ R_th - 1 = 1 := by norm_num [R_th]
    rw [hnum, mul_one]
    exact div_pos (hm i) (mul_pos (hΩ i) (div_pos (by norm_num [P_T]) (by norm_num [σSq])))
  have hop_pos : 0 < nakagamiMixtureOP ω m Ω P_T σSq R_th := by
    rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
    have hlt :
        ∑ i : Fin 2,
            ω i *
              Real.regularizedUpperGamma (m i)
                (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) <
          ∑ i : Fin 2, ω i := by
      refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_univ 0, ?_⟩
      · intro i _
        exact mul_le_of_le_one_right (hω₀ i) (Real.regularizedUpperGamma_le_one _ _)
      · exact mul_lt_of_lt_one_right (hωpos 0)
          (Real.regularizedUpperGamma_lt_one (hm 0) (hx_pos 0))
    linarith
  have hop_lt : nakagamiMixtureOP ω m Ω P_T σSq R_th < 1 := by
    rw [nakagamiMixtureOP_eq_regularizedUpperGamma hm]
    have hpos_sum :
        0 <
          ∑ i : Fin 2,
            ω i *
              Real.regularizedUpperGamma (m i)
                (m i * ((2 : ℝ) ^ R_th - 1) / (Ω i * (P_T / σSq))) := by
      rw [Fin.sum_univ_two]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (hωpos 0) (Real.regularizedUpperGamma_pos (hm 0) _))
        (mul_nonneg (hω₀ 1) (Real.regularizedUpperGamma_nonneg (m 1) _))
    linarith
  refine ⟨posSemidef_risSpatialCorrelation N_V N_H d d lam, hsinc_pos, hsinc_lt,
    posSemidef_risChannelCovMatrix N_V N_H (by norm_num [β₁]) (by norm_num [d])
      (by norm_num [d]) lam,
    posSemidef_directChannelCovMatrix M (by norm_num [β_sd]),
    isProbabilityMeasure_phaseErrorLaw (by norm_num [κ]),
    isProbabilityMeasure_nakagamiMixtureMeasure hω₀ hω₁ hm hΩ,
    hstep_sim.1, hstep_sim.2, hm'_pos, hΩ'_pos, hop_eq, hop_pos, hop_lt⟩

end NonVacuity

end Papers.arxiv_2103_13525
