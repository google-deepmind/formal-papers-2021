module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.DestinationSNR
public import Papers.arxiv_2112_08985.SpatialPathLossLaw

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Density

/-!
# First-Principles Probability Laws of Instantaneous and Fixed-Distance Destination SNR

Derives the pushforward probability laws (`HasLaw`, `HasPDF`, and Lebesgue `pdf`) of the
instantaneous destination SNR $\gamma_D = \bar{\gamma} X / Y$ (Section II, Proposition 1, Eq. (3)
 and Eq. (8)) and the fixed-distance phase-error-only SNR
$\gamma_D = \bar{\gamma} X$ (Section III, Remark 1, Eq. (14) ) from the
underlying fading and stochastic-geometry laws in `ChannelDistributions` and `SpatialPathLossLaw`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology Real ENNReal

namespace Papers.arxiv_2112_08985

/-- The path-loss measure `volume.withDensity (ENNReal.ofReal ∘ pathLossPDF R₁ R₂ δ)` is a
probability measure for `0 ≤ R₁ < R₂` and `0 < δ`. -/
theorem isProbabilityMeasure_pathLossMeasure {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) := by
  refine ⟨?_⟩
  have hle : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁ hR.le hδ.le
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ (2 / δ - 1)) (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact intervalIntegral.intervalIntegrable_rpow'
      (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)
  have hint_Icc : IntegrableOn (pathLossPDF R₁ R₂ δ) (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    refine IntegrableOn.congr_fun (hint_Ioc.const_mul (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))))
      (fun y hy ↦ ?_) measurableSet_Ioc
    rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]; ring
  have hind_eq : (Icc (R₁ ^ δ) (R₂ ^ δ)).indicator (pathLossPDF R₁ R₂ δ) = pathLossPDF R₁ R₂ δ := by
    ext y
    by_cases hy : y ∈ Icc (R₁ ^ δ) (R₂ ^ δ)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, pathLossPDF_of_notMem hy]
  have hint : Integrable (pathLossPDF R₁ R₂ δ) := by
    rw [← hind_eq, integrable_indicator_iff measurableSet_Icc]
    exact hint_Icc
  have hnn : 0 ≤ᵐ[volume] pathLossPDF R₁ R₂ δ := ae_of_all _ fun _ ↦ pathLossPDF_nonneg hR₁ hR hδ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← hind_eq,
    integral_indicator measurableSet_Icc, integral_pathLossPDF hR₁ hR hδ, ENNReal.ofReal_one]

/-- The destination SNR measure `volume.withDensity (ENNReal.ofReal ∘ destinationSNRPDF ...)` is
a probability measure for `0 < L`, `0 < δ`, `0 < γBar`, and `0 ≤ R₁ < R₂`. -/
theorem isProbabilityMeasure_destinationSNRMeasure {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IsProbabilityMeasure
      (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) := by
  refine ⟨?_⟩
  have hnn : ∀ᵐ γ ∂(volume : Measure ℝ), 0 ≤ destinationSNRPDF L δ γBar R₁ R₂ γ :=
    ae_of_all _ fun _ ↦ destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR _
  have hind_eq : (Ioi (0 : ℝ)).indicator (destinationSNRPDF L δ γBar R₁ R₂) =
      destinationSNRPDF L δ γBar R₁ R₂ := by
    ext γ
    by_cases hγ : 0 < γ
    · rw [Set.indicator_of_mem hγ]
    · rw [Set.indicator_of_notMem hγ, destinationSNRPDF_of_nonpos (not_lt.mp hγ)]
  have hint : Integrable (destinationSNRPDF L δ γBar R₁ R₂) := by
    rw [← hind_eq, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_destinationSNRPDF hL hδ hγBar hR₁ hR
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← hind_eq,
    integral_indicator measurableSet_Ioi, integral_destinationSNRPDF hL hδ hγBar hR₁ hR,
    ENNReal.ofReal_one]

/-- Under independent `X ~ cascadedGainMeasure L` (`0 < L`) and `Y ~ pathLossPDF R₁ R₂ δ`
(`0 ≤ R₁ < R₂`, `0 < δ`), the instantaneous destination SNR `γ_D = γBar * (X / Y)` (`0 < γBar`)
has law `volume.withDensity (ENNReal.ofReal ∘ destinationSNRPDF L δ γBar R₁ R₂)` (Proposition 1,
Eq. (3) and Eq. (8)). -/
theorem hasLaw_instantaneousSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hX : HasLaw X (cascadedGainMeasure L) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ γBar * (X ω / Y ω))
      (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) P := by
  let μX : Measure ℝ := cascadedGainMeasure L
  let μY : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_cascadedGainMeasure hL
  have _ : IsProbabilityMeasure μY := isProbabilityMeasure_pathLossMeasure hR₁ hR hδ
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure_iff.mpr inferInstance
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P := hind.hasLaw_prod hX hY
  have hmeas_q : Measurable fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2) := by fun_prop
  suffices hmap : (μX.prod μY).map (fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) =
      volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) from
    (⟨hmeas_q.aemeasurable, hmap⟩ :
        HasLaw (fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2))
          (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ))
          (μX.prod μY)).fun_comp hXY
  ext s hs
  have hmeas_ind' : Measurable (fun p : ℝ × ℝ ↦
      ((fun q : ℝ × ℝ ↦ γBar * (q.1 / q.2)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    Measurable.indicator measurable_const (hs.preimage hmeas_q)
  rw [Measure.map_apply hmeas_q hs, ← lintegral_indicator_one (hs.preimage hmeas_q)]
  change (∫⁻ p, ((fun q : ℝ × ℝ ↦ γBar * (q.1 / q.2)) ⁻¹' s).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μX.prod μY)) = _
  rw [lintegral_prod_symm _ hmeas_ind'.aemeasurable]
  have hrhs : (volume.withDensity fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) s =
      ∫⁻ γ in Ioi (0 : ℝ),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ *
          ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    have hcongr : s.indicator (fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ)) =
        fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ := by
      ext γ; by_cases hγ : γ ∈ s <;> simp [hγ]
    have hae0 : ∀ᵐ γ ∂volume.restrict (Iic (0 : ℝ)),
        ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ = 0 := by
      filter_upwards [self_mem_ae_restrict measurableSet_Iic] with γ (hγ : γ ≤ 0)
      simp [destinationSNRPDF_of_nonpos hγ]
    have hzero : ∫⁻ γ in Iic (0 : ℝ),
        ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ = 0 := by
      rw [lintegral_congr_ae hae0, lintegral_zero]
    have hunion : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
    rw [hcongr]
    conv_lhs =>
      rw [← setLIntegral_univ, ← hunion, lintegral_union measurableSet_Ioi hdisj, hzero, zero_add]
    exact setLIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ mul_comm _ _
  have hinner : ∀ y ∈ Ioc (R₁ ^ δ) (R₂ ^ δ),
      (∫⁻ x, ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μX) =
        ∫⁻ γ in Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ *
          ENNReal.ofReal ((y / γBar) * cascadedGainPDF L (γ * y / γBar)) := by
    intro y hy
    have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    let φ : ℝ → ℝ≥0∞ := fun x ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γBar * (x / y)) * ENNReal.ofReal (cascadedGainPDF L x)
    have h_with : (∫⁻ x, ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μX) =
        ∫⁻ x in Ioi (0 : ℝ), φ x := by
      have hmeas_xy : Measurable fun x : ℝ ↦
          ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (x, y) :=
        hmeas_ind'.comp measurable_prodMk_right
      rw [show μX = volume.withDensity fun x ↦ ENNReal.ofReal (cascadedGainPDF L x) from
          cascadedGainMeasure_def L,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_cascadedGainPDF L).ennreal_ofReal
          hmeas_xy]
      simp only [Pi.mul_apply]
      have hae0 : ∀ᵐ x ∂volume.restrict (Iic (0 : ℝ)),
          ENNReal.ofReal (cascadedGainPDF L x) *
            ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := by
        filter_upwards [self_mem_ae_restrict measurableSet_Iic] with x (hx : x ≤ 0)
        simp [cascadedGainPDF_of_nonpos hx]
      have hzero : ∫⁻ x in Iic (0 : ℝ),
          ENNReal.ofReal (cascadedGainPDF L x) *
            ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := by
        rw [lintegral_congr_ae hae0, lintegral_zero]
      have hunion : (Iic (0 : ℝ) ∪ Ioi 0) = univ := Iic_union_Ioi
      have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2
      rw [← setLIntegral_univ, ← hunion, lintegral_union measurableSet_Ioi hdisj, hzero, zero_add]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [φ]
      by_cases hmem : γBar * (x / y) ∈ s <;> simp [hmem, mul_comm]
    have himg : (fun γ : ℝ ↦ (y / γBar) * γ) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi]
      have hc : 0 < y / γBar := div_pos hy0 hγBar
      exact ⟨fun ⟨γ, hγ, hγx⟩ ↦ hγx ▸ mul_pos hc hγ,
        fun hx ↦ ⟨x / (y / γBar), div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
    have hderiv : ∀ γ ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ ↦ (y / γBar) * t) (y / γBar) (Ioi 0) γ := fun γ _ ↦
      (((hasDerivAt_id γ).const_mul (y / γBar)).congr_deriv (by ring)).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ ↦ (y / γBar) * t) (Ioi 0) :=
      fun _ _ _ _ heq ↦ mul_left_cancel₀ (div_pos hy0 hγBar).ne' heq
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj φ
    rw [himg] at hcov
    rw [h_with, hcov]
    refine setLIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    have harg1 : γBar * ((y / γBar * γ) / y) = γ := by field_simp [hγBar.ne', hy0.ne']
    have harg2 : (y / γBar) * γ = γ * y / γBar := by ring
    have hc_nn : 0 ≤ y / γBar := (div_pos hy0 hγBar).le
    dsimp only [φ]
    rw [abs_of_nonneg hc_nn, harg1, harg2, ← mul_assoc, mul_comm (ENNReal.ofReal (y / γBar)),
      mul_assoc, ← ENNReal.ofReal_mul hc_nn]
  have houter_meas : Measurable fun y : ℝ ↦
      ∫⁻ x, ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μX :=
    hmeas_ind'.lintegral_prod_left'
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_pathLossPDF R₁ R₂ δ).ennreal_ofReal
      houter_meas]
  simp only [Pi.mul_apply]
  have h_Ioc : (∫⁻ y, ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) *
        ∫⁻ x, ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μX) =
      ∫⁻ y in Ioc (R₁ ^ δ) (R₂ ^ δ),
        ∫⁻ γ in Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ *
          ENNReal.ofReal ((1 / γBar) *
            (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y)) := by
    have hae_eq : (fun y : ℝ ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y) *
          ∫⁻ x, ((fun p : ℝ × ℝ ↦ γBar * (p.1 / p.2)) ⁻¹' s).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μX) =ᵐ[volume]
        (Ioc (R₁ ^ δ) (R₂ ^ δ)).indicator fun y : ℝ ↦
          ∫⁻ γ in Ioi (0 : ℝ), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ *
            ENNReal.ofReal ((1 / γBar) *
              (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y)) := by
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ R₁ ^ δ := ae_iff.mpr (by simp)
      filter_upwards [hne] with y hy_ne
      by_cases hy : y ∈ Ioc (R₁ ^ δ) (R₂ ^ δ)
      · rw [Set.indicator_of_mem hy, hinner y hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
        have hpl_nn : 0 ≤ pathLossPDF R₁ R₂ δ y := pathLossPDF_nonneg hR₁ hR hδ
        rw [mul_left_comm (ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)),
          ← ENNReal.ofReal_mul hpl_nn]
        congr 2; ring
      · have hy_not : y ∉ Icc (R₁ ^ δ) (R₂ ^ δ) :=
          fun hm ↦ hy ⟨lt_of_le_of_ne hm.1 hy_ne.symm, hm.2⟩
        rw [Set.indicator_of_notMem hy, pathLossPDF_of_notMem hy_not, ENNReal.ofReal_zero,
          zero_mul]
    rw [lintegral_congr_ae hae_eq, lintegral_indicator measurableSet_Ioc]
  have hswap_meas : Measurable (Function.uncurry fun y γ : ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) γ *
        ENNReal.ofReal ((1 / γBar) *
          (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y))) := by
    change Measurable fun p : ℝ × ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
        ENNReal.ofReal ((1 / γBar) *
          (p.1 * cascadedGainPDF L (p.2 * p.1 / γBar) * pathLossPDF R₁ R₂ δ p.1))
    have hm_ind : Measurable fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 :=
      (Measurable.indicator measurable_const hs).comp measurable_snd
    have hm_cg : Measurable fun p : ℝ × ℝ ↦ cascadedGainPDF L (p.2 * p.1 / γBar) :=
      (measurable_cascadedGainPDF L).comp
        ((measurable_snd.mul measurable_fst).div_const γBar)
    have hm_pl : Measurable fun p : ℝ × ℝ ↦ pathLossPDF R₁ R₂ δ p.1 :=
      (measurable_pathLossPDF R₁ R₂ δ).comp measurable_fst
    exact hm_ind.mul
      ((measurable_const.mul ((measurable_fst.mul hm_cg).mul hm_pl)).ennreal_ofReal)
  rw [h_Ioc, lintegral_lintegral_swap hswap_meas.aemeasurable, hrhs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
  have hconst_meas : Measurable fun y : ℝ ↦
      ENNReal.ofReal ((1 / γBar) *
        (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y)) := by
    have hm_cg : Measurable fun y : ℝ ↦ cascadedGainPDF L (γ * y / γBar) :=
      (measurable_cascadedGainPDF L).comp ((measurable_const.mul measurable_id).div_const γBar)
    exact (measurable_const.mul
      ((measurable_id.mul hm_cg).mul (measurable_pathLossPDF R₁ R₂ δ))).ennreal_ofReal
  rw [lintegral_const_mul _ hconst_meas]
  congr 1
  have hR₁δ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁ δ
  have hc : 0 < γ / (4 * γBar) := div_pos hγ (mul_pos (by norm_num) hγBar)
  have h1 : -(L - 1) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have h2 : -(0 : ℝ) < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hint_mg := (integrableOn_Ioi_rpow_mul_meijerG0220_mul h1 h2 hc).mono_set
    (show Ioc (R₁ ^ δ) (R₂ ^ δ) ⊆ Ioi 0 from fun _ hy ↦ hR₁δ.trans_lt hy.1)
  have hint_y : IntegrableOn (fun y : ℝ ↦
      (1 / γBar) * (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y))
      (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
    refine IntegrableOn.congr_fun
      (hint_mg.const_mul ((1 / γBar) * (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)))))
      (fun y hy ↦ ?_) measurableSet_Ioc
    have hy_pos : 0 < y := hR₁δ.trans_lt hy.1
    rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩, cascadedGainPDF_eq_meijerG0220]
    have hy_pow : y * y ^ (2 / δ - 1) = y ^ ((1 + 2 / δ) - 1) := by
      have ha := (Real.rpow_add hy_pos 1 (2 / δ - 1)).symm
      rw [Real.rpow_one, ← add_sub_assoc] at ha; exact ha
    have hconst : (1 / (4 * Real.Gamma L)) * (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) =
        1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) := by
      rw [div_mul_div_comm, show (1 : ℝ) * 2 = 2 * 1 by ring,
        show 4 * Real.Gamma L * (δ * (R₂ ^ 2 - R₁ ^ 2)) =
          2 * (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    rw [show (γ * y / γBar) / 4 = (γ / (4 * γBar)) * y by ring]
    refine ( ?_ : _ = _ ).symm
    calc (1 / γBar) * (y * ((1 / (4 * Real.Gamma L)) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y)) *
            (2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2))))
        = (1 / γBar) * (((1 / (4 * Real.Gamma L)) * (2 / (δ * (R₂ ^ 2 - R₁ ^ 2)))) *
            ((y * y ^ (2 / δ - 1)) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y))) := by ring
      _ = ((1 / γBar) * (1 / (2 * δ * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2)))) *
            (y ^ (1 + 2 / δ - 1) * meijerG0220 (L - 1) 0 (γ / (4 * γBar) * y)) := by
          rw [hconst, hy_pow]; ring
  have hnn_y : ∀ᵐ y ∂volume.restrict (Ioc (R₁ ^ δ) (R₂ ^ δ)),
      0 ≤ (1 / γBar) * (y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
    have hy0 : 0 ≤ y := hR₁δ.trans hy.1.le
    exact mul_nonneg (one_div_nonneg.mpr hγBar.le)
      (mul_nonneg (mul_nonneg hy0 (cascadedGainPDF_nonneg hL)) (pathLossPDF_nonneg hR₁ hR hδ))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y, integral_const_mul,
    ← integral_Icc_eq_integral_Ioc, ← destinationSNRIntegralPDF_of_pos hγ,
    destinationSNRIntegralPDF_eq_destinationSNRPDF hL hδ hγBar hR₁ hR.le]

/-- `HasPDF` consequence for the destination SNR `γ_D = γBar * (X / Y)` (Eq. (3)). -/
theorem hasPDF_instantaneousSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hX : HasLaw X (cascadedGainMeasure L) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P)
    (hind : IndepFun X Y P) :
    HasPDF (fun ω ↦ γBar * (X ω / Y ω)) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_destinationSNRPDF L δ γBar R₁ R₂).ennreal_ofReal.aemeasurable
    (hasLaw_instantaneousSNR hL hδ hγBar hR₁ hR hX hY hind)

/-- The Lebesgue PDF of the destination SNR `γ_D = γBar * (X / Y)` agrees a.e. with
`destinationSNRPDF L δ γBar R₁ R₂` (Proposition 1, Eq. (3) and Eq. (8)). -/
theorem pdf_instantaneousSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hX : HasLaw X (cascadedGainMeasure L) P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (pathLossPDF R₁ R₂ δ y)) P)
    (hind : IndepFun X Y P) :
    pdf (fun ω ↦ γBar * (X ω / Y ω)) P =ᵐ[volume]
      fun γ ↦ ENNReal.ofReal (destinationSNRPDF L δ γBar R₁ R₂ γ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_destinationSNRPDF L δ γBar R₁ R₂).ennreal_ofReal.aemeasurable
    (hasLaw_instantaneousSNR hL hδ hγBar hR₁ hR hX hY hind)

/-- Pushforward law of the fixed-distance destination SNR `γ_D = γBar * X` (`0 < γBar`):
if `X ~ cascadedGainMeasure L`, then `γ_D` has law
`volume.withDensity (ENNReal.ofReal ∘ fixedDistanceSNRPDF L γBar)` (Remark 1, Eq. (14)). -/
theorem hasLaw_fixedDistanceSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {L γBar : ℝ} (hγBar : 0 < γBar)
    (hX : HasLaw X (cascadedGainMeasure L) P) :
    HasLaw (fun ω ↦ γBar * X ω)
      (volume.withDensity fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ)) P := by
  have hmeas_mul : Measurable fun x : ℝ ↦ γBar * x := measurable_const.mul measurable_id
  suffices hmap : (cascadedGainMeasure L).map (fun x : ℝ ↦ γBar * x) =
      volume.withDensity fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ) from
    (⟨hmeas_mul.aemeasurable, hmap⟩ :
        HasLaw (fun x : ℝ ↦ γBar * x)
          (volume.withDensity fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ))
          (cascadedGainMeasure L)).fun_comp hX
  ext s hs
  rw [Measure.map_apply hmeas_mul hs, ← lintegral_indicator_one (hs.preimage hmeas_mul),
    cascadedGainMeasure_def]
  change (∫⁻ x, ((fun t : ℝ ↦ γBar * t) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂
      (volume.withDensity fun x ↦ ENNReal.ofReal (cascadedGainPDF L x))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_cascadedGainPDF L).ennreal_ofReal
      (Measurable.indicator measurable_const (hs.preimage hmeas_mul)),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  simp only [Pi.mul_apply]
  have himg : (fun γ : ℝ ↦ γBar⁻¹ * γ) '' univ = univ := by
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨γBar * x, inv_mul_cancel_left₀ hγBar.ne' x⟩⟩
  have hderiv : ∀ γ ∈ univ, HasDerivWithinAt (fun t : ℝ ↦ γBar⁻¹ * t) γBar⁻¹ univ γ :=
    fun γ _ ↦ (((hasDerivAt_id γ).const_mul γBar⁻¹).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ γBar⁻¹ * t) univ :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ (inv_ne_zero hγBar.ne') heq
  let φ : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (cascadedGainPDF L x) *
      ((fun t : ℝ ↦ γBar * t) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj φ
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
  change (∫⁻ x, φ x) = _
  rw [hcov]
  refine lintegral_congr fun γ ↦ ?_
  dsimp only [φ]
  rw [abs_of_pos (inv_pos.mpr hγBar)]
  have hmul_inv : γBar * (γBar⁻¹ * γ) = γ := mul_inv_cancel_left₀ hγBar.ne' γ
  have hdiv : γBar⁻¹ * γ = γ / γBar := by rw [div_eq_inv_mul]
  by_cases hγ : γ ∈ s
  · rw [Set.indicator_of_mem (by simpa [hmul_inv] using hγ), mul_one,
      Set.indicator_of_mem hγ, fixedDistanceSNRPDF_def, one_div, hdiv,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hγBar.le)]
  · rw [Set.indicator_of_notMem (by simpa [hmul_inv] using hγ), mul_zero, mul_zero,
      Set.indicator_of_notMem hγ]

/-- `HasPDF` consequence for the fixed-distance SNR `γ_D = γBar * X` (Remark 1, Eq. (14)). -/
theorem hasPDF_fixedDistanceSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {L γBar : ℝ} (hγBar : 0 < γBar)
    (hX : HasLaw X (cascadedGainMeasure L) P) :
    HasPDF (fun ω ↦ γBar * X ω) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_fixedDistanceSNRPDF L γBar).ennreal_ofReal.aemeasurable
    (hasLaw_fixedDistanceSNR hγBar hX)

/-- The Lebesgue PDF of the fixed-distance SNR `γ_D = γBar * X` agrees a.e. with
`fixedDistanceSNRPDF L γBar` (Remark 1, Eq. (14)). -/
theorem pdf_fixedDistanceSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {L γBar : ℝ} (hγBar : 0 < γBar)
    (hX : HasLaw X (cascadedGainMeasure L) P) :
    pdf (fun ω ↦ γBar * X ω) P =ᵐ[volume] fun γ ↦ ENNReal.ofReal (fixedDistanceSNRPDF L γBar γ) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_fixedDistanceSNRPDF L γBar).ennreal_ofReal.aemeasurable
    (hasLaw_fixedDistanceSNR hγBar hX)

end Papers.arxiv_2112_08985

end
