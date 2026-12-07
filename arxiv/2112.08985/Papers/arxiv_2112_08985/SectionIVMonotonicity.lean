module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.EffectiveRate

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section IV Exact Monotonicities and Fixed-Distance vs. Location-Uncertainty Comparisons

Formalization of the Section IV exact monotonicities and fixed-distance benchmark comparisons
(Figs. 2, 4, and 6) for Kong, Kisseleff, Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate
of RIS-aided Networks with Location and Phase Estimation Uncertainty* (`arXiv:2112.08985v2`):

* Exact monotonicity in average first-hop SNR $\bar{\gamma}$ and transmit SNR $\rho$ (`Fig. 2`,
  `Fig. 6`): `strictMonoOn_effectiveRateClosedForm_γBar`,
  `strictMonoOn_effectiveRateClosedForm_ρ`, and
  `strictMonoOn_effectiveRatePhaseErrorClosedForm_γBar`.
* Exact antitonicity in delay-QoS exponent $A$ and buffer decay rate $\theta$ (`Fig. 4`):
  `strictAntiOn_effectiveRateClosedForm_A` and `strictAntiOn_effectiveRateClosedForm_θ` via strict
  Jensen's inequality on the destination SNR law.
* Conditional path-loss expectation decomposition and fixed-distance vs. annular uncertainty
  comparisons (`Fig. 6`): `effectiveRateMomentClosedForm_eq_integral_phaseError`,
  `effectiveRatePhaseErrorClosedForm_lt_effectiveRateClosedForm`, and
  `effectiveRateClosedForm_lt_effectiveRatePhaseErrorClosedForm`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real ENNReal

namespace Papers.arxiv_2112_08985

private lemma strictAntiOn_effectiveRateFromMoment_mono {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (effectiveRateFromMoment A) (Ioi 0) := by
  intro M₁ hM₁ M₂ _ hlt
  rw [effectiveRateFromMoment_def, effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hM₁ hlt) (one_div_pos.mpr hA)

/-! ### 1. Exact SNR Monotonicity ($\bar{\gamma}$, $\rho$, Fig. 2 & Fig. 6) -/

/-- Scaling identity rewriting `effectiveRateMomentClosedForm A L δ γBar R₁ R₂` as an integral
against the unit-SNR destination density `destinationSNRPDF L δ 1 R₁ R₂`. -/
theorem effectiveRateMomentClosedForm_eq_integral_unit {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRateMomentClosedForm A L δ γBar R₁ R₂ =
      ∫ u in Ioi (0 : ℝ), (1 + γBar * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u := by
  rw [← effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR,
    effectiveRateMomentIntegral_def]
  have hsub : (fun u : ℝ ↦ γBar * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext γ; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, huγ⟩ ↦ huγ ▸ mul_pos hγBar hu,
      fun hγ ↦ ⟨γ / γBar, div_pos hγ hγBar, mul_div_cancel₀ γ hγBar.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ γBar * t) γBar (Ioi 0) u := fun u _ ↦
    (((hasDerivAt_id u).const_mul γBar).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ γBar * t) (Ioi 0) :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ hγBar.ne' heq
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun γ : ℝ ↦ (1 + γ) ^ (-A) * destinationSNRPDF L δ γBar R₁ R₂ γ)
  rw [hsub] at heq
  rw [heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hγu : 0 < γBar * u := mul_pos hγBar hu
  rw [smul_eq_mul, abs_of_pos hγBar, destinationSNRPDF_of_pos hγu, destinationSNRPDF_of_pos hu]
  have harg₁ : R₁ ^ δ * (γBar * u) / (4 * γBar) = R₁ ^ δ * u / (4 * 1) := by
    field_simp [hγBar.ne']
  have harg₂ : R₂ ^ δ * (γBar * u) / (4 * γBar) = R₂ ^ δ * u / (4 * 1) := by
    field_simp [hγBar.ne']
  rw [harg₁, harg₂]
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  have hG : Real.Gamma L ≠ 0 := (Real.Gamma_pos_of_pos hL).ne'
  field_simp [hγBar.ne', hδ.ne', hG, hsq]

private lemma integrableOn_unit_scaled_snr {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IntegrableOn (fun u : ℝ ↦ (1 + γBar * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u)
      (Ioi 0) := by
  refine (integrableOn_destinationSNRPDF hL hδ zero_lt_one hR₁ hR).mono'
    ((by fun_prop : Measurable fun u : ℝ ↦
      (1 + γBar * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u).aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
  have hpdf := destinationSNRPDF_nonneg hL hδ zero_lt_one hR₁ hR u
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hpdf)]
  have hle : (1 + γBar * u) ^ (-A) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [mul_pos hγBar hu]) hA.le)
  calc (1 + γBar * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u
      ≤ 1 * destinationSNRPDF L δ 1 R₁ R₂ u := mul_le_mul_of_nonneg_right hle hpdf
    _ = destinationSNRPDF L δ 1 R₁ R₂ u := one_mul _

/-- Strict antitonicity of the closed-form moment $\mathcal{M}_{\mathrm{cf}}$ with respect to
the average first-hop SNR $\bar{\gamma} > 0$. -/
theorem strictAntiOn_effectiveRateMomentClosedForm_γBar {A L δ R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictAntiOn (fun γBar : ℝ ↦ effectiveRateMomentClosedForm A L δ γBar R₁ R₂) (Ioi 0) := by
  intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
  dsimp only
  rw [effectiveRateMomentClosedForm_eq_integral_unit hA hL hδ hγ₁ hR₁ hR,
    effectiveRateMomentClosedForm_eq_integral_unit hA hL hδ hγ₂ hR₁ hR, ← sub_pos,
    ← integral_sub (integrableOn_unit_scaled_snr hA hL hδ hγ₁ hR₁ hR)
      (integrableOn_unit_scaled_snr hA hL hδ hγ₂ hR₁ hR),
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun u : ℝ ↦ (1 + γ₁ * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u -
          (1 + γ₂ * u) ^ (-A) * destinationSNRPDF L δ 1 R₁ R₂ u) := by
      intro u (hu : 0 < u)
      have hrp : (1 + γ₂ * u) ^ (-A) < (1 + γ₁ * u) ^ (-A) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) A)
          (Real.rpow_lt_rpow (by positivity) (by nlinarith) hA)
      have hdiff : 0 < ((1 + γ₁ * u) ^ (-A) - (1 + γ₂ * u) ^ (-A)) *
          destinationSNRPDF L δ 1 R₁ R₂ u :=
        mul_pos (sub_pos.mpr hrp) (destinationSNRPDF_pos hL hδ zero_lt_one hR₁ hR hu)
      rw [sub_mul] at hdiff; exact hdiff.ne'
    rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun u (hu : 0 < u) ↦ ?_
    have hrp : (1 + γ₂ * u) ^ (-A) ≤ (1 + γ₁ * u) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.mpr hA.le)
    have hdiff : 0 ≤ ((1 + γ₁ * u) ^ (-A) - (1 + γ₂ * u) ^ (-A)) *
        destinationSNRPDF L δ 1 R₁ R₂ u :=
      mul_nonneg (sub_nonneg.mpr hrp) (destinationSNRPDF_nonneg hL hδ zero_lt_one hR₁ hR u)
    rw [sub_mul] at hdiff; exact hdiff
  · exact (integrableOn_unit_scaled_snr hA hL hδ hγ₁ hR₁ hR).sub
      (integrableOn_unit_scaled_snr hA hL hδ hγ₂ hR₁ hR)

/-- Strict monotonicity of the exact effective rate $\mathcal{R}$ with respect to $\bar{\gamma} > 0$
(Section IV, Fig. 2 and Fig. 6). -/
theorem strictMonoOn_effectiveRateClosedForm_γBar {A L δ R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictMonoOn (fun γBar : ℝ ↦ effectiveRateClosedForm A L δ γBar R₁ R₂) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [effectiveRateClosedForm_def, effectiveRateClosedForm_def]
  exact strictAntiOn_effectiveRateFromMoment_mono hA
    (effectiveRateMomentClosedForm_pos hA hL hδ hγ₂ hR₁ hR)
    (effectiveRateMomentClosedForm_pos hA hL hδ hγ₁ hR₁ hR)
    (strictAntiOn_effectiveRateMomentClosedForm_γBar hA hL hδ hR₁ hR hγ₁ hγ₂ hlt)

/-- Strict monotonicity of the exact effective rate $\mathcal{R}$ with respect to transmit SNR
$\rho > 0$ for fixed first-hop distance $d_{SR} > 0$ (Section IV, Fig. 2 and Fig. 6). -/
theorem strictMonoOn_effectiveRateClosedForm_ρ {A L δ d_SR R₁ R₂ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hd_SR : 0 < d_SR) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictMonoOn (fun ρ : ℝ ↦ effectiveRateClosedForm A L δ (avgFirstHopSNR ρ d_SR δ) R₁ R₂)
      (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  refine strictMonoOn_effectiveRateClosedForm_γBar hA hL hδ hR₁ hR
    (avgFirstHopSNR_pos hρ₁ hd_SR δ) (avgFirstHopSNR_pos hρ₂ hd_SR δ) ?_
  rw [avgFirstHopSNR_def, avgFirstHopSNR_def]
  exact div_lt_div_of_pos_right hlt (Real.rpow_pos_of_pos hd_SR δ)

/-- Scaling identity for `effectiveRatePhaseErrorMomentClosedForm A L γBar`. -/
theorem effectiveRatePhaseErrorMomentClosedForm_eq_integral_unit {A L γBar : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hγBar : 0 < γBar) :
    effectiveRatePhaseErrorMomentClosedForm A L γBar =
      ∫ u in Ioi (0 : ℝ), (1 + γBar * u) ^ (-A) * cascadedGainPDF L u := by
  rw [← effectiveRatePhaseErrorMomentIntegral_eq_closedForm hA hL hγBar,
    effectiveRatePhaseErrorMomentIntegral_def]
  have hsub : (fun u : ℝ ↦ γBar * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext γ; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, huγ⟩ ↦ huγ ▸ mul_pos hγBar hu,
      fun hγ ↦ ⟨γ / γBar, div_pos hγ hγBar, mul_div_cancel₀ γ hγBar.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ γBar * t) γBar (Ioi 0) u := fun u _ ↦
    (((hasDerivAt_id u).const_mul γBar).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ γBar * t) (Ioi 0) :=
    fun _ _ _ _ heq ↦ mul_left_cancel₀ hγBar.ne' heq
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun γ : ℝ ↦ (1 + γ) ^ (-A) * fixedDistanceSNRPDF L γBar γ)
  rw [hsub] at heq
  rw [heq]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [smul_eq_mul, abs_of_pos hγBar, fixedDistanceSNRPDF_def, mul_div_cancel_left₀ _ hγBar.ne']
  field_simp [hγBar.ne']

/-- Strict monotonicity of the phase-error-only effective rate $\mathcal{R}_{\mathrm{err}}$ with
respect to $\bar{\gamma} > 0$. -/
theorem strictMonoOn_effectiveRatePhaseErrorClosedForm_γBar {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    StrictMonoOn (fun γBar : ℝ ↦ effectiveRatePhaseErrorClosedForm A L γBar) (Ioi 0) := by
  intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
  dsimp only
  have hint : ∀ {g : ℝ}, 0 < g →
      IntegrableOn (fun u : ℝ ↦ (1 + g * u) ^ (-A) * cascadedGainPDF L u) (Ioi 0) := by
    intro g hg
    refine (integrableOn_cascadedGainPDF hL).mono'
      ((by fun_prop : Measurable fun u : ℝ ↦
        (1 + g * u) ^ (-A) * cascadedGainPDF L u).aestronglyMeasurable) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u (hu : 0 < u)
    have hpdf := cascadedGainPDF_nonneg (x := u) hL
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hpdf)]
    have hle : (1 + g * u) ^ (-A) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by nlinarith [mul_pos hg hu]) hA.le)
    calc (1 + g * u) ^ (-A) * cascadedGainPDF L u ≤ 1 * cascadedGainPDF L u :=
          mul_le_mul_of_nonneg_right hle hpdf
      _ = cascadedGainPDF L u := one_mul _
  have hMlt : effectiveRatePhaseErrorMomentClosedForm A L γ₂ <
      effectiveRatePhaseErrorMomentClosedForm A L γ₁ := by
    rw [effectiveRatePhaseErrorMomentClosedForm_eq_integral_unit hA hL hγ₁,
      effectiveRatePhaseErrorMomentClosedForm_eq_integral_unit hA hL hγ₂, ← sub_pos,
      ← integral_sub (hint hγ₁) (hint hγ₂), setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support
          (fun u : ℝ ↦ (1 + γ₁ * u) ^ (-A) * cascadedGainPDF L u -
            (1 + γ₂ * u) ^ (-A) * cascadedGainPDF L u) := by
        intro u (hu : 0 < u)
        have hrp : (1 + γ₂ * u) ^ (-A) < (1 + γ₁ * u) ^ (-A) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) A)
            (Real.rpow_lt_rpow (by positivity) (by nlinarith) hA)
        have hdiff : 0 < ((1 + γ₁ * u) ^ (-A) - (1 + γ₂ * u) ^ (-A)) * cascadedGainPDF L u :=
          mul_pos (sub_pos.mpr hrp) (cascadedGainPDF_pos hL hu)
        rw [sub_mul] at hdiff; exact hdiff.ne'
      rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioi]; exact ENNReal.coe_lt_top
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun u (hu : 0 < u) ↦ ?_
      have hrp : (1 + γ₂ * u) ^ (-A) ≤ (1 + γ₁ * u) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.mpr hA.le)
      have hdiff : 0 ≤ ((1 + γ₁ * u) ^ (-A) - (1 + γ₂ * u) ^ (-A)) * cascadedGainPDF L u :=
        mul_nonneg (sub_nonneg.mpr hrp) (cascadedGainPDF_nonneg hL)
      rw [sub_mul] at hdiff; exact hdiff
    · exact (hint hγ₁).sub (hint hγ₂)
  rw [effectiveRatePhaseErrorClosedForm_def, effectiveRatePhaseErrorClosedForm_def]
  exact strictAntiOn_effectiveRateFromMoment_mono hA
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL hγ₂)
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL hγ₁) hMlt

/-! ### 2. Delay-QoS Exponent $A$ and Decay Rate $\theta$ Degradation (Fig. 4) -/

private lemma rpow_gt_tangent_of_one_lt {p m t : ℝ} (hp : 1 < p) (hm : 0 < m) (ht : 0 < t) :
    m ^ p + p * m ^ (p - 1) * (t - m) ≤ t ^ p ∧
      (t ≠ m → m ^ p + p * m ^ (p - 1) * (t - m) < t ^ p) := by
  let f : ℝ → ℝ := fun x ↦ x ^ p - m ^ p - p * m ^ (p - 1) * (x - m)
  have hf_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt f (p * (x ^ (p - 1) - m ^ (p - 1))) x := fun x (hx : 0 < x) ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ p - m ^ p) (p * x ^ (p - 1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub_const _
    have hd2 : HasDerivAt (fun z : ℝ ↦ p * m ^ (p - 1) * (z - m)) (p * m ^ (p - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const m).const_mul (p * m ^ (p - 1))
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hf_cont : ContinuousOn f (Ioi 0) := fun x hx ↦
    (hf_deriv x hx).continuousAt.continuousWithinAt
  have hfm : f m = 0 := by dsimp only [f]; ring
  have hanti : StrictAntiOn f (Ioc 0 m) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 m)
      (hf_cont.mono Ioc_subset_Ioi_self) fun x hx ↦ ?_
    rw [interior_Ioc] at hx; rw [(hf_deriv x hx.1).deriv]
    exact mul_neg_of_pos_of_neg (by linarith)
      (sub_neg.mpr (Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hp)))
  have hmono : StrictMonoOn f (Ici m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici m)
      (hf_cont.mono fun x hx ↦ hm.trans_le hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hf_deriv x (hm.trans hx)).deriv]
    exact mul_pos (by linarith) (sub_pos.mpr (Real.rpow_lt_rpow hm.le hx (sub_pos.mpr hp)))
  have hpos_of_ne : t ≠ m → 0 < f t := fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hfm]; exact hanti ⟨ht, hlt.le⟩ ⟨hm, le_rfl⟩ hlt
    · rw [← hfm]; exact hmono le_rfl hgt.le hgt
  refine ⟨?_, fun hne ↦ sub_pos.mp (by simpa only [f, sub_sub] using hpos_of_ne hne)⟩
  by_cases hne : t = m
  · subst hne; ring_nf; rfl
  · exact (sub_pos.mp (by simpa only [f, sub_sub] using hpos_of_ne hne)).le

/-- Strict antitonicity of the exact effective rate $\mathcal{R}$ with respect to the delay-QoS
exponent $A > 0$ (Section IV, Fig. 4). -/
theorem strictAntiOn_effectiveRateClosedForm_A {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictAntiOn (fun A : ℝ ↦ effectiveRateClosedForm A L δ γBar R₁ R₂) (Ioi 0) := by
  intro A₁ (hA₁ : 0 < A₁) A₂ (hA₂ : 0 < A₂) hlt
  dsimp only
  let p : ℝ := A₂ / A₁
  have hp : 1 < p := (one_lt_div hA₁).mpr hlt
  let m : ℝ := effectiveRateMomentClosedForm A₁ L δ γBar R₁ R₂
  have hm0 : 0 < m := effectiveRateMomentClosedForm_pos hA₁ hL hδ hγBar hR₁ hR
  let c₁ : ℝ := m ^ p - p * m ^ p
  let c₂ : ℝ := p * m ^ (p - 1)
  have hint_const : IntegrableOn (fun γ : ℝ ↦ c₁ * destinationSNRPDF L δ γBar R₁ R₂ γ) (Ioi 0) :=
    (integrableOn_destinationSNRPDF hL hδ hγBar hR₁ hR).const_mul c₁
  have hint_A₁ : IntegrableOn
      (fun γ : ℝ ↦ c₂ * ((1 + γ) ^ (-A₁) * destinationSNRPDF L δ γBar R₁ R₂ γ)) (Ioi 0) :=
    (integrableOn_one_add_rpow_mul_destinationSNRPDF hA₁ hL hδ hγBar hR₁ hR).const_mul c₂
  have hint_A₂ := integrableOn_one_add_rpow_mul_destinationSNRPDF hA₂ hL hδ hγBar hR₁ hR
  have hint_sum : IntegrableOn (fun γ : ℝ ↦ c₁ * destinationSNRPDF L δ γBar R₁ R₂ γ +
      c₂ * ((1 + γ) ^ (-A₁) * destinationSNRPDF L δ γBar R₁ R₂ γ)) (Ioi 0) :=
    hint_const.add hint_A₁
  have hint_diff : IntegrableOn (fun γ : ℝ ↦
      ((1 + γ) ^ (-A₂) - (c₁ + c₂ * (1 + γ) ^ (-A₁))) * destinationSNRPDF L δ γBar R₁ R₂ γ)
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_A₂.sub hint_sum) (fun γ _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]; ring
  have hdiff_eq : (∫ γ in Ioi (0 : ℝ),
        ((1 + γ) ^ (-A₂) - (c₁ + c₂ * (1 + γ) ^ (-A₁))) * destinationSNRPDF L δ γBar R₁ R₂ γ) =
      effectiveRateMomentClosedForm A₂ L δ γBar R₁ R₂ - m ^ p := by
    have hsplit : (fun γ : ℝ ↦
        ((1 + γ) ^ (-A₂) - (c₁ + c₂ * (1 + γ) ^ (-A₁))) * destinationSNRPDF L δ γBar R₁ R₂ γ) =
        fun γ ↦ (1 + γ) ^ (-A₂) * destinationSNRPDF L δ γBar R₁ R₂ γ -
          (c₁ * destinationSNRPDF L δ γBar R₁ R₂ γ +
            c₂ * ((1 + γ) ^ (-A₁) * destinationSNRPDF L δ γBar R₁ R₂ γ)) := by
      ext γ; ring
    rw [hsplit, integral_sub hint_A₂ hint_sum, integral_add hint_const hint_A₁,
      integral_const_mul, integral_const_mul, integral_destinationSNRPDF hL hδ hγBar hR₁ hR,
      ← effectiveRateMomentIntegral_def,
      effectiveRateMomentIntegral_eq_closedForm hA₂ hL hδ hγBar hR₁ hR,
      ← effectiveRateMomentIntegral_def,
      effectiveRateMomentIntegral_eq_closedForm hA₁ hL hδ hγBar hR₁ hR]
    have hm_pow : m ^ (p - 1) * m = m ^ p := by
      rw [← Real.rpow_add_one hm0.ne', sub_add_cancel]
    change effectiveRateMomentClosedForm A₂ L δ γBar R₁ R₂ -
        ((m ^ p - p * m ^ p) * 1 + p * m ^ (p - 1) * m) = _
    rw [mul_one, mul_assoc, hm_pow]; ring
  have hdiff_pos : 0 < effectiveRateMomentClosedForm A₂ L δ γBar R₁ R₂ - m ^ p := by
    rw [← hdiff_eq, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hanti_u : StrictAntiOn (fun γ : ℝ ↦ (1 + γ) ^ (-A₁)) (Ioi 0) := by
        intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hγlt
        dsimp only
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) A₁)
          (Real.rpow_lt_rpow (by linarith) (by linarith) hA₁)
      have hsub_sing : ({γ ∈ Ioi (0 : ℝ) | (1 + γ) ^ (-A₁) = m}).Subsingleton := by
        intro γ₁ h₁ γ₂ h₂
        exact hanti_u.injOn h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
      have hmeas_diff :
          volume (Ioi (0 : ℝ) \ {γ ∈ Ioi (0 : ℝ) | (1 + γ) ^ (-A₁) = m}) = ⊤ := by
        rw [measure_sdiff_null (hsub_sing.measure_zero (volume : Measure ℝ)), Real.volume_Ioi]
      have hsub : Ioi (0 : ℝ) \ {γ ∈ Ioi (0 : ℝ) | (1 + γ) ^ (-A₁) = m} ⊆
          Function.support (fun γ : ℝ ↦
            ((1 + γ) ^ (-A₂) - (c₁ + c₂ * (1 + γ) ^ (-A₁))) *
              destinationSNRPDF L δ γBar R₁ R₂ γ) ∩ Ioi 0 := by
        intro γ ⟨(hγ : 0 < γ), hne⟩
        have h1γ : 0 < 1 + γ := by linarith
        have hu_pos : 0 < (1 + γ) ^ (-A₁) := Real.rpow_pos_of_pos h1γ _
        have hup : ((1 + γ) ^ (-A₁)) ^ p = (1 + γ) ^ (-A₂) := by
          rw [← Real.rpow_mul h1γ.le]
          congr 1; dsimp only [p]; field_simp [hA₁.ne']
        have hgt := (rpow_gt_tangent_of_one_lt hp hm0 hu_pos).2 (fun heq ↦ hne ⟨hγ, heq⟩)
        have hlin : m ^ p + p * m ^ (p - 1) * ((1 + γ) ^ (-A₁) - m) =
            c₁ + c₂ * (1 + γ) ^ (-A₁) := by
          have hm_pow : m ^ (p - 1) * m = m ^ p := by
            rw [← Real.rpow_add_one hm0.ne', sub_add_cancel]
          dsimp only [c₁, c₂]; linear_combination -p * hm_pow
        rw [hup, hlin] at hgt
        exact ⟨(mul_pos (sub_pos.mpr hgt) (destinationSNRPDF_pos hL hδ hγBar hR₁ hR hγ)).ne',
          hγ⟩
      have hle := measure_mono (μ := (volume : Measure ℝ)) hsub
      rw [hmeas_diff, top_le_iff] at hle
      rw [hle]; exact ENNReal.zero_lt_top
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun γ (hγ : 0 < γ) ↦ ?_
      have hu_pos : 0 < (1 + γ) ^ (-A₁) := Real.rpow_pos_of_pos (by linarith) _
      have hup : ((1 + γ) ^ (-A₁)) ^ p = (1 + γ) ^ (-A₂) := by
        rw [← Real.rpow_mul (by linarith)]
        congr 1; dsimp only [p]; field_simp [hA₁.ne']
      have hle := (rpow_gt_tangent_of_one_lt hp hm0 hu_pos).1
      have hlin : m ^ p + p * m ^ (p - 1) * ((1 + γ) ^ (-A₁) - m) =
          c₁ + c₂ * (1 + γ) ^ (-A₁) := by
        have hm_pow : m ^ (p - 1) * m = m ^ p := by
          rw [← Real.rpow_add_one hm0.ne', sub_add_cancel]
        dsimp only [c₁, c₂]; linear_combination -p * hm_pow
      rw [hup, hlin] at hle
      exact mul_nonneg (sub_nonneg.mpr hle) (destinationSNRPDF_nonneg hL hδ hγBar hR₁ hR γ)
    · exact hint_diff
  have hlog : Real.logb 2 (m ^ p) <
      Real.logb 2 (effectiveRateMomentClosedForm A₂ L δ γBar R₁ R₂) :=
    Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos hm0 p) (sub_pos.mp hdiff_pos)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hm0] at hlog
  rw [effectiveRateClosedForm_def, effectiveRateClosedForm_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def]
  have h1 : -(1 / A₂) * Real.logb 2 (effectiveRateMomentClosedForm A₂ L δ γBar R₁ R₂) <
      -(1 / A₂) * (p * Real.logb 2 m) := by
    rw [neg_mul, neg_mul, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left hlog (one_div_pos.mpr hA₂)
  have h2 : -(1 / A₂) * (p * Real.logb 2 m) = -(1 / A₁) * Real.logb 2 m := by
    dsimp only [p]; field_simp [hA₁.ne', hA₂.ne']
  exact h1.trans_eq h2

/-- Strict antitonicity of the exact effective rate $\mathcal{R}$ with respect to the buffer
occupancy decay rate $\theta > 0$ for fixed $T > 0$ and $B > 0$ (Section IV, Fig. 4). -/
theorem strictAntiOn_effectiveRateClosedForm_θ {T B L δ γBar R₁ R₂ : ℝ} (hT : 0 < T) (hB : 0 < B)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictAntiOn (fun θ : ℝ ↦ effectiveRateClosedForm (delayExponent θ T B) L δ γBar R₁ R₂)
      (Ioi 0) := by
  intro θ₁ (hθ₁ : 0 < θ₁) θ₂ (hθ₂ : 0 < θ₂) hlt
  dsimp only
  exact strictAntiOn_effectiveRateClosedForm_A hL hδ hγBar hR₁ hR
    (delayExponent_pos hθ₁ hT hB) (delayExponent_pos hθ₂ hT hB)
    (delayExponent_strictMono_left hT hB hlt)

/-! ### 3. Conditional Path-Loss Decomposition and Fixed-Distance Bounds (Fig. 6) -/

private lemma measurable_phaseErrorMoment_div (A L γBar : ℝ) :
    Measurable fun y : ℝ ↦ effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) := by
  simp_rw [effectiveRatePhaseErrorMomentClosedForm_def]
  fun_prop

private lemma integrableOn_Ioc_pathLossPDF_sec {R₁ R₂ δ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂)
    (hδ : 0 < δ) :
    IntegrableOn (pathLossPDF R₁ R₂ δ) (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
  have hle : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁ hR.le hδ.le
  have hint_Ioc : IntegrableOn (fun y : ℝ ↦ y ^ (2 / δ - 1)) (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact intervalIntegral.intervalIntegrable_rpow'
      (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)
  refine IntegrableOn.congr_fun (hint_Ioc.const_mul (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))))
    (fun y hy ↦ ?_) measurableSet_Ioc
  rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]; ring

private lemma integrableOn_phaseErrorMoment_mul_pathLoss {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    IntegrableOn (fun y : ℝ ↦
        effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y)
      (Ioc (R₁ ^ δ) (R₂ ^ δ)) := by
  refine (integrableOn_Ioc_pathLossPDF_sec hR₁ hR hδ).mono'
    ((measurable_phaseErrorMoment_div A L γBar).mul
      (measurable_pathLossPDF R₁ R₂ δ)).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
  have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
  have hpl := pathLossPDF_nonneg hR₁ hR hδ (y := y)
  rw [Real.norm_of_nonneg (mul_nonneg
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL (div_pos hγBar hy0)).le hpl)]
  exact mul_le_of_le_one_left hpl
    (effectiveRatePhaseErrorMomentClosedForm_lt_one hA hL (div_pos hγBar hy0)).le

private lemma setIntegral_swap_of_nonneg_er {S T : Set ℝ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ f x y)
    (hf_x : ∀ y ∈ T, IntegrableOn (fun x ↦ f x y) S)
    (hf_y : IntegrableOn (fun y ↦ ∫ x in S, f x y) T) :
    ∫ x in S, ∫ y in T, f x y = ∫ y in T, ∫ x in S, f x y := by
  have hprod : Integrable (Function.uncurry f) ((volume.restrict S).prod (volume.restrict T)) := by
    rw [integrable_prod_iff' hf_meas.aestronglyMeasurable]
    refine ⟨eventually_of_mem (self_mem_ae_restrict hT) fun y hy ↦ hf_x y hy, ?_⟩
    exact IntegrableOn.congr_fun hf_y
      (fun y hy ↦ setIntegral_congr_fun hS fun x hx ↦ (Real.norm_of_nonneg (hf_nn x hx y hy)).symm)
      hT
  exact integral_integral_swap hprod

/-- Conditional expectation decomposition expressing `effectiveRateMomentClosedForm` as the
path-loss average of the fixed-distance moment `effectiveRatePhaseErrorMomentClosedForm`. -/
theorem effectiveRateMomentClosedForm_eq_integral_phaseError {A L δ γBar R₁ R₂ : ℝ} (hA : 0 < A)
    (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRateMomentClosedForm A L δ γBar R₁ R₂ =
      ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
        effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y := by
  let S : Set ℝ := Ioi 0
  let T : Set ℝ := Ioc (R₁ ^ δ) (R₂ ^ δ)
  let f : ℝ → ℝ → ℝ := fun γ y ↦
    (1 + γ) ^ (-A) * ((y / γBar) * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y)
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × ℝ ↦
      (1 + p.1) ^ (-A) * ((p.2 / γBar) * cascadedGainPDF L (p.1 * p.2 / γBar) *
        pathLossPDF R₁ R₂ δ p.2)
    have hcg : Measurable fun p : ℝ × ℝ ↦ cascadedGainPDF L (p.1 * p.2 / γBar) :=
      (measurable_cascadedGainPDF L).comp ((measurable_fst.mul measurable_snd).div_const γBar)
    have hpl : Measurable fun p : ℝ × ℝ ↦ pathLossPDF R₁ R₂ δ p.2 :=
      (measurable_pathLossPDF R₁ R₂ δ).comp measurable_snd
    exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 + p.1) ^ (-A)).mul
      (((measurable_snd.div_const γBar).mul hcg).mul hpl)
  have hf_nn : ∀ γ ∈ S, ∀ y ∈ T, 0 ≤ f γ y := fun γ (hγ : 0 < γ) y hy ↦ by
    have hy0 : 0 ≤ y := (Real.rpow_nonneg hR₁ δ).trans hy.1.le
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg (mul_nonneg (div_nonneg hy0 hγBar.le) (cascadedGainPDF_nonneg hL))
        (pathLossPDF_nonneg hR₁ hR hδ))
  have hf_eq_y : ∀ y ∈ T, (fun γ ↦ f γ y) =
      fun γ ↦ pathLossPDF R₁ R₂ δ y * ((1 + γ) ^ (-A) * fixedDistanceSNRPDF L (γBar / y) γ) := by
    intro y _; ext γ; dsimp only [f]
    rw [fixedDistanceSNRPDF_def, one_div, inv_div, div_div_eq_mul_div]; ring
  have hf_x : ∀ y ∈ T, IntegrableOn (fun γ ↦ f γ y) S := fun y hy ↦ by
    have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    have hg_int : IntegrableOn (fun γ ↦ (1 + γ) ^ (-A) * fixedDistanceSNRPDF L (γBar / y) γ) S := by
      refine (integrableOn_fixedDistanceSNRPDF hL (div_pos hγBar hy0)).mono'
        ((by fun_prop : Measurable fun γ ↦
          (1 + γ) ^ (-A) * fixedDistanceSNRPDF L (γBar / y) γ).aestronglyMeasurable) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with γ (hγ : 0 < γ)
      have hpdf := fixedDistanceSNRPDF_nonneg hL (div_pos hγBar hy0) γ
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hpdf)]
      have hle : (1 + γ) ^ (-A) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
      calc (1 + γ) ^ (-A) * fixedDistanceSNRPDF L (γBar / y) γ
          ≤ 1 * fixedDistanceSNRPDF L (γBar / y) γ := mul_le_mul_of_nonneg_right hle hpdf
        _ = fixedDistanceSNRPDF L (γBar / y) γ := one_mul _
    exact IntegrableOn.congr_fun (hg_int.const_mul (pathLossPDF R₁ R₂ δ y))
      (fun γ _ ↦ (congrFun (hf_eq_y y hy) γ).symm) measurableSet_Ioi
  have hinner_y : ∀ y ∈ T, (∫ γ in S, f γ y) =
      effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y := by
    intro y hy
    have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    rw [setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ congrFun (hf_eq_y y hy) γ,
      integral_const_mul, ← effectiveRatePhaseErrorMomentIntegral_def,
      effectiveRatePhaseErrorMomentIntegral_eq_closedForm hA hL (div_pos hγBar hy0), mul_comm]
  have hf_y : IntegrableOn (fun y ↦ ∫ γ in S, f γ y) T :=
    IntegrableOn.congr_fun (integrableOn_phaseErrorMoment_mul_pathLoss hA hL hδ hγBar hR₁ hR)
      (fun y hy ↦ (hinner_y y hy).symm) measurableSet_Ioc
  have hswap := setIntegral_swap_of_nonneg_er measurableSet_Ioi measurableSet_Ioc hf_meas hf_nn
    hf_x hf_y
  have houter_lhs : (∫ γ in S, ∫ y in T, f γ y) =
      effectiveRateMomentClosedForm A L δ γBar R₁ R₂ := by
    rw [← effectiveRateMomentIntegral_eq_closedForm hA hL hδ hγBar hR₁ hR,
      effectiveRateMomentIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    have hcongr : (∫ y in T, f γ y) =
        ((1 + γ) ^ (-A) * (1 / γBar)) *
          ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            y * cascadedGainPDF L (γ * y / γBar) * pathLossPDF R₁ R₂ δ y := by
      rw [integral_Icc_eq_integral_Ioc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      dsimp only [f]; ring
    rw [hcongr, mul_assoc, ← destinationSNRIntegralPDF_of_pos hγ,
      destinationSNRIntegralPDF_eq_destinationSNRPDF hL hδ hγBar hR₁ hR.le]
  rw [← houter_lhs, hswap, integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ hinner_y y hy

/-- Strict antitonicity of `effectiveRatePhaseErrorMomentClosedForm A L` on `(0, ∞)`. -/
theorem strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar {A L : ℝ} (hA : 0 < A)
    (hL : 0 < L) :
    StrictAntiOn (fun γBar : ℝ ↦ effectiveRatePhaseErrorMomentClosedForm A L γBar) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  have hr := strictMonoOn_effectiveRatePhaseErrorClosedForm_γBar hA hL hγ₁ hγ₂ hlt
  dsimp only at hr
  rw [effectiveRatePhaseErrorClosedForm_def, effectiveRatePhaseErrorClosedForm_def,
    effectiveRateFromMoment_def, effectiveRateFromMoment_def, neg_mul, neg_mul,
    neg_lt_neg_iff] at hr
  have hlog : Real.logb 2 (effectiveRatePhaseErrorMomentClosedForm A L γ₂) <
      Real.logb 2 (effectiveRatePhaseErrorMomentClosedForm A L γ₁) :=
    lt_of_mul_lt_mul_left hr (one_div_pos.mpr hA).le
  exact (Real.logb_lt_logb_iff one_lt_two
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL hγ₂)
    (effectiveRatePhaseErrorMomentClosedForm_pos hA hL hγ₁)).mp hlog

/-- Fixed outer-radius benchmark vs. annular location uncertainty (Section IV, Fig. 6):
fixing the user at the worst-case outer radius $d_{RD} = R_2$ gives strictly lower effective rate
than random annular placement on $[R_1, R_2]$. -/
theorem effectiveRatePhaseErrorClosedForm_lt_effectiveRateClosedForm {A L δ γBar R₁ R₂ : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    effectiveRatePhaseErrorClosedForm A L (γBar / R₂ ^ δ) <
      effectiveRateClosedForm A L δ γBar R₁ R₂ := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hR₂δ : 0 < R₂ ^ δ := Real.rpow_pos_of_pos hR₂ δ
  let M₂ : ℝ := effectiveRatePhaseErrorMomentClosedForm A L (γBar / R₂ ^ δ)
  have hM₂_pos := effectiveRatePhaseErrorMomentClosedForm_pos hA hL (div_pos hγBar hR₂δ)
  have hint_pl := integrableOn_Ioc_pathLossPDF_sec hR₁ hR hδ
  have hint_prod := integrableOn_phaseErrorMoment_mul_pathLoss hA hL hδ hγBar hR₁ hR
  have hM2_int : M₂ = ∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), M₂ * pathLossPDF R₁ R₂ δ y := by
    rw [integral_const_mul, ← integral_Icc_eq_integral_Ioc, integral_pathLossPDF hR₁ hR hδ,
      mul_one]
  have hMlt : effectiveRateMomentClosedForm A L δ γBar R₁ R₂ < M₂ := by
    rw [effectiveRateMomentClosedForm_eq_integral_phaseError hA hL hδ hγBar hR₁ hR,
      integral_Icc_eq_integral_Ioc, hM2_int, ← sub_pos,
      ← integral_sub (hint_pl.const_mul M₂) hint_prod, setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (R₁ ^ δ) (R₂ ^ δ) ⊆ Function.support (fun y : ℝ ↦
          M₂ * pathLossPDF R₁ R₂ δ y -
            effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y) ∩
          Ioc (R₁ ^ δ) (R₂ ^ δ) := by
        intro y hy
        have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
        have hlt_M : effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) < M₂ :=
          strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar hA hL
            (div_pos hγBar hR₂δ) (div_pos hγBar hy0) (div_lt_div_of_pos_left hγBar hy0 hy.2)
        have hdiff : 0 < (M₂ - effectiveRatePhaseErrorMomentClosedForm A L (γBar / y)) *
            pathLossPDF R₁ R₂ δ y :=
          mul_pos (sub_pos.mpr hlt_M) (pathLossPDF_pos_of_pos hR₁ hR hδ hy0 ⟨hy.1.le, hy.2.le⟩)
        rw [sub_mul] at hdiff; exact ⟨hdiff.ne', ⟨hy.1, hy.2.le⟩⟩
      have hlt_pow : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁ hR hδ
      exact (by simp [Real.volume_Ioo, sub_pos.mpr hlt_pow] :
        (0 : ℝ≥0∞) < volume (Ioo (R₁ ^ δ) (R₂ ^ δ))).trans_le (measure_mono hsub)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦ ?_
      have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
      have hle_M : effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) ≤ M₂ :=
        (strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar hA hL).antitoneOn
          (div_pos hγBar hR₂δ) (div_pos hγBar hy0) (div_le_div_of_nonneg_left hγBar.le hy0 hy.2)
      have hdiff : 0 ≤ (M₂ - effectiveRatePhaseErrorMomentClosedForm A L (γBar / y)) *
          pathLossPDF R₁ R₂ δ y :=
        mul_nonneg (sub_nonneg.mpr hle_M) (pathLossPDF_nonneg hR₁ hR hδ)
      rw [sub_mul] at hdiff; exact hdiff
    · exact (hint_pl.const_mul M₂).sub hint_prod
  rw [effectiveRatePhaseErrorClosedForm_def, effectiveRateClosedForm_def]
  exact strictAntiOn_effectiveRateFromMoment_mono hA
    (effectiveRateMomentClosedForm_pos hA hL hδ hγBar hR₁ hR) hM₂_pos hMlt

/-- Best-case inner-radius benchmark vs. annular location uncertainty (Section IV, Fig. 6):
for $0 < R_1 < R_2$, random annular placement yields strictly lower effective rate than fixing the
user at the inner radius $d_{RD} = R_1$. -/
theorem effectiveRateClosedForm_lt_effectiveRatePhaseErrorClosedForm {A L δ γBar R₁ R₂ : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    effectiveRateClosedForm A L δ γBar R₁ R₂ <
      effectiveRatePhaseErrorClosedForm A L (γBar / R₁ ^ δ) := by
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  let M₁ : ℝ := effectiveRatePhaseErrorMomentClosedForm A L (γBar / R₁ ^ δ)
  have hM₁_pos := effectiveRatePhaseErrorMomentClosedForm_pos hA hL (div_pos hγBar hR₁δ)
  have hint_pl := integrableOn_Ioc_pathLossPDF_sec hR₁.le hR hδ
  have hint_prod := integrableOn_phaseErrorMoment_mul_pathLoss hA hL hδ hγBar hR₁.le hR
  have hM1_int : M₁ = ∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), M₁ * pathLossPDF R₁ R₂ δ y := by
    rw [integral_const_mul, ← integral_Icc_eq_integral_Ioc, integral_pathLossPDF hR₁.le hR hδ,
      mul_one]
  have hMlt : M₁ < effectiveRateMomentClosedForm A L δ γBar R₁ R₂ := by
    rw [effectiveRateMomentClosedForm_eq_integral_phaseError hA hL hδ hγBar hR₁.le hR,
      integral_Icc_eq_integral_Ioc, hM1_int, ← sub_pos,
      ← integral_sub hint_prod (hint_pl.const_mul M₁), setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (R₁ ^ δ) (R₂ ^ δ) ⊆ Function.support (fun y : ℝ ↦
          effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) * pathLossPDF R₁ R₂ δ y -
            M₁ * pathLossPDF R₁ R₂ δ y) ∩ Ioc (R₁ ^ δ) (R₂ ^ δ) := by
        intro y hy
        have hy0 : 0 < y := hR₁δ.trans hy.1
        have hlt_M : M₁ < effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) :=
          strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar hA hL
            (div_pos hγBar hy0) (div_pos hγBar hR₁δ) (div_lt_div_of_pos_left hγBar hR₁δ hy.1)
        have hdiff : 0 < (effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) - M₁) *
            pathLossPDF R₁ R₂ δ y :=
          mul_pos (sub_pos.mpr hlt_M) (pathLossPDF_pos hR₁ hR hδ ⟨hy.1.le, hy.2.le⟩)
        rw [sub_mul] at hdiff; exact ⟨hdiff.ne', ⟨hy.1, hy.2.le⟩⟩
      have hlt_pow : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁.le hR hδ
      exact (by simp [Real.volume_Ioo, sub_pos.mpr hlt_pow] :
        (0 : ℝ≥0∞) < volume (Ioo (R₁ ^ δ) (R₂ ^ δ))).trans_le (measure_mono hsub)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦ ?_
      have hy0 : 0 < y := hR₁δ.trans hy.1
      have hle_M : M₁ ≤ effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) :=
        (strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar hA hL).antitoneOn
          (div_pos hγBar hy0) (div_pos hγBar hR₁δ)
          (div_le_div_of_nonneg_left hγBar.le hR₁δ hy.1.le)
      have hdiff : 0 ≤ (effectiveRatePhaseErrorMomentClosedForm A L (γBar / y) - M₁) *
          pathLossPDF R₁ R₂ δ y :=
        mul_nonneg (sub_nonneg.mpr hle_M) (pathLossPDF_nonneg hR₁.le hR hδ)
      rw [sub_mul] at hdiff; exact hdiff
    · exact hint_prod.sub (hint_pl.const_mul M₁)
  rw [effectiveRateClosedForm_def, effectiveRatePhaseErrorClosedForm_def]
  exact strictAntiOn_effectiveRateFromMoment_mono hA hM₁_pos
    (effectiveRateMomentClosedForm_pos hA hL hδ hγBar hR₁.le hR) hMlt

end Papers.arxiv_2112_08985

end
