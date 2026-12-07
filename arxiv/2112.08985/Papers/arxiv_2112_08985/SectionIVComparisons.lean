module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.HighSNRAsymptotics
public import Papers.arxiv_2112_08985.SectionIVElementMonotonicity
public import Papers.arxiv_2112_08985.SectionIVMonotonicity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coverage-Area Degradation, Ideal-CSI Dominance, and Section IV Benchmark Non-Vacuity

Formalization of the Section IV coverage-area degradation wrt $R_2$ (Fig. 3, both exact and
asymptotic), the ideal-CSI ($\varepsilon = 0$) vs. phase-error comparison (Fig. 6), and the joint
intended-domain non-vacuity witness on the Section IV benchmark parameter suite for Kong, Kisseleff,
Chatzinotas, Ottersten, and Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location and
Phase Estimation Uncertainty* (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.strictAntiOn_effectiveRateClosedForm_R₂`,
  `Papers.arxiv_2112_08985.strictAntiOn_asymptoticEffectiveRate_R₂`: strict coverage-radius
  degradation as outer radius $R_2$ increases (`Fig. 3`), both exact and asymptotic.
* `Papers.arxiv_2112_08985.cascadedGain_zero_eq_sq_sum`,
  `Papers.arxiv_2112_08985.cascadedGain_sq_sum_sub_eq`,
  `Papers.arxiv_2112_08985.cascadedGain_le_zero`,
  `Papers.arxiv_2112_08985.cascadedGain_lt_zero_of_misaligned`,
  `Papers.arxiv_2112_08985.expectedEffectiveRate_le_idealPhase`: exact coherent-combining loss
  under phase estimation errors and stochastic dominance of ideal-CSI phase alignment
  ($\varepsilon = 0$) over imperfect phase estimation (`Fig. 6`).
* `Papers.arxiv_2112_08985.sectionIV_benchmark_nonvacuity`: joint intended-domain witness
  inhabiting `risNetworkSpace 20` on the Section IV parameter configuration (`L = 20`, `A = 5.4`,
  `δ = 3.4`, `R₁ = 2`, `R₂ = 5`, `γBar = 10`) and simultaneously verifying the quotient SNR
  expectation bridge, ideal-CSI dominance, fixed-vs-annular rate inequalities, and asymptotic $L$
  diversity gain.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real ENNReal

namespace Papers.arxiv_2112_08985

/-! ### 1. Exact and Asymptotic Coverage-Area Degradation ($R_2$, Fig. 3) -/

private lemma integral_Ioc_rpow_pathLossWeight {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b) :
    ∫ y in Ioc a b, (2 / δ) * y ^ (2 / δ - 1) = b ^ (2 / δ) - a ^ (2 / δ) := by
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel]; field_simp [h2δ.ne']

private lemma weighted_average_strictMono_right {g : ℝ → ℝ} {δ R₁ R₂ R₂' : ℝ} (hδ : 0 < δ)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ < R₂) (hR₂₂' : R₂ < R₂')
    (hg_mono : StrictMonoOn g (Ioi 0))
    (hg_int : IntegrableOn (fun y : ℝ ↦ g y * ((2 / δ) * y ^ (2 / δ - 1)))
      (Ioc (R₁ ^ δ) (R₂' ^ δ))) :
    (∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), g y * ((2 / δ) * y ^ (2 / δ - 1))) / (R₂ ^ 2 - R₁ ^ 2) <
      (∫ y in Ioc (R₁ ^ δ) (R₂' ^ δ), g y * ((2 / δ) * y ^ (2 / δ - 1))) / (R₂' ^ 2 - R₁ ^ 2) := by
  let w : ℝ → ℝ := fun y ↦ (2 / δ) * y ^ (2 / δ - 1)
  have hpow₁₂ : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁ hR₁₂ hδ
  have hpow₂₂' : R₂ ^ δ < R₂' ^ δ := Real.rpow_lt_rpow (hR₁.trans hR₁₂.le) hR₂₂' hδ
  have ha0 : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁ δ
  have hb0 : 0 < R₂ ^ δ := Real.rpow_pos_of_pos (hR₁.trans_lt hR₁₂) δ
  have hint_w_ac : IntegrableOn w (Ioc (R₁ ^ δ) (R₂' ^ δ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hpow₁₂.le.trans hpow₂₂'.le)]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)).const_mul (2 / δ)
  have hint_ab : IntegrableOn (fun y ↦ g y * w y) (Ioc (R₁ ^ δ) (R₂ ^ δ)) :=
    hg_int.mono_set (Ioc_subset_Ioc_right hpow₂₂'.le)
  have hint_bc : IntegrableOn (fun y ↦ g y * w y) (Ioc (R₂ ^ δ) (R₂' ^ δ)) :=
    hg_int.mono_set (Ioc_subset_Ioc_left hpow₁₂.le)
  have hint_w_ab := hint_w_ac.mono_set (Ioc_subset_Ioc_right hpow₂₂'.le)
  have hint_w_bc := hint_w_ac.mono_set (Ioc_subset_Ioc_left hpow₁₂.le)
  have hV1_eq : (∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), w y) = R₂ ^ 2 - R₁ ^ 2 := by
    rw [integral_Ioc_rpow_pathLossWeight hδ hpow₁₂.le, ← Real.rpow_mul hR₁,
      ← Real.rpow_mul (hR₁.trans hR₁₂.le), mul_div_cancel₀ _ hδ.ne', Real.rpow_two, Real.rpow_two]
  have hV2_eq : (∫ y in Ioc (R₂ ^ δ) (R₂' ^ δ), w y) = R₂' ^ 2 - R₂ ^ 2 := by
    rw [integral_Ioc_rpow_pathLossWeight hδ hpow₂₂'.le,
      ← Real.rpow_mul (hR₁.trans hR₁₂.le),
      ← Real.rpow_mul (hR₁.trans (hR₁₂.trans hR₂₂').le), mul_div_cancel₀ _ hδ.ne',
      Real.rpow_two, Real.rpow_two]
  have hV1 : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hV2 : 0 < R₂' ^ 2 - R₂ ^ 2 := by nlinarith
  let A1 := ∫ y in Ioc (R₁ ^ δ) (R₂ ^ δ), g y * w y
  let A2 := ∫ y in Ioc (R₂ ^ δ) (R₂' ^ δ), g y * w y
  have hsplit : (∫ y in Ioc (R₁ ^ δ) (R₂' ^ δ), g y * w y) = A1 + A2 := by
    rw [← Ioc_union_Ioc_eq_Ioc hpow₁₂.le hpow₂₂'.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_ab hint_bc]
  have h1 : A1 < g (R₂ ^ δ) * (R₂ ^ 2 - R₁ ^ 2) := by
    rw [← hV1_eq, ← integral_const_mul, ← sub_pos, ← integral_sub (hint_w_ab.const_mul _) hint_ab,
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (R₁ ^ δ) (R₂ ^ δ) ⊆ Function.support
          (fun y : ℝ ↦ g (R₂ ^ δ) * w y - g y * w y) ∩ Ioc (R₁ ^ δ) (R₂ ^ δ) := fun y hy ↦ by
        have hy0 : 0 < y := ha0.trans_lt hy.1
        have hdiff : 0 < (g (R₂ ^ δ) - g y) * w y :=
          mul_pos (sub_pos.mpr (hg_mono hy0 hb0 hy.2))
            (mul_pos (div_pos two_pos hδ) (Real.rpow_pos_of_pos hy0 _))
        rw [sub_mul] at hdiff; exact ⟨hdiff.ne', ⟨hy.1, hy.2.le⟩⟩
      exact (by simp [Real.volume_Ioo, sub_pos.mpr hpow₁₂] :
        (0 : ℝ≥0∞) < volume (Ioo (R₁ ^ δ) (R₂ ^ δ))).trans_le (measure_mono hsub)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦ ?_
      have hy0 : 0 < y := ha0.trans_lt hy.1
      have hdiff : 0 ≤ (g (R₂ ^ δ) - g y) * w y :=
        mul_nonneg (sub_nonneg.mpr (hg_mono.monotoneOn hy0 hb0 hy.2))
          (mul_nonneg (div_pos two_pos hδ).le (Real.rpow_nonneg hy0.le _))
      rw [sub_mul] at hdiff; exact hdiff
    · exact (hint_w_ab.const_mul _).sub hint_ab
  have h2 : g (R₂ ^ δ) * (R₂' ^ 2 - R₂ ^ 2) < A2 := by
    rw [← hV2_eq, ← integral_const_mul, ← sub_pos, ← integral_sub hint_bc (hint_w_bc.const_mul _),
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo (R₂ ^ δ) (R₂' ^ δ) ⊆ Function.support
          (fun y : ℝ ↦ g y * w y - g (R₂ ^ δ) * w y) ∩ Ioc (R₂ ^ δ) (R₂' ^ δ) := fun y hy ↦ by
        have hy0 : 0 < y := hb0.trans hy.1
        have hdiff : 0 < (g y - g (R₂ ^ δ)) * w y :=
          mul_pos (sub_pos.mpr (hg_mono hb0 hy0 hy.1))
            (mul_pos (div_pos two_pos hδ) (Real.rpow_pos_of_pos hy0 _))
        rw [sub_mul] at hdiff; exact ⟨hdiff.ne', ⟨hy.1, hy.2.le⟩⟩
      exact (by simp [Real.volume_Ioo, sub_pos.mpr hpow₂₂'] :
        (0 : ℝ≥0∞) < volume (Ioo (R₂ ^ δ) (R₂' ^ δ))).trans_le (measure_mono hsub)
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun y hy ↦ ?_
      have hy0 : 0 < y := hb0.trans hy.1
      have hdiff : 0 ≤ (g y - g (R₂ ^ δ)) * w y :=
        mul_nonneg (sub_nonneg.mpr (hg_mono.monotoneOn hb0 hy0 hy.1.le))
          (mul_nonneg (div_pos two_pos hδ).le (Real.rpow_nonneg hy0.le _))
      rw [sub_mul] at hdiff; exact hdiff
    · exact hint_bc.sub (hint_w_bc.const_mul _)
  have hcross : A1 * (R₂' ^ 2 - R₂ ^ 2) < A2 * (R₂ ^ 2 - R₁ ^ 2) := by
    calc A1 * (R₂' ^ 2 - R₂ ^ 2)
        < (g (R₂ ^ δ) * (R₂ ^ 2 - R₁ ^ 2)) * (R₂' ^ 2 - R₂ ^ 2) := mul_lt_mul_of_pos_right h1 hV2
      _ = (g (R₂ ^ δ) * (R₂' ^ 2 - R₂ ^ 2)) * (R₂ ^ 2 - R₁ ^ 2) := by ring
      _ < A2 * (R₂ ^ 2 - R₁ ^ 2) := mul_lt_mul_of_pos_right h2 hV1
  change A1 / (R₂ ^ 2 - R₁ ^ 2) < (∫ y in Ioc (R₁ ^ δ) (R₂' ^ δ), g y * w y) / (R₂' ^ 2 - R₁ ^ 2)
  have hexp : R₂' ^ 2 - R₁ ^ 2 = (R₂ ^ 2 - R₁ ^ 2) + (R₂' ^ 2 - R₂ ^ 2) := by ring
  rw [hsplit, hexp, div_lt_div_iff₀ hV1 (add_pos hV1 hV2)]
  nlinarith [hcross]

/-- Coverage-area degradation (Section IV, Fig. 3): for fixed $R_1 \ge 0$, increasing the outer
coverage radius $R_2$ strictly decreases the exact effective rate
$\mathcal{R}(A, L, \delta, \bar{\gamma}, R_1, R_2)$. -/
theorem strictAntiOn_effectiveRateClosedForm_R₂ {A L δ γBar R₁ : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) :
    StrictAntiOn (fun R₂ : ℝ ↦ effectiveRateClosedForm A L δ γBar R₁ R₂) (Ioi R₁) := by
  intro R₂ (hR₁₂ : R₁ < R₂) R₂' (hR₁₂' : R₁ < R₂') hR₂₂'
  dsimp only
  let g : ℝ → ℝ := fun y ↦ effectiveRatePhaseErrorMomentClosedForm A L (γBar / y)
  have hg_mono : StrictMonoOn g (Ioi 0) := fun y₁ hy₁ y₂ hy₂ hlt ↦
    strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_γBar hA hL
      (div_pos hγBar hy₂) (div_pos hγBar hy₁) (div_lt_div_of_pos_left hγBar hy₁ hlt)
  have hmeas_g : Measurable g := by
    dsimp only [g]; simp_rw [effectiveRatePhaseErrorMomentClosedForm_def]; fun_prop
  have hint_w : IntegrableOn (fun y : ℝ ↦ (2 / δ) * y ^ (2 / δ - 1))
      (Ioc (R₁ ^ δ) (R₂' ^ δ)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le
      (Real.rpow_le_rpow hR₁ hR₁₂'.le hδ.le)]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)).const_mul (2 / δ)
  have hg_int : IntegrableOn (fun y : ℝ ↦ g y * ((2 / δ) * y ^ (2 / δ - 1)))
      (Ioc (R₁ ^ δ) (R₂' ^ δ)) := by
    refine hint_w.mono' (hmeas_g.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with y hy
    have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
    have hg0 := (effectiveRatePhaseErrorMomentClosedForm_pos hA hL (div_pos hγBar hy0)).le
    have hg1 := (effectiveRatePhaseErrorMomentClosedForm_lt_one hA hL (div_pos hγBar hy0)).le
    have hw_nn : 0 ≤ (2 / δ) * y ^ (2 / δ - 1) :=
      mul_nonneg (div_pos two_pos hδ).le (Real.rpow_nonneg hy0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hg0 hw_nn)]
    exact mul_le_of_le_one_left hw_nn hg1
  have hrep : ∀ R : ℝ, R₁ < R →
      effectiveRateMomentClosedForm A L δ γBar R₁ R =
        (∫ y in Ioc (R₁ ^ δ) (R ^ δ), g y * ((2 / δ) * y ^ (2 / δ - 1))) / (R ^ 2 - R₁ ^ 2) := by
    intro R hR
    rw [effectiveRateMomentClosedForm_eq_integral_phaseError hA hL hδ hγBar hR₁ hR,
      integral_Icc_eq_integral_Ioc, div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]; dsimp only [g]
    have hsq : R ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R ^ 2 - R₁ ^ 2).ne'
    field_simp [hδ.ne', hsq]
  have hMlt : effectiveRateMomentClosedForm A L δ γBar R₁ R₂ <
      effectiveRateMomentClosedForm A L δ γBar R₁ R₂' := by
    rw [hrep R₂ hR₁₂, hrep R₂' hR₁₂']
    exact weighted_average_strictMono_right hδ hR₁ hR₁₂ hR₂₂' hg_mono hg_int
  rw [effectiveRateClosedForm_def, effectiveRateClosedForm_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (effectiveRateMomentClosedForm_pos hA hL hδ hγBar hR₁ hR₁₂) hMlt) (one_div_pos.mpr hA)

/-- Coverage-area degradation of the asymptotic effective rate $\mathcal{R}^\infty$ with respect to
the outer radius $R_2 > R_1$ for $1 < A$, $1 < L$, and $0 \le R_1$ (Section IV, Fig. 3). -/
theorem strictAntiOn_asymptoticEffectiveRate_R₂ {A L δ γBar R₁ : ℝ} (hA : 1 < A) (hL : 1 < L)
    (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) :
    StrictAntiOn (fun R₂ : ℝ ↦ asymptoticEffectiveRate A L δ γBar R₁ R₂) (Ioi R₁) := by
  intro R₂ (hR₁₂ : R₁ < R₂) R₂' (hR₁₂' : R₁ < R₂') hR₂₂'
  dsimp only
  have hint_id : IntegrableOn (fun y : ℝ ↦ y * ((2 / δ) * y ^ (2 / δ - 1)))
      (Ioc (R₁ ^ δ) (R₂' ^ δ)) := by
    have hpow : ∀ y ∈ Ioc (R₁ ^ δ) (R₂' ^ δ),
        y * ((2 / δ) * y ^ (2 / δ - 1)) = (2 / δ) * y ^ (2 / δ) := fun y hy ↦ by
      have hy0 : 0 < y := (Real.rpow_nonneg hR₁ δ).trans_lt hy.1
      rw [← mul_assoc, mul_comm y (2 / δ), mul_assoc]
      congr 1
      have ha := (Real.rpow_add hy0 1 (2 / δ - 1)).symm
      rw [Real.rpow_one, add_sub_cancel] at ha; exact ha
    refine IntegrableOn.congr_fun ?_ (fun y hy ↦ (hpow y hy).symm) measurableSet_Ioc
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.rpow_le_rpow hR₁ hR₁₂'.le hδ.le)]
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by have : 0 < 2 / δ := div_pos two_pos hδ; linarith)).const_mul (2 / δ)
  have hw := weighted_average_strictMono_right hδ hR₁ hR₁₂ hR₂₂' (fun _ _ _ _ h ↦ h) hint_id
  have hrep : ∀ R : ℝ, R₁ < R →
      (∫ y in Ioc (R₁ ^ δ) (R ^ δ), y * ((2 / δ) * y ^ (2 / δ - 1))) / (R ^ 2 - R₁ ^ 2) =
        2 * (R ^ (2 + δ) - R₁ ^ (2 + δ)) / ((2 + δ) * (R ^ 2 - R₁ ^ 2)) := by
    intro R hR
    have hmom := integral_rpow_mul_pathLossPDF hR₁ hR hδ (s := 1) (by linarith)
    rw [mul_one, integral_Icc_eq_integral_Ioc] at hmom
    rw [← hmom, div_eq_inv_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [Real.rpow_one, pathLossPDF_of_mem ⟨hy.1.le, hy.2⟩]
    have hsq : R ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R ^ 2 - R₁ ^ 2).ne'
    field_simp [hδ.ne', hsq]
  rw [hrep R₂ hR₁₂, hrep R₂' hR₁₂'] at hw
  have hfactor : ∀ R : ℝ, R₁ < R →
      asymptoticMoment A L δ γBar R₁ R =
        (1 / (2 * γBar * ((2 * δ + 4) / (2 + δ)) * (L - 1) * (A - 1))) *
          (2 * (R ^ (2 + δ) - R₁ ^ (2 + δ)) / ((2 + δ) * (R ^ 2 - R₁ ^ 2))) := fun R hR ↦ by
    rw [asymptoticMoment_def]
    have hsq : R ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R ^ 2 - R₁ ^ 2).ne'
    field_simp [hγBar.ne', (sub_pos.mpr hL).ne', (sub_pos.mpr hA).ne', hsq,
      (by linarith : 2 + δ ≠ 0)]
  have hc_pos : 0 < 1 / (2 * γBar * ((2 * δ + 4) / (2 + δ)) * (L - 1) * (A - 1)) :=
    one_div_pos.mpr (mul_pos (mul_pos (mul_pos (mul_pos two_pos hγBar)
      (div_pos (by linarith) (by linarith))) (sub_pos.mpr hL)) (sub_pos.mpr hA))
  have hMlt : asymptoticMoment A L δ γBar R₁ R₂ < asymptoticMoment A L δ γBar R₁ R₂' := by
    rw [hfactor R₂ hR₁₂, hfactor R₂' hR₁₂']
    exact mul_lt_mul_of_pos_left hw hc_pos
  rw [asymptoticEffectiveRate_def, asymptoticEffectiveRate_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (asymptoticMoment_pos hA hL hδ hγBar hR₁ hR₁₂) hMlt)
    (one_div_pos.mpr (zero_lt_one.trans hA))

/-! ### 2. Ideal-CSI Phase Alignment vs. Phase Estimation Error (Fig. 6) -/

/-- Under nonnegative hop amplitudes $h_l, g_l \ge 0$, zero phase error gives the coherent square
sum $\mathrm{cascadedGain}\; h\; g\; 0 = (\sum_l h_l g_l)^2$. -/
theorem cascadedGain_zero_eq_sq_sum {L : ℕ} {h g : Fin L → ℝ} (hh : ∀ l, 0 ≤ h l)
    (hg : ∀ l, 0 ≤ g l) :
    cascadedGain h g 0 = (∑ l : Fin L, h l * g l) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ l : Fin L, h l * g l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hh l) (hg l)
  rw [cascadedGain_def, cascadedChannelSum_def]
  have heq : (∑ l : Fin L, (h l : ℂ) * (g l : ℂ) *
        Complex.exp (Complex.I * ((0 : Fin L → ℝ) l : ℂ))) =
      ((∑ l : Fin L, h l * g l : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  rw [heq, Complex.normSq_ofReal, sq]

/-- Exact cosine-interference decomposition of the coherent-combining loss:
$(\sum_l h_l g_l)^2 - \mathrm{cascadedGain}\; h\; g\; \varepsilon =
\sum_{l, k} h_l g_l h_k g_k (1 - \cos(\varepsilon_l - \varepsilon_k))$. -/
theorem cascadedGain_sq_sum_sub_eq {L : ℕ} (h g ε : Fin L → ℝ) :
    (∑ l : Fin L, h l * g l) ^ 2 - cascadedGain h g ε =
      ∑ l : Fin L, ∑ k : Fin L, (h l * g l) * (h k * g k) * (1 - Real.cos (ε l - ε k)) := by
  let a : Fin L → ℝ := fun l ↦ h l * g l
  have hterm : ∀ l : Fin L, (h l : ℂ) * (g l : ℂ) * Complex.exp (Complex.I * (ε l : ℂ)) =
      ((a l * Real.cos (ε l) : ℝ) : ℂ) + ((a l * Real.sin (ε l) : ℝ) : ℂ) * Complex.I := by
    intro l
    rw [show (h l : ℂ) * (g l : ℂ) = ((a l : ℝ) : ℂ) by dsimp only [a]; push_cast; rfl,
      mul_comm Complex.I (ε l : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  have hre : (cascadedChannelSum h g ε).re = ∑ l : Fin L, a l * Real.cos (ε l) := by
    rw [cascadedChannelSum_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hterm l, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  have him : (cascadedChannelSum h g ε).im = ∑ l : Fin L, a l * Real.sin (ε l) := by
    rw [cascadedChannelSum_def, Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hterm l, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hnormSq : cascadedGain h g ε =
      ∑ l : Fin L, ∑ k : Fin L, a l * a k * Real.cos (ε l - ε k) := by
    rw [cascadedGain_def, Complex.normSq_apply, hre, him, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.cos_sub]; ring
  rw [hnormSq, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [a]; ring

/-- Phase estimation errors never increase the instantaneous cascaded RIS channel gain when
hop amplitudes are nonnegative: `cascadedGain h g ε ≤ cascadedGain h g 0`. -/
theorem cascadedGain_le_zero {L : ℕ} {h g : Fin L → ℝ} (hh : ∀ l, 0 ≤ h l) (hg : ∀ l, 0 ≤ g l)
    (ε : Fin L → ℝ) :
    cascadedGain h g ε ≤ cascadedGain h g 0 := by
  rw [cascadedGain_zero_eq_sq_sum hh hg, ← sub_nonneg, cascadedGain_sq_sum_sub_eq]
  refine Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hh l) (hg l)) (mul_nonneg (hh k) (hg k)))
    (sub_nonneg.mpr (Real.cos_le_one _))

/-- Strict coherent-combining loss under non-aligned phase errors: if two active reflectors have
$\cos(\varepsilon_{l_1} - \varepsilon_{l_2}) < 1$, then
`cascadedGain h g ε < cascadedGain h g 0`. -/
theorem cascadedGain_lt_zero_of_misaligned {L : ℕ} {h g : Fin L → ℝ} (hh : ∀ l, 0 ≤ h l)
    (hg : ∀ l, 0 ≤ g l) (ε : Fin L → ℝ) {l₁ l₂ : Fin L} (h₁ : 0 < h l₁ * g l₁)
    (h₂ : 0 < h l₂ * g l₂) (hcos : Real.cos (ε l₁ - ε l₂) < 1) :
    cascadedGain h g ε < cascadedGain h g 0 := by
  rw [cascadedGain_zero_eq_sq_sum hh hg, ← sub_pos, cascadedGain_sq_sum_sub_eq]
  refine Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hh l) (hg l)) (mul_nonneg (hh k) (hg k)))
        (sub_nonneg.mpr (Real.cos_le_one _)))
    ⟨l₁, Finset.mem_univ l₁, Finset.sum_pos' (fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hh l₁) (hg l₁)) (mul_nonneg (hh k) (hg k)))
        (sub_nonneg.mpr (Real.cos_le_one _)))
      ⟨l₂, Finset.mem_univ l₂, mul_pos (mul_pos h₁ h₂) (sub_pos.mpr hcos)⟩⟩

/-- Ideal-CSI (`ε = 0`) vs. phase-error effective rate comparison (Section IV, Fig. 6): for any
joint probability model with a.s. nonnegative channel amplitudes and path loss, phase estimation
errors cannot exceed the ideal-phase effective rate. -/
theorem expectedEffectiveRate_le_idealPhase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {h g ε : Fin L → Ω → ℝ} {Y : Ω → ℝ} {A γBar : ℝ}
    (hA : 0 < A) (hγBar : 0 < γBar)
    (hh_meas : ∀ l, AEMeasurable (h l) P) (hg_meas : ∀ l, AEMeasurable (g l) P)
    (hε_meas : ∀ l, AEMeasurable (ε l) P) (hY_meas : AEMeasurable Y P)
    (hpos : ∀ᵐ ω ∂P, (∀ l, 0 ≤ h l ω ∧ 0 ≤ g l ω) ∧ 0 ≤ Y ω) :
    expectedEffectiveRate P
        (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω))
        A ≤
      expectedEffectiveRate P
        (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) A := by
  let Φ : (Fin L → ℝ) × (Fin L → ℝ) × (Fin L → ℝ) → ℝ :=
    fun q ↦ cascadedGain q.1 q.2.1 q.2.2
  have hΦ_meas : Measurable Φ := by
    simp only [Φ, cascadedGain_def, cascadedChannelSum_def]
    fun_prop
  have hae_cg : ∀ {ε' : Fin L → Ω → ℝ}, (∀ l, AEMeasurable (ε' l) P) →
      AEMeasurable (fun ω ↦ cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε' l ω)) P :=
    fun {ε'} hε' ↦ hΦ_meas.comp_aemeasurable
      ((aemeasurable_pi_iff.mpr hh_meas).prodMk
        ((aemeasurable_pi_iff.mpr hg_meas).prodMk (aemeasurable_pi_iff.mpr hε')))
  have hm_fε : AEMeasurable (fun ω ↦
      (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω)) ^ (-A))
      P :=
    ((measurable_const.add (measurable_const.mul (measurable_fst.div measurable_snd))).pow_const
      (-A)).comp_aemeasurable
      (((hae_cg hε_meas).prodMk hY_meas))
  have hm_f0 : AEMeasurable (fun ω ↦
      (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) ^ (-A)) P := by
    have h0 := hae_cg (ε' := fun _ _ ↦ 0) (fun _ ↦ aemeasurable_const)
    exact ((measurable_const.add
      (measurable_const.mul (measurable_fst.div measurable_snd))).pow_const (-A)).comp_aemeasurable
      (h0.prodMk hY_meas)
  have hae_bd : ∀ (φ : Ω → ℝ), (∀ ω, 0 ≤ φ ω) →
      ∀ᵐ ω ∂P, (1 + γBar * (φ ω / Y ω)) ^ (-A) ∈ Icc (0 : ℝ) 1 := by
    intro φ hφ
    filter_upwards [hpos] with ω hω
    have hnn : 0 ≤ γBar * (φ ω / Y ω) := mul_nonneg hγBar.le (div_nonneg (hφ ω) hω.2)
    refine ⟨Real.rpow_nonneg (by linarith) _, ?_⟩
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hA.le)
  have hint_fε : Integrable (fun ω ↦
      (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω)) ^ (-A))
      P :=
    Integrable.of_mem_Icc 0 1 hm_fε
      (hae_bd _ fun ω ↦ cascadedGain_nonneg _ _ _)
  have hint_f0 : Integrable (fun ω ↦
      (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) ^ (-A)) P :=
    Integrable.of_mem_Icc 0 1 hm_f0
      (hae_bd _ fun ω ↦ cascadedGain_nonneg _ _ _)
  have hle_ae : (fun ω ↦
        (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) ^ (-A)) ≤ᵐ[P]
      fun ω ↦
        (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω)) ^
          (-A) := by
    filter_upwards [hpos] with ω hω
    have hcg : cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) ≤
        cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 :=
      cascadedGain_le_zero (fun l ↦ (hω.1 l).1) (fun l ↦ (hω.1 l).2) _
    have hsnr : γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω) ≤
        γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcg hω.2) hγBar.le
    have hnn1 : 0 < 1 + γBar *
        (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω) := by
      have : 0 ≤ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω) :=
        mul_nonneg hγBar.le (div_nonneg (cascadedGain_nonneg _ _ _) hω.2)
      linarith
    exact Real.rpow_le_rpow_of_nonpos hnn1 (by linarith) (neg_nonpos.mpr hA.le)
  have hM_le : expectedEffectiveRateMoment P
        (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) A ≤
      expectedEffectiveRateMoment P
        (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) / Y ω))
        A := by
    rw [expectedEffectiveRateMoment_def, expectedEffectiveRateMoment_def]
    exact integral_mono_ae hint_f0 hint_fε hle_ae
  have hM0_pos : 0 < expectedEffectiveRateMoment P
      (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) A := by
    rw [expectedEffectiveRateMoment_def, ← setIntegral_univ,
      setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : {ω : Ω | 0 ≤ Y ω} ⊆ Function.support (fun ω ↦
          (1 + γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω)) ^ (-A)) ∩
          univ := by
        intro ω (hY : 0 ≤ Y ω)
        have hnn : 0 ≤ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω) :=
          mul_nonneg hγBar.le (div_nonneg (cascadedGain_nonneg _ _ _) hY)
        exact ⟨(Real.rpow_pos_of_pos (by linarith) _).ne', trivial⟩
      have hY_null : P {ω : Ω | ¬ 0 ≤ Y ω} = 0 :=
        ae_iff.mp (by filter_upwards [hpos] with ω hω; exact hω.2)
      have huniv : (univ : Set Ω) ⊆ {ω : Ω | 0 ≤ Y ω} ∪ {ω : Ω | ¬ 0 ≤ Y ω} :=
        fun ω _ ↦ em (0 ≤ Y ω)
      calc (0 : ENNReal) < 1 := zero_lt_one
        _ = P univ := measure_univ.symm
        _ ≤ P ({ω : Ω | 0 ≤ Y ω} ∪ {ω : Ω | ¬ 0 ≤ Y ω}) := measure_mono huniv
        _ ≤ P {ω : Ω | 0 ≤ Y ω} + P {ω : Ω | ¬ 0 ≤ Y ω} := measure_union_le _ _
        _ = P {ω : Ω | 0 ≤ Y ω} := by rw [hY_null, add_zero]
        _ ≤ P _ := measure_mono hsub
    · filter_upwards [ae_restrict_of_ae hpos] with ω hω
      have hnn : 0 ≤ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 / Y ω) :=
        mul_nonneg hγBar.le (div_nonneg (cascadedGain_nonneg _ _ _) hω.2)
      exact Real.rpow_nonneg (by linarith) _
    · exact hint_f0.integrableOn
  rw [expectedEffectiveRate_def, expectedEffectiveRate_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def, neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    ((Real.strictMonoOn_logb one_lt_two).monotoneOn hM0_pos (hM0_pos.trans_le hM_le) hM_le)
    (one_div_nonneg.mpr hA.le)

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness (Section IV Benchmark) -/

/-- Joint intended-domain non-vacuity on the Section IV benchmark regime (`L = 20`, `A = 5.4`,
`δ = 3.4`, `R₁ = 2`, `R₂ = 5`, `γBar = 10`): exhibits an actual `risNetworkSpace 20` probability
space realizing $\gamma_D = \bar{\gamma} X / Y$, exact and asymptotic rate positivity, fixed-vs-
annular bounds, exact and asymptotic diversity gain in $L$, and ideal-CSI phase-alignment
dominance. -/
theorem sectionIV_benchmark_nonvacuity :
    let L : ℕ := 20
    let A : ℝ := 27 / 5
    let δ : ℝ := 17 / 5
    let R₁ : ℝ := 2
    let R₂ : ℝ := 5
    let γBar : ℝ := 10
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h g ε : Fin L → Ω → ℝ) (loc : Ω → EuclideanSpace ℝ (Fin 2)),
      expectedEffectiveRate P
          (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) /
            secondHopPathLoss ‖loc ω‖ δ)) A =
        effectiveRateClosedForm A L δ γBar R₁ R₂ ∧
      expectedEffectiveRate P
          (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) (fun l ↦ ε l ω) /
            secondHopPathLoss ‖loc ω‖ δ)) A ≤
        expectedEffectiveRate P
          (fun ω ↦ γBar * (cascadedGain (fun l ↦ h l ω) (fun l ↦ g l ω) 0 /
            secondHopPathLoss ‖loc ω‖ δ)) A ∧
      0 < effectiveRatePhaseErrorClosedForm A L (γBar / R₂ ^ δ) ∧
      effectiveRatePhaseErrorClosedForm A L (γBar / R₂ ^ δ) <
        effectiveRateClosedForm A L δ γBar R₁ R₂ ∧
      effectiveRateClosedForm A L δ γBar R₁ R₂ <
        effectiveRatePhaseErrorClosedForm A L (γBar / R₁ ^ δ) ∧
      effectiveRateClosedForm A 10 δ γBar R₁ R₂ <
        effectiveRateClosedForm A L δ γBar R₁ R₂ ∧
      0 < asymptoticMoment A L δ γBar R₁ R₂ ∧
      asymptoticEffectiveRate A 10 δ γBar R₁ R₂ <
        asymptoticEffectiveRate A L δ γBar R₁ R₂ := by
  dsimp only
  have hL_nat : 0 < 20 := by decide
  have hA : (1 : ℝ) < 27 / 5 := by norm_num
  have hA0 : (0 : ℝ) < 27 / 5 := by norm_num
  have hL : (1 : ℝ) < (20 : ℕ) := by norm_num
  have hL0 : (0 : ℝ) < (20 : ℕ) := by norm_num
  have hδ : (0 : ℝ) < 17 / 5 := by norm_num
  have hγBar : (0 : ℝ) < 10 := by norm_num
  have hR₁_pos : (0 : ℝ) < 2 := by norm_num
  have hR : (2 : ℝ) < 5 := by norm_num
  have hR₂ : (0 : ℝ) < 5 := by norm_num
  obtain ⟨Ω, inst, P, hP, h, g, ε, loc, hh, hg, hε, _, _, hX, hY, hind⟩ :=
    exists_risNetworkModel hL_nat hδ hR₁_pos.le hR
  have hh_meas : ∀ l : Fin 20, AEMeasurable (h l) P := fun l ↦ (hh l).aemeasurable
  have hg_meas : ∀ l : Fin 20, AEMeasurable (g l) P := fun l ↦ (hg l).aemeasurable
  have hε_meas : ∀ l : Fin 20, AEMeasurable (ε l) P := fun l ↦ (hε l).aemeasurable
  have hY_meas : AEMeasurable (fun ω ↦ secondHopPathLoss ‖loc ω‖ (17 / 5)) P := hY.aemeasurable
  have hae_pos : ∀ᵐ ω ∂P,
      (∀ l : Fin 20, 0 ≤ h l ω ∧ 0 ≤ g l ω) ∧ 0 ≤ secondHopPathLoss ‖loc ω‖ (17 / 5) := by
    have hh_nn : ∀ l : Fin 20, ∀ᵐ ω ∂P, 0 ≤ h l ω := fun l ↦ by
      filter_upwards [(hh l).ae_iff measurableSet_Ioi.mem |>.2
        (ae_pos_rayleighMeasure one_pos)] with ω hω
      exact hω.le
    have hg_nn : ∀ l : Fin 20, ∀ᵐ ω ∂P, 0 ≤ g l ω := fun l ↦ by
      filter_upwards [(hg l).ae_iff measurableSet_Ioi.mem |>.2
        (ae_pos_rayleighMeasure one_pos)] with ω hω
      exact hω.le
    rw [← ae_all_iff] at hh_nn hg_nn
    filter_upwards [hh_nn, hg_nn] with ω hωh hωg
    exact ⟨fun l ↦ ⟨hωh l, hωg l⟩, secondHopPathLoss_nonneg (norm_nonneg _)⟩
  refine ⟨Ω, inst, P, hP, h, g, ε, loc,
    expectedEffectiveRate_quotient_eq_closedForm hA0 hL0 hδ hγBar hR₁_pos.le hR hX hY hind,
    expectedEffectiveRate_le_idealPhase hA0 hγBar hh_meas hg_meas hε_meas hY_meas hae_pos,
    effectiveRatePhaseErrorClosedForm_pos hA0 hL0 (div_pos hγBar (Real.rpow_pos_of_pos hR₂ _)),
    effectiveRatePhaseErrorClosedForm_lt_effectiveRateClosedForm hA0 hL0 hδ hγBar hR₁_pos.le hR,
    effectiveRateClosedForm_lt_effectiveRatePhaseErrorClosedForm hA0 hL0 hδ hγBar hR₁_pos hR,
    strictMonoOn_effectiveRateClosedForm_L hA0 hδ hγBar hR₁_pos.le hR
      (by norm_num : (0 : ℝ) < 10) hL0 (by norm_num : (10 : ℝ) < (20 : ℕ)),
    asymptoticMoment_pos hA hL hδ hγBar hR₁_pos.le hR,
    strictMonoOn_asymptoticEffectiveRate_L hA hδ hγBar hR₁_pos.le hR
      (by norm_num : (1 : ℝ) < 10) (by norm_num : (1 : ℝ) < (20 : ℕ))
      (by norm_num : (10 : ℝ) < (20 : ℕ))⟩

end Papers.arxiv_2112_08985

end
