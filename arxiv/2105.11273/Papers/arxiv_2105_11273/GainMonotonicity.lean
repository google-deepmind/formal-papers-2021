module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingli Jiao, Mingxi Yin, Yuli Yang,
   "Application of Opportunistic Bit to Multilevel Codes", arXiv:2105.11273 (v2),
   https://arxiv.org/abs/2105.11273. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11273.GainPositivity
public import Papers.arxiv_2105_11273.QpskEquivalence

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Strict Positivity, Global Monotonicity, and Sharp Saturation Bounds

This module proves the strict positivity, global SNR monotonicity, and sharp saturation upper
bounds stated in Section II-A (line 171, line 173, Figures 2-3) and Section II-B (line 244,
line 260, line 280, Figures 4-6) of Bingli Jiao, Mingxi Yin, and Yuli Yang,
*"Application of Opportunistic Bit to Multilevel Codes"* (`arXiv:2105.11273v2`):

* Strict positivity $D_T(\gamma) > 0$ (equivalently $I_{LQ}(\gamma) < 2 I_o(\gamma)$) and
  nonnegativity $I_{LQ}(\gamma) \ge 0$ for all $\gamma \ge 0$ (Section II-B line 280, Figure 5,
  Figure 6).
* Global monotonicity of $I(\rho_\gamma)$ and $D_T(\gamma)$ on $[0, \infty)$ via coordinatewise
  Gaussian degradation and the two-sided data-processing inequality
  `InformationTheory.klDiv_map_le`, yielding the sharp saturation upper bound $D_T(\gamma) \le 1$
  for all $\gamma \ge 0$ (Section II-B line 280, Figure 6).
* One-dimensional and two-dimensional mutual information advantage corollaries via the $45^\circ$
  rotation equivalence $D_T(\gamma) = 2 \Delta I_{\mathrm{1D}}(\gamma)$:
  - $\Delta I_{\mathrm{1D}}(\gamma) > 0$ (i.e., $I_{\mathrm{OB-MLC,1D}}(\gamma) > I_B(\gamma)$)
    for all $\gamma > 0$ (Section II-A line 171 & line 173, Figures 2-3),
  - Global monotonicity $\Delta I_{\mathrm{1D}}(\gamma_1) \le \Delta I_{\mathrm{1D}}(\gamma_2)$
    for $0 \le \gamma_1 \le \gamma_2$ and sharp bound $\Delta I_{\mathrm{1D}}(\gamma) \le 1/2$
    (Section II-A line 173, Figure 3),
  - Total 2D OB-MLC superiority $I_{\mathrm{OB-MLC,2D}}(\gamma) > 2 I_B(\gamma)$ over
    conventional QPSK for all $\gamma > 0$ (Section II-B line 244, Figure 4).

## Main declarations

* `Papers.arxiv_2105_11273.mutualInfoDiff2D_nonneg`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_pos`,
  `Papers.arxiv_2105_11273.two_mul_obMutualInfo_gt_qpskLow`,
  `Papers.arxiv_2105_11273.qpskLowMutualInfo_nonneg`: Nonnegativity and strict positivity of
  $D_T(\gamma)$ and $I_{LQ}(\gamma)$.
* `Papers.arxiv_2105_11273.mutualInfo_qpskOutputLaw_mono`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_mono`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_le_one`: Global monotonicity and sharp upper
  bound $D_T(\gamma) \le 1$.
* `Papers.arxiv_2105_11273.mutualInfoDiff1D_nonneg`,
  `Papers.arxiv_2105_11273.mutualInfoDiff1D_pos`,
  `Papers.arxiv_2105_11273.totalMutualInfo1D_gt_bpsk`,
  `Papers.arxiv_2105_11273.mutualInfoDiff1D_mono`,
  `Papers.arxiv_2105_11273.mutualInfoDiff1D_le_half`,
  `Papers.arxiv_2105_11273.totalMutualInfo2D_gt_qpsk`,
  `Papers.arxiv_2105_11273.obmlc_gain_nonvacuity_witness`: 1D and 2D OB-MLC superiority,
  monotonicity, sharp gain bounds, and intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2105_11273

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

/-! ### Strict Positivity of $D_T(\gamma)$ and Nonnegativity of $I_{LQ}(\gamma)$ -/

/-- For every $\gamma \in \mathbb{R}$ (in particular every SNR $\gamma \ge 0$), the 2D
mutual-information difference $D_T(\gamma) = 2 I_o(\gamma) - I_{LQ}(\gamma)$ is nonnegative. -/
theorem mutualInfoDiff2D_nonneg (γ : ℝ) : 0 ≤ mutualInfoDiff2D γ := by
  rw [mutualInfoDiff2D_eq_toReal_mutualInfo_div_log_two]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

private noncomputable def monoObPDFZero (z : ℝ) : ℝ :=
  gaussianPDFReal 0 (1 / 2 : ℝ≥0) z

private noncomputable def monoObPDFOne (γ z : ℝ) : ℝ :=
  (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2

private noncomputable def monoObMarginalPDF (γ z : ℝ) : ℝ :=
  (monoObPDFZero z + monoObPDFOne γ z) / 2

private noncomputable def monoQpskJointPDF (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (monoObPDFOne γ z.1 * monoObPDFZero z.2 + monoObPDFZero z.1 * monoObPDFOne γ z.2) / 2

private noncomputable def monoObMarginalProdPDF (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  monoObMarginalPDF γ z.1 * monoObMarginalPDF γ z.2

private theorem monoObPDFZero_pos (z : ℝ) : 0 < monoObPDFZero z :=
  gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z half_nnreal_ne_zero

private theorem monoObPDFOne_pos (γ z : ℝ) : 0 < monoObPDFOne γ z := by
  have h1 := gaussianPDFReal_pos (√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero
  have h2 := gaussianPDFReal_pos (-√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero
  change 0 < (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
    gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2
  linarith

private theorem monoObMarginalPDF_pos (γ z : ℝ) : 0 < monoObMarginalPDF γ z := by
  change 0 < (monoObPDFZero z + monoObPDFOne γ z) / 2
  linarith [monoObPDFZero_pos z, monoObPDFOne_pos γ z]

private theorem monoQpskJointPDF_pos (γ : ℝ) (z : ℝ × ℝ) : 0 < monoQpskJointPDF γ z := by
  have h1 := mul_pos (monoObPDFOne_pos γ z.1) (monoObPDFZero_pos z.2)
  have h2 := mul_pos (monoObPDFZero_pos z.1) (monoObPDFOne_pos γ z.2)
  change 0 < (monoObPDFOne γ z.1 * monoObPDFZero z.2 + monoObPDFZero z.1 * monoObPDFOne γ z.2) / 2
  linarith

private theorem monoObMarginalProdPDF_pos (γ : ℝ) (z : ℝ × ℝ) : 0 < monoObMarginalProdPDF γ z :=
  mul_pos (monoObMarginalPDF_pos γ z.1) (monoObMarginalPDF_pos γ z.2)

private theorem continuous_monoObPDFZero : Continuous monoObPDFZero := by
  change Continuous (fun z ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z)
  simp_rw [gaussianPDFReal_def]
  fun_prop

private theorem continuous_monoObPDFOne (γ : ℝ) : Continuous (monoObPDFOne γ) := by
  change Continuous (fun z ↦ (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
    gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2)
  simp_rw [gaussianPDFReal_def]
  fun_prop

private theorem continuous_monoObMarginalPDF (γ : ℝ) : Continuous (monoObMarginalPDF γ) :=
  (continuous_monoObPDFZero.add (continuous_monoObPDFOne γ)).div_const 2

private theorem continuous_monoQpskJointPDF (γ : ℝ) : Continuous (monoQpskJointPDF γ) := by
  refine (((continuous_monoObPDFOne γ).comp continuous_fst).mul
    (continuous_monoObPDFZero.comp continuous_snd)).add ?_ |>.div_const 2
  exact (continuous_monoObPDFZero.comp continuous_fst).mul
    ((continuous_monoObPDFOne γ).comp continuous_snd)

private theorem continuous_monoObMarginalProdPDF (γ : ℝ) : Continuous (monoObMarginalProdPDF γ) :=
  ((continuous_monoObMarginalPDF γ).comp continuous_fst).mul
    ((continuous_monoObMarginalPDF γ).comp continuous_snd)

private theorem half_ennreal_eq_ofReal' : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private theorem obLawZero_eq_withDensity' :
    obLawZero = volume.withDensity (fun z ↦ ENNReal.ofReal (monoObPDFZero z)) := by
  rw [obLawZero_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero]
  simp only [gaussianPDF_def]
  rfl

private theorem obLawOne_eq_withDensity' (γ : ℝ) :
    obLawOne γ = volume.withDensity (fun z ↦ ENNReal.ofReal (monoObPDFOne γ z)) := by
  rw [obLawOne_def, gaussianReal_of_var_ne_zero (√γ) half_nnreal_ne_zero,
    gaussianReal_of_var_ne_zero (-√γ) half_nnreal_ne_zero]
  simp only [gaussianPDF_def]
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  have hm2 : Measurable (fun z ↦ ENNReal.ofReal (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z)) :=
    (measurable_gaussianPDFReal _ _).ennreal_ofReal
  rw [← withDensity_smul _ hm1, ← withDensity_smul _ hm2,
    ← withDensity_add_left (hm1.const_smul _)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hp1 := (gaussianPDFReal_pos (√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero).le
  have hp2 := (gaussianPDFReal_pos (-√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero).le
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    half_ennreal_eq_ofReal', ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (1 / 2 : ℝ) * gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
      (1 / 2 : ℝ) * gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z =
    (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2
  ring

private theorem obMarginalLaw_eq_withDensity' (γ : ℝ) :
    obMarginalLaw γ = volume.withDensity (fun z ↦ ENNReal.ofReal (monoObMarginalPDF γ z)) := by
  rw [obMarginalLaw_def, obLawZero_eq_withDensity', obLawOne_eq_withDensity']
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (monoObPDFZero z)) :=
    continuous_monoObPDFZero.measurable.ennreal_ofReal
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (monoObPDFOne γ z)) :=
    (continuous_monoObPDFOne γ).measurable.ennreal_ofReal
  rw [← withDensity_smul _ hm0, ← withDensity_smul _ hm1,
    ← withDensity_add_left (hm0.const_smul _)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hp0 := (monoObPDFZero_pos z).le
  have hp1 := (monoObPDFOne_pos γ z).le
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    half_ennreal_eq_ofReal', ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (1 / 2 : ℝ) * monoObPDFZero z + (1 / 2 : ℝ) * monoObPDFOne γ z =
    (monoObPDFZero z + monoObPDFOne γ z) / 2
  ring

private theorem qpskOutputLaw_eq_withDensity' (γ : ℝ) :
    qpskOutputLaw γ =
      volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoQpskJointPDF γ z)) := by
  rw [qpskOutputLaw_def, obLawZero_eq_withDensity', obLawOne_eq_withDensity',
    Measure.volume_eq_prod]
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (monoObPDFZero z)) :=
    continuous_monoObPDFZero.measurable.ennreal_ofReal
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (monoObPDFOne γ z)) :=
    (continuous_monoObPDFOne γ).measurable.ennreal_ofReal
  rw [prod_withDensity hm1 hm0, prod_withDensity hm0 hm1]
  have hpA : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (monoObPDFOne γ z.1) * ENNReal.ofReal (monoObPDFZero z.2)) :=
    (hm1.comp measurable_fst).mul (hm0.comp measurable_snd)
  have hpB : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (monoObPDFZero z.1) * ENNReal.ofReal (monoObPDFOne γ z.2)) :=
    (hm0.comp measurable_fst).mul (hm1.comp measurable_snd)
  rw [← withDensity_smul _ hpA, ← withDensity_smul _ hpB,
    ← withDensity_add_left (hpA.const_smul _)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h01 := (monoObPDFOne_pos γ z.1).le
  have h02 := (monoObPDFZero_pos z.2).le
  have h11 := (monoObPDFZero_pos z.1).le
  have h12 := (monoObPDFOne_pos γ z.2).le
  have ha0 : 0 ≤ (1 / 2 : ℝ) * (monoObPDFOne γ z.1 * monoObPDFZero z.2) := by positivity
  have hb0 : 0 ≤ (1 / 2 : ℝ) * (monoObPDFZero z.1 * monoObPDFOne γ z.2) := by positivity
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul h01, ← ENNReal.ofReal_mul h11,
    half_ennreal_eq_ofReal', ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha0 hb0]
  congr 1
  change (1 / 2 : ℝ) * (monoObPDFOne γ z.1 * monoObPDFZero z.2) +
      (1 / 2 : ℝ) * (monoObPDFZero z.1 * monoObPDFOne γ z.2) =
    (monoObPDFOne γ z.1 * monoObPDFZero z.2 + monoObPDFZero z.1 * monoObPDFOne γ z.2) / 2
  ring

private theorem obMarginalProd_eq_withDensity' (γ : ℝ) :
    (obMarginalLaw γ).prod (obMarginalLaw γ) =
      volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoObMarginalProdPDF γ z)) := by
  rw [obMarginalLaw_eq_withDensity', Measure.volume_eq_prod]
  have hm : Measurable (fun z ↦ ENNReal.ofReal (monoObMarginalPDF γ z)) :=
    (continuous_monoObMarginalPDF γ).measurable.ennreal_ofReal
  rw [prod_withDensity hm hm]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (monoObMarginalPDF_pos γ z.1).le]
  rfl

private theorem qpskOutputLaw_ne_prod_of_pos {γ : ℝ} (hγ : 0 < γ) :
    qpskOutputLaw γ ≠ (obMarginalLaw γ).prod (obMarginalLaw γ) := by
  intro heq
  rw [qpskOutputLaw_eq_withDensity', obMarginalProd_eq_withDensity'] at heq
  have hm1 : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoQpskJointPDF γ z)) :=
    (continuous_monoQpskJointPDF γ).measurable.ennreal_ofReal
  have hm2 : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoObMarginalProdPDF γ z)) :=
    (continuous_monoObMarginalProdPDF γ).measurable.ennreal_ofReal
  have hfi : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (monoQpskJointPDF γ z)) ≠ ∞ := by
    have h1 :
        volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoQpskJointPDF γ z)) Set.univ =
          1 := by
      rw [← qpskOutputLaw_eq_withDensity']
      exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    rw [h1]
    exact ENNReal.one_ne_top
  have hae : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoQpskJointPDF γ z)) =ᵐ[volume]
      fun z : ℝ × ℝ ↦ ENNReal.ofReal (monoObMarginalProdPDF γ z) :=
    (withDensity_eq_iff hm1.aemeasurable hm2.aemeasurable hfi).mp heq
  have hae_real : monoQpskJointPDF γ =ᵐ[volume] monoObMarginalProdPDF γ := by
    filter_upwards [hae] with z hz
    have h1 := congrArg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal (monoQpskJointPDF_pos γ z).le,
      ENNReal.toReal_ofReal (monoObMarginalProdPDF_pos γ z).le] at h1
  have hfun : monoQpskJointPDF γ = monoObMarginalProdPDF γ :=
    (continuous_monoQpskJointPDF γ).ae_eq_iff_eq volume
      (continuous_monoObMarginalProdPDF γ) |>.mp hae_real
  have h00 := congrArg (fun f : ℝ × ℝ → ℝ ↦ f (0, 0)) hfun
  have hq : monoQpskJointPDF γ (0, 0) = monoObPDFOne γ 0 * monoObPDFZero 0 := by
    change (monoObPDFOne γ 0 * monoObPDFZero 0 + monoObPDFZero 0 * monoObPDFOne γ 0) / 2 = _
    ring
  have hm : monoObMarginalProdPDF γ (0, 0) = ((monoObPDFZero 0 + monoObPDFOne γ 0) / 2) ^ 2 := by
    change ((monoObPDFZero 0 + monoObPDFOne γ 0) / 2) *
      ((monoObPDFZero 0 + monoObPDFOne γ 0) / 2) = _
    ring
  rw [hq, hm] at h00
  have hsq : (monoObPDFZero 0 - monoObPDFOne γ 0) ^ 2 = 0 := by linarith
  have heq0 : monoObPDFZero 0 = monoObPDFOne γ 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hlt : monoObPDFOne γ 0 < monoObPDFZero 0 := by
    have h0eq : monoObPDFZero 0 = (√π)⁻¹ * gaussianKernel 0 0 := by
      change gaussianPDFReal 0 (1 / 2 : ℝ≥0) 0 = _
      rw [gaussianPDFReal_zero_half, gaussianKernel_zero_right]
    have h1eq : monoObPDFOne γ 0 =
        (√π)⁻¹ * ((gaussianKernel 0 (√γ) + gaussianKernel 0 (-√γ)) / 2) := by
      change (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) 0 +
        gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) 0) / 2 = _
      simp only [gaussianPDFReal_def, gaussianKernel_def]
      have h12' : (2 : ℝ) * π * ((1 / 2 : ℝ≥0) : ℝ) = π := by push_cast; ring
      have h2' : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by push_cast; ring
      rw [h12', h2']
      simp only [div_one]
      ring
    rw [h0eq, h1eq]
    have hpi : (0 : ℝ) < (√π)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
    have hk0 : gaussianKernel 0 0 = 1 := by simp [gaussianKernel_def]
    have hk1 : gaussianKernel 0 (√γ) = Real.exp (-γ) := by
      simp [gaussianKernel_def, Real.sq_sqrt hγ.le]
    have hk2 : gaussianKernel 0 (-√γ) = Real.exp (-γ) := by
      simp [gaussianKernel_def, Real.sq_sqrt hγ.le]
    rw [hk0, hk1, hk2]
    have hexp : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ)
    nlinarith
  exact hlt.ne' heq0

/-- **Strict Positivity of $D_T(\gamma)$ (Section II-B line 280, Figure 6)**:
For every positive SNR $\gamma > 0$, the mutual-information difference $D_T(\gamma) =
2 I_o(\gamma) - I_{LQ}(\gamma)$ is strictly positive. -/
theorem mutualInfoDiff2D_pos {γ : ℝ} (hγ : 0 < γ) : 0 < mutualInfoDiff2D γ := by
  by_contra hle
  push Not at hle
  have h0 : mutualInfoDiff2D γ = 0 := le_antisymm hle (mutualInfoDiff2D_nonneg γ)
  have hmi : InformationTheory.mutualInfo (qpskOutputLaw γ) = 0 := by
    rw [mutualInfo_qpskOutputLaw, h0, mul_zero, ENNReal.ofReal_zero]
  rw [InformationTheory.mutualInfo_eq_zero_iff, qpskOutputLaw_fst, qpskOutputLaw_snd] at hmi
  exact qpskOutputLaw_ne_prod_of_pos hγ hmi

/-- For every positive SNR $\gamma > 0$, twice the 1D OB mutual information strictly exceeds the
QPSK MLC low-level mutual information: $I_{LQ}(\gamma) < 2 I_o(\gamma)$ (Section II-B,
Figure 5). -/
theorem two_mul_obMutualInfo_gt_qpskLow {γ : ℝ} (hγ : 0 < γ) :
    qpskLowMutualInfo γ < 2 * obMutualInfo γ := by
  have h := mutualInfoDiff2D_pos hγ
  rw [mutualInfoDiff2D_def] at h
  linarith

private theorem gibbs_pointwise_logb {y m : ℝ} (hy : 0 < y) (hm : 0 < m) :
    (y - m) / Real.log 2 ≤ y * logb 2 (y / m) := by
  have hlog : Real.log (m / y) ≤ m / y - 1 := Real.log_le_sub_one_of_pos (div_pos hm hy)
  rw [Real.log_div hm.ne' hy.ne'] at hlog
  have hmul : y - m ≤ y * (Real.log y - Real.log m) := by
    have hmul' := mul_le_mul_of_nonneg_left hlog hy.le
    have hdiv : y * (m / y - 1) = m - y := by
      field_simp [hy.ne']
    linarith
  rw [logb, Real.log_div hy.ne' hm.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmul (Real.log_pos one_lt_two).le

private theorem integrable_qpskAxisCondPDF (γ : ℝ) (b0 b1 : Fin 2) :
    Integrable (qpskAxisCondPDF γ b0 b1) := by
  have hfun : qpskAxisCondPDF γ b0 b1 =
      fun z : ℝ × ℝ ↦ gaussianPDFReal (qpskAxisSymbol γ b0 b1).1 (1 / 2 : ℝ≥0) z.1 *
        gaussianPDFReal (qpskAxisSymbol γ b0 b1).2 (1 / 2 : ℝ≥0) z.2 :=
    funext (qpskAxisCondPDF_def γ b0 b1)
  rw [hfun, Measure.volume_eq_prod ℝ ℝ]
  exact (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

private theorem integral_qpskAxisCondPDF (γ : ℝ) (b0 b1 : Fin 2) :
    (∫ z : ℝ × ℝ, qpskAxisCondPDF γ b0 b1 z) = 1 := by
  have hfun : qpskAxisCondPDF γ b0 b1 =
      fun z : ℝ × ℝ ↦ gaussianPDFReal (qpskAxisSymbol γ b0 b1).1 (1 / 2 : ℝ≥0) z.1 *
        gaussianPDFReal (qpskAxisSymbol γ b0 b1).2 (1 / 2 : ℝ≥0) z.2 :=
    funext (qpskAxisCondPDF_def γ b0 b1)
  have hint1 : ∀ μ : ℝ, (∫ x : ℝ, gaussianPDFReal μ (1 / 2 : ℝ≥0) x) = 1 := by
    intro μ
    have h := integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun x ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) x) μ
    rw [← h]
    have hshift : (fun w : ℝ ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) (μ + w)) =
        gaussianPDFReal 0 (1 / 2 : ℝ≥0) := by
      ext w
      simp [gaussianPDFReal_def]
    rw [hshift]
    have he := expectHalfGaussian_eq_integral_pdf (fun _ ↦ (1 : ℝ))
    simp only [mul_one, expectHalfGaussian_const] at he
    exact he.symm
  rw [hfun, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul, hint1, hint1, mul_one]

private theorem integrable_qpskAxisLowCondPDF (γ : ℝ) (b0 : Fin 2) :
    Integrable (qpskAxisLowCondPDF γ b0) := by
  have hfun : qpskAxisLowCondPDF γ b0 =
      fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisCondPDF γ b0 0 z + qpskAxisCondPDF γ b0 1 z) := by
    ext z
    rw [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
  rw [hfun]
  exact ((integrable_qpskAxisCondPDF γ b0 0).add (integrable_qpskAxisCondPDF γ b0 1)).const_mul _

private theorem integral_qpskAxisLowCondPDF (γ : ℝ) (b0 : Fin 2) :
    (∫ z : ℝ × ℝ, qpskAxisLowCondPDF γ b0 z) = 1 := by
  have hfun : qpskAxisLowCondPDF γ b0 =
      fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisCondPDF γ b0 0 z + qpskAxisCondPDF γ b0 1 z) := by
    ext z
    rw [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
  rw [hfun, integral_const_mul,
    integral_add (integrable_qpskAxisCondPDF γ b0 0) (integrable_qpskAxisCondPDF γ b0 1),
    integral_qpskAxisCondPDF, integral_qpskAxisCondPDF]
  ring

private theorem integrable_qpskAxisMarginalPDF (γ : ℝ) :
    Integrable (qpskAxisMarginalPDF γ) := by
  have hfun : qpskAxisMarginalPDF γ =
      fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisLowCondPDF γ 0 z + qpskAxisLowCondPDF γ 1 z) := by
    ext z
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two]
  rw [hfun]
  exact ((integrable_qpskAxisLowCondPDF γ 0).add (integrable_qpskAxisLowCondPDF γ 1)).const_mul _

private theorem integral_qpskAxisMarginalPDF (γ : ℝ) :
    (∫ z : ℝ × ℝ, qpskAxisMarginalPDF γ z) = 1 := by
  have hfun : qpskAxisMarginalPDF γ =
      fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisLowCondPDF γ 0 z + qpskAxisLowCondPDF γ 1 z) := by
    ext z
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two]
  rw [hfun, integral_const_mul,
    integral_add (integrable_qpskAxisLowCondPDF γ 0) (integrable_qpskAxisLowCondPDF γ 1),
    integral_qpskAxisLowCondPDF, integral_qpskAxisLowCondPDF]
  ring

private theorem integrable_qpskAxisLow_mul_log (γ : ℝ) (b0 : Fin 2) :
    Integrable (fun z : ℝ × ℝ ↦ qpskAxisLowCondPDF γ b0 z *
      logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ qpskAxisLowCondPDF γ b0 z *
      logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z)) := by
    have hc_cond : ∀ a b : Fin 2, Continuous (qpskAxisCondPDF γ a b) := by
      intro a b
      have hf : qpskAxisCondPDF γ a b =
          fun z : ℝ × ℝ ↦ gaussianPDFReal (qpskAxisSymbol γ a b).1 (1 / 2 : ℝ≥0) z.1 *
            gaussianPDFReal (qpskAxisSymbol γ a b).2 (1 / 2 : ℝ≥0) z.2 :=
        funext (qpskAxisCondPDF_def γ a b)
      rw [hf]
      simp_rw [gaussianPDFReal_def]
      fun_prop
    have hc_low : ∀ a : Fin 2, Continuous (qpskAxisLowCondPDF γ a) := by
      intro a
      have hf : qpskAxisLowCondPDF γ a =
          fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisCondPDF γ a 0 z + qpskAxisCondPDF γ a 1 z) := by
        ext z; rw [qpskAxisLowCondPDF_def, Fin.sum_univ_two]
      rw [hf]
      exact ((hc_cond a 0).add (hc_cond a 1)).const_mul _
    have hc_marg : Continuous (qpskAxisMarginalPDF γ) := by
      have hf : qpskAxisMarginalPDF γ =
          fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (qpskAxisLowCondPDF γ 0 z + qpskAxisLowCondPDF γ 1 z) := by
        ext z; rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two]
      rw [hf]
      exact ((hc_low 0).add (hc_low 1)).const_mul _
    refine (hc_low b0).mul (Continuous.logb ((hc_low b0).div hc_marg fun z ↦
      (qpskAxisMarginalPDF_pos γ z).ne') fun z ↦
      (div_pos (qpskAxisLowCondPDF_pos γ b0 z) (qpskAxisMarginalPDF_pos γ z)).ne')
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdom : Integrable (fun z : ℝ × ℝ ↦
      (qpskAxisLowCondPDF γ b0 z + qpskAxisMarginalPDF γ z) / Real.log 2) :=
    ((integrable_qpskAxisLowCondPDF γ b0).add (integrable_qpskAxisMarginalPDF γ)).div_const _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hy := qpskAxisLowCondPDF_pos γ b0 z
  have hm := qpskAxisMarginalPDF_pos γ z
  have hlow_bound : -(qpskAxisLowCondPDF γ b0 z + qpskAxisMarginalPDF γ z) / Real.log 2 ≤
      qpskAxisLowCondPDF γ b0 z *
        logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) := by
    have hg := gibbs_pointwise_logb hy hm
    have hneg : -(qpskAxisLowCondPDF γ b0 z + qpskAxisMarginalPDF γ z) / Real.log 2 ≤
        (qpskAxisLowCondPDF γ b0 z - qpskAxisMarginalPDF γ z) / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    exact hneg.trans hg
  have hratio_le : qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z ≤ 2 := by
    rw [qpskAxisMarginalPDF_eq_avg_low, Fin.sum_univ_two]
    have h0 := qpskAxisLowCondPDF_pos γ 0 z
    have h1 := qpskAxisLowCondPDF_pos γ 1 z
    fin_cases b0 <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hup_bound : qpskAxisLowCondPDF γ b0 z *
      logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) ≤
        (qpskAxisLowCondPDF γ b0 z + qpskAxisMarginalPDF γ z) / Real.log 2 := by
    have hlog_le : logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) ≤ 1 := by
      have h1 := (logb_le_logb one_lt_two (div_pos hy hm) zero_lt_two).mpr hratio_le
      have hlog2_two : logb 2 2 = 1 := by rw [logb, div_self hlog2.ne']
      rwa [hlog2_two] at h1
    have hmul : qpskAxisLowCondPDF γ b0 z *
        logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) ≤
          qpskAxisLowCondPDF γ b0 z * 1 :=
      mul_le_mul_of_nonneg_left hlog_le hy.le
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos zero_lt_two
      linarith
    have hdiv : qpskAxisLowCondPDF γ b0 z ≤
        (qpskAxisLowCondPDF γ b0 z + qpskAxisMarginalPDF γ z) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      nlinarith
    linarith
  exact ⟨by rw [← neg_div]; exact hlow_bound, hup_bound⟩

/-- For every $\gamma \in \mathbb{R}$ (in particular every SNR $\gamma \ge 0$), the QPSK MLC
low-level mutual information $I_{LQ}(\gamma)$ is nonnegative. -/
theorem qpskLowMutualInfo_nonneg (γ : ℝ) : 0 ≤ qpskLowMutualInfo γ := by
  rw [← qpskAxisLowMI_integral_eq_qpskLowMutualInfo γ, qpskAxisLowMI_integral_def]
  have hterm : ∀ b0 : Fin 2,
      0 ≤ ∫ z : ℝ × ℝ, qpskAxisLowCondPDF γ b0 z *
        logb 2 (qpskAxisLowCondPDF γ b0 z / qpskAxisMarginalPDF γ z) := by
    intro b0
    have hint_diff : Integrable (fun z : ℝ × ℝ ↦
        (qpskAxisLowCondPDF γ b0 z - qpskAxisMarginalPDF γ z) / Real.log 2) :=
      ((integrable_qpskAxisLowCondPDF γ b0).sub (integrable_qpskAxisMarginalPDF γ)).div_const _
    have h0 : (∫ z : ℝ × ℝ,
        (qpskAxisLowCondPDF γ b0 z - qpskAxisMarginalPDF γ z) / Real.log 2) = 0 := by
      rw [integral_div, integral_sub (integrable_qpskAxisLowCondPDF γ b0)
        (integrable_qpskAxisMarginalPDF γ), integral_qpskAxisLowCondPDF,
        integral_qpskAxisMarginalPDF, sub_self, zero_div]
    rw [← h0]
    exact integral_mono hint_diff (integrable_qpskAxisLow_mul_log γ b0) fun z ↦
      gibbs_pointwise_logb (qpskAxisLowCondPDF_pos γ b0 z) (qpskAxisMarginalPDF_pos γ z)
  rw [Fin.sum_univ_two]
  have h0 := hterm 0
  have h1 := hterm 1
  linarith

/-! ### Global Monotonicity on $[0, \infty)$ and Sharp Saturation Bound $D_T(\gamma) \le 1$ -/

private theorem measure_conv_eq_map_prod (μ ν : Measure ℝ) :
    μ.conv ν = (μ.prod ν).map (fun x : ℝ × ℝ ↦ x.1 + x.2) := rfl

private theorem gaussianReal_prod_add_map (m : ℝ) (v : ℝ≥0) (c : ℝ) :
    ((gaussianReal m (1 / 2 : ℝ≥0)).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ c * p.1 + p.2) =
      gaussianReal (c * m) (⟨c ^ 2, sq_nonneg c⟩ * (1 / 2 : ℝ≥0) + v) := by
  have hcomp :
      (fun p : ℝ × ℝ ↦ c * p.1 + p.2) =
        (fun x : ℝ × ℝ ↦ x.1 + x.2) ∘ Prod.map (fun x : ℝ ↦ c * x) id := by
    ext p
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map (gaussianReal m (1 / 2 : ℝ≥0)) (gaussianReal 0 v)
      (by fun_prop) measurable_id,
    Measure.map_id, gaussianReal_map_const_mul c, ← measure_conv_eq_map_prod,
    gaussianReal_conv_gaussianReal, add_zero]
  rfl

private theorem obLawZero_prod_degrade (v : ℝ≥0) (c : ℝ)
    (hv : ⟨c ^ 2, sq_nonneg c⟩ * (1 / 2 : ℝ≥0) + v = (1 / 2 : ℝ≥0)) :
    (obLawZero.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ c * p.1 + p.2) = obLawZero := by
  rw [obLawZero_def, gaussianReal_prod_add_map 0 v c, mul_zero, hv]

private theorem obLawOne_prod_degrade {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 < γ₂)
    (hγ₁₂ : γ₁ ≤ γ₂) :
    let c : ℝ := √(γ₁ / γ₂)
    let v : ℝ≥0 := ⟨(1 - c ^ 2) / 2, by
      have hc2 : c ^ 2 = γ₁ / γ₂ := Real.sq_sqrt (div_nonneg hγ₁ hγ₂.le)
      rw [hc2]
      have hdiv : γ₁ / γ₂ ≤ 1 := (div_le_one hγ₂).mpr hγ₁₂
      linarith⟩
    ((obLawOne γ₂).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ c * p.1 + p.2) = obLawOne γ₁ := by
  intro c v
  have hc2 : c ^ 2 = γ₁ / γ₂ := Real.sq_sqrt (div_nonneg hγ₁ hγ₂.le)
  have hv : ⟨c ^ 2, sq_nonneg c⟩ * (1 / 2 : ℝ≥0) + v = (1 / 2 : ℝ≥0) := by
    ext
    change c ^ 2 * (1 / 2 : ℝ) + (1 - c ^ 2) / 2 = 1 / 2
    ring
  have hcm : c * √γ₂ = √γ₁ := by
    rw [← Real.sqrt_mul (div_nonneg hγ₁ hγ₂.le) γ₂, div_mul_cancel₀ γ₁ hγ₂.ne']
  rw [obLawOne_def, obLawOne_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
  change ((1 / 2 : ℝ≥0∞) • (gaussianReal (√γ₂) (1 / 2 : ℝ≥0)).prod (gaussianReal 0 v) +
      (1 / 2 : ℝ≥0∞) • (gaussianReal (-√γ₂) (1 / 2 : ℝ≥0)).prod (gaussianReal 0 v)).map
      (fun p : ℝ × ℝ ↦ c * p.1 + p.2) = _
  rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul _ (by fun_prop),
    Measure.map_smul _ (by fun_prop),
    gaussianReal_prod_add_map (√γ₂) v c, gaussianReal_prod_add_map (-√γ₂) v c,
    mul_neg, hcm, hv]

private theorem prod_prod_map_comm (A B C D : Measure ℝ)
    [IsProbabilityMeasure B] [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    ((A.prod B).prod (C.prod D)).map
        ((ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ).toHomeomorph.toMeasurableEquiv) =
      (A.prod C).prod (B.prod D) := by
  let e := (ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ).toHomeomorph.toMeasurableEquiv
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf e.measurable, lintegral_prod _ hf.aemeasurable]
  have hcomp : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (e z)) = f ∘ e := rfl
  rw [hcomp, lintegral_prod _ (hf.comp e.measurable).aemeasurable]
  have h1 :
      (∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, (f ∘ e) (p, q) ∂(C.prod D) ∂(A.prod B)) =
        ∫⁻ p : ℝ × ℝ, ∫⁻ x₃ : ℝ, ∫⁻ x₄ : ℝ, f ((p.1, x₃), (p.2, x₄)) ∂D ∂C ∂(A.prod B) := by
    congr 1 with p
    exact lintegral_prod (fun q : ℝ × ℝ ↦ f ((p.1, q.1), (p.2, q.2)))
      ((hf.comp e.measurable).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hm4A : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ f ((r.1.1.1, r.1.2), (r.1.1.2, r.2))) :=
    hf.comp ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)).prodMk
      (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
  have h2 :
      (∫⁻ p : ℝ × ℝ, ∫⁻ x₃ : ℝ, ∫⁻ x₄ : ℝ, f ((p.1, x₃), (p.2, x₄)) ∂D ∂C ∂(A.prod B)) =
        ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, ∫⁻ x₃ : ℝ, ∫⁻ x₄ : ℝ, f ((x₁, x₃), (x₂, x₄)) ∂D ∂C ∂B ∂A :=
    lintegral_prod _ (Measurable.lintegral_prod_right'
      (Measurable.lintegral_prod_right' hm4A)).aemeasurable
  have ha :
      (∫⁻ u : ℝ × ℝ, ∫⁻ v : ℝ × ℝ, f (u, v) ∂(B.prod D) ∂(A.prod C)) =
        ∫⁻ u : ℝ × ℝ, ∫⁻ x₂ : ℝ, ∫⁻ x₄ : ℝ, f (u, (x₂, x₄)) ∂D ∂B ∂(A.prod C) := by
    congr 1 with u
    exact lintegral_prod (fun v : ℝ × ℝ ↦ f (u, v))
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hm4B : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ f (r.1.1, (r.1.2, r.2))) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h3 :
      (∫⁻ u : ℝ × ℝ, ∫⁻ v : ℝ × ℝ, f (u, v) ∂(B.prod D) ∂(A.prod C)) =
        ∫⁻ x₁ : ℝ, ∫⁻ x₃ : ℝ, ∫⁻ x₂ : ℝ, ∫⁻ x₄ : ℝ, f ((x₁, x₃), (x₂, x₄)) ∂D ∂B ∂C ∂A := by
    rw [ha]
    exact lintegral_prod _ (Measurable.lintegral_prod_right'
      (Measurable.lintegral_prod_right' hm4B)).aemeasurable
  rw [h1, h2, h3]
  congr 1 with x₁
  refine lintegral_lintegral_swap ?_
  have hm4C : Measurable (fun r : (ℝ × ℝ) × ℝ ↦ f ((x₁, r.1.2), (r.1.1, r.2))) :=
    hf.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact (Measurable.lintegral_prod_right' hm4C).aemeasurable

private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hle := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [h1, h2] at hle

/-- **Global Monotonicity of Mutual Information $I(\rho_\gamma)$ on $[0, \infty)$**:
For all $0 \le \gamma_1 \le \gamma_2$, the 2D QPSK output law at SNR $\gamma_1$ is a
coordinatewise Gaussian degradation of the 2D QPSK output law at SNR $\gamma_2$, so by the
two-sided data-processing inequality, $I(\rho_{\gamma_1}) \le I(\rho_{\gamma_2})$. -/
theorem mutualInfo_qpskOutputLaw_mono {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ γ₁) (h₁₂ : γ₁ ≤ γ₂) :
    InformationTheory.mutualInfo (qpskOutputLaw γ₁) ≤
      InformationTheory.mutualInfo (qpskOutputLaw γ₂) := by
  rcases eq_or_lt_of_le h₁ with rfl | h₁_pos
  · rw [mutualInfo_qpskOutputLaw (γ := 0), mutualInfoDiff2D_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have h₂_pos : 0 < γ₂ := lt_of_lt_of_le h₁_pos h₁₂
    let c : ℝ := √(γ₁ / γ₂)
    have hc2 : c ^ 2 = γ₁ / γ₂ := Real.sq_sqrt (div_nonneg h₁ h₂_pos.le)
    let v : ℝ≥0 := ⟨(1 - c ^ 2) / 2, by
      rw [hc2]
      have hdiv : γ₁ / γ₂ ≤ 1 := (div_le_one h₂_pos).mpr h₁₂
      linarith⟩
    have hv : ⟨c ^ 2, sq_nonneg c⟩ * (1 / 2 : ℝ≥0) + v = (1 / 2 : ℝ≥0) := by
      ext
      change c ^ 2 * (1 / 2 : ℝ) + (1 - c ^ 2) / 2 = 1 / 2
      ring
    let ν : Measure ℝ := gaussianReal 0 v
    let f : ℝ × ℝ → ℝ := fun p ↦ c * p.1 + p.2
    have hf_meas : Measurable f := by fun_prop
    let e := (ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ).toHomeomorph.toMeasurableEquiv
    let ρtilde : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := ((qpskOutputLaw γ₂).prod (ν.prod ν)).map e
    have hρtilde_eq : ρtilde =
        (1 / 2 : ℝ≥0∞) • ((obLawOne γ₂).prod ν).prod (obLawZero.prod ν) +
        (1 / 2 : ℝ≥0∞) • (obLawZero.prod ν).prod ((obLawOne γ₂).prod ν) := by
      dsimp only [ρtilde]
      rw [qpskOutputLaw_def γ₂, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
        Measure.map_add _ _ e.measurable, Measure.map_smul _ e.measurable.aemeasurable,
        Measure.map_smul _ e.measurable.aemeasurable,
        prod_prod_map_comm (obLawOne γ₂) obLawZero ν ν,
        prod_prod_map_comm obLawZero (obLawOne γ₂) ν ν]
    have hmap_eq : ρtilde.map (Prod.map f f) = qpskOutputLaw γ₁ := by
      rw [hρtilde_eq,
        Measure.map_add _ _ (hf_meas.prodMap hf_meas),
        Measure.map_smul _ (hf_meas.prodMap hf_meas).aemeasurable,
        Measure.map_smul _ (hf_meas.prodMap hf_meas).aemeasurable,
        ← Measure.map_prod_map _ _ hf_meas hf_meas,
        ← Measure.map_prod_map _ _ hf_meas hf_meas,
        obLawZero_prod_degrade v c hv,
        obLawOne_prod_degrade h₁ h₂_pos h₁₂,
        qpskOutputLaw_def γ₁]
    have hdpi : InformationTheory.mutualInfo (qpskOutputLaw γ₁) ≤
        InformationTheory.mutualInfo ρtilde := by
      rw [← hmap_eq]
      exact InformationTheory.mutualInfo_map_prodMap_le ρtilde hf_meas hf_meas
    have hfst_smul : ∀ (c : ℝ≥0∞) (μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))), (c • μ).fst = c • μ.fst := by
      intro c μ; ext s hs; rw [Measure.fst_apply hs, smul_apply, smul_apply,
        Measure.fst_apply hs]
    have hsnd_smul : ∀ (c : ℝ≥0∞) (μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))), (c • μ).snd = c • μ.snd := by
      intro c μ; ext s hs; rw [Measure.snd_apply hs, smul_apply, smul_apply,
        Measure.snd_apply hs]
    have hfst : ρtilde.fst = (qpskOutputLaw γ₂).fst.prod ν := by
      rw [hρtilde_eq, Measure.fst_add, hfst_smul, hfst_smul,
        Measure.fst_prod, Measure.fst_prod, qpskOutputLaw_fst, obMarginalLaw_def,
        Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, add_comm]
    have hsnd : ρtilde.snd = (qpskOutputLaw γ₂).snd.prod ν := by
      rw [hρtilde_eq, Measure.snd_add, hsnd_smul, hsnd_smul,
        Measure.snd_prod, Measure.snd_prod, qpskOutputLaw_snd, obMarginalLaw_def,
        Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]
    have hprod_marg : ρtilde.fst.prod ρtilde.snd =
        (((qpskOutputLaw γ₂).fst.prod (qpskOutputLaw γ₂).snd).prod (ν.prod ν)).map e := by
      rw [hfst, hsnd, prod_prod_map_comm]
    have hmi_eq : InformationTheory.mutualInfo ρtilde =
        InformationTheory.mutualInfo (qpskOutputLaw γ₂) := by
      rw [InformationTheory.mutualInfo_def, hprod_marg, klDiv_map_measurableEquiv,
        Measure.klDiv_prod_left, measure_univ, one_mul, ← InformationTheory.mutualInfo_def]
    exact hdpi.trans_eq hmi_eq

/-- **Global Monotonicity of $D_T(\gamma)$ on $[0, \infty)$ (Section II-B line 280, Figure 6)**:
For all $0 \le \gamma_1 \le \gamma_2$, the 2D mutual-information gain $D_T(\gamma) =
2 I_o(\gamma) - I_{LQ}(\gamma)$ satisfies $D_T(\gamma_1) \le D_T(\gamma_2)$. -/
theorem mutualInfoDiff2D_mono {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ γ₁) (h₁₂ : γ₁ ≤ γ₂) :
    mutualInfoDiff2D γ₁ ≤ mutualInfoDiff2D γ₂ := by
  rw [mutualInfoDiff2D_eq_toReal_mutualInfo_div_log_two (γ := γ₁),
    mutualInfoDiff2D_eq_toReal_mutualInfo_div_log_two (γ := γ₂)]
  have hmi := mutualInfo_qpskOutputLaw_mono h₁ h₁₂
  have htoReal : (InformationTheory.mutualInfo (qpskOutputLaw γ₁)).toReal ≤
      (InformationTheory.mutualInfo (qpskOutputLaw γ₂)).toReal :=
    ENNReal.toReal_mono (mutualInfo_qpskOutputLaw_ne_top (γ := γ₂)) hmi
  exact div_le_div_of_nonneg_right htoReal (Real.log_pos one_lt_two).le

/-- **Sharp Saturation Upper Bound $D_T(\gamma) \le 1$ (Section II-B line 280, Figure 6)**:
For every SNR $\gamma \ge 0$, the 2D mutual-information gain $D_T(\gamma) =
2 I_o(\gamma) - I_{LQ}(\gamma)$ is bounded above by its high-SNR saturation limit $1$ bit/s/Hz. -/
theorem mutualInfoDiff2D_le_one {γ : ℝ} (hγ : 0 ≤ γ) : mutualInfoDiff2D γ ≤ 1 := by
  refine ge_of_tendsto tendsto_mutualInfoDiff2D_atTop ?_
  rw [eventually_atTop]
  exact ⟨γ, fun γ' hγγ' ↦ mutualInfoDiff2D_mono hγ hγγ'⟩

/-! ### One-Dimensional and Two-Dimensional OB-MLC Superiority Corollaries -/

/-- Nonnegativity of the 1D OB-MLC mutual-information gain $\Delta I_{\mathrm{1D}}(\gamma) =
I_{\mathrm{OB-MLC,1D}}(\gamma) - I_B(\gamma) \ge 0$ for all $\gamma \ge 0$ (Section II-A,
Figures 2-3). -/
theorem mutualInfoDiff1D_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ mutualInfoDiff1D γ := by
  have h := mutualInfoDiff2D_nonneg γ
  rw [mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D hγ] at h
  linarith

/-- **Strict Superiority of 1D OB-MLC over BPSK (Section II-A line 171 & line 173, Figures 2-3)**:
For every positive SNR $\gamma > 0$, $\Delta I_{\mathrm{1D}}(\gamma) > 0$, i.e.,
$I_{\mathrm{OB-MLC,1D}}(\gamma) > I_B(\gamma)$. -/
theorem mutualInfoDiff1D_pos {γ : ℝ} (hγ : 0 < γ) : 0 < mutualInfoDiff1D γ := by
  have h := mutualInfoDiff2D_pos hγ
  rw [mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D hγ.le] at h
  linarith

/-- **Global Monotonicity of 1D OB-MLC Gain (Section II-A line 173, Figure 3)**:
For all $0 \le \gamma_1 \le \gamma_2$, $\Delta I_{\mathrm{1D}}(\gamma_1) \le
\Delta I_{\mathrm{1D}}(\gamma_2)$. -/
theorem mutualInfoDiff1D_mono {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ γ₁) (h₁₂ : γ₁ ≤ γ₂) :
    mutualInfoDiff1D γ₁ ≤ mutualInfoDiff1D γ₂ := by
  have h := mutualInfoDiff2D_mono h₁ h₁₂
  rw [mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D h₁,
    mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D (le_trans h₁ h₁₂)] at h
  linarith

/-- **Sharp Saturation Upper Bound $\Delta I_{\mathrm{1D}}(\gamma) \le 1/2$ (Section II-A line 173,
Figure 3)**: For every SNR $\gamma \ge 0$, $\Delta I_{\mathrm{1D}}(\gamma) \le 1/2$ bit/s/Hz. -/
theorem mutualInfoDiff1D_le_half {γ : ℝ} (hγ : 0 ≤ γ) : mutualInfoDiff1D γ ≤ (1 : ℝ) / 2 := by
  have h := mutualInfoDiff2D_le_one hγ
  rw [mutualInfoDiff2D_eq_two_mul_mutualInfoDiff1D hγ] at h
  linarith

/-- **Strict Superiority of 1D OB-MLC over Conventional BPSK (Section II-A line 171, Figure 2)**:
For every positive SNR $\gamma > 0$, the total 1D OB-MLC mutual information strictly exceeds the
conventional BPSK mutual information: $I_B(\gamma) < I_{\mathrm{OB-MLC,1D}}(\gamma)$. -/
theorem totalMutualInfo1D_gt_bpsk {γ : ℝ} (hγ : 0 < γ) :
    bpskMutualInfo γ < totalMutualInfo1D γ := by
  have h := mutualInfoDiff1D_pos hγ
  rw [mutualInfoDiff1D_def, ← totalMutualInfo1D_def] at h
  linarith

/-- **Strict Superiority of 2D OB-MLC over Conventional QPSK (Section II-B line 244, Figure 4)**:
For every positive SNR $\gamma > 0$, the total 2D OB-MLC mutual information strictly exceeds the
conventional QPSK mutual information: $2 I_B(\gamma) < I_{\mathrm{OB-MLC,2D}}(\gamma)$. -/
theorem totalMutualInfo2D_gt_qpsk {γ : ℝ} (hγ : 0 < γ) :
    2 * bpskMutualInfo γ < totalMutualInfo2D γ := by
  have h := mutualInfoDiff2D_pos hγ
  have hsub := totalMutualInfo2D_sub_qpskMLC γ
  have hq := qpskLowMutualInfo_add_bpsk_two_mul hγ.le
  linarith

/-- Intended-domain non-vacuity witness for the OB-MLC gain theorems at unit amplitude $A = 1$
and unit noise standard deviation $\sigma = 1$ ($\gamma = \bar{E}^i / \sigma^2 = 1/2$):
$0 < \Delta I_{\mathrm{1D}}(\gamma) \le 1/2$, $0 < D_T(\gamma) \le 1$,
$I_B(\gamma) < I_{\mathrm{OB-MLC,1D}}(\gamma)$,
$I_{LQ}(\gamma) < 2 I_o(\gamma)$, and $2 I_B(\gamma) < I_{\mathrm{OB-MLC,2D}}(\gamma)$. -/
theorem obmlc_gain_nonvacuity_witness :
    0 < mutualInfoDiff1D (snr1D 1 1) ∧ mutualInfoDiff1D (snr1D 1 1) ≤ (1 : ℝ) / 2 ∧
      bpskMutualInfo (snr1D 1 1) < totalMutualInfo1D (snr1D 1 1) ∧
      0 < mutualInfoDiff2D (snr2D 1 1 1) ∧ mutualInfoDiff2D (snr2D 1 1 1) ≤ 1 ∧
      qpskLowMutualInfo (snr2D 1 1 1) < 2 * obMutualInfo (snr2D 1 1 1) ∧
      2 * bpskMutualInfo (snr2D 1 1 1) < totalMutualInfo2D (snr2D 1 1 1) := by
  have hsnr1 : 0 < snr1D 1 1 := by
    rw [snr1D_eq]
    norm_num
  have hsnr2 : 0 < snr2D 1 1 1 := by
    rw [snr2D_eq_snr1D 1 rfl]
    exact hsnr1
  exact ⟨mutualInfoDiff1D_pos hsnr1, mutualInfoDiff1D_le_half hsnr1.le,
    totalMutualInfo1D_gt_bpsk hsnr1, mutualInfoDiff2D_pos hsnr2,
    mutualInfoDiff2D_le_one hsnr2.le, two_mul_obMutualInfo_gt_qpskLow hsnr2,
    totalMutualInfo2D_gt_qpsk hsnr2⟩

end Papers.arxiv_2105_11273
