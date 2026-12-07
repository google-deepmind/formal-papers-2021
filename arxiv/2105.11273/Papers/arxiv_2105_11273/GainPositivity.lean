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

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2105_11273.AsymptoticGain

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Mutual-Information Identity for $D_T(\gamma)$

This module establishes the exact Kullback–Leibler / mutual-information identity for the 2D
mutual-information gain $D_T(\gamma) = 2 I_o(\gamma) - I_{LQ}(\gamma)$ (Equation `(2-7)`,
Section II-B line 280, Figure 6) of Bingli Jiao, Mingxi Yin, and Yuli Yang,
*"Application of Opportunistic Bit to Multilevel Codes"* (`arXiv:2105.11273v2`):

* Exact mutual-information identity: $I(\rho_\gamma) = (\ln 2)\, D_T(\gamma)$ for the normalized
  2D QPSK output law $\rho_\gamma = \frac{1}{2}(Q_{1,\gamma} \otimes Q_0) +
  \frac{1}{2}(Q_0 \otimes Q_{1,\gamma})$, proved via explicit Lebesgue density formulas and
  `InformationTheory.klDiv_of_ac_of_integrable`.
* Finiteness `InformationTheory.mutualInfo (qpskOutputLaw γ) ≠ ⊤` and the base-2 bit conversion
  $D_T(\gamma) = I(\rho_\gamma).\mathrm{toReal} / \ln 2$ (used in `GainMonotonicity.lean` to
  derive strict positivity and global SNR monotonicity).

## Main declarations

* `Papers.arxiv_2105_11273.obLawZero`, `Papers.arxiv_2105_11273.obLawOne`,
  `Papers.arxiv_2105_11273.obMarginalLaw`, `Papers.arxiv_2105_11273.qpskOutputLaw`:
  Normalized OB conditional, marginal, and 2D QPSK output probability laws.
* `Papers.arxiv_2105_11273.qpskOutputLaw_fst`,
  `Papers.arxiv_2105_11273.qpskOutputLaw_snd`: Marginal identities for $\rho_\gamma$.
* `Papers.arxiv_2105_11273.mutualInfo_qpskOutputLaw`,
  `Papers.arxiv_2105_11273.mutualInfo_qpskOutputLaw_ne_top`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_eq_toReal_mutualInfo_div_log_two`: Exact
  mutual-information representation of $D_T(\gamma)$.
-/

public section

namespace Papers.arxiv_2105_11273

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

/-! ### Normalized OB Output Laws and 2D QPSK Output Law -/

/-- Normalized 1D OB conditional output law $Q_0 = \mathcal{N}(0, 1/2)$ given $v^o = 0$. -/
noncomputable def obLawZero : Measure ℝ :=
  gaussianReal 0 (1 / 2 : ℝ≥0)

theorem obLawZero_def : obLawZero = gaussianReal 0 (1 / 2 : ℝ≥0) := by rfl

instance instIsProbabilityMeasureObLawZero : IsProbabilityMeasure obLawZero := by
  rw [obLawZero_def]
  infer_instance

/-- Normalized 1D OB conditional output law
$Q_{1,\gamma} = \frac{1}{2}\mathcal{N}(\sqrt{\gamma}, 1/2) +
\frac{1}{2}\mathcal{N}(-\sqrt{\gamma}, 1/2)$ given $v^o = 1$ at SNR $\gamma \ge 0$. -/
noncomputable def obLawOne (γ : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (√γ) (1 / 2 : ℝ≥0) +
    (1 / 2 : ℝ≥0∞) • gaussianReal (-√γ) (1 / 2 : ℝ≥0)

theorem obLawOne_def (γ : ℝ) :
    obLawOne γ =
      (1 / 2 : ℝ≥0∞) • gaussianReal (√γ) (1 / 2 : ℝ≥0) +
        (1 / 2 : ℝ≥0∞) • gaussianReal (-√γ) (1 / 2 : ℝ≥0) := by rfl

instance instIsProbabilityMeasureObLawOne (γ : ℝ) : IsProbabilityMeasure (obLawOne γ) := by
  refine ⟨?_⟩
  rw [obLawOne_def]
  simp [ENNReal.inv_two_add_inv_two]

/-- Normalized 1D OB marginal output law
$M_\gamma = \frac{1}{2} Q_0 + \frac{1}{2} Q_{1,\gamma}$ at SNR $\gamma \ge 0$. -/
noncomputable def obMarginalLaw (γ : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • obLawZero + (1 / 2 : ℝ≥0∞) • obLawOne γ

theorem obMarginalLaw_def (γ : ℝ) :
    obMarginalLaw γ = (1 / 2 : ℝ≥0∞) • obLawZero + (1 / 2 : ℝ≥0∞) • obLawOne γ := by rfl

instance instIsProbabilityMeasureObMarginalLaw (γ : ℝ) :
    IsProbabilityMeasure (obMarginalLaw γ) := by
  refine ⟨?_⟩
  rw [obMarginalLaw_def]
  simp [ENNReal.inv_two_add_inv_two]

/-- Normalized 2D QPSK output law
$\rho_\gamma = \frac{1}{2}(Q_{1,\gamma} \otimes Q_0) +
\frac{1}{2}(Q_0 \otimes Q_{1,\gamma})$ at SNR $\gamma \ge 0$. -/
noncomputable def qpskOutputLaw (γ : ℝ) : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (obLawOne γ).prod obLawZero +
    (1 / 2 : ℝ≥0∞) • obLawZero.prod (obLawOne γ)

theorem qpskOutputLaw_def (γ : ℝ) :
    qpskOutputLaw γ =
      (1 / 2 : ℝ≥0∞) • (obLawOne γ).prod obLawZero +
        (1 / 2 : ℝ≥0∞) • obLawZero.prod (obLawOne γ) := by rfl

instance instIsProbabilityMeasureQpskOutputLaw (γ : ℝ) :
    IsProbabilityMeasure (qpskOutputLaw γ) := by
  refine ⟨?_⟩
  rw [qpskOutputLaw_def]
  simp [ENNReal.inv_two_add_inv_two]

private theorem measure_fst_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) : (μ + ν).fst = μ.fst + ν.fst :=
  Measure.fst_add

private theorem measure_fst_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure (α × β)) : (c • μ).fst = c • μ.fst := by
  ext s hs
  rw [Measure.fst_apply hs, smul_apply, smul_apply, Measure.fst_apply hs]

private theorem measure_snd_add {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) : (μ + ν).snd = μ.snd + ν.snd :=
  Measure.snd_add

private theorem measure_snd_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure (α × β)) : (c • μ).snd = c • μ.snd := by
  ext s hs
  rw [Measure.snd_apply hs, smul_apply, smul_apply, Measure.snd_apply hs]

@[simp]
theorem qpskOutputLaw_fst (γ : ℝ) : (qpskOutputLaw γ).fst = obMarginalLaw γ := by
  rw [qpskOutputLaw_def, obMarginalLaw_def, measure_fst_add, measure_fst_smul, measure_fst_smul,
    Measure.fst_prod, Measure.fst_prod]
  simp [add_comm]

@[simp]
theorem qpskOutputLaw_snd (γ : ℝ) : (qpskOutputLaw γ).snd = obMarginalLaw γ := by
  rw [qpskOutputLaw_def, obMarginalLaw_def, measure_snd_add, measure_snd_smul, measure_snd_smul,
    Measure.snd_prod, Measure.snd_prod]

/-! ### Lebesgue Densities of Normalized Laws and Exact KL Identity for $D_T(\gamma)$ -/

private theorem noiseVarNNReal_inv_sqrt_two :
    noiseVarNNReal (1 / √2) = (1 / 2 : ℝ≥0) := by
  ext
  simp [coe_noiseVarNNReal, one_div, inv_pow, Real.sq_sqrt zero_le_two]

private theorem snr1D_sqrt_inv_sqrt_two {γ : ℝ} (hγ : 0 ≤ γ) :
    snr1D (√γ) (1 / √2) = γ := by
  rw [snr1D_eq, Real.sq_sqrt hγ, one_div, inv_pow, Real.sq_sqrt zero_le_two]
  ring

private noncomputable def obPDFZero (z : ℝ) : ℝ :=
  gaussianPDFReal 0 (1 / 2 : ℝ≥0) z

private noncomputable def obPDFOne (γ z : ℝ) : ℝ :=
  (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2

private noncomputable def obMarginalPDF (γ z : ℝ) : ℝ :=
  (obPDFZero z + obPDFOne γ z) / 2

private noncomputable def qpskJointPDF (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (obPDFOne γ z.1 * obPDFZero z.2 + obPDFZero z.1 * obPDFOne γ z.2) / 2

private noncomputable def obMarginalProdPDF (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  obMarginalPDF γ z.1 * obMarginalPDF γ z.2

private theorem obPDFZero_eq_obCondPDF1D (γ z : ℝ) :
    obPDFZero z = obCondPDF1D (√γ) (1 / √2) 0 z := by
  rw [obCondPDF1D_zero, noiseVarNNReal_inv_sqrt_two]
  rfl

private theorem obPDFOne_eq_obCondPDF1D (γ z : ℝ) :
    obPDFOne γ z = obCondPDF1D (√γ) (1 / √2) 1 z := by
  rw [obCondPDF1D_one, noiseVarNNReal_inv_sqrt_two]
  rfl

private theorem obMarginalPDF_eq_marginalPDF1D (γ z : ℝ) :
    obMarginalPDF γ z = marginalPDF1D (√γ) (1 / √2) z := by
  rw [marginalPDF1D_eq_avg, ← obPDFZero_eq_obCondPDF1D γ z, ← obPDFOne_eq_obCondPDF1D γ z]
  rfl

private theorem obPDFZero_pos (z : ℝ) : 0 < obPDFZero z :=
  gaussianPDFReal_pos 0 (1 / 2 : ℝ≥0) z half_nnreal_ne_zero

private theorem obPDFOne_pos (γ z : ℝ) : 0 < obPDFOne γ z := by
  have h1 := gaussianPDFReal_pos (√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero
  have h2 := gaussianPDFReal_pos (-√γ) (1 / 2 : ℝ≥0) z half_nnreal_ne_zero
  change 0 < (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
    gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2
  linarith

private theorem obMarginalPDF_pos (γ z : ℝ) : 0 < obMarginalPDF γ z := by
  change 0 < (obPDFZero z + obPDFOne γ z) / 2
  linarith [obPDFZero_pos z, obPDFOne_pos γ z]

private theorem qpskJointPDF_pos (γ : ℝ) (z : ℝ × ℝ) : 0 < qpskJointPDF γ z := by
  have h1 := mul_pos (obPDFOne_pos γ z.1) (obPDFZero_pos z.2)
  have h2 := mul_pos (obPDFZero_pos z.1) (obPDFOne_pos γ z.2)
  change 0 < (obPDFOne γ z.1 * obPDFZero z.2 + obPDFZero z.1 * obPDFOne γ z.2) / 2
  linarith

private theorem obMarginalProdPDF_pos (γ : ℝ) (z : ℝ × ℝ) : 0 < obMarginalProdPDF γ z :=
  mul_pos (obMarginalPDF_pos γ z.1) (obMarginalPDF_pos γ z.2)

private theorem continuous_obPDFZero : Continuous obPDFZero := by
  change Continuous (fun z ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) z)
  simp_rw [gaussianPDFReal_def]
  fun_prop

private theorem continuous_obPDFOne (γ : ℝ) : Continuous (obPDFOne γ) := by
  change Continuous (fun z ↦ (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
    gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2)
  simp_rw [gaussianPDFReal_def]
  fun_prop

private theorem continuous_obMarginalPDF (γ : ℝ) : Continuous (obMarginalPDF γ) :=
  (continuous_obPDFZero.add (continuous_obPDFOne γ)).div_const 2

private theorem continuous_qpskJointPDF (γ : ℝ) : Continuous (qpskJointPDF γ) := by
  refine (((continuous_obPDFOne γ).comp continuous_fst).mul
    (continuous_obPDFZero.comp continuous_snd)).add ?_ |>.div_const 2
  exact (continuous_obPDFZero.comp continuous_fst).mul
    ((continuous_obPDFOne γ).comp continuous_snd)

private theorem continuous_obMarginalProdPDF (γ : ℝ) : Continuous (obMarginalProdPDF γ) :=
  ((continuous_obMarginalPDF γ).comp continuous_fst).mul
    ((continuous_obMarginalPDF γ).comp continuous_snd)

private theorem obLawZero_eq_withDensity :
    obLawZero = volume.withDensity (fun z ↦ ENNReal.ofReal (obPDFZero z)) := by
  rw [obLawZero_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero]
  simp only [gaussianPDF_def]
  rfl

private theorem half_ennreal_eq_ofReal : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private theorem obLawOne_eq_withDensity (γ : ℝ) :
    obLawOne γ = volume.withDensity (fun z ↦ ENNReal.ofReal (obPDFOne γ z)) := by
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
    half_ennreal_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (1 / 2 : ℝ) * gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
      (1 / 2 : ℝ) * gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z =
    (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2
  ring

private theorem obMarginalLaw_eq_withDensity (γ : ℝ) :
    obMarginalLaw γ = volume.withDensity (fun z ↦ ENNReal.ofReal (obMarginalPDF γ z)) := by
  rw [obMarginalLaw_def, obLawZero_eq_withDensity, obLawOne_eq_withDensity]
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (obPDFZero z)) :=
    continuous_obPDFZero.measurable.ennreal_ofReal
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (obPDFOne γ z)) :=
    (continuous_obPDFOne γ).measurable.ennreal_ofReal
  rw [← withDensity_smul _ hm0, ← withDensity_smul _ hm1,
    ← withDensity_add_left (hm0.const_smul _)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hp0 := (obPDFZero_pos z).le
  have hp1 := (obPDFOne_pos γ z).le
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    half_ennreal_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (1 / 2 : ℝ) * obPDFZero z + (1 / 2 : ℝ) * obPDFOne γ z =
    (obPDFZero z + obPDFOne γ z) / 2
  ring

private theorem qpskOutputLaw_eq_withDensity (γ : ℝ) :
    qpskOutputLaw γ = volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (qpskJointPDF γ z)) := by
  rw [qpskOutputLaw_def, obLawZero_eq_withDensity, obLawOne_eq_withDensity, Measure.volume_eq_prod]
  have hm0 : Measurable (fun z ↦ ENNReal.ofReal (obPDFZero z)) :=
    continuous_obPDFZero.measurable.ennreal_ofReal
  have hm1 : Measurable (fun z ↦ ENNReal.ofReal (obPDFOne γ z)) :=
    (continuous_obPDFOne γ).measurable.ennreal_ofReal
  rw [prod_withDensity hm1 hm0, prod_withDensity hm0 hm1]
  have hpA : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (obPDFOne γ z.1) * ENNReal.ofReal (obPDFZero z.2)) :=
    (hm1.comp measurable_fst).mul (hm0.comp measurable_snd)
  have hpB : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (obPDFZero z.1) * ENNReal.ofReal (obPDFOne γ z.2)) :=
    (hm0.comp measurable_fst).mul (hm1.comp measurable_snd)
  rw [← withDensity_smul _ hpA, ← withDensity_smul _ hpB,
    ← withDensity_add_left (hpA.const_smul _)]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  have h01 := (obPDFOne_pos γ z.1).le
  have h02 := (obPDFZero_pos z.2).le
  have h11 := (obPDFZero_pos z.1).le
  have h12 := (obPDFOne_pos γ z.2).le
  have ha0 : 0 ≤ (1 / 2 : ℝ) * (obPDFOne γ z.1 * obPDFZero z.2) := by positivity
  have hb0 : 0 ≤ (1 / 2 : ℝ) * (obPDFZero z.1 * obPDFOne γ z.2) := by positivity
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul h01, ← ENNReal.ofReal_mul h11,
    half_ennreal_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add ha0 hb0]
  congr 1
  change (1 / 2 : ℝ) * (obPDFOne γ z.1 * obPDFZero z.2) +
      (1 / 2 : ℝ) * (obPDFZero z.1 * obPDFOne γ z.2) =
    (obPDFOne γ z.1 * obPDFZero z.2 + obPDFZero z.1 * obPDFOne γ z.2) / 2
  ring

private theorem obMarginalProd_eq_withDensity (γ : ℝ) :
    (obMarginalLaw γ).prod (obMarginalLaw γ) =
      volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (obMarginalProdPDF γ z)) := by
  rw [obMarginalLaw_eq_withDensity, Measure.volume_eq_prod]
  have hm : Measurable (fun z ↦ ENNReal.ofReal (obMarginalPDF γ z)) :=
    (continuous_obMarginalPDF γ).measurable.ennreal_ofReal
  rw [prod_withDensity hm hm]
  refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul (obMarginalPDF_pos γ z.1).le]
  rfl

private theorem qpskOutputLaw_ac_prod (γ : ℝ) :
    qpskOutputLaw γ ≪ (obMarginalLaw γ).prod (obMarginalLaw γ) := by
  rw [qpskOutputLaw_eq_withDensity, obMarginalProd_eq_withDensity]
  refine (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous'
      (continuous_obMarginalProdPDF γ).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (obMarginalProdPDF_pos γ z)).ne'))

private theorem llr_qpskOutputLaw_ae (γ : ℝ) :
    llr (qpskOutputLaw γ) ((obMarginalLaw γ).prod (obMarginalLaw γ)) =ᵐ[qpskOutputLaw γ]
      fun z ↦ Real.log (qpskJointPDF γ z / obMarginalProdPDF γ z) := by
  have hac_vol : volume ≪ (obMarginalLaw γ).prod (obMarginalLaw γ) := by
    rw [obMarginalProd_eq_withDensity]
    exact withDensity_absolutelyContinuous'
      (continuous_obMarginalProdPDF γ).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (obMarginalProdPDF_pos γ z)).ne')
  have h1 : qpskOutputLaw γ ≪ volume := by
    rw [qpskOutputLaw_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have h2 : (obMarginalLaw γ).prod (obMarginalLaw γ) ≪ volume := by
    rw [obMarginalProd_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hdiv : (qpskOutputLaw γ).rnDeriv ((obMarginalLaw γ).prod (obMarginalLaw γ)) =ᵐ[volume]
      fun z ↦ (qpskOutputLaw γ).rnDeriv volume z /
        ((obMarginalLaw γ).prod (obMarginalLaw γ)).rnDeriv volume z :=
    hac_vol.ae_le (Measure.rnDeriv_eq_div h1 h2)
  have hrn1 : (qpskOutputLaw γ).rnDeriv volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (qpskJointPDF γ z) := by
    rw [qpskOutputLaw_eq_withDensity]
    exact Measure.rnDeriv_withDensity volume
      (continuous_qpskJointPDF γ).measurable.ennreal_ofReal
  have hrn2 : ((obMarginalLaw γ).prod (obMarginalLaw γ)).rnDeriv volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (obMarginalProdPDF γ z) := by
    rw [obMarginalProd_eq_withDensity]
    exact Measure.rnDeriv_withDensity volume
      (continuous_obMarginalProdPDF γ).measurable.ennreal_ofReal
  refine h1.ae_le ?_
  filter_upwards [hdiv, hrn1, hrn2] with z hdz h1z h2z
  simp only [llr_def]
  rw [hdz, h1z, h2z, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (qpskJointPDF_pos γ z).le,
    ENNReal.toReal_ofReal (obMarginalProdPDF_pos γ z).le]

private theorem logb_eq_log_div_log_two (x : ℝ) : logb 2 x = Real.log x / Real.log 2 := rfl

private theorem obPDFZero_eq_gaussianKernel (z : ℝ) :
    obPDFZero z = (√π)⁻¹ * gaussianKernel z 0 := by
  change gaussianPDFReal 0 (1 / 2 : ℝ≥0) z = (√π)⁻¹ * gaussianKernel z 0
  rw [gaussianPDFReal_zero_half, gaussianKernel_zero_right]

private theorem obPDFOne_eq_gaussianKernel (γ z : ℝ) :
    obPDFOne γ z = (√π)⁻¹ * ((gaussianKernel z (√γ) + gaussianKernel z (-√γ)) / 2) := by
  change (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2 = _
  simp only [gaussianPDFReal_def, gaussianKernel_def]
  have h12' : (2 : ℝ) * π * ((1 / 2 : ℝ≥0) : ℝ) = π := by push_cast; ring
  have h2' : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by push_cast; ring
  rw [h12', h2']
  simp only [div_one]
  ring

private theorem gaussianKernel_mul_gaussianKernel (x a b : ℝ) :
    gaussianKernel x a * gaussianKernel x b =
      Real.exp (-((x - a) ^ 2 + (x - b) ^ 2)) := by
  simp only [gaussianKernel_def, ← Real.exp_add]
  congr 1
  ring

private theorem gaussianKernel_sub_shift (x a b : ℝ) :
    gaussianKernel (x - a) b = gaussianKernel x (a + b) := by
  simp only [gaussianKernel_def]
  congr 2
  ring

private theorem gaussianKernel_factor (x a : ℝ) :
    gaussianKernel x a = Real.exp (2 * x * a - a ^ 2) * gaussianKernel x 0 := by
  simp only [gaussianKernel_def, ← Real.exp_add]
  congr 1
  ring

private theorem obRatioPos_sub_sqrt (γ u : ℝ) :
    obRatioPos γ (u - √γ) = obPDFZero u / obPDFOne γ u := by
  rw [obRatioPos_def, obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
  have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [gaussianKernel_sub_shift u (√γ) (-√γ), gaussianKernel_sub_shift u (√γ) 0,
    gaussianKernel_sub_shift u (√γ) (-2 * √γ), add_neg_cancel, add_zero]
  have e_neg : √γ + -2 * √γ = -√γ := by ring
  rw [e_neg]
  field_simp [hpi]

private theorem qpskLowIntegrand1_sub_sqrt_eval (γ u v : ℝ) :
    qpskLowIntegrand1 γ ⟨u - √γ, v⟩ =
      Real.log (2 * qpskJointPDF γ (u, v) / (obPDFOne γ u * obPDFZero v)) / Real.log 2 := by
  have h01 : 0 < obPDFOne γ u := obPDFOne_pos γ u
  have h02 : 0 < obPDFZero v := obPDFZero_pos v
  have hob : obRatioZero γ v = obPDFOne γ v / obPDFZero v := by
    rw [obRatioZero_def, obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
    have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    field_simp [hpi]
  have h2q :
      2 * qpskJointPDF γ (u, v) = obPDFOne γ u * obPDFZero v + obPDFZero u * obPDFOne γ v := by
    change 2 * ((obPDFOne γ u * obPDFZero v + obPDFZero u * obPDFOne γ v) / 2) = _
    ring
  rw [qpskLowIntegrand1_eq_obRatio, logb_eq_log_div_log_two]
  dsimp only
  rw [obRatioPos_sub_sqrt, hob, h2q]
  congr 1
  field_simp [h01.ne', h02.ne']

private theorem qpskLowIntegrand1_eval (γ : ℝ) (w : ℝ × ℝ) :
    qpskLowIntegrand1 γ ⟨w.1, w.2⟩ =
      Real.log (2 * qpskJointPDF γ (w.1 + √γ, w.2) /
        (obPDFOne γ (w.1 + √γ) * obPDFZero w.2)) / Real.log 2 := by
  have h := qpskLowIntegrand1_sub_sqrt_eval γ (w.1 + √γ) w.2
  have hu : w.1 + √γ - √γ = w.1 := by ring
  rwa [hu] at h

private theorem obPDFOne_neg (γ z : ℝ) : obPDFOne γ (-z) = obPDFOne γ z := by
  change (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) (-z) +
      gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) (-z)) / 2 =
    (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2
  simp only [gaussianPDFReal_def]
  have e1 : (-z - √γ) ^ 2 = (z - -√γ) ^ 2 := by ring
  have e2 : (-z - -√γ) ^ 2 = (z - √γ) ^ 2 := by ring
  rw [e1, e2]
  ring

private theorem obPDFZero_neg (z : ℝ) : obPDFZero (-z) = obPDFZero z := by
  change gaussianPDFReal 0 (1 / 2 : ℝ≥0) (-z) = gaussianPDFReal 0 (1 / 2 : ℝ≥0) z
  simp only [gaussianPDFReal_def]
  have e1 : (-z - 0) ^ 2 = (z - 0) ^ 2 := by ring
  rw [e1]

private theorem qpskJointPDF_neg_fst (γ : ℝ) (w : ℝ × ℝ) :
    qpskJointPDF γ (-w.1, w.2) = qpskJointPDF γ w := by
  change (obPDFOne γ (-w.1) * obPDFZero w.2 + obPDFZero (-w.1) * obPDFOne γ w.2) / 2 =
    (obPDFOne γ w.1 * obPDFZero w.2 + obPDFZero w.1 * obPDFOne γ w.2) / 2
  rw [obPDFOne_neg, obPDFZero_neg]

private theorem qpskJointPDF_swap (γ : ℝ) (w : ℝ × ℝ) :
    qpskJointPDF γ (w.2, w.1) = qpskJointPDF γ w := by
  change (obPDFOne γ w.2 * obPDFZero w.1 + obPDFZero w.2 * obPDFOne γ w.1) / 2 =
    (obPDFOne γ w.1 * obPDFZero w.2 + obPDFZero w.1 * obPDFOne γ w.2) / 2
  ring

private theorem integrable_obPDFZero_mul_qpskLow1 (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
      (obPDFZero w.1 * obPDFZero w.2) * (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2)) := by
  have hle : ∀ w : ℝ × ℝ,
      ‖(obPDFZero w.1 * obPDFZero w.2) * (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2)‖ ≤
        Real.log 2 * ((obPDFZero w.1 * (2 + w.1 ^ 2 / Real.log 2)) * obPDFZero w.2 +
          obPDFZero w.1 * (obPDFZero w.2 * (2 + w.2 ^ 2 / Real.log 2))) := by
    intro w
    have h01 := (obPDFZero_pos w.1).le
    have h02 := (obPDFZero_pos w.2).le
    have hq0 := qpskLowIntegrand1_nonneg γ ⟨w.1, w.2⟩
    have hqb := qpskLowIntegrand1_le_quadBound2D γ w
    have hlog2 := (Real.log_pos one_lt_two).le
    rw [Real.norm_of_nonneg (by positivity)]
    have hquad : qpskLowIntegrand1 γ ⟨w.1, w.2⟩ ≤
        (2 + w.1 ^ 2 / Real.log 2) + (2 + w.2 ^ 2 / Real.log 2) := hqb
    calc
      (obPDFZero w.1 * obPDFZero w.2) * (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2) =
        Real.log 2 * ((obPDFZero w.1 * obPDFZero w.2) * qpskLowIntegrand1 γ ⟨w.1, w.2⟩) := by
        ring
      _ ≤ Real.log 2 * ((obPDFZero w.1 * obPDFZero w.2) *
          ((2 + w.1 ^ 2 / Real.log 2) + (2 + w.2 ^ 2 / Real.log 2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hquad (mul_nonneg h01 h02)) hlog2
      _ = Real.log 2 * ((obPDFZero w.1 * (2 + w.1 ^ 2 / Real.log 2)) * obPDFZero w.2 +
          obPDFZero w.1 * (obPDFZero w.2 * (2 + w.2 ^ 2 / Real.log 2))) := by
        ring
  have hint1 : Integrable (fun w : ℝ × ℝ ↦
      (obPDFZero w.1 * (2 + w.1 ^ 2 / Real.log 2)) * obPDFZero w.2) := by
    rw [Measure.volume_eq_prod]
    exact integrable_pdf_mul_quad_bound.mul_prod (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0))
  have hint2 : Integrable (fun w : ℝ × ℝ ↦
      obPDFZero w.1 * (obPDFZero w.2 * (2 + w.2 ^ 2 / Real.log 2))) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).mul_prod integrable_pdf_mul_quad_bound
  have hmeas : AEStronglyMeasurable (fun w : ℝ × ℝ ↦
      (obPDFZero w.1 * obPDFZero w.2) * (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_obPDFZero.comp continuous_fst).mul
      (continuous_obPDFZero.comp continuous_snd)).mul ?_
    refine Continuous.mul ?_ continuous_const
    simp_rw [qpskLowIntegrand1_eval]
    have hshift : Continuous (fun w : ℝ × ℝ ↦ (w.1 + √γ, w.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    refine Continuous.div_const (Continuous.log ?_ fun w ↦ ?_) _
    · refine Continuous.div (continuous_const.mul ((continuous_qpskJointPDF γ).comp hshift))
        (((continuous_obPDFOne γ).comp (continuous_fst.add continuous_const)).mul
          (continuous_obPDFZero.comp continuous_snd)) fun w ↦ ?_
      exact (mul_pos (obPDFOne_pos γ (w.1 + √γ)) (obPDFZero_pos w.2)).ne'
    · exact (div_pos (mul_pos zero_lt_two (qpskJointPDF_pos γ (w.1 + √γ, w.2)))
        (mul_pos (obPDFOne_pos γ (w.1 + √γ)) (obPDFZero_pos w.2))).ne'
  exact ((hint1.add hint2).const_mul (Real.log 2)).mono' hmeas (ae_of_all _ hle)

private theorem integral_obPDFZero_mul_qpskLow1 (γ : ℝ) :
    (∫ w : ℝ × ℝ, (obPDFZero w.1 * obPDFZero w.2) *
        (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2)) =
      expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 := by
  rw [expectComplexGaussian_eq_integral_prod, stdHalfGaussian_def,
    gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero]
  have hm0 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (obPDFZero x)) :=
    continuous_obPDFZero.measurable.ennreal_ofReal
  have hprod : (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).prod
      (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))) =
      volume.withDensity (fun w : ℝ × ℝ ↦ ENNReal.ofReal (obPDFZero w.1 * obPDFZero w.2)) := by
    rw [Measure.volume_eq_prod]
    have hgp : gaussianPDF 0 (1 / 2 : ℝ≥0) = fun x ↦ ENNReal.ofReal (obPDFZero x) := rfl
    rw [hgp, prod_withDensity hm0 hm0]
    refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul (obPDFZero_pos w.1).le]
  rw [hprod, ← integral_mul_const]
  have hmprod : Measurable (fun w : ℝ × ℝ ↦ ENNReal.ofReal (obPDFZero w.1 * obPDFZero w.2)) :=
    ((continuous_obPDFZero.comp continuous_fst).mul
      (continuous_obPDFZero.comp continuous_snd)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmprod
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_pos (obPDFZero_pos w.1) (obPDFZero_pos w.2)).le]

private theorem log_qpskJoint_div_branch_shift (γ : ℝ) (w : ℝ × ℝ) :
    Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2)) =
      qpskLowIntegrand1 γ ⟨w.1 - √γ, w.2⟩ * Real.log 2 := by
  rw [qpskLowIntegrand1_eq_obRatio, logb_eq_log_div_log_two,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  dsimp only
  rw [obRatioPos_sub_sqrt]
  have h01 : 0 < obPDFOne γ w.1 := obPDFOne_pos γ w.1
  have h02 : 0 < obPDFZero w.2 := obPDFZero_pos w.2
  have h2q :
      2 * qpskJointPDF γ w = obPDFOne γ w.1 * obPDFZero w.2 + obPDFZero w.1 * obPDFOne γ w.2 := by
    change 2 * ((obPDFOne γ w.1 * obPDFZero w.2 + obPDFZero w.1 * obPDFOne γ w.2) / 2) = _
    ring
  have hob : obRatioZero γ w.2 = obPDFOne γ w.2 / obPDFZero w.2 := by
    rw [obRatioZero_def, obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
    have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    field_simp [hpi]
  rw [h2q, hob]
  congr 1
  field_simp [h01.ne', h02.ne']

private theorem posBranch_mul_log_ratio_eq (γ : ℝ) :
    (fun w : ℝ × ℝ ↦
      (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
    fun w : ℝ × ℝ ↦
      (obPDFZero (w.1 - √γ) * obPDFZero w.2) *
        (qpskLowIntegrand1 γ ⟨w.1 - √γ, w.2⟩ * Real.log 2) := by
  ext w
  have hpdf : gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 = obPDFZero (w.1 - √γ) := by
    simp only [obPDFZero, gaussianPDFReal_def, sub_zero]
  rw [hpdf, log_qpskJoint_div_branch_shift]

private theorem negBranch_mul_log_ratio_eq (γ : ℝ) :
    (fun w : ℝ × ℝ ↦
      (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
    fun w : ℝ × ℝ ↦
      (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) (-w.1) * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ (-w.1, w.2) / (obPDFOne γ (-w.1) * obPDFZero w.2)) := by
  ext w
  have hpdf : gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 =
      gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) (-w.1) := by
    simp only [gaussianPDFReal_def]
    congr 2
    ring
  rw [hpdf, qpskJointPDF_neg_fst, obPDFOne_neg]

private theorem posBranch_mul_log_ratio_integrable (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
      (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) := by
  rw [posBranch_mul_log_ratio_eq]
  have hmp : MeasurePreserving (fun w : ℝ × ℝ ↦ (w.1 - √γ, w.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume (√γ)).prod (MeasurePreserving.id volume)
  exact (hmp.integrable_comp_emb
    (Homeomorph.prodCongr (Homeomorph.subRight (√γ))
      (Homeomorph.refl ℝ)).toMeasurableEquiv.measurableEmbedding).mpr
    (integrable_obPDFZero_mul_qpskLow1 γ)

private theorem negBranch_mul_log_ratio_integrable (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
      (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) := by
  rw [negBranch_mul_log_ratio_eq]
  have hmp : MeasurePreserving (fun w : ℝ × ℝ ↦ (-w.1, w.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  exact (hmp.integrable_comp_emb
    (Homeomorph.prodCongr (Homeomorph.neg ℝ)
      (Homeomorph.refl ℝ)).toMeasurableEquiv.measurableEmbedding).mpr
    (posBranch_mul_log_ratio_integrable γ)

private theorem integrable_obPDFOne_obPDFZero_mul_log_ratio (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
      (obPDFOne γ w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) := by
  have havg :
      (fun w : ℝ × ℝ ↦
        (obPDFOne γ w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
      fun w : ℝ × ℝ ↦
        (1 / 2 : ℝ) * ((gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) +
        (1 / 2 : ℝ) * ((gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) := by
    ext w
    change ((gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 +
        gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1) / 2 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2)) = _
    ring
  rw [havg]
  exact ((posBranch_mul_log_ratio_integrable γ).const_mul _).add
    ((negBranch_mul_log_ratio_integrable γ).const_mul _)

private theorem posBranch_mul_log_ratio_integral (γ : ℝ) :
    (∫ w : ℝ × ℝ, (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
      expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 := by
  rw [posBranch_mul_log_ratio_eq]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (Homeomorph.prodCongr (Homeomorph.subRight (√γ)) (Homeomorph.refl ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume (√γ)).prod (MeasurePreserving.id volume)
  have hcomp :
      (∫ w : ℝ × ℝ, (obPDFZero (w.1 - √γ) * obPDFZero w.2) *
          (qpskLowIntegrand1 γ ⟨w.1 - √γ, w.2⟩ * Real.log 2)) =
        ∫ w : ℝ × ℝ, (obPDFZero (e w).1 * obPDFZero (e w).2) *
          (qpskLowIntegrand1 γ ⟨(e w).1, (e w).2⟩ * Real.log 2) := rfl
  rw [hcomp, hmp.integral_comp' (fun w : ℝ × ℝ ↦
    (obPDFZero w.1 * obPDFZero w.2) * (qpskLowIntegrand1 γ ⟨w.1, w.2⟩ * Real.log 2)),
    integral_obPDFZero_mul_qpskLow1]

private theorem negBranch_mul_log_ratio_integral (γ : ℝ) :
    (∫ w : ℝ × ℝ, (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
      expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 := by
  rw [negBranch_mul_log_ratio_eq]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hcomp :
      (∫ w : ℝ × ℝ, (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) (-w.1) * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ (-w.1, w.2) / (obPDFOne γ (-w.1) * obPDFZero w.2))) =
        ∫ w : ℝ × ℝ, (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) (e w).1 * obPDFZero (e w).2) *
          Real.log (2 * qpskJointPDF γ (e w) / (obPDFOne γ (e w).1 * obPDFZero (e w).2)) := rfl
  rw [hcomp, hmp.integral_comp' (fun w : ℝ × ℝ ↦
    (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
      Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))),
    posBranch_mul_log_ratio_integral]

private theorem integral_obPDFOne_obPDFZero_mul_log_ratio (γ : ℝ) :
    (∫ w : ℝ × ℝ, (obPDFOne γ w.1 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
      expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 := by
  have havg :
      (fun w : ℝ × ℝ ↦
        (obPDFOne γ w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) =
      fun w : ℝ × ℝ ↦
        (1 / 2 : ℝ) * ((gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) +
        (1 / 2 : ℝ) * ((gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1 * obPDFZero w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))) := by
    ext w
    change ((gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) w.1 +
        gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) w.1) / 2 * obPDFZero w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2)) = _
    ring
  rw [havg,
    integral_add ((posBranch_mul_log_ratio_integrable γ).const_mul _)
      ((negBranch_mul_log_ratio_integrable γ).const_mul _),
    integral_const_mul, integral_const_mul,
    posBranch_mul_log_ratio_integral, negBranch_mul_log_ratio_integral]
  ring

private theorem integrable_obPDFZero_obPDFOne_mul_log_ratio (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
      (obPDFZero w.1 * obPDFOne γ w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFZero w.1 * obPDFOne γ w.2))) := by
  have hswap :
      (fun w : ℝ × ℝ ↦
        (obPDFZero w.1 * obPDFOne γ w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFZero w.1 * obPDFOne γ w.2))) =
      fun w : ℝ × ℝ ↦
        (obPDFOne γ w.2 * obPDFZero w.1) *
          Real.log (2 * qpskJointPDF γ (w.2, w.1) / (obPDFOne γ w.2 * obPDFZero w.1)) := by
    ext w
    rw [qpskJointPDF_swap, mul_comm (obPDFZero w.1), mul_comm (obPDFOne γ w.2)]
  rw [hswap]
  have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
    (integrable_obPDFOne_obPDFZero_mul_log_ratio γ)

private theorem integral_obPDFZero_obPDFOne_mul_log_ratio (γ : ℝ) :
    (∫ w : ℝ × ℝ, (obPDFZero w.1 * obPDFOne γ w.2) *
        Real.log (2 * qpskJointPDF γ w / (obPDFZero w.1 * obPDFOne γ w.2))) =
      expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 := by
  have hswap :
      (fun w : ℝ × ℝ ↦
        (obPDFZero w.1 * obPDFOne γ w.2) *
          Real.log (2 * qpskJointPDF γ w / (obPDFZero w.1 * obPDFOne γ w.2))) =
      fun w : ℝ × ℝ ↦
        (obPDFOne γ w.2 * obPDFZero w.1) *
          Real.log (2 * qpskJointPDF γ (w.2, w.1) / (obPDFOne γ w.2 * obPDFZero w.1)) := by
    ext w
    rw [qpskJointPDF_swap, mul_comm (obPDFZero w.1), mul_comm (obPDFOne γ w.2)]
  rw [hswap]
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hcomp :
      (∫ w : ℝ × ℝ, (obPDFOne γ w.2 * obPDFZero w.1) *
          Real.log (2 * qpskJointPDF γ (w.2, w.1) / (obPDFOne γ w.2 * obPDFZero w.1))) =
        ∫ w : ℝ × ℝ, (obPDFOne γ (MeasurableEquiv.prodComm w).1 *
            obPDFZero (MeasurableEquiv.prodComm w).2) *
          Real.log (2 * qpskJointPDF γ (MeasurableEquiv.prodComm w) /
            (obPDFOne γ (MeasurableEquiv.prodComm w).1 *
              obPDFZero (MeasurableEquiv.prodComm w).2)) := rfl
  rw [hcomp, hmp.integral_comp' (fun w : ℝ × ℝ ↦
    (obPDFOne γ w.1 * obPDFZero w.2) *
      Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))),
    integral_obPDFOne_obPDFZero_mul_log_ratio]

private theorem integrable_gaussian_shift_mul (μ : ℝ) {f : ℝ → ℝ}
    (hf : Integrable (fun w ↦ f (μ + w)) stdHalfGaussian) :
    Integrable (fun z : ℝ ↦ gaussianPDFReal μ (1 / 2 : ℝ≥0) z * f z) := by
  have h1 : Integrable (fun w : ℝ ↦ obPDFZero w * f (μ + w)) := by
    rw [stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hf
    refine hf.congr (ae_of_all _ fun w ↦ ?_)
    simp [toReal_gaussianPDF, obPDFZero, mul_comm]
  refine (h1.comp_sub_right μ).congr (ae_of_all _ fun z ↦ ?_)
  have hpdf : obPDFZero (z - μ) = gaussianPDFReal μ (1 / 2 : ℝ≥0) z := by
    simp only [obPDFZero, gaussianPDFReal_def, sub_zero]
  simp [hpdf]

private theorem integral_gaussian_shift_mul (μ : ℝ) (h : ℝ → ℝ) :
    (∫ z : ℝ, gaussianPDFReal μ (1 / 2 : ℝ≥0) z * h z) =
      expectHalfGaussian (fun w ↦ h (μ + w)) := by
  have h0 : (0 : ℝ) < 1 / √2 := by positivity
  have hi := integral_gaussianPDFReal_eq_expectHalfGaussian μ h0 h
  rw [noiseVarNNReal_inv_sqrt_two] at hi
  have hmul : √2 * (1 / √2) = 1 := mul_one_div_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)
  simpa [hmul, one_mul] using hi

private theorem obIntegrandZero_mul_log_two (γ z : ℝ) :
    Real.log (obPDFZero z / obMarginalPDF γ z) =
      Real.log 2 - obIntegrandZero γ z * Real.log 2 := by
  have h0pos := obPDFZero_pos z
  have hmpos := obMarginalPDF_pos γ z
  have hratio : obPDFZero z / obMarginalPDF γ z = 2 / (2 * obMarginalPDF γ z / obPDFZero z) := by
    field_simp [h0pos.ne', hmpos.ne']
  have h2m : 2 * obMarginalPDF γ z / obPDFZero z =
      1 + (gaussianKernel z (√γ) + gaussianKernel z (-√γ)) / (2 * gaussianKernel z 0) := by
    change 2 * ((obPDFZero z + obPDFOne γ z) / 2) / obPDFZero z = _
    rw [obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
    have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hk0 : gaussianKernel z 0 ≠ 0 := (gaussianKernel_pos z 0).ne'
    field_simp [hpi, hk0]
  have h2m_pos : 0 < 2 * obMarginalPDF γ z / obPDFZero z := by positivity
  rw [hratio, Real.log_div two_ne_zero h2m_pos.ne', h2m]
  have hob : obIntegrandZero γ z * Real.log 2 =
      Real.log (1 + (gaussianKernel z (√γ) + gaussianKernel z (-√γ)) /
        (2 * gaussianKernel z 0)) := by
    rw [obIntegrandZero_def, logb_eq_log_div_log_two,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  rw [hob]

private theorem obPDFOne_avg_def (γ : ℝ) :
    obPDFOne γ = fun z ↦
      (1 / 2 : ℝ) * gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z +
        (1 / 2 : ℝ) * gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z := by
  ext z
  change (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z + gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z) / 2 = _
  ring

private theorem integrable_obPDFOne (γ : ℝ) : Integrable (obPDFOne γ) := by
  rw [obPDFOne_avg_def]
  exact ((integrable_gaussianPDFReal (√γ) (1 / 2 : ℝ≥0)).const_mul _).add
    ((integrable_gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0)).const_mul _)

private theorem integrable_obPDFZero : Integrable obPDFZero :=
  integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)

private theorem integral_obPDFZero_eq_one : (∫ z : ℝ, obPDFZero z) = 1 := by
  have hi := integral_gaussian_shift_mul 0 (fun _ ↦ 1)
  simp only [mul_one, expectHalfGaussian_const] at hi
  exact hi

private theorem integral_obPDFOne_eq_one (γ : ℝ) : (∫ z : ℝ, obPDFOne γ z) = 1 := by
  have h1 := integral_gaussian_shift_mul (√γ) (fun _ ↦ 1)
  have h2 := integral_gaussian_shift_mul (-√γ) (fun _ ↦ 1)
  simp only [mul_one, expectHalfGaussian_const] at h1 h2
  rw [obPDFOne_avg_def,
    integral_add ((integrable_gaussianPDFReal (√γ) (1 / 2 : ℝ≥0)).const_mul _)
      ((integrable_gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0)).const_mul _),
    integral_const_mul, integral_const_mul, h1, h2]
  ring

private theorem integrable_obPDFZero_mul_log_div_marginal (γ : ℝ) :
    Integrable (fun z : ℝ ↦ obPDFZero z * Real.log (obPDFZero z / obMarginalPDF γ z)) := by
  have h1 : Integrable (fun z : ℝ ↦ obPDFZero z * Real.log 2) := integrable_obPDFZero.mul_const _
  have h2 : Integrable (fun z : ℝ ↦ obPDFZero z * (obIntegrandZero γ z * Real.log 2)) := by
    have h0 : Integrable (fun z : ℝ ↦ obPDFZero z * obIntegrandZero γ z) :=
      integrable_gaussian_shift_mul 0 (by simpa using integrable_stdHalfGaussian_obIntegrandZero γ)
    simpa [mul_assoc] using h0.mul_const (Real.log 2)
  refine (h1.sub h2).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [obIntegrandZero_mul_log_two, mul_sub]

private theorem integral_obPDFZero_mul_log_div_marginal (γ : ℝ) :
    (∫ z : ℝ, obPDFZero z * Real.log (obPDFZero z / obMarginalPDF γ z)) =
      (1 - expectHalfGaussian (obIntegrandZero γ)) * Real.log 2 := by
  have h1 : Integrable (fun z : ℝ ↦ obPDFZero z * Real.log 2) := integrable_obPDFZero.mul_const _
  have h2 : Integrable (fun z : ℝ ↦ obPDFZero z * (obIntegrandZero γ z * Real.log 2)) := by
    have h0 : Integrable (fun z : ℝ ↦ obPDFZero z * obIntegrandZero γ z) :=
      integrable_gaussian_shift_mul 0 (by simpa using integrable_stdHalfGaussian_obIntegrandZero γ)
    simpa [mul_assoc] using h0.mul_const (Real.log 2)
  have hfun :
      (fun z : ℝ ↦ obPDFZero z * Real.log (obPDFZero z / obMarginalPDF γ z)) =
        fun z : ℝ ↦ obPDFZero z * Real.log 2 -
          obPDFZero z * (obIntegrandZero γ z * Real.log 2) := by
    ext z
    rw [obIntegrandZero_mul_log_two, mul_sub]
  rw [hfun, integral_sub h1 h2, integral_mul_const, integral_obPDFZero_eq_one, one_mul]
  have hi := integral_gaussian_shift_mul 0 (fun z ↦ obIntegrandZero γ z * Real.log 2)
  have h0 : (fun w ↦ obIntegrandZero γ (0 + w) * Real.log 2) =
      fun w ↦ obIntegrandZero γ w * Real.log 2 := by
    ext w
    rw [zero_add]
  rw [h0, expectHalfGaussian_def, integral_mul_const, ← expectHalfGaussian_def] at hi
  have hi' : (∫ z : ℝ, obPDFZero z * (obIntegrandZero γ z * Real.log 2)) =
      expectHalfGaussian (obIntegrandZero γ) * Real.log 2 := hi
  rw [hi']
  ring

private theorem log_two_mul_marginal_div_obPDFOne_pos (γ w : ℝ) :
    Real.log (2 * obMarginalPDF γ (√γ + w) / obPDFOne γ (√γ + w)) =
      obIntegrandPos γ w * Real.log 2 := by
  have h1pos := obPDFOne_pos γ (√γ + w)
  have hmpos := obMarginalPDF_pos γ (√γ + w)
  have h2m : 2 * obMarginalPDF γ (√γ + w) / obPDFOne γ (√γ + w) =
      1 + 2 * gaussianKernel w (-√γ) / (gaussianKernel w 0 + gaussianKernel w (-2 * √γ)) := by
    change 2 * ((obPDFZero (√γ + w) + obPDFOne γ (√γ + w)) / 2) / obPDFOne γ (√γ + w) = _
    rw [obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
    have hk0 : gaussianKernel (√γ + w) 0 = gaussianKernel w (-√γ) := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    have hk1 : gaussianKernel (√γ + w) (√γ) = gaussianKernel w 0 := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    have hk2 : gaussianKernel (√γ + w) (-√γ) = gaussianKernel w (-2 * √γ) := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    rw [hk0, hk1, hk2]
    have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hden : gaussianKernel w 0 + gaussianKernel w (-2 * √γ) ≠ 0 :=
      (add_pos (gaussianKernel_pos w 0) (gaussianKernel_pos w (-2 * √γ))).ne'
    have hden' : gaussianKernel w 0 + gaussianKernel w (-(2 * √γ)) ≠ 0 := by
      simpa [neg_mul] using hden
    field_simp [hpi, hden']
    ring
  rw [h2m, obIntegrandPos_def, logb_eq_log_div_log_two,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private theorem log_two_mul_marginal_div_obPDFOne_neg (γ w : ℝ) :
    Real.log (2 * obMarginalPDF γ (-√γ + w) / obPDFOne γ (-√γ + w)) =
      obIntegrandNeg γ w * Real.log 2 := by
  have h1pos := obPDFOne_pos γ (-√γ + w)
  have hmpos := obMarginalPDF_pos γ (-√γ + w)
  have h2m : 2 * obMarginalPDF γ (-√γ + w) / obPDFOne γ (-√γ + w) =
      1 + 2 * gaussianKernel w (√γ) / (gaussianKernel w 0 + gaussianKernel w (2 * √γ)) := by
    change 2 * ((obPDFZero (-√γ + w) + obPDFOne γ (-√γ + w)) / 2) / obPDFOne γ (-√γ + w) = _
    rw [obPDFZero_eq_gaussianKernel, obPDFOne_eq_gaussianKernel]
    have hk0 : gaussianKernel (-√γ + w) 0 = gaussianKernel w (√γ) := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    have hk1 : gaussianKernel (-√γ + w) (√γ) = gaussianKernel w (2 * √γ) := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    have hk2 : gaussianKernel (-√γ + w) (-√γ) = gaussianKernel w 0 := by
      simp only [gaussianKernel_def]
      congr 2
      ring
    rw [hk0, hk1, hk2]
    have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hden : gaussianKernel w 0 + gaussianKernel w (2 * √γ) ≠ 0 :=
      (add_pos (gaussianKernel_pos w 0) (gaussianKernel_pos w (2 * √γ))).ne'
    have hden' : gaussianKernel w (2 * √γ) + gaussianKernel w 0 ≠ 0 := by
      rw [add_comm]
      exact hden
    field_simp [hpi, hden, hden']
    ring
  rw [h2m, obIntegrandNeg_def, logb_eq_log_div_log_two,
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

private theorem integrable_pos_gaussian_mul_log_marginal (γ : ℝ) :
    Integrable (fun z ↦ gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z *
      Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) := by
  refine integrable_gaussian_shift_mul (√γ) ?_
  simp_rw [log_two_mul_marginal_div_obPDFOne_pos]
  exact (integrable_stdHalfGaussian_obIntegrandPos γ).mul_const _

private theorem integrable_neg_gaussian_mul_log_marginal (γ : ℝ) :
    Integrable (fun z ↦ gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z *
      Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) := by
  refine integrable_gaussian_shift_mul (-√γ) ?_
  simp_rw [log_two_mul_marginal_div_obPDFOne_neg]
  exact (integrable_stdHalfGaussian_obIntegrandNeg γ).mul_const _

private theorem obPDFOne_log_ratio_eq (γ z : ℝ) :
    obPDFOne γ z * Real.log (obPDFOne γ z / obMarginalPDF γ z) =
      obPDFOne γ z * Real.log 2 -
        obPDFOne γ z * Real.log (2 * obMarginalPDF γ z / obPDFOne γ z) := by
  have h1pos := obPDFOne_pos γ z
  have hmpos := obMarginalPDF_pos γ z
  have hratio : obPDFOne γ z / obMarginalPDF γ z = 2 / (2 * obMarginalPDF γ z / obPDFOne γ z) := by
    field_simp [h1pos.ne', hmpos.ne']
  have h2m_pos : 0 < 2 * obMarginalPDF γ z / obPDFOne γ z := by positivity
  rw [hratio, Real.log_div two_ne_zero h2m_pos.ne']
  ring

private theorem integrable_obPDFOne_mul_log_marginal (γ : ℝ) :
    Integrable (fun z : ℝ ↦ obPDFOne γ z * Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) := by
  have havg : (fun z : ℝ ↦ obPDFOne γ z * Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) =
      fun z : ℝ ↦
        (1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z *
          Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) +
        (1 / 2 : ℝ) * (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z *
          Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) := by
    ext z
    rw [obPDFOne_avg_def]
    ring
  rw [havg]
  exact ((integrable_pos_gaussian_mul_log_marginal γ).const_mul _).add
    ((integrable_neg_gaussian_mul_log_marginal γ).const_mul _)

private theorem integrable_obPDFOne_mul_log_div_marginal (γ : ℝ) :
    Integrable (fun z : ℝ ↦ obPDFOne γ z * Real.log (obPDFOne γ z / obMarginalPDF γ z)) :=
  (((integrable_obPDFOne γ).mul_const _).sub (integrable_obPDFOne_mul_log_marginal γ)).congr
    (ae_of_all _ fun z ↦ (obPDFOne_log_ratio_eq γ z).symm)

private theorem integral_obPDFOne_mul_log_div_marginal (γ : ℝ) :
    (∫ z : ℝ, obPDFOne γ z * Real.log (obPDFOne γ z / obMarginalPDF γ z)) =
      (1 - expectHalfGaussian (obIntegrandPos γ)) * Real.log 2 := by
  have h1 : Integrable (fun z : ℝ ↦ obPDFOne γ z * Real.log 2) :=
    (integrable_obPDFOne γ).mul_const _
  have ha_int := integrable_pos_gaussian_mul_log_marginal γ
  have hb_int := integrable_neg_gaussian_mul_log_marginal γ
  have h2 := integrable_obPDFOne_mul_log_marginal γ
  have hfun :
      (fun z : ℝ ↦ obPDFOne γ z * Real.log (obPDFOne γ z / obMarginalPDF γ z)) =
        fun z : ℝ ↦ obPDFOne γ z * Real.log 2 -
          obPDFOne γ z * Real.log (2 * obMarginalPDF γ z / obPDFOne γ z) :=
    funext (obPDFOne_log_ratio_eq γ)
  rw [hfun, integral_sub h1 h2, integral_mul_const, integral_obPDFOne_eq_one, one_mul]
  have hint_a : (∫ z : ℝ, gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z *
      Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) =
      expectHalfGaussian (obIntegrandPos γ) * Real.log 2 := by
    rw [integral_gaussian_shift_mul]
    simp_rw [log_two_mul_marginal_div_obPDFOne_pos]
    rw [expectHalfGaussian_def, integral_mul_const, ← expectHalfGaussian_def]
  have hint_b : (∫ z : ℝ, gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z *
      Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) =
      expectHalfGaussian (obIntegrandPos γ) * Real.log 2 := by
    rw [integral_gaussian_shift_mul]
    simp_rw [log_two_mul_marginal_div_obPDFOne_neg]
    rw [expectHalfGaussian_def, integral_mul_const, ← expectHalfGaussian_def,
      expectHalfGaussian_obIntegrandNeg_eq_pos]
  have havg : (fun z : ℝ ↦ obPDFOne γ z * Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) =
      fun z : ℝ ↦
        (1 / 2 : ℝ) * (gaussianPDFReal (√γ) (1 / 2 : ℝ≥0) z *
          Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) +
        (1 / 2 : ℝ) * (gaussianPDFReal (-√γ) (1 / 2 : ℝ≥0) z *
          Real.log (2 * obMarginalPDF γ z / obPDFOne γ z)) := by
    ext z
    rw [obPDFOne_avg_def]
    ring
  rw [havg, integral_add (ha_int.const_mul _) (hb_int.const_mul _),
    integral_const_mul, integral_const_mul, hint_a, hint_b]
  ring

private theorem expectComplexGaussian_qpskLowIntegrand2_eq_1 (γ : ℝ) :
    expectComplexGaussian (qpskLowIntegrand2 γ) =
      expectComplexGaussian (qpskLowIntegrand1 γ) := by
  rw [expectComplexGaussian_eq_integral_prod, expectComplexGaussian_eq_integral_prod,
    stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero]
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e
      ((volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).prod
        (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))))
      ((volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).prod
        (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)))) := by
    have hm1 : MeasurePreserving (Homeomorph.neg ℝ).toMeasurableEquiv
        (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)))
        (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))) := by
      have hmap : (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).map (fun x : ℝ ↦ -x) =
          volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)) := by
        rw [← gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero, gaussianReal_map_neg, neg_zero]
      refine ⟨(Homeomorph.neg ℝ).measurable, hmap⟩
    exact hm1.prod (MeasurePreserving.id _)
  have hcomp :
      (∫ p : ℝ × ℝ, qpskLowIntegrand2 γ ⟨p.1, p.2⟩
          ∂((volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).prod
            (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))))) =
        ∫ p : ℝ × ℝ, qpskLowIntegrand1 γ ⟨(e p).1, (e p).2⟩
          ∂((volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))).prod
            (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)))) := by
    congr 1 with p
    rw [qpskLowIntegrand2_eq_obRatio, qpskLowIntegrand1_eq_obRatio]
    have hob : obRatioNeg γ p.1 = obRatioPos γ (-p.1) := by
      rw [obRatioNeg_def, obRatioPos_def]
      have h1 : gaussianKernel (-p.1) (-√γ) = gaussianKernel p.1 (√γ) :=
        gaussianKernel_neg_both p.1 (√γ)
      have h2 : gaussianKernel (-p.1) 0 = gaussianKernel p.1 0 := by simp
      have h3 : gaussianKernel (-p.1) (-2 * √γ) = gaussianKernel p.1 (2 * √γ) := by
        have h := gaussianKernel_neg_both p.1 (2 * √γ)
        simpa [neg_mul] using h
      rw [h1, h2, h3]
    change logb 2 (1 + obRatioNeg γ p.1 * obRatioZero γ p.2) =
      logb 2 (1 + obRatioPos γ (-p.1) * obRatioZero γ p.2)
    rw [hob]
  rw [hcomp, hmp.integral_comp' (fun p : ℝ × ℝ ↦ qpskLowIntegrand1 γ ⟨p.1, p.2⟩)]

private theorem prod_div_prod_log {a b ma mb q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hma : 0 < ma) (hmb : 0 < mb) (hq : 0 < q) :
    (a * b) * Real.log (q / (ma * mb)) =
      (a * Real.log (a / ma)) * b + a * (b * Real.log (b / mb)) +
        (a * b) * Real.log (2 * q / (a * b)) - (a * b) * Real.log 2 := by
  have h2q : 0 < 2 * q / (a * b) := div_pos (mul_pos zero_lt_two hq) (mul_pos ha hb)
  have h2q2 : 0 < (2 * q / (a * b)) / 2 := div_pos h2q zero_lt_two
  have hprod :
      q / (ma * mb) = (a / ma) * (b / mb) * ((2 * q / (a * b)) / 2) := by
    field_simp [ha.ne', hb.ne', hma.ne', hmb.ne']
  rw [hprod,
    Real.log_mul (mul_pos (div_pos ha hma) (div_pos hb hmb)).ne' h2q2.ne',
    Real.log_mul (div_pos ha hma).ne' (div_pos hb hmb).ne',
    Real.log_div h2q.ne' two_ne_zero]
  ring

private theorem integrable_and_integral_branch1 (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
        (obPDFOne γ w.1 * obPDFZero w.2) * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) ∧
      (∫ w : ℝ × ℝ, (obPDFOne γ w.1 * obPDFZero w.2) *
          Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
        (1 - expectHalfGaussian (obIntegrandPos γ)) * Real.log 2 +
          (1 - expectHalfGaussian (obIntegrandZero γ)) * Real.log 2 +
          expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 - Real.log 2 := by
  let f1 : ℝ × ℝ → ℝ := fun w ↦
    (obPDFOne γ w.1 * Real.log (obPDFOne γ w.1 / obMarginalPDF γ w.1)) * obPDFZero w.2
  let f2 : ℝ × ℝ → ℝ := fun w ↦
    obPDFOne γ w.1 * (obPDFZero w.2 * Real.log (obPDFZero w.2 / obMarginalPDF γ w.2))
  let f3 : ℝ × ℝ → ℝ := fun w ↦
    (obPDFOne γ w.1 * obPDFZero w.2) *
      Real.log (2 * qpskJointPDF γ w / (obPDFOne γ w.1 * obPDFZero w.2))
  let f4 : ℝ × ℝ → ℝ := fun w ↦ (obPDFOne γ w.1 * obPDFZero w.2) * Real.log 2
  have i1 : Integrable f1 := by
    rw [Measure.volume_eq_prod]
    exact (integrable_obPDFOne_mul_log_div_marginal γ).mul_prod integrable_obPDFZero
  have i2 : Integrable f2 := by
    rw [Measure.volume_eq_prod]
    exact (integrable_obPDFOne γ).mul_prod (integrable_obPDFZero_mul_log_div_marginal γ)
  have i3 : Integrable f3 := integrable_obPDFOne_obPDFZero_mul_log_ratio γ
  have i4 : Integrable f4 := by
    rw [Measure.volume_eq_prod]
    exact ((integrable_obPDFOne γ).mul_prod integrable_obPDFZero).mul_const (Real.log 2)
  have heq : ∀ w : ℝ × ℝ,
      (obPDFOne γ w.1 * obPDFZero w.2) * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w) =
        ((f1 + f2 + f3) - f4) w := fun w ↦
    prod_div_prod_log (obPDFOne_pos γ w.1) (obPDFZero_pos w.2)
      (obMarginalPDF_pos γ w.1) (obMarginalPDF_pos γ w.2) (qpskJointPDF_pos γ w)
  refine ⟨(((i1.add i2).add i3).sub i4).congr (ae_of_all _ fun w ↦ (heq w).symm), ?_⟩
  have hsub : (∫ w : ℝ × ℝ, ((f1 + f2 + f3) - f4) w) =
      (∫ w : ℝ × ℝ, (f1 + f2 + f3) w) - ∫ w : ℝ × ℝ, f4 w :=
    integral_sub ((i1.add i2).add i3) i4
  have hadd1 : (∫ w : ℝ × ℝ, (f1 + f2 + f3) w) =
      (∫ w : ℝ × ℝ, (f1 + f2) w) + ∫ w : ℝ × ℝ, f3 w :=
    integral_add (i1.add i2) i3
  have hadd2 : (∫ w : ℝ × ℝ, (f1 + f2) w) =
      (∫ w : ℝ × ℝ, f1 w) + ∫ w : ℝ × ℝ, f2 w :=
    integral_add i1 i2
  rw [integral_congr_ae (ae_of_all _ heq), hsub, hadd1, hadd2]
  have e1 : (∫ w : ℝ × ℝ, f1 w) = (1 - expectHalfGaussian (obIntegrandPos γ)) * Real.log 2 := by
    change (∫ w : ℝ × ℝ, (obPDFOne γ w.1 * Real.log (obPDFOne γ w.1 / obMarginalPDF γ w.1)) *
      obPDFZero w.2) = _
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x ↦ obPDFOne γ x * Real.log (obPDFOne γ x / obMarginalPDF γ x))
        (g := obPDFZero),
      integral_obPDFOne_mul_log_div_marginal γ, integral_obPDFZero_eq_one, mul_one]
  have e2 : (∫ w : ℝ × ℝ, f2 w) = (1 - expectHalfGaussian (obIntegrandZero γ)) * Real.log 2 := by
    change (∫ w : ℝ × ℝ, obPDFOne γ w.1 *
      (obPDFZero w.2 * Real.log (obPDFZero w.2 / obMarginalPDF γ w.2))) = _
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := obPDFOne γ)
        (g := fun y ↦ obPDFZero y * Real.log (obPDFZero y / obMarginalPDF γ y)),
      integral_obPDFOne_eq_one, integral_obPDFZero_mul_log_div_marginal, one_mul]
  have e3 : (∫ w : ℝ × ℝ, f3 w) = expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 :=
    integral_obPDFOne_obPDFZero_mul_log_ratio γ
  have e4 : (∫ w : ℝ × ℝ, f4 w) = Real.log 2 := by
    change (∫ w : ℝ × ℝ, (obPDFOne γ w.1 * obPDFZero w.2) * Real.log 2) = _
    rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul,
      integral_obPDFOne_eq_one, integral_obPDFZero_eq_one, mul_one, one_mul]
  rw [e1, e2, e3, e4]

private theorem integrable_and_integral_branch2 (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
        (obPDFZero w.1 * obPDFOne γ w.2) * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) ∧
      (∫ w : ℝ × ℝ, (obPDFZero w.1 * obPDFOne γ w.2) *
          Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
        (1 - expectHalfGaussian (obIntegrandPos γ)) * Real.log 2 +
          (1 - expectHalfGaussian (obIntegrandZero γ)) * Real.log 2 +
          expectComplexGaussian (qpskLowIntegrand1 γ) * Real.log 2 - Real.log 2 := by
  obtain ⟨hint1, heq1⟩ := integrable_and_integral_branch1 γ
  have hswap :
      (fun w : ℝ × ℝ ↦
        (obPDFZero w.1 * obPDFOne γ w.2) *
          Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
      fun w : ℝ × ℝ ↦
        (obPDFOne γ w.2 * obPDFZero w.1) *
          Real.log (qpskJointPDF γ (w.2, w.1) / obMarginalProdPDF γ (w.2, w.1)) := by
    ext w
    rw [qpskJointPDF_swap]
    change (obPDFZero w.1 * obPDFOne γ w.2) *
        Real.log (qpskJointPDF γ w / (obMarginalPDF γ w.1 * obMarginalPDF γ w.2)) =
      (obPDFOne γ w.2 * obPDFZero w.1) *
        Real.log (qpskJointPDF γ w / (obMarginalPDF γ w.2 * obMarginalPDF γ w.1))
    rw [mul_comm (obPDFZero w.1) (obPDFOne γ w.2),
      mul_comm (obMarginalPDF γ w.1) (obMarginalPDF γ w.2)]
  rw [hswap]
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  refine ⟨(hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint1, ?_⟩
  have hcomp :
      (∫ w : ℝ × ℝ, (obPDFOne γ w.2 * obPDFZero w.1) *
          Real.log (qpskJointPDF γ (w.2, w.1) / obMarginalProdPDF γ (w.2, w.1))) =
        ∫ w : ℝ × ℝ, (obPDFOne γ (MeasurableEquiv.prodComm w).1 *
            obPDFZero (MeasurableEquiv.prodComm w).2) *
          Real.log (qpskJointPDF γ (MeasurableEquiv.prodComm w) /
            obMarginalProdPDF γ (MeasurableEquiv.prodComm w)) := rfl
  rw [hcomp, hmp.integral_comp' (fun w : ℝ × ℝ ↦
    (obPDFOne γ w.1 * obPDFZero w.2) *
      Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)), heq1]

private theorem integrable_and_integral_qpskJointPDF_mul_llr (γ : ℝ) :
    Integrable (fun w : ℝ × ℝ ↦
        qpskJointPDF γ w * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) ∧
      (∫ w : ℝ × ℝ, qpskJointPDF γ w * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
        Real.log 2 * mutualInfoDiff2D γ := by
  obtain ⟨hb1_int, h1⟩ := integrable_and_integral_branch1 γ
  obtain ⟨hb2_int, h2⟩ := integrable_and_integral_branch2 γ
  have havg :
      (fun w : ℝ × ℝ ↦ qpskJointPDF γ w * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
        fun w : ℝ × ℝ ↦
          (1 / 2 : ℝ) * ((obPDFOne γ w.1 * obPDFZero w.2) *
            Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) +
          (1 / 2 : ℝ) * ((obPDFZero w.1 * obPDFOne γ w.2) *
            Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) := by
    ext w
    change (obPDFOne γ w.1 * obPDFZero w.2 + obPDFZero w.1 * obPDFOne γ w.2) / 2 * _ = _
    ring
  refine ⟨?_, ?_⟩
  · rw [havg]
    exact (hb1_int.const_mul _).add (hb2_int.const_mul _)
  · rw [havg, integral_add (hb1_int.const_mul _) (hb2_int.const_mul _),
      integral_const_mul, integral_const_mul, h1, h2,
      mutualInfoDiff2D_def, obMutualInfo_def, qpskLowMutualInfo_def,
      expectHalfGaussian_obIntegrandNeg_eq_pos,
      expectComplexGaussian_qpskLowIntegrand2_eq_1,
      expectComplexGaussian_qpskLowIntegrand3_eq_1,
      expectComplexGaussian_qpskLowIntegrand4_eq_2,
      expectComplexGaussian_qpskLowIntegrand2_eq_1]
    have hlog2 : logb 2 2 = 1 := by rw [logb, div_self (Real.log_pos one_lt_two).ne']
    rw [hlog2]
    ring

private theorem integrable_and_integral_llr_qpskOutputLaw (γ : ℝ) :
    Integrable (llr (qpskOutputLaw γ) ((obMarginalLaw γ).prod (obMarginalLaw γ)))
        (qpskOutputLaw γ) ∧
      (∫ w : ℝ × ℝ, llr (qpskOutputLaw γ) ((obMarginalLaw γ).prod (obMarginalLaw γ)) w
          ∂qpskOutputLaw γ) = Real.log 2 * mutualInfoDiff2D γ := by
  obtain ⟨hint_pdf, heq_pdf⟩ := integrable_and_integral_qpskJointPDF_mul_llr γ
  have hm : Measurable (fun w : ℝ × ℝ ↦ ENNReal.ofReal (qpskJointPDF γ w)) :=
    (continuous_qpskJointPDF γ).measurable.ennreal_ofReal
  have hae' :
      ∀ᵐ z : ℝ × ℝ ∂(volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (qpskJointPDF γ z))),
        llr (volume.withDensity (fun z : ℝ × ℝ ↦ ENNReal.ofReal (qpskJointPDF γ z)))
          ((obMarginalLaw γ).prod (obMarginalLaw γ)) z =
          Real.log (qpskJointPDF γ z / obMarginalProdPDF γ z) := by
    have h := llr_qpskOutputLaw_ae γ
    rwa [qpskOutputLaw_eq_withDensity] at h
  have hvol :
      (fun w : ℝ × ℝ ↦ llr (volume.withDensity (fun z ↦ ENNReal.ofReal (qpskJointPDF γ z)))
          ((obMarginalLaw γ).prod (obMarginalLaw γ)) w) =ᵐ[volume]
        fun w : ℝ × ℝ ↦ Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w) := by
    rw [ae_withDensity_iff hm] at hae'
    filter_upwards [hae'] with w hw
    exact hw (ENNReal.ofReal_pos.mpr (qpskJointPDF_pos γ w)).ne'
  refine ⟨?_, ?_⟩
  · rw [qpskOutputLaw_eq_withDensity,
      integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_pdf.congr ?_
    filter_upwards [hvol] with w hw
    rw [ENNReal.toReal_ofReal (qpskJointPDF_pos γ w).le, hw, mul_comm]
  · rw [integral_congr_ae (llr_qpskOutputLaw_ae γ), qpskOutputLaw_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfun :
        (fun w : ℝ × ℝ ↦ (ENNReal.ofReal (qpskJointPDF γ w)).toReal •
            Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)) =
          fun w : ℝ × ℝ ↦ qpskJointPDF γ w * Real.log (qpskJointPDF γ w / obMarginalProdPDF γ w)
            := by
      ext w
      rw [smul_eq_mul, ENNReal.toReal_ofReal (qpskJointPDF_pos γ w).le]
    rw [hfun, heq_pdf]

/-- **Exact Mutual-Information Identity for $D_T(\gamma)$**:
For every $\gamma \in \mathbb{R}$ (in particular every SNR $\gamma \ge 0$), the Shannon mutual
information $I(\rho_\gamma)$ of the normalized 2D QPSK output law
$\rho_\gamma = \frac{1}{2}(Q_{1,\gamma} \otimes Q_0) + \frac{1}{2}(Q_0 \otimes Q_{1,\gamma})$
equals $(\ln 2)\, D_T(\gamma)$ in nats. -/
theorem mutualInfo_qpskOutputLaw {γ : ℝ} :
    InformationTheory.mutualInfo (qpskOutputLaw γ) =
      ENNReal.ofReal (Real.log 2 * mutualInfoDiff2D γ) := by
  rw [InformationTheory.mutualInfo_def, qpskOutputLaw_fst, qpskOutputLaw_snd]
  obtain ⟨hint_llr, hint_eq⟩ := integrable_and_integral_llr_qpskOutputLaw γ
  rw [InformationTheory.klDiv_of_ac_of_integrable (qpskOutputLaw_ac_prod γ) hint_llr]
  have huniv1 : ((obMarginalLaw γ).prod (obMarginalLaw γ)).real Set.univ = 1 := by
    simp [Measure.real]
  have huniv2 : (qpskOutputLaw γ).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv1, huniv2, hint_eq]
  ring_nf

/-- Finiteness of the mutual information $I(\rho_\gamma) \ne \top$ of the normalized 2D QPSK
output law for every $\gamma \in \mathbb{R}$. -/
theorem mutualInfo_qpskOutputLaw_ne_top {γ : ℝ} :
    InformationTheory.mutualInfo (qpskOutputLaw γ) ≠ ⊤ := by
  rw [mutualInfo_qpskOutputLaw]
  exact ENNReal.ofReal_ne_top

/-- Exact base-2 bit conversion $D_T(\gamma) = I(\rho_\gamma).\mathrm{toReal} / \ln 2$ for every
$\gamma \in \mathbb{R}$. -/
theorem mutualInfoDiff2D_eq_toReal_mutualInfo_div_log_two {γ : ℝ} :
    mutualInfoDiff2D γ =
      (InformationTheory.mutualInfo (qpskOutputLaw γ)).toReal / Real.log 2 := by
  obtain ⟨hint_llr, hint_eq⟩ := integrable_and_integral_llr_qpskOutputLaw γ
  have hnonneg :=
    InformationTheory.integral_llr_add_sub_measure_univ_nonneg (qpskOutputLaw_ac_prod γ) hint_llr
  have huniv1 : ((obMarginalLaw γ).prod (obMarginalLaw γ)).real Set.univ = 1 := by
    simp [Measure.real]
  have huniv2 : (qpskOutputLaw γ).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv1, huniv2, hint_eq] at hnonneg
  have hnn : 0 ≤ Real.log 2 * mutualInfoDiff2D γ := by linarith
  rw [mutualInfo_qpskOutputLaw, ENNReal.toReal_ofReal hnn,
    mul_div_cancel_left₀ _ (Real.log_pos one_lt_two).ne']

end Papers.arxiv_2105_11273
