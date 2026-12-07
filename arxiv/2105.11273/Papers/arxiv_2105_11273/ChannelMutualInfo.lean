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
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Papers.arxiv_2105_11273.AsymptoticGain

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Canonical Channel Mutual Information Bridge and Positivity Theorems

This module connects the one-dimensional and two-dimensional AWGN channel models of Bingli Jiao,
Mingxi Yin, and Yuli Yang, *"Application of Opportunistic Bit to Multilevel Codes"*
(`arXiv:2105.11273v2`), to the canonical measure-theoretic Markov channel mutual information
`InformationTheory.channelMutualInfo`, the multi-letter AWGN kernel `InformationTheory.awgnKernel`,
and the random-variable mutual/conditional mutual information chain rule (`mutualInfoRV` and
`condMutualInfoRV`):

* Uniform discrete input probability measures `uniformFin2`, `uniformFin2Prod`, and
  `uniformFin2Quad` on $\{0, 1\}$, $\{0, 1\}^2$, and $\{0, 1\}^2 \times \{0, 1\}^2$.
* Canonical Markov channel kernels `obChannel1D`, `bpskChannel1D`, `obmlcChannel1D`, and
  `obmlcChannel2D`, together with exact pushforward identifications with
  `InformationTheory.awgnKernel`.
* Exact `InformationTheory.channelMutualInfo` bridge theorems (in nats and bits, scaling by
  $\ln 2$) equating the canonical channel mutual informations to `obMutualInfo`, `bpskMutualInfo`,
  `totalMutualInfo1D`, and `totalMutualInfo2D`.
* Canonical random-variable mutual information chain rule for the repaired Equations `(1-9)` and
  `(1-12)` (`OB-MLC-new-09.tex:141, 165`) on
  $P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$, equating $I_P((v^o, v^c); Z)$,
  $I_P(x^i(v^o, v^c); Z)$, $I_P(v^o; Z)$, and $I_P(v^c; Z \mid v^o)$ (where `condMutualInfoRV`
  already includes the $1/2$ averaging factor over $v^o \in \{0, 1\}$, unlike the extra literal
  $1/2$ factor), plus the counterexample `literal_eq_1_9_and_1_12_false`.
* Nonnegativity ($\gamma \ge 0$) and strict positivity ($\gamma > 0$) of all four mutual
  informations, together with a concrete intended-domain non-vacuity witness at $(A, \sigma) =
  (1, 1)$.

## Main declarations

* `Papers.arxiv_2105_11273.uniformFin2`, `Papers.arxiv_2105_11273.uniformFin2Prod`,
  `Papers.arxiv_2105_11273.uniformFin2Quad`: Uniform discrete input probability measures.
* `Papers.arxiv_2105_11273.obChannel1D`, `Papers.arxiv_2105_11273.bpskChannel1D`,
  `Papers.arxiv_2105_11273.obmlcChannel1D`, `Papers.arxiv_2105_11273.obmlcChannel2D`:
  Canonical Markov channel kernels.
* `Papers.arxiv_2105_11273.bpskChannel1D_eq_map_awgnKernel`,
  `Papers.arxiv_2105_11273.obmlcChannel1D_eq_map_awgnKernel`,
  `Papers.arxiv_2105_11273.obmlcChannel2D_eq_map_awgnKernel`: Exact pushforward connections to
  `InformationTheory.awgnKernel`.
* `Papers.arxiv_2105_11273.channelMutualInfo_obChannel1D`,
  `Papers.arxiv_2105_11273.toReal_channelMutualInfo_obChannel1D`,
  `Papers.arxiv_2105_11273.channelMutualInfo_bpskChannel1D`,
  `Papers.arxiv_2105_11273.toReal_channelMutualInfo_bpskChannel1D`,
  `Papers.arxiv_2105_11273.channelMutualInfo_obmlcChannel1D`,
  `Papers.arxiv_2105_11273.toReal_channelMutualInfo_obmlcChannel1D`,
  `Papers.arxiv_2105_11273.channelMutualInfo_obmlcChannel2D`,
  `Papers.arxiv_2105_11273.toReal_channelMutualInfo_obmlcChannel2D`: Exact bridges between
  `InformationTheory.channelMutualInfo` and the Gaussian expectation mutual informations.
* `Papers.arxiv_2105_11273.mutualInfoRV_obmlc_chain_rule`,
  `Papers.arxiv_2105_11273.mutualInfoRV_ob_eq`,
  `Papers.arxiv_2105_11273.mutualInfoRV_obmlc_eq`,
  `Papers.arxiv_2105_11273.mutualInfoRV_txSignal1D_eq`,
  `Papers.arxiv_2105_11273.condMutualInfoRV_cb_eq`,
  `Papers.arxiv_2105_11273.literal_eq_1_9_and_1_12_false`: Canonical random-variable chain rule
  and evaluations for the repaired Equations `(1-9)` and `(1-12)` (`OB-MLC-new-09.tex:141, 165`),
  where `condMutualInfoRV` already averages over $v^o \in \{0, 1\}$, together with the
  counterexample refuting the extra literal $1/2$ factor.
* `Papers.arxiv_2105_11273.obMutualInfo_nonneg`, `Papers.arxiv_2105_11273.obMutualInfo_pos`,
  `Papers.arxiv_2105_11273.bpskMutualInfo_nonneg`,
  `Papers.arxiv_2105_11273.bpskMutualInfo_pos`,
  `Papers.arxiv_2105_11273.totalMutualInfo1D_nonneg`,
  `Papers.arxiv_2105_11273.totalMutualInfo1D_pos`,
  `Papers.arxiv_2105_11273.totalMutualInfo2D_nonneg`,
  `Papers.arxiv_2105_11273.totalMutualInfo2D_pos`,
  `Papers.arxiv_2105_11273.obmlc_channel_nonvacuity_witness`: Nonnegativity, strict positivity,
  and intended-domain non-vacuity witness.
-/

public section

namespace Papers.arxiv_2105_11273

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Uniform Discrete Input Probability Measures -/

/-- Uniform probability measure on $\{0, 1\}$ (`Fin 2`) assigning mass $1/2$ to each bit. -/
noncomputable def uniformFin2 : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

theorem uniformFin2_def :
    uniformFin2 = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  rfl

instance instIsProbabilityMeasureUniformFin2 : IsProbabilityMeasure uniformFin2 := by
  refine ⟨?_⟩
  rw [uniformFin2_def]
  simp [one_div, ENNReal.inv_two_add_inv_two]

/-- Uniform probability measure on $\{0, 1\}^2$ (`Fin 2 × Fin 2`) for independent equiprobable
opportunistic and conventional bits $(v^o, v^c)$. -/
noncomputable def uniformFin2Prod : Measure (Fin 2 × Fin 2) :=
  uniformFin2.prod uniformFin2

theorem uniformFin2Prod_def :
    uniformFin2Prod = uniformFin2.prod uniformFin2 := by
  rfl

instance instIsProbabilityMeasureUniformFin2Prod : IsProbabilityMeasure uniformFin2Prod := by
  rw [uniformFin2Prod_def]
  infer_instance

/-- Uniform probability measure on $\{0, 1\}^2 \times \{0, 1\}^2$ for independent equiprobable
in-phase and quadrature bit pairs $((v^o, v^c), (q^o, p^c))$. -/
noncomputable def uniformFin2Quad : Measure ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  uniformFin2Prod.prod uniformFin2Prod

theorem uniformFin2Quad_def :
    uniformFin2Quad = uniformFin2Prod.prod uniformFin2Prod := by
  rfl

instance instIsProbabilityMeasureUniformFin2Quad : IsProbabilityMeasure uniformFin2Quad := by
  rw [uniformFin2Quad_def]
  infer_instance

private theorem half_mul_half_ennreal :
    (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) := by
  have h : ((2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹) = ((4 : ℝ≥0∞)⁻¹) := by
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  simpa only [one_div] using h

private theorem lintegral_uniformFin2 (f : Fin 2 → ℝ≥0∞) :
    ∫⁻ x, f x ∂uniformFin2 = (1 / 2 : ℝ≥0∞) * f 0 + (1 / 2 : ℝ≥0∞) * f 1 := by
  rw [uniformFin2_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable f), lintegral_dirac' _ (measurable_of_countable f)]
  rfl

private theorem lintegral_uniformFin2Prod (f : Fin 2 × Fin 2 → ℝ≥0∞) :
    ∫⁻ p, f p ∂uniformFin2Prod =
      (1 / 4 : ℝ≥0∞) * (f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)) := by
  rw [uniformFin2Prod_def, lintegral_prod _ (measurable_of_countable f).aemeasurable]
  simp_rw [lintegral_uniformFin2]
  calc
    (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * f (0, 0) + (1 / 2 : ℝ≥0∞) * f (0, 1)) +
        (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * f (1, 0) + (1 / 2 : ℝ≥0∞) * f (1, 1)) =
      ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * f (0, 0) +
        ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * f (0, 1) +
        ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * f (1, 0) +
        ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) * f (1, 1) := by ring
    _ = (1 / 4 : ℝ≥0∞) * (f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1)) := by
      rw [half_mul_half_ennreal]
      ring

private theorem comp_apply_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (μ : Measure α) {s : Set β} (hs : MeasurableSet s) :
    (κ ∘ₘ μ) s = ∫⁻ a, κ a s ∂μ :=
  Measure.bind_apply hs κ.aemeasurable

private theorem comp_uniformFin2 {β : Type*} [MeasurableSpace β] (κ : Kernel (Fin 2) β) :
    κ ∘ₘ uniformFin2 = (1 / 2 : ℝ≥0∞) • κ 0 + (1 / 2 : ℝ≥0∞) • κ 1 := by
  ext s hs
  rw [comp_apply_eq κ uniformFin2 hs, lintegral_uniformFin2]
  simp

private theorem comp_uniformFin2Prod {β : Type*} [MeasurableSpace β]
    (κ : Kernel (Fin 2 × Fin 2) β) :
    κ ∘ₘ uniformFin2Prod =
      (1 / 4 : ℝ≥0∞) • (κ (0, 0) + κ (0, 1) + κ (1, 0) + κ (1, 1)) := by
  ext s hs
  rw [comp_apply_eq κ uniformFin2Prod hs, lintegral_uniformFin2Prod]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

private theorem ae_uniformFin2_iff (p : Fin 2 → Prop) :
    (∀ᵐ x ∂uniformFin2, p x) ↔ p 0 ∧ p 1 := by
  rw [ae_iff, uniformFin2_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), add_eq_zero, mul_eq_zero]
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · by_contra hp0
      have := h0.resolve_left hhalf
      simp [hp0] at this
    · by_contra hp1
      have := h1.resolve_left hhalf
      simp [hp1] at this
  · rintro ⟨h0, h1⟩
    exact ⟨Or.inr (by simp [h0]), Or.inr (by simp [h1])⟩

/-! ### Canonical Markov Channel Kernels -/

/-- Canonical Markov kernel for the low-level 1D opportunistic-bit (OB) channel: transmits
$\mathcal{N}(0, \sigma^2)$ when $v^o = 0$, and the symmetric BPSK Gaussian mixture
$\frac{1}{2}\mathcal{N}(A, \sigma^2) + \frac{1}{2}\mathcal{N}(-A, \sigma^2)$ when $v^o = 1$. -/
noncomputable def obChannel1D (A σ : ℝ) : Kernel (Fin 2) ℝ :=
  Kernel.ofFunOfCountable fun vo ↦
    if vo = 0 then gaussianReal 0 (noiseVarNNReal σ)
    else (1 / 2 : ℝ≥0∞) • gaussianReal A (noiseVarNNReal σ) +
      (1 / 2 : ℝ≥0∞) • gaussianReal (-A) (noiseVarNNReal σ)

theorem obChannel1D_def (A σ : ℝ) :
    obChannel1D A σ = Kernel.ofFunOfCountable fun vo ↦
      if vo = 0 then gaussianReal 0 (noiseVarNNReal σ)
      else (1 / 2 : ℝ≥0∞) • gaussianReal A (noiseVarNNReal σ) +
        (1 / 2 : ℝ≥0∞) • gaussianReal (-A) (noiseVarNNReal σ) := by
  rfl

@[simp]
theorem obChannel1D_zero (A σ : ℝ) :
    obChannel1D A σ 0 = gaussianReal 0 (noiseVarNNReal σ) := by
  rfl

@[simp]
theorem obChannel1D_one (A σ : ℝ) :
    obChannel1D A σ 1 =
      (1 / 2 : ℝ≥0∞) • gaussianReal A (noiseVarNNReal σ) +
        (1 / 2 : ℝ≥0∞) • gaussianReal (-A) (noiseVarNNReal σ) := by
  rfl

instance instIsMarkovKernelObChannel1D (A σ : ℝ) : IsMarkovKernel (obChannel1D A σ) := by
  refine ⟨fun vo ↦ ⟨?_⟩⟩
  fin_cases vo
  · change (obChannel1D A σ 0) univ = 1
    rw [obChannel1D_zero, measure_univ]
  · change (obChannel1D A σ 1) univ = 1
    rw [obChannel1D_one]
    simp [one_div, ENNReal.inv_two_add_inv_two]

/-- Canonical Markov kernel for the conventional 1D BPSK AWGN channel mapping $v^c \in \{0, 1\}$
to $\mathcal{N}(A(1 - 2 v^c), \sigma^2)$. -/
noncomputable def bpskChannel1D (A σ : ℝ) : Kernel (Fin 2) ℝ :=
  Kernel.ofFunOfCountable fun vc ↦ gaussianReal (bpskSymbol A vc) (noiseVarNNReal σ)

theorem bpskChannel1D_def (A σ : ℝ) :
    bpskChannel1D A σ =
      Kernel.ofFunOfCountable fun vc ↦ gaussianReal (bpskSymbol A vc) (noiseVarNNReal σ) := by
  rfl

@[simp]
theorem bpskChannel1D_apply (A σ : ℝ) (vc : Fin 2) :
    bpskChannel1D A σ vc = gaussianReal (bpskSymbol A vc) (noiseVarNNReal σ) := by
  rfl

instance instIsMarkovKernelBpskChannel1D (A σ : ℝ) : IsMarkovKernel (bpskChannel1D A σ) :=
  ⟨fun vc ↦ by rw [bpskChannel1D_apply]; infer_instance⟩

/-- Canonical Markov kernel for the full 1D OB-MLC AWGN channel mapping $(v^o, v^c) \in \{0, 1\}^2$
to $\mathcal{N}(x^i(v^o, v^c), \sigma^2)$. -/
noncomputable def obmlcChannel1D (A σ : ℝ) : Kernel (Fin 2 × Fin 2) ℝ :=
  Kernel.ofFunOfCountable fun p ↦ gaussianReal (txSignal1D A p.1 p.2) (noiseVarNNReal σ)

theorem obmlcChannel1D_def (A σ : ℝ) :
    obmlcChannel1D A σ =
      Kernel.ofFunOfCountable fun p ↦ gaussianReal (txSignal1D A p.1 p.2) (noiseVarNNReal σ) := by
  rfl

@[simp]
theorem obmlcChannel1D_apply (A σ : ℝ) (p : Fin 2 × Fin 2) :
    obmlcChannel1D A σ p = gaussianReal (txSignal1D A p.1 p.2) (noiseVarNNReal σ) := by
  rfl

instance instIsMarkovKernelObmlcChannel1D (A σ : ℝ) : IsMarkovKernel (obmlcChannel1D A σ) :=
  ⟨fun p ↦ by rw [obmlcChannel1D_apply]; infer_instance⟩

/-- Canonical Markov kernel for the orthogonal 2D complex AWGN OB-MLC channel mapping
$((v^o, v^c), (q^o, p^c))$ to the product Gaussian measure
$\mathcal{N}(x^i(v^o, v^c), \sigma_i^2) \otimes \mathcal{N}(x^q(q^o, p^c), \sigma_q^2)$. -/
noncomputable def obmlcChannel2D (A σi σq : ℝ) :
    Kernel ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (ℝ × ℝ) :=
  Kernel.ofFunOfCountable fun p ↦
    (gaussianReal (txSignal1D A p.1.1 p.1.2) (noiseVarNNReal σi)).prod
      (gaussianReal (quadTxSignal A p.2.1 p.2.2) (noiseVarNNReal σq))

theorem obmlcChannel2D_def (A σi σq : ℝ) :
    obmlcChannel2D A σi σq = Kernel.ofFunOfCountable fun p ↦
      (gaussianReal (txSignal1D A p.1.1 p.1.2) (noiseVarNNReal σi)).prod
        (gaussianReal (quadTxSignal A p.2.1 p.2.2) (noiseVarNNReal σq)) := by
  rfl

@[simp]
theorem obmlcChannel2D_apply (A σi σq : ℝ) (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    obmlcChannel2D A σi σq p =
      (gaussianReal (txSignal1D A p.1.1 p.1.2) (noiseVarNNReal σi)).prod
        (gaussianReal (quadTxSignal A p.2.1 p.2.2) (noiseVarNNReal σq)) := by
  rfl

instance instIsMarkovKernelObmlcChannel2D (A σi σq : ℝ) :
    IsMarkovKernel (obmlcChannel2D A σi σq) :=
  ⟨fun p ↦ by rw [obmlcChannel2D_apply]; infer_instance⟩

/-! ### Private Density-KL Bridge and Gaussian Ratio Envelopes -/

private theorem klDiv_withDensity_ofReal {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ z, 0 < f z) (hg_pos : ∀ z, 0 < g z)
    (hμ : μ = volume.withDensity (fun z ↦ ENNReal.ofReal (f z)))
    (hν : ν = volume.withDensity (fun z ↦ ENNReal.ofReal (g z)))
    (hint : Integrable (fun z ↦ Real.log (f z / g z)) μ) :
    klDiv μ ν = ENNReal.ofReal (Real.log 2 * ∫ z, f z * logb 2 (f z / g z)) ∧
      0 ≤ ∫ z, f z * logb 2 (f z / g z) := by
  have hmeas_g : Measurable (fun z ↦ ENNReal.ofReal (g z)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hmeas_fg : Measurable (fun z ↦ ENNReal.ofReal (f z / g z)) :=
    ENNReal.measurable_ofReal.comp (hf_meas.div hg_meas)
  have hmeas_f : Measurable (fun z ↦ ENNReal.ofReal (f z)) :=
    ENNReal.measurable_ofReal.comp hf_meas
  have hμ_eq : μ = ν.withDensity (fun z ↦ ENNReal.ofReal (f z / g z)) := by
    rw [hν, ← withDensity_mul volume hmeas_g hmeas_fg, hμ]
    congr 1
    ext z
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hg_pos z).le, mul_div_cancel₀ _ (hg_pos z).ne']
  have hac : μ ≪ ν := by
    rw [hμ_eq]
    exact withDensity_absolutelyContinuous ν _
  have hrn : μ.rnDeriv ν =ᵐ[μ] fun z ↦ ENNReal.ofReal (f z / g z) := by
    refine hac.ae_eq ?_
    rw [hμ_eq]
    exact Measure.rnDeriv_withDensity ν hmeas_fg
  have hllr : llr μ ν =ᵐ[μ] fun z ↦ Real.log (f z / g z) := by
    filter_upwards [hrn] with z hz
    simp only [llr_def, hz, ENNReal.toReal_ofReal (div_pos (hf_pos z) (hg_pos z)).le]
  have hint_llr : Integrable (llr μ ν) μ := hint.congr hllr.symm
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  have hint_eq : ∫ z, llr μ ν z ∂μ = Real.log 2 * ∫ z, f z * logb 2 (f z / g z) := by
    rw [integral_congr_ae hllr, hμ,
      integral_withDensity_eq_integral_toReal_smul hmeas_f
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    congr 1 with z
    rw [ENNReal.toReal_ofReal (hf_pos z).le, smul_eq_mul, logb]
    have hne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp
  have hnonneg_nat : 0 ≤ ∫ z, llr μ ν z ∂μ := by
    have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint_llr
    simpa [Measure.real, measure_univ] using h
  have hnonneg : 0 ≤ ∫ z, f z * logb 2 (f z / g z) := by
    rw [hint_eq] at hnonneg_nat
    exact nonneg_of_mul_nonneg_right hnonneg_nat hlog2
  have hkl : klDiv μ ν = ENNReal.ofReal (Real.log 2 * ∫ z, f z * logb 2 (f z / g z)) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr, hint_eq]
    simp [Measure.real, measure_univ]
  exact ⟨hkl, hnonneg⟩

private theorem gaussianPDFReal_ratio_bounds {A σ μ : ℝ} (hσ : 0 < σ) (hμ : |μ| ≤ A) (z : ℝ) :
    exp (-((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2))) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z ≤
      gaussianPDFReal μ (noiseVarNNReal σ) z ∧
    gaussianPDFReal μ (noiseVarNNReal σ) z ≤
      exp ((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2)) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z := by
  have hA : 0 ≤ A := (abs_nonneg μ).trans hμ
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hfac :
      gaussianPDFReal μ (noiseVarNNReal σ) z =
        exp ((2 * μ * z - μ ^ 2) / (2 * σ ^ 2)) * gaussianPDFReal 0 (noiseVarNNReal σ) z := by
    simp only [gaussianPDFReal_def, coe_noiseVarNNReal, sub_zero]
    calc
      (√(2 * π * σ ^ 2))⁻¹ * exp (-(z - μ) ^ 2 / (2 * σ ^ 2)) =
        (√(2 * π * σ ^ 2))⁻¹ *
          (exp ((2 * μ * z - μ ^ 2) / (2 * σ ^ 2)) * exp (-z ^ 2 / (2 * σ ^ 2))) := by
        congr 1
        rw [← exp_add]
        congr 1
        have hne : 2 * σ ^ 2 ≠ 0 := hσ2.ne'
        field_simp
        ring
      _ = exp ((2 * μ * z - μ ^ 2) / (2 * σ ^ 2)) *
          ((√(2 * π * σ ^ 2))⁻¹ * exp (-z ^ 2 / (2 * σ ^ 2))) := by ring
  have habs_mz : |2 * μ * z| ≤ 2 * A * |z| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ zero_le_two) (abs_nonneg z)
  have hsq : μ ^ 2 ≤ A ^ 2 := by
    have h1 : |μ| ≤ |A| := by simpa [abs_of_nonneg hA] using hμ
    exact sq_le_sq.mpr h1
  have hlo : -(A ^ 2 + 2 * A * |z|) ≤ 2 * μ * z - μ ^ 2 := by
    have := neg_abs_le (2 * μ * z)
    linarith
  have hhi : 2 * μ * z - μ ^ 2 ≤ A ^ 2 + 2 * A * |z| := by
    have := le_abs_self (2 * μ * z)
    have : 0 ≤ μ ^ 2 := sq_nonneg μ
    linarith
  have hp0 : 0 ≤ gaussianPDFReal 0 (noiseVarNNReal σ) z := gaussianPDFReal_nonneg _ _ _
  rw [hfac]
  refine ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hp0,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hp0⟩
  · rw [← neg_div]
    exact div_le_div_of_nonneg_right hlo hσ2.le
  · exact div_le_div_of_nonneg_right hhi hσ2.le

private theorem abs_log_div_le_of_env {B p₀ f g : ℝ} (hp₀ : 0 < p₀)
    (hf1 : exp (-B) * p₀ ≤ f) (hf2 : f ≤ exp B * p₀)
    (hg1 : exp (-B) * p₀ ≤ g) (hg2 : g ≤ exp B * p₀) :
    |Real.log (f / g)| ≤ 2 * B := by
  have hfpos : 0 < f := lt_of_lt_of_le (mul_pos (exp_pos _) hp₀) hf1
  have hgpos : 0 < g := lt_of_lt_of_le (mul_pos (exp_pos _) hp₀) hg1
  have hhi : f / g ≤ exp (2 * B) := by
    calc
      f / g ≤ (exp B * p₀) / (exp (-B) * p₀) :=
        div_le_div₀ (by positivity) hf2 (mul_pos (exp_pos _) hp₀) hg1
      _ = exp B / exp (-B) := mul_div_mul_right _ _ hp₀.ne'
      _ = exp (2 * B) := by rw [← exp_sub]; congr 1; ring
  have hlo : exp (-(2 * B)) ≤ f / g := by
    calc
      exp (-(2 * B)) = exp (-B) / exp B := by rw [← exp_sub]; congr 1; ring
      _ = (exp (-B) * p₀) / (exp B * p₀) := (mul_div_mul_right _ _ hp₀.ne').symm
      _ ≤ f / g := div_le_div₀ (by positivity) hf1 hgpos hg2
  rw [abs_le]
  constructor
  · have := Real.log_le_log (exp_pos _) hlo
    rwa [Real.log_exp] at this
  · have := Real.log_le_log (div_pos hfpos hgpos) hhi
    rwa [Real.log_exp] at this

private theorem integrable_linear_abs_gaussianReal (μ σ c₀ c₁ : ℝ) :
    Integrable (fun z : ℝ ↦ c₀ + c₁ * |z|) (gaussianReal μ (noiseVarNNReal σ)) := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal μ (noiseVarNNReal σ)) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  exact (integrable_const c₀).add (hid.norm.const_mul c₁)

private theorem continuous_gaussianPDFReal (μ σ : ℝ) :
    Continuous (gaussianPDFReal μ (noiseVarNNReal σ)) := by
  simp_rw [gaussianPDFReal_def]
  fun_prop

private theorem continuous_obCondPDF1D (A σ : ℝ) (vo : Fin 2) :
    Continuous (obCondPDF1D A σ vo) := by
  fin_cases vo
  · convert continuous_gaussianPDFReal 0 σ using 1
    ext z
    exact obCondPDF1D_zero A σ z
  · convert ((continuous_gaussianPDFReal A σ).add
      (continuous_gaussianPDFReal (-A) σ)).div_const 2 using 1
    ext z
    exact obCondPDF1D_one A σ z

private theorem continuous_marginalPDF1D (A σ : ℝ) : Continuous (marginalPDF1D A σ) := by
  convert ((continuous_obCondPDF1D A σ 0).add (continuous_obCondPDF1D A σ 1)).div_const 2 using 1
  ext z
  exact marginalPDF1D_eq_avg A σ z

private theorem eq_of_withDensity_ofReal_eq_of_continuous {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (h : volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (g z))) :
    f = g := by
  have hae : (fun z ↦ ENNReal.ofReal (f z)) =ᵐ[volume] fun z ↦ ENNReal.ofReal (g z) :=
    (withDensity_eq_iff_of_sigmaFinite (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp hg.measurable).aemeasurable).mp h
  have hae' : f =ᵐ[volume] g := by
    filter_upwards [hae] with z hz
    have hto := congrArg ENNReal.toReal hz
    simpa only [ENNReal.toReal_ofReal (hf0 z), ENNReal.toReal_ofReal (hg0 z)] using hto
  exact (hf.ae_eq_iff_eq volume hg).mp hae'

private theorem withDensity_half_add_half {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) :
    (1 / 2 : ℝ≥0∞) • volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) +
        (1 / 2 : ℝ≥0∞) • volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal ((f z + g z) / 2)) := by
  have hmf : Measurable (fun z ↦ ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf_meas
  have hmg : Measurable (fun z ↦ ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg_meas
  have hsmul1 :
      (1 / 2 : ℝ≥0∞) • volume.withDensity (fun z ↦ ENNReal.ofReal (f z)) =
        volume.withDensity (fun z ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (f z)) :=
    (withDensity_smul (1 / 2 : ℝ≥0∞) hmf).symm
  have hsmul2 :
      (1 / 2 : ℝ≥0∞) • volume.withDensity (fun z ↦ ENNReal.ofReal (g z)) =
        volume.withDensity (fun z ↦ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (g z)) :=
    (withDensity_smul (1 / 2 : ℝ≥0∞) hmg).symm
  rw [hsmul1, hsmul2, ← withDensity_add_left (hmf.const_mul _)]
  congr 1
  ext z
  simp only [Pi.add_apply]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hf0 z))
      (mul_nonneg (by positivity) (hg0 z))]
  congr 1
  ring

private theorem obChannel1D_eq_withDensity (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vo : Fin 2) :
    obChannel1D A σ vo = volume.withDensity (fun z ↦ ENNReal.ofReal (obCondPDF1D A σ vo z)) := by
  have hv := noiseVarNNReal_ne_zero hσ.ne'
  fin_cases vo
  · change obChannel1D A σ 0 = _
    rw [obChannel1D_zero, gaussianReal_of_var_ne_zero 0 hv]
    congr 1
    ext z
    change gaussianPDF 0 (noiseVarNNReal σ) z = ENNReal.ofReal (obCondPDF1D A σ 0 z)
    rw [gaussianPDF_def, obCondPDF1D_zero]
  · change obChannel1D A σ 1 = _
    rw [obChannel1D_one, gaussianReal_of_var_ne_zero A hv, gaussianReal_of_var_ne_zero (-A) hv]
    simp_rw [gaussianPDF_def]
    rw [withDensity_half_add_half (continuous_gaussianPDFReal A σ).measurable
      (continuous_gaussianPDFReal (-A) σ).measurable (fun z ↦ gaussianPDFReal_nonneg _ _ z)
      (fun z ↦ gaussianPDFReal_nonneg _ _ z)]
    congr 1
    ext z
    change ENNReal.ofReal ((gaussianPDFReal A (noiseVarNNReal σ) z +
      gaussianPDFReal (-A) (noiseVarNNReal σ) z) / 2) = ENNReal.ofReal (obCondPDF1D A σ 1 z)
    rw [obCondPDF1D_one]

private theorem comp_obChannel1D_eq_withDensity (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    obChannel1D A σ ∘ₘ uniformFin2 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (marginalPDF1D A σ z)) := by
  rw [comp_uniformFin2, obChannel1D_eq_withDensity A hσ 0, obChannel1D_eq_withDensity A hσ 1,
    withDensity_half_add_half (continuous_obCondPDF1D A σ 0).measurable
      (continuous_obCondPDF1D A σ 1).measurable (fun z ↦ (obCondPDF1D_pos A hσ.ne' 0 z).le)
      (fun z ↦ (obCondPDF1D_pos A hσ.ne' 1 z).le)]
  congr 1
  ext z
  rw [marginalPDF1D_eq_avg]

private theorem obCondPDF1D_env {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (vo : Fin 2) (z : ℝ) :
    exp (-((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2))) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z ≤
      obCondPDF1D A σ vo z ∧
    obCondPDF1D A σ vo z ≤
      exp ((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2)) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z := by
  fin_cases vo
  · change exp (-((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2))) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z ≤ obCondPDF1D A σ 0 z ∧
      obCondPDF1D A σ 0 z ≤ exp ((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2)) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z
    rw [obCondPDF1D_zero]
    exact gaussianPDFReal_ratio_bounds hσ (by simpa using hA) z
  · change exp (-((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2))) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z ≤ obCondPDF1D A σ 1 z ∧
      obCondPDF1D A σ 1 z ≤ exp ((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2)) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z
    rw [obCondPDF1D_one]
    have h1 := gaussianPDFReal_ratio_bounds hσ (by rw [abs_of_nonneg hA]) z
    have h2 := gaussianPDFReal_ratio_bounds hσ (by rw [abs_neg, abs_of_nonneg hA]) z
    exact ⟨by linarith, by linarith⟩

private theorem marginalPDF1D_env {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (z : ℝ) :
    exp (-((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2))) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z ≤
      marginalPDF1D A σ z ∧
    marginalPDF1D A σ z ≤
      exp ((A ^ 2 + 2 * A * |z|) / (2 * σ ^ 2)) *
        gaussianPDFReal 0 (noiseVarNNReal σ) z := by
  rw [marginalPDF1D_eq_avg]
  have h0 := obCondPDF1D_env hA hσ 0 z
  have h1 := obCondPDF1D_env hA hσ 1 z
  exact ⟨by linarith, by linarith⟩

private theorem ofReal_half_mul_add_half_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal a + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal b =
      ENNReal.ofReal ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### Exact `channelMutualInfo` Bridges for 1D OB, 1D BPSK, 1D OB-MLC, and 2D OB-MLC -/

private theorem obChannel1D_klDiv_term {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (vo : Fin 2) :
    klDiv (obChannel1D A σ vo) (obChannel1D A σ ∘ₘ uniformFin2) =
        ENNReal.ofReal (Real.log 2 *
          ∫ z, obCondPDF1D A σ vo z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) ∧
      0 ≤ ∫ z, obCondPDF1D A σ vo z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z) := by
  refine klDiv_withDensity_ofReal (continuous_obCondPDF1D A σ vo).measurable
    (continuous_marginalPDF1D A σ).measurable (obCondPDF1D_pos A hσ.ne' vo)
    (marginalPDF1D_pos A hσ.ne') (obChannel1D_eq_withDensity A hσ vo)
    (comp_obChannel1D_eq_withDensity A hσ) ?_
  have hdom : Integrable (fun z : ℝ ↦ A ^ 2 / σ ^ 2 + (2 * A / σ ^ 2) * |z|)
      (obChannel1D A σ vo) := by
    fin_cases vo
    · exact integrable_linear_abs_gaussianReal 0 σ _ _
    · change Integrable _ ((1 / 2 : ℝ≥0∞) • gaussianReal A (noiseVarNNReal σ) +
        (1 / 2 : ℝ≥0∞) • gaussianReal (-A) (noiseVarNNReal σ))
      exact ((integrable_linear_abs_gaussianReal A σ _ _).smul_measure (by simp)).add_measure
        ((integrable_linear_abs_gaussianReal (-A) σ _ _).smul_measure (by simp))
  have hcont : Continuous (fun z ↦ Real.log (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) :=
    ((continuous_obCondPDF1D A σ vo).div (continuous_marginalPDF1D A σ)
      (fun z ↦ (marginalPDF1D_pos A hσ.ne' z).ne')).log
      (fun z ↦ (div_pos (obCondPDF1D_pos A hσ.ne' vo z) (marginalPDF1D_pos A hσ.ne' z)).ne')
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hbound := abs_log_div_le_of_env
    (gaussianPDFReal_pos 0 (noiseVarNNReal σ) z (noiseVarNNReal_ne_zero hσ.ne'))
    (obCondPDF1D_env hA hσ vo z).1 (obCondPDF1D_env hA hσ vo z).2
    (marginalPDF1D_env hA hσ z).1 (marginalPDF1D_env hA hσ z).2
  rw [Real.norm_eq_abs]
  refine hbound.trans_eq ?_
  ring

private theorem obCondPDF1D_integral_split {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (vo : Fin 2) :
    (∫ z, obCondPDF1D A σ vo z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) =
      logb 2 2 -
        ∫ z, obCondPDF1D A σ vo z *
          logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
  have hlog_eq : ∀ z,
      logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z) =
        logb 2 2 - logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
    intro z
    have hvo := obCondPDF1D_pos A hσ.ne' vo z
    have hsum : 0 < ∑ vl : Fin 2, obCondPDF1D A σ vl z := by
      rw [Fin.sum_univ_two]
      exact add_pos (obCondPDF1D_pos A hσ.ne' 0 z) (obCondPDF1D_pos A hσ.ne' 1 z)
    have hratio : obCondPDF1D A σ vo z / marginalPDF1D A σ z =
        2 / ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
      rw [marginalPDF1D_eq_obCondPDF1D]
      have h1 := hvo.ne'
      have h2 := hsum.ne'
      field_simp
    rw [hratio, logb_div two_ne_zero (div_pos hsum hvo).ne']
  have hint_pdf : Integrable (obCondPDF1D A σ vo) := by
    fin_cases vo
    · convert integrable_gaussianPDFReal 0 (noiseVarNNReal σ) using 1
      ext z; exact obCondPDF1D_zero A σ z
    · convert ((integrable_gaussianPDFReal A (noiseVarNNReal σ)).add
        (integrable_gaussianPDFReal (-A) (noiseVarNNReal σ))).div_const 2 using 1
      ext z; exact obCondPDF1D_one A σ z
  have hint_lhs : Integrable
      (fun z ↦ obCondPDF1D A σ vo z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) := by
    have hdom : Integrable (fun z : ℝ ↦ A ^ 2 / σ ^ 2 + (2 * A / σ ^ 2) * |z|)
        (obChannel1D A σ vo) := by
      fin_cases vo
      · exact integrable_linear_abs_gaussianReal 0 σ _ _
      · change Integrable _ ((1 / 2 : ℝ≥0∞) • gaussianReal A (noiseVarNNReal σ) +
          (1 / 2 : ℝ≥0∞) • gaussianReal (-A) (noiseVarNNReal σ))
        exact ((integrable_linear_abs_gaussianReal A σ _ _).smul_measure (by simp)).add_measure
          ((integrable_linear_abs_gaussianReal (-A) σ _ _).smul_measure (by simp))
    have hcont : Continuous (fun z ↦ Real.log (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) :=
      ((continuous_obCondPDF1D A σ vo).div (continuous_marginalPDF1D A σ)
        (fun z ↦ (marginalPDF1D_pos A hσ.ne' z).ne')).log
        (fun z ↦ (div_pos (obCondPDF1D_pos A hσ.ne' vo z) (marginalPDF1D_pos A hσ.ne' z)).ne')
    have hlog_int : Integrable
        (fun z ↦ Real.log (obCondPDF1D A σ vo z / marginalPDF1D A σ z))
        (obChannel1D A σ vo) := by
      refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_log_div_le_of_env
        (gaussianPDFReal_pos 0 (noiseVarNNReal σ) z (noiseVarNNReal_ne_zero hσ.ne'))
        (obCondPDF1D_env hA hσ vo z).1 (obCondPDF1D_env hA hσ vo z).2
        (marginalPDF1D_env hA hσ z).1 (marginalPDF1D_env hA hσ z).2).trans_eq ?_
      ring
    have hmeas_w : Measurable (fun z ↦ ENNReal.ofReal (obCondPDF1D A σ vo z)) :=
      ENNReal.measurable_ofReal.comp (continuous_obCondPDF1D A σ vo).measurable
    have hlt_top : ∀ᵐ z ∂volume, ENNReal.ofReal (obCondPDF1D A σ vo z) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [obChannel1D_eq_withDensity A hσ vo, integrable_withDensity_iff hmeas_w hlt_top] at hlog_int
    have hdiv := hlog_int.div_const (Real.log 2)
    refine hdiv.congr (ae_of_all _ fun z ↦ ?_)
    simp only [ENNReal.toReal_ofReal (obCondPDF1D_pos A hσ.ne' vo z).le, logb]
    ring
  have hint_sub : Integrable (fun z ↦ obCondPDF1D A σ vo z *
      logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z)) := by
    refine ((hint_pdf.mul_const (logb 2 2)).sub hint_lhs).congr (ae_of_all _ fun z ↦ ?_)
    simp only [Pi.sub_apply, hlog_eq z]
    ring
  have hpdf_one : ∫ z, obCondPDF1D A σ vo z = 1 := by
    have hsplit : obCondPDF1D A σ vo =
        fun z ↦ (1 / 2 : ℝ) * condPDF1D A σ vo 0 z + (1 / 2 : ℝ) * condPDF1D A σ vo 1 z := by
      ext z
      rw [obCondPDF1D_def, Fin.sum_univ_two]
      ring
    rw [hsplit, integral_add ((integrable_condPDF1D A σ vo 0).const_mul _)
        ((integrable_condPDF1D A σ vo 1).const_mul _),
      integral_const_mul, integral_const_mul, integral_condPDF1D A hσ vo 0,
      integral_condPDF1D A hσ vo 1]
    ring
  have hfun :
      (fun z ↦ obCondPDF1D A σ vo z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) =
        fun z ↦ obCondPDF1D A σ vo z * logb 2 2 -
          obCondPDF1D A σ vo z *
            logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
    ext z
    rw [hlog_eq z, mul_sub]
  rw [hfun, integral_sub (hint_pdf.mul_const _) hint_sub, integral_mul_const, hpdf_one, one_mul]

private theorem channelMutualInfo_obChannel1D_aux {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    channelMutualInfo uniformFin2 (obChannel1D A σ) =
        ENNReal.ofReal (Real.log 2 * obMutualInfo (snr1D A σ)) ∧
      0 ≤ obMutualInfo (snr1D A σ) := by
  have hkl0 := obChannel1D_klDiv_term hA hσ 0
  have hkl1 := obChannel1D_klDiv_term hA hσ 1
  have hI_eq :
      (1 / 2 : ℝ) *
          (∫ z, obCondPDF1D A σ 0 z * logb 2 (obCondPDF1D A σ 0 z / marginalPDF1D A σ z)) +
        (1 / 2 : ℝ) *
          (∫ z, obCondPDF1D A σ 1 z * logb 2 (obCondPDF1D A σ 1 z / marginalPDF1D A σ z)) =
        obMutualInfo (snr1D A σ) := by
    rw [← obMutualInfoIntegral_eq_obMutualInfo hA hσ, obMutualInfoIntegral_def, Fin.sum_univ_two,
      obCondPDF1D_integral_split hA hσ 0, obCondPDF1D_integral_split hA hσ 1]
    ring
  have hnonneg : 0 ≤ obMutualInfo (snr1D A σ) := by
    rw [← hI_eq]
    exact add_nonneg (mul_nonneg (by positivity) hkl0.2) (mul_nonneg (by positivity) hkl1.2)
  refine ⟨?_, hnonneg⟩
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_uniformFin2, hkl0.1, hkl1.1,
    ofReal_half_mul_add_half_mul (mul_nonneg (log_pos one_lt_two).le hkl0.2)
      (mul_nonneg (log_pos one_lt_two).le hkl1.2)]
  congr 1
  rw [← hI_eq]
  ring

/-- **Canonical channel mutual information bridge for the 1D OB channel**: for $A \ge 0$ and
$\sigma > 0$, the measure-theoretic channel mutual information $I(\mu_{\mathrm{unif}},
\kappa_{\mathrm{OB}})$
in nats equals $\ln 2 \cdot I_o(\gamma^i)$ with $\gamma^i = \bar{E}^i / \sigma^2$. -/
theorem channelMutualInfo_obChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.channelMutualInfo uniformFin2 (obChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * obMutualInfo (snr1D A σ)) :=
  (channelMutualInfo_obChannel1D_aux hA hσ).1

/-- In bits (dividing by $\ln 2$), the canonical channel mutual information of the 1D OB channel
equals $I_o(\gamma^i)$. -/
theorem toReal_channelMutualInfo_obChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo uniformFin2 (obChannel1D A σ)).toReal / Real.log 2 =
      obMutualInfo (snr1D A σ) := by
  have ⟨hkl, hnn⟩ := channelMutualInfo_obChannel1D_aux hA hσ
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  rw [hkl, ENNReal.toReal_ofReal (mul_nonneg hlog2.le hnn), mul_div_cancel_left₀ _ hlog2.ne']

private theorem channelMutualInfo_bpskChannel1D_aux {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    channelMutualInfo uniformFin2 (bpskChannel1D A σ) =
        ENNReal.ofReal (Real.log 2 * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2)) ∧
      0 ≤ bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := by
  have hv := noiseVarNNReal_ne_zero hσ.ne'
  have hker : ∀ vc : Fin 2, bpskChannel1D A σ vc =
      volume.withDensity (fun z ↦ ENNReal.ofReal (condPDF1D A σ 1 vc z)) := by
    intro vc
    rw [bpskChannel1D_apply, gaussianReal_of_var_ne_zero _ hv]
    congr 1
  have hcomp : bpskChannel1D A σ ∘ₘ uniformFin2 =
      volume.withDensity (fun z ↦ ENNReal.ofReal (obCondPDF1D A σ 1 z)) := by
    rw [comp_uniformFin2, bpskChannel1D_apply, bpskChannel1D_apply, bpskSymbol_zero, bpskSymbol_one]
    exact obChannel1D_eq_withDensity A hσ 1
  have hkl : ∀ vc : Fin 2,
      klDiv (bpskChannel1D A σ vc) (bpskChannel1D A σ ∘ₘ uniformFin2) =
          ENNReal.ofReal (Real.log 2 *
            ∫ z, condPDF1D A σ 1 vc z * logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z)) ∧
        0 ≤ ∫ z, condPDF1D A σ 1 vc z * logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z) := by
    intro vc
    have hcont_c : Continuous (condPDF1D A σ 1 vc) :=
      continuous_gaussianPDFReal (txSignal1D A 1 vc) σ
    refine klDiv_withDensity_ofReal hcont_c.measurable (continuous_obCondPDF1D A σ 1).measurable
      (condPDF1D_pos A hσ.ne' 1 vc) (obCondPDF1D_pos A hσ.ne' 1) (hker vc) hcomp ?_
    have hdom : Integrable (fun z : ℝ ↦ A ^ 2 / σ ^ 2 + (2 * A / σ ^ 2) * |z|)
        (bpskChannel1D A σ vc) := by
      rw [bpskChannel1D_apply]
      exact integrable_linear_abs_gaussianReal (bpskSymbol A vc) σ _ _
    have hcont : Continuous (fun z ↦ Real.log (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z)) :=
      (hcont_c.div (continuous_obCondPDF1D A σ 1) (fun z ↦ (obCondPDF1D_pos A hσ.ne' 1 z).ne')).log
        (fun z ↦ (div_pos (condPDF1D_pos A hσ.ne' 1 vc z) (obCondPDF1D_pos A hσ.ne' 1 z)).ne')
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hμ_le : |txSignal1D A 1 vc| ≤ A := by
      fin_cases vc
      · simp [abs_of_nonneg hA]
      · simp [abs_of_nonneg hA]
    have hc_env := gaussianPDFReal_ratio_bounds hσ hμ_le z
    rw [Real.norm_eq_abs]
    refine (abs_log_div_le_of_env
      (gaussianPDFReal_pos 0 (noiseVarNNReal σ) z hv) hc_env.1 hc_env.2
      (obCondPDF1D_env hA hσ 1 z).1 (obCondPDF1D_env hA hσ 1 z).2).trans_eq ?_
    ring
  have hI_eq :
      (1 / 2 : ℝ) *
          (∫ z, condPDF1D A σ 1 0 z * logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z)) +
        (1 / 2 : ℝ) *
          (∫ z, condPDF1D A σ 1 1 z * logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z)) =
        bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := by
    rw [← cbCondMutualInfoGiven_one_eq_bpskMutualInfo hA hσ]
    change (1 / 2 : ℝ) *
          (∫ z, condPDF1D A σ 1 0 z * logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z)) +
        (1 / 2 : ℝ) *
          (∫ z, condPDF1D A σ 1 1 z * logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z)) =
      (1 / 2 : ℝ) *
        ∑ vc : Fin 2,
          ∫ z, condPDF1D A σ 1 vc z * logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z)
    rw [Fin.sum_univ_two]
    ring
  have hnonneg : 0 ≤ bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := by
    rw [← hI_eq]
    exact add_nonneg (mul_nonneg (by positivity) (hkl 0).2) (mul_nonneg (by positivity) (hkl 1).2)
  refine ⟨?_, hnonneg⟩
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_uniformFin2, (hkl 0).1, (hkl 1).1,
    ofReal_half_mul_add_half_mul (mul_nonneg (log_pos one_lt_two).le (hkl 0).2)
      (mul_nonneg (log_pos one_lt_two).le (hkl 1).2)]
  congr 1
  rw [← hI_eq]
  ring

/-- **Canonical channel mutual information bridge for the 1D BPSK channel**: for $A \ge 0$ and
$\sigma > 0$, the measure-theoretic channel mutual information
$I(\mu_{\mathrm{unif}}, \kappa_{\mathrm{BPSK}})$ in nats equals
$\ln 2 \cdot I_B(E^c / \sigma^2)$. -/
theorem channelMutualInfo_bpskChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.channelMutualInfo uniformFin2 (bpskChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2)) :=
  (channelMutualInfo_bpskChannel1D_aux hA hσ).1

/-- In bits (dividing by $\ln 2$), the canonical channel mutual information of the 1D BPSK channel
equals $I_B(E^c / \sigma^2)$. -/
theorem toReal_channelMutualInfo_bpskChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo uniformFin2 (bpskChannel1D A σ)).toReal / Real.log 2 =
      bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := by
  have ⟨hkl, hnn⟩ := channelMutualInfo_bpskChannel1D_aux hA hσ
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  rw [hkl, ENNReal.toReal_ofReal (mul_nonneg hlog2.le hnn), mul_div_cancel_left₀ _ hlog2.ne']

private theorem comp_obmlcChannel1D_eq_withDensity (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    obmlcChannel1D A σ ∘ₘ uniformFin2Prod =
      volume.withDensity (fun z ↦ ENNReal.ofReal (marginalPDF1D A σ z)) := by
  rw [comp_uniformFin2Prod]
  have hsplit :
      (1 / 4 : ℝ≥0∞) •
          (obmlcChannel1D A σ (0, 0) + obmlcChannel1D A σ (0, 1) +
            obmlcChannel1D A σ (1, 0) + obmlcChannel1D A σ (1, 1)) =
        (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (0, 0) +
            (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (0, 1)) +
          (1 / 2 : ℝ≥0∞) • ((1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (1, 0) +
            (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (1, 1)) := by
    ext s hs
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc
      (1 / 4 : ℝ≥0∞) * (obmlcChannel1D A σ (0, 0) s + obmlcChannel1D A σ (0, 1) s +
          obmlcChannel1D A σ (1, 0) s + obmlcChannel1D A σ (1, 1) s) =
        ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) *
          (obmlcChannel1D A σ (0, 0) s + obmlcChannel1D A σ (0, 1) s +
            obmlcChannel1D A σ (1, 0) s + obmlcChannel1D A σ (1, 1) s) := by
        rw [half_mul_half_ennreal]
      _ = _ := by ring
  rw [hsplit]
  have h0 :
      (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (0, 0) + (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (0, 1) =
        obChannel1D A σ 0 := by
    ext s hs
    simp only [obmlcChannel1D_apply, txSignal1D_zero, obChannel1D_zero, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  have h1 :
      (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (1, 0) + (1 / 2 : ℝ≥0∞) • obmlcChannel1D A σ (1, 1) =
        obChannel1D A σ 1 := by
    simp only [obmlcChannel1D_apply, txSignal1D_one_zero, txSignal1D_one_one, obChannel1D_one]
  rw [h0, h1, ← comp_uniformFin2]
  exact comp_obChannel1D_eq_withDensity A hσ

private theorem channelMutualInfo_obmlcChannel1D_aux {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    channelMutualInfo uniformFin2Prod (obmlcChannel1D A σ) =
        ENNReal.ofReal (Real.log 2 * totalMutualInfo1D (snr1D A σ)) ∧
      0 ≤ totalMutualInfo1D (snr1D A σ) := by
  have hv := noiseVarNNReal_ne_zero hσ.ne'
  have hcomp := comp_obmlcChannel1D_eq_withDensity A hσ
  have hkl : ∀ p : Fin 2 × Fin 2,
      klDiv (obmlcChannel1D A σ p) (obmlcChannel1D A σ ∘ₘ uniformFin2Prod) =
          ENNReal.ofReal (Real.log 2 *
            ∫ z, condPDF1D A σ p.1 p.2 z *
              logb 2 (condPDF1D A σ p.1 p.2 z / marginalPDF1D A σ z)) ∧
        0 ≤ ∫ z, condPDF1D A σ p.1 p.2 z *
            logb 2 (condPDF1D A σ p.1 p.2 z / marginalPDF1D A σ z) := by
    intro p
    have hker : obmlcChannel1D A σ p =
        volume.withDensity (fun z ↦ ENNReal.ofReal (condPDF1D A σ p.1 p.2 z)) := by
      rw [obmlcChannel1D_apply, gaussianReal_of_var_ne_zero _ hv]
      congr 1
    have hcont_c : Continuous (condPDF1D A σ p.1 p.2) :=
      continuous_gaussianPDFReal (txSignal1D A p.1 p.2) σ
    refine klDiv_withDensity_ofReal hcont_c.measurable (continuous_marginalPDF1D A σ).measurable
      (condPDF1D_pos A hσ.ne' p.1 p.2) (marginalPDF1D_pos A hσ.ne') hker hcomp ?_
    have hint_logb := integrable_condPDF1D_mul_log_marginal hA hσ p.1 p.2
    have hmeas_w : Measurable (fun z ↦ ENNReal.ofReal (condPDF1D A σ p.1 p.2 z)) :=
      ENNReal.measurable_ofReal.comp hcont_c.measurable
    have hlt_top : ∀ᵐ z ∂volume, ENNReal.ofReal (condPDF1D A σ p.1 p.2 z) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [hker, integrable_withDensity_iff hmeas_w hlt_top]
    refine (hint_logb.const_mul (Real.log 2)).congr (ae_of_all _ fun z ↦ ?_)
    simp only [ENNReal.toReal_ofReal (condPDF1D_pos A hσ.ne' p.1 p.2 z).le, logb]
    have hne : Real.log 2 ≠ 0 := (log_pos one_lt_two).ne'
    field_simp
  let I : Fin 2 × Fin 2 → ℝ := fun p ↦
    ∫ z, condPDF1D A σ p.1 p.2 z * logb 2 (condPDF1D A σ p.1 p.2 z / marginalPDF1D A σ z)
  have hI_eq :
      (1 / 4 : ℝ) * (I (0, 0) + I (0, 1) + I (1, 0) + I (1, 1)) =
        totalMutualInfo1D (snr1D A σ) := by
    rw [← totalMutualInfo1D_chain_rule hA hσ, totalMutualInfo1DIntegral_def]
    simp only [Fin.sum_univ_two, Fin.isValue, I]
    ring
  have hnonneg : 0 ≤ totalMutualInfo1D (snr1D A σ) := by
    rw [← hI_eq]
    have h00 := (hkl (0, 0)).2
    have h01 := (hkl (0, 1)).2
    have h10 := (hkl (1, 0)).2
    have h11 := (hkl (1, 1)).2
    positivity
  refine ⟨?_, hnonneg⟩
  have hlog2 : 0 ≤ Real.log 2 := (log_pos one_lt_two).le
  have hquarter : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_uniformFin2Prod,
    (hkl (0, 0)).1, (hkl (0, 1)).1, (hkl (1, 0)).1, (hkl (1, 1)).1, hquarter,
    ← ENNReal.ofReal_add (mul_nonneg hlog2 (hkl (0, 0)).2) (mul_nonneg hlog2 (hkl (0, 1)).2),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hlog2 (hkl (0, 0)).2)
        (mul_nonneg hlog2 (hkl (0, 1)).2)) (mul_nonneg hlog2 (hkl (1, 0)).2),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg hlog2 (hkl (0, 0)).2)
        (mul_nonneg hlog2 (hkl (0, 1)).2)) (mul_nonneg hlog2 (hkl (1, 0)).2))
        (mul_nonneg hlog2 (hkl (1, 1)).2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← hI_eq]
  simp only [I]
  ring

/-- **Canonical channel mutual information bridge for the 1D OB-MLC channel**: for $A \ge 0$ and
$\sigma > 0$, the measure-theoretic channel mutual information
$I(\mu_{\mathrm{unif}}^2, \kappa_{\mathrm{1D}})$ in nats equals
$\ln 2 \cdot I_{\mathrm{OB-MLC,1D}}(\gamma^i)$. -/
theorem channelMutualInfo_obmlcChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.channelMutualInfo uniformFin2Prod (obmlcChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * totalMutualInfo1D (snr1D A σ)) :=
  (channelMutualInfo_obmlcChannel1D_aux hA hσ).1

/-- In bits (dividing by $\ln 2$), the canonical channel mutual information of the 1D OB-MLC channel
equals $I_{\mathrm{OB-MLC,1D}}(\gamma^i)$. -/
theorem toReal_channelMutualInfo_obmlcChannel1D {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    (InformationTheory.channelMutualInfo uniformFin2Prod (obmlcChannel1D A σ)).toReal /
        Real.log 2 =
      totalMutualInfo1D (snr1D A σ) := by
  have ⟨hkl, hnn⟩ := channelMutualInfo_obmlcChannel1D_aux hA hσ
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  rw [hkl, ENNReal.toReal_ofReal (mul_nonneg hlog2.le hnn), mul_div_cancel_left₀ _ hlog2.ne']

private theorem comp_obmlcChannel2D_eq_prod (A σi σq : ℝ) :
    obmlcChannel2D A σi σq ∘ₘ uniformFin2Quad =
      (obmlcChannel1D A σi ∘ₘ uniformFin2Prod).prod (obmlcChannel1D A σq ∘ₘ uniformFin2Prod) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [comp_apply_eq _ _ (hs.prod ht), uniformFin2Quad_def]
  have hfun : (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ obmlcChannel2D A σi σq p (s ×ˢ t)) =
      fun p ↦ obmlcChannel1D A σi p.1 s * obmlcChannel1D A σq p.2 t := by
    ext p
    rw [obmlcChannel2D_apply, Measure.prod_prod, quadTxSignal_eq_txSignal1D, obmlcChannel1D_apply,
      obmlcChannel1D_apply]
  rw [hfun]
  have hm1 : AEMeasurable (fun p : Fin 2 × Fin 2 ↦ obmlcChannel1D A σi p s) uniformFin2Prod :=
    (measurable_of_countable _).aemeasurable
  have hm2 : AEMeasurable (fun p : Fin 2 × Fin 2 ↦ obmlcChannel1D A σq p t) uniformFin2Prod :=
    (measurable_of_countable _).aemeasurable
  rw [lintegral_prod_mul hm1 hm2, ← comp_apply_eq _ _ hs, ← comp_apply_eq _ _ ht]

private theorem channelMutualInfo_obmlcChannel2D_eq_add (A σi σq : ℝ) :
    channelMutualInfo uniformFin2Quad (obmlcChannel2D A σi σq) =
      channelMutualInfo uniformFin2Prod (obmlcChannel1D A σi) +
        channelMutualInfo uniformFin2Prod (obmlcChannel1D A σq) := by
  rw [channelMutualInfo_eq_lintegral_klDiv, comp_obmlcChannel2D_eq_prod, uniformFin2Quad_def]
  have hkl :
      (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
          klDiv (obmlcChannel2D A σi σq p)
            ((obmlcChannel1D A σi ∘ₘ uniformFin2Prod).prod
              (obmlcChannel1D A σq ∘ₘ uniformFin2Prod))) =
        fun p ↦
          klDiv (obmlcChannel1D A σi p.1) (obmlcChannel1D A σi ∘ₘ uniformFin2Prod) +
            klDiv (obmlcChannel1D A σq p.2) (obmlcChannel1D A σq ∘ₘ uniformFin2Prod) := by
    ext p
    rw [obmlcChannel2D_apply, quadTxSignal_eq_txSignal1D, ← obmlcChannel1D_apply,
      ← obmlcChannel1D_apply]
    exact TauCeti.klDiv_prod_prod
  rw [hkl, lintegral_add_left (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable,
    lintegral_prod _ (measurable_of_countable _).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one, ← channelMutualInfo_eq_lintegral_klDiv]

/-- **Canonical channel mutual information bridge for the 2D OB-MLC channel**: for $A \ge 0$ and
equal in-phase and quadrature noise standard deviations $\sigma_q = \sigma_i > 0$, the
measure-theoretic channel mutual information $I(\mu_{\mathrm{unif}}^4, \kappa_{\mathrm{2D}})$ in
nats equals $\ln 2 \cdot I_{\mathrm{OB-MLC,2D}}(\bar{E} / \sigma^2)$. -/
theorem channelMutualInfo_obmlcChannel2D {A σi σq : ℝ} (hA : 0 ≤ A) (hσi : 0 < σi)
    (hσ : σq = σi) :
    InformationTheory.channelMutualInfo uniformFin2Quad (obmlcChannel2D A σi σq) =
      ENNReal.ofReal (Real.log 2 * totalMutualInfo2D (snr2D A σi σq)) := by
  have ⟨h1d, hnn⟩ := channelMutualInfo_obmlcChannel1D_aux hA hσi
  have hlog2 : 0 ≤ Real.log 2 := (log_pos one_lt_two).le
  rw [channelMutualInfo_obmlcChannel2D_eq_add, hσ, h1d,
    ← ENNReal.ofReal_add (mul_nonneg hlog2 hnn) (mul_nonneg hlog2 hnn),
    snr2D_eq_snr1D A rfl, totalMutualInfo2D_eq_two_mul_totalMutualInfo1D]
  congr 1
  ring

/-- In bits (dividing by $\ln 2$), the canonical channel mutual information of the 2D OB-MLC channel
equals $I_{\mathrm{OB-MLC,2D}}(\bar{E} / \sigma^2)$. -/
theorem toReal_channelMutualInfo_obmlcChannel2D {A σi σq : ℝ} (hA : 0 ≤ A) (hσi : 0 < σi)
    (hσ : σq = σi) :
    (InformationTheory.channelMutualInfo uniformFin2Quad (obmlcChannel2D A σi σq)).toReal /
        Real.log 2 =
      totalMutualInfo2D (snr2D A σi σq) := by
  have hnn1 := (channelMutualInfo_obmlcChannel1D_aux hA hσi).2
  have hnn2 : 0 ≤ totalMutualInfo2D (snr2D A σi σq) := by
    rw [snr2D_eq_snr1D A (by rw [hσ]), totalMutualInfo2D_eq_two_mul_totalMutualInfo1D]
    linarith
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  rw [channelMutualInfo_obmlcChannel2D hA hσi hσ,
    ENNReal.toReal_ofReal (mul_nonneg hlog2.le hnn2), mul_div_cancel_left₀ _ hlog2.ne']

/-! ### Nonnegativity and Strict Positivity of Mutual Informations -/

/-- Nonnegativity of the opportunistic-bit mutual information $I_o(\gamma) \ge 0$ for all
$\gamma \ge 0$. -/
theorem obMutualInfo_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ obMutualInfo γ := by
  have hsnr : snr1D (√(2 * γ)) 1 = γ := by
    rw [snr1D_eq, Real.sq_sqrt (by linarith)]
    ring
  simpa only [hsnr] using
    (channelMutualInfo_obChannel1D_aux (Real.sqrt_nonneg (2 * γ)) zero_lt_one).2

/-- Strict positivity of the opportunistic-bit mutual information $I_o(\gamma) > 0$ for all
$\gamma > 0$. -/
theorem obMutualInfo_pos {γ : ℝ} (hγ : 0 < γ) : 0 < obMutualInfo γ := by
  refine lt_of_le_of_ne (obMutualInfo_nonneg hγ.le) fun heq ↦ ?_
  set A : ℝ := √(2 * γ)
  have hA : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hsnr : snr1D A 1 = γ := by
    rw [snr1D_eq, Real.sq_sqrt (by linarith)]
    ring
  have hcm0 : channelMutualInfo uniformFin2 (obChannel1D A 1) = 0 := by
    rw [channelMutualInfo_obChannel1D hA.le zero_lt_one, hsnr, ← heq, mul_zero, ENNReal.ofReal_zero]
  have hae := (channelMutualInfo_eq_zero_iff_ae_eq).mp hcm0
  rw [ae_uniformFin2_iff] at hae
  have hmeas_eq : obChannel1D A 1 0 = obChannel1D A 1 1 := hae.1.trans hae.2.symm
  rw [obChannel1D_eq_withDensity A zero_lt_one 0,
    obChannel1D_eq_withDensity A zero_lt_one 1] at hmeas_eq
  have hpdf_eq := eq_of_withDensity_ofReal_eq_of_continuous (continuous_obCondPDF1D A 1 0)
    (continuous_obCondPDF1D A 1 1) (fun z ↦ (obCondPDF1D_pos A one_ne_zero 0 z).le)
    (fun z ↦ (obCondPDF1D_pos A one_ne_zero 1 z).le) hmeas_eq
  have h0 := congrFun hpdf_eq 0
  simp only [obCondPDF1D_zero, obCondPDF1D_one, gaussianPDFReal_def, coe_noiseVarNNReal, one_pow,
    mul_one, sub_zero, zero_sub, neg_sq, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero] at h0
  have hc : 0 < (√(2 * π))⁻¹ := by positivity
  have hexp : exp (-(A ^ 2) / 2) < 1 := by
    rw [exp_lt_one_iff]
    have : 0 < A ^ 2 := sq_pos_of_pos hA
    linarith
  nlinarith

/-- Nonnegativity of the conventional BPSK mutual information $I_B(\gamma) \ge 0$ for all
$\gamma \ge 0$. -/
theorem bpskMutualInfo_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ bpskMutualInfo γ := by
  have hsnr : cbSymbolEnergy (√γ) / (1 : ℝ) ^ 2 = γ := by
    rw [cbSymbolEnergy_def, Real.sq_sqrt hγ, one_pow, div_one]
  simpa only [hsnr] using
    (channelMutualInfo_bpskChannel1D_aux (Real.sqrt_nonneg γ) zero_lt_one).2

/-- Strict positivity of the conventional BPSK mutual information $I_B(\gamma) > 0$ for all
$\gamma > 0$. -/
theorem bpskMutualInfo_pos {γ : ℝ} (hγ : 0 < γ) : 0 < bpskMutualInfo γ := by
  refine lt_of_le_of_ne (bpskMutualInfo_nonneg hγ.le) fun heq ↦ ?_
  set A : ℝ := √γ
  have hA : 0 < A := Real.sqrt_pos.mpr hγ
  have hsnr : cbSymbolEnergy A / (1 : ℝ) ^ 2 = γ := by
    rw [cbSymbolEnergy_def, Real.sq_sqrt hγ.le, one_pow, div_one]
  have hcm0 : channelMutualInfo uniformFin2 (bpskChannel1D A 1) = 0 := by
    rw [channelMutualInfo_bpskChannel1D hA.le zero_lt_one, hsnr, ← heq, mul_zero,
      ENNReal.ofReal_zero]
  have hae := (channelMutualInfo_eq_zero_iff_ae_eq).mp hcm0
  rw [ae_uniformFin2_iff] at hae
  have hmeas_eq : bpskChannel1D A 1 0 = bpskChannel1D A 1 1 := hae.1.trans hae.2.symm
  simp only [bpskChannel1D_apply, bpskSymbol_zero, bpskSymbol_one] at hmeas_eq
  rw [gaussianReal_of_var_ne_zero A (noiseVarNNReal_ne_zero one_ne_zero),
    gaussianReal_of_var_ne_zero (-A) (noiseVarNNReal_ne_zero one_ne_zero)] at hmeas_eq
  simp_rw [gaussianPDF_def] at hmeas_eq
  have hpdf_eq := eq_of_withDensity_ofReal_eq_of_continuous (continuous_gaussianPDFReal A 1)
    (continuous_gaussianPDFReal (-A) 1) (fun z ↦ gaussianPDFReal_nonneg _ _ z)
    (fun z ↦ gaussianPDFReal_nonneg _ _ z) hmeas_eq
  have hAtA := congrFun hpdf_eq A
  simp only [gaussianPDFReal_def, coe_noiseVarNNReal, one_pow, mul_one, sub_self, sub_neg_eq_add,
    zero_pow two_ne_zero, neg_zero, zero_div, exp_zero] at hAtA
  have hc : 0 < (√(2 * π))⁻¹ := by positivity
  have hexp : exp (-((A + A) ^ 2) / 2) < 1 := by
    rw [exp_lt_one_iff]
    have : 0 < (A + A) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  nlinarith

/-- Nonnegativity of the total 1D OB-MLC mutual information $I_{\mathrm{OB-MLC,1D}}(\gamma) \ge 0$
for all $\gamma \ge 0$. -/
theorem totalMutualInfo1D_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ totalMutualInfo1D γ := by
  rw [totalMutualInfo1D_def]
  have h1 := obMutualInfo_nonneg hγ
  have h2 := bpskMutualInfo_nonneg (by linarith : 0 ≤ 2 * γ)
  linarith

/-- Strict positivity of the total 1D OB-MLC mutual information $I_{\mathrm{OB-MLC,1D}}(\gamma) > 0$
for all $\gamma > 0$. -/
theorem totalMutualInfo1D_pos {γ : ℝ} (hγ : 0 < γ) : 0 < totalMutualInfo1D γ := by
  rw [totalMutualInfo1D_def]
  have h1 := obMutualInfo_pos hγ
  have h2 := bpskMutualInfo_pos (by linarith : 0 < 2 * γ)
  linarith

/-- Nonnegativity of the total 2D OB-MLC mutual information $I_{\mathrm{OB-MLC,2D}}(\gamma) \ge 0$
for all $\gamma \ge 0$. -/
theorem totalMutualInfo2D_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ totalMutualInfo2D γ := by
  rw [totalMutualInfo2D_eq_two_mul_totalMutualInfo1D]
  exact mul_nonneg zero_le_two (totalMutualInfo1D_nonneg hγ)

/-- Strict positivity of the total 2D OB-MLC mutual information $I_{\mathrm{OB-MLC,2D}}(\gamma) > 0$
for all $\gamma > 0$. -/
theorem totalMutualInfo2D_pos {γ : ℝ} (hγ : 0 < γ) : 0 < totalMutualInfo2D γ := by
  rw [totalMutualInfo2D_eq_two_mul_totalMutualInfo1D]
  exact mul_pos zero_lt_two (totalMutualInfo1D_pos hγ)

/-- Concrete intended-domain non-vacuity witness at unit amplitude $A = 1$ and unit noise standard
deviation $\sigma = 1$: the SNR $\gamma = 1/2$ is strictly positive and all OB-MLC channel mutual
informations are strictly positive. -/
theorem obmlc_channel_nonvacuity_witness :
    0 < snr1D 1 1 ∧ 0 < obMutualInfo (snr1D 1 1) ∧
      0 < totalMutualInfo1D (snr1D 1 1) ∧ 0 < totalMutualInfo2D (snr2D 1 1 1) := by
  have hsnr1 : 0 < snr1D 1 1 := by
    rw [snr1D_eq]
    norm_num
  have hsnr2 : 0 < snr2D 1 1 1 := by
    rw [snr2D_eq_snr1D 1 rfl]
    exact hsnr1
  exact ⟨hsnr1, obMutualInfo_pos hsnr1, totalMutualInfo1D_pos hsnr1, totalMutualInfo2D_pos hsnr2⟩

/-! ### Canonical `InformationTheory.awgnKernel` Identifications -/

private theorem map_funUnique_awgnKernel (x : ℝ) (v : ℝ≥0) :
    (InformationTheory.awgnKernel Unit v (fun _ ↦ x)).map (fun f : Unit → ℝ ↦ f ()) =
      gaussianReal x v := by
  change (Measure.pi fun _ : Unit ↦ gaussianReal x v).map (MeasurableEquiv.funUnique Unit ℝ) =
    gaussianReal x v
  exact (measurePreserving_funUnique (gaussianReal x v) Unit).map_eq

/-- Every fiber of the canonical 1D BPSK channel kernel `bpskChannel1D` is the pushforward of
the 1-letter canonical `InformationTheory.awgnKernel Unit` along evaluation at `()`. -/
theorem bpskChannel1D_eq_map_awgnKernel (A σ : ℝ) (vc : Fin 2) :
    bpskChannel1D A σ vc =
      (InformationTheory.awgnKernel Unit (noiseVarNNReal σ) (fun _ ↦ bpskSymbol A vc)).map
        (fun f : Unit → ℝ ↦ f ()) := by
  rw [bpskChannel1D_apply, map_funUnique_awgnKernel]

/-- Every fiber of the canonical 1D OB-MLC channel kernel `obmlcChannel1D` is the pushforward of
the 1-letter canonical `InformationTheory.awgnKernel Unit` along evaluation at `()`. -/
theorem obmlcChannel1D_eq_map_awgnKernel (A σ : ℝ) (p : Fin 2 × Fin 2) :
    obmlcChannel1D A σ p =
      (InformationTheory.awgnKernel Unit (noiseVarNNReal σ)
          (fun _ ↦ txSignal1D A p.1 p.2)).map
        (fun f : Unit → ℝ ↦ f ()) := by
  rw [obmlcChannel1D_apply, map_funUnique_awgnKernel]

/-- Under equal noise standard deviations $\sigma_q = \sigma_i$, every fiber of the canonical 2D
OB-MLC channel kernel `obmlcChannel2D` is the pushforward of the 2-letter canonical
`InformationTheory.awgnKernel (Fin 2)` along `fun f : Fin 2 → ℝ ↦ (f 0, f 1)`. -/
theorem obmlcChannel2D_eq_map_awgnKernel (A σi : ℝ)
    (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    obmlcChannel2D A σi σi p =
      (InformationTheory.awgnKernel (Fin 2) (noiseVarNNReal σi)
          ![txSignal1D A p.1.1 p.1.2, quadTxSignal A p.2.1 p.2.2]).map
        (fun f : Fin 2 → ℝ ↦ (f 0, f 1)) := by
  rw [obmlcChannel2D_apply]
  change (gaussianReal (txSignal1D A p.1.1 p.1.2) (noiseVarNNReal σi)).prod
      (gaussianReal (quadTxSignal A p.2.1 p.2.2) (noiseVarNNReal σi)) =
    (Measure.pi fun k : Fin 2 ↦
        gaussianReal (![txSignal1D A p.1.1 p.1.2, quadTxSignal A p.2.1 p.2.2] k)
          (noiseVarNNReal σi)).map
      MeasurableEquiv.finTwoArrow
  have hpi :
      (fun k : Fin 2 ↦
        gaussianReal (![txSignal1D A p.1.1 p.1.2, quadTxSignal A p.2.1 p.2.2] k)
          (noiseVarNNReal σi)) =
        ![gaussianReal (txSignal1D A p.1.1 p.1.2) (noiseVarNNReal σi),
          gaussianReal (quadTxSignal A p.2.1 p.2.2) (noiseVarNNReal σi)] := by
    ext k s hs
    fin_cases k <;> rfl
  rw [hpi]
  exact (measurePreserving_finTwoArrow_vec _ _).map_eq.symm

/-! ### Canonical Random-Variable Chain Rule for Repaired Equations `(1-9)` and `(1-12)` -/

private theorem mutualInfoRV_comp_left_eq_of_leftInverse {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : α → γ} {g : γ → α}
    (hf : Measurable f) (hg : Measurable g) (hgf : ∀ a, g (f a) = a) :
    InformationTheory.mutualInfoRV (fun ω ↦ f (X ω)) Y P =
      InformationTheory.mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · have h1 := InformationTheory.mutualInfoRV_comp_le (f := f) (g := id) hX hY hf measurable_id
    simpa only [Function.comp_def, id_eq] using h1
  · have hcomp : X = g ∘ (fun ω ↦ f (X ω)) := funext fun ω ↦ (hgf (X ω)).symm
    conv_lhs => rw [hcomp]
    have h2 := InformationTheory.mutualInfoRV_comp_le (f := g) (g := id)
      (hf.comp_aemeasurable hX) hY hg measurable_id
    simpa only [Function.comp_def, id_eq] using h2

/-- **Canonical random-variable chain rule for repaired Equation `(1-9)`**: on the joint 1D OB-MLC
channel measure $P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$,
$$I_P((v^o, v^c); Z) = I_P(v^o; Z) + I_P(v^c; Z \mid v^o),$$
where `InformationTheory.condMutualInfoRV` already includes the $\frac{1}{2}$ averaging factor
over $v^o \in \{0, 1\}$, repairing the extra $\frac{1}{2}$ factor printed in Equation `(1-9)`
(`OB-MLC-new-09.tex:141`). -/
theorem mutualInfoRV_obmlc_chain_rule (A σ : ℝ) :
    InformationTheory.mutualInfoRV (fun ω ↦ (ω.1.1, ω.1.2)) Prod.snd
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) =
      InformationTheory.mutualInfoRV (fun ω ↦ ω.1.1) Prod.snd
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) +
        InformationTheory.condMutualInfoRV (fun ω ↦ ω.1.2) Prod.snd (fun ω ↦ ω.1.1)
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) := by
  let P := uniformFin2Prod ⊗ₘ obmlcChannel1D A σ
  have hchain := InformationTheory.mutualInfoRV_prod_left_eq_add
    (X := fun ω : (Fin 2 × Fin 2) × ℝ ↦ ω.1.2) (Y := Prod.snd) (Z := fun ω ↦ ω.1.1)
    (P := P) (by fun_prop) (by fun_prop) (by fun_prop)
  have hswap :
      InformationTheory.mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ℝ ↦ (ω.1.2, ω.1.1)) Prod.snd P =
        InformationTheory.mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ℝ ↦ (ω.1.1, ω.1.2))
          Prod.snd P :=
    mutualInfoRV_comp_left_eq_of_leftInverse (by fun_prop) (by fun_prop)
      measurable_swap measurable_swap Prod.swap_swap
  rw [← hswap, hchain]

private theorem map_fst_fst_snd_obmlcChannel1D (A σ : ℝ) :
    (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ).map (fun ω ↦ (ω.1.1, ω.2)) =
      uniformFin2 ⊗ₘ obChannel1D A σ := by
  ext s hs
  have hmeas : MeasurableSet ((fun ω : (Fin 2 × Fin 2) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' s) :=
    (measurable_fst.fst.prodMk measurable_snd) hs
  rw [Measure.map_apply (measurable_fst.fst.prodMk measurable_snd) hs,
    Measure.compProd_apply hmeas, Measure.compProd_apply hs,
    lintegral_uniformFin2Prod, lintegral_uniformFin2]
  have hpre : ∀ a b : Fin 2,
      Prod.mk (a, b) ⁻¹' ((fun ω : (Fin 2 × Fin 2) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' s) =
        Prod.mk a ⁻¹' s := fun _ _ ↦ rfl
  simp only [hpre]
  have hhalf2 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) * 2 = (1 / 2 : ℝ≥0∞) := by
    rw [mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have h0 :
      (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) *
          (obmlcChannel1D A σ (0, 0) (Prod.mk 0 ⁻¹' s) +
            obmlcChannel1D A σ (0, 1) (Prod.mk 0 ⁻¹' s)) =
        (1 / 2 : ℝ≥0∞) * obChannel1D A σ 0 (Prod.mk 0 ⁻¹' s) := by
    simp only [obmlcChannel1D_apply, txSignal1D_zero, obChannel1D_zero, ← two_mul, ← mul_assoc,
      hhalf2]
  have h1 :
      (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) *
          (obmlcChannel1D A σ (1, 0) (Prod.mk 1 ⁻¹' s) +
            obmlcChannel1D A σ (1, 1) (Prod.mk 1 ⁻¹' s)) =
        (1 / 2 : ℝ≥0∞) * obChannel1D A σ 1 (Prod.mk 1 ⁻¹' s) := by
    simp only [obmlcChannel1D_apply, txSignal1D_one_zero, txSignal1D_one_one, obChannel1D_one,
      add_apply, smul_apply, smul_eq_mul, ← mul_add, ← mul_assoc, half_mul_half_ennreal]
  rw [← h0, ← h1]
  have h4 : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := half_mul_half_ennreal.symm
  rw [h4]
  ring

/-- Under $P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$, the canonical random-variable
mutual information $I_P(v^o; Z)$ equals $(\ln 2) I_o(\gamma^i)$ for $A \ge 0$ and $\sigma > 0$. -/
theorem mutualInfoRV_ob_eq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.mutualInfoRV (fun ω ↦ ω.1.1) Prod.snd
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * obMutualInfo (snr1D A σ)) := by
  rw [mutualInfoRV_def, map_fst_fst_snd_obmlcChannel1D, ← channelMutualInfo_def,
    channelMutualInfo_obChannel1D hA hσ]

/-- Under $P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$, the canonical random-variable
mutual information $I_P((v^o, v^c); Z)$ equals $(\ln 2) I_{\mathrm{OB-MLC,1D}}(\gamma^i)$ for
$A \ge 0$ and $\sigma > 0$. -/
theorem mutualInfoRV_obmlc_eq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.mutualInfoRV (fun ω ↦ (ω.1.1, ω.1.2)) Prod.snd
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * totalMutualInfo1D (snr1D A σ)) := by
  rw [mutualInfoRV_def]
  have hid :
      (fun ω : (Fin 2 × Fin 2) × ℝ ↦ ((ω.1.1, ω.1.2), ω.2)) = id := by
    ext ⟨⟨_, _⟩, _⟩ <;> rfl
  rw [hid, Measure.map_id, ← channelMutualInfo_def, channelMutualInfo_obmlcChannel1D hA hσ]

/-- Under $P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$, the canonical random-variable
mutual information $I_P(X^i; Z)$ of the transmitted channel input $X^i = x^i(v^o, v^c)$ equals
$(\ln 2) I_{\mathrm{OB-MLC,1D}}(\gamma^i)$ for $A \ge 0$ and $\sigma > 0$. -/
theorem mutualInfoRV_txSignal1D_eq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.mutualInfoRV (fun ω ↦ txSignal1D A ω.1.1 ω.1.2) Prod.snd
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * totalMutualInfo1D (snr1D A σ)) := by
  let P : Measure ((Fin 2 × Fin 2) × ℝ) := uniformFin2Prod ⊗ₘ obmlcChannel1D A σ
  let ftx : Fin 2 × Fin 2 → ℝ := fun p ↦ txSignal1D A p.1 p.2
  have htx_meas : Measurable (fun ω : (Fin 2 × Fin 2) × ℝ ↦ txSignal1D A ω.1.1 ω.1.2) :=
    (measurable_of_countable ftx).comp measurable_fst
  have hpair_meas : Measurable (fun ω : (Fin 2 × Fin 2) × ℝ ↦ (ω.1.1, ω.1.2)) :=
    measurable_fst
  have hz_meas : Measurable (Prod.snd : (Fin 2 × Fin 2) × ℝ → ℝ) := measurable_snd
  have hpair_eq :
      InformationTheory.mutualInfoRV (fun ω ↦ (ω.1.1, ω.1.2)) Prod.snd P =
        InformationTheory.mutualInfoRV (fun ω ↦ txSignal1D A ω.1.1 ω.1.2) Prod.snd P := by
    let X : (Fin 2 × Fin 2) × ℝ → ℝ := fun ω ↦ txSignal1D A ω.1.1 ω.1.2
    let Y : (Fin 2 × Fin 2) × ℝ → Fin 2 × Fin 2 := fun ω ↦ (ω.1.1, ω.1.2)
    have h1 := InformationTheory.mutualInfoRV_prod_left_eq_add
      (P := P) hpair_meas.aemeasurable hz_meas.aemeasurable htx_meas.aemeasurable
    have h2 := InformationTheory.mutualInfoRV_prod_left_eq_add
      (P := P) htx_meas.aemeasurable hz_meas.aemeasurable hpair_meas.aemeasurable
    have hswap :
        InformationTheory.mutualInfoRV (fun ω ↦ (Y ω, X ω)) Prod.snd P =
          InformationTheory.mutualInfoRV (fun ω ↦ (X ω, Y ω)) Prod.snd P := by
      have h := mutualInfoRV_comp_left_eq_of_leftInverse (P := P)
        (hpair_meas.prodMk htx_meas).aemeasurable hz_meas.aemeasurable
        measurable_swap measurable_swap Prod.swap_swap
      exact h.symm
    have hc1 : InformationTheory.condMutualInfoRV X Prod.snd Y P = 0 := by
      let g : Unit × (Fin 2 × Fin 2) → ℝ := fun p ↦ ftx p.2
      have hle := InformationTheory.condMutualInfoRV_comp_left_le (X := fun _ ↦ ())
        (Y := Prod.snd) (Z := Y) (P := P) (by fun_prop) (by fun_prop) (by fun_prop)
        (f := g) ((measurable_of_countable ftx).comp measurable_snd)
      have h0 :
          InformationTheory.condMutualInfoRV (fun _ : (Fin 2 × Fin 2) × ℝ ↦ ()) Prod.snd Y P =
            0 :=
        InformationTheory.condMutualInfoRV_eq_zero_of_indepFun
          (by fun_prop) (by fun_prop) (by fun_prop) (indepFun_const_left () _)
      rw [h0] at hle
      exact le_antisymm hle bot_le
    have hc2 : InformationTheory.condMutualInfoRV Y Prod.snd X P = 0 := by
      let ρ := P.map fun ω ↦ (X ω, (Y ω, ω.2))
      let κY : Kernel ℝ (Fin 2 × Fin 2) := ProbabilityTheory.condDistrib Y X P
      let κZ : Kernel ℝ ℝ :=
        ((InformationTheory.awgnKernel Unit (noiseVarNNReal σ)).comap
          (fun x (_ : Unit) ↦ x) (by fun_prop)).map (fun f : Unit → ℝ ↦ f ())
      have hκZ_apply : ∀ x : ℝ, κZ x = gaussianReal x (noiseVarNNReal σ) := fun x ↦ by
        dsimp [κZ]
        rw [Kernel.map_apply _ (by fun_prop), Kernel.comap_apply, map_funUnique_awgnKernel]
      have : IsMarkovKernel κZ := ⟨fun x ↦ by rw [hκZ_apply]; infer_instance⟩
      have hXY : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κY :=
        (ProbabilityTheory.compProd_map_condDistrib
          htx_meas.aemeasurable hpair_meas.aemeasurable).symm
      have hfst : ρ.fst = P.map X := by
        rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
        rfl
      have hmap_XY :
          P.map (fun ω ↦ (X ω, Y ω)) =
            uniformFin2Prod.map (fun p ↦ (ftx p, p)) := by
        have hcomp : (fun ω : (Fin 2 × Fin 2) × ℝ ↦ (X ω, Y ω)) =
            (fun p : Fin 2 × Fin 2 ↦ (ftx p, p)) ∘ Prod.fst := rfl
        have hpfst : P.map Prod.fst = uniformFin2Prod := by
          change P.fst = uniformFin2Prod
          dsimp only [P]
          exact Measure.fst_compProd uniformFin2Prod (obmlcChannel1D A σ)
        rw [hcomp, ← Measure.map_map (measurable_of_countable _) measurable_fst, hpfst]
      have hcomp_ρ : ρ = ρ.fst ⊗ₘ Kernel.prod κY κZ := by
        ext s hs
        have hs' : MeasurableSet ((fun ω : (Fin 2 × Fin 2) × ℝ ↦ (X ω, (Y ω, ω.2))) ⁻¹' s) :=
          (htx_meas.prodMk (hpair_meas.prodMk hz_meas)) hs
        have hmeas_int : Measurable (fun xy : ℝ × (Fin 2 × Fin 2) ↦
            κZ xy.1 {z | (xy.1, (xy.2, z)) ∈ s}) := by
          have hs_re : MeasurableSet ((fun q : (ℝ × (Fin 2 × Fin 2)) × ℝ ↦
              (q.1.1, (q.1.2, q.2))) ⁻¹' s) := by
            refine (measurable_fst.fst.prodMk
              (measurable_fst.snd.prodMk measurable_snd)) hs
          exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap κZ Prod.fst measurable_fst)
            hs_re
        have hlhs : ρ s = ∫⁻ xy : ℝ × (Fin 2 × Fin 2),
            κZ xy.1 {z | (xy.1, (xy.2, z)) ∈ s} ∂(P.map fun ω ↦ (X ω, Y ω)) := by
          rw [Measure.map_apply (htx_meas.prodMk (hpair_meas.prodMk hz_meas)) hs,
            Measure.compProd_apply hs', hmap_XY,
            lintegral_map hmeas_int (measurable_of_countable _)]
          refine lintegral_congr fun p ↦ ?_
          rw [hκZ_apply]
          rfl
        rw [hlhs, hXY, Measure.lintegral_compProd hmeas_int, hfst,
          Measure.compProd_apply hs]
        refine lintegral_congr fun x ↦ ?_
        rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
        rfl
      have hae := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
        (Kernel.prod κY κZ) hcomp_ρ
      rw [condMutualInfoRV_def]
      refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
      rw [← hx, Kernel.prod_apply, InformationTheory.mutualInfo_prod]
    rw [hswap, h2, hc1, add_zero, hc2, add_zero] at h1
    exact h1
  rw [← hpair_eq, mutualInfoRV_obmlc_eq hA hσ]

/-- **Repaired Equation `(1-12)` for canonical conditional mutual information**: under
$P = \mu_{\mathrm{unif}}^2 \otimes_m \kappa_{\mathrm{1D}}$, for $A \ge 0$ and $\sigma > 0$,
$$I_P(v^c; Z \mid v^o) = (\ln 2) \cdot \frac{1}{2} I_B(E^c / \sigma^2),$$
since `InformationTheory.condMutualInfoRV` already includes the $\frac{1}{2}$ averaging factor
over $v^o \in \{0, 1\}$, unlike the extra literal $\frac{1}{2}$ factor printed in Equations
`(1-9)` and `(1-12)` (`OB-MLC-new-09.tex:141, 165`). -/
theorem condMutualInfoRV_cb_eq {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    InformationTheory.condMutualInfoRV (fun ω ↦ ω.1.2) Prod.snd (fun ω ↦ ω.1.1)
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) =
      ENNReal.ofReal (Real.log 2 * ((1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2))) := by
  have hchain := mutualInfoRV_obmlc_chain_rule A σ
  rw [mutualInfoRV_obmlc_eq hA hσ, mutualInfoRV_ob_eq hA hσ, totalMutualInfo1D_def] at hchain
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hsnr_nn : 0 ≤ snr1D A σ := by
    rw [snr1D_eq]
    positivity
  have hadd :
      ENNReal.ofReal (Real.log 2 * (obMutualInfo (snr1D A σ) +
          (1 / 2 : ℝ) * bpskMutualInfo (2 * snr1D A σ))) =
        ENNReal.ofReal (Real.log 2 * obMutualInfo (snr1D A σ)) +
          ENNReal.ofReal (Real.log 2 * ((1 / 2 : ℝ) * bpskMutualInfo (2 * snr1D A σ))) := by
    rw [mul_add, ENNReal.ofReal_add (mul_nonneg hlog2 (obMutualInfo_nonneg hsnr_nn))
      (mul_nonneg hlog2 (mul_nonneg (by positivity) (bpskMutualInfo_nonneg (by positivity))))]
  rw [hadd] at hchain
  rw [cbSymbolEnergy_div_noise_eq_two_mul_snr1D]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hchain.symm

/-- **Counterexample to Literal Equations `(1-9)` and `(1-12)` (`condMutualInfoRV` version)**:
for every BPSK amplitude $A > 0$ and noise standard deviation $\sigma > 0$, multiplying
`InformationTheory.condMutualInfoRV` by an extra factor $\frac{1}{2}$ violates both the literal
printed Equation `(1-12)` (`OB-MLC-new-09.tex:165`) and the literal printed Equation `(1-9)`
(`OB-MLC-new-09.tex:141`), because `condMutualInfoRV` already averages over $v^o \in \{0, 1\}$. -/
theorem literal_eq_1_9_and_1_12_false {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (1 / 2 : ℝ≥0∞) *
        InformationTheory.condMutualInfoRV (fun ω ↦ ω.1.2) Prod.snd (fun ω ↦ ω.1.1)
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) ≠
      ENNReal.ofReal
        (Real.log 2 * ((1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2))) ∧
    InformationTheory.mutualInfoRV (fun ω ↦ txSignal1D A ω.1.1 ω.1.2) Prod.snd
        (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) ≠
      InformationTheory.mutualInfoRV (fun ω ↦ ω.1.1) Prod.snd
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) +
        (1 / 2 : ℝ≥0∞) *
          InformationTheory.condMutualInfoRV (fun ω ↦ ω.1.2) Prod.snd (fun ω ↦ ω.1.1)
            (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsnr_pos : 0 < snr1D A σ := by
    rw [snr1D_eq]
    positivity
  have hcb_pos : 0 < cbSymbolEnergy A / σ ^ 2 := by
    rw [cbSymbolEnergy_div_noise_eq_two_mul_snr1D]
    positivity
  have hbpsk_pos : 0 < bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := bpskMutualInfo_pos hcb_pos
  set r : ℝ := Real.log 2 * ((1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2))
  have hr_pos : 0 < r := by
    dsimp only [r]
    positivity
  set c : ℝ≥0∞ := ENNReal.ofReal r
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr hr_pos
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_toReal_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.log 2 * obMutualInfo (snr1D A σ))
  have ha_ne_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hhalf_c_ne_top : (1 / 2 : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top hhalf_ne_top hc_ne_top
  have hcond :
      InformationTheory.condMutualInfoRV (fun ω ↦ ω.1.2) Prod.snd (fun ω ↦ ω.1.1)
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) = c :=
    condMutualInfoRV_cb_eq hA.le hσ
  have hob :
      InformationTheory.mutualInfoRV (fun ω ↦ ω.1.1) Prod.snd
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) = a :=
    mutualInfoRV_ob_eq hA.le hσ
  have htx :
      InformationTheory.mutualInfoRV (fun ω ↦ txSignal1D A ω.1.1 ω.1.2) Prod.snd
          (uniformFin2Prod ⊗ₘ obmlcChannel1D A σ) = a + c := by
    rw [mutualInfoRV_txSignal1D_eq hA.le hσ, totalMutualInfo1D_def,
      ← cbSymbolEnergy_div_noise_eq_two_mul_snr1D, mul_add]
    exact ENNReal.ofReal_add (mul_nonneg hlog2_pos.le (obMutualInfo_nonneg hsnr_pos.le)) hr_pos.le
  rw [hcond, hob, htx]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, hhalf_toReal] at htr
    linarith
  · have htr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add ha_ne_top hc_ne_top, ENNReal.toReal_add ha_ne_top hhalf_c_ne_top,
      ENNReal.toReal_mul, hhalf_toReal] at htr
    linarith

end Papers.arxiv_2105_11273
