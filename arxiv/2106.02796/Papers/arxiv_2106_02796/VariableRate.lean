module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.FisherInformation.Location
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_02796.DiagAlignment
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Transforms
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.OrderClosed

/-!
# Application to Variable-Rate Compression (`variable.tex`)

Formalization of Section 4 (``) of Bhadane, Wagner, and Acharya
(`arXiv:2106.02796v2`):

- `uniformDither`: the dither distribution $\mathrm{Unif}[-1/2, 1/2]$ on $\mathbb{R}$, with zero
  mean and variance $1 / 12$.
- `variableRateSL` & `variableRate`: the single-letter differential-entropy rate proxy
  $\rho_{sl}(s) = h(\sqrt{s}\,Z + \epsilon)$ and the factorized rate proxy
  $\sum_{i=1}^d h(w_i^\top x + \epsilon_i) = \sum_{i=1}^d \rho_{sl}(w_i^\top K w_i)$.
- `hasDerivAt_variableRateSL` & `strictAntiOn_fisherInfo_conv_uniformDither`: de Bruijn's
  identity $\rho_{sl}'(s) = \frac{1}{2} J(\epsilon + \sqrt{s}\,Z)$ and strict monotonicity of
  location Fisher information via the Blachman–Stam convolution inequality.
- `strictConcaveOn_Ici_variableRateSL` & `continuousOn_Ici_variableRateSL`: strict concavity and
  continuity of $\rho_{sl}$ on $[0, \infty)$, yielding strict Schur-concavity and continuity of
  `variableRate` on the nonnegative orthant.
- `thm_variable_rate` & `thm_variable_rate_lagrangian`: Theorem 6 (``)
  and its factorized NTC Lagrangian form (equation (34), ``).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Topology InnerProductSpace

namespace Papers.arxiv_2106_02796

section UniformDitherAndRateProxy

/-- Standard uniform dither distribution $\epsilon \sim \mathrm{Unif}[-1/2, 1/2]$ on $\mathbb{R}$.
-/
noncomputable def uniformDither : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2)

/-- Definitional unfolding of `uniformDither`. -/
theorem uniformDither_def :
    uniformDither = TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2) := rfl

/-- `uniformDither` is a probability measure. -/
instance isProbabilityMeasure_uniformDither : IsProbabilityMeasure uniformDither :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- `uniformDither` equals Lebesgue measure restricted to `Set.Ioc (-1/2) (1/2)`. -/
theorem uniformDither_eq_restrict :
    uniformDither = volume.restrict (Set.Ioc (-1 / 2) (1 / 2)) := by
  rw [uniformDither_def, TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num

/-- Almost surely under `uniformDither`, `x ∈ Set.Ioc (-1/2) (1/2)`. -/
theorem ae_mem_Ioc_uniformDither :
    ∀ᵐ x ∂uniformDither, x ∈ Set.Ioc (-1 / 2) (1 / 2) :=
  TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -1 / 2) (b := 1 / 2)

/-- The identity function on `ℝ` belongs to `L²(uniformDither)`. -/
theorem memLp_id_two_uniformDither : MemLp id 2 uniformDither := by
  refine MemLp.of_bound aestronglyMeasurable_id (1 / 2) ?_
  filter_upwards [ae_mem_Ioc_uniformDither] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

/-- Mean of `uniformDither` is `0`. -/
theorem integral_id_uniformDither : ∫ x, x ∂uniformDither = 0 := by
  rw [uniformDither_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Variance of `uniformDither` is `1 / 12`. -/
theorem variance_id_uniformDither : ProbabilityTheory.variance id uniformDither = 1 / 12 := by
  rw [uniformDither_def, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
  norm_num

/-- Single-letter variable-rate differential entropy proxy
$\rho_{sl}(s) = h(\sqrt{s}\,Z + \epsilon)$, realized as the real value of the Lebesgue differential
entropy of `uniformDither ∗ gaussianReal 0 s.toNNReal`. -/
noncomputable def variableRateSL (s : ℝ) : ℝ :=
  (InformationTheory.diffEntropy (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal

/-- Definitional unfolding of `variableRateSL`. -/
theorem variableRateSL_def (s : ℝ) :
    variableRateSL s =
      (InformationTheory.diffEntropy (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal := rfl

/-- Factorized variable-rate proxy $\rho(v) = \sum_{i=1}^d \rho_{sl}(v_i)$. -/
noncomputable def variableRate {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, variableRateSL (v i)

/-- Definitional unfolding of `variableRate`. -/
theorem variableRate_def {d : ℕ} (v : Fin d → ℝ) :
    variableRate v = ∑ i : Fin d, variableRateSL (v i) := rfl

/-- At `s = 0`, $\rho_{sl}(0) = h(\mathrm{Unif}[-1/2, 1/2]) = \log 1 = 0$. -/
theorem variableRateSL_zero : variableRateSL 0 = 0 := by
  rw [variableRateSL_def, Real.toNNReal_zero, gaussianReal_zero_var, Measure.conv_dirac_zero,
    InformationTheory.diffEntropy_def]
  have hac : uniformDither ≪ volume := by
    rw [uniformDither_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hrn : uniformDither.rnDeriv volume =ᵐ[volume]
      fun x ↦ pdf.uniformPDF (Set.Ioc (-1 / 2) (1 / 2)) x volume := by
    rw [uniformDither_def, TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact Measure.rnDeriv_withDensity volume
      (TauCeti.Probability.measurable_uniformPDF measurableSet_Ioc volume)
  have hae0 : (fun x ↦ (uniformDither.rnDeriv volume x).toReal *
      Real.log (uniformDither.rnDeriv volume x).toReal) =ᵐ[volume] 0 := by
    filter_upwards [hrn] with x hx
    dsimp only [Pi.zero_apply]
    rw [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hmem : x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hmem,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem]
      simp
  have hint : Integrable (fun x ↦ (uniformDither.rnDeriv volume x).toReal *
      Real.log (uniformDither.rnDeriv volume x).toReal) volume :=
    (integrable_zero ℝ ℝ volume).congr hae0.symm
  rw [InformationTheory.relDiffEntropy_of_integrable hac hint, integral_congr_ae hae0]
  simp

/-- For `0 < s`, `variableRateSL s` equals `-gaussianSmoothedNegentropy uniformDither s`. -/
theorem variableRateSL_eq_neg_smoothedNegentropy {s : ℝ} (hs : 0 < s) :
    variableRateSL s = -gaussianSmoothedNegentropy uniformDither s := by
  rw [variableRateSL_def,
    InformationTheory.diffEntropy_conv_gaussianReal_eq_neg_smoothedNegentropy
      memLp_id_two_uniformDither hs,
    EReal.toReal_coe]

private lemma gaussianPDFReal_symm_center (x : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal x v y = gaussianPDFReal y v x := by
  simp only [gaussianPDFReal_def]
  congr 2
  ring

private lemma gaussianSmoothedPDF_uniformDither_le_one {s : ℝ} (hs : 0 < s) (y : ℝ) :
    gaussianSmoothedPDF uniformDither s y ≤ 1 := by
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  rw [gaussianSmoothedPDF_def, uniformDither_eq_restrict]
  simp_rw [gaussianPDFReal_symm_center _ s.toNNReal y]
  have hint_vol : Integrable (gaussianPDFReal y s.toNNReal) volume :=
    integrable_gaussianPDFReal y s.toNNReal
  calc ∫ x in Set.Ioc (-1 / 2) (1 / 2), gaussianPDFReal y s.toNNReal x
      ≤ ∫ x, gaussianPDFReal y s.toNNReal x :=
        setIntegral_le_integral hint_vol (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg y _ x)
    _ = 1 := integral_gaussianPDFReal_eq_one y hs_ne

/-- Nonnegativity of `variableRateSL s` for all `0 ≤ s`. -/
theorem variableRateSL_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ variableRateSL s := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · exact variableRateSL_zero.ge
  · rw [variableRateSL_eq_neg_smoothedNegentropy hs_pos, gaussianSmoothedNegentropy_def,
      neg_nonneg]
    refine integral_nonpos_of_ae (ae_of_all _ fun y ↦ ?_)
    have hpos := gaussianSmoothedPDF_pos uniformDither hs_pos y
    have hle := gaussianSmoothedPDF_uniformDither_le_one hs_pos y
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle)

end UniformDitherAndRateProxy

section DeBruijnAndStrictConcavity

/-- **De Bruijn's identity**: for `0 < s`, `HasDerivAt variableRateSL` equals
`2⁻¹ * (locationFisherInfo (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal`. -/
theorem hasDerivAt_variableRateSL {s : ℝ} (hs : 0 < s) :
    HasDerivAt variableRateSL
      (2⁻¹ * (InformationTheory.locationFisherInfo
        (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal) s :=
  InformationTheory.hasDerivAt_toReal_diffEntropy_conv_gaussianReal memLp_id_two_uniformDither hs

/-- **Strict monotonicity of location Fisher information**:
`s ↦ (locationFisherInfo (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal` is strictly
antitone on `Set.Ioi 0`, by Blachman–Stam's convolution inequality applied to `t = s + (t - s)`. -/
theorem strictAntiOn_fisherInfo_conv_uniformDither :
    StrictAntiOn
      (fun s : ℝ ↦ (InformationTheory.locationFisherInfo
        (uniformDither ∗ gaussianReal 0 s.toNNReal)).toReal)
      (Set.Ioi (0 : ℝ)) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hs_ne : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs).ne'
  have hts_ne : (t - s).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hts_pos).ne'
  set Ps := uniformDither ∗ gaussianReal 0 s.toNNReal
  set Gr := gaussianReal 0 (t - s).toNNReal
  have hPt_eq : uniformDither ∗ gaussianReal 0 t.toNNReal = Ps ∗ Gr := by
    have hadd : t.toNNReal = s.toNNReal + (t - s).toNNReal := by
      ext
      rw [NNReal.coe_add, Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal s hs.le, Real.coe_toNNReal (t - s) hts_pos.le]
      ring
    rw [hadd, ← add_zero (0 : ℝ), ← gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0)
      (v₁ := s.toNNReal) (v₂ := (t - s).toNNReal), Measure.conv_assoc]
  have hscore_s := InformationTheory.hasLocationScore_gaussianSmoothedScore uniformDither hs_ne
  have hscore_r := InformationTheory.hasLocationScore_gaussianReal 0 hts_ne
  have hscore_t := hscore_s.conv Gr
  have hbs := hscore_s.inv_add_inv_le_inv_toReal_locationFisherInfo_conv hscore_r
  rw [← hPt_eq, InformationTheory.locationFisherInfo_gaussianReal, ENNReal.toReal_inv,
    ENNReal.coe_toReal, Real.coe_toNNReal (t - s) hts_pos.le, inv_inv] at hbs
  have hJs_pos : 0 < (InformationTheory.locationFisherInfo Ps).toReal :=
    hscore_s.toReal_locationFisherInfo_pos
  have hJt_pos : 0 < (InformationTheory.locationFisherInfo
      (uniformDither ∗ gaussianReal 0 t.toNNReal)).toReal := by
    rw [hPt_eq]
    exact hscore_t.toReal_locationFisherInfo_pos
  have hinv_lt : (InformationTheory.locationFisherInfo Ps).toReal⁻¹ <
      (InformationTheory.locationFisherInfo
        (uniformDither ∗ gaussianReal 0 t.toNNReal)).toReal⁻¹ := by linarith
  exact (inv_lt_inv₀ hJs_pos hJt_pos).mp hinv_lt

/-- `variableRateSL` is strictly concave on `Set.Ioi 0`. -/
theorem strictConcaveOn_Ioi_variableRateSL :
    StrictConcaveOn ℝ (Set.Ioi 0) variableRateSL := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun s (hs : 0 < s) ↦ (hasDerivAt_variableRateSL hs).continuousAt.continuousWithinAt) ?_
  intro s hs t ht hst
  have hs' : 0 < s := by rwa [interior_Ioi] at hs
  have ht' : 0 < t := by rwa [interior_Ioi] at ht
  rw [(hasDerivAt_variableRateSL hs').deriv, (hasDerivAt_variableRateSL ht').deriv]
  exact mul_lt_mul_of_pos_left (strictAntiOn_fisherInfo_conv_uniformDither hs' ht' hst)
    (by norm_num)

private lemma gaussianSmoothedPDF_uniformDither_eq_integral_std {t : ℝ} (ht : 0 < t) (y : ℝ) :
    gaussianSmoothedPDF uniformDither t y =
      ∫ z, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
        (y + Real.sqrt t * z) ∂gaussianReal 0 1 := by
  have ht_ne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  rw [gaussianSmoothedPDF_def, uniformDither_eq_restrict]
  simp_rw [gaussianPDFReal_symm_center _ t.toNNReal y]
  have h1 : ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2), gaussianPDFReal y t.toNNReal x =
      ∫ x, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) x
        ∂gaussianReal y t.toNNReal := by
    rw [integral_gaussianReal_eq_integral_smul ht_ne,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
  have hmap : (gaussianReal 0 1).map (fun z ↦ y + Real.sqrt t * z) = gaussianReal y t.toNNReal := by
    have hmul : (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map (fun z : ℝ ↦ Real.sqrt t * z) =
        gaussianReal 0 t.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply Subtype.ext
      change Real.sqrt t ^ 2 = (t.toNNReal : ℝ)
      rw [Real.coe_toNNReal t ht.le, Real.sq_sqrt ht.le]
    have hcomp : (fun z : ℝ ↦ y + Real.sqrt t * z) =
        (fun w : ℝ ↦ y + w) ∘ (fun z : ℝ ↦ Real.sqrt t * z) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add y) (measurable_const_mul (Real.sqrt t)),
      hmul, gaussianReal_map_const_add, zero_add]
  rw [h1, ← hmap, integral_map (by fun_prop)
    ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)]

private lemma tendsto_gaussianSmoothedPDF_uniformDither_of_mem_Ioo {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun t ↦ gaussianSmoothedPDF uniformDither t y) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, gaussianSmoothedPDF uniformDither t y =
      ∫ z, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
        (y + Real.sqrt t * z) ∂gaussianReal 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact gaussianSmoothedPDF_uniformDither_eq_integral_std ht y
  have hdom : Tendsto (fun t ↦ ∫ z, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
      (y + Real.sqrt t * z) ∂gaussianReal 0 1) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦
        ((measurable_const.indicator measurableSet_Ioc).comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        by_cases hz : y + Real.sqrt t * z ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hz]; norm_num
        · rw [Set.indicator_of_notMem hz]; norm_num)
      (integrable_const 1)
      (ae_of_all _ fun z ↦ ?_)
    have hlim : Tendsto (fun t : ℝ ↦ y + Real.sqrt t * z) (𝓝[>] 0) (𝓝 y) := by
      have h0 : Tendsto (fun t : ℝ ↦ y + Real.sqrt t * z) (𝓝[>] 0)
          (𝓝 (y + Real.sqrt 0 * z)) :=
        tendsto_const_nhds.add
          ((Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul_const z)
      simpa using h0
    have hev_in : ∀ᶠ t : ℝ in 𝓝[>] 0, y + Real.sqrt t * z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      hlim.eventually (isOpen_Ioo.mem_nhds hy)
    refine tendsto_const_nhds.congr' (hev_in.mono fun t ht ↦ ?_)
    dsimp only
    rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ht)]
  rw [integral_const, probReal_univ, one_smul] at hdom
  exact hdom.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_gaussianSmoothedPDF_uniformDither_of_notMem_Icc {y : ℝ}
    (hy : y ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Tendsto (fun t ↦ gaussianSmoothedPDF uniformDither t y) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, gaussianSmoothedPDF uniformDither t y =
      ∫ z, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
        (y + Real.sqrt t * z) ∂gaussianReal 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact gaussianSmoothedPDF_uniformDither_eq_integral_std ht y
  have hdom : Tendsto (fun t ↦ ∫ z, (Set.Ioc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
      (y + Real.sqrt t * z) ∂gaussianReal 0 1) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦
        ((measurable_const.indicator measurableSet_Ioc).comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        by_cases hz : y + Real.sqrt t * z ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
        · rw [Set.indicator_of_mem hz]; norm_num
        · rw [Set.indicator_of_notMem hz]; norm_num)
      (integrable_const 1)
      (ae_of_all _ fun z ↦ ?_)
    have hlim : Tendsto (fun t : ℝ ↦ y + Real.sqrt t * z) (𝓝[>] 0) (𝓝 y) := by
      have h0 : Tendsto (fun t : ℝ ↦ y + Real.sqrt t * z) (𝓝[>] 0)
          (𝓝 (y + Real.sqrt 0 * z)) :=
        tendsto_const_nhds.add
          ((Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul_const z)
      simpa using h0
    have hev_out : ∀ᶠ t : ℝ in 𝓝[>] 0, y + Real.sqrt t * z ∈ (Set.Icc (-1 / 2 : ℝ) (1 / 2))ᶜ :=
      hlim.eventually (isClosed_Icc.isOpen_compl.mem_nhds hy)
    refine tendsto_const_nhds.congr' (hev_out.mono fun t ht ↦ ?_)
    dsimp only
    rw [Set.indicator_of_notMem (fun hmem ↦ ht (Set.Ioc_subset_Icc_self hmem))]
  rw [integral_zero] at hdom
  exact hdom.congr' (hev.mono fun _ h ↦ h.symm)

private lemma abs_mul_log_le_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 2 := by
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hu1))]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul : u * (-Real.log u) ≤ u * (u⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
    linarith

private lemma abs_mul_log_le_two_sqrt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 2 * Real.sqrt u := by
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hu1))]
    set r := Real.sqrt u
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = u := Real.sq_sqrt hpos.le
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at hlog
    have hmul : r * (-Real.log r) ≤ r * (r⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
    rw [mul_sub, mul_inv_cancel₀ hr_pos.ne', mul_one] at hmul
    have hu_log : -(u * Real.log u) = 2 * r * (r * (-Real.log r)) := by
      rw [← hr_sq, Real.log_pow]
      push_cast
      ring
    rw [hu_log]
    nlinarith

private lemma gaussianSmoothedPDF_uniformDither_tail_bound {t y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hy : 1 < |y|) :
    gaussianSmoothedPDF uniformDither t y ≤ 16 * Real.exp (-y ^ 2 / 16) := by
  rw [gaussianSmoothedPDF_def, uniformDither_eq_restrict]
  simp_rw [gaussianPDFReal_symm_center _ t.toNNReal y]
  have hpoint : ∀ x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      gaussianPDFReal y t.toNNReal x ≤ 16 * Real.exp (-y ^ 2 / 16) := by
    intro x hx
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hyx : |y| / 2 ≤ |y - x| := by
      have htri := abs_sub_abs_le_abs_sub y x
      linarith
    have hyx_sq : y ^ 2 / 4 ≤ (y - x) ^ 2 := by
      have hsq : (|y| / 2) ^ 2 ≤ |y - x| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hyx 2
      rw [sq_abs] at hsq
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      linarith
    have hpdf_eq : gaussianPDFReal y t.toNNReal x =
        (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t)) := by
      simp [gaussianPDFReal_def, Real.coe_toNNReal t ht0.le]
    have hpre : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ t⁻¹ := by
      have h1 : t ≤ Real.sqrt t := by
        calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
          _ ≤ 1 * Real.sqrt t := mul_le_mul_of_nonneg_right
              (Real.sqrt_le_one.mpr ht1) (Real.sqrt_nonneg t)
          _ = Real.sqrt t := one_mul _
      have h2 : Real.sqrt t ≤ Real.sqrt (2 * Real.pi * t) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
      exact inv_anti₀ ht0 (h1.trans h2)
    have hexp1 : Real.exp (-(x - y) ^ 2 / (2 * t)) ≤ Real.exp (-y ^ 2 / (8 * t)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hxy_sq : (x - y) ^ 2 = (y - x) ^ 2 := by ring
      nlinarith
    have htinv : t⁻¹ ≤ 16 * Real.exp (y ^ 2 / (16 * t)) := by
      have hy_ne : y ≠ 0 := abs_ne_zero.mp (zero_lt_one.trans hy).ne'
      have hy2_gt : 1 < y ^ 2 := by nlinarith [sq_abs y]
      have hlin : y ^ 2 / (16 * t) ≤ Real.exp (y ^ 2 / (16 * t)) := by
        linarith [Real.add_one_le_exp (y ^ 2 / (16 * t))]
      have hsplit : t⁻¹ = (16 / y ^ 2) * (y ^ 2 / (16 * t)) := by
        field_simp [ht0.ne', hy_ne]
      rw [hsplit]
      refine mul_le_mul ?_ hlin (by positivity) (by norm_num)
      rw [div_le_iff₀ (zero_lt_one.trans hy2_gt)]
      linarith
    rw [hpdf_eq]
    calc (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t))
        ≤ t⁻¹ * Real.exp (-y ^ 2 / (8 * t)) :=
          mul_le_mul hpre hexp1 (Real.exp_pos _).le (inv_nonneg.mpr ht0.le)
      _ ≤ (16 * Real.exp (y ^ 2 / (16 * t))) * Real.exp (-y ^ 2 / (8 * t)) :=
          mul_le_mul_of_nonneg_right htinv (Real.exp_pos _).le
      _ = 16 * Real.exp (-y ^ 2 / (16 * t)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          field_simp [ht0.ne']
          ring
      _ ≤ 16 * Real.exp (-y ^ 2 / 16) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg y]
  calc ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2), gaussianPDFReal y t.toNNReal x
      ≤ ∫ _ in Set.Ioc (-1 / 2 : ℝ) (1 / 2), (16 * Real.exp (-y ^ 2 / 16)) :=
        setIntegral_mono_on (integrable_gaussianPDFReal y t.toNNReal).integrableOn
          (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc hpoint
    _ = 16 * Real.exp (-y ^ 2 / 16) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc]
        norm_num

/-- Right-hand limit $\lim_{s \to 0^+} \rho_{sl}(s) = 0 = \rho_{sl}(0)$. -/
theorem tendsto_variableRateSL_nhdsWithin_zero :
    Tendsto variableRateSL (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun y ↦ if |y| ≤ 1 then 2 else 8 * Real.exp (-y ^ 2 / 32)
  have hg_int : Integrable g volume := by
    have hsplit : g = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) +
        (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun y ↦ 8 * Real.exp (-y ^ 2 / 32)) := by
      ext y
      simp only [g, Pi.add_apply, Set.indicator_apply, Set.mem_Icc, Set.mem_compl_iff, abs_le]
      split_ifs <;> ring
    rw [hsplit]
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    · rw [integrable_indicator_iff measurableSet_Icc.compl]
      have hexp := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 32)).const_mul 8
      refine hexp.integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Icc.compl
      dsimp only
      congr 2
      ring
  have hdom : Tendsto (fun t ↦ ∫ y, gaussianSmoothedPDF uniformDither t y *
      Real.log (gaussianSmoothedPDF uniformDither t y)) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun t ↦ by
        by_cases ht : 0 < t
        · exact (integrable_gaussianSmoothedNegentropy uniformDither
            memLp_id_two_uniformDither ht).aestronglyMeasurable
        · simp only [gaussianSmoothedPDF_of_nonpos uniformDither (not_lt.mp ht), zero_mul]
          exact aestronglyMeasurable_const)
      (?_) hg_int (?_)
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ⟨ht0, ht1⟩
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs]
      have hpos := (gaussianSmoothedPDF_pos uniformDither ht0 y).le
      have hle1 := gaussianSmoothedPDF_uniformDither_le_one ht0 y
      dsimp only [g]
      split_ifs with hy
      · exact abs_mul_log_le_two hpos hle1
      · have htail := gaussianSmoothedPDF_uniformDither_tail_bound ht0 ht1.le (not_le.mp hy)
        calc |gaussianSmoothedPDF uniformDither t y *
              Real.log (gaussianSmoothedPDF uniformDither t y)|
            ≤ 2 * Real.sqrt (gaussianSmoothedPDF uniformDither t y) :=
              abs_mul_log_le_two_sqrt hpos hle1
          _ ≤ 2 * Real.sqrt (16 * Real.exp (-y ^ 2 / 16)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail) (by norm_num)
          _ = 8 * Real.exp (-y ^ 2 / 32) := by
              rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num), ← Real.exp_half]
              ring
    · have hae_ne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ -1 / 2 ∧ y ≠ 1 / 2 := by
        have h1 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ -1 / 2 := ae_iff.mpr (by simp)
        have h2 : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 1 / 2 := ae_iff.mpr (by simp)
        exact h1.and h2
      filter_upwards [hae_ne] with y ⟨hy1, hy2⟩
      have hq_lim : Tendsto (fun t ↦ gaussianSmoothedPDF uniformDither t y) (𝓝[>] 0)
          (𝓝 (if y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then 1 else 0)) := by
        split_ifs with hy
        · exact tendsto_gaussianSmoothedPDF_uniformDither_of_mem_Ioo hy
        · have hnot_icc : y ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
            intro hmem
            rcases hmem.1.eq_or_lt with h | h1
            · exact hy1 h.symm
            · rcases hmem.2.eq_or_lt with h | h2
              · exact hy2 h
              · exact hy ⟨h1, h2⟩
          exact tendsto_gaussianSmoothedPDF_uniformDither_of_notMem_Icc hnot_icc
      have hmul_lim := (Real.continuous_mul_log.tendsto _).comp hq_lim
      have hzero : (if y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then (1 : ℝ) else 0) *
          Real.log (if y ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then (1 : ℝ) else 0) = 0 := by
        split_ifs <;> simp
      rwa [hzero] at hmul_lim
  rw [integral_zero] at hdom
  have hev_eq : ∀ᶠ t : ℝ in 𝓝[>] 0, variableRateSL t =
      -(∫ y, gaussianSmoothedPDF uniformDither t y *
        Real.log (gaussianSmoothedPDF uniformDither t y)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [variableRateSL_eq_neg_smoothedNegentropy ht, gaussianSmoothedNegentropy_def]
  simpa using hdom.neg.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Continuity of `variableRateSL` on `Set.Ici 0`. -/
theorem continuousOn_Ici_variableRateSL :
    ContinuousOn variableRateSL (Set.Ici 0) := by
  intro s hs
  rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
  · have hins : (Set.Ici (0 : ℝ)) = insert 0 (Set.Ioi (0 : ℝ)) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hins, nhdsWithin_insert, Filter.tendsto_sup]
    refine ⟨?_, ?_⟩
    · convert tendsto_pure_nhds variableRateSL (0 : ℝ)
    · rw [variableRateSL_zero]
      exact tendsto_variableRateSL_nhdsWithin_zero
  · exact ((hasDerivAt_variableRateSL hs_pos).continuousAt).continuousWithinAt

private lemma concaveOn_Ici_variableRateSL :
    ConcaveOn ℝ (Set.Ici 0) variableRateSL := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hadd_lim (z : ℝ) (hz : z ∈ Set.Ici 0) :
      Tendsto (fun ε : ℝ ↦ variableRateSL (z + ε)) (𝓝[>] 0) (𝓝 (variableRateSL z)) := by
    refine (continuousOn_Ici_variableRateSL z hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_add z
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hz])
  have hxy_mem : a • x + b • y ∈ Set.Ici (0 : ℝ) :=
    convex_Ici (0 : ℝ) hx hy ha hb hab
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ variableRateSL (a • x + b • y + ε) -
        (a • variableRateSL (x + ε) + b • variableRateSL (y + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := strictConcaveOn_Ioi_variableRateSL.concaveOn.2
      (show 0 < x + ε by linarith [Set.mem_Ici.mp hx])
      (show 0 < y + ε by linarith [Set.mem_Ici.mp hy]) ha hb hab
    have hcomb : a • (x + ε) + b • (y + ε) = a • x + b • y + ε := by
      simp only [smul_eq_mul]
      calc a * (x + ε) + b * (y + ε) = a * x + b * y + (a + b) * ε := by ring
        _ = a * x + b * y + ε := by rw [hab, one_mul]
    rw [hcomb] at h1
    linarith
  have hlim_diff := (hadd_lim (a • x + b • y) hxy_mem).sub
    (((hadd_lim x hx).const_smul a).add ((hadd_lim y hy).const_smul b))
  have hnonneg : 0 ≤ variableRateSL (a • x + b • y) -
      (a • variableRateSL x + b • variableRateSL y) :=
    ge_of_tendsto hlim_diff hev
  linarith

/-- Strict concavity of `variableRateSL` on the closed half-line `Set.Ici 0`. -/
theorem strictConcaveOn_Ici_variableRateSL :
    StrictConcaveOn ℝ (Set.Ici 0) variableRateSL := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · have hy_pos : 0 < y := lt_of_le_of_ne hy hxy
    have ha_eq : a = 1 - b := by linarith
    have hb_lt1 : b < 1 := by linarith
    set δ := min (b * y / 2) ((1 - b) * y / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    set u := b * y - δ
    set v := b * y + δ
    have hu_pos : 0 < u := by
      have : δ ≤ b * y / 2 := min_le_left _ _
      linarith
    have hv_lt : v < y := by
      have : δ ≤ (1 - b) * y / 2 := min_le_right _ _
      linarith
    have huv_ne : u ≠ v := by linarith
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = a • 0 + b • y := by
      simp only [smul_eq_mul, u, v]
      ring
    have hstrict := strictConcaveOn_Ioi_variableRateSL.2 hu_pos
      (hu_pos.trans (by linarith : u < v)) huv_ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hmid] at hstrict
    simp only [smul_eq_mul] at hstrict ⊢
    have hu_comb : u = (1 - u / y) • (0 : ℝ) + (u / y) • y := by
      simp only [smul_eq_mul]
      field_simp [hy_pos.ne']
      ring
    have hv_comb : v = (1 - v / y) • (0 : ℝ) + (v / y) • y := by
      simp only [smul_eq_mul]
      field_simp [hy_pos.ne']
      ring
    have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
    have hu_weak := concaveOn_Ici_variableRateSL.2 h0_mem hy
      (sub_nonneg.mpr ((div_le_one hy_pos).mpr (by linarith : u ≤ y)))
      (div_nonneg hu_pos.le hy_pos.le) (by ring)
    have hv_weak := concaveOn_Ici_variableRateSL.2 h0_mem hy
      (sub_nonneg.mpr ((div_le_one hy_pos).mpr hv_lt.le))
      (div_nonneg (by linarith : 0 ≤ v) hy_pos.le) (by ring)
    rw [← hu_comb] at hu_weak
    rw [← hv_comb] at hv_weak
    simp only [smul_eq_mul] at hu_weak hv_weak
    have huv_sum : u / y + v / y = 2 * b := by
      dsimp only [u, v]
      field_simp [hy_pos.ne']
      ring
    calc a * variableRateSL 0 + b * variableRateSL y
        = ((1 - u / y) + (1 - v / y)) / 2 * variableRateSL 0 +
            (u / y + v / y) / 2 * variableRateSL y := by
          rw [ha_eq]
          field_simp [hy_pos.ne']
          dsimp only [u, v]
          ring
      _ = (1 / 2 : ℝ) * ((1 - u / y) * variableRateSL 0 + (u / y) * variableRateSL y) +
            (1 / 2 : ℝ) * ((1 - v / y) * variableRateSL 0 + (v / y) * variableRateSL y) := by
          ring
      _ ≤ (1 / 2 : ℝ) * variableRateSL u + (1 / 2 : ℝ) * variableRateSL v := by
          linarith
      _ < variableRateSL (a * 0 + b * y) := hstrict
  · rcases (Set.mem_Ici.mp hy).eq_or_lt with rfl | hy_pos
    · have ha_eq : b = 1 - a := by linarith
      have ha_lt1 : a < 1 := by linarith
      set δ := min (a * x / 2) ((1 - a) * x / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      set u := a * x - δ
      set v := a * x + δ
      have hu_pos : 0 < u := by
        have : δ ≤ a * x / 2 := min_le_left _ _
        linarith
      have hv_lt : v < x := by
        have : δ ≤ (1 - a) * x / 2 := min_le_right _ _
        linarith
      have huv_ne : u ≠ v := by linarith
      have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = a • x + b • 0 := by
        simp only [smul_eq_mul, u, v]
        ring
      have hstrict := strictConcaveOn_Ioi_variableRateSL.2 hu_pos
        (hu_pos.trans (by linarith : u < v)) huv_ne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [hmid] at hstrict
      simp only [smul_eq_mul] at hstrict ⊢
      have hu_comb : u = (u / x) • x + (1 - u / x) • (0 : ℝ) := by
        simp only [smul_eq_mul]
        field_simp [hx_pos.ne']
        ring
      have hv_comb : v = (v / x) • x + (1 - v / x) • (0 : ℝ) := by
        simp only [smul_eq_mul]
        field_simp [hx_pos.ne']
        ring
      have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
      have hu_weak := concaveOn_Ici_variableRateSL.2 hx h0_mem
        (div_nonneg hu_pos.le hx_pos.le)
        (sub_nonneg.mpr ((div_le_one hx_pos).mpr (by linarith : u ≤ x))) (by ring)
      have hv_weak := concaveOn_Ici_variableRateSL.2 hx h0_mem
        (div_nonneg (by linarith : 0 ≤ v) hx_pos.le)
        (sub_nonneg.mpr ((div_le_one hx_pos).mpr hv_lt.le)) (by ring)
      rw [← hu_comb] at hu_weak
      rw [← hv_comb] at hv_weak
      simp only [smul_eq_mul] at hu_weak hv_weak
      have huv_sum : u / x + v / x = 2 * a := by
        dsimp only [u, v]
        field_simp [hx_pos.ne']
        ring
      calc a * variableRateSL x + b * variableRateSL 0
          = (u / x + v / x) / 2 * variableRateSL x +
              ((1 - u / x) + (1 - v / x)) / 2 * variableRateSL 0 := by
            rw [ha_eq]
            field_simp [hx_pos.ne']
            dsimp only [u, v]
            ring
        _ = (1 / 2 : ℝ) * ((u / x) * variableRateSL x + (1 - u / x) * variableRateSL 0) +
              (1 / 2 : ℝ) * ((v / x) * variableRateSL x + (1 - v / x) * variableRateSL 0) := by
            ring
        _ ≤ (1 / 2 : ℝ) * variableRateSL u + (1 / 2 : ℝ) * variableRateSL v := by
            linarith
        _ < variableRateSL (a * x + b * 0) := hstrict
    · exact strictConcaveOn_Ioi_variableRateSL.2 hx_pos hy_pos hxy ha hb hab

/-- `variableRate` is strictly Schur-concave on `nonnegOrthant d`. -/
theorem isStrictlySchurConcaveOn_variableRate (d : ℕ) :
    IsStrictlySchurConcaveOn (nonnegOrthant d) (variableRate (d := d)) :=
  prop_single_letter_strictConcaveOn strictConcaveOn_Ici_variableRateSL

/-- `variableRate` is continuous on `nonnegOrthant d`. -/
theorem continuousOn_variableRate (d : ℕ) :
    ContinuousOn (variableRate (d := d)) (nonnegOrthant d) := by
  rw [show (variableRate (d := d)) = fun v ↦ ∑ i : Fin d, variableRateSL (v i) from rfl]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_Ici_variableRateSL.comp (continuous_apply i).continuousOn
      (fun _ hv ↦ hv i)

end DeBruijnAndStrictConcavity

section MainTheoremVariableRate

/-- **Gaussian projection differential-entropy formula**:
for $x \sim \mathcal{N}(0, K)$ ($K \succeq 0$) and independent dither
$\epsilon \sim \mathrm{Unif}[-1/2, 1/2]$, the differential entropy of $q^\top x + \epsilon$ equals
$\rho_{sl}(q^\top K q)$. -/
theorem diffEntropy_map_inner_add_dither {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (q : EuclideanSpace ℝ (Fin d)) :
    (InformationTheory.diffEntropy
      (((ProbabilityTheory.multivariateGaussian 0 K).map fun x ↦ ⟪q, x⟫_ℝ) ∗
        uniformDither)).toReal =
      variableRateSL ⟪q, K.toEuclideanLin q⟫_ℝ := by
  rw [TauCeti.Probability.map_inner_multivariateGaussian 0 q hK, inner_zero_right,
    Measure.conv_comm, variableRateSL_def]

/-- **Eigenvector alignment for constrained variable-rate autoencoding**:
Suppose $K \succ 0$ has distinct eigenvalues (`StrictAnti (sortedEigenvalues hK.isHermitian)`).
Then any encoder matrix $W$ that achieves the infimum in the factorized variable-rate NTC
constrained problem (with uniform dither noise variance $1 / 12$ and rate proxy `variableRate`)
has the property that all of its nonzero columns are eigenvectors of $K$. -/
theorem thm_variable_rate {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    (hdist : StrictAnti (sortedEigenvalues hK.isHermitian)) {R : ℝ}
    {W : Matrix (Fin d) (Fin d) ℝ}
    (hopt : IsOptimalEncoder K (1 / 12 : ℝ) variableRate R W) :
    NonzeroColsAreEigenvectors K W :=
  thm_diagisoptimal_eigenvectors hK hdist (by norm_num)
    (isStrictlySchurConcaveOn_variableRate d) (continuousOn_variableRate d) hopt

/-- **Eigenvector alignment for the factorized NTC Lagrangian**:
If $K \succ 0$ has distinct eigenvalues, any encoder matrix $W$ minimizing the factorized NTC
Lagrangian $\mathrm{MSE}(K, W) + \lambda \sum_{i=1}^d \rho_{sl}(w_i^\top K w_i)$ ($\lambda > 0$)
has all nonzero columns aligned along eigenvectors of $K$. -/
theorem thm_variable_rate_lagrangian {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    (hdist : StrictAnti (sortedEigenvalues hK.isHermitian)) {lam : ℝ} (hlam : 0 < lam)
    {W : Matrix (Fin d) (Fin d) ℝ}
    (hmin : ∀ W' : Matrix (Fin d) (Fin d) ℝ,
      mmseObj K (1 / 12 : ℝ) W + lam * variableRate (latentVariances K W) ≤
        mmseObj K (1 / 12 : ℝ) W' + lam * variableRate (latentVariances K W')) :
    NonzeroColsAreEigenvectors K W := by
  refine thm_variable_rate hK hdist (R := variableRate (latentVariances K W)) ⟨le_rfl, ?_⟩
  intro W' hW'
  have h1 := hmin W'
  rw [isRateFeasible_def] at hW'
  nlinarith

end MainTheoremVariableRate

end Papers.arxiv_2106_02796
